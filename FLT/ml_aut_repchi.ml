(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE REPRESENTATION OVER THE     *)
(* TRACE RING OF A TAYLOR-WILES LEVEL.                                       *)
(*                                                                           *)
(* The data are those of FLT/ml_aut_repchi_ring.ml: the trace ring Tr        *)
(* of a Taylor-Wiles level (generated inside the Hecke ring by the           *)
(* scalars, the T_l at the primes l outside sp not dividing the level L,     *)
(* the diamonds and the U_q, q in Q), its residue map pT onto k, and the     *)
(* group H of unit classes. The representation is the TWISTED one: its       *)
(* trace at a Frobenius element at l is <d> T_l for every class d with       *)
(* d d l in H (the diamond <d> is the inverse square root of <l>), and its   *)
(* determinant is l.                                                         *)
(*                                                                           *)
(* The theorems on the Hecke ring rest on four statements of other files     *)
(* (closed terms, in the letters of the files that prove them), all of them  *)
(* theorems (MLREP_JOIN_RED, MLREP_JOIN_TW, MLREP_JOIN_PW, MLREP_JOIN_UNT    *)
(* below):                                                                   *)
(*   (RED)  mlrep_reduced_tq_stm, the statement ML_REDUCED_TQ: the ring      *)
(*          generated in the Hecke ring by the operators of a set gs         *)
(*          of generators and the scalars is reduced (for a system th with   *)
(*          trivial character that is not Eisenstein; a prime q of gs that   *)
(*          divides the level divides it exactly and th (INL q) ^ 2 is not   *)
(*          q). Under the setting the trace ring is such a ring              *)
(*          (MLREP_RED; at a prime q of Q the root al q has                  *)
(*          al q ^ 2 different from q = 1 in k, MLREP_TW_ROOT_SQUARE);       *)
(*   (TW)   mlrep_tw_stm, the statement MLREP_POINT_TWIST: for a point x of  *)
(*          the trace ring into a complete discrete valuation ring a there   *)
(*          are a set vp of primes of Tp UNION Q and a ring homomorphism y   *)
(*          of the Hecke algebra of Gamma_0 of the level                     *)
(*          L * nproduct vp (\v. v) into a with y (T_l) = x <d> x T_l;       *)
(*   (PW)   mlrep_pw_stm, the statement MLREP_PW_RELATIONS: the relations    *)
(*          at a point of the ring Trp for every adic representation over    *)
(*          the ring of the point with the twisted traces that is            *)
(*          absolutely irreducible residually;                               *)
(*   (UNT)  mlrep_unt_stm, the statement MLREP_UNTWIST_ANY: for EVERY        *)
(*          representation rho over the trace ring with the clauses of       *)
(*          MLREP_BASE there is a representation rhu over the                *)
(*          Hecke ring with the untwisted traces of which rho is the twist;  *)
(* the points have rings of the type (E->bool)#(E->bool)->bool, E the type   *)
(* of the elements of the Hecke ring. The pointwise schemas ES0, ES4,        *)
(* ES3 at the twisted levels are theorems under the setting (MLREP_SCHEMAS,  *)
(* from MG_ES0_OF_G1_LEVEL, MG_ES4_UNIPOTENT_ON_INERTIA_AT and MG_PA_FLAT).  *)
(*                                                                           *)
(*   ML_REP_CHI_GEN       for every Tp: under the                            *)
(*      setting, an element cj of order 2 of the Galois group with           *)
(*      determinant -1 under rb, and p not dividing N, for every residue     *)
(*      map pT of the trace ring with the values alg and th there is an      *)
(*      adic representation rho over (Tr, kernel of pT) that reduces to rb,  *)
(*      has the twisted traces and determinant l at the primes l outside sp  *)
(*      not dividing L, is unramified outside L p, has cyclotomic            *)
(*      determinant, is flat at p, unipotent on inertia at the primes that   *)
(*      divide N exactly once (other than p, outside Tp), and satisfies the  *)
(*      relations REL1 (inertia at the primes of Tp UNION Q) and REL2        *)
(*      (Frobenius and inertia at the primes of Q).                          *)
(*   ML_REP_CHI           the same at Tp = {}.                               *)
(*   MLREP_BASE           the same without the clause at p (no hypothesis    *)
(*      on p and N).                                                         *)
(*   MLREP_FLAT_ANY       when p does not divide N, EVERY                    *)
(*      representation over the trace ring with the twisted traces that      *)
(*      reduces to rb is flat at p.                                          *)
(*   ML_REP_UNTWISTED     under the                                          *)
(*      setting and the hypotheses on cj, for residue maps pT of the trace   *)
(*      ring and pF of the Hecke ring there are rho with the clauses         *)
(*      of MLREP_BASE and rhu over the Hecke ring, adic, that                *)
(*      reduces to rb, with trace T_l and determinant l <l> at the good      *)
(*      primes, the relations and the unipotence in their untwisted form,    *)
(*      and rho s = <e> rhu s for the classes e with e e w in H (w the       *)
(*      exponent of s on the roots of unity of order L).                     *)
(*                                                                           *)
(* How the proofs go. The work is done with the Hecke ring and the operators *)
(* as VARIABLES tt, hop, hco (the same pieces of text under the flag         *)
(* mlrep_abstract), where the terms are small: MLREP_CORE_POINTS (the points *)
(* at the minimal primes of Trp, restricted to the trace ring, are jointly   *)
(* injective on it because it is reduced), MLREP_CORE_TRACES (the twisted    *)
(* traces tl l = <d> T_l; d exists and <d> is unique), MLREP_CORE_DESCENT    *)
(* (POINTS_ES0_GALOIS_REP_DESCENT with H2 by                                 *)
(* GALOIS_REP_TRACE_ALGEBRA_DESCENT_H2; the determinant is cyclotomic by     *)
(* GALOIS_REP_ADIC_DET_CYCLOTOMIC_OF_FROBENIUS_UNCOND), MLREP_CORE_UNIP and  *)
(* MLREP_CORE_FLAT (POINTS_ES4_UNIPOTENT_ON_INERTIA_AT and                   *)
(* POINTS_ES3_FLAT_AT with the trace ring in the place of its Hecke algebra; *)
(* at a point the twisted traces are those of a point of the Hecke algebra   *)
(* of Gamma_0 of the twisted level, by (TW), and there the schemas are       *)
(* theorems: MLREP_SCHEMAS), MLREP_CORE_REL (the base                        *)
(* change of rho along each point of the family satisfies the relations by   *)
(* (PW), and a relation between matrices over the trace ring holds when it   *)
(* holds at jointly injective points: MLREP_RELATION_OF_POINTS). The         *)
(* theorems on the Hecke ring follow by instantiation (MLREP_CONC) and       *)
(* forward rules (MLREP_ASSEMBLE, MLREP_FINAL).                              *)
(* ========================================================================= *)

(* Loading. The needs lines with the reason for each; the lines marked
   "order" name a file of the closure of a later line. These files do not
   pin their numeral priorities: the order of the lines and the
   priorities set before them are such that a fresh load of this file reads
   every file of its closure under the priorities of a fresh load of the
   needs line that brings it (with the complex numbers last where that load
   has not met them). *)

let ml_aut_repchi_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* MG_ES0_OF_G1_LEVEL *)
needs "FLT/mg_es0_of_g1.ml";;
type_invention_error := false;;
(* MG_ES4_UNIPOTENT_ON_INERTIA_AT *)
needs "FLT/mg_es4_unipotent.ml";;
type_invention_error := false;;
(* MG_PA_FLAT *)
needs "FLT/mg_pa_flat.ml";;
type_invention_error := false;;
(* MLREP_PW_RELATIONS, MLREP_LEVEL_PRIMES, MLREP_LEVEL_SUPPORT *)
needs "FLT/ml_aut_repchi_pw.ml";;
type_invention_error := false;;
(* mlt1_ttl, MLT1_TTL *)
needs "FLT/ml_aut_t1.ml";;
type_invention_error := false;;
(* GALOIS_REP_RESIDUE_MAP_QUOTIENT_ABSOLUTELY_IRREDUCIBLE; in its closure
   POINTS_ES0_GALOIS_REP_DESCENT, POINTS_ES4_UNIPOTENT_ON_INERTIA_AT,
   GALOIS_REP_TRACE_ALGEBRA_DESCENT_H2, RESIDUE_MAP_RING_OF_NUM_KERNEL *)
needs "FLT/datumcond.ml";;
type_invention_error := false;;
(* POINTS_ES3_FLAT_AT,
   GALOIS_REP_RESIDUAL_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE *)
needs "FLT/datumflat.ml";;
type_invention_error := false;;
(* FROBENIUS_DENSITY_FINITE_GALOIS_SUBFIELDS,
   GALOIS_REP_ADIC_DET_CYCLOTOMIC_OF_FROBENIUS_UNCOND *)
needs "FLT/galrepfrob.ml";;
(* priorities for the next line: real, num, complex, int *)
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* order: a file of the closure of a later line *)
needs "Elliptic/freypkg.ml";;
(* priorities for the next line: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* order: a file of the closure of a later line *)
needs "FLT/mfnotions.ml";;
(* priorities for the next line: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* order: a file of the closure of a later line *)
needs "FLT/mf_primitiveform.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* order: a file of the closure of a later line *)
needs "FLT/cohshapiroind.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* order: a file of the closure of a later line *)
needs "FLT/cohheckedclass.ml";;
(* priorities for the next line: real, num, complex, int *)
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* no name is cited from it: the line keeps the order of loading *)
needs "FLT/ml_inputs.ml";;
(* priorities for the next line: num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* order: a file of the closure of a later line *)
needs "FLT/curvetatepair.ml";;
(* priorities for the next line: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* no name is cited from it: the line keeps the order of loading *)
needs "FLT/jonehyp.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* order: a file of the closure of a later line *)
needs "FLT/cohdclasscomm.ml";;
(* priorities for the next line: num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* order: a file of the closure of a later line *)
needs "FLT/ml_aut_defs.ml";;
(* priorities for the next line: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* order: a file of the closure of a later line *)
needs "FLT/iaring.ml";;
needs "FLT/cohtransferexact.ml";;
needs "FLT/cohtwqold.ml";;
needs "FLT/iatwauxprime.ml";;
(* priorities for the next line: real, complex, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
(* order: a file of the closure of a later line *)
needs "FLT/iatwcoinv1.ml";;
(* priorities for the next line: num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* order: a file of the closure of a later line *)
(* priorities for the next line: num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* order: a file of the closure of a later line *)
(* priorities for the next line: real, complex, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
(* order: a file of the closure of a later line *)
(* priorities for the next line: num, complex, real, int *)
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
(* order: a file of the closure of a later line *)
needs "FLT/iatwqold.ml";;
(* priorities for the next line: num, complex, real, int *)
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
(* order: a file of the closure of a later line *)
needs "FLT/ml_q_defs.ml";;
(* priorities for the next line: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* MLREP_RING, MLREP_RING_TP, MLREP_SETTING_BASIC, MLREP_TRACE_POINTS, ..;
   the pieces of text of the statements *)
needs "FLT/ml_aut_repchi_ring.ml";;
type_invention_error := false;;
(* MLREP_POINT_TWIST *)
needs "FLT/ml_aut_repchi_form.ml";;
type_invention_error := false;;
(* ML_REDUCED_TQ *)
needs "FLT/ml_aut_eigenspan_transport.ml";;
type_invention_error := false;;
(* MLREP_UNTWIST_ANY *)
needs "FLT/ml_aut_repchi_untwist.ml";;
type_invention_error := true;;

let ml_aut_repchi_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ========================================================================= *)
(* NOTATION FOR THE STATEMENTS ON THE POINTS AND ON THE REPRESENTATION.      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Shared pieces. A POINT: a ring homomorphism x of the trace ring into a    *)
(* complete discrete valuation ring a of characteristic 0 with finite        *)
(* residue field in which p is not a unit (the shape of the pointwise        *)
(* schemas). The clauses on a representation are written once for            *)
(* a ring rg and a wrapper w of the operators: over a point rg = "a" and     *)
(* w s = "(x s)"; over a ring of operators rg = the ring and w s = s.        *)
(* ------------------------------------------------------------------------- *)

let mlrep_point_at gn pty =
  "DVR (a:" ^ pty ^ " ring) /\\ maximal_ideal a j /\\ " ^
  "adically_complete a j /\\ " ^
  "FINITE(ring_carrier(quotient_ring a j)) /\\ ring_char a = 0 /\\ " ^
  "ring_of_num a p IN j /\\ " ^
  "ring_homomorphism (" ^ mlrep_tr gn ^ ",a) (x:" ^ mlrep_e ^ "->" ^ pty ^
  ")";;

(* the twisted trace at l: <d> T_l for every class d with d d l in H *)
let mlrep_tw_side gn d l = d ^ " IN " ^ mlrep_un ^ " /\\ " ^
  mlrep_m3 d d (mlrep_cl l) ^ " IN " ^ mlrep_hq gn;;

let mlrep_traces gn rg w rho =
  "(!l v m f d. prime l /\\ ~(l IN sp) /\\ ~(l divides " ^ mlrep_lv ^
  ") /\\ valuation_lies_over qb (v,m) l /\\ is_frobenius_at " ^ mlrep_q0 ^
  " I (v,m) l f /\\ " ^ mlrep_tw_side gn "d" "l" ^
  " ==> ring_matrix_trace " ^ rg ^ " (" ^ rho ^ " f) = ring_mul " ^ rg ^
  " " ^ w (mlrep_hop gn "INR d") ^ " " ^ w (mlrep_hop gn "INL l") ^
  " /\\ ring_matrix_det " ^ rg ^ " (" ^ rho ^ " f) = ring_of_num " ^ rg ^
  " l)";;

(* the hypotheses on an inertia element sg at a prime q of the set qs: it    *)
(* raises the q-th roots of unity to the power u, u = 1 modulo L DIV q       *)
let mlrep_inertia_core qs =
  "q IN " ^ qs ^ " /\\ valuation_lies_over qb (v,m) q /\\ " ^
  "sg IN group_carrier(inertia_group " ^ mlrep_q0 ^
  " I (subring_generated qb v) m) /\\ " ^
  "(u == 1) (mod (" ^ mlrep_lv ^ " DIV q)) /\\ " ^
  "(!z. z IN ring_carrier qb /\\ ring_pow qb z q = ring_1 qb " ^
  "==> sg z = ring_pow qb z u)";;

(* with the class d: <d> is the inverse square root of the diamond of u *)
let mlrep_inertia_side gn qs =
  mlrep_inertia_core qs ^ " /\\ d IN " ^ mlrep_un ^ " /\\ " ^
  mlrep_m3 "d" "d" (mlrep_cl "u") ^ " IN " ^ mlrep_hq gn;;

let mlrep_minus rg m s =
  "(ring_matrix_add " ^ rg ^ " (" ^ m ^ ") (ring_matrix_scalar " ^ rg ^
  " (ring_neg " ^ rg ^ " " ^ s ^ ")))";;

let mlrep_zero rg = "ring_matrix_scalar " ^ rg ^ " (ring_0 " ^ rg ^ ")";;

(* REL1, REL2: the relations of the twisted representation *)
let mlrep_rel1 gn rg w rho =
  "(!q v m sg u d. " ^ mlrep_inertia_side gn (mlrep_vq gn) ^
  " ==> ring_matrix_mul " ^ rg ^ " " ^
  mlrep_minus rg (rho ^ " sg") (w (mlrep_hop gn "INR d")) ^ " " ^
  mlrep_minus rg (rho ^ " sg")
    (w (mlrep_hop gn ("INR " ^ mlrep_m2 "d" (mlrep_cl "u")))) ^
  " = " ^ mlrep_zero rg ^ ")";;

let mlrep_rel2 gn rg w rho =
  "(!q v m fq sg u d w e. " ^ mlrep_inertia_side gn "Q" ^ " /\\ " ^
  "is_frobenius_at " ^ mlrep_q0 ^ " I (v,m) q fq /\\ " ^
  "(w == q) (mod (" ^ mlrep_lv ^ " DIV q)) /\\ " ^
  "(!z. z IN ring_carrier qb /\\ ring_pow qb z q = ring_1 qb " ^
  "==> fq z = ring_pow qb z w) /\\ e IN " ^ mlrep_un ^ " /\\ " ^
  mlrep_m3 "e" "e" (mlrep_cl "w") ^ " IN " ^ mlrep_hq gn ^
  " ==> ring_matrix_mul " ^ rg ^ " " ^
  mlrep_minus rg (rho ^ " fq")
    ("(ring_mul " ^ rg ^ " " ^ w (mlrep_hop gn "INR e") ^ " " ^
     w (mlrep_hop gn "INL q") ^ ")") ^ " " ^
  mlrep_minus rg (rho ^ " sg")
    (w (mlrep_hop gn ("INR " ^ mlrep_m2 "d" (mlrep_cl "u")))) ^
  " = " ^ mlrep_zero rg ^ ")";;

(* R2U, R2PU: r6's (R2), (R2+) for the untwisted representation *)
let mlrep_r2u gn rg rho =
  "(!q v m sg u. " ^ mlrep_inertia_core (mlrep_vq gn) ^
  " ==> ring_matrix_mul " ^ rg ^ " " ^
  mlrep_minus rg (rho ^ " sg") ("(ring_1 " ^ rg ^ ")") ^ " " ^
  mlrep_minus rg (rho ^ " sg") (mlrep_hop gn ("INR " ^ mlrep_cl "u")) ^
  " = " ^ mlrep_zero rg ^ ")";;

let mlrep_r2pu gn rg rho =
  "(!q v m fq sg u. " ^ mlrep_inertia_core "Q" ^ " /\\ " ^
  "is_frobenius_at " ^ mlrep_q0 ^ " I (v,m) q fq" ^
  " ==> ring_matrix_mul " ^ rg ^ " " ^
  mlrep_minus rg (rho ^ " fq") (mlrep_hop gn "INL q") ^ " " ^
  mlrep_minus rg (rho ^ " sg") (mlrep_hop gn ("INR " ^ mlrep_cl "u")) ^
  " = " ^ mlrep_zero rg ^ ")";;

let mlrep_unip gn rg rho =
  "(!q. prime q /\\ q divides N /\\ ~(q EXP 2 divides N) /\\ ~(q = p)" ^
  (if gn then " /\\ ~(q IN Tp)" else "") ^
  " ==> galois_rep_unipotent_on_inertia_at " ^ mlrep_q0 ^ " I " ^ rg ^ " " ^
  rho ^ " q)";;

let mlrep_wx s = "(x " ^ s ^ ")";;
let mlrep_wi (s:string) = s;;


(* ------------------------------------------------------------------------- *)
(* The pointwise schemas at the points of the Hecke algebra of Gamma_0 of    *)
(* level m away from the set s, at the prime p (the antecedents of           *)
(* POINTS_ES0_GALOIS_REP_DESCENT, POINTS_ES4_UNIPOTENT_ON_INERTIA_AT and     *)
(* POINTS_ES3_FLAT_AT at HA = gamma0_hecke_algebra m s, Ttl = mlt1_ttl m s,  *)
(* in the letters of ML_T1_RHO of FLT/ml_aut_t1.ml). pty = the type of       *)
(* the rings a of the points; the rings b of ES0 have the type C.            *)
(* ------------------------------------------------------------------------- *)

let mlrep_es_hyps pty m s =
  "DVR (a:" ^ pty ^ " ring) /\\ maximal_ideal a j /\\ " ^
  "adically_complete a j /\\ FINITE(ring_carrier(quotient_ring a j)) /\\ " ^
  "ring_char a = 0 /\\ ring_of_num a p IN j /\\ " ^
  "ring_homomorphism (gamma0_hecke_algebra (" ^ m ^ ") (" ^ s ^ "),a) chi " ^
  "/\\ (!l. ev l = chi (mlt1_ttl (" ^ m ^ ") (" ^ s ^ ") l))";;

let mlrep_es_traces rg rho m s rhs =
  "(!l v m f. prime l /\\ ~(l divides (" ^ m ^ ")) /\\ ~(l IN (" ^ s ^
  ")) /\\ valuation_lies_over qb (v,m) l /\\ is_frobenius_at " ^ mlrep_q0 ^
  " I (v,m) l f ==> ring_matrix_trace " ^ rg ^ " (" ^ rho ^
  " f) = " ^ rhs ^ " /\\ ring_matrix_det " ^ rg ^ " (" ^ rho ^
  " f) = ring_of_num " ^ rg ^ " l)";;
let mlrep_es0 pty m s =
  "(!(a:" ^ pty ^ " ring) j ev chi. " ^ mlrep_es_hyps pty m s ^
  " ==> (?(b:C ring) hh jb (rc:(A->A)->C^2^2). " ^
  "ring_homomorphism (a,b) hh /\\ " ^
  "(!y. y IN ring_carrier a /\\ hh y = ring_0 b ==> y = ring_0 a) /\\ " ^
  "(!y. y IN ring_carrier a /\\ ring_unit b (hh y) ==> ring_unit a y) /\\ " ^
  "finite_algebra (a,b) hh /\\ DVR b /\\ maximal_ideal b jb /\\ " ^
  "adically_complete b jb /\\ " ^
  "FINITE(ring_carrier(quotient_ring b jb)) /\\ ring_char b = 0 /\\ " ^
  "galois_rep_adic " ^ mlrep_q0 ^ " I b jb rc /\\ " ^
  mlrep_es_traces "b" "rc" m s "hh (ev l)" ^ " /\\ " ^
  "(!l. prime l /\\ ~(l divides (" ^ m ^ ")) /\\ ~(l = p) " ^
  "==> galois_rep_unramified_at " ^ mlrep_q0 ^
  " I (general_linear_group b) rc l)))";;

let mlrep_es4 pty m s =
  "(!(a:" ^ pty ^ " ring) j ev chi. " ^ mlrep_es_hyps pty m s ^
  " ==> (!(rho:(A->A)->" ^ pty ^ "^2^2). " ^
  "galois_rep_adic " ^ mlrep_q0 ^ " I a j rho /\\ " ^
  mlrep_es_traces "a" "rho" m s "ev l" ^
  " ==> (!q. prime q /\\ q divides (" ^ m ^ ") /\\ ~(q EXP 2 divides (" ^ m ^
  ")) /\\ ~(q = p) ==> galois_rep_unipotent_on_inertia_at " ^ mlrep_q0 ^
  " I a rho q)))";;

let mlrep_es3 pty m s =
  "(!(a:" ^ pty ^ " ring) j ev chi. " ^ mlrep_es_hyps pty m s ^
  " ==> (!(rho:(A->A)->" ^ pty ^ "^2^2). " ^
  "galois_rep_adic " ^ mlrep_q0 ^ " I a j rho /\\ " ^
  "galois_rep_absolutely_irreducible " ^ mlrep_q0 ^
  " I (quotient_ring a j) (\\s. ring_matrix_map (ring_coset a j) (rho s))" ^
  " /\\ " ^ mlrep_es_traces "a" "rho" m s "ev l" ^
  " ==> ~(p divides (" ^ m ^ ")) ==> galois_rep_flat_at " ^ mlrep_q0 ^
  " I a j rho p))";;

(* the type of the rings of the points of the trace ring (the type of the    *)
(* rings A i of ISLOCALRING_EXISTS_FIN_POINTS_DVR_IINF_KER_EQ_BOT at the     *)
(* trace ring) and the level and the set of the twisted points               *)
let mlrep_pt = "((" ^ mlrep_e ^ "->bool)#(" ^ mlrep_e ^ "->bool)->bool)";;
let mlrep_lvp = mlrep_lv ^ " * nproduct vp (\\v. v)";;
let mlrep_spq = "sp UNION Q";;

(* the set in which the sets vp of the twisted levels lie *)
let mlrep_vqs gn = if gn then "Tp UNION Q" else "Q";;
let mlrep_schemas gn pty (l:(string->string->string->string) list) =
  "(!vp. vp SUBSET " ^ mlrep_vqs gn ^ " ==> " ^
  String.concat " /\\ " (map (fun f -> f pty mlrep_lvp mlrep_spq) l) ^ ")";;

(* A point of the ring Trp. *)
let mlrep_point_p_at pty =
  "DVR (a:" ^ pty ^ " ring) /\\ maximal_ideal a j /\\ " ^
  "adically_complete a j /\\ " ^
  "FINITE(ring_carrier(quotient_ring a j)) /\\ ring_char a = 0 /\\ " ^
  "ring_of_num a p IN j /\\ " ^
  "ring_homomorphism (" ^ mlrep_trp () ^ ",a) (x:" ^ mlrep_e ^ "->" ^ pty ^
  ")";;


(* ========================================================================= *)
(* RELATIONS BETWEEN MATRICES BY JOINTLY INJECTIVE POINTS.                   *)
(* ========================================================================= *)

let MLREP_MATRIX_EQ_OF_POINTS = prove
 (`!(tr:E ring) (Ai:num->X ring) (chi:num->E->X) n (m1:E^2^2) m2.
        (!i. i < n ==> ring_homomorphism (tr,Ai i) (chi i)) /\
        (!x. x IN ring_carrier tr /\ (!i. i < n ==> chi i x = ring_0 (Ai i))
             ==> x = ring_0 tr) /\
        ring_matrix tr m1 /\ ring_matrix tr m2 /\
        (!i. i < n
             ==> ring_matrix_map (chi i) m1 = ring_matrix_map (chi i) m2)
        ==> m1 = m2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CART_EQ] THEN
  X_GEN_TAC `a:num` THEN STRIP_TAC THEN X_GEN_TAC `b:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(m1:E^2^2)$a$b IN ring_carrier tr /\ (m2:E^2^2)$a$b IN ring_carrier tr`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `tr:E ring` (MESON[RING_SUB_EQ_0]
   `!r x y:E. x IN ring_carrier r /\ y IN ring_carrier r /\
              ring_sub r x y = ring_0 r ==> x = y`)) THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_SUB] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (tr:E ring,(Ai:num->X ring) i) ((chi:num->E->X) i)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(chi:num->E->X) i ((m1:E^2^2)$a$b) = chi i ((m2:E^2^2)$a$b)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `i < (n:num)`) o check
     (fun th -> can (find_term (fun t ->
        is_const t && fst(dest_const t) = "ring_matrix_map")) (concl th)))
    THEN
    DISCH_THEN(MP_TAC o AP_TERM `\m:X^2^2. m$a$b`) THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
   `ring_homomorphism (tr:E ring,(Ai:num->X ring) i) ((chi:num->E->X) i)`)]
  THEN
  MATCH_MP_TAC RING_SUB_REFL THEN
  MATCH_MP_TAC(ISPECL [`tr:E ring`; `(Ai:num->X ring) i`;
                       `(chi:num->E->X) i`] RING_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[]);;

let MLREP_RELATION_OF_POINTS = prove
 (`!(tr:E ring) (Ai:num->X ring) (chi:num->E->X) n (m1:E^2^2) (m2:E^2^2)
    s1 s2.
        (!i. i < n ==> ring_homomorphism (tr,Ai i) (chi i)) /\
        (!x. x IN ring_carrier tr /\ (!i. i < n ==> chi i x = ring_0 (Ai i))
             ==> x = ring_0 tr) /\
        ring_matrix tr m1 /\ ring_matrix tr m2 /\
        s1 IN ring_carrier tr /\ s2 IN ring_carrier tr /\
        (!i. i < n
             ==> ring_matrix_mul (Ai i)
                  (ring_matrix_add (Ai i) (ring_matrix_map (chi i) m1)
                    (ring_matrix_scalar (Ai i) (ring_neg (Ai i) (chi i s1))))
                  (ring_matrix_add (Ai i) (ring_matrix_map (chi i) m2)
                    (ring_matrix_scalar (Ai i) (ring_neg (Ai i) (chi i s2)))) =
                 ring_matrix_scalar (Ai i) (ring_0 (Ai i)))
        ==> ring_matrix_mul tr
             (ring_matrix_add tr m1 (ring_matrix_scalar tr (ring_neg tr s1)))
             (ring_matrix_add tr m2 (ring_matrix_scalar tr (ring_neg tr s2))) =
            ring_matrix_scalar tr (ring_0 tr)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_neg tr (s1:E) IN ring_carrier tr /\
    ring_neg tr (s2:E) IN ring_carrier tr`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix tr (ring_matrix_scalar tr (ring_neg tr s1):E^2^2) /\
    ring_matrix tr (ring_matrix_scalar tr (ring_neg tr s2):E^2^2)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_SCALAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix tr
     (ring_matrix_add tr (m1:E^2^2)
       (ring_matrix_scalar tr (ring_neg tr s1))) /\
    ring_matrix tr
     (ring_matrix_add tr (m2:E^2^2)
       (ring_matrix_scalar tr (ring_neg tr s2)))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_ADD]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`tr:E ring`; `Ai:num->X ring`; `chi:num->E->X`; `n:num`;
    `ring_matrix_mul tr
      (ring_matrix_add tr (m1:E^2^2)
        (ring_matrix_scalar tr (ring_neg tr s1)))
      (ring_matrix_add tr (m2:E^2^2)
        (ring_matrix_scalar tr (ring_neg tr s2)))`;
    `ring_matrix_scalar (tr:E ring) (ring_0 tr):E^2^2`]
   MLREP_MATRIX_EQ_OF_POINTS) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_ADD; RING_MATRIX_SCALAR;
               RING_NEG; RING_0] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (tr:E ring,(Ai:num->X ring) i) ((chi:num->E->X) i)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ISPECL [`tr:E ring`; `(Ai:num->X ring) i`;
                       `(chi:num->E->X) i`] RING_MATRIX_MAP_MUL;
               ISPECL [`tr:E ring`; `(Ai:num->X ring) i`;
                       `(chi:num->E->X) i`] RING_MATRIX_MAP_ADD;
               ISPECL [`tr:E ring`; `(Ai:num->X ring) i`;
                       `(chi:num->E->X) i`] RING_MATRIX_MAP_SCALAR;
               RING_MATRIX_ADD; RING_MATRIX_SCALAR; RING_NEG; RING_0] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG (ASSUME
    `ring_homomorphism (tr:E ring,(Ai:num->X ring) i) ((chi:num->E->X) i)`);
   MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
    `ring_homomorphism (tr:E ring,(Ai:num->X ring) i) ((chi:num->E->X) i)`)]);;

(* ========================================================================= *)
(* THE BASE CHANGE OF A REPRESENTATION ALONG A LOCAL POINT.                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let rho be adic over a local ring tr with residue map pT and residual     *)
(* representation rb (absolutely irreducible), and x : tr -> a a local       *)
(* homomorphism into a local ring with maximal ideal j. Then the base change *)
(* of rho along x is adic over (a,j) and residually absolutely irreducible;  *)
(* rho has its matrices over tr (the steps of POINTS_ES3_FLAT_AT at one      *)
(* point).                                                                   *)
(* ------------------------------------------------------------------------- *)

let MLREP_POINT_BASE_CHANGE = prove
 (`!(qb:A ring) (k:K ring) (tr:E ring) (pT:E->K) (a:P ring) j (x:E->P)
    (rho:(A->A)->E^2^2) (rb:(A->A)->K^2^2).
        residue_map (tr,k) pT /\ ring_homomorphism (tr,a) x /\
        local_ring a /\ maximal_ideal a j /\
        (!t. t IN ring_carrier tr /\ ring_unit a (x t) ==> ring_unit tr t) /\
        galois_rep_adic (subfield_generated qb {},qb) I
          tr (ring_kernel (tr,k) pT) rho /\
        group_homomorphism
         (galois_group(subfield_generated qb {},qb) I,
          general_linear_group k) rb /\
        galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I
          k rb /\
        (!s. s IN group_carrier(galois_group(subfield_generated qb {},qb) I)
             ==> ring_matrix_map pT (rho s) = rb s)
        ==> galois_rep_adic (subfield_generated qb {},qb) I a j
              (\ga. ring_matrix_map x (rho ga)) /\
            galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I
              (quotient_ring a j)
              (\s. ring_matrix_map (ring_coset a j)
                     (ring_matrix_map x (rho s))) /\
            (!ga. ga IN group_carrier
                       (galois_group(subfield_generated qb {},qb) I)
                 ==> ring_matrix tr (rho ga))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `maximal_ideal tr (ring_kernel (tr:E ring,k:K ring) pT)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RESIDUE_MAP_MAXIMAL_IDEAL THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated qb {},qb) (I:A->A),
      general_linear_group (tr:E ring)) (rho:(A->A)->E^2^2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `galois_rep_adic (subfield_generated qb {},qb) (I:A->A)
        (tr:E ring) (ring_kernel (tr,k:K ring) pT)
        (rho:(A->A)->E^2^2)` THEN
    SIMP_TAC[galois_rep_adic];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_kernel (tr:E ring,k:K ring) pT ==> (x:E->P) t IN j`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:P ring`; `j:P->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; ring_kernel] THEN
    X_GEN_TAC `t:E` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`tr:E ring`; `a:P ring`; `x:E->P`]
        RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`tr:E ring`; `k:K ring`; `pT:E->K`; `t:E`]
      RESIDUE_MAP_UNIT) THEN
    ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
      `tr:E ring`; `ring_kernel (tr:E ring,k:K ring) pT`; `a:P ring`;
      `j:P->bool`; `x:E->P`; `rho:(A->A)->E^2^2`]
     GALOIS_REP_ADIC_BASE_CHANGE) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; SUBSET; FORALL_IN_IMAGE];
    MATCH_MP_TAC(ISPECL
     [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
      `tr:E ring`; `ring_kernel (tr:E ring,k:K ring) pT`; `a:P ring`;
      `j:P->bool`; `x:E->P`; `rho:(A->A)->E^2^2`]
     GALOIS_REP_RESIDUAL_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL
     [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
      `tr:E ring`; `k:K ring`; `pT:E->K`; `rho:(A->A)->E^2^2`;
      `rb:(A->A)->K^2^2`]
     GALOIS_REP_RESIDUE_MAP_QUOTIENT_ABSOLUTELY_IRREDUCIBLE) THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC
     `group_homomorphism
       (galois_group(subfield_generated qb {},qb) (I:A->A),
        general_linear_group (tr:E ring)) (rho:(A->A)->E^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[]]);;

(* ========================================================================= *)
(* THE REPRESENTATION: NOTATION FOR THE CLAUSES AND FOR THE STATEMENTS ON    *)
(* THE POINTS THAT THE THEOREMS BELOW REST ON.                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The clauses of the twisted representation rho over the trace ring, for a  *)
(* residue map pT of it. at_p = "" (no clause at p), "galois_rep_flat_at"    *)
(* or "galois_rep_strict_ordinary_at".                                       *)
(* ------------------------------------------------------------------------- *)

let mlrep_adic gn = "galois_rep_adic " ^ mlrep_q0 ^ " I " ^ mlrep_tr gn ^
  " (ring_kernel (" ^ mlrep_tr gn ^ ",k) pT) rho";;
let mlrep_resid = "(!s. s IN group_carrier " ^ mlrep_gq ^
  " ==> ring_matrix_map pT (rho s) = rb s)";;
let mlrep_detcyc gn = "galois_rep_det_cyclotomic " ^ mlrep_q0 ^ " I " ^
  mlrep_tr gn ^ " (ring_kernel (" ^ mlrep_tr gn ^ ",k) pT) rho p";;
let mlrep_atp gn at_p = at_p ^ " " ^ mlrep_q0 ^ " I " ^ mlrep_tr gn ^
  " (ring_kernel (" ^ mlrep_tr gn ^ ",k) pT) rho p";;
let mlrep_unram rg rho = "(!l. prime l /\\ ~(l divides " ^ mlrep_lv ^
  ") /\\ ~(l = p) ==> galois_rep_unramified_at " ^ mlrep_q0 ^
  " I (general_linear_group " ^ rg ^ ") " ^ rho ^ " l)";;

let mlrep_rep_body gn at_p =
  mlrep_adic gn ^ " /\\ " ^ mlrep_resid ^ " /\\ " ^
  mlrep_traces gn (mlrep_tr gn) mlrep_wi "rho" ^ " /\\ " ^
  mlrep_unram (mlrep_tr gn) "rho" ^ " /\\ " ^ mlrep_detcyc gn ^ " /\\ " ^
  (if at_p = "" then "" else mlrep_atp gn at_p ^ " /\\ ") ^
  mlrep_unip gn (mlrep_tr gn) "rho" ^ " /\\ " ^
  mlrep_rel1 gn (mlrep_tr gn) mlrep_wi "rho" ^ " /\\ " ^
  mlrep_rel2 gn (mlrep_tr gn) mlrep_wi "rho";;

let mlrep_rep_clauses gn at_p =
  "?rho:(A->A)->" ^ mlrep_e ^ "^2^2. " ^ mlrep_rep_body gn at_p;;

let mlrep_cj_hyps =
  "(cj:A->A) IN group_carrier " ^ mlrep_gq ^ " /\\ " ^
  "group_mul " ^ mlrep_gq ^ " cj cj = group_id " ^ mlrep_gq ^ " /\\ " ^
  "ring_matrix_det k ((rb:(A->A)->K^2^2) cj) = ring_neg k (ring_1 k)";;

(* NEWP: every point of the trace ring carries a normalized newform of a     *)
(* level divisible by p exactly once (the clause on the points of            *)
(* ML_ATP_SPLIT_STRICT of FLT/ml_p_split.ml at Sp = sp UNION Q, with         *)
(* the twisted traces).                                                      *)
let mlrep_newp gn pty =
  "(!(a:" ^ pty ^ " ring) j (x:" ^ mlrep_e ^ "->" ^ pty ^ "). " ^
  mlrep_point_at gn pty ^
  " ==> ?M (f:complex->complex) (io:complex->" ^ pty ^ "). " ^
  "~(M = 0) /\\ newform M 2 f /\\ qcoefficient (&1) f 1 = Cx(&1) /\\ " ^
  "p divides M /\\ ~(p EXP 2 divides M) /\\ " ^
  "(!q. prime q /\\ q divides M ==> q IN sp UNION Q) /\\ " ^
  "ring_homomorphism (subring_generated complex_ring " ^
  "{qcoefficient (&1) f qg | qg | prime qg /\\ ~(qg divides M) /\\ " ^
  "~(qg IN (sp UNION Q) DIFF {p})},a) io /\\ " ^
  "(!l d. prime l /\\ ~(l IN sp) /\\ ~(l divides " ^ mlrep_lv ^ ") /\\ " ^
  mlrep_tw_side gn "d" "l" ^
  " ==> io (qcoefficient (&1) f l) = ring_mul a (x " ^ mlrep_hop gn "INR d" ^
  ") (x " ^ mlrep_hop gn "INL l" ^ ")))";;

(* The statement on the twisted point of a point of the trace ring (points   *)
(* with rings of type pty), and its conclusion.                              *)
let mlrep_twist_concl pty =
  "?vp (y:((complex->complex)->complex->complex)->" ^ pty ^ "). " ^
  "vp SUBSET Tp UNION Q /\\ " ^
  "(!v. v IN vp ==> ?c. c IN " ^ mlrep_un ^ " /\\ " ^
  "(c == &1) (mod &(" ^ mlrep_lv ^ " DIV v)) /\\ " ^
  "~(x " ^ mlrep_hop true "INR c" ^ " = ring_1 a)) /\\ " ^
  "ring_homomorphism (gamma0_hecke_algebra (" ^ mlrep_lv ^
  " * nproduct vp (\\v. v)) (sp UNION Q),a) y /\\ " ^
  "(!l d. prime l /\\ ~(l IN sp) /\\ ~(l divides " ^ mlrep_lv ^ ") /\\ " ^
  mlrep_tw_side true "d" "l" ^
  " ==> y (heckerest (" ^ mlrep_lv ^ " * nproduct vp (\\v. v)) " ^
  "(hecke l 2)) = ring_mul a (x " ^ mlrep_hop true "INR d" ^ ") (x " ^
  mlrep_hop true "INL l" ^ "))";;
let mlrep_stm_twist pty =
  "!" ^ mlrep_binders true ^ " (a:" ^ pty ^ " ring) j (x:" ^ mlrep_e ^
  "->" ^ pty ^ "). " ^
  mlrep_setting true ^ " /\\ " ^ mlrep_point_at true pty ^
  " ==> " ^ mlrep_twist_concl pty;;

(* The statement on the relations at a point of the ring Trp, its           *)
(* hypotheses on the point and the representation, and its conclusion.      *)
let mlrep_pw_hyps pty =
  mlrep_point_p_at pty ^ " /\\ " ^
  "galois_rep_adic " ^ mlrep_q0 ^ " I a j rho /\\ " ^
  "galois_rep_absolutely_irreducible " ^ mlrep_q0 ^ " I (quotient_ring a j) " ^
  "(\\s. ring_matrix_map (ring_coset a j) (rho s)) /\\ " ^
  mlrep_traces true "a" mlrep_wx "rho";;
let mlrep_pw_concl () =
  mlrep_rel1 true "a" mlrep_wx "rho" ^ " /\\ " ^
  mlrep_rel2 true "a" mlrep_wx "rho";;
let mlrep_stm_pw pty =
  "!" ^ mlrep_binders true ^ " (a:" ^ pty ^ " ring) j (x:" ^ mlrep_e ^
  "->" ^ pty ^ ") (rho:(A->A)->" ^ pty ^ "^2^2). " ^
  mlrep_setting true ^ " /\\ " ^ mlrep_pw_hyps pty ^
  " ==> " ^ mlrep_pw_concl ();;

(* A term parsed under the flag (f builds its text), and the way back: a    *)
(* theorem with the variables tt, hop, hco made a theorem on the Hecke      *)
(* ring and operators.                                                      *)
let mlrep_abs_tm (f:unit->string) =
  mlrep_abstract := true;
  let s = try f() with e -> (mlrep_abstract := false; raise e) in
  mlrep_abstract := false; mlrep_parse s;;
let mlrep_tt_v = mlrep_abs_tm (fun () -> mlrep_tt true)
and mlrep_hop_v = rator(mlrep_abs_tm (fun () -> mlrep_hop true "(t:num+int)"))
and mlrep_hco_v = rator(mlrep_abs_tm (fun () -> mlrep_hco true "(c:R)"));;
let MLREP_CONC th =
  CONV_RULE(DEPTH_CONV BETA_CONV)
   (INST [mlrep_parse (mlrep_tt true),mlrep_tt_v;
          mlrep_parse ("(\\t. " ^ mlrep_hop true "t" ^ ")"),mlrep_hop_v;
          mlrep_parse ("(\\c. " ^ mlrep_hco true "c" ^ ")"),mlrep_hco_v] th);;

(* ========================================================================= *)
(* SMALL LEMMAS FOR THE CORE.                                                *)
(* ========================================================================= *)

(* The class of a prime not dividing M is a unit class. *)

let MLREP_PRIME_UNIT_CLASS = prove
 (`!M l. prime l /\ ~(l divides M)
         ==> &l rem &M IN group_carrier(unit_group(integer_mod_ring M))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
              INTEGER_MOD_RING_CARRIER_REM; INT_COPRIME_LREM] THEN
  REWRITE_TAC[GSYM num_coprime] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ]);;

(* Membership in the set gs of the generators of the trace ring. *)

let MLREP_IN_GS = prove
 (mlrep_parse
   ("(!d. INR d IN " ^ mlrep_gs ^ " <=> d IN " ^ mlrep_un ^ ") /\\ " ^
    "(!l. INL l IN " ^ mlrep_gs ^ " <=> " ^
    "prime l /\\ ~(l IN sp) /\\ ~(l divides " ^ mlrep_lv ^
    ") \\/ l IN Q)"),
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; injectivity "sum";
              distinctness "sum"; GSYM(distinctness "sum")] THEN
  SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* In a local ring with residue field of characteristic not 2, two elements  *)
(* that reduce to 1 and have the same square up to a common factor (a a b =  *)
(* 1 = a' a' b) are equal.                                                   *)
(* ------------------------------------------------------------------------- *)

let MLREP_DIAMOND_ROOT_UNIQUE = prove
 (`!(tr:E ring) (k:K ring) (pT:E->K) a a' b.
        residue_map (tr,k) pT /\ ~(ring_of_num k 2 = ring_0 k) /\
        a IN ring_carrier tr /\ a' IN ring_carrier tr /\
        b IN ring_carrier tr /\
        pT a = ring_1 k /\ pT a' = ring_1 k /\
        ring_mul tr (ring_mul tr a a) b = ring_1 tr /\
        ring_mul tr (ring_mul tr a' a') b = ring_1 tr
        ==> a = a'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (tr:E ring,k:K ring) pT` ASSUME_TAC THENL
   [UNDISCH_TAC `residue_map (tr:E ring,k:K ring) pT` THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tr:E ring`; `k:K ring`; `pT:E->K`; `ring_add tr a a':E`]
    RESIDUE_MAP_UNIT) THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD (ASSUME
    `ring_homomorphism (tr:E ring,k:K ring) pT`)] THEN
  SUBGOAL_THEN `ring_add k (ring_1 k) (ring_1 k):K = ring_of_num k 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 = SUC(SUC 0)`; ring_of_num] THEN
    SIMP_TAC[RING_ADD_LZERO; RING_1; RING_ADD_SYM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:E` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`tr:E ring`; `a:E`; `a':E`; `b:E`; `u:E`] (RING_RULE
   `!r (a:E) a' b u.
        a IN ring_carrier r /\ a' IN ring_carrier r /\
        b IN ring_carrier r /\ u IN ring_carrier r /\
        ring_mul r (ring_mul r a a) b = ring_1 r /\
        ring_mul r (ring_mul r a' a') b = ring_1 r /\
        ring_mul r (ring_add r a a') u = ring_1 r
        ==> a = a'`)) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE THREE TEXTS ON THE POINTS OF THE HECKE ALGEBRAS AS THEOREMS.          *)
(*                                                                           *)
(* A TEXT is one of the pointwise schemas ES0, ES4, ES3 above (the           *)
(* statements on the points of gamma0_hecke_algebra m s that the theorems on *)
(* the points take as antecedents), in any spelling: a point                 *)
(* chi into a complete discrete valuation ring a has a Galois representation *)
(* over a finite extension b of a (ES0, the existence text), every adic      *)
(* representation over a with the traces of the point is unipotent on        *)
(* inertia at the primes that divide m exactly once (ES4, the unipotent      *)
(* text), and flat at p when p does not divide m and it is residually        *)
(* absolutely irreducible (ES3, the flat text). They are theorems:           *)
(* MG_ES0_OF_G1_LEVEL, MG_ES4_UNIPOTENT_ON_INERTIA_AT, MG_PA_FLAT, for a     *)
(* field qb with qbar_setting qb, a prime p (odd for the flat text), a       *)
(* finite set s that holds p and the primes of m.                            *)
(*                                                                           *)
(* The statements of the files that load this one write a text in three      *)
(* ways: the Hecke operators as heckerest m (hecke l 2) (the letters of the  *)
(* three theorems), as the same term under an unreduced abstraction, or as   *)
(* mlt1_ttl m s l (the letters of this file); and in three shapes: at one    *)
(* level, closed over the levels (!N sp. FINITE sp /\ p IN sp /\ (!q. prime  *)
(* q /\ q divides N ==> q IN sp) ==> text), or as a clause over the twisted  *)
(* levels of a Taylor-Wiles set. This section gives each of them as a        *)
(* theorem:                                                                  *)
(*                                                                           *)
(*   mlrep_closed_fact cf   for a closed form cf: |- qbar_setting qb /\      *)
(*                          prime p ==> cf (the flat text: /\ ~(p = 2)),     *)
(*                          the rings b on num->P for the type P of the      *)
(*                          rings of the points;                             *)
(*   mlrep_point_fact t     for a text t at a level m and a set s:           *)
(*                          |- the same /\ FINITE s /\ p IN s /\ (!q. prime  *)
(*                          q /\ q divides m ==> q IN s) ==> t;              *)
(*   mlrep_closed_from, mlrep_point_from   the same with the conditions      *)
(*                          taken from a list of theorems;                   *)
(*   MLREP_SCHEMAS          under the setting of a Taylor-Wiles level, the   *)
(*                          three texts at every twisted level               *)
(*                          cohcarrier_tw_level N Q * nproduct vp (\v. v),   *)
(*                          vp inside Tp UNION Q, and the set sp UNION Q.    *)
(* ========================================================================= *)

let mlrep_text_has (s:string) (t:term) : bool =
  can (find_term (fun u -> is_const u && fst(dest_const u) = s)) t;;

(* 0 the existence text, 4 the unipotent text, 3 the flat text               *)
let mlrep_text_kind (t:term) : int =
  if mlrep_text_has "galois_rep_flat_at" t then 3
  else if mlrep_text_has "galois_rep_unipotent_on_inertia_at" t then 4
  else 0;;

(* ------------------------------------------------------------------------- *)
(* The functions of the texts as calls of the functions of                   *)
(* FLT/ml_aut_t1.ml (mlt1_text_tyin, mlt1_closed_of, mlt1_point_of,          *)
(* mlt1_closed_from, mlt1_point_from) at the theorem of the text: the        *)
(* existence text MG_ES0_OF_G1_LEVEL, the unipotent text                     *)
(* MG_ES4_UNIPOTENT_ON_INERTIA_AT, the flat text MG_PA_FLAT.                 *)
(* ------------------------------------------------------------------------- *)

let mlrep_text_tyin (t:term) : (hol_type * hol_type) list =
  mlt1_text_tyin t;;

let mlrep_text_prover (t:term) : thm =
  let k = mlrep_text_kind t in
  if k = 0 then MG_ES0_OF_G1_LEVEL
  else if k = 4 then MG_ES4_UNIPOTENT_ON_INERTIA_AT
  else MG_PA_FLAT;;

let mlrep_closed_from (pool:thm list) (cf:term) : thm =
  mlt1_closed_from (mlrep_text_prover cf) pool cf;;

(* ------------------------------------------------------------------------- *)
(* The clause of the Taylor-Wiles levels. Under the setting, Q is a finite   *)
(* set of primes and the elements of Tp UNION Q are primes that divide the   *)
(* level, so the primes of a twisted level divide the level                  *)
(* (MLREP_LEVEL_PRIMES) and lie in sp UNION Q (MLREP_LEVEL_SUPPORT);         *)
(* sp UNION Q is finite and holds p: the conditions of the three theorems    *)
(* at the twisted level. The rings b of the existence text are on num->PT,   *)
(* PT the type of the rings of the points of the trace ring.                 *)
(* ------------------------------------------------------------------------- *)

let mlrep_sch_pty =
  hd(snd(dest_type(type_of(mlrep_parse ("(a:" ^ mlrep_pt ^ " ring)")))));;

let mlrep_sch_bty = mk_fun_ty `:num` mlrep_sch_pty;;

let mlrep_sch_stm =
  inst [mlrep_sch_bty,`:C`] (mlrep_parse
   ("!" ^ mlrep_binders true ^ ". " ^ mlrep_setting true ^ " ==> " ^
    mlrep_schemas true mlrep_pt [mlrep_es0; mlrep_es4; mlrep_es3]));;

let mlrep_sch_texts =
  conjuncts(rand(snd(dest_forall(rand(snd(strip_forall mlrep_sch_stm))))));;

let mlrep_sch_mlt1 =
  mlrep_parse ("mlt1_ttl (" ^ mlrep_lvp ^ ") (" ^ mlrep_spq ^ ")")
and mlrep_sch_port =
  mlrep_parse ("\\l. heckerest (" ^ mlrep_lvp ^ ") (hecke l 2)");;

let mlrep_sch_port_of (t:term) : term =
  rand(concl(DEPTH_CONV BETA_CONV (subst [mlrep_sch_port,mlrep_sch_mlt1] t)));;

let mlrep_sch_bridge (t:term) : thm =
  let vs = fst(chop_list 4 (fst(strip_forall t))) in
  let chi = el 3 vs in
  let alh = mk_abs(`l:num`,mk_comb(chi,mk_comb(mlrep_sch_port,`l:num`))) in
  prove(mk_imp(mlrep_sch_port_of t,t),
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC vs THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [el 0 vs; el 1 vs; alh; chi] o
      check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[MLT1_TTL]);;

let mlrep_sch_bridges = map mlrep_sch_bridge mlrep_sch_texts;;

let MLREP_SCHEMAS = prove
 (mlrep_sch_stm,
  let lv = mlrep_parse mlrep_lv
  and lvp = mlrep_parse ("(" ^ mlrep_lvp ^ ")")
  and fvq = mlrep_parse
   ("FINITE ((Tp:num->bool) UNION Q) /\\ " ^
    "(!v. v IN Tp UNION Q ==> prime v /\\ v divides " ^ mlrep_lv ^ ")")
  and side = mlrep_parse
   ("FINITE ((sp:num->bool) UNION Q) /\\ p IN sp UNION Q /\\ " ^
    "(!q. prime q /\\ q divides " ^ mlrep_lvp ^ " ==> q IN sp UNION Q)") in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP MLREP_SETTING_BASIC th) THEN
                       STRIP_ASSUME_TAC th) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (Q:num->bool) /\ (!q. q IN Q ==> prime q)`
  (LABEL_TAC "twq") THENL
   [UNDISCH_TAC `tw_set (qb:A ring) (k:K ring) rb Sg p n Q` THEN
    REWRITE_TAC[tw_set] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN fvq (LABEL_TAC "fvq") THENL
   [ASM_REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{d:num | d divides N}` THEN
      ASM_SIMP_TAC[FINITE_DIVISORS; SUBSET; IN_ELIM_THM];
      X_GEN_TAC `v:num` THEN REWRITE_TAC[IN_UNION] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[IN_UNION]];
    ALL_TAC] THEN
  X_GEN_TAC `vp:num->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN side STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[FINITE_UNION];
      ASM_REWRITE_TAC[IN_UNION];
      X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`N:num`; `Q:num->bool`; `sp:num->bool`]
        MLREP_LEVEL_SUPPORT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN MATCH_MP_TAC] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [lv; `vp:num->bool`] MLREP_LEVEL_PRIMES) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_SUBSET THEN
          EXISTS_TAC `(Tp:num->bool) UNION Q` THEN ASM_REWRITE_TAC[];
          X_GEN_TAC `v:num` THEN DISCH_TAC THEN
          USE_THEN "fvq" (MATCH_MP_TAC o CONJUNCT2) THEN
          UNDISCH_TAC `(vp:num->bool) SUBSET Tp UNION Q` THEN
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC (el 0 mlrep_sch_bridges) THEN
    MP_TAC(ISPECL [`qb:A ring`; lvp; `(sp:num->bool) UNION Q`; `p:num`]
      (INST_TYPE [mlrep_sch_pty,`:P`] MG_ES0_OF_G1_LEVEL)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    MATCH_MP_TAC (el 1 mlrep_sch_bridges) THEN
    MP_TAC(ISPECL [`qb:A ring`; `p:num`; lvp; `(sp:num->bool) UNION Q`]
      (INST_TYPE [mlrep_sch_pty,`:P`] MG_ES4_UNIPOTENT_ON_INERTIA_AT)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    MATCH_MP_TAC (el 2 mlrep_sch_bridges) THEN
    MP_TAC(ISPECL [`qb:A ring`; `p:num`]
      (INST_TYPE [mlrep_sch_pty,`:P`] MG_PA_FLAT)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [lvp; `(sp:num->bool) UNION Q`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

(* ========================================================================= *)
(* THE CORE: THE TWISTED TRACES AND THE POINTS OF THE TRACE RING. The        *)
(* statements of this part have the Hecke ring and the operators as          *)
(* variables tt, hop, hco (the pieces of text under the flag); the theorems  *)
(* on the Hecke ring follow by MLREP_CONC.                                   *)
(* ========================================================================= *)

(* The binders of a statement in the variables tt, hop, hco. *)
let mlrep_abinders () =
  mlrep_binders true ^ " (tt:" ^ mlrep_e ^ " ring) (hop:num+int->" ^
  mlrep_e ^ ") (hco:R->" ^ mlrep_e ^ ")";;

(* The family of the points of the trace ring: jointly injective local       *)
(* homomorphisms chi i into complete discrete valuation rings Ai i, finite   *)
(* over r, each one a homomorphism of the larger ring Trp.                   *)
let mlrep_fam () =
  "(!i. i < nf ==> DVR((Ai:num->" ^ mlrep_pt ^ " ring) i) /\\ " ^
  "(?M. maximal_ideal (Ai i) M /\\ adically_complete (Ai i) M /\\ " ^
  "FINITE(ring_carrier(quotient_ring (Ai i) M))) /\\ " ^
  "ring_char(Ai i) = 0 /\\ ring_homomorphism(r,Ai i) (hA i) /\\ " ^
  "finite_algebra (r,Ai i) (hA i) /\\ " ^
  "(!c. c IN ring_carrier r /\\ ring_unit (Ai i) (hA i c) " ^
  "==> ring_unit r c) /\\ " ^
  "ring_homomorphism(" ^ mlrep_trp () ^ ",Ai i) (chi i) /\\ " ^
  "ring_homomorphism(" ^ mlrep_tr true ^ ",Ai i) (chi i) /\\ " ^
  "(!c. c IN ring_carrier r ==> chi i " ^ mlrep_hco true "c" ^
  " = hA i c) /\\ " ^
  "(!x. x IN ring_carrier " ^ mlrep_tr true ^
  " /\\ ring_unit (Ai i) (chi i x) ==> ring_unit " ^ mlrep_tr true ^
  " x)) /\\ " ^
  "(!x. x IN ring_carrier " ^ mlrep_tr true ^
  " /\\ (!i. i < nf ==> chi i x = ring_0 (Ai i)) ==> x = ring_0 " ^
  mlrep_tr true ^ ")";;

(* The twisted traces tl: in the trace ring, equal to <d> T_l for every      *)
(* class d with d d l in H, and reducing to the traces of rb.                *)
let mlrep_tlh () =
  "(!l. (tl:num->" ^ mlrep_e ^ ") l IN ring_carrier " ^ mlrep_tr true ^
  ") /\\ " ^
  "(!l d. prime l /\\ ~(l IN sp) /\\ ~(l divides " ^ mlrep_lv ^ ") /\\ " ^
  mlrep_tw_side true "d" "l" ^ " ==> tl l = ring_mul " ^ mlrep_tr true ^
  " " ^ mlrep_hop true "INR d" ^ " " ^ mlrep_hop true "INL l" ^ ") /\\ " ^
  "(!l v m f. prime l /\\ ~(l IN sp UNION Q) /\\ " ^
  "valuation_lies_over qb (v,m) l /\\ is_frobenius_at " ^ mlrep_q0 ^
  " I (v,m) l f ==> ring_matrix_trace k (rb f) = pT (tl l) /\\ " ^
  "ring_matrix_det k (rb f) = ring_of_num k l) /\\ " ^
  "(!l. prime l /\\ ~(l IN sp) /\\ ~(l divides " ^ mlrep_lv ^
  ") ==> ?d. " ^ mlrep_tw_side true "d" "l" ^ ")";;

(* The hypotheses of the core on the rings: the conclusions of MLREP_RING    *)
(* and MLREP_RING_TP (points of type PT), the trace ring reduced, and the    *)
(* residue map pT.                                                           *)
let mlrep_core_ring_hyps () =
  "(" ^ mlrep_setting true ^ ") /\\ (" ^ mlrep_ring_concl () ^ ") /\\ (" ^
  mlrep_ringtp_concl mlrep_pt ^ ") /\\ radical " ^ mlrep_tr true ^
  " {ring_0 " ^ mlrep_tr true ^ "} = {ring_0 " ^ mlrep_tr true ^
  "} /\\ " ^ mlrep_pt_hyps true;;

(* Terms of the core, in the variables tt, hop, hco. *)
let mlrep_ab s = mlrep_abs_tm (fun () -> s());;
let mlrep_tr_tm = mlrep_ab (fun () -> mlrep_tr true)
and mlrep_trp_tm = mlrep_ab (fun () -> mlrep_trp ())
and mlrep_hcol_tm = mlrep_ab (fun () -> "(\\c. " ^ mlrep_hco true "c" ^ ")")
and mlrep_strs () =
  "(IMAGE (\\t. " ^ mlrep_hop true "t" ^ ") " ^ mlrep_gs ^
  " UNION IMAGE (\\c. " ^ mlrep_hco true "c" ^ ") (ring_carrier r))";;
let mlrep_pT_v = mk_var("pT",mk_fun_ty (type_of mlrep_tt_v |> dest_type |>
                                        snd |> hd) `:K`);;
let mlrep_pP_v = mk_var("pP",type_of mlrep_pT_v);;

(* The start of a proof of the core: the setting stripped, with its first   *)
(* consequences; the hypotheses on the rings under labels.                   *)
let MLREP_CORE_START_GEN_TAC ttac =
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> MP_TAC(MATCH_MP MLREP_SETTING_BASIC th) THEN
              MP_TAC(MATCH_MP MLREP_GS_SUBSET th) THEN
              STRIP_ASSUME_TAC th)
   (CONJUNCTS_THEN2
     (fun th -> let cs = CONJUNCTS th in
        MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i cs))
         ["c1",0; "c2",1; "trh",2; "trf",3; "trt",4; "trn",5;
          "trx",12; "d1",14; "d2",15])
     (CONJUNCTS_THEN2
       (fun th -> let cs = CONJUNCTS th in
          MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i cs))
           ["pg1",0; "pg2",1; "tph",2; "tpf",3; "tpt",4; "tpx",7])
       (CONJUNCTS_THEN2 (LABEL_TAC "red") (CONJUNCTS_THEN2 (LABEL_TAC "ptr")
         (CONJUNCTS_THEN2 (LABEL_TAC "ptc") ttac)))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gsub") (LABEL_TAC "gpsub")) THEN
  STRIP_TAC;;
let MLREP_CORE_START_TAC = MLREP_CORE_START_GEN_TAC (LABEL_TAC "ptt");;
(* For a statement with further hypotheses: their conjuncts under labels. *)
let MLREP_CORE_START_MORE_TAC labs =
  MLREP_CORE_START_GEN_TAC (fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "ptt" (hd cs) THEN
    MAP_EVERY (fun (l,c) -> LABEL_TAC l c) (zip labs (tl cs)));;
(* The same with the schemas at the twisted levels (MLREP_SCHEMAS under the *)
(* setting, the first conjunct) as the assumption "sch".                    *)
let MLREP_CORE_START_SCH_TAC labs =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "sch" (MATCH_MP MLREP_SCHEMAS (CONJUNCT1 th)) THEN
    MP_TAC th) THEN
  MLREP_CORE_START_MORE_TAC labs;;

let MLREP_CORE_POINTS = prove
 (mlrep_ab (fun () ->
    "!" ^ mlrep_abinders () ^ " (pT:" ^ mlrep_e ^ "->K). " ^
    mlrep_core_ring_hyps () ^ " ==> ?nf Ai hA chi. " ^ mlrep_fam ()),
  let treq = mlrep_ab (fun () ->
    mlrep_tr true ^ " = subring_generated " ^ mlrep_trp () ^ " " ^
    mlrep_strs ()) in
  MLREP_CORE_START_TAC THEN
  SUBGOAL_THEN treq (LABEL_TAC "treq") THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUBRING_GENERATED_IDEMPOT_GEN THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:num+int` THEN DISCH_TAC THEN
      USE_THEN "pg1" MATCH_MP_TAC THEN
      GEN_REWRITE_TAC I [IN_UNION] THEN DISJ1_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "pg2" ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[]
   (ISPECL [`r:R ring`; `k:K ring`; `alg:R->K`; mlrep_trp_tm;
            mlrep_hcol_tm; mlrep_ab mlrep_strs; mlrep_tr_tm]
     MLREP_TRACE_POINTS)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "tpx" (X_CHOOSE_THEN mlrep_pP_v (MP_TAC o CONJUNCT1)) THEN
      SMT_TAC[RESIDUE_MAP_IMP_LOCAL_RING; LOCAL_IMP_NONTRIVIAL_RING];
      MATCH_MP_TAC(ISPECL [mlrep_tr_tm; `k:K ring`; mlrep_pT_v]
        RESIDUE_MAP_IMP_LOCAL_RING) THEN
      USE_THEN "ptr" ACCEPT_TAC];
    REWRITE_TAC[]]);;

(* The facts on the generators of the trace ring that the core uses, after  *)
(* MLREP_CORE_START_TAC: "ging" (the operators of gs lie in the trace       *)
(* ring), "dia" (the diamonds lie in it and reduce to 1), "twq" (Q is a     *)
(* finite set of primes), "two" (2 is not 0 in k), "ucl" (products of unit  *)
(* classes), "hpt" (pT is a ring homomorphism).                             *)
let MLREP_CORE_GENS_TAC =
  let ging = mlrep_ab (fun () ->
    "!t. t IN " ^ mlrep_gs ^ " ==> " ^ mlrep_hop true "t" ^
    " IN ring_carrier " ^ mlrep_tr true)
  and dia = mlrep_ab (fun () ->
    "!d. d IN " ^ mlrep_un ^ " ==> " ^ mlrep_hop true "INR d" ^
    " IN ring_carrier " ^ mlrep_tr true ^ " /\\ (pT:" ^ mlrep_e ^
    "->K) " ^ mlrep_hop true "INR d" ^ " = ring_1 (k:K ring)")
  and ucl = mlrep_parse
   ("!a b. a IN " ^ mlrep_un ^ " /\\ b IN " ^ mlrep_un ^ " ==> " ^
    mlrep_m2 "a" "b" ^ " IN " ^ mlrep_un)
  and hpt = mk_comb(mlrep_ab (fun () ->
    "ring_homomorphism (" ^ mlrep_tr true ^ ",(k:K ring))"),mlrep_pT_v)
  and ings = mlrep_parse ("INR (d:int) IN " ^ mlrep_gs) in
  SUBGOAL_THEN ging (LABEL_TAC "ging") THENL
   [X_GEN_TAC `t:num+int` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC THEN CONJ_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `u:num+int` THEN DISCH_TAC THEN
        USE_THEN "c1" MATCH_MP_TAC THEN
        USE_THEN "gsub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "c2" ACCEPT_TAC];
      GEN_REWRITE_TAC I [IN_UNION] THEN DISJ1_TAC THEN
      GEN_REWRITE_TAC I [IN_IMAGE] THEN EXISTS_TAC `t:num+int` THEN
      CONJ_TAC THENL [REWRITE_TAC[]; FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN dia (LABEL_TAC "dia") THENL
   [X_GEN_TAC `d:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN ings ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MLREP_IN_GS]; ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "ging" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "ptt" (fun th -> ASM_SIMP_TAC[th; MLREP_TW_THETA])];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (Q:num->bool) /\ (!q. q IN Q ==> prime q)`
  (LABEL_TAC "twq") THENL
   [UNDISCH_TAC `tw_set (qb:A ring) (k:K ring) rb Sg p n Q` THEN
    REWRITE_TAC[tw_set] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (k:K ring) 2 = ring_0 k)`
  (LABEL_TAC "two") THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
    ALL_TAC] THEN
  SUBGOAL_THEN ucl (LABEL_TAC "ucl") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`unit_group(integer_mod_ring(cohcarrier_tw_level N Q))`;
                   `a:int`; `b:int`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN hpt (LABEL_TAC "hpt") THENL
   [USE_THEN "ptr" MP_TAC THEN SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC];;

(* <d> <d> <x> = 1 when d d x lies in H (the diamonds multiply, those of H  *)
(* are 1).                                                                  *)
let MLREP_DIAMOND_SQUARE = prove
 (`!(tt:E ring) (hop:num+int->E) M (H:int->bool) d x.
        (!d d'. d IN group_carrier(unit_group(integer_mod_ring M)) /\
                d' IN group_carrier(unit_group(integer_mod_ring M))
                ==> hop (INR (ring_mul (integer_mod_ring M) d d')) =
                    ring_mul tt (hop (INR d)) (hop (INR d'))) /\
        (!d. d IN H ==> hop (INR d) = ring_1 tt) /\
        d IN group_carrier(unit_group(integer_mod_ring M)) /\
        x IN group_carrier(unit_group(integer_mod_ring M)) /\
        ring_mul (integer_mod_ring M) (ring_mul (integer_mod_ring M) d d) x
        IN H
        ==> ring_mul tt (ring_mul tt (hop (INR d)) (hop (INR d)))
                        (hop (INR x)) = ring_1 tt`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (integer_mod_ring M) d d IN
    group_carrier(unit_group(integer_mod_ring M))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`unit_group(integer_mod_ring M)`; `d:int`; `d:int`]
      GROUP_MUL) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> SUBST1_TAC(SYM(MATCH_MP th (CONJ
    (ASSUME `d IN group_carrier(unit_group(integer_mod_ring M))`)
    (ASSUME `d IN group_carrier(unit_group(integer_mod_ring M))`))))) THEN
  FIRST_ASSUM(fun th -> SUBST1_TAC(SYM(MATCH_MP th (CONJ
    (ASSUME `ring_mul (integer_mod_ring M) d d IN
             group_carrier(unit_group(integer_mod_ring M))`)
    (ASSUME `x IN group_carrier(unit_group(integer_mod_ring M))`))))) THEN
  FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let MLREP_CORE_TRACES = prove
 (mlrep_ab (fun () ->
    "!" ^ mlrep_abinders () ^ " (pT:" ^ mlrep_e ^ "->K). " ^
    mlrep_core_ring_hyps () ^ " ==> ?tl. " ^ mlrep_tlh ()),
  let dl_tm = mlrep_parse
   ("?dl. !l. prime l /\\ ~(l IN sp) /\\ ~(l divides " ^ mlrep_lv ^
    ") ==> " ^ mlrep_tw_side true "(dl l)" "l")
  and good_tm = mlrep_ab (fun () ->
    "!l. prime l /\\ ~(l IN sp UNION Q) ==> ~(l IN sp) /\\ ~(l IN Q) /\\ " ^
    "~(l divides " ^ mlrep_lv ^ ") /\\ " ^
    mlrep_tw_side true "((dl:num->int) l)" "l" ^ " /\\ " ^
    mlrep_hop true "INL l" ^ " IN ring_carrier " ^ mlrep_tr true ^
    " /\\ " ^ mlrep_hop true "INR ((dl:num->int) l)" ^
    " IN ring_carrier " ^ mlrep_tr true)
  and uniq_tm = mlrep_ab (fun () ->
    "!x d d'. d IN " ^ mlrep_un ^ " /\\ d' IN " ^ mlrep_un ^ " /\\ x IN " ^
    mlrep_un ^ " /\\ " ^ mlrep_m3 "d" "d" "x" ^ " IN " ^ mlrep_hq true ^
    " /\\ " ^ mlrep_m3 "d'" "d'" "x" ^ " IN " ^ mlrep_hq true ^ " ==> " ^
    mlrep_hop true "INR d" ^ " = " ^ mlrep_hop true "INR d'")
  and tl_tm = mlrep_ab (fun () ->
    "(\\l. if prime l /\\ ~(l IN (sp:num->bool) UNION Q) then ring_mul " ^
    mlrep_tr true ^ " " ^ mlrep_hop true "INR ((dl:num->int) l)" ^ " " ^
    mlrep_hop true "INL l" ^ " else ring_0 " ^ mlrep_tr true ^ ")")
  and hd s = mlrep_ab (fun () -> mlrep_hop true ("INR (" ^ s ^ ":int)"))
  and cond_tm = `prime l /\ ~(l IN (sp:num->bool) UNION Q)` in
  MLREP_CORE_START_TAC THEN MLREP_CORE_GENS_TAC THEN
  SUBGOAL_THEN dl_tm (X_CHOOSE_THEN `dl:num->int` (LABEL_TAC "dl")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC MLREP_TWIST_CLASS_EXISTS THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MLREP_PRIME_UNIT_CLASS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN good_tm (LABEL_TAC "good") THENL
   [X_GEN_TAC `l:num` THEN REWRITE_TAC[IN_UNION; DE_MORGAN_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(l divides cohcarrier_tw_level N Q)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(SPECL [`N:num`; `Q:num->bool`; `sp:num->bool`]
        MLREP_LEVEL_SUPPORT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[IN_UNION];
      ALL_TAC] THEN
    USE_THEN "dl" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "ging" MATCH_MP_TAC THEN ASM_REWRITE_TAC[MLREP_IN_GS];
      USE_THEN "dia" (MP_TAC o SPEC `(dl:num->int) l`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN uniq_tm (LABEL_TAC "uniq") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [mlrep_tr_tm; `k:K ring`; mlrep_pT_v; hd "d";
                         hd "d'"; hd "x"] MLREP_DIAMOND_ROOT_UNIQUE) THEN
    USE_THEN "dia" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    CONJ_TAC THEN MATCH_MP_TAC MLREP_DIAMOND_SQUARE THEN
    MAP_EVERY EXISTS_TAC
     [`cohcarrier_tw_level N Q`;
      `cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC tl_tm THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `l:num` THEN COND_CASES_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN
      USE_THEN "good" (MP_TAC o C MATCH_MP (ASSUME cond_tm)) THEN
      SIMP_TAC[];
      REWRITE_TAC[RING_0]];
    MAP_EVERY X_GEN_TAC [`l:num`; `d:int`] THEN STRIP_TAC THEN
    SUBGOAL_THEN cond_tm ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_UNION] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(l divides cohcarrier_tw_level N Q)` THEN
      REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_UNION];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "uniq" MATCH_MP_TAC THEN
    EXISTS_TAC `&l rem &(cohcarrier_tw_level N Q)` THEN
    USE_THEN "good" (MP_TAC o C MATCH_MP (ASSUME cond_tm)) THEN
    ASM_SIMP_TAC[MLREP_PRIME_UNIT_CLASS];
    MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
    STRIP_TAC THEN
    USE_THEN "good" (STRIP_ASSUME_TAC o C MATCH_MP (CONJ
      (ASSUME `prime l`) (ASSUME `~(l IN (sp:num->bool) UNION Q)`))) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ia_theta_frob (qb:A ring) rb (k:K ring) sp thetabar` THEN
    REWRITE_TAC[ia_theta_frob] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "hpt" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    USE_THEN "dia" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "ptt" (fun th ->
      ASM_SIMP_TAC[th; MLREP_IN_GS; MLREP_TW_THETA]) THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_OF_NUM];
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    EXISTS_TAC `(dl:num->int) l` THEN
    USE_THEN "dl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE CORE: THE REPRESENTATION OVER THE TRACE RING BY DESCENT.              *)
(* ========================================================================= *)

(* The twisted point of every point of the trace ring (the conclusion of    *)
(* the statement on the twisted point, at the type PT), and the variables   *)
(* of the family and of the traces.                                         *)
let mlrep_twistc () =
  "(!(a:" ^ mlrep_pt ^ " ring) j (x:" ^ mlrep_e ^ "->" ^ mlrep_pt ^ "). " ^
  mlrep_point_at true mlrep_pt ^ " ==> " ^ mlrep_twist_concl mlrep_pt ^
  ")";;
let mlrep_fvars () =
  "(tl:num->" ^ mlrep_e ^ ") nf (Ai:num->" ^ mlrep_pt ^
  " ring) (hA:num->R->" ^ mlrep_pt ^ ") (chi:num->" ^ mlrep_e ^ "->" ^
  mlrep_pt ^ ")";;
let mlrep_tl_v = mlrep_ab (fun () -> "(tl:num->" ^ mlrep_e ^ ")")
and mlrep_Ai_v = mlrep_ab (fun () -> "(Ai:num->" ^ mlrep_pt ^ " ring)")
and mlrep_hA_v = mlrep_ab (fun () -> "(hA:num->R->" ^ mlrep_pt ^ ")")
and mlrep_chi_v = mlrep_ab (fun () ->
  "(chi:num->" ^ mlrep_e ^ "->" ^ mlrep_pt ^ ")");;

(* After the start of a core proof: the consequences of the setting on the  *)
(* Galois side and on the level that the core uses ("lsup": the primes of   *)
(* the level; "fvq": Tp UNION Q is a finite set of primes dividing the      *)
(* level; "cmp": the trace ring is complete for the kernel of pT).          *)
let MLREP_CORE_FACTS_TAC =
  let cmp = mlrep_ab (fun () ->
    "adically_complete " ^ mlrep_tr true ^ " (ring_kernel (" ^
    mlrep_tr true ^ ",(k:K ring)) (pT:" ^ mlrep_e ^ "->K))")
  and keq = mlrep_ab (fun () ->
    "ring_kernel (" ^ mlrep_tr true ^ ",(k:K ring)) (pT:" ^ mlrep_e ^
    "->K) = ring_kernel (" ^ mlrep_tr true ^ ",k) (pP:" ^ mlrep_e ^ "->K)")
  and lsup = mlrep_parse
   ("!q. prime q /\\ q divides " ^ mlrep_lv ^ " ==> q IN sp UNION Q")
  and fvq = mlrep_parse
   ("FINITE ((Tp:num->bool) UNION Q) /\\ " ^
    "(!v. v IN Tp UNION Q ==> prime v /\\ v divides " ^ mlrep_lv ^ ")") in
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep])
  THEN
  SUBGOAL_THEN cmp (LABEL_TAC "cmp") THENL
   [USE_THEN "trx" (X_CHOOSE_THEN mlrep_pP_v STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN keq SUBST1_TAC THENL
     [USE_THEN "ptr" (fun th1 -> FIRST_ASSUM(fun th2 ->
        if (try rand(concl th2) = mlrep_pP_v with Failure _ -> false)
        then ACCEPT_TAC(TRANS
               (CONJUNCT2(REWRITE_RULE[residue_map] th1))
               (SYM(CONJUNCT2(REWRITE_RULE[residue_map] th2))))
        else NO_TAC));
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE ((sp:num->bool) UNION Q)` (LABEL_TAC "fs") THENL
   [ASM_REWRITE_TAC[FINITE_UNION]; ALL_TAC] THEN
  SUBGOAL_THEN lsup (LABEL_TAC "lsup") THENL
   [MATCH_MP_TAC MLREP_LEVEL_SUPPORT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN fvq (LABEL_TAC "fvq") THENL
   [ASM_REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{d:num | d divides N}` THEN
      ASM_SIMP_TAC[FINITE_DIVISORS; SUBSET; IN_ELIM_THM];
      X_GEN_TAC `v:num` THEN REWRITE_TAC[IN_UNION] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[IN_UNION]];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* MLREP_CORE_DESCENT: from the twisted points of the points of the family   *)
(* and the schema ES0 at the twisted levels, the descent                     *)
(* (POINTS_ES0_GALOIS_REP_DESCENT, with its hypothesis H2 by                 *)
(* GALOIS_REP_TRACE_ALGEBRA_DESCENT_H2) gives the representation over the    *)
(* trace ring with the twisted traces, unramified outside the level and p,   *)
(* with cyclotomic determinant.                                              *)
(* ------------------------------------------------------------------------- *)

let mlrep_descent_concl () =
  mlrep_adic true ^ " /\\ " ^ mlrep_resid ^ " /\\ " ^
  mlrep_traces true (mlrep_tr true) mlrep_wi "rho" ^ " /\\ " ^
  mlrep_unram (mlrep_tr true) "rho" ^ " /\\ " ^ mlrep_detcyc true;;

(* Terms at the point i of the family: the ring, its maximal ideal M, the   *)
(* point, and the twisted point y with its level.                           *)
let mlrep_Aii = mk_comb(mlrep_Ai_v,`i:num`)
and mlrep_chii = mk_comb(mlrep_chi_v,`i:num`)
and mlrep_M_v = mlrep_parse ("(M:" ^ mlrep_pt ^ "->bool)")
and mlrep_y_v = mlrep_parse
  ("(y:((complex->complex)->complex->complex)->" ^ mlrep_pt ^ ")")
and mlrep_lvp_tm = mlrep_parse ("(" ^ mlrep_lvp ^ ")");;

(* At the point i of the family (the hypothesis i < nf assumed): its        *)
(* clauses assumed, with M its maximal ideal, the ring local, p in M.       *)
let MLREP_CORE_POINT_TAC =
  let is_dvr th =
    try fst(dest_const(rator(concl th))) = "DVR" with Failure _ -> false in
  let pinm = list_mk_icomb "IN"
    [list_mk_icomb "ring_of_num" [mlrep_Aii; `p:num`]; mlrep_M_v] in
  USE_THEN "fam" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i < (nf:num)`)) THEN
  SUBGOAL_THEN (list_mk_icomb "local_ring" [mlrep_Aii]) ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check is_dvr) THEN SIMP_TAC[DVR]; ALL_TAC] THEN
  SUBGOAL_THEN pinm ASSUME_TAC THENL
   [MP_TAC(ISPECL [mlrep_Aii; mlrep_M_v]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM] THEN
    MP_TAC(ISPECL [`r:R ring`; mlrep_Aii; mk_comb(mlrep_hA_v,`i:num`)]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~ring_unit (r:R ring) (ring_of_num r p)` THEN
    REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC];;

(* The twisted point of the point i (after MLREP_CORE_POINT_TAC; label of   *)
(* the statement on the twisted points: "tw"): vp inside Tp UNION Q, the    *)
(* homomorphism y, its values ("ytw"), and the primes of its level ("lp1":  *)
(* they divide the level; "lp2": a prime dividing the level exactly once    *)
(* and not in vp divides the twisted level exactly once).                   *)
let MLREP_CORE_TWIST_TAC =
  USE_THEN "tw" (MP_TAC o SPECL [mlrep_Aii; mlrep_M_v; mlrep_chii]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `vp:num->bool` (X_CHOOSE_THEN mlrep_y_v
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ytw")))))) THEN
  MP_TAC(SPECL [mlrep_parse mlrep_lv; `vp:num->bool`] MLREP_LEVEL_PRIMES)
  THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `(Tp:num->bool) UNION Q` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      USE_THEN "fvq" (MATCH_MP_TAC o CONJUNCT2) THEN
      UNDISCH_TAC `(vp:num->bool) SUBSET Tp UNION Q` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lp1") (LABEL_TAC "lp2"))];;

let MLREP_CORE_DESCENT = prove
 (mlrep_ab (fun () ->
    "!" ^ mlrep_abinders () ^ " (pT:" ^ mlrep_e ^ "->K) (cj:A->A) " ^
    mlrep_fvars () ^ ". " ^
    mlrep_core_ring_hyps () ^ " /\\ " ^ mlrep_cj_hyps ^ " /\\ (" ^
    mlrep_tlh () ^ ") /\\ (" ^ mlrep_fam () ^ ") /\\ " ^
    mlrep_twistc () ^
    " ==> ?rho:(A->A)->" ^ mlrep_e ^ "^2^2. " ^ mlrep_descent_concl ()),
  let inst = CONV_RULE(DEPTH_CONV BETA_CONV)
   (ISPECL [`qb:A ring`; `r:R ring`; `k:K ring`; `alg:R->K`;
            `rb:(A->A)->K^2^2`; mlrep_tr_tm; mlrep_hcol_tm; mlrep_pT_v;
            mlrep_tl_v; mlrep_Ai_v; mlrep_hA_v; mlrep_chi_v; `nf:num`;
            mlrep_parse mlrep_lv; `(sp:num->bool) UNION Q`; `p:num`]
     (INST_TYPE [mlrep_sch_bty,`:C`] POINTS_ES0_GALOIS_REP_DESCENT))
  and ev_tm = mk_abs(`l:num`,mk_comb(mlrep_y_v,
     list_mk_icomb "mlt1_ttl"
      [mlrep_lvp_tm; `(sp:num->bool) UNION Q`; `l:num`]))
  and b_v = mlrep_parse ("(b:(num->" ^ mlrep_pt ^ ") ring)")
  and hh_v = mlrep_parse ("(hh:" ^ mlrep_pt ^ "->num->" ^ mlrep_pt ^ ")")
  and jb_v = mlrep_parse ("(jb:(num->" ^ mlrep_pt ^ ")->bool)")
  and rc_v = mlrep_parse ("(rc:(A->A)->(num->" ^ mlrep_pt ^ ")^2^2)")
  and rho_v = mlrep_parse ("(rho:(A->A)->" ^ mlrep_e ^ "^2^2)")
  and nlp = mk_neg(list_mk_icomb "num_divides" [`l:num`; mlrep_lvp_tm])
  and nl = mlrep_parse ("~(l divides " ^ mlrep_lv ^ ")")
  and is_dvr th =
    try fst(dest_const(rator(concl th))) = "DVR" with Failure _ -> false in
  MLREP_CORE_START_SCH_TAC
   ["cj1"; "cj2"; "cj3"; "tl1"; "tl2"; "tl3"; "tl4"; "fam"; "inj"; "tw"] THEN
  MLREP_CORE_GENS_TAC THEN MLREP_CORE_FACTS_TAC THEN
  MP_TAC inst THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC FROBENIUS_DENSITY_FINITE_GALOIS_SUBFIELDS THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "fam" (MP_TAC o C MATCH_MP (ASSUME `i < (nf:num)`)) THEN
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o check is_dvr) THEN SIMP_TAC[DVR];
      GEN_TAC THEN DISCH_TAC THEN USE_THEN "tl1" MATCH_ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MLREP_CORE_POINT_TAC THEN MLREP_CORE_TWIST_TAC THEN
      USE_THEN "sch" (MP_TAC o SPEC `vp:num->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [mlrep_Aii; mlrep_M_v; ev_tm; mlrep_y_v] o
                 CONJUNCT1) THEN
      CONV_TAC(LAND_CONV(DEPTH_CONV BETA_CONV)) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN b_v (X_CHOOSE_THEN hh_v
       (X_CHOOSE_THEN jb_v (X_CHOOSE_THEN rc_v
         (fun th -> let cs = CONJUNCTS th in
            MAP_EVERY ASSUME_TAC (fst(chop_list 10 cs)) THEN
            LABEL_TAC "rct" (el 10 cs) THEN
            LABEL_TAC "rcu" (el 11 cs)))))) THEN
      MAP_EVERY EXISTS_TAC [b_v; hh_v; jb_v; rc_v] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [MAP_EVERY X_GEN_TAC
         [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
        STRIP_TAC THEN
        SUBGOAL_THEN nlp ASSUME_TAC THENL
         [DISCH_TAC THEN UNDISCH_TAC nl THEN REWRITE_TAC[] THEN
          USE_THEN "lp1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        USE_THEN "rct" (MP_TAC o SPECL
         [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
        CONJ_TAC THENL [AP_TERM_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
        ASM_SIMP_TAC[MLT1_TTL] THEN
        SUBGOAL_THEN `~(l IN (sp:num->bool))` ASSUME_TAC THENL
         [UNDISCH_TAC `~(l IN (sp:num->bool) UNION Q)` THEN
          SIMP_TAC[IN_UNION; DE_MORGAN_THM];
          ALL_TAC] THEN
        USE_THEN "tl4" (MP_TAC o SPEC `l:num`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC) THEN
        USE_THEN "tl2" (MP_TAC o SPECL [`l:num`; `d:int`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "ytw" (MP_TAC o SPECL [`l:num`; `d:int`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        CONV_TAC SYM_CONV THEN
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
        CONJ_TAC THENL
         [USE_THEN "dia" (MP_TAC o SPEC `d:int`) THEN
          ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
          USE_THEN "ging" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[MLREP_IN_GS]];
        X_GEN_TAC `l:num` THEN STRIP_TAC THEN
        USE_THEN "rcu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        DISCH_TAC THEN UNDISCH_TAC nl THEN REWRITE_TAC[] THEN
        USE_THEN "lp1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC(ISPECL
       [`qb:A ring`; `r:R ring`; `k:K ring`; `alg:R->K`;
        `rb:(A->A)->K^2^2`; `cj:A->A`]
       GALOIS_REP_TRACE_ALGEBRA_DESCENT_H2) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN rho_v (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rtr")
     ASSUME_TAC)))) THEN
  EXISTS_TAC rho_v THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MAP_EVERY X_GEN_TAC
     [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`; `d:int`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(l IN (sp:num->bool) UNION Q)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_UNION] THEN DISCH_TAC THEN UNDISCH_TAC nl THEN
      REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_UNION];
      ALL_TAC] THEN
    USE_THEN "rtr" (MP_TAC o SPECL
     [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
    REWRITE_TAC[] THEN USE_THEN "tl2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GALOIS_REP_ADIC_DET_CYCLOTOMIC_OF_FROBENIUS_UNCOND THEN
    EXISTS_TAC `(sp:num->bool) UNION Q` THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `e:num` THEN
      MP_TAC(ISPECL [`qb:A ring`; `p EXP e`]
        ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
      ASM_SIMP_TAC[DIVIDES_ZERO; EXP_EQ_0; PRIME_IMP_NZ];
      MATCH_MP_TAC(ISPECL [mlrep_tr_tm; `k:K ring`; mlrep_pT_v]
        RESIDUE_MAP_IMP_LOCAL_RING) THEN
      USE_THEN "ptr" ACCEPT_TAC;
      MATCH_MP_TAC MAXIMAL_IMP_PROPER_IDEAL THEN
      MATCH_MP_TAC RESIDUE_MAP_MAXIMAL_IDEAL THEN
      USE_THEN "ptr" ACCEPT_TAC;
      MP_TAC(ISPECL [mlrep_tr_tm; `k:K ring`; mlrep_pT_v; `p:num`]
        RESIDUE_MAP_RING_OF_NUM_KERNEL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL];
        DISCH_THEN(fun th -> REWRITE_TAC[th; DIVIDES_REFL])];
      MAP_EVERY X_GEN_TAC
       [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
      STRIP_TAC THEN
      USE_THEN "rtr" (MP_TAC o SPECL
       [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]]);;

(* ========================================================================= *)
(* THE CORE: THE LOCAL PROPERTIES BY THE PORT'S THEOREMS AT THE POINTS.      *)
(* ========================================================================= *)

let MLREP_PRIME_NOT_SQUARE_DIVIDES = prove
 (`!q. prime q ==> ~(q EXP 2 divides q)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN REWRITE_TAC[EXP_2] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `2 * q <= q * q` MP_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ASM_ARITH_TAC]);;

(* The twisted point of every point of the trace ring in the form of the    *)
(* twisted traces tl (label "pw"; after the start of a core proof with the  *)
(* labels "tl2", "tl4", "tw" and MLREP_CORE_GENS_TAC, MLREP_CORE_FACTS_TAC). *)
let MLREP_CORE_PW_TAC =
  let pw = mlrep_ab (fun () ->
    "!(a:" ^ mlrep_pt ^ " ring) j (x:" ^ mlrep_e ^ "->" ^ mlrep_pt ^ "). " ^
    mlrep_point_at true mlrep_pt ^
    " ==> ?vp (y:((complex->complex)->complex->complex)->" ^ mlrep_pt ^
    "). vp SUBSET Tp UNION Q /\\ " ^
    "ring_homomorphism (gamma0_hecke_algebra (" ^ mlrep_lvp ^
    ") (sp UNION Q),a) y /\\ " ^
    "(!l. prime l /\\ ~(l IN sp UNION Q) ==> y (mlt1_ttl (" ^ mlrep_lvp ^
    ") (sp UNION Q) l) = x ((tl:num->" ^ mlrep_e ^ ") l)) /\\ " ^
    "(!l. prime l /\\ l divides " ^ mlrep_lvp ^ " ==> l divides " ^
    mlrep_lv ^ ") /\\ " ^
    "(!q. prime q /\\ q divides " ^ mlrep_lv ^ " /\\ ~(q EXP 2 divides " ^
    mlrep_lv ^ ") /\\ ~(q IN vp) ==> q divides " ^ mlrep_lvp ^
    " /\\ ~(q EXP 2 divides " ^ mlrep_lvp ^ "))")
  and a_v = mlrep_parse ("(a:" ^ mlrep_pt ^ " ring)")
  and j_v = mlrep_parse ("(j:" ^ mlrep_pt ^ "->bool)")
  and x_v = mlrep_parse ("(x:" ^ mlrep_e ^ "->" ^ mlrep_pt ^ ")")
  and nl = mlrep_parse ("~(l divides " ^ mlrep_lv ^ ")") in
  SUBGOAL_THEN pw (LABEL_TAC "pw") THENL
   [MAP_EVERY X_GEN_TAC [a_v; j_v; x_v] THEN STRIP_TAC THEN
    USE_THEN "tw" (MP_TAC o SPECL [a_v; j_v; x_v]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `vp:num->bool` (X_CHOOSE_THEN mlrep_y_v
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ytw")))))) THEN
    MAP_EVERY EXISTS_TAC [`vp:num->bool`; mlrep_y_v] THEN
    MP_TAC(SPECL [mlrep_parse mlrep_lv; `vp:num->bool`]
      MLREP_LEVEL_PRIMES) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `(Tp:num->bool) UNION Q` THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `v:num` THEN DISCH_TAC THEN
        USE_THEN "fvq" (MATCH_MP_TAC o CONJUNCT2) THEN
        UNDISCH_TAC `(vp:num->bool) SUBSET Tp UNION Q` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[MLT1_TTL] THEN
    SUBGOAL_THEN `~(l IN (sp:num->bool))` ASSUME_TAC THENL
     [UNDISCH_TAC `~(l IN (sp:num->bool) UNION Q)` THEN
      SIMP_TAC[IN_UNION; DE_MORGAN_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN nl ASSUME_TAC THENL
     [DISCH_TAC THEN
      USE_THEN "lsup" (MP_TAC o C MATCH_MP (CONJ (ASSUME `prime l`)
        (ASSUME (mlrep_parse ("l divides " ^ mlrep_lv))))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "tl4" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC) THEN
    USE_THEN "tl2" (MP_TAC o SPECL [`l:num`; `d:int`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ytw" (MP_TAC o SPECL [`l:num`; `d:int`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    CONJ_TAC THENL
     [USE_THEN "dia" (MP_TAC o SPEC `d:int`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      USE_THEN "ging" MATCH_MP_TAC THEN ASM_REWRITE_TAC[MLREP_IN_GS]];
    ALL_TAC];;

(* Variables of a point and of a representation over its ring. *)
let mlrep_a_v = mlrep_parse ("(a:" ^ mlrep_pt ^ " ring)")
and mlrep_j_v = mlrep_parse ("(j:" ^ mlrep_pt ^ "->bool)")
and mlrep_x_v = mlrep_parse ("(x:" ^ mlrep_e ^ "->" ^ mlrep_pt ^ ")")
and mlrep_al_v = mlrep_parse ("(al:num->" ^ mlrep_pt ^ ")")
and mlrep_rhop_v = mlrep_parse ("(rho':(A->A)->" ^ mlrep_pt ^ "^2^2)")
and mlrep_rho_v = mlrep_parse ("(rho:(A->A)->" ^ mlrep_e ^ "^2^2)")
and mlrep_ev_tm = mk_abs(`l:num`,mk_comb(mlrep_y_v,
     list_mk_icomb "mlt1_ttl"
      [mlrep_lvp_tm; `(sp:num->bool) UNION Q`; `l:num`]))
and mlrep_pt_ty = hd(snd(dest_type(type_of mlrep_Aii)))
and mlrep_idE = mk_abs(mk_var("x",hd(snd(dest_type(type_of mlrep_tt_v)))),
                       mk_var("x",hd(snd(dest_type(type_of mlrep_tt_v)))));;

(* The traces of rho in the form of tl (label "rtl"), from the clause on    *)
(* the traces under the label "rtr".                                        *)
let MLREP_CORE_RTL_TAC =
  let rtl = mlrep_ab (fun () ->
    "!l v m f. prime l /\\ ~(l IN sp UNION Q) /\\ " ^
    "valuation_lies_over qb (v,m) l /\\ is_frobenius_at " ^ mlrep_q0 ^
    " I (v,m) l f ==> ring_matrix_trace " ^ mlrep_tr true ^
    " ((rho:(A->A)->" ^ mlrep_e ^ "^2^2) f) = (tl:num->" ^ mlrep_e ^
    ") l /\\ ring_matrix_det " ^ mlrep_tr true ^ " (rho f) = ring_of_num " ^
    mlrep_tr true ^ " l")
  and nl = mlrep_parse ("~(l divides " ^ mlrep_lv ^ ")") in
  SUBGOAL_THEN rtl (LABEL_TAC "rtl") THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(l IN (sp:num->bool))` ASSUME_TAC THENL
     [UNDISCH_TAC `~(l IN (sp:num->bool) UNION Q)` THEN
      SIMP_TAC[IN_UNION; DE_MORGAN_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN nl ASSUME_TAC THENL
     [DISCH_TAC THEN
      USE_THEN "lsup" (MP_TAC o C MATCH_MP (CONJ (ASSUME `prime l`)
        (ASSUME (mlrep_parse ("l divides " ^ mlrep_lv))))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "tl4" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC) THEN
    USE_THEN "rtr" (MP_TAC o SPECL
     [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`; `d:int`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    USE_THEN "tl2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

(* The family in the form of the theorems at the points. *)
let MLREP_CORE_FAMILY_TAC =
  MAP_EVERY EXISTS_TAC [`nf:num`; mlrep_Ai_v; mlrep_hA_v; mlrep_chi_v] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "fam" (MP_TAC o C MATCH_MP (ASSUME `i < (nf:num)`)) THEN
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "inj" ACCEPT_TAC];;

(* A point of the pointwise hypothesis (a, j, al, x with al p = x           *)
(* (tl p)) introduced, with its twisted point: vp, y, "ytl", "lp1", "lp2",  *)
(* and "alx".                                                               *)
let MLREP_CORE_ALLPOINT_TAC =
  MAP_EVERY X_GEN_TAC [mlrep_a_v; mlrep_j_v; mlrep_al_v; mlrep_x_v] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 7 cs)) THEN
    LABEL_TAC "alx" (el 7 cs)) THEN
  USE_THEN "pw" (MP_TAC o SPECL [mlrep_a_v; mlrep_j_v; mlrep_x_v]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `vp:num->bool` (X_CHOOSE_THEN mlrep_y_v
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "ytl") (CONJUNCTS_THEN2 (LABEL_TAC "lp1")
       (LABEL_TAC "lp2")))))));;

(* The schema (a conjunct sel of the hypothesis "sch" at vp) at the         *)
(* twisted point y of the point (a, j, x).                                  *)
let MLREP_CORE_SCHEMA_TAC sel =
  USE_THEN "sch" (MP_TAC o SPEC `vp:num->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [mlrep_a_v; mlrep_j_v; mlrep_ev_tm; mlrep_y_v] o sel) THEN
  CONV_TAC(LAND_CONV(DEPTH_CONV BETA_CONV)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REWRITE_TAC[];
    ALL_TAC];;

(* The traces of a representation rho' over the point ("rpt": its traces    *)
(* al l outside mm and S) are those of the schema at the twisted level.     *)
let MLREP_CORE_PTRACES_TAC nmm_tac =
  MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
  STRIP_TAC THEN
  USE_THEN "rpt" (MP_TAC o SPECL
   [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN nmm_tac; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN REWRITE_TAC[] THEN
  USE_THEN "alx" (fun th -> REWRITE_TAC[th]) THEN CONV_TAC SYM_CONV THEN
  USE_THEN "ytl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* MLREP_CORE_UNIP: EVERY representation over the trace ring with the        *)
(* twisted traces is unipotent on inertia at the primes that divide N        *)
(* exactly once, other than p and outside Tp                                 *)
(* (POINTS_ES4_UNIPOTENT_ON_INERTIA_AT with the trace ring itself in the     *)
(* place of its Hecke algebra and M = the prime).                            *)
(* ------------------------------------------------------------------------- *)

let MLREP_CORE_UNIP = prove
 (mlrep_ab (fun () ->
    "!" ^ mlrep_abinders () ^ " (pT:" ^ mlrep_e ^ "->K) " ^
    mlrep_fvars () ^ " (rho:(A->A)->" ^ mlrep_e ^ "^2^2). " ^
    mlrep_core_ring_hyps () ^ " /\\ (" ^ mlrep_tlh () ^ ") /\\ (" ^
    mlrep_fam () ^ ") /\\ " ^ mlrep_twistc () ^ " /\\ " ^ mlrep_adic true ^
    " /\\ " ^ mlrep_traces true (mlrep_tr true) mlrep_wi "rho" ^
    " ==> " ^ mlrep_unip true (mlrep_tr true) "rho"),
  let inst = CONV_RULE(DEPTH_CONV BETA_CONV)
   (ISPECL [`qb:A ring`; `r:R ring`; `k:K ring`; `alg:R->K`; mlrep_tr_tm;
            mlrep_tr_tm; mlrep_pT_v; mlrep_idE; mlrep_tl_v; mlrep_rho_v;
            `q0:num`; `(sp:num->bool) UNION Q`; `p:num`]
     (INST_TYPE [mlrep_pt_ty,`:P`] POINTS_ES4_UNIPOTENT_ON_INERTIA_AT))
  and lv = mlrep_parse mlrep_lv in
  let q0lv = mk_conj(list_mk_icomb "num_divides" [`q0:num`; lv],
      mk_neg(list_mk_icomb "num_divides" [`q0 EXP 2`; lv])) in
  MLREP_CORE_START_SCH_TAC
   ["tl1"; "tl2"; "tl3"; "tl4"; "fam"; "inj"; "tw"; "adic"; "rtr"] THEN
  MLREP_CORE_GENS_TAC THEN MLREP_CORE_FACTS_TAC THEN MLREP_CORE_PW_TAC THEN
  MLREP_CORE_RTL_TAC THEN
  X_GEN_TAC `q0:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(q0:num) IN sp` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((q0:num) IN Q)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `tw_set (qb:A ring) (k:K ring) rb Sg p n Q` THEN
    REWRITE_TAC[tw_set] THEN
    DISCH_THEN(MP_TAC o SPEC `q0:num` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ideal_generated (ring_of_integers (subfield_generated (qb:A ring) {}))
        {ring_of_num qb q0} IN Sg`
     (fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[DIVIDES_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN q0lv STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_tw_level] THEN
    MP_TAC(SPECL [`Q:num->bool`; `I:num->num`; `q0:num`]
      MLREP_COPRIME_NPRODUCT_PRIMES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[I_THM] THEN X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      CONJ_TAC THENL
       [USE_THEN "twq" (MATCH_MP_TAC o CONJUNCT2) THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~((q0:num) IN Q)` THEN ASM_REWRITE_TAC[]];
      DISCH_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[DIVIDES_RMUL]; ALL_TAC] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(q0 EXP 2 divides N)` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!d a m:num. d divides a * m /\ coprime(d,m) ==> d divides a`) THEN
    EXISTS_TAC `nproduct Q (I:num->num)` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN MATCH_MP_TAC COPRIME_EXP THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC inst THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REWRITE_TAC[RING_HOMOMORPHISM_ID];
      MLREP_CORE_FAMILY_TAC;
      MLREP_CORE_ALLPOINT_TAC THEN X_GEN_TAC mlrep_rhop_v THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rpt")) THEN
      X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `q:num = q0` SUBST_ALL_TAC THENL
       [MP_TAC(SPECL [`q:num`; `q0:num`] DIVIDES_PRIME_PRIME) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MLREP_CORE_SCHEMA_TAC (CONJUNCT1 o CONJUNCT2) THEN
      DISCH_THEN(MP_TAC o SPEC mlrep_rhop_v) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        MLREP_CORE_PTRACES_TAC
         (ASM_SIMP_TAC[DIVIDES_PRIME_PRIME] THEN
          DISCH_THEN SUBST_ALL_TAC THEN
          UNDISCH_TAC `~(q0 IN (sp:num->bool) UNION Q)` THEN
          ASM_REWRITE_TAC[IN_UNION]);
        DISCH_THEN(MP_TAC o SPEC `q0:num`) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN USE_THEN "lp2" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
          UNDISCH_TAC `(vp:num->bool) SUBSET Tp UNION Q` THEN
          REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `q0:num`) THEN
          ASM_REWRITE_TAC[IN_UNION];
          REWRITE_TAC[]]]];
    DISCH_THEN(MP_TAC o SPEC `q0:num`) THEN
    ASM_SIMP_TAC[DIVIDES_REFL; MLREP_PRIME_NOT_SQUARE_DIVIDES]]);;

(* ------------------------------------------------------------------------- *)
(* MLREP_CORE_FLAT: when p does not divide N, EVERY representation over the  *)
(* trace ring with the twisted traces that reduces to rb is flat at p        *)
(* (POINTS_ES3_FLAT_AT with the trace ring in the place of its Hecke algebra *)
(* and M = 1).                                                               *)
(* ------------------------------------------------------------------------- *)

(* p is not in Q and does not divide the level when it does not divide N    *)
(* (labels "pnq", "pnl"; the hypothesis ~(p divides N) is assumed).         *)
let MLREP_CORE_PNL_TAC =
  let pnl = mlrep_parse ("~(p divides " ^ mlrep_lv ^ ")") in
  SUBGOAL_THEN `~((p:num) IN Q)` (LABEL_TAC "pnq") THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `tw_set (qb:A ring) (k:K ring) rb Sg p n Q` THEN
    REWRITE_TAC[tw_set] THEN
    DISCH_THEN(MP_TAC o SPEC `p:num` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ideal_generated (ring_of_integers (subfield_generated (qb:A ring) {}))
        {ring_of_num qb p} IN Sg`
     (fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[DIVIDES_LMUL; DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN pnl (LABEL_TAC "pnl") THENL
   [REWRITE_TAC[cohcarrier_tw_level] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(p divides N)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!d a m:num. d divides a * m /\ coprime(d,m) ==> d divides a`) THEN
    EXISTS_TAC `nproduct Q (I:num->num)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MLREP_COPRIME_NPRODUCT_PRIMES THEN
    ASM_REWRITE_TAC[I_THM] THEN X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "twq" (MATCH_MP_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "pnq" MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC];;

let MLREP_CORE_FLAT = prove
 (mlrep_ab (fun () ->
    "!" ^ mlrep_abinders () ^ " (pT:" ^ mlrep_e ^ "->K) " ^
    mlrep_fvars () ^ " (rho:(A->A)->" ^ mlrep_e ^ "^2^2). " ^
    mlrep_core_ring_hyps () ^ " /\\ (" ^ mlrep_tlh () ^ ") /\\ (" ^
    mlrep_fam () ^ ") /\\ " ^ mlrep_twistc () ^ " /\\ ~(p divides N) /\\ " ^
    mlrep_adic true ^ " /\\ " ^ mlrep_resid ^ " /\\ " ^
    mlrep_traces true (mlrep_tr true) mlrep_wi "rho" ^
    " ==> " ^ mlrep_atp true "galois_rep_flat_at"),
  let inst = CONV_RULE(DEPTH_CONV BETA_CONV)
   (ISPECL [`qb:A ring`; `r:R ring`; `k:K ring`; `alg:R->K`; mlrep_tr_tm;
            mlrep_tr_tm; mlrep_pT_v; mlrep_idE; mlrep_tl_v; mlrep_rho_v;
            `1`; `(sp:num->bool) UNION Q`; `p:num`]
     (INST_TYPE [mlrep_pt_ty,`:P`] POINTS_ES3_FLAT_AT))
  and ghr = mlrep_ab (fun () ->
    "group_homomorphism (" ^ mlrep_gq ^ ",general_linear_group " ^
    mlrep_tr true ^ ") (rho:(A->A)->" ^ mlrep_e ^ "^2^2)")
  and p1_tac =
    REWRITE_TAC[DIVIDES_ONE] THEN DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `prime 1`)) THEN
    REWRITE_TAC[PRIME_1] in
  MLREP_CORE_START_SCH_TAC
   ["tl1"; "tl2"; "tl3"; "tl4"; "fam"; "inj"; "tw"; "pn"; "adic"; "res";
    "rtr"] THEN
  MLREP_CORE_GENS_TAC THEN MLREP_CORE_FACTS_TAC THEN MLREP_CORE_PW_TAC THEN
  MLREP_CORE_RTL_TAC THEN MLREP_CORE_PNL_TAC THEN
  SUBGOAL_THEN ghr (LABEL_TAC "ghr") THENL
   [USE_THEN "adic" MP_TAC THEN SIMP_TAC[galois_rep_adic]; ALL_TAC] THEN
  MP_TAC inst THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REWRITE_TAC[RING_HOMOMORPHISM_ID];
      MATCH_MP_TAC(ISPECL
       [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
        mlrep_tr_tm; `k:K ring`; mlrep_pT_v; mlrep_rho_v;
        `rb:(A->A)->K^2^2`]
       GALOIS_REP_RESIDUE_MAP_QUOTIENT_ABSOLUTELY_IRREDUCIBLE) THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MLREP_CORE_FAMILY_TAC;
      MLREP_CORE_ALLPOINT_TAC THEN X_GEN_TAC mlrep_rhop_v THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "rpt"))) THEN
      DISCH_TAC THEN MLREP_CORE_SCHEMA_TAC (CONJUNCT2 o CONJUNCT2) THEN
      DISCH_THEN(MP_TAC o SPEC mlrep_rhop_v) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        MLREP_CORE_PTRACES_TAC p1_tac;
        DISCH_THEN MATCH_MP_TAC THEN DISCH_TAC THEN
        USE_THEN "pnl" MP_TAC THEN REWRITE_TAC[] THEN
        USE_THEN "lp1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      p1_tac];
    REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE CORE: THE RELATIONS OVER THE TRACE RING.                              *)
(* ========================================================================= *)

(* If d d x lies in the subgroup H of the unit classes, d a unit class and  *)
(* x a class, then d x is a unit class.                                     *)
let MLREP_UNIT_CLASS_OF_SIDE = prove
 (`!M (H:int->bool) d x.
        H subgroup_of unit_group(integer_mod_ring M) /\
        d IN group_carrier(unit_group(integer_mod_ring M)) /\
        x IN ring_carrier(integer_mod_ring M) /\
        ring_mul (integer_mod_ring M) (ring_mul (integer_mod_ring M) d d) x
        IN H
        ==> ring_mul (integer_mod_ring M) d x IN
            group_carrier(unit_group(integer_mod_ring M))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[subgroup_of; SUBSET; UNIT_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `d IN ring_carrier(integer_mod_ring M)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ring_mul (integer_mod_ring M) (ring_mul (integer_mod_ring M) d d) x` o
   check (fun th -> is_forall(concl th) &&
     can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "ring_unit")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_UNIT_MUL_EQ; RING_MUL]);;

let MLREP_FROBENIUS_IN_GALOIS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) v m p f.
        is_frobenius_at (k,l) h (v,m) p f
        ==> f IN group_carrier(galois_group (k,l) h)`,
  SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM]);;

let MLREP_INERTIA_IN_GALOIS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) w m ga.
        ga IN group_carrier(inertia_group (k,l) h w m)
        ==> ga IN group_carrier(galois_group (k,l) h)`,
  REWRITE_TAC[inertia_group] THEN
  SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

(* The relations at every point of the ring Trp, for every representation   *)
(* over the ring of the point (the conclusion of the statement on the       *)
(* relations at a point, at the type PT).                                   *)
let mlrep_relc () =
  "(!(a:" ^ mlrep_pt ^ " ring) j (x:" ^ mlrep_e ^ "->" ^ mlrep_pt ^
  ") (rho:(A->A)->" ^ mlrep_pt ^ "^2^2). " ^ mlrep_pw_hyps mlrep_pt ^
  " ==> " ^ mlrep_pw_concl () ^ ")";;

(* ------------------------------------------------------------------------- *)
(* MLREP_CORE_REL: EVERY representation over the trace ring with the         *)
(* twisted traces that reduces to rb satisfies REL1 and REL2: at each point  *)
(* of the family (a point of Trp) its base change does, and the points are   *)
(* jointly injective on the trace ring.                                      *)
(* ------------------------------------------------------------------------- *)

let MLREP_CORE_REL = prove
 (mlrep_ab (fun () ->
    "!" ^ mlrep_abinders () ^ " (pT:" ^ mlrep_e ^ "->K) " ^
    mlrep_fvars () ^ " (rho:(A->A)->" ^ mlrep_e ^ "^2^2). " ^
    mlrep_core_ring_hyps () ^ " /\\ (" ^ mlrep_fam () ^ ") /\\ " ^
    mlrep_relc () ^ " /\\ " ^ mlrep_adic true ^ " /\\ " ^ mlrep_resid ^
    " /\\ " ^ mlrep_traces true (mlrep_tr true) mlrep_wi "rho" ^
    " ==> " ^ mlrep_rel1 true (mlrep_tr true) mlrep_wi "rho" ^ " /\\ " ^
    mlrep_rel2 true (mlrep_tr true) mlrep_wi "rho"),
  let ghr = mlrep_ab (fun () ->
    "group_homomorphism (" ^ mlrep_gq ^ ",general_linear_group " ^
    mlrep_tr true ^ ") (rho:(A->A)->" ^ mlrep_e ^ "^2^2)")
  and mats = mlrep_ab (fun () ->
    "!ga. ga IN group_carrier " ^ mlrep_gq ^ " ==> ring_matrix " ^
    mlrep_tr true ^ " ((rho:(A->A)->" ^ mlrep_e ^ "^2^2) ga)")
  and homs = mlrep_ab (fun () ->
    "!i. i < nf ==> ring_homomorphism (" ^ mlrep_tr true ^ ",(Ai:num->" ^
    mlrep_pt ^ " ring) i) ((chi:num->" ^ mlrep_e ^ "->" ^ mlrep_pt ^
    ") i)")
  and wchi s = "((chi:num->" ^ mlrep_e ^ "->" ^ mlrep_pt ^ ") i " ^ s ^ ")"
  and rhobc =
    "(\\ga. ring_matrix_map ((chi:num->" ^ mlrep_e ^ "->" ^ mlrep_pt ^
    ") i) ((rho:(A->A)->" ^ mlrep_e ^ "^2^2) ga))"
  and aii = "((Ai:num->" ^ mlrep_pt ^ " ring) i)" in
  let bcp = (rand o concl o DEPTH_CONV BETA_CONV) (mlrep_ab (fun () ->
    "!i. i < nf ==> " ^ mlrep_rel1 true aii wchi rhobc ^ " /\\ " ^
    mlrep_rel2 true aii wchi rhobc))
  and bc_tm = mlrep_ab (fun () -> rhobc)
  and hp s = mlrep_ab (fun () -> mlrep_hop true s)
  and gq s = mlrep_parse ("(" ^ s ^ ":A->A) IN group_carrier " ^ mlrep_gq) in
  let hd_tm = hp "INR (d:int)" and he_tm = hp "INR (e:int)"
  and hq_tm = hp "INL (q:num)"
  and hdu_tm = hp ("INR " ^ mlrep_m2 "(d:int)" (mlrep_cl "(u:num)")) in
  let inTr t = list_mk_icomb "IN"
      [t; list_mk_icomb "ring_carrier" [mlrep_tr_tm]] in
  MLREP_CORE_START_MORE_TAC
   ["fam"; "inj"; "relc"; "adic"; "res"; "rtr"] THEN
  MLREP_CORE_GENS_TAC THEN MLREP_CORE_FACTS_TAC THEN
  SUBGOAL_THEN ghr (LABEL_TAC "ghr") THENL
   [USE_THEN "adic" MP_TAC THEN SIMP_TAC[galois_rep_adic]; ALL_TAC] THEN
  SUBGOAL_THEN mats (LABEL_TAC "mats") THENL
   [USE_THEN "ghr" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN homs (LABEL_TAC "homs") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "fam" (MP_TAC o C MATCH_MP (ASSUME `i < (nf:num)`)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN bcp (LABEL_TAC "bcp") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MLREP_CORE_POINT_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; mlrep_tr_tm; mlrep_pT_v;
                   mlrep_Aii; mlrep_M_v; mlrep_chii; mlrep_rho_v;
                   `rb:(A->A)->K^2^2`] MLREP_POINT_BASE_CHANGE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
    USE_THEN "relc" (MP_TAC o SPECL
     [mlrep_Aii; mlrep_M_v; mlrep_chii; bc_tm]) THEN
    CONV_TAC(LAND_CONV(DEPTH_CONV BETA_CONV)) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MAP_EVERY X_GEN_TAC
     [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`; `d:int`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN (gq "f") ASSUME_TAC THENL
     [MATCH_MP_TAC MLREP_FROBENIUS_IN_GALOIS THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `l:num`] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "mats" (ASSUME_TAC o C MATCH_MP (ASSUME (gq "f"))) THEN
    USE_THEN "homs" (ASSUME_TAC o C MATCH_MP (ASSUME `i < (nf:num)`)) THEN
    ASM_SIMP_TAC[ISPECL [mlrep_tr_tm; mlrep_Aii; mlrep_chii]
                   RING_MATRIX_TRACE_MAP;
                 ISPECL [mlrep_tr_tm; mlrep_Aii; mlrep_chii]
                   RING_MATRIX_DET_MAP] THEN
    USE_THEN "rtr" (MP_TAC o SPECL
     [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`; `d:int`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
      CONJ_TAC THENL
       [USE_THEN "dia" (MP_TAC o SPEC `d:int`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
        USE_THEN "ging" MATCH_MP_TAC THEN ASM_REWRITE_TAC[MLREP_IN_GS]];
      FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP
        RING_HOMOMORPHISM_RING_OF_NUM)];
    ALL_TAC] THEN
  let du_tm = mlrep_parse (mlrep_m2 "(d:int)" (mlrep_cl "(u:num)"))
  and h_tm = mlrep_parse (mlrep_hq true)
  and rho_sg = mk_comb(mlrep_rho_v,`sg:A->A`)
  and rho_fq = mk_comb(mlrep_rho_v,`fq:A->A`) in
  let s1_tm = list_mk_icomb "ring_mul" [mlrep_tr_tm; he_tm; hq_tm] in
  let INERTIA_TAC =
    SUBGOAL_THEN (gq "sg") ASSUME_TAC THENL
     [MATCH_MP_TAC MLREP_INERTIA_IN_GALOIS THEN
      MAP_EVERY EXISTS_TAC [`subring_generated (qb:A ring) v`; `m:A->bool`]
      THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "mats" (ASSUME_TAC o C MATCH_MP (ASSUME (gq "sg"))) THEN
    SUBGOAL_THEN (mk_conj(inTr hd_tm,inTr hdu_tm)) STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "dia" (MP_TAC o SPEC `d:int`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
        USE_THEN "dia" (MP_TAC o SPEC du_tm) THEN
        ANTS_TAC THENL
         [MATCH_MP_TAC MLREP_UNIT_CLASS_OF_SIDE THEN EXISTS_TAC h_tm THEN
          ASM_REWRITE_TAC[INTEGER_MOD_RING_CARRIER_REM];
          SIMP_TAC[]]];
      ALL_TAC] in
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`q:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`; `u:num`; `d:int`] THEN
    STRIP_TAC THEN INERTIA_TAC THEN
    MATCH_MP_TAC(ISPECL
     [mlrep_tr_tm; mlrep_Ai_v; mlrep_chi_v; `nf:num`; rho_sg; rho_sg;
      hd_tm; hdu_tm] MLREP_RELATION_OF_POINTS) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "bcp" (MP_TAC o C MATCH_MP (ASSUME `i < (nf:num)`)) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`q:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`; `u:num`; `d:int`] o
     CONJUNCT1) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC
     [`q:num`; `v:A->bool`; `m:A->bool`; `fq:A->A`; `sg:A->A`; `u:num`;
      `d:int`; `w:num`; `e:int`] THEN
    STRIP_TAC THEN INERTIA_TAC THEN
    SUBGOAL_THEN (gq "fq") ASSUME_TAC THENL
     [MATCH_MP_TAC MLREP_FROBENIUS_IN_GALOIS THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `q:num`] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "mats" (ASSUME_TAC o C MATCH_MP (ASSUME (gq "fq"))) THEN
    SUBGOAL_THEN (mk_conj(inTr he_tm,inTr hq_tm)) STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "dia" (MP_TAC o SPEC `e:int`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
        USE_THEN "ging" MATCH_MP_TAC THEN ASM_REWRITE_TAC[MLREP_IN_GS]];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL
     [mlrep_tr_tm; mlrep_Ai_v; mlrep_chi_v; `nf:num`; rho_fq; rho_sg;
      s1_tm; hdu_tm] MLREP_RELATION_OF_POINTS) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "homs" (fun th -> SUBST1_TAC(MATCH_MP
       (MATCH_MP RING_HOMOMORPHISM_MUL
         (MATCH_MP th (ASSUME `i < (nf:num)`)))
       (CONJ (ASSUME (inTr he_tm)) (ASSUME (inTr hq_tm))))) THEN
      USE_THEN "bcp" (MP_TAC o C MATCH_MP (ASSUME `i < (nf:num)`)) THEN
      DISCH_THEN(MP_TAC o SPECL
       [`q:num`; `v:A->bool`; `m:A->bool`; `fq:A->A`; `sg:A->A`; `u:num`;
        `d:int`; `w:num`; `e:int`] o CONJUNCT2) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN ACCEPT_TAC]]]);;

(* ========================================================================= *)
(* THE THEOREMS ON THE PORT'S HECKE RING.                                    *)
(* ========================================================================= *)

(* The core theorems with the Hecke ring and operators in the places of     *)
(* the variables (the binders free).                                        *)
let mlrep_c th = MLREP_CONC (SPEC_ALL th);;
let MLREP_C_POINTS = mlrep_c MLREP_CORE_POINTS;;
let MLREP_C_TRACES = mlrep_c MLREP_CORE_TRACES;;
let MLREP_C_DESCENT = mlrep_c MLREP_CORE_DESCENT;;
let MLREP_C_UNIP = mlrep_c MLREP_CORE_UNIP;;
let MLREP_C_FLAT = mlrep_c MLREP_CORE_FLAT;;
let MLREP_C_REL = mlrep_c MLREP_CORE_REL;;

(* ------------------------------------------------------------------------- *)
(* The assembly, by forward rules. The terms come from the core theorems.    *)
(* ------------------------------------------------------------------------- *)

let rec mlrep_top t =
  if is_conj t then lhand t :: mlrep_top (rand t) else [t];;
let mlrep_conj ths = end_itlist CONJ ths;;
let rec mlrep_choose ex th =
  let v,b = dest_exists(concl ex) in
  if is_exists b then CHOOSE (v,ex) (mlrep_choose (ASSUME b) th)
  else CHOOSE (v,ex) th;;

(* From the setting (th_set), the trace ring reduced (th_red), the residue  *)
(* map (th_pt: three theorems), the element cj (th_cj: three theorems), the *)
(* twisted points (th_tw), the relations at the points (th_relc) and, for   *)
(* the flat clause, ~(p divides N) (flat = Some th_pn): the representation. *)
let MLREP_ASSEMBLE th_set th_red th_pt th_cj th_tw th_relc flat =
  let d = mlrep_top(lhand(concl MLREP_C_DESCENT)) in
  let ringc = MP (SPEC_ALL MLREP_RING) th_set
  and ringtp =
    MP (SPEC_ALL (INST_TYPE [mlrep_pt_ty,`:P`] MLREP_RING_TP)) th_set in
  let cr = [th_set; ringc; ringtp; th_red] @ th_pt in
  let fam_ex = MP MLREP_C_POINTS (mlrep_conj cr)
  and tl_ex = MP MLREP_C_TRACES (mlrep_conj cr) in
  let th_tl = ASSUME (el 10 d) and th_fam = ASSUME (el 11 d) in
  let desc = MP MLREP_C_DESCENT
    (mlrep_conj (cr @ th_cj @ [th_tl; th_fam; th_tw])) in
  let rv,b = dest_exists(concl desc) in
  let d5 = CONJUNCTS (ASSUME b) in
  let adic = el 0 d5 and resid = el 1 d5 and traces = el 2 d5
  and unram = el 3 d5 and detcyc = el 4 d5 in
  let unip = MP MLREP_C_UNIP
    (mlrep_conj (cr @ [th_tl; th_fam; th_tw; adic; traces]))
  and rel = MP MLREP_C_REL
    (mlrep_conj (cr @ [th_fam; th_relc; adic; resid; traces])) in
  let atp = match flat with
      None -> []
    | Some th_pn ->
        [MP MLREP_C_FLAT (mlrep_conj
          (cr @ [th_tl; th_fam; th_tw; th_pn; adic; resid; traces]))] in
  let body = mlrep_conj
    ([adic; resid; traces; unram; detcyc] @ atp @
     [unip; CONJUNCT1 rel; CONJUNCT2 rel]) in
  let ex = EXISTS (mk_exists(rv,concl body),rv) body in
  mlrep_choose tl_ex (mlrep_choose fam_ex (CHOOSE (rv,desc) ex));;

(* Three statements: the trace ring is reduced (it follows from the         *)
(* statement ML_REDUCED_TQ below); the twisted point of a point of the      *)
(* trace ring (the statement MLREP_POINT_TWIST) and the relations at a      *)
(* point of Trp (points with rings of the type PT: the statement            *)
(* MLREP_PW_RELATIONS).                                                     *)
let mlrep_red_stm = mlrep_parse
  ("!" ^ mlrep_binders true ^ ". " ^ mlrep_setting true ^ " ==> radical " ^
   mlrep_tr true ^ " {ring_0 " ^ mlrep_tr true ^ "} = {ring_0 " ^
   mlrep_tr true ^ "}")
and mlrep_tw_stm = mlrep_parse (mlrep_stm_twist mlrep_pt)
and mlrep_pw_stm = mlrep_parse (mlrep_stm_pw mlrep_pt);;

(* ========================================================================= *)
(* THE TRACE RING IS REDUCED, FROM THE STATEMENT ML_REDUCED_TQ ON THE RINGS  *)
(* GENERATED BY OPERATORS IN THE PORT'S HECKE RING OF A TAYLOR-WILES LEVEL.  *)
(* ========================================================================= *)

(* The root al q at a prime q of a Taylor-Wiles set: its square is not q in *)
(* k (the roots x, y of the Frobenius at q are different with x y = q = 1). *)

let MLREP_TW_ROOT_SQUARE = prove
 (`!(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (k:K ring) p n
    (Q:num->bool) (sp:num->bool) (thetabar:num+int->K) (al:num->K) q.
        qbar_setting qb /\ field k /\ ring_char k = p /\ 1 <= n /\
        (!d. thetabar (INR d) = ring_1 k) /\
        ia_theta_frob qb rb k sp thetabar /\
        tw_set qb k rb Sg p n Q /\ ia_tw_alpha k thetabar Q al /\
        q IN Q /\ ~(q IN sp)
        ==> ~(ring_pow k (al q) 2 = ring_of_num k q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num` o CONJUNCT2 o
    GEN_REWRITE_RULE I [tw_set]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num (k:K ring) q = ring_1 k` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_1; RING_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(q == 1) (mod (p EXP n))` THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!p m q:num. p divides m ==> (q == 1) (mod m) ==> (q == 1) (mod p)`) THEN
    MATCH_MP_TAC DIVIDES_REXP THEN REWRITE_TAC[DIVIDES_REFL] THEN
    UNDISCH_TAC `1 <= n` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`] ML_IAC_RA82_FROB_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `f:A->A`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `y:K`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPECL [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] o
    GEN_REWRITE_RULE I [ia_theta_frob]) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num` o
    GEN_REWRITE_RULE I [ia_tw_alpha]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[RING_POW_2; RING_MUL_LID; RING_1] THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) ASSUME_TAC) THEN
  MATCH_MP_TAC(ISPECL [`k:K ring`; `(al:num->K) q`; `x:K`; `y:K`]
   (INTEGRAL_DOMAIN_RULE
     `!r (a:K) x y.
        integral_domain r /\ a IN ring_carrier r /\ x IN ring_carrier r /\
        y IN ring_carrier r /\ ~(x = y) /\
        ring_add r (ring_mul r a a) (ring_1 r) =
        ring_mul r (ring_add r x y) a /\
        ring_mul r x y = ring_1 r
        ==> ~(ring_mul r a a = ring_1 r)`)) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]);;

(* The primes of Tp and of Q divide the level of a Taylor-Wiles set exactly. *)

let MLREP_LEVEL_EXACT = prove
 (`!N (Tp:num->bool) (Q:num->bool).
        (!v. v IN Tp ==> prime v /\ v divides N /\ ~(v * v divides N)) /\
        FINITE Q /\ (!q. q IN Q ==> prime q /\ ~(q divides N))
        ==> !v. v IN Tp UNION Q
                ==> prime v /\ v divides cohcarrier_tw_level N Q /\
                    ~(v EXP 2 divides cohcarrier_tw_level N Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `v:num` THEN
  REWRITE_TAC[IN_UNION; cohcarrier_tw_level; EXP_2] THEN STRIP_TAC THENL
   [UNDISCH_TAC
     `!v. v IN Tp ==> prime v /\ v divides N /\ ~(v * v divides N)` THEN
    DISCH_THEN(MP_TAC o SPEC `v:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[DIVIDES_RMUL] THEN
    MP_TAC(SPECL [`Q:num->bool`; `I:num->num`; `v:num`]
      MLREP_COPRIME_NPRODUCT_PRIMES) THEN
    ASM_REWRITE_TAC[I_THM] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(v * v divides N)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!v a m:num. coprime(v,m) /\ v * v divides a * m
                  ==> v * v divides a`) THEN
    EXISTS_TAC `nproduct Q (I:num->num)` THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(v:num) IN Q`)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`I:num->num`; `Q:num->bool`; `v:num`] NPRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL [`Q DELETE (v:num)`; `I:num->num`; `v:num`]
      MLREP_COPRIME_NPRODUCT_PRIMES) THEN
    ASM_REWRITE_TAC[I_THM; FINITE_DELETE; IN_DELETE] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`v:num`; `N:num`] PRIME_COPRIME_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `v:num` PRIME_IMP_NZ) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `m = nproduct (Q DELETE v) (I:num->num)` THEN
    REPEAT DISCH_TAC THEN CONJ_TAC THENL
     [CONV_TAC NUMBER_RULE; DISCH_TAC] THEN
    SUBGOAL_THEN `v divides 1` MP_TAC THENL
     [MATCH_MP_TAC(NUMBER_RULE
       `!v a m:num. ~(v = 0) /\ coprime(v,a) /\ coprime(v,m) /\
                    v * v divides a * v * m
                    ==> v divides 1`) THEN
      MAP_EVERY EXISTS_TAC [`N:num`; `m:num`] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[DIVIDES_ONE] THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `prime 1` THEN REWRITE_TAC[PRIME_1]]]);;

(* A prime that is 1 modulo m does not divide m. *)

let MLREP_CONG_ONE_NOT_DIVIDES = prove
 (`!l m. prime l /\ (l == 1) (mod m) ==> ~(l divides m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `l divides 1` MP_TAC THENL
   [UNDISCH_TAC `(l:num) divides m` THEN
    UNDISCH_TAC `(l == 1) (mod m)` THEN CONV_TAC NUMBER_RULE;
    REWRITE_TAC[DIVIDES_ONE] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `prime 1` THEN REWRITE_TAC[PRIME_1]]);;

(* ------------------------------------------------------------------------- *)
(* The statement ML_REDUCED_TQ in the letters of the file that proves it     *)
(* (variables r p N Tp Q sp k alg th gs l0): for a system th of eigenvalues  *)
(* with trivial character, a prime l0 at which it is not Eisenstein, and a   *)
(* set gs of generators (primes off the level, diamonds, primes q dividing   *)
(* the level exactly with th (INL q) ^ 2 not q in k), the operators of gs    *)
(* and the scalars lie in the Hecke ring and the ring that they generate is  *)
(* reduced. The conclusion is written with the pieces of text of the trace   *)
(* ring; th and gs are then put in the places of the system ia_tw_theta      *)
(* thetabar Q al and of the generators of the trace ring.                    *)
(* ------------------------------------------------------------------------- *)

let mlrep_reduced_tq_stm =
  let hyp_tm = mlrep_parse
   ("prime p /\\ ~(p = 2) /\\ integral_domain (r:R ring) /\\ " ^
    "ring_char r = 0 /\\ field (k:K ring) /\\ " ^
    "ring_homomorphism (r,k) (alg:R->K) /\\ ~(" ^ mlrep_lv ^ " = 0) /\\ " ^
    "(!v. v IN Tp UNION Q ==> prime v /\\ v divides " ^ mlrep_lv ^
    " /\\ ~(v EXP 2 divides " ^ mlrep_lv ^ ")) /\\ " ^
    "(!t. t IN cohcarrier_gens " ^ mlrep_lv ^
    " sp ==> (th:num+int->K) t IN ring_carrier k) /\\ " ^
    "(!d. d IN " ^ mlrep_un ^ " ==> th (INR d) = ring_1 k) /\\ " ^
    "prime l0 /\\ ~(l0 IN sp) /\\ (l0 == 1) (mod " ^ mlrep_lv ^ ") /\\ " ^
    "~(th (INL l0) = ring_of_num k (l0 + 1)) /\\ " ^
    "(!t. t IN (gs:num+int->bool) ==> " ^
    "(?l. t = INL l /\\ prime l /\\ ~(l IN sp) /\\ ~(l divides " ^ mlrep_lv ^
    ")) \\/ (?d. t = INR d /\\ d IN " ^ mlrep_un ^ ") \\/ " ^
    "(?q. t = INL q /\\ prime q /\\ q divides " ^ mlrep_lv ^
    " /\\ ~(q EXP 2 divides " ^ mlrep_lv ^ ") /\\ " ^
    "~(ring_pow k (th (INL q)) 2 = ring_of_num k q)))")
  and conc_tm = mlrep_parse
   ("(!t. t IN " ^ mlrep_gs ^ " ==> " ^ mlrep_hop true "t" ^
    " IN ring_carrier " ^ mlrep_tt true ^ ") /\\ " ^
    "(!a. a IN ring_carrier r ==> " ^ mlrep_hco true "a" ^
    " IN ring_carrier " ^ mlrep_tt true ^ ") /\\ " ^
    "radical " ^ mlrep_tr true ^ " {ring_0 " ^ mlrep_tr true ^
    "} = {ring_0 " ^ mlrep_tr true ^ "}") in
  let th_v = `th:num+int->K` and gs_v = `gs:num+int->bool` in
  list_mk_forall
   ([`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`;
     `sp:num->bool`; `k:K ring`; `alg:R->K`; th_v; gs_v; `l0:num`],
    mk_imp(hyp_tm,
           subst [th_v,mlrep_parse mlrep_th; gs_v,mlrep_parse mlrep_gs]
                 conc_tm));;

(* A theorem th whose statement matches the closed term tm (instantiation   *)
(* of type variables, names of bound variables) as the theorem |- tm.       *)
let mlrep_as tm th =
  let th' = INSTANTIATE (term_match [] (concl th) tm) th in
  EQ_MP (ALPHA (concl th') tm) th';;

(* (RED), (TW), (PW): the statements ML_REDUCED_TQ, MLREP_POINT_TWIST and   *)
(* MLREP_PW_RELATIONS in the letters of this file; the statements on the    *)
(* points are taken at the type of the points of the trace ring.            *)
let MLREP_JOIN_RED = mlrep_as mlrep_reduced_tq_stm ML_REDUCED_TQ;;
let MLREP_JOIN_TW = mlrep_as mlrep_tw_stm MLREP_POINT_TWIST;;
let MLREP_JOIN_PW = mlrep_as mlrep_pw_stm MLREP_PW_RELATIONS;;

(* The trace ring of the setting is reduced, from the statement above. *)

let MLREP_RED = prove
 (mlrep_red_stm,
  let lv = mlrep_parse mlrep_lv in
  MP_TAC MLREP_JOIN_RED THEN
  DISCH_THEN(fun b10 ->
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
      STRIP_ASSUME_TAC(MATCH_MP MLREP_SETTING_BASIC th)) THEN
    SUBGOAL_THEN `integral_domain (r:R ring)` ASSUME_TAC THENL
     [UNDISCH_TAC `DVR (r:R ring)` THEN
      SIMP_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE (Q:num->bool) /\
      (!q. q IN Q ==> prime q /\ ~(q divides N) /\ ~(q IN sp))`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [tw_set]) THEN
      MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `q:num` THEN
      ASM_CASES_TAC `(q:num) IN Q` THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(MESON[DIVIDES_RMUL]
       `!(P:num->bool) N p sp q.
          (!l. prime l /\ l divides N * p ==> P l) /\
          (!l. prime l /\ l IN sp ==> P l) /\ prime q /\ ~P q
          ==> ~(q divides N) /\ ~(q IN sp)`) THEN
      EXISTS_TAC
       `\l. ideal_generated
             (ring_of_integers (subfield_generated (qb:A ring) {}))
             {ring_of_num qb l} IN (Sg:(A->bool)->bool)` THEN
      EXISTS_TAC `p:num` THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `Tp:num->bool`; `Q:num->bool`]
      MLREP_LEVEL_EXACT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(LABEL_TAC "lev")] THEN
    FIRST_ASSUM(MP_TAC o SPEC lv o
      GEN_REWRITE_RULE I [ml_non_eisenstein]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l0:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~((l0:num) IN Q)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(SPECL [`l0:num`; lv] MLREP_CONG_ONE_NOT_DIVIDES) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_UNION];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ia_tw_theta (thetabar:num+int->K) Q al (INL l0) = thetabar (INL l0)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[MLREP_TW_THETA]; ALL_TAC] THEN
    MP_TAC(SPECL
     [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`;
      `sp:num->bool`; `k:K ring`; `alg:R->K`; mlrep_parse mlrep_th;
      mlrep_parse mlrep_gs; `l0:num`] b10) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MLREP_TW_THETA] THEN
      REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `t:num+int` THEN
      STRIP_TAC THENL
       [DISJ1_TAC THEN EXISTS_TAC `lg:num` THEN ASM_REWRITE_TAC[];
        DISJ2_TAC THEN DISJ1_TAC THEN EXISTS_TAC `dg:int` THEN
        ASM_REWRITE_TAC[];
        DISJ2_TAC THEN DISJ2_TAC THEN EXISTS_TAC `qg:num` THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "lev" (MP_TAC o SPEC `qg:num`) THEN
        REWRITE_TAC[IN_UNION] THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[MLREP_TW_THETA] THEN
        MATCH_MP_TAC(ISPECL
         [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`;
          `k:K ring`; `p:num`; `n:num`; `Q:num->bool`; `sp:num->bool`;
          `thetabar:num+int->K`; `al:num->K`; `qg:num`]
         MLREP_TW_ROOT_SQUARE) THEN
        ASM_SIMP_TAC[]];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)]));;

(* A statement "hyps /\ H ==> C" at the binders, with the setting proved:   *)
(* "!extra. H ==> C" (the first 33 conjuncts of the antecedent are the      *)
(* setting; extra = the variables after the binders).                       *)
let mlrep_under_setting stm_th th_set extra =
  let th = SPEC_ALL stm_th in
  let hs = snd(chop_list 33 (conjuncts(lhand(concl th)))) in
  let h = list_mk_conj hs in
  GENL extra (DISCH h (MP th
    (mlrep_conj (CONJUNCTS th_set @ CONJUNCTS (ASSUME h)))));;

(* ------------------------------------------------------------------------- *)
(* The statements of the representation (the pieces of text of the terms:    *)
(* an arbitrary Tp for gn = true; Tp = {} for gn = false).                   *)
(* ------------------------------------------------------------------------- *)

let mlrep_chi gn =
  "!" ^ mlrep_binders gn ^ " (cj:A->A). " ^
  mlrep_setting gn ^ " /\\ " ^ mlrep_cj_hyps ^ " /\\ ~(p divides N) ==> " ^
  "!pT. " ^ mlrep_pt_hyps gn ^ " ==> " ^
  mlrep_rep_clauses gn "galois_rep_flat_at";;

let mlrep_chi_strict gn =
  "!" ^ mlrep_binders gn ^ " (cj:A->A). " ^
  mlrep_setting gn ^ " /\\ " ^ mlrep_cj_hyps ^
  " /\\ p divides N /\\ ~(p EXP 2 divides N) /\\ " ^ mlrep_newp gn mlrep_pt ^
  " ==> !pT. " ^ mlrep_pt_hyps gn ^ " ==> " ^
  mlrep_rep_clauses gn "galois_rep_strict_ordinary_at";;

let mlrep_base_text () =
  "!" ^ mlrep_binders true ^ " (cj:A->A). " ^
  mlrep_setting true ^ " /\\ " ^ mlrep_cj_hyps ^ " ==> " ^
  "!pT. " ^ mlrep_pt_hyps true ^ " ==> " ^ mlrep_rep_clauses true "";;
let mlrep_flat_any_text () =
  "!" ^ mlrep_binders true ^ ". " ^
  mlrep_setting true ^ " /\\ ~(p divides N) ==> " ^
  "!pT. " ^ mlrep_pt_hyps true ^ " ==> " ^
  "!rho:(A->A)->" ^ mlrep_e ^ "^2^2. " ^
  mlrep_adic true ^ " /\\ " ^ mlrep_resid ^ " /\\ " ^
  mlrep_traces true (mlrep_tr true) mlrep_wi "rho" ^ " ==> " ^
  mlrep_atp true "galois_rep_flat_at";;

(* The theorem stm, for a statement                                         *)
(* stm of the shape !binders cj. A2 ==> !pT. A3 ==> ?rho.                   *)
(* (flat: the statement has ~(p divides N) as the last conjunct of A2).     *)
let MLREP_FINAL stm flat =
  let vars,body = strip_forall stm in
  let a2,r2 = dest_imp body in
  let pTv,r3 = dest_forall r2 in
  let a3 = lhand r3 in
  let red_s = MLREP_RED
  and tw_s = MLREP_JOIN_TW
  and pw_s = MLREP_JOIN_PW in
  let c2 = CONJUNCTS (ASSUME a2) in
  let th_set = mlrep_conj (fst(chop_list 33 c2)) in
  let th_cj = fst(chop_list 3 (snd(chop_list 33 c2))) in
  let th_pt = CONJUNCTS (ASSUME a3) in
  let th_red = MP (SPEC_ALL red_s) th_set in
  let after14 th = snd(chop_list 14 (fst(strip_forall(concl th)))) in
  let th_tw = mlrep_under_setting tw_s th_set (after14 tw_s) in
  let th_relc = mlrep_under_setting pw_s th_set (after14 pw_s) in
  let fl = if flat then Some (el 36 c2) else None in
  let th = MLREP_ASSEMBLE th_set th_red th_pt th_cj th_tw th_relc fl in
  GENL vars (DISCH a2 (GEN pTv (DISCH a3 th)));;

let MLREP_BASE = MLREP_FINAL (mlrep_parse (mlrep_base_text ())) false;;
let ML_REP_CHI_GEN = MLREP_FINAL (mlrep_parse (mlrep_chi true)) true;;

(* ML_REP_CHI: the case Tp = {} in the letters of the first version. *)
let ML_REP_CHI =
  let th = ML_REP_CHI_GEN in
  let vs = fst(strip_forall(concl th)) in
  let tp = el 6 vs in
  let th1 = SPECL (map (fun v -> if v = tp then `{}:num->bool` else v) vs)
                  th in
  let th2 = REWRITE_RULE[UNION_EMPTY; NOT_IN_EMPTY] th1 in
  GENL (filter (fun v -> not (v = tp)) vs) th2;;

(* ------------------------------------------------------------------------- *)
(* MLREP_FLAT_ANY: the flat condition for EVERY representation over the      *)
(* trace ring with the twisted traces that reduces to rb, from the           *)
(* statement ML_REDUCED_TQ and the twisted points.                           *)
(* ------------------------------------------------------------------------- *)

let MLREP_FLAT_ANY =
  let stm = mlrep_parse (mlrep_flat_any_text ()) in
  let vars,body = strip_forall stm in
  let a2,r2 = dest_imp body in
  let pTv,r3 = dest_forall r2 in
  let a3,r4 = dest_imp r3 in
  let rv,r5 = dest_forall r4 in
  let a4 = lhand r5 in
  let red_s = MLREP_RED
  and tw_s = MLREP_JOIN_TW in
  let c2 = CONJUNCTS (ASSUME a2) in
  let th_set = mlrep_conj (fst(chop_list 33 c2)) and th_pn = el 33 c2 in
  let th_pt = CONJUNCTS (ASSUME a3) in
  let th_red = MP (SPEC_ALL red_s) th_set in
  let after14 th = snd(chop_list 14 (fst(strip_forall(concl th)))) in
  let th_tw = mlrep_under_setting tw_s th_set (after14 tw_s) in
  let d = mlrep_top(lhand(concl MLREP_C_DESCENT)) in
  let ringc = MP (SPEC_ALL MLREP_RING) th_set
  and ringtp =
    MP (SPEC_ALL (INST_TYPE [mlrep_pt_ty,`:P`] MLREP_RING_TP)) th_set in
  let cr = [th_set; ringc; ringtp; th_red] @ th_pt in
  let fam_ex = MP MLREP_C_POINTS (mlrep_conj cr)
  and tl_ex = MP MLREP_C_TRACES (mlrep_conj cr) in
  let th_tl = ASSUME (el 10 d) and th_fam = ASSUME (el 11 d) in
  let c4 = CONJUNCTS (ASSUME a4) in
  let fl = MP MLREP_C_FLAT (mlrep_conj
    (cr @ [th_tl; th_fam; th_tw; th_pn] @ c4)) in
  let th = mlrep_choose tl_ex (mlrep_choose fam_ex fl) in
  GENL vars (DISCH a2 (GEN pTv (DISCH a3 (GEN rv (DISCH a4 th)))));;

(* ------------------------------------------------------------------------- *)
(* ML_REP_UNTWISTED: the untwisted representation over the Hecke ring,       *)
(* from the statement on the untwisting of EVERY representation with the     *)
(* clauses of MLREP_BASE (the statement MLREP_UNTWIST_ANY).                  *)
(* ------------------------------------------------------------------------- *)

let mlrep_untw () =
  let tt = mlrep_tt true in
  "galois_rep_adic " ^ mlrep_q0 ^ " I " ^ tt ^ " (ring_kernel (" ^ tt ^
  ",k) pF) rhu /\\ " ^
  "(!s. s IN group_carrier " ^ mlrep_gq ^
  " ==> ring_matrix_map pF (rhu s) = rb s) /\\ " ^
  "(!l (v:A->bool) (m:A->bool) (f:A->A). prime l /\\ ~(l IN sp) /\\ " ^
  "~(l divides " ^ mlrep_lv ^ " * p) /\\ valuation_lies_over qb (v,m) l /\\ " ^
  "is_frobenius_at " ^ mlrep_q0 ^ " I (v,m) l f " ^
  "==> ring_matrix_trace " ^ tt ^ " (rhu f) = " ^ mlrep_hop true "INL l" ^
  " /\\ ring_matrix_det " ^ tt ^ " (rhu f) = ring_mul " ^ tt ^
  " (ring_of_num " ^ tt ^ " l) " ^ mlrep_hop true ("INR " ^ mlrep_cl "l") ^
  ") /\\ " ^
  mlrep_unram tt "rhu" ^ " /\\ " ^
  mlrep_r2u true tt "rhu" ^ " /\\ " ^ mlrep_r2pu true tt "rhu" ^ " /\\ " ^
  mlrep_unip true tt "rhu" ^ " /\\ " ^
  "(!s w e. s IN group_carrier " ^ mlrep_gq ^ " /\\ " ^
  "(!z. z IN ring_carrier qb /\\ ring_pow qb z " ^ mlrep_lv ^
  " = ring_1 qb ==> s z = ring_pow qb z w) /\\ e IN " ^ mlrep_un ^ " /\\ " ^
  mlrep_m3 "e" "e" (mlrep_cl "w") ^ " IN " ^ mlrep_hq true ^
  " ==> rho s = ring_matrix_mul " ^ tt ^ " (ring_matrix_scalar " ^ tt ^
  " " ^ mlrep_hop true "INR e" ^ ") (rhu s))";;

let mlrep_unt_stm = mlrep_parse
 ("!" ^ mlrep_binders true ^ ". " ^ mlrep_setting true ^ " ==> " ^
  "!pT pF. " ^ mlrep_pt_hyps true ^ " /\\ " ^ mlrep_pf_hyps true ^ " ==> " ^
  "!rho:(A->A)->" ^ mlrep_e ^ "^2^2. " ^ mlrep_rep_body true "" ^ " ==> " ^
  "?rhu:(A->A)->" ^ mlrep_e ^ "^2^2. " ^ mlrep_untw ());;

(* (UNT): the statement MLREP_UNTWIST_ANY in the letters of this file. *)
let MLREP_JOIN_UNT = mlrep_as mlrep_unt_stm MLREP_UNTWIST_ANY;;

let mlrep_untwisted_text () =
  "!" ^ mlrep_binders true ^ " (cj:A->A). " ^
  mlrep_setting true ^ " /\\ " ^ mlrep_cj_hyps ^ " ==> " ^
  "!pT pF. " ^ mlrep_pt_hyps true ^ " /\\ " ^ mlrep_pf_hyps true ^ " ==> " ^
  "?(rho:(A->A)->" ^ mlrep_e ^ "^2^2) (rhu:(A->A)->" ^ mlrep_e ^ "^2^2). " ^
  mlrep_rep_body true "" ^ " /\\ " ^ mlrep_untw ();;

let ML_REP_UNTWISTED =
  let stm = mlrep_parse (mlrep_untwisted_text ()) in
  let vars,body = strip_forall stm in
  let a2,r2 = dest_imp body in
  let pvs,r3 = strip_forall r2 in
  let a3 = lhand r3 in
  let c2 = CONJUNCTS (ASSUME a2) and c3 = CONJUNCTS (ASSUME a3) in
  let th_set = mlrep_conj (fst(chop_list 33 c2)) in
  let th_pt = mlrep_conj (fst(chop_list 3 c3)) in
  let base_ex =
    MP (SPEC (hd pvs) (MP (SPECL vars MLREP_BASE) (ASSUME a2))) th_pt in
  let unt = MP (SPECL pvs (MP (SPECL (fst(chop_list 14 vars)) MLREP_JOIN_UNT)
                              th_set)) (ASSUME a3) in
  let rho,bb = dest_exists(concl base_ex) in
  let base_b = ASSUME bb in
  let u = MP (SPEC rho unt) base_b in
  let rhu,ub = dest_exists(concl u) in
  let body_th = mlrep_conj (CONJUNCTS base_b @ CONJUNCTS (ASSUME ub)) in
  let ex2 = EXISTS (mk_exists(rhu,concl body_th),rhu) body_th in
  let ex1 = EXISTS (mk_exists(rho,concl ex2),rho) ex2 in
  let th = CHOOSE (rho,base_ex) (CHOOSE (rhu,u) ex1) in
  GENL vars (DISCH a2 (GENL pvs (DISCH a3 th)));;

the_interface := ml_aut_repchi_saved_interface;;
type_invention_error := ml_aut_repchi_saved_tie;;
