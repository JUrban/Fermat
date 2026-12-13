(* ========================================================================= *)
(* Modularity lifting: THE TOP OF THE FLAT CHAIN of inserted primes on the   *)
(* side of the Hecke rings: every point of the top Hecke ring is the system  *)
(* of a newform (the tie of the R = T theorem with the eigenforms).          *)
(*                                                                           *)
(* THE CHAIN (FLT/ml_rt_chain_rungs.ml). Inserted primes qi 0, ..,           *)
(* qi (ni - 1); levels NI ix for ix <= ni with NI ni the minimal level and   *)
(* NI ix = NI (SUC ix) * qi ix EXP 2; ONE set of primes Smin UNION {qi j |   *)
(* j < ni} for all indices; the DATA of the chain: for every index the Hecke *)
(* data of the level NI ix (the systems thI ix and tbI ix, a corner          *)
(* realization, a representation rT ix with the clauses of ML_T1_RHO, a      *)
(* point piTI ix), the clauses that link neighbouring levels, and the system *)
(* of the minimal level at the set Smin. The Hecke rings and their structure *)
(* maps are lambda terms in the index.                                       *)
(*                                                                           *)
(* MAIN STATEMENT. CHAIN_TIE_FLAT: under the frame of the lift for a curve   *)
(* good at p (the curve, its minimal level N0, the set Smin, the chain and   *)
(* the coefficient ring l) and the DATA of the chain with NI ni = N0, every  *)
(* homomorphism x of the top Hecke ring (the local Hecke algebra of the      *)
(* level NI 0) to l over l is the system of an eigenform: there are a level  *)
(* N, not 0, prime to p, with its primes in Smin or inserted, squares only   *)
(* at inserted primes and no cube, a normalized eigenform fm of weight 2 and *)
(* level N, and a monomorphism e of the ring of its coefficients at the      *)
(* primes q outside Smin that are not inserted into l such that the trace of *)
(* x (rT 0 t) is e (a_q (fm)) at every Frobenius element t at such a prime   *)
(* q.                                                                        *)
(*                                                                           *)
(* GENERAL STATEMENTS (no frame, any minimal level, no clause of the         *)
(* representation beyond "a homomorphism whose traces at the Frobenius       *)
(* elements outside the set are the T_q"):                                   *)
(*  MLJF_TRACE_OF_POINT      the traces of a point composed with a           *)
(*                           representation at the Frobenius elements;       *)
(*  MLJF_POINT_NEWFORM_TRACES  a point of the local Hecke algebra of a level *)
(*                           N in a domain of characteristic 0 is the system *)
(*                           of a newform of a level dividing N, with the    *)
(*                           traces of the representation;                   *)
(*  MLJF_TIE_LEVEL           the same at a set Smin UNION {qi j | j < ni},   *)
(*                           in the words of the R = T theorems;             *)
(*  MLJF_CHAIN_TIE           the same at the top of a chain above any        *)
(*                           minimal level n0 with the hypotheses of         *)
(*                           MLJR_LEVELS_FRAME: the level N of the newform   *)
(*                           divides NI 0, and p divides N only if p divides *)
(*                           n0 (the clause "prime to p" of the flat chain;  *)
(*                           for a chain whose levels are divisible by p the *)
(*                           other six clauses are the tie).                 *)
(* The statement and the derivation of the tie of a chain are functions of   *)
(* the family (mljf_chain_tie_tm, mljf_tie_derive: the rung theorem, the     *)
(* number of clauses of its representations, the minimal level and the facts *)
(* on it, the text of the tie), so that a chain with another minimal level   *)
(* or another family of representations can use them.                        *)
(*                                                                           *)
(* HOW THE PROOFS GO. The point restricts to a character of the Hecke        *)
(* algebra, and a character in a domain of characteristic 0 is the system of *)
(* a normalized newform f0 of a level M0 dividing N with a monomorphism e of *)
(* the ring of its coefficients outside the set (MLT1B_POINT_NEWFORM of      *)
(* FLT/ml_aut_t1b.ml). A point is a ring homomorphism, so the trace of       *)
(* its composition with the representation at a Frobenius element at q is    *)
(* the point at the trace, which is the image of T_q, which is e (a_q (f0))  *)
(* (MLRSQT_TRACE_AT_FROBENIUS of FLT/ml_aut_rungsq_tside.ml, MLT1_TTL).      *)
(* The primes of M0 lie in the set, so the primes outside the set are the    *)
(* primes outside the set that do not divide M0: the two rings of            *)
(* coefficients are equal. A divisor of the top level inherits its           *)
(* arithmetic (MLJR_LEVELS_FRAME at the index 0). CHAIN_TIE_FLAT is          *)
(* MLJF_CHAIN_TIE at the conjuncts of the frame and of the DATA of the index *)
(* 0, derived by rules (mljf_tie_derive); its statement is built by code:    *)
(* the binders, the frame and the DATA are those of the statement of the     *)
(* rungs (mljr_flat_stm), the conclusion is the tie at the lambda terms.     *)
(*                                                                           *)
(* The file defines no constant, pins the numeral priorities after its needs *)
(* line and restores the interface at its end.                               *)
(* ========================================================================= *)
(* Pruned for this repository: none of the 6 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

(* Loading. One needs line: the rungs of the chain. It is for                *)
(* MLJR_LEVELS_FRAME, MLJR_MIN_LEVEL (through mljr_min_flat), mljr_first_of  *)
(* and the terms of the chain (mljr_flat_stm, mljr_rung_parts, mljr_lams,    *)
(* mljr_lv, mljr_fn, mljr_sp, mljr_NI); in its closure: MLRSQT_TRACE_AT_     *)
(* FROBENIUS, MLRSQT_ADIC_HOMOMORPHISM, mlrsqt_from_pool, mlrsqt_first_      *)
(* consequent, mlrsqt_var and the letters of a level (FLT/                   *)
(* ml_aut_rungsq_tside.ml), ML_RUNG_SQ_TSIDE (FLT/                           *)
(* ml_aut_rungsq_tside_step.ml), MLT1B_POINT_NEWFORM (FLT/                   *)
(* ml_aut_t1b.ml), MLT1_TTL and the constant mlt1_ttl                        *)
(* (FLT/ml_aut_t1.ml).                                                       *)

let ml_rt_chain_flat_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_rt_chain_rungs.ml";;

let ml_rt_chain_flat_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 4. The tie of a chain: a derivation from the conjunction of the   *)
(* frame and of the DATA. MLJF_CHAIN_TIE is taken at the letters of the      *)
(* index 0. Its hypotheses are conjuncts of the frame (the characteristic of *)
(* qb, the Galois property, p, the chain, the coefficient ring: residue map, *)
(* noetherian, complete, a principal ideal domain of characteristic 0), the  *)
(* four facts on the minimal level (MLJR_MIN_LEVEL through mljr_min_flat for *)
(* the flat family), the two clauses of the DATA on the levels, and three    *)
(* clauses of the DATA of the index 0: the residual character, the           *)
(* representation is adic (so a homomorphism), its traces at the Frobenius   *)
(* elements. The clause "p does not divide N" follows when p does not divide *)
(* the minimal level; the rings and structure maps of the statement are beta *)
(* redexes of the lambda terms at 0.                                         *)
(* ========================================================================= *)

(* exth = |- ?vs. P and th = .., P |- C with no variable of vs free in C or  *)
(* in the other hypotheses: |- C.                                            *)

let rec mljf_chooses (vs:term list) (exth:thm) (th:thm) =
  match vs with
    [] -> PROVE_HYP exth th
  | v::rest ->
      let x,b = dest_exists(concl exth) in
      CHOOSE (v,exth) (mljf_chooses rest (ASSUME (vsubst [v,x] b)) th);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain_flat_saved_interface;;
type_invention_error := ml_rt_chain_flat_saved_tie;;
