(* ========================================================================= *)
(* Modularity lifting: THE RUNG AT THE RESIDUE CHARACTERISTIC p ON THE SIDE  *)
(* OF THE HECKE RINGS, as a rung of line type between the corners of the     *)
(* levels N and N p (p does not divide N), in the letters of the R = T       *)
(* theorem for the ordinary level on the top of a chain of primes of line    *)
(* type: the lower level in the letters of that chain at the index 0, the    *)
(* level N p in the letters Tho, hTo, pTo, rTo, Fro, piTo, Moo, eTo, Bo, the *)
(* maps im, jm, the element dl, and P0, alpha, sg for the line at p of the   *)
(* upper point.                                                              *)
(*                                                                           *)
(* The data of a level are those of FLT/ml_aut_rungln_tside.ml: the          *)
(* image ring (Ti, sT, eI) of the local Hecke algebra Th in the              *)
(* endomorphisms of the localized module Mo, its residue map pTi, the        *)
(* representation g |-> ring_matrix_map sT (rT g), a point piTi over the     *)
(* coefficient ring l.                                                       *)
(*                                                                           *)
(* MAIN STATEMENTS                                                           *)
(*  MLRLP_HECKE_PAIR_AT_P: from the hypotheses of ML_T1_HECKE_AT_P (the      *)
(*    corner of the level N, a flat representation rT over Th with ordinary  *)
(*    and absolutely irreducible residue)                                    *)
(*    elements tq, a of Th: tq acts on Mo as T_p; a a + p = tq a             *)
(*    on Mo; a and tq have the same residue, which is not 0.                 *)
(*  ML_RUNG_LN_TSIDE_P: the 55 clauses of the rung at p for these data and   *)
(*    for elements tq, a of Th with the first two properties and the residue *)
(*    thetabar' (INL p) of a; the witnesses are im, jm (the maps of          *)
(*    MLRLN_RUNG_MAPS at q = p), P0 and sg, at dl = sT of the element of     *)
(*    that theorem and alpha = piTi (sT a).                                  *)
(*    Of the representation rT'                                              *)
(*    of the level N p the six clauses of a datum are asked; that it is      *)
(*    ordinary at p and has a line at every prime tl j are conclusions       *)
(*    (MLRLN_POINTS_ORDINARY_AT at the points of Th'; ML_RUNG_LN_LINE_AT at  *)
(*    the level N p). Asked in their own words: a line at p of the lower     *)
(*    point (a matrix Plow over l whose first column is stable under the     *)
(*    decomposition group, the inertia group trivial modulo it, every        *)
(*    Frobenius element acting by alpha modulo it), and alpha^2 - 1 not 0    *)
(*    in l.                                                                  *)
(*                                                                           *)
(* The file defines no constant, pins the numeral priorities after its needs *)
(* lines and restores the interface at its end.                              *)
(* ========================================================================= *)

let ml_aut_rungln_tside_p_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* ML_RUNG_LN_LINE_AT: the line at a prime of line type of the               *)
(* representation over the image ring of one level.                          *)
needs "FLT/ml_aut_rungln_lines.ml";;
(* MLRLN_POINTS_ORDINARY_AT, MLRLN_UPPER_LINE; in its closure the rung of    *)
(* line type (FLT/ml_aut_rungln_tside.ml: the text of the rung, the          *)
(* tools of the derivation, the lemmas on image rings) and the maps of the   *)
(* rung (FLT/ml_aut_rungln.ml: MLRLN_RUNG_MAPS, MLRLN_DELTA_IDEAL).          *)
type_invention_error := false;;
needs "FLT/ml_aut_rungln_level.ml";;
(* MG_ES0_OF_G1_LEVEL and MG_PA_FLAT: the Galois representations at the      *)
(* points of the Hecke algebras and their flatness at p, on which            *)
(* ML_RUNG_LN_LINE_AT and MLRLN_POINTS_ORDINARY_AT rest.                     *)
type_invention_error := false;;
needs "FLT/mg_es0_of_g1.ml";;
type_invention_error := false;;
needs "FLT/mg_pa_flat.ml";;

let ml_aut_rungln_tside_p_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. THE TEXT OF THE RUNG AT p: 55 clauses in letters, made from    *)
(* the 56 clauses of the insert rung (mlrsqt_rung_text of FLT/               *)
(* ml_aut_rungsq_tside.ml: the index kk the upper level, SUC kk the lower).  *)
(* The upper level is written in the letters Tho, .., Bo, im, jm, dl, the    *)
(* lower level in the letters of the line chain at the index 0; the rings    *)
(* have a type Z. In this order: the point of the lower level (4 clauses);   *)
(* the ring Tho (6); rTo adic, unramified outside Smin, the inserted primes  *)
(* qi and the primes tl j of line type, reducing to r, with cyclotomic       *)
(* determinant, ORDINARY at p, unipotent on Smin, with a line at every tl j  *)
(* (7); the point piTo, the module Moo, the pairing Bo, the traces, the      *)
(* eigenspace and THE RANK CLAUSE AS AN EQUATION (15); the module and the    *)
(* pairing of the lower level (7); the maps, dl, the ideal of the value of   *)
(* dl, the eigenspaces, the equal traces (8); the line at p of the upper     *)
(* point: P0, sg, alpha (7); alpha^2 - 1 is not 0.                           *)
(* ========================================================================= *)

let mlrlp_zero = `0`;;

(* The seven clauses on the line at p of a representation rho over l. *)

let mlrlp_line_tpl =
 [`ring_matrix (l:L ring) (P0:L^2^2)`;
  `ring_unit (l:L ring) (ring_matrix_det l (P0:L^2^2))`;
  `!g. g IN group_carrier
            (decomposition_group (subfield_generated (qb:A ring) {},qb)
               (I:A->A)
               ((M:num->A->bool) p INTER ring_carrier(ring_of_integers qb)))
       ==> ring_matrix_vector_mul (l:L ring) ((rho:(A->A)->L^2^2) g)
             (lambda i. (P0:L^2^2)$i$1) IN
           ring_vector_line l (lambda i. P0$i$1)`;
  `!g x. g IN group_carrier
              (inertia_group (subfield_generated (qb:A ring) {},qb) (I:A->A)
                 (ring_of_integers qb)
                 ((M:num->A->bool) p INTER
                  ring_carrier(ring_of_integers qb))) /\
         ring_vector (l:L ring) x
         ==> ((lambda i. ring_sub l
                (ring_matrix_vector_mul l ((rho:(A->A)->L^2^2) g) x$i)
                (x$i)):L^2) IN
             ring_vector_line l (lambda i. (P0:L^2^2)$i$1)`;
  `(sg:A->A) IN group_carrier
     (decomposition_group (subfield_generated (qb:A ring) {},qb) (I:A->A)
        ((M:num->A->bool) p INTER ring_carrier(ring_of_integers qb)))`;
  `(alpha:L) IN ring_carrier (l:L ring)`;
  `!x. ring_vector (l:L ring) x
       ==> ((lambda i. ring_sub l
              (ring_matrix_vector_mul l ((rho:(A->A)->L^2^2) (sg:A->A)) x$i)
              (ring_mul l alpha (x$i))):L^2) IN
           ring_vector_line l (lambda i. (P0:L^2^2)$i$1)`];;

let mlrlp_tpl_ord =
 `galois_rep_ordinary_at (subfield_generated (qb:A ring) {},qb) (I:A->A)
    (a:Z ring) (rho:(A->A)->Z^2^2) p`;;

let mlrlp_alpha_unit =
 `ring_sub (l:L ring) (ring_pow l (alpha:L) 2) (ring_1 l)`;;

(* The seven clauses at the representation \g. ring_matrix_map pt (rr g).   *)

let mlrlp_line_at (pt:term) (rr:term) =
  let gv = `g:A->A` in
  let lam = mk_abs(gv,list_mk_icomb "ring_matrix_map" [pt; mk_comb(rr,gv)]) in
  map (fun t -> mlrlnt_beta_at [lam] (vsubst [lam,`rho:(A->A)->L^2^2`] t))
      mlrlp_line_tpl;;

let mlrlp_rung_text =
  let cl0 = conjuncts mlrsqt_rung_text in
  if length cl0 <> 56 then failwith "mlrlp_rung_text: 56 clauses" else
  let fv0 = frees mlrsqt_rung_text in
  let tyz = [`:Z`,`:T`] in
  let kk = mlrsqt_kk in
  let sk = mk_comb(`SUC`,kk) in
  let v0 nm =
    let x = mlrsqt_var fv0 nm in mk_var(nm,type_subst tyz (type_of x)) in
  let low = map (fun (old,nw) ->
      let x = v0 old in
      mk_comb(mk_var(nw,type_of x),mlrlp_zero),mk_comb(x,sk))
    ["ThI","ThL"; "hTI","hTL"; "pTI","pTL"; "rT","rL"; "FrI","FrL";
     "piTI","piTL"; "MoI","MoL"; "eTI","eTL"; "BI","BL"]
  and upp = map (fun (old,nw) ->
      let x = v0 old in
      mk_var(nw,snd(dest_fun_ty(type_of x))),mk_comb(x,kk))
    ["ThI","Tho"; "hTI","hTo"; "pTI","pTo"; "rT","rTo"; "FrI","Fro";
     "piTI","piTo"; "MoI","Moo"; "eTI","eTo"; "BI","Bo"; "imI","im";
     "jmI","jm"; "dlI","dl"] in
  let ls tm = subst (low @ upp) (inst tyz tm) in
  let c n = ls(el (n - 1) cl0) in
  let uv nm = fst(find (fun (x,_) -> fst(dest_var x) = nm) upp) in
  let tho = uv "Tho" and pto = uv "pTo" and rto = uv "rTo"
  and pito = uv "piTo" in
  let tpl tm =
    vsubst [tho,`a:Z ring`; pto,`pa:Z->K`; rto,`rho:(A->A)->Z^2^2`;
            mlrlp_zero,`ix:num`] tm in
  let _,b54 = dest_forall(c 54) in
  let i100 = mk_eq(lhs(rand b54),
    vsubst [mlrlp_alpha_unit,`u:L`] `ideal_generated (l:L ring) {u}`) in
  let cls =
    map c (37--40) @ map c (1--7) @ [tpl mlrlnt_tpl_unram; c 9; c 10;
    tpl mlrlp_tpl_ord; c 12; tpl mlrlnt_tpl_line] @ map c (13--27) @
    map c (41--47) @ map c (49--53) @ [i100; c 55; c 56] @
    mlrlp_line_at pito rto @
    [mk_neg(mk_eq(mlrlp_alpha_unit,`ring_0 (l:L ring)`))] in
  if length cls <> 55 then failwith "mlrlp_rung_text: 55 clauses" else
  if exists (free_in kk) cls then failwith "mlrlp_rung_text: the index"
  else cls;;

(* ========================================================================= *)
(* Section 2. GENERAL LEMMAS.                                                *)
(* ========================================================================= *)

(* The primes of N p in the frame of a chain of primes of line type whose    *)
(* set Smin holds p.                                                         *)

let MLRLP_FRAME_UP_PRIMES = prove
 (`!N (Smin:num->bool) p ni (qi:num->num) nl (tl:num->num).
        prime p /\ p IN Smin /\
        (!q. prime q /\ q divides N
             ==> q IN Smin \/ (?j. j < ni /\ q = qi j) \/
                 (?j. 0 <= j /\ j < nl /\ q = tl j))
        ==> !q. prime q /\ q divides N * p
                ==> q IN Smin \/ (?j. j < ni /\ q = qi j) \/
                    (?j. 0 <= j /\ j < nl /\ q = tl j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `p:num`; `q:num`] MLRLNT_PRIME_DIVIDES_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* In a local ring l with residue field k in which p is not a unit: an       *)
(* element x with nonzero residue is a unit, and so is x^2 - p.              *)

let MLRLP_UNIT_ROOT = prove
 (`!(l:L ring) (k:K ring) (pl:L->K) x p.
        residue_map (l,k) pl /\ x IN ring_carrier l /\
        ~(pl x = ring_0 k) /\ ~ring_unit l (ring_of_num l p)
        ==> ring_unit l x /\
            ring_unit l (ring_sub l (ring_pow l x 2) (ring_of_num l p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC MLRLNT_UNITS THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `pl:L->K`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_homomorphism (l,k) (pl:L->K) /\ integral_domain k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `residue_map (l,k) (pl:L->K)` THEN
      SIMP_TAC[residue_map; ring_epimorphism];
      ASM_MESON_TAC[RESIDUE_MAP_FIELD; FIELD_IMP_INTEGRAL_DOMAIN]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (k:K ring) p = ring_0 k` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`;
                   `ring_of_num (l:L ring) p`] RESIDUE_MAP_UNIT) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(pl:L->K) x IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0]);;

(* In the residue field k of l, where p is 0: the square of a nonzero        *)
(* element is not p; every z is a root of X^2 - z X + p.                     *)

let MLRLP_RESIDUE_CHAR = prove
 (`!(l:L ring) (k:K ring) (pl:L->K) p.
        residue_map (l,k) pl /\ ~ring_unit l (ring_of_num l p)
        ==> ring_of_num k p = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (l,k) (pl:L->K)` ASSUME_TAC THENL
   [UNDISCH_TAC `residue_map (l,k) (pl:L->K)` THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`;
                 `ring_of_num (l:L ring) p`] RESIDUE_MAP_UNIT) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]));;

let MLRLP_SQ_NE = prove
 (`!(l:L ring) (k:K ring) (pl:L->K) z p.
        residue_map (l,k) pl /\ z IN ring_carrier k /\ ~(z = ring_0 k) /\
        ~ring_unit l (ring_of_num l p)
        ==> ring_of_num k p = ring_0 k /\
            ~(ring_pow k z 2 = ring_of_num k p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (l,k) (pl:L->K) /\ integral_domain k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `residue_map (l,k) (pl:L->K)` THEN
      SIMP_TAC[residue_map; ring_epimorphism];
      ASM_MESON_TAC[RESIDUE_MAP_FIELD; FIELD_IMP_INTEGRAL_DOMAIN]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (k:K ring) p = ring_0 k`
  (fun th -> REWRITE_TAC[th]) THENL
   [MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`;
                   `ring_of_num (l:L ring) p`] RESIDUE_MAP_UNIT) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]);
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0]);;

let MLRLP_SELF_ROOT = prove
 (`!(k:K ring) z n.
        z IN ring_carrier k /\ ring_of_num k n = ring_0 k
        ==> ring_add k (ring_sub k (ring_mul k z z) (ring_mul k z z))
                       (ring_of_num k n) = ring_0 k`,
  SIMP_TAC[RING_SUB_REFL; RING_MUL; RING_ADD_LZERO; RING_0]);;

(* A representation rr over a ring a with trace t q and determinant q at     *)
(* the Frobenius elements at the primes q outside sx, and a homomorphism pt  *)
(* of a to l: the same for g |-> ring_matrix_map pt (rr g) with pt (t q).    *)

let MLRLP_POINT_TRACES = prove
 (`!(qb:A ring) (a:T ring) (l:L ring) (pt:T->L) (rr:(A->A)->T^2^2)
    (sx:num->bool) (N:num) (t:num->T).
        ring_homomorphism (a,l) pt /\
        group_homomorphism
         (galois_group (subfield_generated qb {},qb) I,
          general_linear_group a) rr /\
        (!q v m f. prime q /\ ~(q IN sx) /\ valuation_lies_over qb (v,m) q /\
                   is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f
                   ==> ring_matrix_trace a (rr f) = t q /\
                       ring_matrix_det a (rr f) = ring_of_num a q)
        ==> !q v m f.
                prime q /\ ~(q divides N) /\ ~(q IN sx) /\
                valuation_lies_over qb (v,m) q /\
                is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f
                ==> ring_matrix_trace l (ring_matrix_map pt (rr f)) =
                    pt (t q) /\
                    ring_matrix_det l (ring_matrix_map pt (rr f)) =
                    ring_of_num l q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix a ((rr:(A->A)->T^2^2) f)` ASSUME_TAC THENL
   [MATCH_MP_TAC MLRLNT_REP_MATRIX THEN
    EXISTS_TAC `galois_group (subfield_generated (qb:A ring) {},qb) I` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLRF_FROBENIUS_IN_GALOIS_GROUP THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `q:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:T ring`; `l:L ring`; `pt:T->L`;
                 `(rr:(A->A)->T^2^2) f`] RING_MATRIX_TRACE_MAP) THEN
  MP_TAC(ISPECL [`a:T ring`; `l:L ring`; `pt:T->L`;
                 `(rr:(A->A)->T^2^2) f`] RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]));;

(* ========================================================================= *)
(* Section 3. THE HECKE ELEMENT AT p AND THE UNIT ROOT. At a level N prime   *)
(* to p, under the hypotheses of ML_T1_HECKE_AT_P (FLT/                      *)
(* ml_aut_cornerhecke.ml): there are tq and                                  *)
(* a in the local Hecke algebra Th with: tq acts on Mo as T_p; a a + p =     *)
(* tq a on Mo; the residue of a is the residue of tq and is not 0. (tq is    *)
(* the unit of that theorem; modulo the maximal ideal X^2 - tq X + p is      *)
(* X (X - tq), and a is its root over the residue of tq:                     *)
(* MLRLNT_HECKE_ROOT.) With thetabar' (INL p) = the residue of a these are   *)
(* the five clauses on a, tq of MLRLN_RUNG_MAPS, MLRLN_MODULAR_LEVEL_LN and  *)
(* ML_RUNG_LN_TSIDE_P at the prime p.                                        *)
(* ========================================================================= *)

let MLRLP_HECKE_PAIR_AT_P =
  let body = concl ML_T1_HECKE_AT_P in
  let vs,b = strip_forall body in
  let hyp_tm = lhand b in
  let pool0 = CONJUNCTS(ASSUME hyp_tm) in
  if length pool0 <> 48 then failwith "MLRLP_HECKE_PAIR_AT_P: 48" else
  let v = mlrsqt_var vs in
  let ol = v "O" and k = v "k" and pl = v "pl" and p = v "p" in
  let pc s = mlrk_parse_ctx vs s in
  let th = pc (mlrln_s_th "N" "theta") and ht = pc (mlrln_s_ht "N" "theta")
  and pt = pc (mlrln_s_pt "N" "theta")
  and mo = pc (mlrln_s_mo "N" "thetabar") in
  let tyt = hd(snd(dest_type(type_of th))) in
  let tq = mk_var("tq",tyt) and av = mk_var("a",tyt) in
  let use = mlrsqt_use vs in
  (* the unit tq *)
  let ex = MP (SPECL vs ML_T1_HECKE_AT_P) (ASSUME hyp_tm) in
  let tp0,tpb = dest_exists(concl ex) in
  let tqths = CONJUNCTS(ASSUME(vsubst [tq,tp0] tpb)) in
  let res = el 8 pool0 and pnu = el 20 pool0 and bas = el 23 pool0 in
  let coeff = CONJUNCTS(use pool0 ["l",ol] MLRSQT_COEFF_FACTS) in
  let ring = CONJUNCTS(use pool0 [] ML_T1_RING) in
  let rest = el 0 ring in
  let pth = CONJUNCT1(REWRITE_RULE[ring_epimorphism]
              (CONJUNCT1(REWRITE_RULE[residue_map] rest))) in
  (* the residue z0 of tq: in k, not 0, a root of X^2 - z0 X + p *)
  let z0in = MP (SPEC tq (MATCH_MP MLRLN_HOM_IN pth)) (el 0 tqths) in
  let z0 = rand(rator(concl z0in)) in
  let z0ne = EQ_MP (MP (ISPECL [th; k; pt; tq] RESIDUE_MAP_UNIT)
                       (CONJ rest (el 0 tqths))) (el 1 tqths) in
  let sq = CONJUNCTS(MP (ISPECL [ol; k; pl; z0; p] MLRLP_SQ_NE)
             (end_itlist CONJ [res; z0in; z0ne; pnu])) in
  let root_eq = MP (ISPECL [k; z0; p] MLRLP_SELF_ROOT)
                   (CONJ z0in (el 0 sq)) in
  (* the root a *)
  let fgt = pc ("finitely_generated_module O (" ^
                mlrln_s_mo "N" "thetabar" ^ ",(\\c. eT (" ^
                mlrln_s_ht "N" "theta" ^ " c)))") in
  let fg = MP (prove(mk_imp(concl bas,fgt),
      REWRITE_TAC[ETA_AX] THEN
      SMT_TAC[MODULE_BASIS_IMP_FINITELY_GENERATED])) bas in
  let ntriv = REWRITE_RULE[GSYM trivial_group] (el 8 ring) in
  let rt = use
    ([fg; ntriv; root_eq; el 1 sq; z0in] @ coeff @ ring @ tqths @ pool0)
    ["l",ol; "a",th; "pa",pt; "h",ht; "G",mo; "s",v "eT"; "t",p; "z0",z0;
     "tq",tq] MLRLNT_HECKE_ROOT in
  let x0,xb = dest_exists(concl rt) in
  let xths = CONJUNCTS(ASSUME(vsubst [av,x0] xb)) in
  let ane = SUBS [SYM(el 1 xths)] z0ne in
  let cth = end_itlist CONJ
    [el 0 xths; el 0 tqths; el 2 tqths; el 2 xths; el 1 xths; ane] in
  let e2 = mk_exists(av,concl cth) in
  let e1 = mk_exists(tq,e2) in
  let th1 = EXISTS (e1,tq) (EXISTS (e2,av) cth) in
  let th2 = CHOOSE (tq,ex) (CHOOSE (av,rt) th1) in
  let th3 = GENL vs (DISCH hyp_tm th2) in
  if hyp th3 = [] then th3
  else failwith "MLRLP_HECKE_PAIR_AT_P: hypotheses";;

(* ========================================================================= *)
(* Section 4. THE CLAUSES AT ANY PRIME t THAT DOES NOT DIVIDE N. The         *)
(* derivation of FLT/ml_aut_rungln_tside.ml, in its letters (the prime       *)
(* is written tl jx, the upper level N * tl jx), from those of its           *)
(* hypotheses that do not say that the prime is not p: the setting, the two  *)
(* levels, the ten clauses that tie them, the residue maps of the image      *)
(* rings, the clauses on the two representations, the points, the places     *)
(* over the primes, and the five clauses on a, tq of MLRLN_RUNG_MAPS. Every  *)
(* theorem below has the conjunction of these hypotheses as its one          *)
(* hypothesis.                                                               *)
(* ========================================================================= *)

(* Of the upper representation only the six clauses of the datum are asked  *)
(* (adic, residual, the Frobenius elements outside sp, unramified outside   *)
(* the level and p, the cyclotomic determinant, unipotent on inertia): not  *)
(* the two clauses on the type at p.                                        *)

let mlrlp_generic_hyps (blocks:term list list) =
  let mextra = map (fun i -> el i (el 10 blocks)) (0--4)
  and rho6 = map (fun i -> el i (el 6 blocks)) (0--5) in
  mlrlnt_uniq(flat(map (fun i -> el i blocks) (0--5)) @ rho6 @
              el 7 blocks @ [el 6 (el 8 blocks)] @ mextra);;

(* Result: the two levels (clauses, facts, letters); the maps; the clauses   *)
(* of the upper level that are not made by mlrlnt_level (determinant, the    *)
(* set of the Frobenius elements, the traces generate); the clauses of the   *)
(* rung (alpha in l; its residue; the quadratic relation at the lower        *)
(* point; the maps linear; dl; jo o io; the eigenspaces; the equal traces)   *)
(* and the facts on the two points (kernels, the equal traces of the         *)
(* T_l).                                                                     *)

let mlrlp_generic (maps_th:thm)
      (outer,blocks,(im,jm),clauses,mcls,rks,(dl,dlt,al,alt)) =
  let hyp_tm = list_mk_conj(mlrlp_generic_hyps blocks) in
  let pool0 = CONJUNCTS(ASSUME hyp_tm) in
  let ov = mlrsqt_var outer in
  let jx = ov "jx" and l = ov "l" and k = ov "k" and pl = ov "pl"
  and qb = ov "qb" and p = ov "p" in
  let tj = mk_comb(ov "tl",jx) in
  let tq = el (length outer - 2) outer and av = last outer in
  let use = mlrsqt_use outer in
  let hy i j = mlrsqt_from_pool pool0 (el j (el i blocks)) in
  let qbs = CONJUNCTS(REWRITE_RULE[qbar_setting] (hy 0 0)) in
  let coeff = CONJUNCTS(use pool0 ["l",l; "k",k; "pl",pl]
                MLRSQT_COEFF_FACTS) in
  let fld = MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD (el 0 qbs) in
  let places = use pool0 ["qb",qb; "pv",ov "Vq"; "pm",ov "M"]
                 MLRSQT_PLACES in
  let pool = [places; fld] @ coeff @ qbs @ pool0 in
  let lo,lof,lot = mlrlnt_level false outer blocks pool
  and up,upf,upt = mlrlnt_level true outer blocks pool in
  let (ring,irc,facts,sth,hom,kid,kidi,kim,unri,comp,pc,rk) = lof
  and (ring',irc',facts',sth',hom',kid',kidi',kim',unri',comp',pc',rk') =
    upf in
  let (th,ht,pt,mo,ti,st,ei,pti,piti,rt,gg,k0,idm,jt,ji) = lot
  and (th',ht',pt',mo',ti',st',ei',pti',piti',rt',_,_,_,jt',ji') = upt in
  let n' = mlrlnt_upt `N:num` in
  (* the determinant; the traces generate *)
  let c10 = mlrsqt_mp (sth' :: kim' :: hom' :: pool)
    (ISPECL [k0; qb; idm; th'; jt'; ti'; ji'; st'; rt'; p]
      GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE) in
  let tr' = mlrsqt_first_consequent (hy 6 2) in
  let gen' = CONJUNCTS(use (hom' :: tr' :: pool)
    ["N",n'; "k",qb; "O",l; "kf",k; "theta",ov "theta'"; "rT",rt']
    MLT1_RHO_TRACES_GENERATE) in
  let matfr =
    let g' = genvar(type_of idm) in
    let sub = SPEC g' (REWRITE_RULE[SUBSET] (el 0 gen')) in
    let asm = lhand(concl sub) in
    GEN g' (DISCH asm (MP (ISPECL [gg; th'; rt'; g'] MLRLNT_REP_MATRIX)
      (CONJ hom' (MP sub (ASSUME asm))))) in
  let c26 = use (matfr :: el 1 ring' :: el 1 gen' :: pool)
    ["a",th'; "b",ti'; "f",st'; "h",ht'; "rr",rt'; "fr",mlrsqt_frobset]
    MLRLNT_TRACES_GENERATE_IMAGE in
  (* the maps *)
  let maps = use pool ["O",l; "q",tj] maps_th in
  let rths = CONJUNCTS(ASSUME(list_mk_conj mcls)) in
  let ain = hy 10 0 and tqin = hy 10 1 in
  let hin = MATCH_MP MLRLN_HOM_IN comp in
  let c49 = BETA_RULE(MP (SPEC av hin) ain) in
  let plal = TRANS (MP (SPEC av (el 0 pc)) ain) (hy 10 4) in
  let quadp = use pool
    ["a",th; "b",ti; "f",st; "pt",piti; "G",mo; "s",ov "eT"; "x",av;
     "tq",tq; "q",tj] MLRLNT_POINT_QUADRATIC in
  let pool1 = el 1 ring :: el 1 ring' :: pool in
  let c53 = use (el 0 rths :: pool1)
    ["a",th; "h",ht; "f",st; "G",mo; "s",ov "eT"; "s'",ei; "a1",th';
     "h1",ht'; "f1",st'; "G1",mo'; "t",ov "eT'"; "t'",ei'; "u",im]
    MLRLNT_RUNG_HOM
  and c54 = use (el 1 rths :: pool1)
    ["a",th'; "h",ht'; "f",st'; "G",mo'; "s",ov "eT'"; "s'",ei'; "a1",th;
     "h1",ht; "f1",st; "G1",mo; "t",ov "eT"; "t'",ei; "u",jm]
    MLRLNT_RUNG_HOM in
  let dlx = rand dlt in
  let dlin = MP (ISPECL [th; av; tq; tj] MLRLNT_DL_CARRIER)
                (CONJ ain tqin) in
  let c56 = MP (SPEC dlx (MATCH_MP MLRLN_HOM_IN sth)) dlin in
  let c57 = mlrlnt_under (el 4 rths) (fun x hx e ->
    TRANS e (SYM(MP (SPECL [dlx; x] (hy 1 44)) (CONJ dlin hx)))) in
  (lof,lot,lo),(upf,upt,up),(pool0,pool,maps,rths),(c10,gen',c26),
  (ain,tqin,c49,plal,quadp,c53,c54,c56,c57);;

(* The two points: the two forms of a pushed matrix; the kernels of the      *)
(* residue maps go into the kernel of pl; the points agree at the T_l; the   *)
(* equal traces of the two representations at the points; the clause on the  *)
(* eigenspaces (mlrlnt_eigen, with the thirty facts in its order).           *)

let mlrlp_generic_points
      (outer,blocks,(im,jm),clauses,mcls,rks,(dl,dlt,al,alt))
      ((lof,lot,lo),(upf,upt,up),(pool0,pool,maps,rths),_,
       (ain,tqin,c49,plal,quadp,c53,c54,c56,c57)) =
  let ov = mlrsqt_var outer in
  let useb = mlrsqt_use_beta outer in
  let hy i j = mlrsqt_from_pool pool0 (el j (el i blocks)) in
  let (ring,irc,facts,sth,hom,kid,kidi,kim,unri,comp,pc,rk) = lof
  and (ring',irc',facts',sth',hom',kid',kidi',kim',unri',comp',pc',rk') =
    upf in
  let (th,ht,pt,mo,ti,st,ei,pti,piti,rt,gg,k0,idm,jt,ji) = lot
  and (th',ht',pt',mo',ti',st',ei',pti',piti',rt',_,_,_,jt',ji') = upt in
  let ptl = rand(concl comp) and ptl' = rand(concl comp') in
  let mm = GSYM(ISPECL [piti; st] MLRLNT_MATRIX_MAP_MAP)
  and mm' = GSYM(ISPECL [piti'; st'] MLRLNT_MATRIX_MAP_MAP) in
  let pk = useb (comp :: el 0 pc :: pool)
    ["a",th; "rs",pt; "pt",ptl] MLRSQT_POINT_KERNEL
  and pk' = useb (comp' :: el 0 pc' :: pool)
    ["a",th'; "rs",pt'; "pt",ptl'] MLRSQT_POINT_KERNEL in
  let ttl = mlrsqt_compat_ttl (hy 7 2) (ov "N") (mlrlnt_upt `N:num`)
              (ov "sp") in
  let lam_of th0 =
    let vs,bod = strip_forall(concl th0) in
    mk_abs(hd vs,rand(lhand(rand bod))) in
  let c60 = REWRITE_RULE[mm; mm']
    (useb ([kid; kid'; pk; pk'; ttl; comp; comp'] @ pool)
      ["a1",th'; "j1",jt'; "a2",th; "j2",jt; "jl",rand(concl pk);
       "pt1",ptl'; "pt2",ptl; "r1",rt'; "r2",rt; "sx",ov "sp";
       "t1",lam_of (hy 6 2); "t2",lam_of (hy 5 2)] MLRSQT_TRACES_EQ) in
  let efacts =
   [hy 1 4; hy 1 6; hy 1 7; el 1 irc; el 1 irc'; el 4 facts; el 4 facts';
    el 13 lo; el 13 up; c53; hy 1 45; hy 2 45; hy 1 46; hy 2 46;
    el 5 rths; hy 1 44; hy 2 44; el 1 ring; el 1 ring'; el 3 facts';
    hy 7 2; el 3 rths; hy 1 42; hy 2 42; el 6 ring; el 6 ring'; el 2 rk;
    el 2 rk'; hy 1 3; hy 2 3] in
  let cl59 = vsubst [dlt,dl; alt,al] (el 58 clauses) in
  let c59 = mlrlnt_eigen outer efacts cl59
              (th,ht,mo,ti,st,ei,piti) (th',ht',mo',ti',st',ei',piti') im in
  (mm,mm',pk,pk',ttl,lam_of (hy 5 2),lam_of (hy 6 2),c60,c59);;

(* ========================================================================= *)
(* Section 5. THE PRIME p. The substitution tl := \j. p in a term or a       *)
(* theorem of Section 4 (the redexes (\j. p) jx are reduced): the prime      *)
(* tl jx becomes p and the upper level N * p.                                *)
(* ========================================================================= *)

let mlrlp_lam = `\j:num. (p:num)`;;
let mlrlp_tlv = `tl:num->num`;;

let mlrlp_at_p_conv =
  TOP_DEPTH_CONV (fun t ->
    match t with
      Comb(f,_) when f = mlrlp_lam -> BETA_CONV t
    | _ -> failwith "mlrlp_at_p_conv");;

let mlrlp_at_p (tm:term) =
  rand(concl(mlrlp_at_p_conv (vsubst [mlrlp_lam,mlrlp_tlv] tm)));;

(* bridges = theorems |- H for the hypotheses H of th after the             *)
(* substitution.                                                             *)

let mlrlp_at_p_th (bridges:thm list) (th:thm) =
  itlist PROVE_HYP bridges
    (CONV_RULE mlrlp_at_p_conv (INST [mlrlp_lam,mlrlp_tlv] th));;

(* A hypothesis H (in the letters of Section 4) from its reduced form at p. *)

let mlrlp_bridge (h:term) (th:thm) =
  EQ_MP (SYM(mlrlp_at_p_conv (vsubst [mlrlp_lam,mlrlp_tlv] h))) th;;

(* The traces T q of the clause "at the Frobenius elements outside sp the    *)
(* trace is T q and the determinant is q", as a function of q.               *)

let mlrlp_lam_of (tm:term) =
  let vs,bod = strip_forall tm in
  mk_abs(hd vs,rand(lhand(rand bod)));;

(* MLRLN_UPPER_LINE at the two points: the lower point g |->                 *)
(* ring_matrix_map piTi (ring_matrix_map sT (rT g)) with the line of the     *)
(* matrix Plow, the upper point in the primed letters; the set sp; the       *)
(* traces of the points at the T_q; the place (Vq p, M p); the scalar alt.   *)

let mlrlp_upper_line_at (outer:term list) (blocks:term list list)
                        (alt:term) =
  let ov = mlrsqt_var outer in
  let p = ov "p" in
  let gv = `g:A->A` in
  let rep pt f r =
    mk_abs(gv,list_mk_icomb "ring_matrix_map"
      [pt; list_mk_icomb "ring_matrix_map" [f; mk_comb(r,gv)]]) in
  let tr pt f lam =
    let q,b = dest_abs lam in mk_abs(q,mk_comb(pt,mk_comb(f,b))) in
  let lam0 = mlrlp_lam_of (el 2 (el 5 blocks))
  and lam1 = mlrlp_lam_of (mlrlp_at_p (el 2 (el 6 blocks))) in
  BETA_RULE(ISPECL
   [ov "qb"; ov "l"; ov "k"; ov "pl"; ov "r";
    rep (ov "piTi") (ov "sT") (ov "rT");
    rep (ov "piTi'") (ov "sT'") (ov "rT'"); ov "N"; p; ov "sp";
    tr (ov "piTi") (ov "sT") lam0; tr (ov "piTi'") (ov "sT'") lam1;
    mk_comb(ov "Vq",p); mk_comb(ov "M",p); `Plow:L^2^2`; alt]
   MLRLN_UPPER_LINE);;

(* ------------------------------------------------------------------------- *)
(* ORDINARY AT p OVER THE LOCAL ALGEBRA OF THE LEVEL N * p. The points of    *)
(* that algebra (GAMMA0_HECKE_LOCAL_ALGEBRA_POINTS; variables npt, Apt,      *)
(* hApt, chpt) and MLRLN_POINTS_ORDINARY_AT at the algebra with its residue  *)
(* map and its projection, the residual representation r, the                *)
(* representation rT' and these points. Result:                              *)
(* the points theorem, the four variables, the clauses on them, the          *)
(* instance (20 hypotheses).                                                 *)
(* ------------------------------------------------------------------------- *)

let mlrlp_ordinary_at (outer:term list) =
  let ov = mlrsqt_var outer in
  let upp tm = mlrlp_at_p (mlrlnt_upt tm) in
  let pts = ISPECL [ov "l"; ov "k"; ov "pl"; upp `N:num`; ov "sp";
                    ov "theta'"] GAMMA0_HECKE_LOCAL_ALGEBRA_POINTS in
  let vs,pb = strip_exists(rand(concl pts)) in
  let nw = map2 (fun s v -> mk_var(s,type_of v))
                ["npt"; "Apt"; "hApt"; "chpt"] vs in
  let px = hd(snd(dest_type(snd(dest_fun_ty(type_of(el 1 nw)))))) in
  let poa = INST_TYPE [mlrsqt_ty_th,`:E`; px,`:X`]
              MLRLN_POINTS_ORDINARY_AT in
  pts,nw,vsubst (zip nw vs) pb,
  SPECL [ov "qb"; upp mlrsqt_th_n; ov "k"; upp mlrsqt_pt_n;
         upp mlrsqt_pj_n; ov "N"; ov "sp"; ov "r"; ov "p"; ov "rT'";
         el 0 nw; el 1 nw; el 3 nw] poa;;

(* th = |- b at the variables vs, ex = |- ?x1 .. xn. b: the variables are   *)
(* chosen, innermost first.                                                  *)

let mlrlp_choose_all (ex:thm) (vs:term list) (th:thm) =
  let rec terms tm vs =
    match vs with
      [] -> []
    | v::rest -> let x,b = dest_exists tm in
                 tm :: terms (vsubst [v,x] b) rest in
  let tms = terms (concl ex) vs in
  let rec go i th =
    if i < 0 then th else
    go (i - 1) (CHOOSE (el i vs,if i = 0 then ex else ASSUME(el i tms)) th) in
  go (length vs - 1) th;;

let mlrlp_ordinary (outer:term list) (blocks:term list list)
      (poolc:thm list) (tp:thm->thm) (ring':thm list) =
  let ov = mlrsqt_var outer in
  let hy i j = mlrsqt_from_pool poolc (mlrlp_at_p (el j (el i blocks))) in
  let pts,nw,pbody,poa = mlrlp_ordinary_at outer in
  let n' = mlrlp_at_p (mlrlnt_upt `N:num`) in
  let bths = CONJUNCTS(ASSUME pbody) in
  let c18 = mlrlnt_under (el 0 bths) (fun _ _ th ->
    let cs = CONJUNCTS th in
    end_itlist CONJ (map (fun i -> el i cs) [0; 1; 2; 6; 8])) in
  let pk0 = MP (ISPECL [ov "l"; ov "k"; ov "pl"; ov "p"] MLRLP_RESIDUE_CHAR)
               (CONJ (hy 1 6) (hy 1 18)) in
  (* the traces in the letters of the Hecke operators *)
  let frob =
    let c = hy 6 2 in
    let vs = map (genvar o type_of) (fst(strip_forall(concl c))) in
    let th1 = SPECL vs c in
    let asm = lhand(concl th1) in
    let ha = ASSUME asm in
    let e = MP (SPECL [n'; ov "sp"; hd vs] MLT1_TTL)
               (CONJ (CONJUNCT1 ha) (CONJUNCT1(CONJUNCT2 ha))) in
    GENL vs (DISCH asm (SUBS [e] (MP th1 ha))) in
  let ordt = mlrsqt_mp
    ([c18; el 1 bths; frob; pk0; tp (el 0 ring'); tp (el 6 ring')] @ poolc)
    poa in
  mlrlp_choose_all (mlrsqt_mp poolc pts) nw ordt;;

(* ------------------------------------------------------------------------- *)
(* THE LINES OVER THE IMAGE RING OF THE LEVEL N * p: ML_RUNG_LN_LINE_AT at   *)
(* that level (the primed letters) and the prime tl j. Result:               *)
(* the instance.                                                             *)
(* ------------------------------------------------------------------------- *)

let mlrlp_lines_at (outer:term list) (jv:term) =
  let ov = mlrsqt_var outer in
  let sub = ["N",mlrlp_at_p (mlrlnt_upt `N:num`); "t",mk_comb(ov "tl",jv)] @
    map (fun s -> s,ov (s ^ "'"))
     ["theta"; "thetabar"; "eT"; "bT"; "n"; "es"; "ms"; "i0"; "pik"; "e";
      "LT"; "Ti"; "sT"; "eI"; "pTi"; "piTi"; "rT"] in
  mlrsqt_spec outer sub ML_RUNG_LN_LINE_AT;;

(* Clause 17 (cl17 = !j. 0 <= j /\ j < nl ==> ?z. ..) from the hypothesis   *)
(* on the primes tl j (h5: tl j in LT', not p, the value of thetabar' is     *)
(* zl j, the line of r).                                                     *)

let mlrlp_lines (outer:term list) (poolc:thm list) (h5:thm)
                (cl17:term) =
  let jv,b17 = dest_forall cl17 in
  let asm = lhand b17 in
  let jlt = CONJUNCT2(ASSUME asm) in
  let lth = mlrlp_lines_at outer jv in
  let la = CONJUNCTS(MP (SPEC jv h5) jlt) in
  let line = SUBS [SYM(el 2 la)] (el 3 la) in
  let c = mlrsqt_mp ([el 0 la; el 1 la; line] @ poolc) lth in
  GEN jv (DISCH asm (SUBS [el 2 la] c));;

(* ------------------------------------------------------------------------- *)
(* The statement:                                                            *)
(* the outer variables (no index: the                                        *)
(* level N is the bottom of the rung, N * p its top; Plow, tq, a last); the  *)
(* hypotheses h2 that are special to p; the four witnesses; the 55 clauses   *)
(* at the data. The hypotheses: those of Section 4 at p, and (h2, in this    *)
(* order)                                                                    *)
(*   0-3   the frame: p in Smin; the primes of N are in Smin, or inserted    *)
(*         primes qi j, or primes tl j of line type; the primes of Smin      *)
(*         other than p divide N exactly once; the places;                   *)
(*   4     p in LT';                                                         *)
(*   5     at every i < nl: tl i in LT', tl i is not p, thetabar' (INL (tl   *)
(*         i)) = zl i, the line of r at tl i with the scalar zl i;           *)
(*   6-9   r is a homomorphism, a residual representation, absolutely        *)
(*         irreducible, ORDINARY AT p;                                       *)
(*   10-14 THE LINE AT p OF THE LOWER POINT, with every Frobenius element at *)
(*         (Vq p, M p) acting by alpha = piTi (sT a) modulo it (five clauses *)
(*         on the matrix Plow, in the words of MLRLN_UPPER_LINE);            *)
(*   15    alpha^2 - 1 is not 0 (clause 55).                                 *)
(* ------------------------------------------------------------------------- *)

let mlrlp_build (outer,blocks,(im,jm),clauses,mcls,rks,(dl,dlt,al,alt)) =
  let ov = mlrsqt_var outer in
  let p = ov "p" in
  let upp tm = mlrlp_at_p (mlrlnt_upt tm) in
  let ti = ov "Ti" and st = ov "sT" and rt = ov "rT"
  and ti' = ov "Ti'" and st' = ov "sT'" and rt' = ov "rT'" in
  let cv = `c:L` and gv = `g:A->A` in
  let hti h s = mk_abs(cv,mk_comb(s,mk_comb(h,cv))) in
  let ri s r =
    mk_abs(gv,list_mk_icomb "ring_matrix_map" [s; mk_comb(r,gv)]) in
  let hi = hti mlrsqt_ht_n st and hi' = hti (upp mlrsqt_ht_n) st'
  and rI = ri st rt and rI' = ri st' rt' in
  let tyz = hd(snd(dest_type(type_of ti))) in
  let body1 = inst [tyz,`:Z`; mlrsqt_ty_x,`:X`]
                   (list_mk_conj mlrlp_rung_text) in
  let fv = mlrsqt_var (frees body1) in
  let at0 nm = mk_comb(fv nm,mlrlp_zero) in
  let sub =
   [ti',fv "Tho"; hi',fv "hTo"; ov "pTi'",fv "pTo"; rI',fv "rTo";
    mlrsqt_frobset,fv "Fro"; ov "piTi'",fv "piTo";
    upp mlrsqt_mo_n,fv "Moo"; ov "eI'",fv "eTo"; ov "bT'",fv "Bo";
    im,fv "im"; jm,fv "jm"; mlrlp_at_p dlt,fv "dl"; alt,fv "alpha";
    ti,at0 "ThL"; hi,at0 "hTL"; ov "pTi",at0 "pTL"; rI,at0 "rL";
    ov "piTi",at0 "piTL"; mlrsqt_mo_n,at0 "MoL"; ov "eI",at0 "eTL";
    ov "bT",at0 "BL"] in
  let cls = map (mlrlnt_beta_at [hi; hi'; rI; rI'])
                (conjuncts(subst sub body1)) in
  let ul = mlrlp_upper_line_at outer blocks alt in
  let ula = conjuncts(lhand(concl ul)) in
  if length ula <> 23 then failwith "mlrlp_build: MLRLN_UPPER_LINE" else
  let frame =
   [`(p:num) IN Smin`;
    `!q. prime q /\ q divides N
         ==> q IN Smin \/ (?j. j < ni /\ q = (qi:num->num) j) \/
             (?j. 0 <= j /\ j < nl /\ q = (tl:num->num) j)`;
    `!q. q IN Smin /\ ~(q = p)
         ==> prime q /\ q divides N /\ ~(q EXP 2 divides N)`;
    `!q. prime q
         ==> valuation_lies_over (qb:A ring)
               ((Vq:num->A->bool) q,(M:num->A->bool) q) q`] in
  let ltp = mk_comb(mk_comb(`(IN):num->(num->bool)->bool`,p),ov "LT'") in
  let _,_,_,poa = mlrlp_ordinary_at outer in
  let poaa = conjuncts(lhand(concl poa)) in
  if length poaa <> 20 then failwith "mlrlp_build: 20" else
  let jv = `i:num` in
  let lines =
   [mk_forall(jv,mk_imp(`(i:num) < nl`,list_mk_conj
     [`(tl:num->num) i IN (LT':num->bool)`;
      `~((tl:num->num) i = p)`;
      `(thetabar':num+int->K) (INL ((tl:num->num) i)) = (zl:num->K) i`;
      `ml_galois_rep_line_at (subfield_generated (qb:A ring) {},qb) (I:A->A)
         (k:K ring) (r:(A->A)->K^2^2) ((tl:num->num) i) ((zl:num->K) i)`]))]
  in
  let h2 = frame @ [ltp] @ lines @
           [el 11 poaa; el 3 ula; el 4 ula; el 13 poaa] @
           map (fun i -> el i ula) [17; 18; 20; 21; 22] @ [el 54 cls] in
  let hyps = mlrlnt_uniq
    (map mlrlp_at_p (mlrlp_generic_hyps blocks) @ h2) in
  let wit = [im; jm; fv "P0"; fv "sg"] in
  let body = list_mk_conj cls in
  let tq = el (length outer - 2) outer and av = last outer in
  let fvs = subtract (freesl (hyps @ [body])) wit in
  let outerp = filter (fun v -> mem v fvs) (butlast(butlast outer)) @
               [`Plow:L^2^2`; tq; av] in
  let left = subtract fvs outerp in
  if left <> [] then
    failwith ("mlrlp_build: free " ^ fst(dest_var(hd left))) else
  outerp,hyps,h2,wit,cls,ul,
  list_mk_forall(outerp,
    mk_imp(list_mk_conj hyps,list_mk_exists(wit,body)));;

(* ------------------------------------------------------------------------- *)
(* The clauses that are special to p, from the facts of Section 4 at p (tp   *)
(* carries a theorem of Section 4 to p) and the hypotheses (poolc): the      *)
(* unramified primes, ORDINARY at p over the image ring (ordt: ordinary over *)
(* the local algebra), unipotent on Smin, the ideal of the value of dl       *)
(* (alpha and alpha^2 - p are units), and the instance of MLRLN_UPPER_LINE   *)
(* with its antecedents discharged.                                          *)
(* ------------------------------------------------------------------------- *)

let mlrlp_special (outer:term list) (blocks:term list list) (poolc:thm list)
      (h2:term list) (ul:thm) (tp:thm->thm) (ordt:thm)
      ((lof,lot,lo),(upf,upt,up),_,_,
       (ain,tqin,c49,plal,quadp,c53,c54,c56,c57))
      (mm,mm',pk,pk',ttl,lam0,lam1,c60,c59) =
  let ov = mlrsqt_var outer in
  let l = ov "l" and k = ov "k" and pl = ov "pl" and qb = ov "qb"
  and p = ov "p" in
  let tq = el (length outer - 2) outer and av = last outer in
  let use = mlrsqt_use outer in
  let (ring,irc,facts,sth,hom,kid,kidi,kim,unri,comp,pc,rk) = lof
  and (ring',irc',facts',sth',hom',kid',kidi',kim',unri',comp',pc',rk') =
    upf in
  let (th,ht,pt,mo,ti,st,ei,pti,piti,rt,gg,k0,idm,jt,ji) = lot
  and (th',ht',pt',mo',ti',st',ei',pti',piti',rt',_,_,_,jt',ji') = upt in
  let h2th i = mlrsqt_from_pool poolc (el i h2) in
  let hy i j = mlrsqt_from_pool poolc (mlrlp_at_p (el j (el i blocks))) in
  let n' = mlrlp_at_p (mlrlnt_upt `N:num`) in
  let th'p = mlrlp_at_p th' and jt'p = mlrlp_at_p jt'
  and pt'p = mlrlp_at_p pt' in
  let ri' = rand(concl(tp (el 6 up))) in
  let pp = hy 1 16 and res = hy 1 6 and pnu = hy 1 18 in
  (* unramified; ordinary; unipotent *)
  let d1 = use poolc [] MLRLP_FRAME_UP_PRIMES in
  let c_unr = use (tp unri' :: d1 :: poolc)
    ["a",ti'; "rT",ri'; "N",n'; "ix",mlrlp_zero] MLRLNT_UNRAMIFIED_FORM in
  let sth'p = tp sth' and hom'p = tp hom' in
  let c_ord = MP (ISPECL [k0; qb; idm; th'p; ti'; st'; rt'; p]
                   GALOIS_REP_ORDINARY_AT_BASE_CHANGE)
                 (end_itlist CONJ [sth'p; hom'p; ordt]) in
  let uni' = mlrlnt_under (hy 6 5) (fun q _ uq ->
    MP (ISPECL [k0; qb; idm; th'p; ti'; st'; rt'; q]
         GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_BASE_CHANGE)
       (end_itlist CONJ [sth'p; hom'p; uq])) in
  let d2 = use poolc ["t",p] MLRLNT_FRAME_UP_ONCE in
  let c_uni = use (uni' :: d2 :: poolc) ["a",ti'; "rT",ri'; "N",n']
                MLT1B_UNIPOTENT_FORM in
  (* the ideal of the value of dl *)
  let ltc = CONJUNCTS(MP (SPEC p (hy 2 22)) (h2th 4)) in
  let c49p = tp c49 in
  let alt = rand(rator(concl c49p)) in
  let nz = SUBS [SYM(tp plal)] (el 3 ltc) in
  let units = CONJUNCTS(MP (ISPECL [l; k; pl; alt; p] MLRLP_UNIT_ROOT)
    (end_itlist CONJ [res; c49p; nz; pnu])) in
  let ptl = rand(concl comp) and ptl' = rand(concl comp') in
  let compp = tp comp and comp'p = tp comp' in
  let c58 = MP (BETA_RULE(ISPECL [th; l; ptl; av; tq; p] MLRLN_DELTA_IDEAL))
    (end_itlist CONJ
      [compp; tp ain; tp tqin; tp quadp; el 0 units; el 1 units]) in
  (* the two points over l: adic, reducing to r, traces and determinants *)
  let kidl = MATCH_MP MLRSQT_KERNEL_IDEAL res in
  let jl = rand(concl kidl) in
  let adic_pt a_th c_th k_th pk_th thx jtx ptx rtx m_th =
    REWRITE_RULE[m_th] (mlrsqt_mp [a_th; c_th; k_th; kidl; pk_th]
      (ISPECL [k0; qb; idm; thx; jtx; l; jl; ptx; rtx]
        GALOIS_REP_ADIC_BASE_CHANGE)) in
  let red_pt r_th h_th t_th thx ptx rsx rtx m_th =
    REWRITE_RULE[m_th] (mlrlnt_under r_th (fun f ha rf ->
      let m = MP (ISPECL [gg; thx; rtx; f] MLRLNT_REP_MATRIX)
                 (CONJ h_th ha) in
      TRANS (MP (BETA_RULE(ISPECL [thx; ptx; rsx; pl; mk_comb(rtx,f)]
                   MLRLNT_MATRIX_MAP_TIE)) (CONJ t_th m)) rf)) in
  let tr_pt c_th h_th t_th thx ptx rtx lam nn m_th =
    REWRITE_RULE[m_th] (mlrsqt_mp [c_th; h_th; t_th]
      (BETA_RULE(ISPECL [qb; thx; l; ptx; rtx; ov "sp"; nn; lam]
        MLRLP_POINT_TRACES))) in
  let homp = tp hom in
  let ad0 = adic_pt (hy 5 0) compp (tp kid) (tp pk) th jt ptl rt mm
  and ad1 = adic_pt (hy 6 0) comp'p (tp kid') (tp pk') th'p jt'p ptl' rt'
              mm' in
  let red0 = red_pt (hy 5 1) homp (tp (el 0 pc)) th ptl pt rt mm
  and red1 = red_pt (hy 6 1) hom'p (tp (el 0 pc')) th'p ptl' pt'p rt' mm' in
  let tr0 = tr_pt compp homp (hy 5 2) th ptl rt lam0 (ov "N") mm
  and tr1 = tr_pt comp'p hom'p (hy 6 2) th'p ptl' rt' (mlrlp_at_p lam1) n'
              mm' in
  let t10 =
    let q,b = dest_forall(el 15 (conjuncts(lhand(concl ul)))) in
    let q' = genvar(type_of q) in
    let asm = vsubst [q',q] (lhand b) in
    let ha = ASSUME asm in
    GEN q' (DISCH asm (MP (SPEC q' (tp ttl))
      (CONJ (CONJUNCT1 ha) (CONJUNCT1(CONJUNCT2 ha))))) in
  let place = MP (SPEC p (h2th 3)) pp in
  let ulp = mlrsqt_mp
    ([ad0; tr0; red0; ad1; red1; tr1; t10; place; c49p] @ poolc) ul in
  (c_unr,c_ord,c_uni,c58,c49p,ulp);;

(* ------------------------------------------------------------------------- *)
(* THE DERIVATION: Section 4 at the variable prime; its facts at p; the      *)
(* clauses special to p; the 55 clauses in their order; the witnesses (the   *)
(* maps; the matrix and the Frobenius element of MLRLN_UPPER_LINE).          *)
(* ------------------------------------------------------------------------- *)

let mlrlp_report (clauses:term list) (ths:thm list) =
  print_string ("@@MLRLP clauses: " ^ string_of_int ((length clauses)) ^ " asked, " ^ string_of_int ((length ths)) ^ " derived@@\n");
  let m = min (length clauses) (length ths) in
  do_list (fun i ->
    if not(aconv (el i clauses) (concl(el i ths))) then
      print_string ("@@MLRLP clause " ^ string_of_int ((i + 1)) ^ " differs@@\n"))
    (0--(m - 1));;

let mlrlp_prove (maps_th:thm)
      ((outer,blocks,(im,jm),clauses,mcls,rks,(dl,dlt,al,alt)) as parts) =
  let outerp,hyps,h2,wit,cls,ul,stm = mlrlp_build parts in
  let clean = list_mk_conj hyps in
  let poolc = CONJUNCTS(ASSUME clean) in
  let g1 = mlrlp_generic maps_th parts in
  let g2 = mlrlp_generic_points parts g1 in
  let ((lof,lot,lo),(upf,upt,up),(pool0,pool,maps,rths),(c10,gen',c26),
       (ain,tqin,c49,plal,quadp,c53,c54,c56,c57)) = g1 in
  let (mm,mm',pk,pk',ttl,lam0,lam1,c60,c59) = g2 in
  (* the bridges: the generic hypothesis and the clauses of the maps at p *)
  let h1 = hd(hyp(hd pool0)) and rb = list_mk_conj mcls in
  let rbp = mlrlp_at_p rb in
  let tp = mlrlp_at_p_th
    [mlrlp_bridge h1 (mlrsqt_from_pool poolc (mlrlp_at_p h1));
     mlrlp_bridge rb (ASSUME rbp)] in
  let (ring',_,_,_,_,_,_,_,_,_,_,rk') = upf in
  let ordt = mlrlp_ordinary outer blocks poolc tp ring' in
  let (c_unr,c_ord,c_uni,c58,c49p,ulp) =
    mlrlp_special outer blocks poolc h2 ul tp ordt g1 g2 in
  let h2th i = mlrsqt_from_pool poolc (el i h2) in
  let c17 = mlrlp_lines outer poolc (h2th 5) (el 16 cls) in
  (* the line of the upper point *)
  let p0v = el 2 wit and sgv = el 3 wit in
  let ex = CONJUNCT2 ulp in
  let p1,ex1 = dest_exists(concl ex) in
  let sg1,lb = dest_exists ex1 in
  let lbody = vsubst [p0v,p1; sgv,sg1] lb in
  let lths = CONJUNCTS(ASSUME lbody) in
  let lines = map (fun i -> el i lths) [0; 1; 2; 3; 5] @ [c49p; el 6 lths] in
  (* the 55 clauses *)
  let lo' = map tp lo and up' = map tp up in
  let all_ths =
    map (fun i -> el i lo') (8--11) @ map (fun i -> el i up') (0--6) @
    [c_unr; el 7 up'; tp c10; c_ord; c_uni; c17] @
    map (fun i -> el i up') (8--18) @
    [tp (el 0 gen'); tp c26; tp (el 0 rk'); tp (el 1 rk')] @
    map (fun i -> el i lo') (12--18) @
    [tp c53; tp c54; tp (el 2 rths); tp c56; tp c57; c58; tp c59; tp c60] @
    lines @ [h2th 15] in
  let body = list_mk_conj cls in
  let all = end_itlist CONJ all_ths in
  if not(aconv (concl all) body) then
    (mlrlp_report cls all_ths; failwith "mlrlp_prove: clauses") else
  (* the witnesses *)
  let e4 = mk_exists(sgv,body) in
  let e3 = mk_exists(p0v,e4) in
  let e2 = mk_exists(jm,e3) in
  let e1 = mk_exists(im,e2) in
  let th1 = EXISTS (e1,im) (EXISTS (e2,jm) (EXISTS (e3,p0v)
              (EXISTS (e4,sgv) (EQ_MP (ALPHA (concl all) body) all)))) in
  let th2 = CHOOSE (sgv,ASSUME(mk_exists(sgv,lbody))) th1 in
  let th3 = CHOOSE (p0v,ex) th2 in
  let th4 = CHOOSE (jm,ASSUME(mk_exists(jm,rbp))) th3 in
  let th5 = CHOOSE (im,tp maps) th4 in
  let th6 = GENL outerp (DISCH clean th5) in
  if hyp th6 = [] && aconv (concl th6) stm then th6
  else failwith "mlrlp_prove: the statement";;

let ML_RUNG_LN_TSIDE_P = mlrlp_prove MLRLN_RUNG_MAPS mlrlnt_parts;;

the_interface := ml_aut_rungln_tside_p_saved_interface;;
type_invention_error := ml_aut_rungln_tside_p_saved_tie;;
