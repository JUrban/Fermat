(* ========================================================================= *)
(* THE ORDINARY LINE OF A NEWFORM AT AN ODD PRIME THAT DIVIDES THE LEVEL     *)
(* ONCE.                                                                     *)
(*                                                                           *)
(* Let f be a normalized newform of weight two and level M, lam an odd prime *)
(* with lam || M, and O a complete discrete valuation ring of residue        *)
(* characteristic lam with a homomorphism iota on the coefficients of f.     *)
(* The eigenplane of f (the theorem MG_EP_AT) is a representation rc         *)
(* over O with a lattice lat of O^2 in a product of Tate modules of the      *)
(* Jacobian of X_0(M), on which the operator at lam acts by ep = 1 or -1.    *)
(* The file proves the statement on the ordinary line for all k and O        *)
(* (MG_IP_G3_ONE): rc has a line that the decomposition group at lam maps to *)
(* itself, on whose quotient the inertia group acts trivially and the        *)
(* Frobenius elements act by ep. The steps:                                  *)
(*  - MG_IP_LATTICE_TORIC: for s0 in the inertia group and x in O^2 the      *)
(*    class lat (s0 x - x) at the level n lies in the finite part            *)
(*    (MG_IP_P1); the operator at lam is an involution on it, so a fixed     *)
(*    multiple lam^c of it lies in the toric part (MG_IP_P8).                *)
(*  - MG_IP_LATTICE_CONGRUENCES: an inertia element that raises the lam^n-th *)
(*    roots of unity to the power e multiplies lam^c (s0 x - x) by e modulo  *)
(*    lam^n (MG_IP_P3, the saturation of the lattice); a Frobenius element   *)
(*    composed with ep does the same (MG_IP_P4).                             *)
(*  - MG_IP_ORDINARY_LINE: the determinant of rc is cyclotomic, an inertia   *)
(*    element squares the lam^n-th roots of unity, and the line comes from   *)
(*    RING_VECTOR_LINE_OF_EIGEN_CONGRUENCES_2 (FLT/mg_line_cong.ml).         *)
(*                                                                           *)
(* Behind the theorem: the same statement with the representation over a     *)
(* finite extension b of O: MG_G3_ODD_SELF (b = O with the identity, on      *)
(* the type of O).                                                           *)
(*                                                                           *)
(* The needs lines: first lines for the order of the readings (among them    *)
(* a file that uses as a variable a name that a later file defines as a      *)
(* constant), then the files of the covering theory                          *)
(* (FLT/mg_ip_defs.ml to FLT/mg_bridge_hecke.ml: the vocabulary of           *)
(* the covering theory before the files of the lifting theory), then         *)
(* FLT/valuationtr26.ml, FLT/eiskernelkills.ml (read with num on             *)
(* top, then complex, real, int), FLT/mf_atkinlehner.ml,                     *)
(* FLT/ml_p_points.ml, FLT/mg_ip_dual_base.ml and                            *)
(* FLT/mg_ip_g3line_base.ml. Its text is read with num on top, then          *)
(* real, then int; the interface and type_invention_error are restored at    *)
(* the end.                                                                  *)
(* ========================================================================= *)

let mg_ip_g3line_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/curvemultidegree.ml";;
type_invention_error := false;;
needs "FLT/mg_eigenplane_rep.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ip_defs.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "Elliptic/freypkg.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/ecnotions.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mfnotions.ml";;
type_invention_error := false;;
needs "FLT/ml_inputs_transport.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_cover.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_dual.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_dual_up.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_count.ml";;
type_invention_error := false;;
needs "FLT/mg_bridge_hecke.ml";;
type_invention_error := false;;
needs "FLT/valuationtr26.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/eiskernelkills.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_transport.ml";;
type_invention_error := false;;
needs "FLT/ml_p_points.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_dual_base.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_g3line_base.ml";;
type_invention_error := true;;

let mg_ip_g3line_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* The elements of J_0(M) over a field on Q (for this file only).            *)

new_type_abbrev("mgi_jz",
 `:((((1->num)->Q)#((1->num)->Q)->bool)->bool)frag->bool`);;

(* ------------------------------------------------------------------------- *)
(* The displacements of the lattice under inertia, multiplied by a fixed     *)
(* power of p, lie in the toric part at every level.                         *)
(* ------------------------------------------------------------------------- *)

let MG_IP_LATTICE_TORIC = prove
 (`!(k:Q ring) (h:real->Q) (O:B ring) N p v m (rc:(Q->Q)->B^2^2) d
    (lat:(num->B)->num->num->mgi_jz) ep.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(N = 0) /\ prime p /\ ~(p = 2) /\ ~(p divides N) /\
     valuation_lies_over k (v,m) p /\
     ep IN ring_carrier O /\ ring_mul O ep ep = ring_1 O /\
     group_homomorphism
      (FST(free_module O {i:num | i < dimindex(:2)}),
       product_group {i:num | i < d}
         (\i. tate_module (jzero k h (N * p)) p)) lat /\
     (!sg x i n.
         sg IN group_carrier(galois_group(rational_field,k) h) /\
         x IN group_carrier(FST(free_module O {i:num | i < dimindex(:2)})) /\
         i < d
         ==> lat (matrix_action O rc sg x) i n =
             IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                   (lat x i n)) /\
     (!x i n.
         x IN group_carrier(FST(free_module O {i:num | i < dimindex(:2)})) /\
         i < d
         ==> lat (SND(free_module O {i:num | i < dimindex(:2)}) ep x) i n =
             hecke_operator_along k h (N * p) p (lat x i n))
     ==> ?c. !s0 x i n.
               s0 IN group_carrier
                      (inertia_group (rational_field,k) h
                         (subring_generated k v) m) /\
               x IN group_carrier
                     (FST(free_module O {i:num | i < dimindex(:2)})) /\
               i < d
               ==> lat (SND(free_module O {i:num | i < dimindex(:2)})
                          (ring_of_num O (p EXP c))
                          (group_div
                            (FST(free_module O {i:num | i < dimindex(:2)}))
                            (matrix_action O rc s0 x) x)) i n IN
                   mg_ip_toric k h N p (v,m) (p EXP n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_line_cong_labels
   ["kac"; "alg"; "nz"; "pr"; "p2"; "pn"; "vlo"; "epc"; "ep2"; "lhom"; "gal";
    "hk"]) THEN
  USE_THEN "kac" (LABEL_TAC "kfld" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  USE_THEN "kfld" (fun fld -> LABEL_TAC "jab"
   (MATCH_MP MODULE_IMP_ABELIAN_GROUP
     (ISPECL [`h:real->Q`; `N * p`]
       (MATCH_MP MODULE_HECKE_MODULE_BAR fld)))) THEN
  USE_THEN "jab" (fun t1 -> USE_THEN "lhom" (fun t2 ->
    MP_TAC(MATCH_MP TATE_MODULE_PRODUCT_LATTICE_LEVELS (CONJ t1 t2)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lt") (LABEL_TAC "lc")) THEN
  SUBGOAL_THEN `~(N * p = 0)` (LABEL_TAC "npz") THENL
   [REWRITE_TAC[MULT_EQ_0] THEN
    USE_THEN "nz" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "pr" (ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:Q ring`; `h:real->Q`; `N * p`] CB1_J0_COMM) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses ["kac"; "alg"; "npz"] REWRITE_TAC;
    DISCH_THEN(LABEL_TAC "comm")] THEN
  MP_TAC(ISPECL [`k:Q ring`; `h:real->Q`; `N:num`; `p:num`; `v:Q->bool`;
                 `m:Q->bool`] MG_IP_P8) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses ["kac"; "alg"; "nz"; "pr"; "p2"; "pn"; "vlo"]
      REWRITE_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` (LABEL_TAC "p8")) THEN
  EXISTS_TAC `c:num` THEN
  ABBREV_TAC `Fg = FST(free_module (O:B ring) {i:num | i < dimindex(:2)})` THEN
  ABBREV_TAC `sm = SND(free_module (O:B ring) {i:num | i < dimindex(:2)})` THEN
  ABBREV_TAC `Jz = jzero (k:Q ring) (h:real->Q) (N * p)` THEN
  SUBGOAL_THEN
   `module (O:B ring) (Fg:(num->B)group,sm:B->(num->B)->num->B)`
  (LABEL_TAC "fm") THENL
   [MAP_EVERY EXPAND_TAC ["Fg"; "sm"] THEN
    REWRITE_TAC[PAIR; MODULE_FREE_MODULE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s0:Q->Q`; `x:num->B`; `i:num`; `n:num`] THEN
  DISCH_THEN(mg_line_cong_labels ["s0i"; "xc"; "id"]) THEN
  SUBGOAL_THEN
   `(s0:Q->Q) IN group_carrier(galois_group (rational_field,k) (h:real->Q))`
  (LABEL_TAC "s0g") THENL
   [USE_THEN "s0i" MP_TAC THEN REWRITE_TAC[inertia_group] THEN
    SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `u1 = matrix_action (O:B ring) (rc:(Q->Q)->B^2^2) s0 x` THEN
  SUBGOAL_THEN `(u1:num->B) IN group_carrier Fg` (LABEL_TAC "u1c") THENL
   [MAP_EVERY EXPAND_TAC ["u1"; "Fg"] THEN
    REWRITE_TAC[MATRIX_ACTION_IN_FREE_MODULE];
    ALL_TAC] THEN
  ABBREV_TAC `yl = group_div Fg (u1:num->B) x` THEN
  SUBGOAL_THEN `(yl:num->B) IN group_carrier Fg` (LABEL_TAC "ylc") THENL
   [EXPAND_TAC "yl" THEN MATCH_MP_TAC GROUP_DIV THEN
    mg_line_cong_uses ["u1c"; "xc"] REWRITE_TAC;
    ALL_TAC] THEN
  USE_THEN "lc" (fun th -> USE_THEN "id"
   (LABEL_TAC "lci" o SPEC `n:num` o MATCH_MP th)) THEN
  (* the class of the displacement at the level n lies in the finite part *)
  SUBGOAL_THEN
   `(lat:(num->B)->num->num->mgi_jz) yl i n =
    group_mul Jz
     (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:Q ring,k) s0)))
            (lat x i n))
     (group_inv Jz (lat x i n))`
  (LABEL_TAC "zeq") THENL
   [EXPAND_TAC "yl" THEN
    USE_THEN "lci" (fun th -> USE_THEN "u1c" (fun t1 -> USE_THEN "xc"
     (fun t2 -> MP_TAC(MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_DIV th)
                               (CONJ t1 t2))))) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[group_div] THEN EXPAND_TAC "u1" THEN
    USE_THEN "gal" (fun th -> USE_THEN "s0g" (fun t1 -> USE_THEN "xc"
     (fun t2 -> USE_THEN "id" (fun t3 ->
        REWRITE_TAC[MATCH_MP th (CONJ t1 (CONJ t2 t3))]))));
    ALL_TAC] THEN
  USE_THEN "lt" (fun th -> USE_THEN "xc" (fun t1 -> USE_THEN "id"
   (fun t2 -> MP_TAC(SPEC `n:num` (MATCH_MP th (CONJ t1 t2)))))) THEN
  ABBREV_TAC `w = (lat:(num->B)->num->num->mgi_jz) x i n` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wc") (LABEL_TAC "wp")) THEN
  MP_TAC(ISPECL [`k:Q ring`; `h:real->Q`; `N:num`; `p:num`; `v:Q->bool`;
                 `m:Q->bool`; `p EXP n`; `s0:Q->Q`; `w:mgi_jz`]
    MG_IP_P1) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "zeq" (SUBST1_TAC o SYM) THEN
  DISCH_THEN(LABEL_TAC "zfin") THEN
  REMOVE_THEN "zeq" (K ALL_TAC) THEN
  (* the operator at p on the lattice *)
  SUBGOAL_THEN
   `!a:num->B.
        a IN group_carrier Fg
        ==> hecke_module_bar k h (N * p) (hecke_gen p)
              ((lat:(num->B)->num->num->mgi_jz) a i n) =
            lat ((sm:B->(num->B)->num->B) ep a) i n`
  (LABEL_TAC "tpl") THENL
   [X_GEN_TAC `a:num->B` THEN DISCH_TAC THEN
    USE_THEN "hk" (fun th -> USE_THEN "id" (fun t2 ->
      REWRITE_TAC[MATCH_MP th
        (CONJ (ASSUME `(a:num->B) IN group_carrier Fg`) t2)])) THEN
    MATCH_MP_TAC HECKE_MODULE_BAR_HECKE_GEN THEN
    mg_line_cong_uses ["kfld"; "comm"; "pr"] REWRITE_TAC THEN
    USE_THEN "lt" (fun th -> USE_THEN "id" (fun t2 ->
      MP_TAC(SPEC `n:num` (MATCH_MP th
        (CONJ (ASSUME `(a:num->B) IN group_carrier Fg`) t2))))) THEN
    EXPAND_TAC "Jz" THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_module_bar k h (N * p) (hecke_gen p)
     (hecke_module_bar k h (N * p) (hecke_gen p)
       ((lat:(num->B)->num->num->mgi_jz) yl i n)) =
    lat yl i n`
  (LABEL_TAC "tt") THENL
   [SUBGOAL_THEN `(sm:B->(num->B)->num->B) ep yl IN group_carrier Fg`
    ASSUME_TAC THENL
     [USE_THEN "fm" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
      mg_line_cong_uses ["epc"; "ylc"] REWRITE_TAC;
      ALL_TAC] THEN
    USE_THEN "tpl" (fun th -> USE_THEN "ylc" (fun t ->
      REWRITE_TAC[MATCH_MP th t])) THEN
    USE_THEN "tpl" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(sm:B->(num->B)->num->B) ep yl IN group_carrier Fg`)]) THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "fm" (fun th -> USE_THEN "epc" (fun t1 -> USE_THEN "ylc"
     (fun t2 -> REWRITE_TAC[GSYM(MATCH_MP (MATCH_MP MODULE_MUL_SMUL th)
                                  (CONJ t1 (CONJ t1 t2)))]))) THEN
    USE_THEN "ep2" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "fm" (fun th -> USE_THEN "ylc" (fun t2 ->
      REWRITE_TAC[MATCH_MP (MATCH_MP MODULE_1_SMUL th) t2]));
    ALL_TAC] THEN
  (* a fixed power of p carries it into the toric part *)
  USE_THEN "p8" (MP_TAC o SPECL
   [`n:num`; `(lat:(num->B)->num->num->mgi_jz) yl i n`]) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses ["zfin"; "tt"] REWRITE_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(lat:(num->B)->num->num->mgi_jz)
      (sm (ring_of_num (O:B ring) (p EXP c)) yl) i n =
    group_pow Jz (lat yl i n) (p EXP c)`
  SUBST1_TAC THENL
   [USE_THEN "fm" (fun th -> USE_THEN "ylc" (fun t ->
      REWRITE_TAC[MATCH_MP (MATCH_MP MODULE_OF_NUM_SMUL th) t])) THEN
    USE_THEN "lci" (fun th -> USE_THEN "ylc" (fun t ->
      MP_TAC(SPEC `p EXP c`
       (MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_POW th) t)))) THEN
    REWRITE_TAC[];
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The congruences: modulo p^n an inertia element multiplies the             *)
(* displacements, times p^c, by its exponent on the p^n-th roots of unity,   *)
(* and so does ep times a Frobenius element.                                 *)
(* ------------------------------------------------------------------------- *)

let MG_IP_LATTICE_CONGRUENCES =
  let fmth = ISPECL [`O:B ring`; `{i:num | i < dimindex(:2)}`]
               MODULE_FREE_MODULE in
  let smul_th = MATCH_MP MODULE_SMUL_GEN fmth
  and one_th = MATCH_MP MODULE_1_SMUL_GEN fmth
  and carr_th = REWRITE_RULE[ring_vector] RING_VECTOR_MATRIX_VECTOR_MUL in
  prove
 (`!(k:Q ring) (h:real->Q) (O:B ring) N p v m (rc:(Q->Q)->B^2^2) d
    (lat:(num->B)->num->num->mgi_jz) ep.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(N = 0) /\ prime p /\ ~(p = 2) /\ ~(p divides N) /\
     valuation_lies_over k (v,m) p /\
     ep IN ring_carrier O /\ ring_mul O ep ep = ring_1 O /\
     (!sg. sg IN group_carrier(galois_group(rational_field,k) h)
           ==> ring_matrix O (rc sg)) /\
     group_homomorphism
      (FST(free_module O {i:num | i < dimindex(:2)}),
       product_group {i:num | i < d}
         (\i. tate_module (jzero k h (N * p)) p)) lat /\
     (!x n. x IN group_carrier
                  (FST(free_module O {i:num | i < dimindex(:2)}))
            ==> ((!i. i < d ==> lat x i n = group_id(jzero k h (N * p))) <=>
                 ?y. y IN group_carrier
                           (FST(free_module O {i:num | i < dimindex(:2)})) /\
                     x = SND(free_module O {i:num | i < dimindex(:2)})
                           (ring_of_num O (p EXP n)) y)) /\
     (!sg x i n.
         sg IN group_carrier(galois_group(rational_field,k) h) /\
         x IN group_carrier(FST(free_module O {i:num | i < dimindex(:2)})) /\
         i < d
         ==> lat (matrix_action O rc sg x) i n =
             IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                   (lat x i n)) /\
     (!x i n.
         x IN group_carrier(FST(free_module O {i:num | i < dimindex(:2)})) /\
         i < d
         ==> lat (SND(free_module O {i:num | i < dimindex(:2)}) ep x) i n =
             hecke_operator_along k h (N * p) p (lat x i n))
     ==> ?c. (!s0 x sg n e i.
                s0 IN group_carrier
                       (inertia_group (rational_field,k) h
                          (subring_generated k v) m) /\
                ring_vector O x /\
                sg IN group_carrier
                       (inertia_group (rational_field,k) h
                          (subring_generated k v) m) /\
                (!z. z IN ring_carrier k /\
                     ring_pow k z (p EXP n) = ring_1 k
                     ==> sg z = ring_pow k z e) /\
                1 <= i /\ i <= 2
                ==> ring_divides O (ring_of_num O (p EXP n))
                     (ring_mul O (ring_of_num O (p EXP c))
                       (ring_sub O
                         ((ring_matrix_vector_mul O (rc sg)
                            ((lambda i. ring_sub O
                               ((ring_matrix_vector_mul O (rc s0) x)$i)
                               (x$i)):B^2))$i)
                         (ring_mul O (ring_of_num O e)
                           (((lambda i. ring_sub O
                               ((ring_matrix_vector_mul O (rc s0) x)$i)
                               (x$i)):B^2)$i))))) /\
             (!s0 x sg n e i.
                s0 IN group_carrier
                       (inertia_group (rational_field,k) h
                          (subring_generated k v) m) /\
                ring_vector O x /\
                is_frobenius_at (rational_field,k) h (v,m) p sg /\
                (!z. z IN ring_carrier k /\
                     ring_pow k z (p EXP n) = ring_1 k
                     ==> sg z = ring_pow k z e) /\
                1 <= i /\ i <= 2
                ==> ring_divides O (ring_of_num O (p EXP n))
                     (ring_mul O (ring_of_num O (p EXP c))
                       (ring_sub O
                         (ring_mul O ep
                           ((ring_matrix_vector_mul O (rc sg)
                              ((lambda i. ring_sub O
                                 ((ring_matrix_vector_mul O (rc s0) x)$i)
                                 (x$i)):B^2))$i))
                         (ring_mul O (ring_of_num O e)
                           (((lambda i. ring_sub O
                               ((ring_matrix_vector_mul O (rc s0) x)$i)
                               (x$i)):B^2)$i)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_line_cong_labels
   ["kac"; "alg"; "nz"; "pr"; "p2"; "pn"; "vlo"; "epc"; "ep2"; "mat"; "lhom";
    "sat"; "gal"; "hk"]) THEN
  MP_TAC(ISPECL
   [`k:Q ring`; `h:real->Q`; `O:B ring`; `N:num`; `p:num`; `v:Q->bool`;
    `m:Q->bool`; `rc:(Q->Q)->B^2^2`; `d:num`;
    `lat:(num->B)->num->num->mgi_jz`; `ep:B`] MG_IP_LATTICE_TORIC) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses
     ["kac"; "alg"; "nz"; "pr"; "p2"; "pn"; "vlo"; "epc"; "ep2"; "lhom";
      "gal"; "hk"] REWRITE_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` (LABEL_TAC "tor")) THEN
  EXISTS_TAC `c:num` THEN
  USE_THEN "kac" (LABEL_TAC "kfld" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  USE_THEN "kfld" (fun fld -> LABEL_TAC "jab"
   (MATCH_MP MODULE_IMP_ABELIAN_GROUP
     (ISPECL [`h:real->Q`; `N * p`]
       (MATCH_MP MODULE_HECKE_MODULE_BAR fld)))) THEN
  USE_THEN "jab" (fun t1 -> USE_THEN "lhom" (fun t2 -> LABEL_TAC "lt"
   (CONJUNCT1(MATCH_MP TATE_MODULE_PRODUCT_LATTICE_LEVELS (CONJ t1 t2))))) THEN
  SUBGOAL_THEN `~(N * p = 0)` (LABEL_TAC "npz") THENL
   [REWRITE_TAC[MULT_EQ_0] THEN
    USE_THEN "nz" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "pr" (ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:Q ring`; `h:real->Q`; `N * p`] CB1_J0_COMM) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses ["kac"; "alg"; "npz"] REWRITE_TAC;
    DISCH_THEN(LABEL_TAC "comm")] THEN
  MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF]
   (ISPECL [`k:Q ring`; `h:real->Q`; `N:num`; `p:num`; `v:Q->bool`;
            `m:Q->bool`] MG_IP_P3)) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses ["kac"; "alg"; "nz"; "pr"; "p2"; "pn"; "vlo"]
      REWRITE_TAC;
    DISCH_THEN(LABEL_TAC "p3" o CONJUNCT1)] THEN
  MP_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF]
   (ISPECL [`k:Q ring`; `h:real->Q`; `N:num`; `p:num`; `v:Q->bool`;
            `m:Q->bool`] MG_IP_P4)) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses ["kac"; "alg"; "nz"; "pr"; "p2"; "pn"; "vlo"]
      REWRITE_TAC;
    DISCH_THEN(LABEL_TAC "p4" o CONJUNCT1)] THEN
  CONJ_TAC THENL
   [(* the inertia group *)
    MAP_EVERY X_GEN_TAC
     [`s0:Q->Q`; `x:B^2`; `sg:Q->Q`; `n:num`; `e:num`; `i:num`] THEN
    DISCH_THEN(mg_line_cong_labels
     ["s0i"; "xv"; "sgi"; "ex"; "i1"; "i2"]) THEN
    SUBGOAL_THEN
     `(s0:Q->Q) IN
      group_carrier(galois_group (rational_field,k) (h:real->Q)) /\
      (sg:Q->Q) IN group_carrier(galois_group (rational_field,k) h)`
    (CONJUNCTS_THEN2 (LABEL_TAC "s0g") (LABEL_TAC "sgg")) THENL
     [USE_THEN "s0i" MP_TAC THEN USE_THEN "sgi" MP_TAC THEN
      REWRITE_TAC[inertia_group] THEN
      SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    USE_THEN "mat" (fun th ->
      USE_THEN "s0g" (LABEL_TAC "m0" o MATCH_MP th) THEN
      USE_THEN "sgg" (LABEL_TAC "mg" o MATCH_MP th)) THEN
    USE_THEN "xv" (LABEL_TAC "uc" o
      MATCH_MP UNSHIFT_VECTOR_IN_FREE_MODULE) THEN
    MP_TAC(ISPECL
     [`jzero (k:Q ring) (h:real->Q) (N * p)`; `p:num`; `d:num`; `O:B ring`;
      `rc:(Q->Q)->B^2^2`; `lat:(num->B)->num->num->mgi_jz`; `s0:Q->Q`;
      `sg:Q->Q`; `x:B^2`; `ring_of_num (O:B ring) (p EXP c)`;
      `ring_1 (O:B ring)`; `e:num`; `n:num`]
      LATTICE_SATURATED_DISPLACEMENT_CONGRUENCE) THEN
    ANTS_TAC THENL
     [mg_line_cong_uses ["jab"; "lhom"; "sat"; "m0"; "mg"; "xv"]
        REWRITE_TAC THEN
      REWRITE_TAC[RING_OF_NUM; RING_1] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "tor" (MP_TAC o SPECL
       [`s0:Q->Q`; `unshift_vector (x:B^2):num->B`; `j:num`; `n:num`]) THEN
      ANTS_TAC THENL
       [mg_line_cong_uses ["s0i"; "uc"] REWRITE_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      ABBREV_TAC
       `y1 = SND(free_module (O:B ring) {i:num | i < dimindex(:2)})
              (ring_of_num O (p EXP c))
              (group_div (FST(free_module O {i:num | i < dimindex(:2)}))
                (matrix_action O (rc:(Q->Q)->B^2^2) s0
                  (unshift_vector (x:B^2)))
                (unshift_vector x))` THEN
      DISCH_THEN(LABEL_TAC "y1t") THEN
      SUBGOAL_THEN
       `(y1:num->B) IN
        group_carrier(FST(free_module (O:B ring) {i:num | i < dimindex(:2)}))`
      (LABEL_TAC "y1c") THENL
       [EXPAND_TAC "y1" THEN MATCH_MP_TAC smul_th THEN
        REWRITE_TAC[RING_OF_NUM] THEN MATCH_MP_TAC GROUP_DIV THEN
        USE_THEN "uc" (fun th ->
          REWRITE_TAC[th; MATRIX_ACTION_IN_FREE_MODULE]);
        ALL_TAC] THEN
      REWRITE_TAC[MATCH_MP one_th
       (ISPECL [`O:B ring`; `rc:(Q->Q)->B^2^2`; `sg:Q->Q`; `y1:num->B`]
         MATRIX_ACTION_IN_FREE_MODULE)] THEN
      USE_THEN "gal" (fun th -> USE_THEN "sgg" (fun t1 -> USE_THEN "y1c"
       (fun t2 -> REWRITE_TAC[MATCH_MP th
          (CONJ t1 (CONJ t2 (ASSUME `j < d`)))]))) THEN
      USE_THEN "p3" MATCH_MP_TAC THEN EXISTS_TAC `p EXP n` THEN
      mg_line_cong_uses ["sgi"; "ex"; "y1t"] REWRITE_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
    mg_line_cong_uses ["i1"; "i2"] (fun ths ->
      SIMP_TAC(DIMINDEX_2 :: RING_MUL_LID :: carr_th :: ths));
    ALL_TAC] THEN
  (* the Frobenius elements *)
  MAP_EVERY X_GEN_TAC
   [`s0:Q->Q`; `x:B^2`; `sg:Q->Q`; `n:num`; `e:num`; `i:num`] THEN
  DISCH_THEN(mg_line_cong_labels
   ["s0i"; "xv"; "sgf"; "ex"; "i1"; "i2"]) THEN
  SUBGOAL_THEN
   `(s0:Q->Q) IN
    group_carrier(galois_group (rational_field,k) (h:real->Q)) /\
    (sg:Q->Q) IN group_carrier(galois_group (rational_field,k) h)`
  (CONJUNCTS_THEN2 (LABEL_TAC "s0g") (LABEL_TAC "sgg")) THENL
   [USE_THEN "s0i" MP_TAC THEN USE_THEN "sgf" MP_TAC THEN
    REWRITE_TAC[is_frobenius_at; inertia_group; decomposition_group] THEN
    SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  USE_THEN "mat" (fun th ->
    USE_THEN "s0g" (LABEL_TAC "m0" o MATCH_MP th) THEN
    USE_THEN "sgg" (LABEL_TAC "mg" o MATCH_MP th)) THEN
  USE_THEN "xv" (LABEL_TAC "uc" o MATCH_MP UNSHIFT_VECTOR_IN_FREE_MODULE) THEN
  MP_TAC(ISPECL
   [`jzero (k:Q ring) (h:real->Q) (N * p)`; `p:num`; `d:num`; `O:B ring`;
    `rc:(Q->Q)->B^2^2`; `lat:(num->B)->num->num->mgi_jz`; `s0:Q->Q`;
    `sg:Q->Q`; `x:B^2`; `ring_of_num (O:B ring) (p EXP c)`; `ep:B`;
    `e:num`; `n:num`] LATTICE_SATURATED_DISPLACEMENT_CONGRUENCE) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses ["jab"; "lhom"; "sat"; "m0"; "mg"; "xv"; "epc"]
      REWRITE_TAC THEN
    REWRITE_TAC[RING_OF_NUM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "tor" (MP_TAC o SPECL
     [`s0:Q->Q`; `unshift_vector (x:B^2):num->B`; `j:num`; `n:num`]) THEN
    ANTS_TAC THENL
     [mg_line_cong_uses ["s0i"; "uc"] REWRITE_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ABBREV_TAC
     `y1 = SND(free_module (O:B ring) {i:num | i < dimindex(:2)})
            (ring_of_num O (p EXP c))
            (group_div (FST(free_module O {i:num | i < dimindex(:2)}))
              (matrix_action O (rc:(Q->Q)->B^2^2) s0
                (unshift_vector (x:B^2)))
              (unshift_vector x))` THEN
    DISCH_THEN(LABEL_TAC "y1t") THEN
    SUBGOAL_THEN
     `(y1:num->B) IN
      group_carrier(FST(free_module (O:B ring) {i:num | i < dimindex(:2)}))`
    (LABEL_TAC "y1c") THENL
     [EXPAND_TAC "y1" THEN MATCH_MP_TAC smul_th THEN
      REWRITE_TAC[RING_OF_NUM] THEN MATCH_MP_TAC GROUP_DIV THEN
      USE_THEN "uc" (fun th ->
        REWRITE_TAC[th; MATRIX_ACTION_IN_FREE_MODULE]);
      ALL_TAC] THEN
    ABBREV_TAC `a1 = matrix_action (O:B ring) (rc:(Q->Q)->B^2^2) sg y1` THEN
    SUBGOAL_THEN
     `(a1:num->B) IN
      group_carrier(FST(free_module (O:B ring) {i:num | i < dimindex(:2)}))`
    (LABEL_TAC "a1c") THENL
     [EXPAND_TAC "a1" THEN REWRITE_TAC[MATRIX_ACTION_IN_FREE_MODULE];
      ALL_TAC] THEN
    USE_THEN "hk" (fun th -> USE_THEN "a1c" (fun t1 ->
      REWRITE_TAC[MATCH_MP th (CONJ t1 (ASSUME `j < d`))])) THEN
    SUBGOAL_THEN
     `hecke_operator_along k h (N * p) p
        ((lat:(num->B)->num->num->mgi_jz) a1 j n) =
      hecke_module_bar k h (N * p) (hecke_gen p) (lat a1 j n)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC HECKE_MODULE_BAR_HECKE_GEN THEN
      mg_line_cong_uses ["kfld"; "comm"; "pr"] REWRITE_TAC THEN
      USE_THEN "lt" (fun th -> USE_THEN "a1c" (fun t1 ->
        MP_TAC(SPEC `n:num` (MATCH_MP th (CONJ t1 (ASSUME `j < d`)))))) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "a1" THEN
    USE_THEN "gal" (fun th -> USE_THEN "sgg" (fun t1 -> USE_THEN "y1c"
     (fun t2 -> REWRITE_TAC[MATCH_MP th
        (CONJ t1 (CONJ t2 (ASSUME `j < d`)))]))) THEN
    USE_THEN "p4" (MP_TAC o SPECL
     [`p EXP n`; `sg:Q->Q`; `e:num`;
      `(lat:(num->B)->num->num->mgi_jz) y1 j n`]) THEN
    ANTS_TAC THENL
     [mg_line_cong_uses ["sgf"; "ex"; "y1t"] REWRITE_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
  mg_line_cong_uses ["i1"; "i2"] (fun ths -> SIMP_TAC(DIMINDEX_2 :: ths)));;

(* ------------------------------------------------------------------------- *)
(* THE LINE of a representation with a lattice as above: the decomposition   *)
(* group at the place maps it to itself, the inertia group acts trivially on *)
(* the quotient, and the Frobenius elements act on the quotient by ep.       *)
(* ------------------------------------------------------------------------- *)

(* An abbreviation whose defining equation gets a label. *)

let MG_IP_G3LINE_ABBREV_TAC (lab:string) (tm:term) : tactic =
  ABBREV_TAC tm THEN
  FIRST_X_ASSUM(LABEL_TAC lab o check (fun th ->
    is_eq(concl th) && rhs(concl th) = lhs tm));;

let MG_IP_ORDINARY_LINE =
  let carr_th = REWRITE_RULE[ring_vector] RING_VECTOR_MATRIX_VECTOR_MUL in
  prove
 (`!(k:Q ring) (h:real->Q) (O:B ring) j N p v m (rc:(Q->Q)->B^2^2) d
    (lat:(num->B)->num->num->mgi_jz) ep M Sp.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(N = 0) /\ prime p /\ ~(p = 2) /\ ~(p divides N) /\
     valuation_lies_over k (v,m) p /\
     DVR O /\ maximal_ideal O j /\ adically_complete O j /\
     ring_char O = 0 /\ ring_of_num O p IN j /\
     ep IN ring_carrier O /\ ring_mul O ep ep = ring_1 O /\
     galois_rep_adic (rational_field,k) h O j rc /\
     FINITE Sp /\ ~(M = 0) /\
     (!l v m sg.
         prime l /\ ~(l divides M) /\ ~(l IN Sp) /\
         valuation_lies_over k (v,m) l /\
         is_frobenius_at (rational_field,k) h (v,m) l sg
         ==> ring_matrix_det O (rc sg) = ring_of_num O l) /\
     group_homomorphism
      (FST(free_module O {i:num | i < dimindex(:2)}),
       product_group {i:num | i < d}
         (\i. tate_module (jzero k h (N * p)) p)) lat /\
     (!x n. x IN group_carrier
                  (FST(free_module O {i:num | i < dimindex(:2)}))
            ==> ((!i. i < d ==> lat x i n = group_id(jzero k h (N * p))) <=>
                 ?y. y IN group_carrier
                           (FST(free_module O {i:num | i < dimindex(:2)})) /\
                     x = SND(free_module O {i:num | i < dimindex(:2)})
                           (ring_of_num O (p EXP n)) y)) /\
     (!sg x i n.
         sg IN group_carrier(galois_group(rational_field,k) h) /\
         x IN group_carrier(FST(free_module O {i:num | i < dimindex(:2)})) /\
         i < d
         ==> lat (matrix_action O rc sg x) i n =
             IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                   (lat x i n)) /\
     (!x i n.
         x IN group_carrier(FST(free_module O {i:num | i < dimindex(:2)})) /\
         i < d
         ==> lat (SND(free_module O {i:num | i < dimindex(:2)}) ep x) i n =
             hecke_operator_along k h (N * p) p (lat x i n))
     ==> ?P:B^2^2.
           ring_matrix O P /\ ring_unit O (ring_matrix_det O P) /\
           (!sg. sg IN group_carrier
                        (decomposition_group(subfield_generated k {},k) I
                           (m INTER ring_carrier(ring_of_integers k)))
                 ==> ring_matrix_vector_mul O (rc sg) (lambda i. P$i$1) IN
                     ring_vector_line O (lambda i. P$i$1)) /\
           (!sg x. sg IN group_carrier
                          (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v) m) /\
                   ring_vector O x
                   ==> ((lambda i. ring_sub O
                           ((ring_matrix_vector_mul O (rc sg) x)$i)
                           (x$i)):B^2) IN
                       ring_vector_line O (lambda i. P$i$1)) /\
           (!sg x. is_frobenius_at (subfield_generated k {},k) I (v,m) p sg /\
                   ring_vector O x
                   ==> ((lambda i. ring_sub O
                           ((ring_matrix_vector_mul O (rc sg) x)$i)
                           (ring_mul O ep (x$i))):B^2) IN
                       ring_vector_line O (lambda i. P$i$1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_line_cong_labels
   ["kac"; "alg"; "nz"; "pr"; "p2"; "pn"; "vlo"; "dvr"; "max"; "cpl"; "ch0";
    "pj"; "epc"; "ep2"; "adic"; "fsp"; "mz"; "det"; "lhom"; "sat"; "gal";
    "hk"]) THEN
  (* the groups over the rational field and over the prime subfield *)
  MP_TAC(ISPECL [`k:Q ring`; `h:real->Q`] QBAR_RATIONAL_SETTING) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses ["kac"; "alg"] REWRITE_TAC; ALL_TAC] THEN
  DISCH_THEN(mg_line_cong_labels ["qs"; "gg"; "dd"; "ii"]) THEN
  USE_THEN "qs" (mg_line_cong_labels ["kac2"; "kch"; "kgal"] o
    GEN_REWRITE_RULE I [qbar_setting]) THEN
  SUBGOAL_THEN
   `!v m q s.
        is_frobenius_at (rational_field,k:Q ring) (h:real->Q) (v,m) q s <=>
        is_frobenius_at (subfield_generated k {},k) I (v,m) q s`
  (LABEL_TAC "ff") THENL
   [REWRITE_TAC[is_frobenius_at] THEN
    USE_THEN "dd" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_adic (subfield_generated (k:Q ring) {},k) I (O:B ring) j
      (rc:(Q->Q)->B^2^2)`
  (LABEL_TAC "adq") THENL
   [USE_THEN "adic" MP_TAC THEN
    REWRITE_TAC[galois_rep_adic; galois_rep_adic_continuous;
                galois_rep_finite_level] THEN
    USE_THEN "gg" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "adq" (LABEL_TAC "hom" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  USE_THEN "kac" (LABEL_TAC "kid" o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  USE_THEN "pr" (LABEL_TAC "pnz" o MATCH_MP PRIME_IMP_NZ) THEN
  (* the ring *)
  USE_THEN "dvr" (mg_line_cong_labels ["pid"; "loc"; "nfl"] o
    GEN_REWRITE_RULE I [DVR]) THEN
  USE_THEN "max" (LABEL_TAC "jid" o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `~((ring_1 O:B) IN j)` (LABEL_TAC "n1j") THENL
   [USE_THEN "max" MP_TAC THEN
    USE_THEN "loc" (fun th ->
      REWRITE_TAC[MATCH_MP LOCAL_RING_MAXIMAL_IDEAL_NONUNITS th]) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM; RING_UNIT_1];
    ALL_TAC] THEN
  (* the determinant is cyclotomic *)
  MP_TAC(ISPECL
   [`k:Q ring`; `O:B ring`; `j:B->bool`; `rc:(Q->Q)->B^2^2`; `p:num`;
    `Sp:num->bool`; `M:num`] MLPT_DET_CYCLOTOMIC) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses ["qs"; "loc"; "adq"; "pr"; "pj"; "fsp"; "mz"]
      REWRITE_TAC THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "pid" (ACCEPT_TAC o MATCH_MP PID_IMP_NOETHERIAN_RING);
      USE_THEN "max" (ACCEPT_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL);
      USE_THEN "ff" (fun th -> REWRITE_TAC[GSYM th]) THEN
      USE_THEN "det" ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[galois_rep_det_cyclotomic] THEN
  DISCH_THEN(LABEL_TAC "dc" o
    SIMP_RULE[IN_IDEAL_GENERATED_SING_EQ; RING_OF_NUM] o CONJUNCT2) THEN
  (* the congruences of the lattice, read over the prime subfield *)
  MP_TAC(ISPECL
   [`k:Q ring`; `h:real->Q`; `O:B ring`; `N:num`; `p:num`; `v:Q->bool`;
    `m:Q->bool`; `rc:(Q->Q)->B^2^2`; `d:num`;
    `lat:(num->B)->num->num->mgi_jz`; `ep:B`]
    MG_IP_LATTICE_CONGRUENCES) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses
     ["kac"; "alg"; "nz"; "pr"; "p2"; "pn"; "vlo"; "epc"; "ep2"; "lhom";
      "sat"; "gal"; "hk"] REWRITE_TAC THEN
    USE_THEN "gg" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `sg:Q->Q` THEN DISCH_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(subfield_generated (k:Q ring) {},k) (I:Q->Q)` THEN
    USE_THEN "hom" (fun th -> ASM_REWRITE_TAC[th]);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`
   (CONJUNCTS_THEN2 (LABEL_TAC "cA0") (LABEL_TAC "cB0"))) THEN
  REMOVE_THEN "cA0" (fun th -> USE_THEN "ii" (fun ii ->
    LABEL_TAC "cA" (REWRITE_RULE[ii] th))) THEN
  REMOVE_THEN "cB0" (fun th -> USE_THEN "ii" (fun ii -> USE_THEN "ff"
   (fun ff -> LABEL_TAC "cB" (REWRITE_RULE[ii; ff] th)))) THEN
  SUBGOAL_THEN `~(ring_of_num (O:B ring) (p EXP c) = ring_0 O)`
  (LABEL_TAC "tnz") THENL
   [USE_THEN "ch0" (fun th ->
      REWRITE_TAC[GEN_REWRITE_RULE I [RING_CHAR_EQ_0] th]) THEN
    mg_line_cong_uses ["pnz"] (fun ths -> REWRITE_TAC(EXP_EQ_0 :: ths));
    ALL_TAC] THEN
  (* the three sets of group elements *)
  USE_THEN "hom" (fun th -> LABEL_TAC "um"
   (ISPECL [`v:Q->bool`; `m:Q->bool`; `p:num`]
     (MATCH_MP MLPT_GALOIS_UNION_MATRIX th))) THEN
  MP_TAC(ISPECL [`k:Q ring`; `O:B ring`; `rc:(Q->Q)->B^2^2`; `v:Q->bool`;
                 `m:Q->bool`] GALOIS_REP_DECOMPOSITION_INERTIA_CONJUGATE) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses ["kch"; "hom"] REWRITE_TAC THEN
    USE_THEN "kgal" (fun th ->
      REWRITE_TAC[MATCH_MP GALOIS_IMP_ALGEBRAIC_EXTENSION th]) THEN
    USE_THEN "vlo" (MP_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
    SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "cj" o CONJUNCT2 o CONJUNCT2)] THEN
  MG_IP_G3LINE_ABBREV_TAC "igd"
   `ig = group_carrier
          (inertia_group(subfield_generated (k:Q ring) {},k) I
             (subring_generated k v) m)` THEN
  MG_IP_G3LINE_ABBREV_TAC "dgd"
   `dg = group_carrier
          (decomposition_group(subfield_generated (k:Q ring) {},k) I
             (m INTER ring_carrier(ring_of_integers k)))` THEN
  (* the line *)
  MP_TAC(ISPECL
   [`O:B ring`; `j:B->bool`; `\n:num. ring_of_num (O:B ring) (p EXP n)`;
    `ring_of_num (O:B ring) (p EXP c)`; `ring_of_num (O:B ring) (p EXP c)`;
    `ep:B`;
    `{(lambda i. ring_sub O
        ((ring_matrix_vector_mul O ((rc:(Q->Q)->B^2^2) s) x)$i)
        (x$i)):B^2 | s,x | s IN ig /\ ring_vector O x}`;
    `rc:(Q->Q)->B^2^2`; `dg:(Q->Q)->bool`;
    `{s:Q->Q | is_frobenius_at (subfield_generated (k:Q ring) {},k) I
                 (v,m) p s}`]
    RING_VECTOR_LINE_OF_EIGEN_CONGRUENCES_2) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `P:B^2^2` THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  mg_line_cong_uses ["dvr"; "max"; "epc"; "tnz"] REWRITE_TAC THEN
  REWRITE_TAC[RING_OF_NUM] THEN
  REPEAT CONJ_TAC THENL
   [(* only 0 is divisible by all powers of p *)
    X_GEN_TAC `a:B` THEN REWRITE_TAC[RING_OF_NUM_EXP] THEN STRIP_TAC THEN
    MATCH_MP_TAC ADICALLY_COMPLETE_DIVIDES_POW_EQ_0 THEN
    MAP_EVERY EXISTS_TAC [`j:B->bool`; `ring_of_num (O:B ring) p`] THEN
    mg_line_cong_uses ["jid"; "cpl"; "pj"] (fun ths -> ASM_REWRITE_TAC ths);
    (* the displacements are vectors *)
    REWRITE_TAC[FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_VECTOR_LAMBDA_SUB THEN
    ASM_REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL];
    (* a displacement other than 0 *)
    MP_TAC(ISPECL [`k:Q ring`; `h:real->Q`; `p:num`; `v:Q->bool`;
                   `m:Q->bool`; `1`] QBAR_RATIONAL_INERTIA_SQUARE) THEN
    ANTS_TAC THENL
     [mg_line_cong_uses ["kac"; "alg"; "pr"; "p2"; "vlo"] REWRITE_TAC;
      ALL_TAC] THEN
    mg_line_cong_uses ["ii"; "igd"] REWRITE_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `s2:Q->Q`
     (CONJUNCTS_THEN2 (LABEL_TAC "s2i") (LABEL_TAC "s2x"))) THEN
    USE_THEN "um" (MP_TAC o SPEC `s2:Q->Q`) THEN REWRITE_TAC[IN_UNION] THEN
    USE_THEN "s2i" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s2g") (LABEL_TAC "s2m")) THEN
    REWRITE_TAC[EXISTS_IN_GSPEC] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(LABEL_TAC "all0" o
      REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
    SUBGOAL_THEN
     `!x:B^2. ring_vector O x
              ==> ring_matrix_vector_mul O ((rc:(Q->Q)->B^2^2) s2) x = x`
    (LABEL_TAC "fix") THENL
     [X_GEN_TAC `x:B^2` THEN DISCH_TAC THEN
      USE_THEN "all0" (MP_TAC o SPECL [`s2:Q->Q`; `x:B^2`]) THEN
      ANTS_TAC THENL
       [USE_THEN "s2i" (fun th -> ASM_REWRITE_TAC[th]); ALL_TAC] THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
      MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `i:num` THEN
      DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC RING_SUB_EQ_0 THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC carr_th THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `ring_vector O (x:B^2)` THEN REWRITE_TAC[ring_vector] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "s2m" (fun t1 -> USE_THEN "fix" (fun t2 ->
      MP_TAC(MATCH_MP RING_MATRIX_DET_FIXES_ALL_2 (CONJ t1 t2)))) THEN
    DISCH_THEN(LABEL_TAC "d1") THEN
    USE_THEN "dc" (MP_TAC o SPECL [`1`; `s2:Q->Q`; `2`]) THEN
    ANTS_TAC THENL
     [mg_line_cong_uses ["s2g"; "s2x"] REWRITE_TAC; ALL_TAC] THEN
    USE_THEN "d1" (fun th -> REWRITE_TAC[th; EXP_1; ring_divides]) THEN
    DISCH_THEN(X_CHOOSE_THEN `q:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qe")) o
     CONJUNCT2 o CONJUNCT2) THEN
    USE_THEN "n1j" MP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_1 O:B = ring_neg O (ring_mul O (ring_of_num O p) q)`
    SUBST1_TAC THENL
     [USE_THEN "qe" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[ARITH_RULE `2 = 1 + 1`; RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
      MG_LINE_CONG_RING_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_NEG THEN
    USE_THEN "jid" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    mg_line_cong_uses ["jid"; "pj"] (fun ths -> ASM_REWRITE_TAC ths);
    (* matrices *)
    X_GEN_TAC `s:Q->Q` THEN USE_THEN "um" (MP_TAC o SPEC `s:Q->Q`) THEN
    REWRITE_TAC[IN_UNION] THEN CONV_TAC TAUT;
    (* the decomposition group maps displacements to displacements *)
    MATCH_MP_TAC RING_VECTOR_DISPLACEMENTS_CONJUGATE_STABLE THEN
    CONJ_TAC THENL
     [X_GEN_TAC `s:Q->Q` THEN USE_THEN "um" (MP_TAC o SPEC `s:Q->Q`) THEN
      REWRITE_TAC[IN_UNION] THEN CONV_TAC TAUT;
      USE_THEN "cj" ACCEPT_TAC];
    (* an inertia element that squares the p^n-th roots of unity *)
    X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`k:Q ring`; `h:real->Q`; `p:num`; `v:Q->bool`;
                   `m:Q->bool`; `n:num`] QBAR_RATIONAL_INERTIA_SQUARE) THEN
    ANTS_TAC THENL
     [mg_line_cong_uses ["kac"; "alg"; "pr"; "p2"; "vlo"] REWRITE_TAC;
      ALL_TAC] THEN
    mg_line_cong_uses ["ii"; "igd"] REWRITE_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `s2:Q->Q`
     (CONJUNCTS_THEN2 (LABEL_TAC "s2i") (LABEL_TAC "s2x"))) THEN
    MAP_EVERY EXISTS_TAC
     [`(rc:(Q->Q)->B^2^2) s2`; `ring_of_num (O:B ring) 2`] THEN
    REWRITE_TAC[RING_OF_NUM] THEN
    USE_THEN "um" (MP_TAC o SPEC `s2:Q->Q`) THEN REWRITE_TAC[IN_UNION] THEN
    USE_THEN "s2i" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s2g") (LABEL_TAC "s2m")) THEN
    USE_THEN "s2m" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_sub O (ring_of_num O 2)
          (ring_mul O (ring_of_num O 2) (ring_of_num O 2)) =
        ring_neg O (ring_of_num (O:B ring) 2)`
      SUBST1_TAC THENL
       [REWRITE_TAC[ARITH_RULE `2 = 1 + 1`; RING_OF_NUM_ADD;
                    RING_OF_NUM_1] THEN
        MG_LINE_CONG_RING_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC RING_UNIT_NEG THEN
      MATCH_MP_TAC RING_UNIT_OF_NUM_COPRIME_MAXIMAL THEN
      MAP_EVERY EXISTS_TAC [`j:B->bool`; `p:num`] THEN
      mg_line_cong_uses ["loc"; "max"; "pj"] REWRITE_TAC THEN
      mg_line_cong_uses ["pr"; "p2"] (fun ths ->
        SIMP_TAC(PRIME_COPRIME_EQ :: DIVIDES_PRIME_PRIME :: PRIME_2 :: ths));
      USE_THEN "dc" MATCH_MP_TAC THEN
      mg_line_cong_uses ["s2g"; "s2x"] REWRITE_TAC;
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`y:B^2`; `i:num`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `s0:Q->Q` (X_CHOOSE_THEN `x:B^2`
         (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))
       STRIP_ASSUME_TAC) THEN
      USE_THEN "cA" MATCH_MP_TAC THEN
      mg_line_cong_uses ["s2i"; "s2x"] (fun ths -> ASM_REWRITE_TAC ths)];
    (* the determinant of a Frobenius element is a unit *)
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `s:Q->Q` THEN DISCH_TAC THEN
    USE_THEN "um" (MP_TAC o SPEC `s:Q->Q`) THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [DISJ2_TAC THEN DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    USE_THEN "hom" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `s:Q->Q`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    (* a Frobenius element *)
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`s:Q->Q`; `n:num`] THEN
    DISCH_THEN(LABEL_TAC "sf") THEN
    USE_THEN "um" (MP_TAC o SPEC `s:Q->Q`) THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [DISJ2_TAC THEN DISJ2_TAC THEN USE_THEN "sf" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "sgl" o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:Q ring`; `p EXP n`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ANTS_TAC THENL
     [mg_line_cong_uses ["kac"; "kch"; "pnz"] (fun ths ->
        REWRITE_TAC(DIVIDES_ZERO :: EXP_EQ_0 :: ths));
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `zeta:Q`
     (CONJUNCTS_THEN2 (LABEL_TAC "zc") (LABEL_TAC "zo")) o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`; `s:Q->Q`;
      `zeta:Q`; `p EXP n`] GALOIS_GROUP_ROOTS_OF_UNITY_EXPONENT) THEN
    ANTS_TAC THENL
     [mg_line_cong_uses ["kid"; "sgl"; "zc"; "zo"; "pnz"] (fun ths ->
        REWRITE_TAC(EXP_EQ_0 :: ths));
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` (LABEL_TAC "ax")) THEN
    EXISTS_TAC `ring_of_num (O:B ring) a` THEN REWRITE_TAC[RING_OF_NUM] THEN
    CONJ_TAC THENL
     [USE_THEN "dc" MATCH_MP_TAC THEN
      mg_line_cong_uses ["sgl"; "ax"] REWRITE_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`y:B^2`; `i:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `s0:Q->Q` (X_CHOOSE_THEN `x:B^2`
       (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))
     STRIP_ASSUME_TAC) THEN
    USE_THEN "cB" MATCH_MP_TAC THEN
    mg_line_cong_uses ["sf"; "ax"] (fun ths -> ASM_REWRITE_TAC ths)]);;

(* ------------------------------------------------------------------------- *)
(* The ordinary line at an odd prime that divides the level once, for the    *)
(* representation over the ring itself: the hypotheses of MG_G3_ODD_SELF     *)
(* (lam is odd); the representation rho over O itself with the Frobenius     *)
(* traces of f; the matrix P whose first column spans the line, and the      *)
(* scalar ep.                                                                *)
(* ------------------------------------------------------------------------- *)

let MG_IP_G3_ONE = prove
 (`!(k:Q ring) (O:B ring).
  qbar_setting k
  ==> !M (f:complex->complex) lam Sp j (iota:complex->B) v0 m0.
     ~(M = 0) /\ newform M 2 f /\ qcoefficient (&1) f 1 = Cx(&1) /\
     prime lam /\ ~(lam = 2) /\ FINITE Sp /\ lam IN Sp /\
     (!q. prime q /\ q divides M ==> q IN Sp) /\
     DVR O /\ maximal_ideal O j /\ adically_complete O j /\
     FINITE(ring_carrier(quotient_ring O j)) /\ ring_char O = 0 /\
     ring_of_num O lam IN j /\
     ring_homomorphism
      (subring_generated complex_ring
         {qcoefficient (&1) f q | prime q /\ ~(q divides M) /\
                            ~(q IN Sp DIFF {lam})},O) iota /\
     lam divides M /\ ~(lam EXP 2 divides M) /\
     valuation_lies_over k (v0,m0) lam
     ==> ?(rho:(Q->Q)->B^2^2).
           galois_rep_adic (subfield_generated k {},k) I O j rho /\
           (!p v m sg.
               prime p /\ ~(p divides M) /\ ~(p IN Sp) /\
               valuation_lies_over k (v,m) p /\
               is_frobenius_at (subfield_generated k {},k) I (v,m) p sg
               ==> ring_matrix_trace O (rho sg) =
                   iota(qcoefficient (&1) f p) /\
                   ring_matrix_det O (rho sg) = ring_of_num O p) /\
           ?(P:B^2^2) ep.
             ((qcoefficient (&1) f lam = Cx(&1) /\ ep = ring_1 O) \/
              (qcoefficient (&1) f lam = --Cx(&1) /\
               ep = ring_neg O (ring_1 O))) /\
             ring_matrix O P /\ ring_unit O (ring_matrix_det O P) /\
             (!sg. sg IN group_carrier
                        (decomposition_group(subfield_generated k {},k)
                           I (m0 INTER ring_carrier(ring_of_integers k)))
                   ==> ring_matrix_vector_mul O (rho sg) (lambda i. P$i$1) IN
                       ring_vector_line O (lambda i. P$i$1)) /\
             (!sg x. sg IN group_carrier
                          (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v0) m0) /\
                     ring_vector O x
                     ==> ((lambda i. ring_sub O
                             (ring_matrix_vector_mul O (rho sg) x$i)
                             (x$i)):B^2) IN
                         ring_vector_line O (lambda i. P$i$1)) /\
             (!sg x. is_frobenius_at (subfield_generated k {},k) I
                       (v0,m0) lam sg /\
                     ring_vector O x
                     ==> ((lambda i. ring_sub O
                             (ring_matrix_vector_mul O (rho sg) x$i)
                             (ring_mul O ep (x$i))):B^2) IN
                         ring_vector_line O (lambda i. P$i$1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "qs") THEN
  MAP_EVERY X_GEN_TAC
   [`M:num`; `f:complex->complex`; `lam:num`; `Sp:num->bool`; `j:B->bool`;
    `iota:complex->B`; `v0:Q->bool`; `m0:Q->bool`] THEN
  DISCH_THEN(mg_line_cong_labels
   ["mz"; "nf"; "a1"; "pr"; "p2"; "fsp"; "lsp"; "msp"; "dvr"; "max"; "cpl";
    "fq"; "ch0"; "pj"; "io"; "ldm"; "l2"; "vlo"]) THEN
  (* an embedding h of the rational field *)
  USE_THEN "qs" (mg_line_cong_labels ["kac"; "kch"; "kgal"] o
    GEN_REWRITE_RULE I [qbar_setting]) THEN
  USE_THEN "kac" (LABEL_TAC "kfld" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `k:Q ring` RATIONAL_FIELD_EMBEDDING_CHAR_0) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses ["kfld"; "kch"] REWRITE_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real->Q` (LABEL_TAC "hmono" o CONJUNCT1)) THEN
  SUBGOAL_THEN `algebraic_extension (rational_field,k) (h:real->Q)`
  (LABEL_TAC "alg") THENL
   [MATCH_MP_TAC ALGEBRAIC_EXTENSION_FROM_PRIME_SUBFIELD THEN
    REWRITE_TAC[field_extension; FIELD_RATIONAL_FIELD] THEN
    mg_line_cong_uses ["kfld"; "hmono"] REWRITE_TAC THEN
    USE_THEN "kgal" (ACCEPT_TAC o MATCH_MP GALOIS_IMP_ALGEBRAIC_EXTENSION);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:Q ring`; `h:real->Q`] QBAR_RATIONAL_SETTING) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses ["kac"; "alg"] REWRITE_TAC; ALL_TAC] THEN
  DISCH_THEN(mg_line_cong_labels ["qs2"; "gg"; "dd"; "ii"]) THEN
  SUBGOAL_THEN
   `!v m q s.
        is_frobenius_at (rational_field,k:Q ring) (h:real->Q) (v,m) q s <=>
        is_frobenius_at (subfield_generated k {},k) I (v,m) q s`
  (LABEL_TAC "ff") THENL
   [REWRITE_TAC[is_frobenius_at] THEN
    USE_THEN "dd" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  (* the level M = N lam with lam prime to N *)
  USE_THEN "ldm" (X_CHOOSE_THEN `N:num` (LABEL_TAC "mn") o
    GEN_REWRITE_RULE I [divides]) THEN
  SUBGOAL_THEN `M = N * lam` SUBST_ALL_TAC THENL
   [USE_THEN "mn" SUBST1_TAC THEN MATCH_ACCEPT_TAC MULT_SYM; ALL_TAC] THEN
  REMOVE_THEN "mn" (K ALL_TAC) THEN
  SUBGOAL_THEN `~(N = 0) /\ ~(lam divides N)`
  (CONJUNCTS_THEN2 (LABEL_TAC "nz") (LABEL_TAC "pn")) THENL
   [CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN USE_THEN "mz" MP_TAC THEN
      REWRITE_TAC[MULT_CLAUSES];
      REWRITE_TAC[divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC) THEN
      USE_THEN "l2" MP_TAC THEN REWRITE_TAC[EXP_2] THEN
      CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!l. ~(l divides N * lam) ==> ~(l = lam)`
  (LABEL_TAC "lne") THENL
   [USE_THEN "ldm" MP_TAC THEN MESON_TAC[]; ALL_TAC] THEN
  (* the coefficient at lam is 1 or -1 *)
  MP_TAC(SPECL [`N * lam`; `f:complex->complex`; `lam:num`]
    NEWFORM_AL_WEIGHT2) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[normnew] THEN
    mg_line_cong_uses ["mz"; "nf"; "a1"; "pr"; "ldm"] REWRITE_TAC THEN
    USE_THEN "l2" MP_TAC THEN REWRITE_TAC[EXP_2];
    DISCH_THEN(LABEL_TAC "al")] THEN
  SUBGOAL_THEN
   `?ep:B. ep IN ring_carrier O /\ ring_mul O ep ep = ring_1 O /\
           (iota:complex->B) (qcoefficient (&1) f lam) = ep /\
           ((qcoefficient (&1) f lam = Cx(&1) /\ ep = ring_1 O) \/
            (qcoefficient (&1) f lam = --Cx(&1) /\
             ep = ring_neg O (ring_1 O)))`
  (X_CHOOSE_THEN `ep:B` (mg_line_cong_labels ["epc"; "ep2"; "iep"; "epd"]))
  THENL
   [USE_THEN "al" (DISJ_CASES_THEN (LABEL_TAC "alv")) THENL
     [EXISTS_TAC `ring_1 (O:B ring)` THEN
      USE_THEN "alv" (fun th -> REWRITE_TAC[th]) THEN
      SIMP_TAC[RING_1; RING_MUL_LID] THEN
      USE_THEN "io" (MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
      REWRITE_TAC[SUBRING_GENERATED; COMPLEX_RING_CLAUSES];
      EXISTS_TAC `ring_neg O (ring_1 (O:B ring))` THEN
      USE_THEN "alv" (fun th -> REWRITE_TAC[th]) THEN
      SIMP_TAC[RING_NEG; RING_1; RING_MUL_LNEG; RING_MUL_RNEG; RING_NEG_NEG;
               RING_MUL_LID] THEN
      USE_THEN "io" (fun th ->
        MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 th) THEN
        MP_TAC(SPEC `Cx(&1)` (MATCH_MP RING_HOMOMORPHISM_NEG th)) THEN
        MP_TAC(ISPEC (rand(rator(rand(rator(concl th))))) RING_1)) THEN
      REWRITE_TAC[SUBRING_GENERATED; COMPLEX_RING_CLAUSES] THEN
      SMT_TAC[]];
    ALL_TAC] THEN
  (* the eigenplane of f at lam *)
  MP_TAC(ISPECL
   [`k:Q ring`; `h:real->Q`; `O:B ring`; `N * lam`; `f:complex->complex`;
    `lam:num`; `Sp:num->bool`; `j:B->bool`; `iota:complex->B`]
    MG_EP_AT) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses
     ["kac"; "alg"; "mz"; "nf"; "a1"; "pr"; "ldm"; "l2"; "fsp"; "msp"; "dvr";
      "max"; "cpl"; "fq"; "ch0"; "pj"] REWRITE_TAC THEN
    SUBGOAL_THEN
     `{qcoefficient (&1) f q | prime q /\ ~(q divides N * lam) /\ ~(q IN Sp)} =
      {qcoefficient (&1) f q | prime q /\ ~(q divides N * lam) /\
                         ~(q IN Sp DIFF {lam})}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_SING] THEN
      USE_THEN "ldm" MP_TAC THEN MESON_TAC[];
      USE_THEN "io" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rc:(Q->Q)->B^2^2` (X_CHOOSE_THEN `d:num`
   (X_CHOOSE_THEN `lat:(num->B)->num->num->mgi_jz`
     (mg_line_cong_labels
       ["adic"; "trdet"; "unr"; "lhom"; "sat"; "gal"; "hkl"; "hkp"])))) THEN
  (* the line *)
  MP_TAC(ISPECL
   [`k:Q ring`; `h:real->Q`; `O:B ring`; `j:B->bool`; `N:num`; `lam:num`;
    `v0:Q->bool`; `m0:Q->bool`; `rc:(Q->Q)->B^2^2`; `d:num`;
    `lat:(num->B)->num->num->mgi_jz`; `ep:B`; `N * lam`; `Sp:num->bool`]
    MG_IP_ORDINARY_LINE) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses
     ["kac"; "alg"; "nz"; "pr"; "p2"; "pn"; "vlo"; "dvr"; "max"; "cpl"; "ch0";
      "pj"; "epc"; "ep2"; "adic"; "fsp"; "mz"; "lhom"; "sat"; "gal"]
      REWRITE_TAC THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`l:num`; `v:Q->bool`; `m:Q->bool`; `sg:Q->Q`] THEN
      STRIP_TAC THEN
      USE_THEN "trdet" (MP_TAC o SPECL
       [`l:num`; `v:Q->bool`; `m:Q->bool`; `sg:Q->Q`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "lne" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        SIMP_TAC[]];
      USE_THEN "iep" (fun th -> REWRITE_TAC[GSYM th]) THEN
      USE_THEN "hkp" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:B^2^2`
   (mg_line_cong_labels ["pm"; "pu"; "c1"; "c2"; "c3"])) THEN
  (* the statement *)
  EXISTS_TAC `rc:(Q->Q)->B^2^2` THEN CONJ_TAC THENL
   [USE_THEN "adic" MP_TAC THEN
    REWRITE_TAC[galois_rep_adic; galois_rep_adic_continuous;
                galois_rep_finite_level] THEN
    USE_THEN "gg" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `v:Q->bool`; `m:Q->bool`; `sg:Q->Q`] THEN
    USE_THEN "ff" (fun th -> REWRITE_TAC[GSYM th]) THEN STRIP_TAC THEN
    USE_THEN "trdet" (MP_TAC o SPECL
     [`l:num`; `v:Q->bool`; `m:Q->bool`; `sg:Q->Q`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "lne" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`P:B^2^2`; `ep:B`] THEN
  mg_line_cong_uses ["epd"; "pm"; "pu"; "c1"; "c2"; "c3"] REWRITE_TAC);;

(* ========================================================================= *)
(* The form with a finite extension b of O, with b on the type of O.         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The form with a ring on the type of O: b = O with the identity, jb = j.   *)
(* ------------------------------------------------------------------------- *)

let MG_G3_ODD_SELF = prove
 (`!(k:Q ring) (O:B ring).
  qbar_setting k
  ==> !M (f:complex->complex) lam S j (iota:complex->B) v0 m0.
     ~(M = 0) /\ newform M 2 f /\ qcoefficient (&1) f 1 = Cx(&1) /\
     prime lam /\ ~(lam = 2) /\ FINITE S /\ lam IN S /\
     (!q. prime q /\ q divides M ==> q IN S) /\
     DVR O /\ maximal_ideal O j /\ adically_complete O j /\
     FINITE(ring_carrier(quotient_ring O j)) /\ ring_char O = 0 /\
     ring_of_num O lam IN j /\
     ring_homomorphism
      (subring_generated complex_ring
         {qcoefficient (&1) f q | prime q /\ ~(q divides M) /\
                            ~(q IN S DIFF {lam})},O) iota /\
     lam divides M /\ ~(lam EXP 2 divides M) /\
     valuation_lies_over k (v0,m0) lam
     ==> ?(b:B ring) hh jb (rho:(Q->Q)->B^2^2).
           ring_homomorphism(O,b) hh /\
           (!x. x IN ring_carrier O /\ hh x = ring_0 b ==> x = ring_0 O) /\
           (!x. x IN ring_carrier O /\ ring_unit b (hh x) ==> ring_unit O x) /\
           finite_algebra (O,b) hh /\
           DVR b /\ maximal_ideal b jb /\ adically_complete b jb /\
           FINITE(ring_carrier(quotient_ring b jb)) /\ ring_char b = 0 /\
           galois_rep_adic (subfield_generated k {},k) I b jb rho /\
           (!p v m g.
               prime p /\ ~(p divides M) /\ ~(p IN S) /\
               valuation_lies_over k (v,m) p /\
               is_frobenius_at (subfield_generated k {},k) I (v,m) p g
               ==> ring_matrix_trace b (rho g) =
                   hh(iota(qcoefficient (&1) f p)) /\
                   ring_matrix_det b (rho g) = ring_of_num b p) /\
           ?(P:B^2^2) ep.
             ((qcoefficient (&1) f lam = Cx(&1) /\ ep = ring_1 b) \/
              (qcoefficient (&1) f lam = --Cx(&1) /\
               ep = ring_neg b (ring_1 b))) /\
             ring_matrix b P /\ ring_unit b (ring_matrix_det b P) /\
             (!g. g IN group_carrier
                       (decomposition_group(subfield_generated k {},k)
                          I (m0 INTER ring_carrier(ring_of_integers k)))
                  ==> ring_matrix_vector_mul b (rho g) (lambda i. P$i$1) IN
                      ring_vector_line b (lambda i. P$i$1)) /\
             (!g x. g IN group_carrier
                         (inertia_group(subfield_generated k {},k) I
                            (subring_generated k v0) m0) /\
                    ring_vector b x
                    ==> ((lambda i. ring_sub b
                            (ring_matrix_vector_mul b (rho g) x$i)
                            (x$i)):B^2) IN
                        ring_vector_line b (lambda i. P$i$1)) /\
             (!g x. is_frobenius_at (subfield_generated k {},k) I
                      (v0,m0) lam g /\
                    ring_vector b x
                    ==> ((lambda i. ring_sub b
                            (ring_matrix_vector_mul b (rho g) x$i)
                            (ring_mul b ep (x$i))):B^2) IN
                        ring_vector_line b (lambda i. P$i$1))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:Q ring`; `O:B ring`] MG_IP_G3_ONE) THEN
  DISCH_THEN(fun th -> DISCH_THEN(ASSUME_TAC o MATCH_MP th)) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:(Q->Q)->B^2^2` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`O:B ring`; `\x:B. x`; `j:B->bool`; `rho:(Q->Q)->B^2^2`] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID; finite_algebra; ALGEBRA_MODULE_ID;
                  FINITELY_GENERATED_RING_MODULE] THEN
  REPEAT(CONJ_TAC THENL [SIMP_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  MAP_EVERY EXISTS_TAC [`P:B^2^2`; `ep:B`] THEN ASM_REWRITE_TAC[]);;

the_interface := mg_ip_g3line_saved_interface;;
type_invention_error := mg_ip_g3line_saved_tie;;
