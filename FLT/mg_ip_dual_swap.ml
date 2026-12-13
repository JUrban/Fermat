(* ========================================================================= *)
(* THE PRIME p THAT DIVIDES THE LEVEL ONCE: THE ATKIN-LEHNER INVOLUTION AT p *)
(* IS MINUS A FROBENIUS ELEMENT ON THE TORSION OF J_0(N p) MODULO THE FINITE *)
(* PART.                                                                     *)
(*                                                                           *)
(* Let k be an algebraically closed field that is algebraic over the         *)
(* rational field through h, N a nonzero number, p a prime that does not     *)
(* divide N and (v,m) a place of k over p. For a Frobenius element sg at     *)
(* (v,m) and every class x of jzero k h (N * p) killed by n the class        *)
(*   w x + sg x,   w = atkin_lehner_bar k h N p,                             *)
(* lies in the finite part mg_ip_fin k h N p (v,m) n of FLT/                 *)
(* mg_ip_defs.ml (the good classes killed by n for the chosen covering of    *)
(* X_0(N p) at the place).                                                   *)
(*  - MG_IP_P4_SWAP_OF_INSTANCE: the statement where an instance             *)
(*    mg_ip_instance exists. The covering of the chosen instance             *)
(*    (MG_IP_COVER_EXPLICIT) has the involution w as an automorphism that    *)
(*    exchanges the two charts, over the identity of the constants           *)
(*    (X0NQ_SWAP_AUTOMORPHISM of FLT/mg_x0model_swap.ml), and the            *)
(*    Frobenius element as an automorphism that keeps the charts             *)
(*    (X0NQ_FROBENIUS_AUTOMORPHISM of FLT/mg_x0inst_auto.ml); both move      *)
(*    the first node of a crossing to its image under the Frobenius map of   *)
(*    the residue curve. So CURVE_COVER_SWAP_AUTOMORPHISM_FIN of FLT/        *)
(*    mg_cover_swap_auto.ml applies.                                         *)
(*  - MG_IP_P4_SWAP: the same for p odd, where an instance exists by         *)
(*    MG_IP_INSTANCE_EXISTS of FLT/mg_ip_exists.ml.                          *)
(*                                                                           *)
(* The needs lines: the covering vocabulary comes first (its files of glued  *)
(* curves use the name places as a variable and must be read before the      *)
(* files of the model). The file pins the numeral priorities after its needs *)
(* lines and restores the interface and the type invention flag at its end.  *)
(* ========================================================================= *)

let mg_ip_dual_swap_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_swap_auto.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_hecke.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_swap.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mg_ip_inputs.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_exists.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_cover.ml";;
type_invention_error := true;;

let mg_ip_dual_swap_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Where an instance exists.                                                 *)
(* ------------------------------------------------------------------------- *)

let MG_IP_P4_SWAP_OF_INSTANCE = prove
 (`!(k:A ring) (h:real->A) N p v m.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
        ~(p divides N) /\ valuation_lies_over k (v,m) p /\
        (?c d. mg_ip_instance k h N p (v,m) c d)
        ==> !n sg x.
              is_frobenius_at (rational_field,k) h (v,m) p sg /\
              x IN group_carrier(jzero k h (N * p)) /\
              group_pow (jzero k h (N * p)) x n = group_id(jzero k h (N * p))
              ==> group_mul (jzero k h (N * p))
                    (IMAGE (frag_extend (frag_of o
                              IMAGE (atkin_lehner_bar k h N p))) x)
                    (IMAGE (frag_extend (frag_of o
                              IMAGE (laurent_coeffmap (k,k) sg))) x) IN
                  mg_ip_fin k h N p (v,m) n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let c = CONJUNCTS th in
    LABEL_TAC "inst" (el 6 c) THEN
    LABEL_TAC "set" (MATCH_MP MG_IP_SETTING
     (end_itlist CONJ [el 0 c; el 1 c; el 2 c; el 3 c; el 4 c; el 5 c]))) THEN
  USE_THEN "inst" (MP_TAC o MATCH_MP MG_IP_COVER_EXPLICIT) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ceq") (LABEL_TAC "six")) THEN
  REPEAT GEN_TAC THEN INTRO_TAC "fr xin xn" THEN
  (* the involution exchanges the charts; the Frobenius element keeps them *)
  USE_THEN "set" (fun st -> USE_THEN "six" (fun sx ->
    let c = CONJUNCTS sx in
    X_CHOOSE_THEN `pe:num->num`
     (CONJUNCTS_THEN2 (LABEL_TAC "aw") (LABEL_TAC "pw"))
     (MATCH_MP
       (INST_TYPE [`:A->bool`,`:A`; `:A`,`:B`] X0NQ_SWAP_AUTOMORPHISM)
       (end_itlist CONJ
         (CONJUNCTS st @ [el 0 c; el 1 c; el 2 c; el 3 c; el 4 c; el 5 c])))))
  THEN
  USE_THEN "set" (fun st -> USE_THEN "six" (fun sx -> USE_THEN "fr" (fun fr ->
    let c = CONJUNCTS sx in
    let ev = `e:num` in
    let th1 = SPEC ev (el 5 c) in
    let ad1 = GEN ev (DISCH (lhand(concl th1)) (CONJUNCT1(UNDISCH th1))) in
    X_CHOOSE_THEN `pe':num->num`
     (CONJUNCTS_THEN2 (LABEL_TAC "as") (LABEL_TAC "ps"))
     (MATCH_MP (INST_TYPE [`:A->bool`,`:A`; `:A`,`:B`; `:A->bool`,`:C`]
                 X0NQ_FROBENIUS_AUTOMORPHISM)
       (end_itlist CONJ (CONJUNCTS st @
         [el 0 c; el 1 c; el 2 c; el 3 c; el 4 c; ad1; fr]))))))
  THEN
  (* the finite part for the charts of the chosen instance *)
  USE_THEN "ceq" (fun th -> REWRITE_TAC[MATCH_MP MG_IP_PARTS th]) THEN
  REWRITE_TAC[jzero] THEN
  USE_THEN "six" (fun sx -> USE_THEN "aw" (fun a -> USE_THEN "as" (fun b ->
   USE_THEN "pw" (fun pw -> USE_THEN "ps" (fun ps ->
    USE_THEN "xin" (fun xi -> USE_THEN "xn" (fun xn ->
     let ev = `e:num` in
     let t1 = UNDISCH(SPEC ev pw) and t2 = UNDISCH(SPEC ev ps) in
     let pq = GEN ev (DISCH (lhand(concl(SPEC ev pw)))
                (TRANS t2 (SYM t1))) in
     ACCEPT_TAC(MATCH_MP CURVE_COVER_SWAP_AUTOMORPHISM_FIN
      (end_itlist CONJ
        [el 4 (CONJUNCTS sx); a; b; pq;
         REWRITE_RULE[jzero] xi; REWRITE_RULE[jzero] xn]))))))))));;

(* ------------------------------------------------------------------------- *)
(* p odd: at every place over p.                                             *)
(* ------------------------------------------------------------------------- *)

let MG_IP_P4_SWAP = prove
 (`!(k:A ring) (h:real->A) (N:num) (p:num) v m n sg x.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
    is_frobenius_at (rational_field,k) h (v,m) p sg /\
    x IN group_carrier(jzero k h (N * p)) /\
    group_pow (jzero k h (N * p)) x n = group_id(jzero k h (N * p))
    ==> group_mul (jzero k h (N * p))
          (IMAGE (frag_extend (frag_of o
                    IMAGE (atkin_lehner_bar k h N p))) x)
          (IMAGE (frag_extend (frag_of o
                    IMAGE (laurent_coeffmap (k,k) sg))) x) IN
        mg_ip_fin k h N p (v,m) n`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac al nz pp p2 pn vl fr xin xn" THEN
  USE_THEN "ac" (fun ac -> USE_THEN "al" (fun al -> USE_THEN "nz" (fun nz ->
   USE_THEN "pp" (fun pp -> USE_THEN "p2" (fun p2 -> USE_THEN "pn" (fun pn ->
    USE_THEN "vl" (fun vl -> USE_THEN "fr" (fun fr -> USE_THEN "xin" (fun xi ->
     USE_THEN "xn" (fun xn ->
      let inst = MATCH_MP MG_IP_INSTANCE_EXISTS
                  (end_itlist CONJ [ac; al; nz; pp; p2; pn; vl]) in
      ACCEPT_TAC(MATCH_MP
       (MATCH_MP MG_IP_P4_SWAP_OF_INSTANCE
         (end_itlist CONJ [ac; al; nz; pp; pn; vl; inst]))
       (end_itlist CONJ [fr; xi; xn])))))))))))));;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ip_dual_swap_saved_interface;;
type_invention_error := mg_ip_dual_swap_saved_tie;;
