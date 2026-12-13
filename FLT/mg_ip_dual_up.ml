(* ========================================================================= *)
(* THE PRIME p THAT DIVIDES THE LEVEL ONCE: THE HECKE OPERATOR AT p ON THE   *)
(* TORIC PART OF THE TORSION OF J_0(N p).                                    *)
(*                                                                           *)
(* Let k be an algebraically closed field that is algebraic over the         *)
(* rational field through h, N a nonzero number, p an odd prime that does    *)
(* not divide N and (v,m) a place of k over p; w = atkin_lehner_bar k h N p  *)
(* is the Atkin-Lehner involution at p, U = hecke_module_bar k h (N * p)     *)
(* (hecke_gen p) the Hecke operator at p, fin n = mg_ip_fin k h N p (v,m) n  *)
(* and toric n = mg_ip_toric k h N p (v,m) n the finite and the toric part   *)
(* of the classes of jzero k h (N * p) killed by n (FLT/mg_ip_defs.ml).      *)
(*  - MG_IP_FIN_ATKIN_LEHNER, MG_IP_TORIC_ATKIN_LEHNER: w maps fin n and     *)
(*    toric n into themselves (w exchanges the two charts of the covering,   *)
(*    CURVE_COVER_SWAP_KEEPS_GOOD of FLT/mg_cover_swap_toric.ml, and         *)
(*    keeps the Weil pairing).                                               *)
(*  - MG_IP_P4_UPW: U = - w on toric n. For: U x + w x is the class of the   *)
(*    pull back along the second degeneracy map of the push forward of x     *)
(*    along the first (FLT/mg_jzero_atkin_lehner.ml), and that push          *)
(*    forward is the class 0 (MG_IP_TORIC_PUSHFORWARD of FLT/                *)
(*    mg_ip_dual_push.ml).                                                   *)
(*  - MG_IP_TORIC_FROBENIUS_SWAP: for a Frobenius element sg that raises the *)
(*    n-th roots of unity to the power c, sg u + c (w u) = 0 on toric n      *)
(*    (CURVE_WEIL_ORTHOGONAL_SWAP of FLT/mg_weil_orth.ml with                *)
(*    MG_IP_P4_SWAP of FLT/mg_ip_dual_swap.ml).                              *)
(*  - MG_IP_P4: for such sg and x in toric n: U (sg x) = c x = sg (U x), and *)
(*    U (U x) = x.                                                           *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_ip_dual_up_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ip_dual.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_dual_push.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_dual_swap.ml";;
type_invention_error := false;;
needs "FLT/mg_jzero_atkin_lehner.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_swap_toric.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_exists.ml";;
type_invention_error := true;;

let mg_ip_dual_up_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The first degeneracy map over the constants, and the generators of        *)
(* the Hecke algebra.                                                        *)
(* ------------------------------------------------------------------------- *)

let HECKE_ALPHA_BAR_O_CONST = prove
 (`!(k:A ring) N p. hecke_alpha_bar k N p o laurent_const k = laurent_const k`,
  REWRITE_TAC[FUN_EQ_THM; o_THM; hecke_alpha_bar]);;

let HECKE_GEN_IN_HECKE_ALG = prove
 (`!p. prime p ==> hecke_gen p IN ring_carrier hecke_alg`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Atkin-Lehner involution maps the finite part into itself: where an    *)
(* instance exists, and for p odd.                                           *)
(* ------------------------------------------------------------------------- *)

let MG_IP_FIN_ATKIN_LEHNER_OF_INSTANCE = prove
 (`!(k:A ring) (h:real->A) N p v m.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
        ~(p divides N) /\ valuation_lies_over k (v,m) p /\
        (?c d. mg_ip_instance k h N p (v,m) c d)
        ==> !n x. x IN mg_ip_fin k h N p (v,m) n
                  ==> IMAGE (frag_extend (frag_of o
                               IMAGE (atkin_lehner_bar k h N p))) x IN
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
  USE_THEN "set" (fun st -> USE_THEN "six" (fun sx ->
    let c = CONJUNCTS sx in
    X_CHOOSE_THEN `pe:num->num`
     (CONJUNCTS_THEN2 (LABEL_TAC "aw") (K ALL_TAC))
     (MATCH_MP
       (INST_TYPE [`:A->bool`,`:A`; `:A`,`:B`] X0NQ_SWAP_AUTOMORPHISM)
       (end_itlist CONJ
         (CONJUNCTS st @ [el 0 c; el 1 c; el 2 c; el 3 c; el 4 c; el 5 c])))))
  THEN
  USE_THEN "ceq" (fun th -> REWRITE_TAC[MATCH_MP MG_IP_PARTS th]) THEN
  REWRITE_TAC[IN_CURVE_COVER_FIN] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xc")
   (CONJUNCTS_THEN2 (LABEL_TAC "xt") (LABEL_TAC "xg"))) THEN
  USE_THEN "six" (fun sx -> USE_THEN "aw" (fun aw ->
   USE_THEN "xc" (fun xc -> USE_THEN "xt" (fun xt -> USE_THEN "xg" (fun xg ->
    let cov = el 4 (CONJUNCTS sx) in
    let fe = el 0 (CONJUNCTS(MATCH_MP
               CURVE_TWO_COMPONENT_COVERING_BASE cov))
    and c = CONJUNCTS(MATCH_MP CURVE_COVER_AUTOMORPHISM_PAIR aw) in
    let sl = [fe; el 0 c; el 1 c; el 2 c] in
    let hm = MATCH_MP CURVE_PIC0_IMAGE_HOMOMORPHISM (end_itlist CONJ sl) in
    let car = MATCH_MP (REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
               (CONJUNCT1(GEN_REWRITE_RULE I [group_homomorphism] hm))) xc
    and tor = MATCH_MP CURVE_PIC0_TORSION_IMAGE
               (end_itlist CONJ (sl @ [xc; xt]))
    and good = MATCH_MP (MATCH_MP CURVE_COVER_SWAP_KEEPS_GOOD (CONJ cov aw))
                xg in
    ACCEPT_TAC(CONJ car (CONJ tor good))))))));;

let MG_IP_FIN_ATKIN_LEHNER = prove
 (`!(k:A ring) (h:real->A) N p v m n x.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
        ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
        x IN mg_ip_fin k h N p (v,m) n
        ==> IMAGE (frag_extend (frag_of o
                     IMAGE (atkin_lehner_bar k h N p))) x IN
            mg_ip_fin k h N p (v,m) n`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac al nz pp p2 pn vl xf" THEN
  W(fun (asl,w) ->
    let lab s = snd(find (fun (l,_) -> l = s) asl) in
    let ac = lab "ac" and al = lab "al" and nz = lab "nz" and pp = lab "pp"
    and p2 = lab "p2" and pn = lab "pn" and vl = lab "vl" in
    let inst = MATCH_MP MG_IP_INSTANCE_EXISTS
                (end_itlist CONJ [ac; al; nz; pp; p2; pn; vl]) in
    ACCEPT_TAC(MATCH_MP (MATCH_MP MG_IP_FIN_ATKIN_LEHNER_OF_INSTANCE
      (end_itlist CONJ [ac; al; nz; pp; pn; vl; inst])) (lab "xf"))));;

(* ------------------------------------------------------------------------- *)
(* U = - w on the toric part.                                                *)
(* ------------------------------------------------------------------------- *)

let mg_ip3b_mult_nz = prove
 (`!N p. ~(N = 0) /\ ~(p = 0) ==> ~(N * p = 0)`,
  REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM]);;

let MG_IP_P4_UPW = prove
 (`!(k:A ring) (h:real->A) (N:num) (p:num) v m n u.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
    u IN mg_ip_toric k h N p (v,m) n
    ==> hecke_module_bar k h (N * p) (hecke_gen p) u =
        group_inv (jzero k h (N * p))
          (IMAGE (frag_extend (frag_of o
                    IMAGE (atkin_lehner_bar k h N p))) u)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac al nz pp p2 pn vl ut" THEN
  REWRITE_TAC[jzero] THEN
  W(fun (asl,w) ->
    let lab s = snd(find (fun (l,_) -> l = s) asl) in
    let ac = lab "ac" and al = lab "al" and nz = lab "nz" and pp = lab "pp"
    and p2 = lab "p2" and pn = lab "pn" and vl = lab "vl"
    and ut = lab "ut" in
    let fk = MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD ac
    and hh = MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM
              (MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION al)
    and pz = MATCH_MP PRIME_IMP_NZ pp
    and knp = [`k:A ring`; `N:num`; `p:num`]
    and lv = [`k:A ring`; `modular_function_field_bar (k:A ring) h N`;
              `modular_function_field_bar (k:A ring) h (N * p)`;
              `laurent_const (k:A ring)`]
    and al_tm = `hecke_alpha_bar (k:A ring) N p`
    and be_tm = `hecke_beta_bar (k:A ring) N p` in
    (* u is a class of the level N p; the fields of the two levels *)
    let uj = el 0 (CONJUNCTS(MATCH_MP MG_IP_FIN_SUBSET_TORSION
              (MATCH_MP (REWRITE_RULE[SUBSET] MG_IP_TORIC_SUBSET_FIN) ut))) in
    let uc = REWRITE_RULE[jzero] uj
    and npz = MATCH_MP mg_ip3b_mult_nz (CONJ nz pz) in
    let feN = el 3 (CONJUNCTS(MATCH_MP MODULAR_FUNCTION_FIELD_BAR_CURVE_FACTS
               (CONJ ac (CONJ al nz))))
    and feP = el 3 (CONJUNCTS(MATCH_MP MODULAR_FUNCTION_FIELD_BAR_CURVE_FACTS
               (CONJ ac (CONJ al npz)))) in
    let flP = CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [field_extension] feP))
    and hi = CONJUNCTS(GEN_REWRITE_RULE I [hecke_inputs_along]
              (MATCH_MP HECKE_INPUTS_ALONG_OF_PRIME
                (end_itlist CONJ [fk; hh; nz; pp])))
    and alc = ISPECL knp HECKE_ALPHA_BAR_O_CONST in
    (* the chosen divisor of u; its push forward along the first map is a *)
    (* divisor of degree 0 with the class 0                               *)
    let rep = CONJUNCTS(MATCH_MP CURVE_PIC0_REPRESENTATIVE (CONJ flP uc)) in
    let pfa = end_itlist CONJ [feN; el 2 hi; el 0 rep] in
    let pfd = MATCH_MP (REWRITE_RULE[alc]
               (ISPECL (lv @ [al_tm]) CURVE_DIVISOR_PUSHFORWARD_DIVISOR)) pfa
    and pfg = MATCH_MP (REWRITE_RULE[alc]
               (ISPECL (lv @ [al_tm]) CURVE_DIVISOR_DEGREE_PUSHFORWARD)) pfa
    and push = REWRITE_RULE[jzero] (CONJUNCT1(MATCH_MP MG_IP_TORIC_PUSHFORWARD
                (end_itlist CONJ [ac; al; nz; pp; p2; pn; vl; ut]))) in
    (* so the class of its pull back along the second map is 0 *)
    let triv = MATCH_MP
     (ISPECL (lv @ [be_tm; `laurent_const (k:A ring)`])
        CURVE_PIC0_PULLBACK_TRIVIAL)
     (end_itlist CONJ
       [feN; el 1 hi; MATCH_MP (ISPECL knp HECKE_BETA_BAR_CONST) (CONJ fk pz);
        el 5 hi; pfd; TRANS pfg (el 1 rep); push]) in
    (* U u + w u is that class *)
    let xw = REWRITE_RULE[jzero] (MATCH_MP
     (INST_TYPE [`:A`,`:B`] HECKE_MODULE_BAR_SELF_ADD_ATKIN_LEHNER_SMUL)
     (end_itlist CONJ [fk; ac; al; nz; pp; pn; uj])) in
    (* U u and w u are classes of the level N p *)
    let md = ISPECL [`h:real->A`; `N * p`]
              (MATCH_MP MODULE_HECKE_MODULE_BAR fk) in
    let uU = REWRITE_RULE[jzero] (MATCH_MP (MATCH_MP MODULE_SMUL md)
              (CONJ (MATCH_MP HECKE_GEN_IN_HECKE_ALG pp) uj))
    and ga = CONJUNCTS(ISPECL [`N:num`; `p:num`]
              (MATCH_MP X0NQ_ATKIN_LEHNER_BAR_AUTOMORPHISM (CONJ fk hh))) in
    let hmw = MATCH_MP (REWRITE_RULE[I_THM; RING_AUTOMORPHISM_I]
     (ISPECL [`k:A ring`; `modular_function_field_bar (k:A ring) h (N * p)`;
              `laurent_const (k:A ring)`; `atkin_lehner_bar (k:A ring) h N p`;
              `I:A->A`] CURVE_PIC0_IMAGE_HOMOMORPHISM))
     (end_itlist CONJ [feP; el 0 ga; el 1 ga]) in
    let wU = MATCH_MP (REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
              (CONJUNCT1(GEN_REWRITE_RULE I [group_homomorphism] hmw))) uc in
    ACCEPT_TAC(SYM(MATCH_MP GROUP_RINV_UNIQUE
     (CONJ uU (CONJ wU (TRANS xw triv)))))));;

(* ------------------------------------------------------------------------- *)
(* The Atkin-Lehner involution maps the toric part into itself: it maps the  *)
(* finite part into itself and keeps the Weil pairing.                       *)
(* ------------------------------------------------------------------------- *)

let mg_ip3b_decomp_galois = prove
 (`!(k:A ring) (l:B ring) h m sg.
        sg IN group_carrier(decomposition_group (k,l) h m)
        ==> sg IN group_carrier(galois_group (k,l) h)`,
  REWRITE_TAC[decomposition_group] THEN
  MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

(* For the labels ac al nz pp p2 pn vl and a class xf of the finite part:    *)
(* the facts on the curve of the level N p, on the involution, and on the    *)
(* finite part, that the theorems on orthogonal complements ask for.         *)

let mg_ip3b_up_facts lab xf =
  let ac = lab "ac" and al = lab "al" and nz = lab "nz" and pp = lab "pp"
  and p2 = lab "p2" and pn = lab "pn" and vl = lab "vl" in
  let fk = MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD ac
  and hh = MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM
            (MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION al) in
  let npz = MATCH_MP mg_ip3b_mult_nz (CONJ nz (MATCH_MP PRIME_IMP_NZ pp)) in
  let cP = CONJUNCTS(MATCH_MP MODULAR_FUNCTION_FIELD_BAR_CURVE_FACTS
            (CONJ ac (CONJ al npz)))
  and ga = CONJUNCTS(ISPECL [`N:num`; `p:num`]
            (MATCH_MP X0NQ_ATKIN_LEHNER_BAR_AUTOMORPHISM (CONJ fk hh)))
  and base = [ac; al; nz; pp; p2; pn; vl] in
  let af = ASSUME `a IN mg_ip_fin (k:A ring) (h:real->A) N p (v,m) n` in
  let at = REWRITE_RULE[jzero] (MATCH_MP MG_IP_FIN_SUBSET_TORSION af)
  and aw = MATCH_MP MG_IP_FIN_ATKIN_LEHNER (end_itlist CONJ (base @ [af])) in
  let fstab = GEN (lhand(concl af)) (DISCH (concl af)
               (CONJ (CONJUNCT1 at) (CONJ (CONJUNCT2 at) aw)))
  and xt = REWRITE_RULE[jzero] (MATCH_MP MG_IP_FIN_SUBSET_TORSION xf) in
  fk,hh,base,[ac; el 2 cP; el 3 cP; el 4 cP; el 5 cP],ga,fstab,xt;;

let MG_IP_TORIC_ATKIN_LEHNER = prove
 (`!(k:A ring) (h:real->A) N p v m n x.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
        ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
        x IN mg_ip_toric k h N p (v,m) n
        ==> IMAGE (frag_extend (frag_of o
                     IMAGE (atkin_lehner_bar k h N p))) x IN
            mg_ip_toric k h N p (v,m) n`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac al nz pp p2 pn vl xt" THEN
  USE_THEN "xt" (MP_TAC o GEN_REWRITE_RULE I [MG_IP_TORIC_EXPAND]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xf") (CONJUNCTS_THEN2
    (LABEL_TAC "n0") (X_CHOOSE_THEN mg_ip3_e
      (CONJUNCTS_THEN2 (LABEL_TAC "pe") (LABEL_TAC "xo"))))) THEN
  W(fun (asl,w) ->
    let lab s = snd(find (fun (l,_) -> l = s) asl) in
    let xf = lab "xf" and n0 = lab "n0" and pe = lab "pe" in
    let fk,hh,base,cv,ga,fstab,xt = mg_ip3b_up_facts lab xf in
    let tp = MATCH_MP MG_IP_TORIC_PAIRING (end_itlist CONJ [el 2 cv; n0; pe])
    and wf = MATCH_MP MG_IP_FIN_ATKIN_LEHNER (end_itlist CONJ (base @ [xf]))
    and orth = MATCH_MP (REWRITE_RULE[I_THM; RING_AUTOMORPHISM_I]
     (ISPECL [`k:A ring`; `modular_function_field_bar (k:A ring) h (N * p)`;
              `laurent_const (k:A ring)`; `n:num`; mg_ip3_e;
              rand(concl xf); `atkin_lehner_bar (k:A ring) h N p`;
              `I:A->A`; lhand(concl xf)] CURVE_WEIL_ORTHOGONAL_IMAGE))
     (end_itlist CONJ (cv @ [n0; pe; el 0 ga; el 1 ga; fstab;
                             CONJUNCT1 xt; CONJUNCT2 xt; lab "xo"])) in
    GEN_REWRITE_TAC I [tp] THEN ACCEPT_TAC(CONJ wf orth)));;

(* ------------------------------------------------------------------------- *)
(* On the toric part a Frobenius element sg that raises the n-th roots of    *)
(* unity to the power c satisfies sg u + c (w u) = 0.                        *)
(* ------------------------------------------------------------------------- *)

let MG_IP_TORIC_FROBENIUS_SWAP = prove
 (`!(k:A ring) (h:real->A) N p v m n sg (c:num) u.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
        ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
        is_frobenius_at (rational_field,k) h (v,m) p sg /\
        (!z. z IN ring_carrier k /\ ring_pow k z n = ring_1 k
             ==> sg z = ring_pow k z c) /\
        u IN mg_ip_toric k h N p (v,m) n
        ==> group_mul (jzero k h (N * p))
              (IMAGE (frag_extend (frag_of o
                        IMAGE (laurent_coeffmap (k,k) sg))) u)
              (group_pow (jzero k h (N * p))
                (IMAGE (frag_extend (frag_of o
                          IMAGE (atkin_lehner_bar k h N p))) u) c) =
            group_id(jzero k h (N * p))`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac al nz pp p2 pn vl fr tc ut" THEN
  USE_THEN "ut" (MP_TAC o GEN_REWRITE_RULE I [MG_IP_TORIC_EXPAND]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uf") (CONJUNCTS_THEN2
    (LABEL_TAC "n0") (X_CHOOSE_THEN mg_ip3_e
      (CONJUNCTS_THEN2 (LABEL_TAC "pe") (LABEL_TAC "uo"))))) THEN
  REWRITE_TAC[jzero] THEN
  W(fun (asl,w) ->
    let lab s = snd(find (fun (l,_) -> l = s) asl) in
    let uf = lab "uf" and n0 = lab "n0" and pe = lab "pe"
    and fr = lab "fr" in
    let fk,hh,base,cv,ga,fstab,ut = mg_ip3b_up_facts lab uf in
    (* the Frobenius element acts semilinearly *)
    let sgal = MATCH_MP mg_ip3b_decomp_galois
                (CONJUNCT1(GEN_REWRITE_RULE I [is_frobenius_at] fr)) in
    let gs = CONJUNCTS(ISPECL [`N * p`]
              (MATCH_MP MODULAR_FUNCTION_FIELD_BAR_GALOIS_SEMILINEAR
                (end_itlist CONJ [fk; hh; sgal]))) in
    (* w x + sg x lies in the finite part for every class x killed by n *)
    let xa = ASSUME
     `x IN group_carrier(jzero (k:A ring) (h:real->A) (N * p))`
    and xb = ASSUME
     `group_pow (jzero (k:A ring) (h:real->A) (N * p)) x n =
      group_id(jzero k h (N * p))` in
    let swap = REWRITE_RULE[jzero] (GEN (lhand(concl xa))
     (REWRITE_RULE[IMP_IMP] (DISCH (concl xa) (DISCH (concl xb)
       (MATCH_MP MG_IP_P4_SWAP (end_itlist CONJ (base @ [fr; xa; xb]))))))) in
    ACCEPT_TAC(MATCH_MP
     (ISPECL [`k:A ring`; `modular_function_field_bar (k:A ring) h (N * p)`;
              `laurent_const (k:A ring)`; `n:num`; mg_ip3_e;
              rand(concl uf); `atkin_lehner_bar (k:A ring) h N p`;
              `laurent_coeffmap (k:A ring,k) sg`; `sg:A->A`; `c:num`;
              lhand(concl uf)] CURVE_WEIL_ORTHOGONAL_SWAP)
     (end_itlist CONJ (cv @
       [n0; pe; el 0 ga; el 1 ga; el 0 gs; el 1 gs; el 2 gs; lab "tc";
        fstab; swap; CONJUNCT1 ut; CONJUNCT2 ut; lab "uo"])))));;

(* ------------------------------------------------------------------------- *)
(* The Hecke operator at p and a Frobenius element on the toric part.        *)
(* ------------------------------------------------------------------------- *)

(* For the labels ac al nz pp p2 pn vl: the rules of the calculation in the  *)
(* group of classes of the level N p (written with curve_pic0): the carrier  *)
(* of a class of the toric part, U = - w on it, w as a homomorphism and as   *)
(* an involution, w on the toric part.                                       *)

let mg_ip3b_p4_rules lab =
  let ac = lab "ac" and al = lab "al" and nz = lab "nz" and pp = lab "pp"
  and p2 = lab "p2" and pn = lab "pn" and vl = lab "vl" in
  let base = [ac; al; nz; pp; p2; pn; vl] in
  let fk = MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD ac
  and hh = MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM
            (MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION al) in
  let npz = MATCH_MP mg_ip3b_mult_nz (CONJ nz (MATCH_MP PRIME_IMP_NZ pp)) in
  let feP = el 3 (CONJUNCTS(MATCH_MP MODULAR_FUNCTION_FIELD_BAR_CURVE_FACTS
             (CONJ ac (CONJ al npz))))
  and ga = CONJUNCTS(ISPECL [`N:num`; `p:num`]
            (MATCH_MP X0NQ_ATKIN_LEHNER_BAR_AUTOMORPHISM (CONJ fk hh)))
  and w_tm = `atkin_lehner_bar (k:A ring) h N p`
  and unj = REWRITE_RULE[jzero] in
  let hmw = MATCH_MP (REWRITE_RULE[I_THM; RING_AUTOMORPHISM_I]
   (ISPECL [`k:A ring`; `modular_function_field_bar (k:A ring) h (N * p)`;
            `laurent_const (k:A ring)`; w_tm; `I:A->A`]
      CURVE_PIC0_IMAGE_HOMOMORPHISM))
   (end_itlist CONJ [feP; el 0 ga; el 1 ga])
  and invo = MATCH_MP (ISPEC w_tm CURVE_PIC0_IMAGE_INVOLUTION)
              (MATCH_MP X0NQ_ATKIN_LEHNER_BAR_INVOLUTION
                (end_itlist CONJ [fk; hh; nz; pp; pn])) in
  let car_of hm = MATCH_MP (REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
                   (CONJUNCT1(GEN_REWRITE_RULE I [group_homomorphism] hm)))
  and inv_of hm = MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_INV hm)
  and pow_of hm yc cn = MP (SPECL [lhand(concl yc); cn]
                         (MATCH_MP GROUP_HOMOMORPHISM_POW hm)) yc in
  let car_toric yt = CONJUNCT1(unj(MATCH_MP MG_IP_FIN_SUBSET_TORSION
                      (MATCH_MP (REWRITE_RULE[SUBSET] MG_IP_TORIC_SUBSET_FIN)
                         yt)))
  and upw yt = unj(MATCH_MP MG_IP_P4_UPW (end_itlist CONJ (base @ [yt])))
  and w_toric yt = MATCH_MP MG_IP_TORIC_ATKIN_LEHNER
                    (end_itlist CONJ (base @ [yt]))
  and rhs_subs th1 th = CONV_RULE(RAND_CONV(SUBS_CONV [th1])) th in
  base,fk,hh,feP,hmw,invo,car_of,inv_of,pow_of,car_toric,upw,w_toric,
  rhs_subs,unj;;

let MG_IP_P4 = prove
 (`!(k:A ring) (h:real->A) (N:num) (p:num) v m.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p
    ==> let jp = jzero k h (N * p)
        and tp = hecke_module_bar k h (N * p)
        and gal = \sg. IMAGE (frag_extend (frag_of o
                          IMAGE (laurent_coeffmap (k,k) sg)))
        and toric = mg_ip_toric k h N p (v,m) in
        (!n sg (c:num) x.
            is_frobenius_at (rational_field,k) h (v,m) p sg /\
            (!z. z IN ring_carrier k /\ ring_pow k z n = ring_1 k
                 ==> sg z = ring_pow k z c) /\
            x IN toric n
            ==> tp (hecke_gen p) (gal sg x) = group_pow jp x c /\
                gal sg (tp (hecke_gen p) x) = group_pow jp x c) /\
        (!n x. x IN toric n
               ==> tp (hecke_gen p) (tp (hecke_gen p) x) = x)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac al nz pp p2 pn vl" THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[jzero] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [INTRO_TAC "fr tc xt" THEN
    W(fun (asl,w) ->
      let lab s = snd(find (fun (l,_) -> l = s) asl) in
      let base,fk,hh,feP,hmw,invo,car_of,inv_of,pow_of,car_toric,upw,
          w_toric,rhs_subs,unj = mg_ip3b_p4_rules lab in
      let fr = lab "fr" and tc = lab "tc" and xt = lab "xt"
      and cn = `c:num` in
      let sdec = CONJUNCT1(GEN_REWRITE_RULE I [is_frobenius_at] fr) in
      let gs = CONJUNCTS(ISPECL [`N * p`]
                (MATCH_MP MODULAR_FUNCTION_FIELD_BAR_GALOIS_SEMILINEAR
                  (end_itlist CONJ
                    [fk; hh; MATCH_MP mg_ip3b_decomp_galois sdec]))) in
      let hms = MATCH_MP CURVE_PIC0_IMAGE_HOMOMORPHISM
                 (end_itlist CONJ [feP; el 0 gs; el 1 gs; el 2 gs])
      and frob yt = unj(MATCH_MP MG_IP_TORIC_FROBENIUS_SWAP
                     (end_itlist CONJ (base @ [fr; tc; yt]))) in
      (* the classes x, w x, sg x, c x, c (w x), sg (w x) *)
      let xc = car_toric xt and wxt = w_toric xt in
      let wxc = car_toric wxt and sxc = car_of hms xc
      and sxt = MATCH_MP MG_IP_TORIC_DECOMPOSITION
                 (end_itlist CONJ (base @ [sdec; xt])) in
      let pxc = SPEC cn (MATCH_MP GROUP_POW xc)
      and pwc = SPEC cn (MATCH_MP GROUP_POW wxc)
      and swc = car_of hms wxc
      and ww = ISPEC (lhand(concl xc)) invo in
      let ii = MATCH_MP GROUP_INV_INV pxc in
      (* U (sg x) = c x *)
      let a2 = SYM(MATCH_MP GROUP_RINV_UNIQUE
                (CONJ sxc (CONJ pwc (frob xt)))) in
      let ca = rhs_subs ii (rhs_subs ww (rhs_subs (pow_of hmw wxc cn)
                (rhs_subs (inv_of hmw pwc) (rhs_subs a2 (upw sxt))))) in
      (* sg (U x) = c x *)
      let b3 = SYM(MATCH_MP GROUP_RINV_UNIQUE
                (CONJ swc (CONJ pxc (SUBS [ww] (frob wxt))))) in
      let cb = rhs_subs ii (rhs_subs b3
                (TRANS (AP_TERM (rator(lhand(concl sxc))) (upw xt))
                       (inv_of hms wxc))) in
      ACCEPT_TAC(CONJ ca cb));
    INTRO_TAC "xt" THEN
    W(fun (asl,w) ->
      let lab s = snd(find (fun (l,_) -> l = s) asl) in
      let base,fk,hh,feP,hmw,invo,car_of,inv_of,pow_of,car_toric,upw,
          w_toric,rhs_subs,unj = mg_ip3b_p4_rules lab in
      let xt = lab "xt" in
      let xc = car_toric xt and wxt = w_toric xt in
      let wxc = car_toric wxt
      and n0 = CONJUNCT1(CONJUNCT2
                (GEN_REWRITE_RULE I [MG_IP_TORIC_EXPAND] xt)) in
      let sub = MATCH_MP MG_IP_TORIC_SUBGROUP
                 (end_itlist CONJ (base @ [n0])) in
      (* U x = - w x lies in the toric part; U (U x) = w (w x) = x *)
      let e1 = upw xt
      and e2 = upw (MATCH_MP IN_SUBGROUP_INV (CONJ sub wxt)) in
      ACCEPT_TAC(rhs_subs (MATCH_MP GROUP_INV_INV xc)
       (rhs_subs (ISPEC (lhand(concl xc)) invo)
         (rhs_subs (inv_of hmw wxc)
           (TRANS (AP_TERM (rator(lhand(concl e1))) e1) e2)))))]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ip_dual_up_saved_interface;;
type_invention_error := mg_ip_dual_up_saved_tie;;
