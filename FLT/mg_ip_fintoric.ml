(* ========================================================================= *)
(* THE PRIME p THAT DIVIDES THE LEVEL ONCE, AT THE LEVEL 2 p: THE FINITE     *)
(* PART OF THE p-TORSION OF J_0(2 p) LIES IN THE TORIC PART.                 *)
(*                                                                           *)
(* Setting: k an algebraically closed field that is algebraic over the       *)
(* rational field through h, p an odd prime, (v,m) a place of k over p. The  *)
(* function field of X_0(M) over k is modular_function_field_bar k h M, and  *)
(* an automorphism sg of k acts on it through the coefficients of the        *)
(* Laurent series (laurent_coeffmap (k,k) sg).                               *)
(*                                                                           *)
(*  MG_IP_COVERING_FIN_SUBSET_TORIC                                          *)
(*     for a covering with two components of X_0(M) at v whose residue curve *)
(*     has genus 0, with a coordinate datum such that every element of the   *)
(*     decomposition group at m fixes each coordinate function and maps the  *)
(*     fibres of the datum into themselves: the good classes killed by p     *)
(*     are orthogonal to each other under every divisorial Weil pairing of   *)
(*     level p, so the finite part of level p lies in the toric part         *)
(*     (CURVE_COVER_GP_FIN_SUBSET_TORIC of FLT/mg_cover_gp_toric.ml for      *)
(*     the maps of the Laurent series on their coefficients);                *)
(*  MG_IP_FIN_SUBSET_TORIC_OF_INSTANCE                                       *)
(*     the same for the chosen instance of FLT/mg_ip_defs.ml at the          *)
(*     level 2 p, if an instance exists at the place (its clause at N = 2    *)
(*     holds the datum; X_0(2) over the residue field has genus 0);          *)
(*  MG_IP_P10                                                                *)
(*     every place has an instance (MG_IP_INSTANCE_EXISTS, FLT/              *)
(*     mg_ip_exists.ml), so at every place over an odd prime p the finite    *)
(*     part of level p of J_0(2 p) lies in the toric part.                   *)
(*                                                                           *)
(* The needs lines: FLT/mg_ip_gp.ml (the instance and, through its           *)
(* needs lines, the existence of the instances; the genus of X_0(2)          *)
(* over the residue field), FLT/mg_cover_gp_toric.ml and FLT/                *)
(* mg_ip_dual_base.ml (the curve facts of the function field, the Galois     *)
(* action, the pairing). Two lines stand for the order only (FLT/            *)
(* mg_x0inst_base.ml, FLT/curvetaterank.ml), and the numeral priorities      *)
(* are set before the second of them, so that every file is read under the   *)
(* priorities of a fresh load of the line that brings it. The file pins the  *)
(* numeral priorities after its needs lines and restores the interface and   *)
(* the type invention flag at its end.                                       *)
(* ========================================================================= *)

let mg_ip_fintoric_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ip_gp.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_gp_toric.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_base.ml";;
prioritize_real();;
type_invention_error := false;;
needs "FLT/curvetaterank.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_dual_base.ml";;
type_invention_error := mg_ip_fintoric_saved_tie;;

let mg_ip_fintoric_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. FOR GIVEN CHARTS OF THE CURVE OF LEVEL M.                              *)
(* ========================================================================= *)

let MG_IP_COVERING_FIN_SUBSET_TORIC = prove
 (`!(k:A ring) (h:real->A) M p v m abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 mm adom t1 t2 qe wd xs xt t ys ts.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0) /\
     prime p /\ ~(p = 2) /\ valuation_lies_over k (v,m) p /\
     curve_two_component_covering
       (k,modular_function_field_bar k h M) (laurent_const k)
       (v,abv,pv) (fb,s) (w1,r1) (dom1,nodes1,pm1) (w2,r2)
       (dom2,nodes2,pm2) mm (adom,t1,t2,qe,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates
       (k,modular_function_field_bar k h M) (laurent_const k) v
       (fb,s) (w1,r1) (dom1,nodes1,pm1) mm (t,ys,ts) /\
     (!sg j. sg IN group_carrier
                    (decomposition_group (rational_field,k) h m) /\
             j < t
             ==> laurent_coeffmap (k,k) sg (ts j) = ts j /\
                 (!P. P IN dom1 /\ pm1 P = ys j
                      ==> IMAGE (laurent_coeffmap (k,k) sg) P IN dom1 /\
                          pm1 (IMAGE (laurent_coeffmap (k,k) sg) P) =
                          ys j))
     ==> curve_cover_fin
           (k,modular_function_field_bar k h M) (laurent_const k) v (fb,s)
           (dom1,pm1) (dom2,pm2) p SUBSET
         curve_cover_toric
           (k,modular_function_field_bar k h M) (laurent_const k) v (fb,s)
           (dom1,pm1) (dom2,pm2) p`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac alg m0 pp p2 vlo cov g0 dat cb" THEN
  MG_GP_USE_TAC ["ac"; "alg"; "m0"; "pp"] (function
      [ac; alg; m0; pp] ->
        let qs = CONJUNCTS(MATCH_MP QBAR_RATIONAL_SETTING (CONJ ac alg))
        and cf = CONJUNCTS(MATCH_MP MODULAR_FUNCTION_FIELD_BAR_CURVE_FACTS
                   (CONJ ac (CONJ alg m0))) in
        LABEL_TAC "qb" (el 0 qs) THEN LABEL_TAC "geq" (el 1 qs) THEN
        LABEL_TAC "deq" (el 2 qs) THEN
        LABEL_TAC "fk" (el 0 cf) THEN LABEL_TAC "hq" (el 1 cf) THEN
        LABEL_TAC "pe" (MATCH_MP MODULAR_FUNCTION_FIELD_BAR_WEIL_PAIRING_EXISTS
          (CONJ ac (CONJ alg (CONJ m0 (MATCH_MP PRIME_IMP_NZ pp)))))
    | _ -> NO_TAC) THEN
  USE_THEN "qb" (fun a -> USE_THEN "pp" (fun b -> USE_THEN "vlo" (fun c ->
    let ths = CONJUNCTS(MATCH_MP LOCAL_PLACE_GROUPS (CONJ a (CONJ b c))) in
    LABEL_TAC "dgal" (el 0 ths) THEN LABEL_TAC "idec" (el 1 ths)))) THEN
  REMOVE_THEN "cb" (fun th -> USE_THEN "deq" (fun deq ->
    LABEL_TAC "cb" (REWRITE_RULE[deq] th))) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (inertia_group (subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> curve_cover_coordinate_automorphism
              (k,modular_function_field_bar k (h:real->A) M)
              (laurent_const k) (dom1,pm1) (t,ys:num->C->bool,ts)
              (laurent_coeffmap (k,k) g,g)`
  (LABEL_TAC "aut") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_THEN(LABEL_TAC "gI") THEN
    REWRITE_TAC[curve_cover_coordinate_automorphism] THEN
    MG_GP_USE_TAC ["gI"; "idec"; "dgal"; "geq"; "fk"; "hq"; "cb"] (function
        [gI; idec; dgal; geq; fk; hq; cb] ->
          let gD = CONJUNCT1(MATCH_MP idec gI) in
          let gQ = SUBS[SYM geq] (CONJUNCT1(MATCH_MP dgal gD)) in
          let sem = CONJUNCTS(SPEC `M:num`
                     (MATCH_MP MODULAR_FUNCTION_FIELD_BAR_GALOIS_SEMILINEAR
                       (CONJ fk (CONJ hq gQ)))) in
          REWRITE_TAC[el 0 sem; el 1 sem; el 2 sem] THEN
          X_GEN_TAC `j:num` THEN DISCH_THEN(fun jt ->
            ACCEPT_TAC(MATCH_MP cb (CONJ gD jt)))
      | _ -> NO_TAC);
    ALL_TAC] THEN
  MG_GP_USE_TAC ["qb"; "pp"; "p2"; "vlo"; "cov"; "g0"; "dat"; "aut"; "pe"]
   (fun l ->
      let lty = `:((1->num)->A)#((1->num)->A)->bool` in
      let lem = INST
       [`laurent_coeffmap (k:A ring,k)`,
        mk_var("gal",mk_fun_ty `:A->A` (mk_fun_ty lty lty))]
       (INST_TYPE [lty,`:B`] (SPEC_ALL CURVE_COVER_GP_FIN_SUBSET_TORIC)) in
      ACCEPT_TAC(MATCH_MP lem (end_itlist CONJ l))));;

(* ========================================================================= *)
(* 2. FOR THE CHOSEN INSTANCE AT THE LEVEL 2 p.                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* If the curve X_0(2 p) has an instance of its covering at the place (v,m)  *)
(* (mg_ip_instance at N = 2, with its clause on the coordinate datum and on  *)
(* the decomposition group), the finite part of level p of the chosen        *)
(* instance lies in its toric part: X_0(2) over the residue field has genus  *)
(* 0 (X0_FUNCTION_FIELD_TWO_RESIDUE_GENUS_ZERO).                             *)
(* ------------------------------------------------------------------------- *)

let MG_IP_FIN_SUBSET_TORIC_OF_INSTANCE = prove
 (`!(k:A ring) (h:real->A) p v m.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     prime p /\ ~(p = 2) /\ valuation_lies_over k (v,m) p /\
     (?c d. mg_ip_instance k h 2 p (v,m) c d)
     ==> mg_ip_fin k h 2 p (v,m) p SUBSET mg_ip_toric k h 2 p (v,m) p`,
  let pick nm cs =
    find (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = nm
                    with Failure _ -> false) cs in
  let fold = snd(EQ_IMP_RULE(SPEC_ALL CURVE_COVER_COORDINATES_EXPLICIT)) in
  let lem = INST_TYPE
   [`:((1->num)->(A->bool))#((1->num)->(A->bool))->bool`,`:C`]
   MG_IP_COVERING_FIN_SUBSET_TORIC in
  REPEAT GEN_TAC THEN INTRO_TAC "ac alg pp p2 vlo inst" THEN
  USE_THEN "inst" (MP_TAC o MATCH_MP MG_IP_COVER_EXPAND) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ceq") MP_TAC) THEN
  REWRITE_TAC[mg_ip_instance; LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun bd ->
    let cs = CONJUNCTS bd in
    LABEL_TAC "cov" (pick "curve_two_component_covering" cs) THEN
    CHOOSE_THEN (CHOOSE_THEN (CHOOSE_THEN (fun th ->
      let ds = CONJUNCTS th in
      LABEL_TAC "dat" (MATCH_MP fold
        (CONJ (el 0 ds) (CONJ (el 1 ds) (el 2 ds)))) THEN
      LABEL_TAC "cb" (el 3 ds))))
     (find (is_exists o concl) cs)) THEN
  MG_GP_USE_TAC ["ac"; "alg"; "pp"; "p2"; "vlo"; "cov"; "dat"; "cb"; "ceq"]
   (function
      [ac; alg; pp; p2; vlo; cov; dat; cb; ceq] ->
        let g0 = MATCH_MP X0_FUNCTION_FIELD_TWO_RESIDUE_GENUS_ZERO
                  (CONJ pp (CONJ p2 vlo)) in
        let m0 = MATCH_MP (ARITH_RULE `~(p = 0) ==> ~(2 * p = 0)`)
                  (MATCH_MP PRIME_IMP_NZ pp) in
        let parts = CONJUNCTS(MATCH_MP MG_IP_PARTS ceq) in
        REWRITE_TAC[el 0 parts; el 1 parts] THEN
        ACCEPT_TAC(MATCH_MP lem
          (CONJ ac (CONJ alg (CONJ m0 (CONJ pp (CONJ p2 (CONJ vlo
            (CONJ cov (CONJ g0 (CONJ dat cb))))))))))
    | _ -> NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* The statement at every place, from the instances.                         *)
(* ------------------------------------------------------------------------- *)

let MG_IP_P10 = prove
 (`!(k:A ring) (h:real->A) (p:num) v m.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ prime p /\ ~(p = 2) /\
        valuation_lies_over k (v,m) p
        ==> mg_ip_fin k h 2 p (v,m) p SUBSET mg_ip_toric k h 2 p (v,m) p`,
  MP_TAC MG_IP_INSTANCE_EXISTS THEN
  DISCH_THEN(LABEL_TAC "inst") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MG_IP_FIN_SUBSET_TORIC_OF_INSTANCE THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "inst" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
  ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ip_fintoric_saved_interface;;
type_invention_error := mg_ip_fintoric_saved_tie;;
