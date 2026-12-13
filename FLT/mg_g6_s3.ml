(* ========================================================================= *)
(* The bundle statement of the geometry at q (G6_S3): for a class x of the   *)
(* Jacobian of the Igusa curve over the residue field kf that is killed by   *)
(* a power n of a prime p other than q there are a level r, a Kummer         *)
(* function gb of x over kf, a bundle on the two-chart model of X_1(M) over  *)
(* the integers of K_r and a trivialization g1, g1', g2, g2' of its n-th     *)
(* power such that the modules lie in every vertical valuation, g1 lies in   *)
(* the Gauss ring with the residue 1/gb, and g1 - 1 is a nonunit of every    *)
(* other vertical valuation.                                                 *)
(*                                                                           *)
(* The proof assembles: the model elements ea, eb over the level 1           *)
(* (S3E_MODEL_ELEMENT of FLT/mg_g6_s3_model.ml); their passage to the        *)
(* level r (G6S3T_MODEL_LEVEL of FLT/mg_g6_s3_tower.ml); the Kummer          *)
(* function g0 over the field of q^r elements that is 1 modulo the squares   *)
(* of the residues of ea and eb at their zeros (S3E_FIN_NORM of              *)
(* FLT/mg_g6_fin.ml at da, db = the squares of the residues over the         *)
(* level 1); the bundle of one level (S3E_LEVEL of                           *)
(* FLT/mg_g6_s3_level.ml); the levels as bases at q and the residues         *)
(* under the coefficient maps (FLT/mg_g6_s3_levels.ml and                    *)
(* FLT/mg_g6_s3_coeff.ml).                                                   *)
(*                                                                           *)
(* G6S3J_LEVEL_BASE: the level r is a complete base at q for X_1(M).         *)
(* G6S3J_MODEL_RESIDUES: model elements lie in the Gauss ring, and their     *)
(* residues lie in the Igusa field and are not 0.                            *)
(* G6S3J_RESIDUE_SQUARE: the square of the residue over the level r of the   *)
(* image of an element of the Gauss ring over the level 1.                   *)
(* G6_S3: the bundle statement.                                              *)
(* ========================================================================= *)

let mg_g6_s3_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_s3_levels.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_s3_level.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_s3_model.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_s3_coeff.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_s3_tower.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_fin.ml";;

let mg_g6_s3_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Three helpers: the instance of a theorem on the levels at the level tm    *)
(* with its lets expanded; the conjunct of a theorem with a given head       *)
(* constant; the variable with a given name among the free variables of a    *)
(* list of terms.                                                            *)
(* ------------------------------------------------------------------------- *)

let g6s3j_at (tm:term) (th:thm) : thm =
  CONV_RULE(TOP_DEPTH_CONV let_CONV) (SPEC tm (GEN `r:num` (SPEC_ALL th)));;

let g6s3j_pick (s:string) (th:thm) : thm =
  find (fun t -> try fst(dest_const(fst(strip_comb(concl t)))) = s
                 with Failure _ -> false) (CONJUNCTS th);;

let g6s3j_var (s:string) (tms:term list) : term =
  find (fun u -> fst(dest_var u) = s) (itlist (union o frees) tms []);;

(* ------------------------------------------------------------------------- *)
(* The level r as a base for X_1(M): the antecedents of the theorems on one  *)
(* base, in their order.                                                     *)
(* ------------------------------------------------------------------------- *)

let G6S3J_LEVEL_BASE = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D) r.
     g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\ 0 < r
     ==> let kr = padic_unramified_subfield q c hq r in
         let wr = padic_integral_closure q c hq INTER ring_carrier kr in
         gauss_q_base q (kr,wr) (finite_subfield kf q r,pr) /\
         IMAGE pr wr = ring_carrier (finite_subfield kf q r) /\
         ring_homomorphism (rational_field,kr) (em o h) /\
         ring_adic_limits (subring_generated kr wr)
                          (ring_of_num (subring_generated kr wr) q) /\
         ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
         5 <= M DIV q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `r:num` o MATCH_MP G6S3T_RATIONAL_HOM) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [g6_setting]) THEN
  MP_TAC(SPEC_ALL G6S3T_BASE) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Model elements over a base: they lie in the Gauss ring, their residues    *)
(* lie in the Igusa field (a domain) and are not 0.                          *)
(* ------------------------------------------------------------------------- *)

let G6S3J_MODEL_RESIDUES = prove
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) q M ea eb m.
     gauss_q_base q (k,w) (kf,pr) /\ IMAGE pr w = ring_carrier kf /\
     ring_homomorphism (rational_field,k) h /\
     ring_adic_limits (subring_generated k w)
                      (ring_of_num (subring_generated k w) q) /\
     ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
     5 <= M DIV q /\
     g6_model_elements q (k,w) (kf,pr) h M (ea,eb,m)
     ==> let ig = x1_function_field_c kf M
         and res = laurent_gauss_residue (k,w) (kf,pr)
         and w0 = laurent_gauss_ring (k,w) (x1_function_field_bar k h M) in
         integral_domain ig /\
         ea IN w0 /\ eb IN w0 /\
         res ea IN ring_carrier ig /\ res eb IN ring_carrier ig /\
         ~(res ea = ring_0 ig) /\ ~(res eb = ring_0 ig)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONV_RULE(TOP_DEPTH_CONV let_CONV) o
    MATCH_MP G6S_X1_SETTING) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS(GEN_REWRITE_RULE I [g6_point_setting] th) in
    let sf = CONJUNCTS(MATCH_MP G6S_SETTING_FACTS th) in
    let vf = MATCH_MP (el 11 l) (el 10 l) in
    REWRITE_TAC[el 15 l; el 2 sf; el 11 sf] THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[valuation_subring] (CONJUNCT1 vf)) THEN
    MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [ring_homomorphism] (el 2 l))) THEN
    MP_TAC(CONJUNCT1(CONJUNCT2 vf)) THEN
    MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 vf))) THEN
    MP_TAC(el 12 l) THEN MP_TAC(el 13 l)) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The residue over the level r of the image of an element z of the Gauss    *)
(* ring over the level 1: its square in the Igusa field over the field of    *)
(* q^r elements is the image of the square of the residue of z.              *)
(* ------------------------------------------------------------------------- *)

let G6S3J_RESIDUE_SQUARE = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D) r.
     g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\ 0 < r
     ==> let kr = padic_unramified_subfield q c hq r
         and k1 = padic_unramified_subfield q c hq 1 in
         let wr = padic_integral_closure q c hq INTER ring_carrier kr
         and w1 = padic_integral_closure q c hq INTER ring_carrier k1 in
         let ig1 = x1_function_field_c (finite_subfield kf q 1) M
         and igr = x1_function_field_c (finite_subfield kf q r) M
         and res1 = laurent_gauss_residue (k1,w1) (finite_subfield kf q 1,pr)
         and resr = laurent_gauss_residue (kr,wr) (finite_subfield kf q r,pr)
         and cm = laurent_coeffmap (k1,kr) I
         and cb = laurent_coeffmap
                   (finite_subfield kf q 1,finite_subfield kf q r) I in
         !z. z IN laurent_gauss_ring (k1,w1)
                    (x1_function_field_bar k1 (em o h) M) /\
             res1 z IN ring_carrier ig1 /\
             resr (cm z) IN ring_carrier igr
             ==> ring_pow igr (resr (cm z)) 2 = cb (ring_pow ig1 (res1 z) 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (finite_subfield (kf:D ring) q 1) /\
    field (finite_subfield kf q r)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(g6s3j_at `1` G6S3J_LEVEL_BASE) THEN
    MP_TAC(g6s3j_at `r:num` G6S3J_LEVEL_BASE) THEN
    ASM_REWRITE_TAC[ARITH_RULE `0 < 1`] THEN
    SIMP_TAC[gauss_q_base; valuation_residue_map];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kf:D ring`; `q:num`; `1`; `r:num`]
    G6S3_FINITE_SUBFIELD_MONO) THEN
  REWRITE_TAC[DIVIDES_1] THEN DISCH_TAC THEN
  MP_TAC(g6s3j_at `r:num` G6S3T_RESIDUE_COEFFMAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  X_GEN_TAC `z:((1->num)->C)#((1->num)->C)->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:((1->num)->C)#((1->num)->C)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST_ALL_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC G6S3_COEFFMAP_X1_POW_2 THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The bundle statement.                                                     *)
(* ------------------------------------------------------------------------- *)

let G6_S3 =
  let ea = `ea:((1->num)->C)#((1->num)->C)->bool`
  and eb = `eb:((1->num)->C)#((1->num)->C)->bool` in
  let sq (u:term) : term =
    vsubst [u,`u:((1->num)->C)#((1->num)->C)->bool`]
     `ring_pow (x1_function_field_c (finite_subfield (kf:D ring) q 1) M)
       (laurent_gauss_residue
         (padic_unramified_subfield q (c:C ring) hq 1,
          padic_integral_closure q c hq INTER
          ring_carrier (padic_unramified_subfield q c hq 1))
         (finite_subfield kf q 1,pr:C->D) u) 2` in
  prove
   (
`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D)
  p e x.
     g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\
     prime p /\ ~(p = q) /\
     x IN group_carrier
           (curve_pic0 (kf,x1_function_field_c kf M) (laurent_const kf)) /\
     group_pow (curve_pic0 (kf,x1_function_field_c kf M) (laurent_const kf))
               x (p EXP e) =
     group_id (curve_pic0 (kf,x1_function_field_c kf M) (laurent_const kf))
     ==> ?r gb l1 l1' l2 l2' g1 g1' g2 g2'.
           0 < r /\
           let kr = padic_unramified_subfield q c hq r in
           let wr = padic_integral_closure q c hq INTER ring_carrier kr
           and fk = x1_function_field_bar kr (em o h) M in
           let rr = subring_generated kr wr and jf = modular_jq kr
           and w0 = laurent_gauss_ring (kr,wr) fk in
           let a1 = ring_carrier
                     (two_chart_chart_alg (rr,fk) (laurent_const kr) {jf})
           and a2 = ring_carrier
                     (two_chart_chart_alg (rr,fk) (laurent_const kr)
                       {ring_inv fk jf}) in
           pic0_kummer_rep (p EXP e) (kf,x1_function_field_c kf M)
             (laurent_const kf) x gb /\
           lift_bundle (rr,fk) (laurent_const kr) (jf,ring_inv fk jf)
             (a1,a2) (l1,l1',l2,l2') /\
           lift_triv fk (laurent_const kr (ring_of_num kr q)) jf (a1,a2)
            (ring_span (rr,fk) (laurent_const kr)
               (ring_setpow fk l1 (p EXP e)),
             ring_span (rr,fk) (laurent_const kr)
               (ring_setpow fk l1' (p EXP e)),
             ring_span (rr,fk) (laurent_const kr)
               (ring_setpow fk l2 (p EXP e)),
             ring_span (rr,fk) (laurent_const kr)
               (ring_setpow fk l2' (p EXP e)))
            (g1,g1',g2,g2') /\
           (!vw. vertical_valuation (kr,wr) fk jf vw
                 ==> l1 SUBSET vw /\ l1' SUBSET vw) /\
           g1 IN w0 /\
           ring_mul (laurent_field kf)
             (laurent_gauss_residue (kr,wr) (kf,pr) g1) gb =
           ring_1 (laurent_field kf) /\
           (!vw. vertical_valuation (kr,wr) fk jf vw /\ ~(vw = w0)
                 ==> ring_sub fk g1 (ring_1 fk) IN
                     valuation_nonunits fk vw)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `prime q` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [g6_setting]) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(p EXP e = 0) /\ coprime(p EXP e,q)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[EXP_EQ_0; COPRIME_LEXP] THEN
      ASM_MESON_TAC[PRIME_IMP_NZ; DISTINCT_PRIME_COPRIME];
      ALL_TAC] THEN
    (* the residue field kf *)
    MP_TAC(SPEC_ALL G6_RESIDUE_FIELD) THEN ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [g6_setting]) THEN
      SIMP_TAC[];
      STRIP_TAC] THEN
    (* the level 1: the model elements and their residues *)
    MP_TAC(g6s3j_at `1` G6S3J_LEVEL_BASE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ARITH_RULE `0 < 1`]; DISCH_THEN(LABEL_TAC "b1")] THEN
    USE_THEN "b1" (MP_TAC o MATCH_MP S3E_MODEL_ELEMENT) THEN
    DISCH_THEN(X_CHOOSE_THEN ea (X_CHOOSE_THEN eb
      (X_CHOOSE_THEN `mm:num` (LABEL_TAC "m1")))) THEN
    USE_THEN "b1" (fun b1 -> USE_THEN "m1" (fun m1 ->
      STRIP_ASSUME_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
        (MATCH_MP G6S3J_MODEL_RESIDUES
          (end_itlist CONJ (CONJUNCTS b1 @ [m1])))))) THEN
    (* the Kummer function over a finite level, normalized at the zeros *)
    (* of the squares of the two residues                               *)
    W(fun (asl,w) ->
      MP_TAC(ISPECL
       [`kf:D ring`; `M:num`; `q:num`; `p EXP e`; g6s3j_var "x" [w]; `1`;
        sq ea; sq eb] S3E_FIN_NORM)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   ARITH_RULE `0 < 1`] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [g6_setting]) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      let rec strip th =
        if is_exists(concl th) then CHOOSE_THEN strip th else
        let l = CONJUNCTS th in
        MAP_EVERY ASSUME_TAC (butlast(butlast l)) THEN
        LABEL_TAC "cda" (el 9 l) THEN LABEL_TAC "cdb" (el 10 l) in
      strip (CONV_RULE(TOP_DEPTH_CONV let_CONV) th)) THEN
    (* the level r: the base, the model elements, their residues *)
    MP_TAC(g6s3j_at `r:num` G6S3J_LEVEL_BASE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "br")] THEN
    MP_TAC(g6s3j_at `r:num` G6_KR) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [g6_setting]) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(LABEL_TAC "kr" o CONJUNCT1)] THEN
    MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
      (SPEC_ALL G6S3T_MODEL_LEVEL)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "mr")] THEN
    USE_THEN "br" (fun br -> USE_THEN "mr" (fun mr ->
      STRIP_ASSUME_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
        (MATCH_MP G6S3J_MODEL_RESIDUES
          (end_itlist CONJ (CONJUNCTS br @ [mr])))))) THEN
    (* the congruences modulo the squares of the residues over the level r *)
    MP_TAC(g6s3j_at `r:num` G6S3J_RESIDUE_SQUARE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "sq")] THEN
    USE_THEN "sq" (fun sqt -> USE_THEN "cda" (fun cda ->
      MP_TAC(SPEC ea sqt) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> LABEL_TAC "pa"
        (MATCH_MP G6S3_PLACE_CONGRUENCE_SQUARE (CONJ cda th))))) THEN
    USE_THEN "sq" (fun sqt -> USE_THEN "cdb" (fun cdb ->
      MP_TAC(SPEC eb sqt) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> LABEL_TAC "pb"
        (MATCH_MP G6S3_PLACE_CONGRUENCE_SQUARE (CONJ cdb th))))) THEN
    (* the bundle over the level r *)
    USE_THEN "mr" (fun mr ->
      let args = snd(strip_comb(concl mr)) in
      let kr,wr = dest_pair(el 1 args)
      and kfr,prv = dest_pair(el 2 args) in
      let cea,rest = dest_pair(el 5 args) in
      let ceb,mmv = dest_pair rest in
      W(fun (asl,w) ->
        let v s = g6s3j_var s (map (concl o snd) asl) in
        MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
          (ISPECL [kr; el 3 args; wr; kfr; prv; el 0 args; el 4 args;
                   cea; ceb; mmv; `p EXP e`; v "g0"; v "d0"]
             S3E_LEVEL)))) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN
      GEN_TAC THEN STRIP_TAC THEN
      (USE_THEN "pa" MATCH_MP_TAC ORELSE USE_THEN "pb" MATCH_MP_TAC) THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    (* the witnesses *)
    EXISTS_TAC `r:num` THEN
    W(fun (asl,w) ->
      let v s = g6s3j_var s (map (concl o snd) asl) in
      EXISTS_TAC(mk_comb
       (`laurent_coeffmap (finite_subfield (kf:D ring) q r,kf) I`,
        v "g0")) THEN
      MAP_EVERY (fun s -> EXISTS_TAC(v s))
       ["l1"; "l1'"; "l2"; "l2'"; "g1"; "g1'"; "g2"; "g2'"]) THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
    (* the residue of g1 in the Laurent field over kf *)
    USE_THEN "br" (fun br -> USE_THEN "kr" (fun krt ->
      let gq = REWRITE_RULE[gauss_q_base; gauss_base] (CONJUNCT1 br) in
      let vs = g6s3j_pick "valuation_subring" gq
      and vr1 = g6s3j_pick "valuation_residue_map" gq
      and vr2 = g6s3j_pick "valuation_residue_map"
                 (REWRITE_RULE[gauss_q_base] krt) in
      W(fun (asl,w) ->
        let ths = map snd asl in
        let mem (s:string) = find (fun th ->
          try fst(dest_var(fst(dest_binary "IN" (concl th)))) = s
          with Failure _ -> false) ths in
        let g1in = mem "g1" and g0in = mem "g0" in
        let eqn = find (fun th ->
          is_eq(concl th) &&
          can (find_term (fun u -> is_var u && fst(dest_var u) = "g1"))
              (lhs(concl th))) ths in
        ACCEPT_TAC(MATCH_MP G6S3_GAUSS_RESIDUE_INVERSE_COEFFMAP
         (end_itlist CONJ
           [vs; vr1; vr2;
            ISPECL [`kf:D ring`; `q:num`; `r:num`]
              G6S3_FINITE_SUBFIELD_HOM;
            ISPECL (snd(strip_comb(rand(rand(concl g1in)))))
              G6S3_X1_FIELD_BAR_SUBSET_LAURENT;
            g1in; MATCH_MP G6S3_X1_FIELD_C_IN_LAURENT g0in; eqn]))))));;

the_interface := mg_g6_s3_saved_interface;;
type_invention_error := mg_g6_s3_saved_tie;;
