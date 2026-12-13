(* ========================================================================= *)
(* The Rankin-Selberg inequality (Langlands-Tunnell): the two statements     *)
(* RS_INEQUALITY and RS_ORTH.                                                *)
(*                                                                           *)
(*   RS_INEQUALITY   for two cuspidal tables (weight 0, spherical, with one  *)
(*       Casimir eigenvalue, unitary parameters, central characters of       *)
(*       modulus 1 that are positive on the ideles with finite part 1, a     *)
(*       field without real places) that do not agree away from a finite     *)
(*       set of primes, the partial Euler products of the Rankin-Selberg     *)
(*       factors are bounded for the exponents 1 < x < 1 + d.                *)
(*   RS_ORTH         the same for one table and two nonzero members of its   *)
(*       class spaces whose translates by finite elements that are integral  *)
(*       outside the bad sets are orthogonal.                                *)
(*                                                                           *)
(* Both are derived from the factorization RS_ZETA_EULER of the              *)
(* Rankin-Selberg integral at a position (FLT/cbd_rs_factorization.ml),      *)
(* the orthogonality RS_TABLES_ORTHOGONAL and the bound RS_INTEGRAL_BOUNDED  *)
(* of FLT/cbd_rs_orthogonal.ml, and the lower bound at infinity              *)
(* RS_ARCH_LOWER_BOUND with RS_TABLE_CASIMIR_EXISTS: the Euler product is    *)
(* the integral divided by a factor that is bounded below.                   *)
(*                                                                           *)
(* The file uses RS_TABLE_CASIMIR_EXISTS (FLT/cbd_rs_arch.ml);               *)
(* RS_ARCH_LOWER_BOUND (FLT/cbd_rs_archbound.ml). Numeral priorities are     *)
(* pinned for the text and the interface is restored at the end;             *)
(* type_invention_error is on for the text.                                  *)
(* ========================================================================= *)

let cbd_rs_inequality_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_rs_orthogonal.ml";;
(* RS_ZETA_EULER and the lemma RSP_W0_IN_KTYPES.                             *)
type_invention_error := false;;
needs "FLT/cbd_rs_factorization.ml";;
(* RS_TABLE_CASIMIR_EXISTS.                                                  *)
type_invention_error := false;;
needs "FLT/cbd_rs_arch.ml";;
(* RS_ARCH_LOWER_BOUND.                                                      *)
type_invention_error := false;;
needs "FLT/cbd_rs_archbound.ml";;
type_invention_error := true;;

let cbd_rs_inequality_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Abbreviation of the type of the adeles of k, for this file only (removed  *)
(* at its end).                                                              *)

new_type_abbrev("rsr_ad",
 `:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;

(* ========================================================================= *)
(* Tools and lemmas of the two derivations.                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Tools of the derivations: the free variable of a goal with a given name   *)
(* (the statements have bound variables xi, ch, g, C, which are constants in *)
(* files of the tree and are never written in a quotation here), choosing    *)
(* witnesses by name, picking an assumption by its free variables, and a     *)
(* forward step with a statement.                                            *)
(* ------------------------------------------------------------------------- *)

let rsr_fv ((asl,w):goal) (name:string) =
  try find (fun v -> fst(dest_var v) = name)
           (freesl (w :: map (concl o snd) asl))
  with Failure _ -> failwith ("rsr_fv: no free variable "^name);;

let rec RSR_CHOOSE (names:string list) (ttac:thm_tactic) (th:thm) : tactic =
  match names with
    [] -> ttac th
  | n::rest -> let v = fst(dest_exists(concl th)) in
               X_CHOOSE_THEN (mk_var(n,type_of v)) (RSR_CHOOSE rest ttac) th;;

let RSR_ASSUME (th:thm) : tactic = MAP_EVERY ASSUME_TAC (CONJUNCTS th);;

let RSR_ASM (names:string list) (p:term->bool) (ttac:thm_tactic) : tactic =
  FIRST_X_ASSUM(ttac o check (fun th ->
    let fv = map (fst o dest_var) (frees(concl th)) in
    forall (fun n -> mem n fv) names && p (concl th)));;

let RSR_ASM_KEEP (names:string list) (p:term->bool) (ttac:thm_tactic)
    : tactic =
  FIRST_ASSUM(ttac o check (fun th ->
    let fv = map (fst o dest_var) (frees(concl th)) in
    forall (fun n -> mem n fv) names && p (concl th)));;

let rsr_head (c:string) (t:term) =
  try fst(dest_const(fst(strip_comb t))) = c with Failure _ -> false;;

(* Forward step: th is |- !x1 .. xn. P ==> Q; prove P from the assumptions   *)
(* by rewriting with the theorems ths and pass |- Q on.                      *)

let RSR_STEP (ths:thm list) (tms:(string->term)->term list) (th:thm)
    (ttac:thm_tactic) : tactic =
  fun gl ->
    let th' = BETA_RULE (ISPECL (tms (rsr_fv gl)) th) in
    (SUBGOAL_THEN (lhand(concl th')) ASSUME_TAC THENL
      [ASM_REWRITE_TAC ths THEN NO_TAC;
       POP_ASSUM(fun pth -> ttac (MP th' pth))]) gl;;

(* ------------------------------------------------------------------------- *)
(* Lemmas of real arithmetic. (The weight type 0 is a K-type:                *)
(* RSP_W0_IN_KTYPES of FLT/cbd_rs_factorization.ml.)                         *)
(* ------------------------------------------------------------------------- *)

let RSR_REAL_POS_EQ = prove
 (`!w1 w2. real w1 /\ real w2 /\ &0 < Re w1 /\ &0 < Re w2 /\
           norm w1 = norm w2
           ==> w1 = w2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `r1:real`)
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `r2:real`) MP_TAC)) THEN
  ASM_REWRITE_TAC[RE_CX; COMPLEX_NORM_CX; CX_INJ] THEN REAL_ARITH_TAC);;

let RSR_XI_POSITIVE_EQ = prove
 (`!(k:A ring) xi1 xi2 md.
     has_modulus k xi1 md /\ has_modulus k xi2 md /\
     cbd_xi_positive k xi1 /\ cbd_xi_positive k xi2
     ==> !z. ring_unit (adele_ring k) z /\
             SND z = ring_1(finite_adele_ring(ring_of_integers k))
             ==> xi1 z = xi2 z`,
  REWRITE_TAC[has_modulus; cbd_xi_positive] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RSR_REAL_POS_EQ THEN ASM_SIMP_TAC[]);;

let RSR_NORM_LEMMA = prove
 (`!c1 (t:complex) (u:complex) (z:complex) bd c0 c2.
     &0 < c0 /\ &0 < c2 /\ c0 <= c1 /\ c2 <= norm(t * u) /\
     norm(Cx c1 * t * u * z) <= bd
     ==> norm z <= bd / (c0 * c2)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_MUL] THEN
  TRANS_TAC REAL_LE_TRANS `norm(Cx c1 * t * u * z)` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  SUBGOAL_THEN `c0 * c2 <= abs c1 * norm(t:complex) * norm(u:complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`norm(z:complex)`; `c0 * c2`;
                `abs c1 * norm(t:complex) * norm(u:complex)`]
    REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The end of both derivations. The assumptions "big" (the factorization of  *)
(* RS_ZETA_EULER), "bdh" (the bound of the integral), "lb" (the lower bound  *)
(* at infinity), 0 < c0, 0 < c2 and cbd_level k sb Ub are there; the goal is *)
(* the bound.                                                                *)
(* ------------------------------------------------------------------------- *)

let RSR_FINISH : tactic =
  SUBGOAL_THEN `FINITE (sb:(A->bool)->bool)` ASSUME_TAC THENL
   [RSR_ASM_KEEP ["sb"; "Ub"] (rsr_head "cbd_level") MP_TAC THEN
    SIMP_TAC[cbd_level];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`sb:(A->bool)->bool`; `bd / (c0 * c2)`; `&1`] THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `x <= &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "big" (MP_TAC o SPEC `x:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
      (X_CHOOSE_THEN `z:complex`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fac")))))) THEN
  EXISTS_TAC `z:complex` THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "lb" (MP_TAC o SPEC `x:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  USE_THEN "bdh" (MP_TAC o SPEC `x:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "fac" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
  USE_THEN "fac" (fun th ->
    let r = rand(concl th) in
    let c1x = rand(lhand r) and rest = rand r in
    MP_TAC(SPECL [c1x; lhand rest; lhand(rand rest); `z:complex`; `bd:real`;
                  `c0:real`; `c2:real`] RSR_NORM_LEMMA)) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* RS_INEQUALITY. Nonzero members x1, x2 of the two cuspidal tables at some  *)
(* levels; the position of RS_ZETA_EULER; its members y1, y2 are orthogonal  *)
(* when the characters agree on the ideles (RS_TABLES_ORTHOGONAL), so the    *)
(* integral is bounded (RS_INTEGRAL_BOUNDED); the two characters agree on    *)
(* the ideles with finite part 1 (both are positive there and have modulus   *)
(* 1), so the factor at infinity is bounded below (RS_ARCH_LOWER_BOUND).     *)
(* ------------------------------------------------------------------------- *)

let RS_INEQUALITY = prove
 (`!(k:A ring) xi1 xi2 N1 a1 b1 ch1 N2 a2 b2 ch2 lam.
     number_field k /\ real_infinite_places k = {} /\
     hecke_character k xi1 /\ has_modulus k xi1 (&1) /\
     hecke_character k xi2 /\ has_modulus k xi2 (&1) /\
     cbd_cuspidal k xi1 (cbd_ktypes k)
       ((N1,a1,b1),cbd_weight_type k (&0),ch1) /\
     cbd_cuspidal k xi2 (cbd_ktypes k)
       ((N2,a2,b2),cbd_weight_type k (&0),ch2) /\
     cbd_table_casimir k (cbd_ktypes k)
       ((N1,a1,b1),cbd_weight_type k (&0),ch1) lam /\
     cbd_table_casimir k (cbd_ktypes k)
       ((N2,a2,b2),cbd_weight_type k (&0),ch2) lam /\
     cbd_table_spherical k (cbd_ktypes k)
       ((N1,a1,b1),cbd_weight_type k (&0),ch1) /\
     cbd_table_spherical k (cbd_ktypes k)
       ((N2,a2,b2),cbd_weight_type k (&0),ch2) /\
     cbd_xi_positive k xi1 /\ cbd_xi_positive k xi2 /\
     (?t. FINITE t /\
          !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(P IN t)
              ==> (?al be. norm al = &1 /\ norm be = &1 /\
                           a1 P = al + be /\ b1 P = al * be) /\
                  (?al be. norm al = &1 /\ norm be = &1 /\
                           a2 P = al + be /\ b2 P = al * be)) /\
     ~(agrees_away_from_finite k (N1,a1,b1) (N2,a2,b2))
     ==> ?s' C d.
           FINITE s' /\ &0 < d /\
           !x. &1 < x /\ x < &1 + d
               ==> ?z. ((\P. cbd_rs_factor (a1 P) (b1 P) (a2 P) (b2 P)
                                (Cx(&(ideal_norm (ring_of_integers k) P) rpow
                                    (--x))))
                        family_products z)
                         {P | prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k}) /\ ~(P IN s')} /\
                       norm z <= C`,
  REPEAT GEN_TAC THEN DISCH_THEN RSR_ASSUME THEN
  (* the unitary parameters, table by table *)
  SUBGOAL_THEN
   `(?t. FINITE t /\
         !P. prime_ideal (ring_of_integers (k:A ring)) P /\
             ~(P = {ring_0 k}) /\ ~(P IN t)
             ==> ?al be. norm al = &1 /\ norm be = &1 /\
                         (a1:(A->bool)->complex) P = al + be /\
                         (b1:(A->bool)->complex) P = al * be) /\
    (?t. FINITE t /\
         !P. prime_ideal (ring_of_integers (k:A ring)) P /\
             ~(P = {ring_0 k}) /\ ~(P IN t)
             ==> ?al be. norm al = &1 /\ norm be = &1 /\
                         (a2:(A->bool)->complex) P = al + be /\
                         (b2:(A->bool)->complex) P = al * be)`
  (CONJUNCTS_THEN ASSUME_TAC) THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `t:(A->bool)->bool` STRIP_ASSUME_TAC o
      check (is_exists o concl)) THEN
    CONJ_TAC THEN EXISTS_TAC `t:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN DISCH_THEN(ANTE_RES_THEN MP_TAC) THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* levels, a slab domain, nonzero members *)
  RSR_ASM ["xi1"; "N1"] (rsr_head "cbd_cuspidal")
    (RSR_CHOOSE ["U1"; "s1"] STRIP_ASSUME_TAC o
     GEN_REWRITE_RULE I [cbd_cuspidal]) THEN
  RSR_ASM ["xi2"; "N2"] (rsr_head "cbd_cuspidal")
    (RSR_CHOOSE ["U2"; "s2"] STRIP_ASSUME_TAC o
     GEN_REWRITE_RULE I [cbd_cuspidal]) THEN
  MP_TAC(ISPEC `k:A ring` EXISTS_IS_SLAB_FUNDAMENTAL_DOMAIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(RSR_CHOOSE ["alpha"; "beta"; "s0"] ASSUME_TAC) THEN
  RSR_ASM ["U1"] is_forall (fun th gl ->
    MP_TAC(SPECL [rsr_fv gl "alpha"; rsr_fv gl "beta"; rsr_fv gl "s0"] th)
      gl) THEN
  ASM_REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(RSR_CHOOSE ["x1"] STRIP_ASSUME_TAC) THEN
  RSR_ASM ["U2"] is_forall (fun th gl ->
    MP_TAC(SPECL [rsr_fv gl "alpha"; rsr_fv gl "beta"; rsr_fv gl "s0"] th)
      gl) THEN
  ASM_REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(RSR_CHOOSE ["x2"] STRIP_ASSUME_TAC) THEN
  (* the position *)
  RSR_STEP []
    (fun v -> [v "k"; v "alpha"; v "beta"; v "s0"; v "xi1"; v "xi2"; v "U1";
               v "s1"; v "U2"; v "s2"; v "N1"; v "a1"; v "b1"; v "ch1";
               v "N2"; v "a2"; v "b2"; v "ch2"; v "x1"; v "x2"])
    RS_ZETA_EULER
    (RSR_CHOOSE ["mi"; "dom"; "c"; "d"; "sb"; "Ub"; "y1"; "y2"; "g1"; "g2";
                 "c1"; "c0"]
       (fun th -> let cs = CONJUNCTS th in
                  MAP_EVERY ASSUME_TAC (butlast cs) THEN
                  LABEL_TAC "big" (last cs))) THEN
  (* the forms of the position are orthogonal when the characters agree *)
  SUBGOAL_THEN
   `(!u. ring_unit (adele_ring (k:A ring)) u
         ==> (xi1:rsr_ad->complex) u = xi2 u)
    ==> spectrum_pairing k s0 (&1) y1 y2 = Cx(&0)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    W(fun gl -> let v = rsr_fv gl in
      MP_TAC(SPECL
       [v "k"; v "alpha"; v "beta"; v "s0"; v "xi1"; v "xi2"; `&1`; v "Ub";
        v "sb"; v "Ub"; v "sb"; `cbd_ktypes (k:A ring)`; v "N1"; v "a1";
        v "b1"; `cbd_weight_type (k:A ring) (&0)`; v "ch1"; v "N2"; v "a2";
        v "b2"; `cbd_weight_type (k:A ring) (&0)`; v "ch2"; v "y1"; v "y2"]
       RS_TABLES_ORTHOGONAL)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the integral is bounded *)
  RSR_STEP [RSP_W0_IN_KTYPES; RING_0; RING_1]
    (fun v -> [v "k"; v "alpha"; v "beta"; v "s0"; v "xi1"; v "xi2"; v "Ub";
               v "sb"; v "Ub"; v "sb";
               `(N1:A->bool,a1:(A->bool)->complex,b1:(A->bool)->complex)`;
               `cbd_weight_type (k:A ring) (&0)`; v "ch1";
               `(N2:A->bool,a2:(A->bool)->complex,b2:(A->bool)->complex)`;
               `cbd_weight_type (k:A ring) (&0)`; v "ch2"; v "y1"; v "y2";
               v "mi"; v "dom"; v "c"; v "d";
               `ring_0(finite_adele_ring(ring_of_integers (k:A ring)))`;
               `ring_1(finite_adele_ring(ring_of_integers (k:A ring)))`])
    RS_INTEGRAL_BOUNDED
    (X_CHOOSE_THEN `bd:real` (LABEL_TAC "bdh")) THEN
  (* the lower bound at infinity *)
  SUBGOAL_THEN
   `!z. ring_unit (adele_ring (k:A ring)) z /\
        SND z = ring_1(finite_adele_ring(ring_of_integers k))
        ==> (xi1:rsr_ad->complex) z = xi2 z`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RSR_XI_POSITIVE_EQ THEN EXISTS_TAC `&1` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[cbd_table_casimir]) THEN
  W(fun gl -> let v = rsr_fv gl in
    MP_TAC(BETA_RULE(SPECL
     [v "k"; v "alpha"; v "beta"; v "s0"; v "xi1"; v "xi2"; v "U1"; v "s1";
      v "U2"; v "s2"; v "N1"; v "a1"; v "b1"; v "ch1"; v "N2"; v "a2";
      v "b2"; v "ch2"; `\w:A->real. (lam:complex)`; v "x1"; v "x2"; v "g1";
      v "g2"; v "mi"; v "c"] RS_ARCH_LOWER_BOUND))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    USE_THEN "big" (MP_TAC o SPEC `x:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lb"))) THEN
  RSR_FINISH);;

(* ------------------------------------------------------------------------- *)
(* RS_ORTH. The position of RS_ZETA_EULER for the two members of one table;  *)
(* its members are orthogonal (the orthogonality clause of the position,     *)
(* from the hypothesis on the integral translates); the Casimir eigenvalues  *)
(* of the table at the infinite places (RS_TABLE_CASIMIR_EXISTS) for the     *)
(* lower bound at infinity.                                                  *)
(* ------------------------------------------------------------------------- *)

let RS_ORTH = prove
 (`!(k:A ring) alpha beta s0 xi U1 s1 U2 s2 N a b ch x1 x2.
     number_field k /\ real_infinite_places k = {} /\
     is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xi /\ has_modulus k xi (&1) /\
     cbd_level k s1 U1 /\ cbd_level k s2 U2 /\
     cbd_table_spherical k (cbd_ktypes k)
       ((N,a,b),cbd_weight_type k (&0),ch) /\
     (?t. FINITE t /\
          !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(P IN t)
              ==> ?al be. norm al = &1 /\ norm be = &1 /\
                          a P = al + be /\ b P = al * be) /\
     x1 IN cbd_class_space k s0 xi U1 s1 (cbd_ktypes k)
             ((N,a,b),cbd_weight_type k (&0),ch) /\
     x2 IN cbd_class_space k s0 xi U2 s2 (cbd_ktypes k)
             ((N,a,b),cbd_weight_type k (&0),ch) /\
     ~(x1 = (\g. Cx(&0))) /\ ~(x2 = (\g. Cx(&0))) /\
     (!g1 g2. g1 IN finite_adelic_gl_subgroup k /\
              g2 IN finite_adelic_gl_subgroup k /\
              (!P. prime_ideal (ring_of_integers k) P /\
                   ~(P = {ring_0 k}) /\ ~(P IN s1 UNION s2)
                   ==> local_at k P g1 IN local_integral_set k P /\
                       local_at k P g2 IN local_integral_set k P)
              ==> measure_integral
                    (restrict_measure
                       (@m. haar_measure (general_linear_group(adele_ring k))
                              (general_linear_topology (adele_ring k)
                                 (adele_topology k)) m)
                       s0)
                    (\g. x1(ring_matrix_mul (adele_ring k) g g1) *
                         cnj(x2(ring_matrix_mul (adele_ring k) g g2)) *
                         Cx(idele_norm k (ring_matrix_det (adele_ring k) g)
                            rpow (-- &1))) =
                  Cx(&0))
     ==> ?s' C d.
           FINITE s' /\ &0 < d /\
           !x. &1 < x /\ x < &1 + d
               ==> ?z. ((\P. cbd_rs_factor (a P) (b P) (a P) (b P)
                                (Cx(&(ideal_norm (ring_of_integers k) P) rpow
                                    (--x))))
                        family_products z)
                         {P | prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k}) /\ ~(P IN s')} /\
                       norm z <= C`,
  REPEAT GEN_TAC THEN DISCH_THEN RSR_ASSUME THEN
  RSR_STEP []
    (fun v -> [v "k"; v "alpha"; v "beta"; v "s0"; v "xi"; v "xi"; v "U1";
               v "s1"; v "U2"; v "s2"; v "N"; v "a"; v "b"; v "ch"; v "N";
               v "a"; v "b"; v "ch"; v "x1"; v "x2"])
    RS_ZETA_EULER
    (RSR_CHOOSE ["mi"; "dom"; "c"; "d"; "sb"; "Ub"; "y1"; "y2"; "g1"; "g2";
                 "c1"; "c0"]
       (fun th -> let cs = CONJUNCTS th in
                  MAP_EVERY ASSUME_TAC (butlast cs) THEN
                  LABEL_TAC "big" (last cs))) THEN
  (* the forms of the position are orthogonal *)
  SUBGOAL_THEN `spectrum_pairing (k:A ring) s0 (&1) y1 y2 = Cx(&0)`
  ASSUME_TAC THENL
   [RSR_ASM ["y1"; "y2"; "x1"; "x2"] is_imp MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RSR_STEP [RSP_W0_IN_KTYPES; RING_0; RING_1]
    (fun v -> [v "k"; v "alpha"; v "beta"; v "s0"; v "xi"; v "xi"; v "Ub";
               v "sb"; v "Ub"; v "sb";
               `(N:A->bool,a:(A->bool)->complex,b:(A->bool)->complex)`;
               `cbd_weight_type (k:A ring) (&0)`; v "ch";
               `(N:A->bool,a:(A->bool)->complex,b:(A->bool)->complex)`;
               `cbd_weight_type (k:A ring) (&0)`; v "ch"; v "y1"; v "y2";
               v "mi"; v "dom"; v "c"; v "d";
               `ring_0(finite_adele_ring(ring_of_integers (k:A ring)))`;
               `ring_1(finite_adele_ring(ring_of_integers (k:A ring)))`])
    RS_INTEGRAL_BOUNDED
    (X_CHOOSE_THEN `bd:real` (LABEL_TAC "bdh")) THEN
  (* the Casimir eigenvalues of the table, place by place *)
  RSR_STEP [RSP_W0_IN_KTYPES]
    (fun v -> [v "k"; v "alpha"; v "beta"; v "s0"; v "xi"; `&1`; v "U1";
               v "s1";
               `(N:A->bool,a:(A->bool)->complex,b:(A->bool)->complex)`;
               `cbd_weight_type (k:A ring) (&0)`; v "ch"; v "x1"])
    RS_TABLE_CASIMIR_EXISTS
    (X_CHOOSE_THEN `lamw:(A->real)->complex` ASSUME_TAC) THEN
  W(fun gl -> let v = rsr_fv gl in
    MP_TAC(SPECL
     [v "k"; v "alpha"; v "beta"; v "s0"; v "xi"; v "xi"; v "U1"; v "s1";
      v "U2"; v "s2"; v "N"; v "a"; v "b"; v "ch"; v "N"; v "a"; v "b";
      v "ch"; v "lamw"; v "x1"; v "x2"; v "g1"; v "g2"; v "mi"; v "c"]
     RS_ARCH_LOWER_BOUND)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    USE_THEN "big" (MP_TAC o SPEC `x:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lb"))) THEN
  RSR_FINISH);;

remove_type_abbrev "rsr_ad";;
the_interface := cbd_rs_inequality_saved_interface;;
type_invention_error := cbd_rs_inequality_saved_tie;;
