(* ========================================================================= *)
(* The Tate curve at the series level:                                       *)
(* Z[[u,t]] with q = u t, Z[[u,v,s]] with                                    *)
(* q = u v s, XH = (1-u)^2 X and YH = (1-u)^3 Y,                             *)
(*                                                                           *)
(*   monomial embeddings of power series rings are ring monomorphisms        *)
(*   (POWSER_MONOMIAL_EMBEDDING)                                             *)
(*   for series XH, YH, A4, A6 in u, t with the curve equation (I1), the     *)
(*   points P(u), P(v) and P(uv) of Z[[u,v,s]] lie on the curve              *)
(*   (TATE_SERIES_EMBED_CURVE)                                               *)
(*   with the chord rule (I2), both projective addition laws at P(u), P(v)   *)
(*   are proportional to P(uv), through the fraction field of the integral   *)
(*   domain Z[[u,v,s]] (TATE_SERIES_ADD_CROSS)                               *)
(*   the explicit series (X1 and Y1 by the coefficient                       *)
(*   formulas of Silverman's Advanced Topics V.1, A4 = -5 s_3 and            *)
(*   A6 = -(5 s_3 + 7 s_5)/12) have the structural properties assumed        *)
(*   (TATE_SERIES_STRUCTURE)                                                 *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecaddlaws.ml";;
needs "Elliptic/ecmorph.ml";;
needs "Elliptic/ecisog.ml";;
needs "Library/ringtheory_lemmas.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ectateseries_iface = !the_interface;;
let ellport_ectateseries_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Monomial embeddings and the curve at the three points.                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* T0. Monomial embeddings of power series rings.                            *)
(* ------------------------------------------------------------------------- *)

let POWSER_MONOMIAL_EMBEDDING = prove
 (`!(r:A ring) (s:V->bool) (t:W->bool) (f:(V->num)->(W->num)).
        (!m. monomial s m ==> monomial t (f m)) /\
        (!m1 m2. monomial s m1 /\ monomial s m2
                 ==> f(monomial_mul m1 m2) = monomial_mul (f m1) (f m2)) /\
        f monomial_1 = monomial_1 /\
        (!m1 m2. monomial s m1 /\ monomial s m2 /\ f m1 = f m2 ==> m1 = m2)
        ==> ring_monomorphism(powser_ring r s,powser_ring r t)
             (\p n. if ?m. monomial s m /\ f m = n
                    then p(@m. monomial s m /\ f m = n) else ring_0 r)`,
  let cases_tac =
    X_GEN_TAC `n:W->num` THEN
    ASM_CASES_TAC `?m:V->num. monomial s m /\ (f:(V->num)->(W->num)) m = n`
    THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `m:V->num`
        (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)));
      ALL_TAC] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `e = \(p:(V->num)->A) (n:W->num).
          if ?m. monomial s m /\ (f:(V->num)->(W->num)) m = n
          then p(@m. monomial s m /\ f m = n) else ring_0 r` THEN
  SUBGOAL_THEN
   `!(p:(V->num)->A) m. monomial s m
        ==> (e:((V->num)->A)->(W->num)->A) p ((f:(V->num)->(W->num)) m) =
            p m`
  ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(p:(V->num)->A) n.
        ~(?m. monomial s m /\ (f:(V->num)->(W->num)) m = n)
        ==> (e:((V->num)->A)->(W->num)->A) p n = ring_0 r`
  ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ring_monomorphism; ring_homomorphism; RING_CARRIER_POWSER_RING]
  THEN REWRITE_TAC[POWSER_RING_CLAUSES; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]
  THEN CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`x:(V->num)->A`; `y:(V->num)->A`] THEN
    STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `m:V->num` THEN
    ASM_CASES_TAC `monomial (s:V->bool) m` THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `(f:(V->num)->(W->num)) m`) THEN
    ASM_SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:(V->num)->A` THEN STRIP_TAC THEN CONJ_TAC THEN
    cases_tac THEN ASM_SIMP_TAC[RING_0] THEN ASM_MESON_TAC[];
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN cases_tac THEN
    ASM_SIMP_TAC[poly_0; poly_const; COND_ID];
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN cases_tac THEN
    ASM_SIMP_TAC[poly_1; poly_const] THENL
     [ASM_SMT_TAC[MONOMIAL_1];
      COND_CASES_TAC THEN ASM_SMT_TAC[MONOMIAL_1]];
    X_GEN_TAC `x:(V->num)->A` THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN cases_tac THEN
    ASM_SIMP_TAC[poly_neg; RING_NEG_0];
    MAP_EVERY X_GEN_TAC [`x:(V->num)->A`; `y:(V->num)->A`] THEN
    STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN cases_tac THEN
    ASM_SIMP_TAC[poly_add; RING_ADD_LZERO; RING_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:(V->num)->A`; `y:(V->num)->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. (e:((V->num)->A)->(W->num)->A) x n IN ring_carrier r /\
        e y n IN ring_carrier r`
  ASSUME_TAC THENL
   [cases_tac THEN ASM_SIMP_TAC[RING_0]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN cases_tac THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[poly_mul] THENL
   [ALL_TAC;
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`n1:W->num`; `n2:W->num`] THEN STRIP_TAC THEN
    ASM_CASES_TAC
     `?m1:V->num. monomial s m1 /\ (f:(V->num)->(W->num)) m1 = n1`
    THENL [ALL_TAC; ASM_SIMP_TAC[RING_MUL_LZERO]] THEN
    ASM_CASES_TAC
     `?m2:V->num. monomial s m2 /\ (f:(V->num)->(W->num)) m2 = n2`
    THENL [ALL_TAC; ASM_SIMP_TAC[RING_MUL_RZERO]] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `m2:V->num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `m1:V->num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    EXISTS_TAC `monomial_mul (m1:V->num) m2` THEN
    ASM_SIMP_TAC[MONOMIAL_MUL]] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (IMAGE (\(m1,m2). ((f:(V->num)->(W->num)) m1,f m2))
                      {(m1,m2) | monomial_mul m1 m2 = m})
     (\(n1,n2). ring_mul r ((e:((V->num)->A)->(W->num)->A) x n1)
                           (e y n2))` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; PAIR_EQ] THEN
      ASM_SMT_TAC[MONOMIAL_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; o_THM] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `monomial s (p1:V->num) /\ monomial s (p2:V->num)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[MONOMIAL_MUL]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `monomial s (p1:V->num) /\ monomial s (p2:V->num)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[MONOMIAL_MUL]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`n1:W->num`; `n2:W->num`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `?m1:V->num. monomial s m1 /\ (f:(V->num)->(W->num)) m1 = n1`
  THENL [ALL_TAC; ASM_SIMP_TAC[RING_MUL_LZERO]] THEN
  ASM_CASES_TAC `?m2:V->num. monomial s m2 /\ (f:(V->num)->(W->num)) m2 = n2`
  THENL [ALL_TAC; ASM_SIMP_TAC[RING_MUL_RZERO]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m2:V->num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m1:V->num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `monomial_mul (m1:V->num) m2 = m` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[MONOMIAL_MUL] THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: decoded embeddings, curve equations under ring          *)
(* homomorphisms, the product u v, monomials over {0,1} and bounded ones.    *)
(* ------------------------------------------------------------------------- *)

let TSE_DECODED_EMBEDDING = prove
 (`!(r:A ring) (s:V->bool) (t:W->bool) (f:(V->num)->(W->num)) g P.
        (!m. monomial s m ==> monomial t (f m)) /\
        (!m1 m2. monomial s m1 /\ monomial s m2
                 ==> f(monomial_mul m1 m2) = monomial_mul (f m1) (f m2)) /\
        f monomial_1 = monomial_1 /\
        (!m. monomial s m ==> g(f m) = m /\ P(f m)) /\
        (!n. P n ==> monomial s (g n) /\ f(g n) = n)
        ==> ring_monomorphism(powser_ring r s,powser_ring r t)
             (\p n. if P n then p(g n) else ring_0 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `t:W->bool`;
                 `f:(V->num)->(W->num)`] POWSER_MONOMIAL_EMBEDDING) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; MATCH_MP_TAC EQ_IMP] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `p:(V->num)->A` THEN BETA_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:W->num` THEN BETA_TAC THEN
  SUBGOAL_THEN
   `(?m. monomial s m /\ (f:(V->num)->(W->num)) m = n) <=>
    (P:(W->num)->bool) n`
  SUBST1_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN ASM_MESON_TAC[]);;

let TSE_CURVE_HOM = prove
 (`!r r' (h:A->B) x y d a4 a6.
        ring_homomorphism(r,r') h /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ d IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        ring_add r (ring_pow r y 2) (ring_mul r (ring_mul r d x) y) =
        ring_add r (ring_pow r x 3)
          (ring_add r (ring_mul r (ring_mul r a4 (ring_pow r d 4)) x)
                      (ring_mul r a6 (ring_pow r d 6)))
        ==> ring_add r' (ring_pow r' (h y) 2)
                        (ring_mul r' (ring_mul r' (h d) (h x)) (h y)) =
            ring_add r' (ring_pow r' (h x) 3)
              (ring_add r'
                (ring_mul r' (ring_mul r' (h a4) (ring_pow r' (h d) 4)) (h x))
                (ring_mul r' (h a6) (ring_pow r' (h d) 6)))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `h:A->B`) THEN
  FIRST_ASSUM(fun hth -> W(fun (asl,w) ->
    let l,r = dest_eq(lhand w) in
    REWRITE_TAC[RING_HOMOMORPHISM_IMAGE_RULE hth (rand l);
                RING_HOMOMORPHISM_IMAGE_RULE hth (rand r)])));;

let TSE_POLY_VAR_MUL_VAR = prove
 (`!(r:A ring) (i:V) j.
        poly_mul r (poly_var r i) (poly_var r j) =
        \m. if m = monomial_mul (monomial_var i) (monomial_var j)
            then ring_1 r else ring_0 r`,
  (* Library/ringtheory.ml *)
  ACCEPT_TAC POWSER_MUL_VARS);;

let TSE_MONOMIAL_BOUND = prove
 (`!(n:num->num) N. (!k. N <= k ==> n k = 0) ==> monomial (:num) n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MONOMIAL] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{k:num | k < N}` THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; monomial_vars; IN_ELIM_THM] THEN
  ASM_MESON_TAC[NOT_LE]);;

let TSE_MONOMIAL_01 = prove
 (`!m:num->num. monomial {0,1} m <=> !k. 2 <= k ==> m k = 0`,
  GEN_TAC THEN
  REWRITE_TAC[monomial; monomial_vars; SUBSET; IN_ELIM_THM;
              IN_INSERT; NOT_IN_EMPTY] THEN
  EQ_TAC THENL
   [MESON_TAC[ARITH_RULE `2 <= (k:num) ==> ~(k = 0) /\ ~(k = 1)`];
    DISCH_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{0,1}:num->bool` THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; SUBSET; IN_ELIM_THM;
                IN_INSERT; NOT_IN_EMPTY];
    ALL_TAC] THEN
  ASM_MESON_TAC[ARITH_RULE `~((k:num) = 0) /\ ~(k = 1) ==> 2 <= k`]);;

(* ------------------------------------------------------------------------- *)
(* One embedding: (I1) in u, t gives (I1) at the image point, given the      *)
(* properties of the monomial map f, its inverse g on the image P, and e =   *)
(* f(u), the image monomial of u.                                            *)
(* ------------------------------------------------------------------------- *)

let TSE_EMBED_STEP = prove
 (`!(f:(num->num)->(num->num)) g P e R u Du XH YH A4 A6 XH' YH' A4' A6'
   D'.
        (!m. monomial {0,1} m ==> monomial (:num) (f m)) /\
        (!m1 m2. f(monomial_mul m1 m2) = monomial_mul (f m1) (f m2)) /\
        f monomial_1 = monomial_1 /\
        (!m. monomial {0,1} m ==> g(f m) = m /\ P(f m)) /\
        (!n. P n ==> monomial {0,1} (g n) /\ f(g n) = n) /\
        (!n. P n /\ g n 0 = g n 1 <=>
             (!k. 3 <= k ==> n k = 0) /\ n 0 = n 1 /\ n 1 = n 2) /\
        (!n. (!k. 3 <= k ==> n k = 0) /\ n 0 = n 1 /\ n 1 = n 2
             ==> g n = (\i. if i <= 1 then n 0 else 0)) /\
        f(monomial_var 0) = e /\
        R = powser_ring integer_ring (:num) /\
        u = poly_var integer_ring (0:num) /\
        Du = ring_sub R (ring_1 R) u /\
        XH IN ring_carrier(powser_ring integer_ring {0,1}) /\
        YH IN ring_carrier(powser_ring integer_ring {0,1}) /\
        A4 IN ring_carrier(powser_ring integer_ring {0,1}) /\
        A6 IN ring_carrier(powser_ring integer_ring {0,1}) /\
        (!m. ~(A4 m = &0) \/ ~(A6 m = &0)
             ==> m 0 = m 1 /\ !k. 2 <= k ==> m k = 0) /\
        XH' = (\n. if P n then XH(g n) else &0) /\
        YH' = (\n. if P n then YH(g n) else &0) /\
        A4' = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1 /\ m 1 = m 2
                   then A4 (\i. if i <= 1 then m 0 else 0) else &0) /\
        A6' = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1 /\ m 1 = m 2
                   then A6 (\i. if i <= 1 then m 0 else 0) else &0) /\
        D' = ring_sub R (ring_1 R)
               (\n. if n = e then ring_1 integer_ring
                    else ring_0 integer_ring) /\
        ring_add R (ring_pow R YH 2) (ring_mul R (ring_mul R Du XH) YH) =
        ring_add R (ring_pow R XH 3)
          (ring_add R (ring_mul R (ring_mul R A4 (ring_pow R Du 4)) XH)
                      (ring_mul R A6 (ring_pow R Du 6)))
        ==> XH' IN ring_carrier R /\ YH' IN ring_carrier R /\
            A4' IN ring_carrier R /\ A6' IN ring_carrier R /\
            ring_add R (ring_pow R YH' 2)
                       (ring_mul R (ring_mul R D' XH') YH') =
            ring_add R (ring_pow R XH' 3)
              (ring_add R (ring_mul R (ring_mul R A4' (ring_pow R D' 4)) XH')
                          (ring_mul R A6' (ring_pow R D' 6)))`,
  let is_curve th =
    is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "ring_add"
     with Failure _ -> false)
  and aimage_tac =
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num->num` THEN
    BETA_TAC THEN
    ASM_CASES_TAC
     `(!k. 3 <= k ==> (n:num->num) k = 0) /\ n 0 = n 1 /\ n 1 = n 2` THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `(P:(num->num)->bool) n /\
        (g:(num->num)->(num->num)) n = (\i. if i <= 1 then n 0 else 0)`
      (fun th -> REWRITE_TAC[th]) THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]];
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_SMT_TAC[]] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o check
     (fun th -> is_eq(concl th) && lhs(concl th) = v)))
   [`R:((num->num)->int)ring`; `u:(num->num)->int`] THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[POWSER_RING_CLAUSES] o
                check is_curve) THEN
  SUBGOAL_THEN
   `Du = ring_sub (powser_ring integer_ring {0,1})
           (ring_1 (powser_ring integer_ring {0,1}))
           (poly_var integer_ring 0)`
  (fun th -> FIRST_X_ASSUM(K ALL_TAC o check
     (fun th' -> is_eq(concl th') && lhs(concl th') = `Du:(num->num)->int`))
   THEN ASSUME_TAC th) THENL
   [ASM_REWRITE_TAC[POWSER_RING_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `Du IN ring_carrier(powser_ring integer_ring {0,1})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1; POWSER_VAR; IN_INSERT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?h:((num->num)->int)->((num->num)->int).
        ring_homomorphism(powser_ring integer_ring {0,1},
                          powser_ring integer_ring (:num)) h /\
        h XH = XH' /\ h YH = YH' /\ h A4 = A4' /\ h A6 = A6' /\ h Du = D'`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `{0,1}:num->bool`; `(:num)`;
                   `f:(num->num)->(num->num)`; `g:(num->num)->(num->num)`;
                   `P:(num->num)->bool`] TSE_DECODED_EMBEDDING) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_monomorphism]) THEN
    ABBREV_TAC
     `h = \(p:(num->num)->int) n.
            if (P:(num->num)->bool) n then p((g:(num->num)->(num->num)) n)
            else ring_0 integer_ring` THEN
    DISCH_TAC THEN EXISTS_TAC `h:((num->num)->int)->((num->num)->int)` THEN
    SUBGOAL_THEN
     `!p:(num->num)->int.
          h p = (\n. if (P:(num->num)->bool) n
                     then p((g:(num->num)->(num->num)) n) else &0)`
    ASSUME_TAC THENL
     [EXPAND_TAC "h" THEN REWRITE_TAC[INTEGER_RING]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      aimage_tac; aimage_tac; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check
     (fun th -> is_eq(concl th) && lhs(concl th) = `Du:(num->num)->int`)) THEN
    FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
      MATCH_MP RING_HOMOMORPHISM_1 th; RING_1; POWSER_VAR; IN_INSERT]) THEN
    ASM_REWRITE_TAC[poly_var; INTEGER_RING] THEN
    AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num->num` THEN
    BETA_TAC THEN
    SUBGOAL_THEN `monomial {0,1} (monomial_var 0:num->num)` ASSUME_TAC THENL
     [REWRITE_TAC[MONOMIAL_VAR; IN_INSERT]; ALL_TAC] THEN
    ASM_CASES_TAC `(P:(num->num)->bool) n` THEN ASM_REWRITE_TAC[] THENL
     [AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[];
      COND_CASES_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
     (fun th -> is_eq(concl th) && rhs(concl th) = v)))
   [`XH':(num->num)->int`; `YH':(num->num)->int`; `A4':(num->num)->int`;
    `A6':(num->num)->int`; `D':(num->num)->int`] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_X_ASSUM MATCH_MP_TAC THEN
                           FIRST_ASSUM ACCEPT_TAC) THEN
  FIRST_X_ASSUM(K ALL_TAC o check
     (fun th -> is_eq(concl th) && lhs(concl th) = `Du:(num->num)->int`)) THEN
  MATCH_MP_TAC TSE_CURVE_HOM THEN
  EXISTS_TAC `powser_ring integer_ring {0,1}` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_REWRITE_TAC[POWSER_RING_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* T2a. The curve equation at P(u), P(v) and P(uv).                          *)
(* ------------------------------------------------------------------------- *)

let TATE_SERIES_EMBED_CURVE = prove
 (`!R u v Du Dv Dw XH YH A4 A6 XHu XHv XHw YHu YHv YHw A43 A63.
        R = powser_ring integer_ring (:num) /\
        u = poly_var integer_ring (0:num) /\
        v = poly_var integer_ring (1:num) /\
        Du = ring_sub R (ring_1 R) u /\
        Dv = ring_sub R (ring_1 R) v /\
        Dw = ring_sub R (ring_1 R) (ring_mul R u v) /\
        XH IN ring_carrier R /\ YH IN ring_carrier R /\
        A4 IN ring_carrier R /\ A6 IN ring_carrier R /\
        (!m. ~(XH m = &0) \/ ~(YH m = &0) ==> !k. 2 <= k ==> m k = 0) /\
        (!m. ~(A4 m = &0) \/ ~(A6 m = &0)
             ==> m 0 = m 1 /\ !k. 2 <= k ==> m k = 0) /\
        (!a. XH (\i. if i = 0 then a else 0) = if a = 1 then &1 else &0) /\
        (!a. YH (\i. if i = 0 then a else 0) = if a = 2 then &1 else &0) /\
        A4 (\i. 0) = &0 /\ A6 (\i. 0) = &0 /\
        A6 (\i. if i <= 1 then 1 else 0) = -- &1 /\
        XHu = (\m:num->num.
                if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
              then XH (\i. if i = 0 then m 0 else if i = 1 then m 2 else 0)
                else &0) /\
        XHv = (\m:num->num.
                if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
              then XH (\i. if i = 0 then m 1 else if i = 1 then m 2 else 0)
                else &0) /\
        XHw = (\m:num->num.
                if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1
              then XH (\i. if i = 0 then m 0 else if i = 1 then m 2 else 0)
                else &0) /\
        YHu = (\m:num->num.
                if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
              then YH (\i. if i = 0 then m 0 else if i = 1 then m 2 else 0)
                else &0) /\
        YHv = (\m:num->num.
                if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
              then YH (\i. if i = 0 then m 1 else if i = 1 then m 2 else 0)
                else &0) /\
        YHw = (\m:num->num.
                if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1
              then YH (\i. if i = 0 then m 0 else if i = 1 then m 2 else 0)
                else &0) /\
        A43 = (\m:num->num.
                if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1 /\ m 1 = m 2
                then A4 (\i. if i <= 1 then m 0 else 0) else &0) /\
        A63 = (\m:num->num.
                if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1 /\ m 1 = m 2
                then A6 (\i. if i <= 1 then m 0 else 0) else &0) /\
        ring_add R (ring_pow R YH 2) (ring_mul R (ring_mul R Du XH) YH) =
        ring_add R (ring_pow R XH 3)
          (ring_add R (ring_mul R (ring_mul R A4 (ring_pow R Du 4)) XH)
                      (ring_mul R A6 (ring_pow R Du 6)))
        ==> XHu IN ring_carrier R /\ XHv IN ring_carrier R /\
            XHw IN ring_carrier R /\ YHu IN ring_carrier R /\
            YHv IN ring_carrier R /\ YHw IN ring_carrier R /\
            A43 IN ring_carrier R /\ A63 IN ring_carrier R /\
            ring_add R (ring_pow R YHu 2)
                       (ring_mul R (ring_mul R Du XHu) YHu) =
            ring_add R (ring_pow R XHu 3)
              (ring_add R (ring_mul R (ring_mul R A43 (ring_pow R Du 4)) XHu)
                          (ring_mul R A63 (ring_pow R Du 6))) /\
            ring_add R (ring_pow R YHv 2)
                       (ring_mul R (ring_mul R Dv XHv) YHv) =
            ring_add R (ring_pow R XHv 3)
              (ring_add R (ring_mul R (ring_mul R A43 (ring_pow R Dv 4)) XHv)
                          (ring_mul R A63 (ring_pow R Dv 6))) /\
            ring_add R (ring_pow R YHw 2)
                       (ring_mul R (ring_mul R Dw XHw) YHw) =
            ring_add R (ring_pow R XHw 3)
              (ring_add R (ring_mul R (ring_mul R A43 (ring_pow R Dw 4)) XHw)
                          (ring_mul R A63 (ring_pow R Dw 6)))`,
  let mon_tac =
    REWRITE_TAC[TSE_MONOMIAL_01; FUN_EQ_THM; monomial_mul; monomial_1;
                monomial_var; ARITH_EQ] THEN
    REPEAT STRIP_TAC THEN TRY EQ_TAC THEN REPEAT STRIP_TAC THEN
    TRY(MATCH_MP_TAC TSE_MONOMIAL_BOUND THEN EXISTS_TAC `3:num` THEN
        REPEAT STRIP_TAC THEN BETA_TAC) THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH_EQ]) THEN
    TRY ASM_ARITH_TAC THEN
    ASM_MESON_TAC[ARITH_RULE `~((x:num) = 0) /\ ~(x = 1) ==> 2 <= x`;
                  ARITH_RULE `~((x:num) = 0) /\ ~(x = 1) /\ ~(x = 2)
                              ==> 3 <= x`] in
  let step_tac fs gs ps es xs ys ds =
    MP_TAC(BETA_RULE(ISPECL
     [fs; gs; ps; es; `R:((num->num)->int)ring`; `u:(num->num)->int`;
      `Du:(num->num)->int`; `XH:(num->num)->int`; `YH:(num->num)->int`;
      `A4:(num->num)->int`; `A6:(num->num)->int`; xs; ys;
      `A43:(num->num)->int`; `A63:(num->num)->int`; ds] TSE_EMBED_STEP)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(ASM_REWRITE_TAC[poly_var] THEN NO_TAC) THEN
      TRY(ASM_REWRITE_TAC[POWSER_RING_CLAUSES; TSE_POLY_VAR_MUL_VAR] THEN
          NO_TAC) THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC)) THEN mon_tac;
      STRIP_TAC] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p:(num->num)->int.
        p IN ring_carrier R /\ (!m. ~(p m = &0) ==> !k. 2 <= k ==> m k = 0)
        ==> p IN ring_carrier(powser_ring integer_ring {0,1})`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM; TSE_MONOMIAL_01;
                    INTEGER_RING; IN_UNIV] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `XH IN ring_carrier(powser_ring integer_ring {0,1}) /\
    YH IN ring_carrier(powser_ring integer_ring {0,1}) /\
    A4 IN ring_carrier(powser_ring integer_ring {0,1}) /\
    A6 IN ring_carrier(powser_ring integer_ring {0,1})`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  step_tac
   `\m:num->num. \i:num. if i = 0 then m 0 else if i = 1 then m 1
                         else if i = 2 then m 1 else 0`
   `\n:num->num. \i:num. if i = 0 then n 0 else if i = 1 then n 2 else 0`
   `\n:num->num. (!k. 3 <= k ==> n k = 0) /\ n 1 = n 2`
   `monomial_var 0:num->num`
   `XHu:(num->num)->int` `YHu:(num->num)->int` `Du:(num->num)->int` THEN
  step_tac
   `\m:num->num. \i:num. if i = 0 then m 1 else if i = 1 then m 0
                         else if i = 2 then m 1 else 0`
   `\n:num->num. \i:num. if i = 0 then n 1 else if i = 1 then n 2 else 0`
   `\n:num->num. (!k. 3 <= k ==> n k = 0) /\ n 0 = n 2`
   `monomial_var 1:num->num`
   `XHv:(num->num)->int` `YHv:(num->num)->int` `Dv:(num->num)->int` THEN
  step_tac
   `\m:num->num. \i:num. if i = 0 then m 0 else if i = 1 then m 0
                         else if i = 2 then m 1 else 0`
   `\n:num->num. \i:num. if i = 0 then n 0 else if i = 1 then n 2 else 0`
   `\n:num->num. (!k. 3 <= k ==> n k = 0) /\ n 0 = n 1`
   `monomial_mul (monomial_var 0) (monomial_var 1):num->num`
   `XHw:(num->num)->int` `YHw:(num->num)->int` `Dw:(num->num)->int` THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The structure of the explicit series.                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Series in the variables 0, 1 of powser_ring integer_ring (:num): the      *)
(* carrier of powser_ring integer_ring {0,1} by supports, the ring           *)
(* operations of powser_ring r s do not depend on s, and products vanish at  *)
(* the monomials with m v = 0 when one factor does.                          *)
(* ------------------------------------------------------------------------- *)

let TSS_IN_POWSER_01 = prove
 (`!p:(num->num)->int.
        p IN ring_carrier(powser_ring integer_ring {0,1}) <=>
        !m. ~(p m = &0) ==> !k. 2 <= k ==> m k = 0`,
  REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM; INTEGER_RING; IN_UNIV;
              TSE_MONOMIAL_01] THEN
  MESON_TAC[]);;

let TSS_POWSER_RING_OPS = prove
 (`!(r:A ring) (s:V->bool) t.
        ring_0 (powser_ring r s) = ring_0 (powser_ring r t) /\
        ring_1 (powser_ring r s) = ring_1 (powser_ring r t) /\
        ring_neg (powser_ring r s) = ring_neg (powser_ring r t) /\
        ring_add (powser_ring r s) = ring_add (powser_ring r t) /\
        ring_sub (powser_ring r s) = ring_sub (powser_ring r t) /\
        ring_mul (powser_ring r s) = ring_mul (powser_ring r t) /\
        ring_pow (powser_ring r s) = ring_pow (powser_ring r t)`,
  REWRITE_TAC[POWSER_RING_CLAUSES]);;

let TSS_POLY_MUL_VANISH = prove
 (`!r (p:(V->num)->A) q (v:V) m.
        (!n. p n IN ring_carrier r) /\
        (!n. n v = 0 ==> q n = ring_0 r) /\ m v = 0
        ==> poly_mul r p q m = ring_0 r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_mul] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN
  REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`m1:V->num`; `m2:V->num`] THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(m2:V->num) v = 0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o C AP_THM `v:V` o check (is_eq o concl)) THEN
    ASM_REWRITE_TAC[monomial_mul] THEN ARITH_TAC;
    ASM_SIMP_TAC[RING_MUL_RZERO]]);;

let TSS_MUL_VANISH_1 = prove
 (`!(p:(num->num)->int) q m.
        (!n. n 1 = 0 ==> q n = &0) /\ m 1 = 0
        ==> poly_mul integer_ring p q m = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `p:(num->num)->int`;
                 `q:(num->num)->int`; `1:num`; `m:num->num`]
    TSS_POLY_MUL_VANISH) THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV]);;

let TSS_MONO_U_EQ = prove
 (`!a b. (\i:num. if i = 0 then a else 0) = (\i. if i = 0 then b else 0) <=>
         a = b`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o C AP_THM `0:num`) THEN REWRITE_TAC[];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* XH = u + (1-u)^2 X1 and YH = u^2 + (1-u)^3 Y1 for series X1, Y1 in the    *)
(* variables 0, 1 without t^0 terms: series in the variables 0, 1 with t^0   *)
(* terms u and u^2.                                                          *)
(* ------------------------------------------------------------------------- *)

let TSS_XHYH_SERIES = prove
 (`!R u Du X1 Y1 XH YH.
        R = powser_ring integer_ring (:num) /\
        u = poly_var integer_ring (0:num) /\
        Du = ring_sub R (ring_1 R) u /\
        X1 IN ring_carrier(powser_ring integer_ring {0,1}) /\
        Y1 IN ring_carrier(powser_ring integer_ring {0,1}) /\
        (!m. m 1 = 0 ==> X1 m = &0) /\ (!m. m 1 = 0 ==> Y1 m = &0) /\
        XH = ring_add R u (ring_mul R (ring_pow R Du 2) X1) /\
        YH = ring_add R (ring_pow R u 2) (ring_mul R (ring_pow R Du 3) Y1)
        ==> XH IN ring_carrier(powser_ring integer_ring {0,1}) /\
            YH IN ring_carrier(powser_ring integer_ring {0,1}) /\
            (!a. XH (\i. if i = 0 then a else 0) =
                 if a = 1 then &1 else &0) /\
            (!a. YH (\i. if i = 0 then a else 0) =
                 if a = 2 then &1 else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `poly_var integer_ring (0:num) IN
                ring_carrier(powser_ring integer_ring {0,1})` ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_VAR; IN_INSERT]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ISPECL [`integer_ring`; `(:num)`; `{0:num,1}`]
                  TSS_POWSER_RING_OPS] THEN RING_CARRIER_TAC;
    REWRITE_TAC[ISPECL [`integer_ring`; `(:num)`; `{0:num,1}`]
                  TSS_POWSER_RING_OPS] THEN RING_CARRIER_TAC;
    ALL_TAC; ALL_TAC] THEN
  GEN_TAC THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; poly_add; POLY_POW_ALT;
              POLY_RING_VAR_POW] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TSS_MUL_VANISH_1 o
    find_term (can (term_match []
      `poly_mul integer_ring (p:(num->num)->int) q (m:num->num)`)) o snd) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_THEN SUBST1_TAC]) THEN
  REWRITE_TAC[poly_var; monomial_var; TSS_MONO_U_EQ; INTEGER_RING;
              INT_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* T3. The explicit series.                                                  *)
(* ------------------------------------------------------------------------- *)

let TATE_SERIES_STRUCTURE = prove
 (`!R u Du X1 Y1 A4 A6 XH YH.
        R = powser_ring integer_ring (:num) /\
        u = poly_var integer_ring (0:num) /\
        Du = ring_sub R (ring_1 R) u /\
        X1 = (\m:num->num.
                if (!k. 2 <= k ==> m k = 0) /\ 1 <= m 1
                then isum {d | d divides m 1}
                       (\d. &d * ((if m 0 = m 1 + d then &1 else &0) +
                                  (if m 0 + d = m 1 then &1 else &0) -
                                  (if m 0 = m 1 then &2 else &0)))
                else &0) /\
        Y1 = (\m:num->num.
                if (!k. 2 <= k ==> m k = 0) /\ 1 <= m 1
                then isum {d | d divides m 1}
                       (\d. (if m 0 = m 1 + d then &(binom(d,2)) else &0) -
                            (if m 0 + d = m 1 then &(binom(d + 1,2))
                             else &0) +
                            (if m 0 = m 1 then &d else &0))
                else &0) /\
        A4 = (\m:num->num.
                if (!k. 2 <= k ==> m k = 0) /\ 1 <= m 1 /\ m 0 = m 1
                then --(&5 * isum {d | d divides m 1} (\d. &d pow 3))
                else &0) /\
        A6 = (\m:num->num.
                if (!k. 2 <= k ==> m k = 0) /\ 1 <= m 1 /\ m 0 = m 1
                then --(isum {d | d divides m 1}
                          (\d. (&5 * &d pow 3 + &7 * &d pow 5) div &12))
                else &0) /\
        XH = ring_add R u (ring_mul R (ring_pow R Du 2) X1) /\
        YH = ring_add R (ring_pow R u 2) (ring_mul R (ring_pow R Du 3) Y1)
        ==> XH IN ring_carrier R /\ YH IN ring_carrier R /\
            A4 IN ring_carrier R /\ A6 IN ring_carrier R /\
            (!m. ~(XH m = &0) \/ ~(YH m = &0) ==> !k. 2 <= k ==> m k = 0) /\
            (!m. ~(A4 m = &0) \/ ~(A6 m = &0)
                 ==> m 0 = m 1 /\ !k. 2 <= k ==> m k = 0) /\
            (!a. XH (\i. if i = 0 then a else 0) = if a = 1 then &1 else &0) /\
            (!a. YH (\i. if i = 0 then a else 0) = if a = 2 then &1 else &0) /\
            A4 (\i. 0) = &0 /\ A6 (\i. 0) = &0 /\
            A6 (\i. if i <= 1 then 1 else 0) = -- &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["R"; "u"; "Du"; "X1"; "Y1"; "A4"; "A6"; "XH"; "YH"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `(!m. ~((X1:(num->num)->int) m = &0)
         ==> (!k. 2 <= k ==> m k = 0) /\ 1 <= m 1) /\
    (!m. ~((Y1:(num->num)->int) m = &0)
         ==> (!k. 2 <= k ==> m k = 0) /\ 1 <= m 1) /\
    (!m. ~((A4:(num->num)->int) m = &0) \/ ~((A6:(num->num)->int) m = &0)
         ==> m 0 = m 1 /\ !k. 2 <= k ==> m k = 0)`
  (LABEL_TAC "supp") THENL
   [MAP_EVERY (fun s -> USE_THEN s SUBST1_TAC) ["X1"; "Y1"; "A4"; "A6"] THEN
    REPEAT CONJ_TAC THEN GEN_TAC THEN REWRITE_TAC[] THENL
     [COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      ASM_CASES_TAC
       `(!k. 2 <= k ==> (m:num->num) k = 0) /\ 1 <= m 1 /\ m 0 = m 1` THEN
      ASM_REWRITE_TAC[]];
    REMOVE_THEN "X1" (K ALL_TAC) THEN REMOVE_THEN "Y1" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `X1 IN ring_carrier(powser_ring integer_ring {0,1}) /\
    Y1 IN ring_carrier(powser_ring integer_ring {0,1}) /\
    A4 IN ring_carrier(powser_ring integer_ring {0,1}) /\
    A6 IN ring_carrier(powser_ring integer_ring {0,1}) /\
    (!m. m 1 = 0 ==> (X1:(num->num)->int) m = &0) /\
    (!m. m 1 = 0 ==> (Y1:(num->num)->int) m = &0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[TSS_IN_POWSER_01] THEN USE_THEN "supp" MP_TAC THEN
    MESON_TAC[ARITH_RULE `~(1 <= 0)`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`R:((num->num)->int)ring`; `u:(num->num)->int`;
                `Du:(num->num)->int`; `X1:(num->num)->int`;
                `Y1:(num->num)->int`; `XH:(num->num)->int`;
                `YH:(num->num)->int`] TSS_XHYH_SERIES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["XH01"; "YH01"; "XH0"; "YH0"] (CONJUNCTS th))) THEN
  REMOVE_THEN "XH" (K ALL_TAC) THEN REMOVE_THEN "YH" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!p:(num->num)->int.
        p IN ring_carrier(powser_ring integer_ring {0,1})
        ==> p IN ring_carrier R`
  (LABEL_TAC "mono") THENL
   [USE_THEN "R" SUBST1_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC POWSER_RING_MONO THEN EXISTS_TAC `{0:num,1}` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "mono" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "mono" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "mono" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "mono" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "XH01" (MP_TAC o REWRITE_RULE[TSS_IN_POWSER_01]) THEN
    USE_THEN "YH01" (MP_TAC o REWRITE_RULE[TSS_IN_POWSER_01]) THEN
    MESON_TAC[];
    USE_THEN "supp" (ACCEPT_TAC o CONJUNCT2 o CONJUNCT2);
    USE_THEN "XH0" ACCEPT_TAC;
    USE_THEN "YH0" ACCEPT_TAC;
    USE_THEN "A4" SUBST1_TAC THEN REWRITE_TAC[ARITH];
    USE_THEN "A6" SUBST1_TAC THEN REWRITE_TAC[ARITH];
    USE_THEN "A6" SUBST1_TAC THEN REWRITE_TAC[ARITH] THEN
    SIMP_TAC[ARITH_RULE `2 <= k ==> ~(k <= 1)`] THEN
    REWRITE_TAC[DIVIDES_ONE; SING_GSPEC; ISUM_SING] THEN
    CONV_TAC INT_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The addition laws at the series level.                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Tactic tools: label the conjuncts of a hypothesis; keep only the          *)
(* labelled equations among the assumptions (before RING_TAC).               *)
(* ------------------------------------------------------------------------- *)

let TSA_LABELS (names:string list) (th:thm) : tactic =
  EVERY (map2 LABEL_TAC names (CONJUNCTS th));;

let TSA_KEEP_TAC (ls:string list) : tactic =
  fun (asl,w as g) -> KEEP_EQS_TAC (map (fun l -> concl(assoc l asl)) ls) g;;

(* ------------------------------------------------------------------------- *)
(* Over a field: the point (X/D^2, Y/D^3) of y^2 + x y = x^3 + a4 x + a6 for *)
(* a cleared curve equation, and the chord rule from (I2a), (I2b).           *)
(* ------------------------------------------------------------------------- *)

let TSA_FIELD_POINT = prove
 (`!(f:A ring) a4 a6 XU YU DU.
        field f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        XU IN ring_carrier f /\ YU IN ring_carrier f /\
        DU IN ring_carrier f /\ ~(DU = ring_0 f) /\
        ~(ec_disc(f,ring_1 f,ring_0 f,ring_0 f,a4,a6) = ring_0 f) /\
        ring_add f (ring_pow f YU 2) (ring_mul f (ring_mul f DU XU) YU) =
        ring_add f (ring_pow f XU 3)
          (ring_add f (ring_mul f (ring_mul f a4 (ring_pow f DU 4)) XU)
                      (ring_mul f a6 (ring_pow f DU 6)))
        ==> SOME(ring_mul f XU (ring_pow f (ring_inv f DU) 2),
                 ring_mul f YU (ring_pow f (ring_inv f DU) 3)) IN
            ec_points(f,ring_1 f,ring_0 f,ring_0 f,a4,a6)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN] THEN
  ASM_SIMP_TAC[EC_POINTS_NONSINGULAR; ec_nonsingular; RING_0; RING_1] THEN
  REWRITE_TAC[ec_curve] THEN
  MP_TAC(ISPECL [`f:A ring`; `DU:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_inv f DU IN ring_carrier (f:A ring)` MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv f DU:A`,`e:A`) THEN REPEAT STRIP_TAC THENL
   [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_TAC]);;

let TSA_FIELD_CHORD = prove
 (`!(f:A ring) a4 a6 XU YU XV YV XW YW DU DV DW Nx Ny Sx Mx.
        field f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        XU IN ring_carrier f /\ YU IN ring_carrier f /\
        XV IN ring_carrier f /\ YV IN ring_carrier f /\
        XW IN ring_carrier f /\ YW IN ring_carrier f /\
        DU IN ring_carrier f /\ DV IN ring_carrier f /\ DW IN ring_carrier f /\
        ~(DU = ring_0 f) /\ ~(DV = ring_0 f) /\ ~(DW = ring_0 f) /\
        ~(Nx = ring_0 f) /\
        Nx = ring_sub f (ring_mul f XV (ring_pow f DU 2))
                        (ring_mul f XU (ring_pow f DV 2)) /\
        Ny = ring_sub f (ring_mul f YV (ring_pow f DU 3))
                        (ring_mul f YU (ring_pow f DV 3)) /\
        Sx = ring_add f
              (ring_mul f XW
                 (ring_mul f (ring_pow f DU 2) (ring_pow f DV 2)))
              (ring_add f
                (ring_mul f XU
                   (ring_mul f (ring_pow f DW 2) (ring_pow f DV 2)))
                (ring_mul f XV
                   (ring_mul f (ring_pow f DW 2) (ring_pow f DU 2)))) /\
        Mx = ring_sub f (ring_mul f (ring_mul f YU XV) DV)
                        (ring_mul f (ring_mul f YV XU) DU) /\
        ring_mul f (ring_mul f Sx Nx) Nx =
        ring_mul f (ring_pow f DW 2)
          (ring_add f (ring_pow f Ny 2)
                      (ring_mul f (ring_mul f Ny Nx) (ring_mul f DU DV))) /\
        ring_mul f (ring_mul f YW Nx) (ring_mul f DU DV) =
        ring_sub f
          (ring_neg f (ring_mul f (ring_mul f (ring_add f Ny
             (ring_mul f Nx (ring_mul f DU DV))) XW) DW))
          (ring_mul f Mx (ring_pow f DW 3))
        ==> ec_add(f,ring_1 f,ring_0 f,ring_0 f,a4,a6)
              (SOME(ring_mul f XU (ring_pow f (ring_inv f DU) 2),
                    ring_mul f YU (ring_pow f (ring_inv f DU) 3)))
              (SOME(ring_mul f XV (ring_pow f (ring_inv f DV) 2),
                    ring_mul f YV (ring_pow f (ring_inv f DV) 3))) =
            SOME(ring_mul f XW (ring_pow f (ring_inv f DW) 2),
                 ring_mul f YW (ring_pow f (ring_inv f DW) 3))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(TSA_LABELS
   ["fld"; "a4"; "a6"; "xu"; "yu"; "xv"; "yv"; "xw"; "yw"; "du"; "dv"; "dw";
    "du0"; "dv0"; "dw0"; "nx0"; "NX"; "NY"; "SX"; "MX"; "I2A"; "I2B"]) THEN
  SUBGOAL_THEN `(Nx:A) IN ring_carrier f /\ (Ny:A) IN ring_carrier f /\
                (Sx:A) IN ring_carrier f /\ (Mx:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l SUBST1_TAC) ["NX"; "NY"; "SX"; "MX"] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv f DU IN ring_carrier f /\ ring_inv f DV IN ring_carrier f /\
    ring_inv f DW IN ring_carrier f /\ ring_inv f Nx IN ring_carrier f /\
    ring_mul f DU (ring_inv f DU) = ring_1 f /\
    ring_mul f DV (ring_inv f DV) = ring_1 f /\
    ring_mul f DW (ring_inv f DW) = ring_1 f /\
    ring_mul f Nx (ring_inv f Nx) = ring_1 (f:A ring)`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC RING_INV) THEN
    TRY(MATCH_MP_TAC FIELD_MUL_RINV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`ring_inv f Nx:A`,`en:A`) THEN
  SPEC_TAC(`ring_inv f DW:A`,`ew:A`) THEN
  SPEC_TAC(`ring_inv f DV:A`,`ev:A`) THEN
  SPEC_TAC(`ring_inv f DU:A`,`eu:A`) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(TSA_LABELS
   ["eu"; "ev"; "ew"; "en"; "EU"; "EV"; "EW"; "EN"]) THEN
  REWRITE_TAC[ec_add] THEN
  SUBGOAL_THEN
   `~(ring_mul f XU (ring_pow f eu 2) = ring_mul f XV (ring_pow f (ev:A) 2))`
  (LABEL_TAC "neq") THENL
   [DISCH_THEN(LABEL_TAC "eq") THEN REMOVE_THEN "nx0" MP_TAC THEN
    REWRITE_TAC[] THEN TSA_KEEP_TAC ["NX"; "EU"; "EV"; "eq"] THEN RING_TAC;
    ALL_TAC] THEN
  USE_THEN "neq" (fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `ring_div f
     (ring_sub f (ring_mul f YV (ring_pow f ev 3))
                 (ring_mul f YU (ring_pow f eu 3)))
     (ring_sub f (ring_mul f XV (ring_pow f ev 2))
                 (ring_mul f XU (ring_pow f eu 2))) =
    ring_mul f Ny (ring_mul f eu (ring_mul f ev (en:A)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_div] THEN
    SUBGOAL_THEN
     `ring_inv f (ring_sub f (ring_mul f XV (ring_pow f ev 2))
                             (ring_mul f XU (ring_pow f eu 2))) =
      ring_mul f en (ring_mul f (ring_pow f DU 2) (ring_pow f (DV:A) 2))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_RINV_UNIQUE THEN REPEAT CONJ_TAC THENL
       [RING_CARRIER_TAC; RING_CARRIER_TAC;
        TSA_KEEP_TAC ["NX"; "EU"; "EV"; "EN"] THEN RING_TAC];
      TSA_KEEP_TAC ["NY"; "EU"; "EV"] THEN RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub f
     (ring_add f
       (ring_pow f (ring_mul f Ny (ring_mul f eu (ring_mul f ev en))) 2)
       (ring_mul f (ring_1 f)
         (ring_mul f Ny (ring_mul f eu (ring_mul f ev en)))))
     (ring_add f (ring_0 f)
       (ring_add f (ring_mul f XU (ring_pow f eu 2))
                   (ring_mul f XV (ring_pow f ev 2)))) =
    ring_mul f XW (ring_pow f (ew:A) 2)`
  (LABEL_TAC "X3") THENL
   [TSA_KEEP_TAC ["SX"; "I2A"; "EU"; "EV"; "EW"; "EN"] THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub f (ring_mul f YU (ring_pow f eu 3))
     (ring_mul f (ring_mul f Ny (ring_mul f eu (ring_mul f ev en)))
                 (ring_mul f XU (ring_pow f eu 2))) =
    ring_mul f Mx (ring_mul f eu (ring_mul f ev (en:A)))`
  (LABEL_TAC "Y3A") THENL
   [TSA_KEEP_TAC ["MX"; "NY"; "NX"; "EU"; "EV"; "EN"] THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    RING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  USE_THEN "X3" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "Y3A" (fun th -> REWRITE_TAC[th]) THEN
  TSA_KEEP_TAC ["I2B"; "EU"; "EV"; "EW"; "EN"] THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Over a field: both projective addition laws at the triples of P(u) and    *)
(* P(v) are proportional to the triple of P(uv). TSA_LAW_TAC proves the      *)
(* law facts used (carriers, bidegree (2,2), the sum) for one of the laws.   *)
(* ------------------------------------------------------------------------- *)

let TSA_LAW_TAC (car:thm) (hom:thm) (sum:thm) : tactic =
  let pts = [`ring_mul (f:A ring) XU (ring_pow f eu 2)`;
             `ring_mul (f:A ring) YU (ring_pow f eu 3)`; `ring_1 (f:A ring)`;
             `ring_mul (f:A ring) XV (ring_pow f ev 2)`;
             `ring_mul (f:A ring) YV (ring_pow f ev 3)`; `ring_1 (f:A ring)`]
  and crv = [`f:A ring`; `ring_1 (f:A ring)`; `ring_0 (f:A ring)`;
             `ring_0 (f:A ring)`; `a4:A`; `a6:A`] in
  SUBGOAL_THEN `X0 IN ring_carrier f /\ Y0 IN ring_carrier f /\
                Z0 IN ring_carrier (f:A ring)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL (crv @ pts @ [`X0:A`; `Y0:A`; `Z0:A`]) car) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_0; RING_1] THEN REPEAT CONJ_TAC THEN
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC hom THEN ASM_REWRITE_TAC[RING_0; RING_1] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    DISCH_TAC THEN MATCH_MP_TAC sum THEN
    ASM_REWRITE_TAC[ec_proj; RING_0; RING_1]];;

let TSA_FIELD_CROSS = prove
 (`!(f:A ring) a4 a6 XU YU XV YV XW YW DU DV DW Nx Ny Sx Mx L X Y Z.
        field f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        XU IN ring_carrier f /\ YU IN ring_carrier f /\
        XV IN ring_carrier f /\ YV IN ring_carrier f /\
        XW IN ring_carrier f /\ YW IN ring_carrier f /\
        DU IN ring_carrier f /\ DV IN ring_carrier f /\ DW IN ring_carrier f /\
        ~(DU = ring_0 f) /\ ~(DV = ring_0 f) /\ ~(DW = ring_0 f) /\
        ~(Nx = ring_0 f) /\
        ~(ec_disc(f,ring_1 f,ring_0 f,ring_0 f,a4,a6) = ring_0 f) /\
        Nx = ring_sub f (ring_mul f XV (ring_pow f DU 2))
                        (ring_mul f XU (ring_pow f DV 2)) /\
        Ny = ring_sub f (ring_mul f YV (ring_pow f DU 3))
                        (ring_mul f YU (ring_pow f DV 3)) /\
        Sx = ring_add f
              (ring_mul f XW
                 (ring_mul f (ring_pow f DU 2) (ring_pow f DV 2)))
              (ring_add f
                (ring_mul f XU
                   (ring_mul f (ring_pow f DW 2) (ring_pow f DV 2)))
                (ring_mul f XV
                   (ring_mul f (ring_pow f DW 2) (ring_pow f DU 2)))) /\
        Mx = ring_sub f (ring_mul f (ring_mul f YU XV) DV)
                        (ring_mul f (ring_mul f YV XU) DU) /\
        ring_add f (ring_pow f YU 2) (ring_mul f (ring_mul f DU XU) YU) =
        ring_add f (ring_pow f XU 3)
          (ring_add f (ring_mul f (ring_mul f a4 (ring_pow f DU 4)) XU)
                      (ring_mul f a6 (ring_pow f DU 6))) /\
        ring_add f (ring_pow f YV 2) (ring_mul f (ring_mul f DV XV) YV) =
        ring_add f (ring_pow f XV 3)
          (ring_add f (ring_mul f (ring_mul f a4 (ring_pow f DV 4)) XV)
                      (ring_mul f a6 (ring_pow f DV 6))) /\
        ring_add f (ring_pow f YW 2) (ring_mul f (ring_mul f DW XW) YW) =
        ring_add f (ring_pow f XW 3)
          (ring_add f (ring_mul f (ring_mul f a4 (ring_pow f DW 4)) XW)
                      (ring_mul f a6 (ring_pow f DW 6))) /\
        ring_mul f (ring_mul f Sx Nx) Nx =
        ring_mul f (ring_pow f DW 2)
          (ring_add f (ring_pow f Ny 2)
                      (ring_mul f (ring_mul f Ny Nx) (ring_mul f DU DV))) /\
        ring_mul f (ring_mul f YW Nx) (ring_mul f DU DV) =
        ring_sub f
          (ring_neg f (ring_mul f (ring_mul f (ring_add f Ny
             (ring_mul f Nx (ring_mul f DU DV))) XW) DW))
          (ring_mul f Mx (ring_pow f DW 3)) /\
        (L = ec_padd(f,ring_1 f,ring_0 f,ring_0 f,a4,a6) \/
         L = ec_padd3(f,ring_1 f,ring_0 f,ring_0 f,a4,a6)) /\
        L (ring_mul f XU DU,YU,ring_pow f DU 3)
          (ring_mul f XV DV,YV,ring_pow f DV 3) = (X,Y,Z)
        ==> ring_mul f X YW = ring_mul f Y (ring_mul f XW DW) /\
            ring_mul f X (ring_pow f DW 3) =
            ring_mul f Z (ring_mul f XW DW) /\
            ring_mul f Y (ring_pow f DW 3) = ring_mul f Z YW`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(TSA_LABELS
   ["fld"; "a4"; "a6"; "xu"; "yu"; "xv"; "yv"; "xw"; "yw"; "du"; "dv"; "dw";
    "du0"; "dv0"; "dw0"; "nx0"; "disc"; "NX"; "NY"; "SX"; "MX";
    "CU"; "CV"; "CW"; "I2A"; "I2B"; "law"; "val"]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a4:A`; `a6:A`; `XU:A`; `YU:A`; `XV:A`; `YV:A`;
                 `XW:A`; `YW:A`; `DU:A`; `DV:A`; `DW:A`;
                 `Nx:A`; `Ny:A`; `Sx:A`; `Mx:A`] TSA_FIELD_CHORD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a4:A`; `a6:A`; `XU:A`; `YU:A`; `DU:A`]
         TSA_FIELD_POINT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a4:A`; `a6:A`; `XV:A`; `YV:A`; `DV:A`]
         TSA_FIELD_POINT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv f DU IN ring_carrier f /\ ring_inv f DV IN ring_carrier f /\
    ring_inv f DW IN ring_carrier f /\
    ring_mul f DU (ring_inv f DU) = ring_1 f /\
    ring_mul f DV (ring_inv f DV) = ring_1 f /\
    ring_mul f DW (ring_inv f DW) = ring_1 (f:A ring)`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC RING_INV) THEN
    TRY(MATCH_MP_TAC FIELD_MUL_RINV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`ring_inv f DW:A`,`ew:A`) THEN
  SPEC_TAC(`ring_inv f DV:A`,`ev:A`) THEN
  SPEC_TAC(`ring_inv f DU:A`,`eu:A`) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(TSA_LABELS ["eu"; "ev"; "ew"; "EU"; "EV"; "EW"]) THEN
  DISCH_THEN(LABEL_TAC "PV") THEN DISCH_THEN(LABEL_TAC "PU") THEN
  DISCH_THEN(LABEL_TAC "ADD") THEN
  X_CHOOSE_THEN `X0:A` (X_CHOOSE_THEN `Y0:A` (X_CHOOSE_THEN `Z0:A`
    (LABEL_TAC "L0")))
   (ISPEC `(L:A#A#A->A#A#A->A#A#A)
           (ring_mul f XU (ring_pow f eu 2),ring_mul f YU (ring_pow f eu 3),
            ring_1 f)
           (ring_mul f XV (ring_pow f ev 2),ring_mul f YV (ring_pow f ev 3),
            ring_1 f)` PLC_TRIPLE) THEN
  SUBGOAL_THEN
   `X0 IN ring_carrier f /\ Y0 IN ring_carrier f /\ Z0 IN ring_carrier f /\
    L (ring_mul f (ring_pow f DU 3) (ring_mul f XU (ring_pow f eu 2)),
       ring_mul f (ring_pow f DU 3) (ring_mul f YU (ring_pow f eu 3)),
       ring_mul f (ring_pow f DU 3) (ring_1 f))
      (ring_mul f (ring_pow f DV 3) (ring_mul f XV (ring_pow f ev 2)),
       ring_mul f (ring_pow f DV 3) (ring_mul f YV (ring_pow f ev 3)),
       ring_mul f (ring_pow f DV 3) (ring_1 f)) =
    (ring_mul f (ring_pow f (ring_mul f (ring_pow f DU 3) (ring_pow f DV 3)) 2)
       X0,
     ring_mul f (ring_pow f (ring_mul f (ring_pow f DU 3) (ring_pow f DV 3)) 2)
       Y0,
     ring_mul f (ring_pow f (ring_mul f (ring_pow f DU 3) (ring_pow f DV 3)) 2)
       Z0) /\
    (~(X0 = ring_0 f /\ Y0 = ring_0 f /\ Z0 = ring_0 f)
     ==> ec_add(f,ring_1 f,ring_0 f,ring_0 f,a4,a6)
          (SOME(ring_mul f XU (ring_pow f eu 2),
                ring_mul f YU (ring_pow f eu 3)))
          (SOME(ring_mul f XV (ring_pow f ev 2),
                ring_mul f YV (ring_pow f ev 3))) =
         (if Z0 = ring_0 f then NONE
          else SOME(ring_div f X0 Z0,ring_div f Y0 (Z0:A))))`
  (LABEL_TAC "LF") THENL
   [USE_THEN "law" (DISJ_CASES_THEN SUBST_ALL_TAC) THENL
     [TSA_LAW_TAC PLC_PADD_CARRIER EC_PADD_HOMOGENEOUS EC_PADD_SUM;
      TSA_LAW_TAC PLC_PADD3_CARRIER EC_PADD3_HOMOGENEOUS EC_PADD3_SUM];
    ALL_TAC] THEN
  REMOVE_THEN "LF" (TSA_LABELS ["x0"; "y0"; "z0"; "HOM"; "SUM"]) THEN
  SUBGOAL_THEN
   `(ring_mul f XU DU,YU,ring_pow f DU 3) =
    (ring_mul f (ring_pow f DU 3) (ring_mul f XU (ring_pow f eu 2)),
     ring_mul f (ring_pow f DU 3) (ring_mul f YU (ring_pow f eu 3)),
     ring_mul f (ring_pow f DU 3) (ring_1 f)) /\
    (ring_mul f XV DV,YV,ring_pow f DV 3) =
    (ring_mul f (ring_pow f DV 3) (ring_mul f XV (ring_pow f ev 2)),
     ring_mul f (ring_pow f DV 3) (ring_mul f YV (ring_pow f ev 3)),
     ring_mul f (ring_pow f DV 3) (ring_1 (f:A ring)))`
  (fun th -> REMOVE_THEN "val" (MP_TAC o PURE_REWRITE_RULE[th])) THENL
   [REWRITE_TAC[PAIR_EQ] THEN TSA_KEEP_TAC ["EU"; "EV"] THEN
    REPEAT CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  USE_THEN "HOM" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[PAIR_EQ] THEN DISCH_THEN(TSA_LABELS ["XX"; "YY"; "ZZ"]) THEN
  SUBGOAL_THEN `X IN ring_carrier f /\ Y IN ring_carrier f /\
                Z IN ring_carrier (f:A ring)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l (SUBST1_TAC o SYM)) ["XX"; "YY"; "ZZ"] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `X0 = ring_0 f /\ Y0 = ring_0 f /\ Z0 = ring_0 (f:A ring)`
  THENL
   [POP_ASSUM(TSA_LABELS ["z1"; "z2"; "z3"]) THEN
    TSA_KEEP_TAC ["XX"; "YY"; "ZZ"; "z1"; "z2"; "z3"] THEN
    REPEAT CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "SUM" MP_TAC THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "ADD" (fun th -> REWRITE_TAC[th]) THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[option_DISTINCT; GSYM option_DISTINCT; option_INJ; PAIR_EQ;
              ring_div] THEN
  SUBGOAL_THEN `ring_inv f Z0 IN ring_carrier f /\
                ring_mul f Z0 (ring_inv f Z0) = ring_1 (f:A ring)`
  MP_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv f Z0:A`,`iz:A`) THEN GEN_TAC THEN
  DISCH_THEN(TSA_LABELS ["iz"; "IZ"]) THEN
  DISCH_THEN(TSA_LABELS ["QX"; "QY"]) THEN
  TSA_KEEP_TAC ["XX"; "YY"; "ZZ"; "QX"; "QY"; "IZ"; "EW"] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Over an integral domain: map everything to the fraction field (any field  *)
(* with a monomorphism h), apply TSA_FIELD_CROSS there and pull the cross    *)
(* products back by injectivity. TSA_MAP_EQ_TAC l maps the equation         *)
(* labelled l along the homomorphism labelled "hom" (new label "k" ^ l).     *)
(* ------------------------------------------------------------------------- *)

let TSA_MAP_EQ_TAC (l:string) : tactic =
  USE_THEN "hom" (fun hth -> USE_THEN l (fun th ->
    LABEL_TAC ("k" ^ l)
     (CONV_RULE(BINOP_CONV(TRY_CONV(RING_HOMOMORPHISM_IMAGE_CONV hth)))
               (AP_TERM (rand(concl hth)) th))));;

let TSA_DOMAIN_CROSS = prove
 (`!(R:A ring) a4 a6 XU YU XV YV XW YW DU DV DW Nx Ny Sx Mx L X Y Z.
        integral_domain R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        XU IN ring_carrier R /\ YU IN ring_carrier R /\
        XV IN ring_carrier R /\ YV IN ring_carrier R /\
        XW IN ring_carrier R /\ YW IN ring_carrier R /\
        DU IN ring_carrier R /\ DV IN ring_carrier R /\ DW IN ring_carrier R /\
        ~(DU = ring_0 R) /\ ~(DV = ring_0 R) /\ ~(DW = ring_0 R) /\
        ~(Nx = ring_0 R) /\
        ~(ec_disc(R,ring_1 R,ring_0 R,ring_0 R,a4,a6) = ring_0 R) /\
        Nx = ring_sub R (ring_mul R XV (ring_pow R DU 2))
                        (ring_mul R XU (ring_pow R DV 2)) /\
        Ny = ring_sub R (ring_mul R YV (ring_pow R DU 3))
                        (ring_mul R YU (ring_pow R DV 3)) /\
        Sx = ring_add R
              (ring_mul R XW
                 (ring_mul R (ring_pow R DU 2) (ring_pow R DV 2)))
              (ring_add R
                (ring_mul R XU
                   (ring_mul R (ring_pow R DW 2) (ring_pow R DV 2)))
                (ring_mul R XV
                   (ring_mul R (ring_pow R DW 2) (ring_pow R DU 2)))) /\
        Mx = ring_sub R (ring_mul R (ring_mul R YU XV) DV)
                        (ring_mul R (ring_mul R YV XU) DU) /\
        ring_add R (ring_pow R YU 2) (ring_mul R (ring_mul R DU XU) YU) =
        ring_add R (ring_pow R XU 3)
          (ring_add R (ring_mul R (ring_mul R a4 (ring_pow R DU 4)) XU)
                      (ring_mul R a6 (ring_pow R DU 6))) /\
        ring_add R (ring_pow R YV 2) (ring_mul R (ring_mul R DV XV) YV) =
        ring_add R (ring_pow R XV 3)
          (ring_add R (ring_mul R (ring_mul R a4 (ring_pow R DV 4)) XV)
                      (ring_mul R a6 (ring_pow R DV 6))) /\
        ring_add R (ring_pow R YW 2) (ring_mul R (ring_mul R DW XW) YW) =
        ring_add R (ring_pow R XW 3)
          (ring_add R (ring_mul R (ring_mul R a4 (ring_pow R DW 4)) XW)
                      (ring_mul R a6 (ring_pow R DW 6))) /\
        ring_mul R (ring_mul R Sx Nx) Nx =
        ring_mul R (ring_pow R DW 2)
          (ring_add R (ring_pow R Ny 2)
                      (ring_mul R (ring_mul R Ny Nx) (ring_mul R DU DV))) /\
        ring_mul R (ring_mul R YW Nx) (ring_mul R DU DV) =
        ring_sub R
          (ring_neg R (ring_mul R (ring_mul R (ring_add R Ny
             (ring_mul R Nx (ring_mul R DU DV))) XW) DW))
          (ring_mul R Mx (ring_pow R DW 3)) /\
        (L = ec_padd(R,ring_1 R,ring_0 R,ring_0 R,a4,a6) \/
         L = ec_padd3(R,ring_1 R,ring_0 R,ring_0 R,a4,a6)) /\
        L (ring_mul R XU DU,YU,ring_pow R DU 3)
          (ring_mul R XV DV,YV,ring_pow R DV 3) = (X,Y,Z)
        ==> ring_mul R X YW = ring_mul R Y (ring_mul R XW DW) /\
            ring_mul R X (ring_pow R DW 3) =
            ring_mul R Z (ring_mul R XW DW) /\
            ring_mul R Y (ring_pow R DW 3) = ring_mul R Z YW`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(TSA_LABELS
   ["dom"; "a4"; "a6"; "xu"; "yu"; "xv"; "yv"; "xw"; "yw"; "du"; "dv"; "dw";
    "du0"; "dv0"; "dw0"; "nx0"; "disc"; "NX"; "NY"; "SX"; "MX";
    "CU"; "CV"; "CW"; "I2A"; "I2B"; "law"; "val"]) THEN
  MP_TAC(ISPEC `R:A ring` RING_MONOMORPHISM_FRACTIONATE) THEN
  MP_TAC(ISPEC `R:A ring` FRACTION_FIELD) THEN
  USE_THEN "dom" (fun th -> REWRITE_TAC[th]) THEN
  SPEC_TAC(`ring_fractionate (R:A ring) {a | ring_regular R a}`,
           `h:A->(A#A->bool)`) THEN
  SPEC_TAC(`fraction_ring (R:A ring)`,`K:(A#A->bool) ring`) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "fld") THEN
  DISCH_THEN(LABEL_TAC "mono") THEN
  USE_THEN "mono" (LABEL_TAC "hom" o MATCH_MP
    RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(Nx:A) IN ring_carrier R /\ (Ny:A) IN ring_carrier R /\
                (Sx:A) IN ring_carrier R /\ (Mx:A) IN ring_carrier R`
  (TSA_LABELS ["nx"; "ny"; "sx"; "mx"]) THENL
   [MAP_EVERY (fun l -> USE_THEN l SUBST1_TAC) ["NX"; "NY"; "SX"; "MX"] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MAP_EVERY TSA_MAP_EQ_TAC
   ["NX"; "NY"; "SX"; "MX"; "CU"; "CV"; "CW"; "I2A"; "I2B"] THEN
  SUBGOAL_THEN
   `(h:A->(A#A->bool)) a4 IN ring_carrier K /\ h a6 IN ring_carrier K /\
    h XU IN ring_carrier K /\ h YU IN ring_carrier K /\
    h XV IN ring_carrier K /\ h YV IN ring_carrier K /\
    h XW IN ring_carrier K /\ h YW IN ring_carrier K /\
    h DU IN ring_carrier K /\ h DV IN ring_carrier K /\
    h DW IN ring_carrier (K:(A#A->bool) ring)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `R:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "mono" (fun mth ->
    MAP_EVERY (fun (c,z) -> USE_THEN c (fun cth -> USE_THEN z (fun zth ->
       ASSUME_TAC(REWRITE_RULE[zth]
        (MATCH_MP RING_MONOMORPHISM_EQ_0 (CONJ mth cth))))))
     [("du","du0"); ("dv","dv0"); ("dw","dw0"); ("nx","nx0")]) THEN
  MP_TAC(ISPECL [`R:A ring`; `K:(A#A->bool) ring`; `h:A->(A#A->bool)`;
                 `ring_1 R:A`; `ring_0 R:A`; `ring_0 R:A`; `a4:A`; `a6:A`]
         EC_DISC_MONOMORPHISM) THEN
  USE_THEN "hom" (fun hth ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 hth;
                MATCH_MP RING_HOMOMORPHISM_0 hth]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_0; RING_1] THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "disc" (fun dth -> DISCH_THEN(ASSUME_TAC o REWRITE_RULE[dth]))]
  THEN
  SUBGOAL_THEN
   `?LK. (LK = ec_padd(K,ring_1 K,ring_0 K,ring_0 K,h a4,h a6) \/
          LK = ec_padd3(K,ring_1 K,ring_0 K,ring_0 K,h a4,h a6)) /\
         LK (ring_mul K (h XU) (h DU),h YU,ring_pow K (h DU) 3)
            (ring_mul K (h XV) (h DV),h YV,ring_pow K (h DV) 3) =
         (h X,h Y,(h:A->(A#A->bool)) Z)`
  (CHOOSE_THEN (CONJUNCTS_THEN2 (LABEL_TAC "klaw") (LABEL_TAC "kval")))
  THENL
   [USE_THEN "law" (DISJ_CASES_THEN SUBST_ALL_TAC) THENL
     [EXISTS_TAC `ec_padd(K,ring_1 K,ring_0 K,ring_0 K,h a4,
                          (h:A->(A#A->bool)) a6)` THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`R:A ring`; `K:(A#A->bool) ring`; `h:A->(A#A->bool)`;
                     `ring_1 R:A`; `ring_0 R:A`; `ring_0 R:A`; `a4:A`; `a6:A`;
                     `ring_mul R XU DU:A`; `YU:A`; `ring_pow R DU 3:A`;
                     `ring_mul R XV DV:A`; `YV:A`; `ring_pow R DV 3:A`;
                     `X:A`; `Y:A`; `Z:A`] EC_PADD_HOMOMORPHISM);
      EXISTS_TAC `ec_padd3(K,ring_1 K,ring_0 K,ring_0 K,h a4,
                           (h:A->(A#A->bool)) a6)` THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`R:A ring`; `K:(A#A->bool) ring`; `h:A->(A#A->bool)`;
                     `ring_1 R:A`; `ring_0 R:A`; `ring_0 R:A`; `a4:A`; `a6:A`;
                     `ring_mul R XU DU:A`; `YU:A`; `ring_pow R DU 3:A`;
                     `ring_mul R XV DV:A`; `YV:A`; `ring_pow R DV 3:A`;
                     `X:A`; `Y:A`; `Z:A`] EC_PADD3_HOMOMORPHISM)] THEN
    (ANTS_TAC THENL
      [USE_THEN "val" (fun th -> REWRITE_TAC[th]) THEN
       USE_THEN "hom" (fun th -> REWRITE_TAC[th]) THEN
       REWRITE_TAC[RING_0; RING_1] THEN REPEAT CONJ_TAC THEN
       RING_CARRIER_TAC;
       USE_THEN "hom" (fun hth -> DISCH_THEN(ACCEPT_TAC o
         CONV_RULE(ONCE_DEPTH_CONV(RING_HOMOMORPHISM_IMAGE_CONV hth))))]);
    ALL_TAC] THEN
  SUBGOAL_THEN `X IN ring_carrier R /\ Y IN ring_carrier R /\
                Z IN ring_carrier (R:A ring)` (TSA_LABELS ["x"; "y"; "z"])
  THENL
   [USE_THEN "law" (DISJ_CASES_THEN SUBST_ALL_TAC) THENL
     [MP_TAC(ISPECL [`R:A ring`; `ring_1 R:A`; `ring_0 R:A`; `ring_0 R:A`;
                     `a4:A`; `a6:A`;
                     `ring_mul R XU DU:A`; `YU:A`; `ring_pow R DU 3:A`;
                     `ring_mul R XV DV:A`; `YV:A`; `ring_pow R DV 3:A`;
                     `X:A`; `Y:A`; `Z:A`] PLC_PADD_CARRIER);
      MP_TAC(ISPECL [`R:A ring`; `ring_1 R:A`; `ring_0 R:A`; `ring_0 R:A`;
                     `a4:A`; `a6:A`;
                     `ring_mul R XU DU:A`; `YU:A`; `ring_pow R DU 3:A`;
                     `ring_mul R XV DV:A`; `YV:A`; `ring_pow R DV 3:A`;
                     `X:A`; `Y:A`; `Z:A`] PLC_PADD3_CARRIER)] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "val" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RING_0; RING_1] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  USE_THEN "kval" (fun th ->
    let lk = rator(rator(lhs(concl th))) in
    MP_TAC(ISPECL [`K:(A#A->bool) ring`; `(h:A->(A#A->bool)) a4`;
                   `(h:A->(A#A->bool)) a6`;
                   `(h:A->(A#A->bool)) XU`; `(h:A->(A#A->bool)) YU`;
                   `(h:A->(A#A->bool)) XV`; `(h:A->(A#A->bool)) YV`;
                   `(h:A->(A#A->bool)) XW`; `(h:A->(A#A->bool)) YW`;
                   `(h:A->(A#A->bool)) DU`; `(h:A->(A#A->bool)) DV`;
                   `(h:A->(A#A->bool)) DW`; `(h:A->(A#A->bool)) Nx`;
                   `(h:A->(A#A->bool)) Ny`; `(h:A->(A#A->bool)) Sx`;
                   `(h:A->(A#A->bool)) Mx`; lk;
                   `(h:A->(A#A->bool)) X`; `(h:A->(A#A->bool)) Y`;
                   `(h:A->(A#A->bool)) Z`] TSA_FIELD_CROSS)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(TSA_LABELS ["K1"; "K2"; "K3"]) THEN
  REPEAT CONJ_TAC THEN
  (USE_THEN "mono" (MATCH_MP_TAC o CONJUNCT2 o
                     GEN_REWRITE_RULE I [ring_monomorphism]) THEN
   REPEAT CONJ_TAC THENL
    [RING_CARRIER_TAC; RING_CARRIER_TAC;
     USE_THEN "hom" (fun hth ->
       CONV_TAC(BINOP_CONV(RING_HOMOMORPHISM_IMAGE_CONV hth))) THEN
     FIRST_ASSUM ACCEPT_TAC]));;

(* ------------------------------------------------------------------------- *)
(* Coefficients in powser_ring integer_ring (:V), and orders in a variable:  *)
(* if p vanishes at the monomials with m i < a and q at those with m i < b,  *)
(* then p q vanishes at those with m i < a + b.                              *)
(* ------------------------------------------------------------------------- *)

let TSA_POWSER_COEFF = prove
 (`(!p q m:V->num. ring_add (powser_ring integer_ring (:V)) p q m =
                   p m + q m) /\
   (!p m:V->num. ring_neg (powser_ring integer_ring (:V)) p m = --(p m)) /\
   (!p q m:V->num. ring_sub (powser_ring integer_ring (:V)) p q m =
                   p m - q m) /\
   (!m:V->num. ring_0 (powser_ring integer_ring (:V)) m = &0) /\
   (!m:V->num. ring_1 (powser_ring integer_ring (:V)) m =
               if m = monomial_1 then &1 else &0) /\
   (!i m:V->num. poly_var integer_ring i m =
                 if m = monomial_var i then &1 else &0) /\
   (!p q. ring_mul (powser_ring integer_ring (:V)) p q =
          poly_mul integer_ring p q)`,
  REWRITE_TAC[POWSER_RING; ring_sub; poly_add; poly_neg; poly_0; poly_1;
              poly_const; poly_var; INTEGER_RING; COND_ID] THEN
  REWRITE_TAC[INT_SUB]);;

let TSA_POLY_MUL_ORDER = prove
 (`!(p:(V->num)->int) q (i:V) a b.
        (!n. ~(p n = &0) ==> a <= n i) /\ (!n. ~(q n = &0) ==> b <= n i)
        ==> !m. ~(poly_mul integer_ring p q m = &0) ==> a + b <= m i`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p") (LABEL_TAC "q")) THEN
  X_GEN_TAC `m:V->num` THEN
  REWRITE_TAC[GSYM NOT_LT; CONTRAPOS_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[poly_mul; INTEGER_RING_SUM; INTEGER_RING] THEN
  MATCH_MP_TAC ISUM_EQ_0 THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`m1:V->num`; `m2:V->num`] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  POP_ASSUM(MP_TAC o REWRITE_RULE[monomial_mul]) THEN
  REWRITE_TAC[INT_ENTIRE] THEN
  ASM_CASES_TAC `(p:(V->num)->int) m1 = &0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(q:(V->num)->int) m2 = &0` THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "p" (MP_TAC o SPEC `m1:V->num`) THEN
  REMOVE_THEN "q" (MP_TAC o SPEC `m2:V->num`) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let TSA_MUL_VANISH = prove
 (`!(p:(V->num)->int) (i:V) a.
        (!n. ~(p n = &0) ==> a <= n i)
        ==> !q m. m i < a
                  ==> poly_mul integer_ring p q m = &0 /\
                      poly_mul integer_ring q p m = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`p:(V->num)->int`; `q:(V->num)->int`; `i:V`;
                   `a:num`; `0`] TSA_POLY_MUL_ORDER);
    MP_TAC(ISPECL [`q:(V->num)->int`; `p:(V->num)->int`; `i:V`;
                   `0`; `a:num`] TSA_POLY_MUL_ORDER)] THEN
  ASM_REWRITE_TAC[LE_0] THEN DISCH_THEN(MP_TAC o SPEC `m:V->num`) THEN
  ASM_ARITH_TAC);;

let TSA_VAR_ORDER = prove
 (`!(i:V) n. ~(poly_var integer_ring i n = &0) ==> 1 <= n i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TSA_POWSER_COEFF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[monomial_var] THEN
  CONV_TAC INT_REDUCE_CONV THEN ARITH_TAC);;

let TSA_MONOMIAL_VAR_01 = prove
 (`!n:num->num.
        n 2 = 0
        ==> (n = monomial_var 0 <=>
             (!k. 3 <= k ==> n k = 0) /\ n 1 = 0 /\ n 0 = 1) /\
            (n = monomial_var 1 <=>
             (!k. 3 <= k ==> n k = 0) /\ n 0 = 0 /\ n 1 = 1)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM; monomial_var] THEN
  CONJ_TAC THEN EQ_TAC THENL
   [DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ARITH_TAC;
    STRIP_TAC THEN X_GEN_TAC `i:num` THEN
    MP_TAC(ARITH_RULE `i = 0 \/ i = 1 \/ i = 2 \/ 3 <= i`) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ARITH_TAC;
    STRIP_TAC THEN X_GEN_TAC `i:num` THEN
    MP_TAC(ARITH_RULE `i = 0 \/ i = 1 \/ i = 2 \/ 3 <= i`) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The t^0 terms: XH(u) - u and XH(v) - v are divisible by s.                *)
(* ------------------------------------------------------------------------- *)

let TSA_XHU_ORDER = prove
 (`!XH XHu.
     (!a. XH (\i. if i = 0 then a else 0) = if a = 1 then &1 else &0) /\
     XHu = (\m:num->num.
              if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
              then XH (\i. if i = 0 then m 0 else if i = 1 then m 2 else 0)
              else &0)
     ==> !n. ~(ring_sub (powser_ring integer_ring (:num)) XHu
                        (poly_var integer_ring 0) n = &0)
             ==> 1 <= n 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  REWRITE_TAC[TSA_POWSER_COEFF] THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[ARITH_RULE `~(1 <= x) <=> x = 0`] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TSA_MONOMIAL_VAR_01] THEN ASM_REWRITE_TAC[COND_ID] THEN
  REWRITE_TAC[CONJ_ASSOC] THEN
  ASM_CASES_TAC `(!k. 3 <= k ==> n k = 0) /\ n 1 = 0` THEN
  ASM_REWRITE_TAC[INT_SUB_REFL] THEN CONV_TAC INT_REDUCE_CONV);;

let TSA_XHV_ORDER = prove
 (`!XH XHv.
     (!a. XH (\i. if i = 0 then a else 0) = if a = 1 then &1 else &0) /\
     XHv = (\m:num->num.
              if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
              then XH (\i. if i = 0 then m 1 else if i = 1 then m 2 else 0)
              else &0)
     ==> !n. ~(ring_sub (powser_ring integer_ring (:num)) XHv
                        (poly_var integer_ring 1) n = &0)
             ==> 1 <= n 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  REWRITE_TAC[TSA_POWSER_COEFF] THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[ARITH_RULE `~(1 <= x) <=> x = 0`] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TSA_MONOMIAL_VAR_01] THEN ASM_REWRITE_TAC[COND_ID] THEN
  REWRITE_TAC[CONJ_ASSOC] THEN
  ASM_CASES_TAC `(!k. 3 <= k ==> n k = 0) /\ n 0 = 0` THEN
  ASM_REWRITE_TAC[INT_SUB_REFL] THEN CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Nonzero series: 1 - u, 1 - v and 1 - u v (constant term 1), Nx (its       *)
(* coefficient at v is 1, from the t^0 terms of XH) and the discriminant     *)
(* (its coefficient at u v s is 1, from A6 = -q + ...).                      *)
(* ------------------------------------------------------------------------- *)

let TSA_SUB_VAR_NZ = prove
 (`!i:V. ~(ring_sub (powser_ring integer_ring (:V))
             (ring_1 (powser_ring integer_ring (:V)))
             (poly_var integer_ring i) =
           ring_0 (powser_ring integer_ring (:V)))`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o C AP_THM `monomial_1:V->num`) THEN
  REWRITE_TAC[TSA_POWSER_COEFF; MONOMIAL_VAR_1] THEN
  CONV_TAC INT_REDUCE_CONV);;

let TSA_SUB_VARMUL_NZ = prove
 (`!i j:V. ~(ring_sub (powser_ring integer_ring (:V))
               (ring_1 (powser_ring integer_ring (:V)))
               (ring_mul (powser_ring integer_ring (:V))
                  (poly_var integer_ring i) (poly_var integer_ring j)) =
             ring_0 (powser_ring integer_ring (:V)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o C AP_THM `monomial_1:V->num`) THEN
  REWRITE_TAC[TSA_POWSER_COEFF] THEN
  MP_TAC(REWRITE_RULE[ETA_AX]
   (MATCH_MP TSA_MUL_VANISH (ISPEC `i:V` TSA_VAR_ORDER))) THEN
  DISCH_THEN(MP_TAC o SPECL [`poly_var integer_ring (j:V)`;
                             `monomial_1:V->num`]) THEN
  REWRITE_TAC[monomial_1] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

let TSA_NX_IDENTITY = prove
 (`!(R:A ring) u v XU XV.
        u IN ring_carrier R /\ v IN ring_carrier R /\
        XU IN ring_carrier R /\ XV IN ring_carrier R
        ==> ring_sub R
             (ring_mul R XV (ring_pow R (ring_sub R (ring_1 R) u) 2))
             (ring_mul R XU (ring_pow R (ring_sub R (ring_1 R) v) 2)) =
            ring_add R (ring_sub R v u)
             (ring_add R (ring_mul R u (ring_mul R v (ring_sub R u v)))
               (ring_sub R
                 (ring_mul R (ring_sub R XV v)
                    (ring_pow R (ring_sub R (ring_1 R) u) 2))
                 (ring_mul R (ring_sub R XU u)
                    (ring_pow R (ring_sub R (ring_1 R) v) 2))))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TSA_NX_NZ = prove
 (`!R u v Du Dv XH XHu XHv Nx.
     R = powser_ring integer_ring (:num) /\
     u = poly_var integer_ring (0:num) /\
     v = poly_var integer_ring (1:num) /\
     Du = ring_sub R (ring_1 R) u /\
     Dv = ring_sub R (ring_1 R) v /\
     XHu IN ring_carrier R /\ XHv IN ring_carrier R /\
     (!a. XH (\i. if i = 0 then a else 0) = if a = 1 then &1 else &0) /\
     XHu = (\m:num->num.
             if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
             then XH (\i. if i = 0 then m 0 else if i = 1 then m 2 else 0)
             else &0) /\
     XHv = (\m:num->num.
             if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
             then XH (\i. if i = 0 then m 1 else if i = 1 then m 2 else 0)
             else &0) /\
     Nx = ring_sub R (ring_mul R XHv (ring_pow R Du 2))
                     (ring_mul R XHu (ring_pow R Dv 2))
     ==> ~(Nx = ring_0 R)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(TSA_LABELS ["R"; "u"; "v"; "Du"; "Dv"; "xhu"; "xhv";
                         "XH"; "XHU"; "XHV"; "NX"]) THEN
  USE_THEN "XH" (fun th1 -> USE_THEN "XHU" (fun th2 ->
    LABEL_TAC "ou" (MATCH_MP TSA_XHU_ORDER (CONJ th1 th2)))) THEN
  USE_THEN "XH" (fun th1 -> USE_THEN "XHV" (fun th2 ->
    LABEL_TAC "ov" (MATCH_MP TSA_XHV_ORDER (CONJ th1 th2)))) THEN
  USE_THEN "NX" SUBST1_TAC THEN
  MAP_EVERY (fun l -> USE_THEN l SUBST1_TAC) ["Du"; "Dv"] THEN
  MP_TAC(ISPECL [`R:((num->num)->int) ring`; `u:(num->num)->int`;
                 `v:(num->num)->int`; `XHu:(num->num)->int`;
                 `XHv:(num->num)->int`] TSA_NX_IDENTITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[POWSER_VAR_UNIV]; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `monomial_var 1:num->num`) THEN
  MAP_EVERY (fun l -> USE_THEN l SUBST1_TAC) ["R"; "u"; "v"] THEN
  REWRITE_TAC[TSA_POWSER_COEFF] THEN
  REWRITE_TAC[MONOMIAL_VAR_EQ; ARITH_EQ] THEN
  USE_THEN "ou" (fun ou -> USE_THEN "ov" (fun ov ->
    let van th = REWRITE_RULE[ETA_AX] (MATCH_MP TSA_MUL_VANISH th) in
    SIMP_TAC[van(ISPEC `0` TSA_VAR_ORDER); van ou; van ov;
             monomial_var; ARITH])) THEN
  CONV_TAC INT_REDUCE_CONV);;

let TSA_DISC_IDENTITY = prove
 (`!(R:A ring) a4 a6.
        a4 IN ring_carrier R /\ a6 IN ring_carrier R
        ==> ec_disc(R,ring_1 R,ring_0 R,ring_0 R,a4,a6) =
            ring_add R (ring_neg R a6)
             (ring_add R
               (ring_mul R (ring_mul R a4 a4)
                  (ring_sub R (ring_1 R) (ring_mul R (ring_of_num R 64) a4)))
               (ring_add R (ring_mul R (ring_mul R a4 a6) (ring_of_num R 72))
                 (ring_mul R (ring_mul R a6 a6)
                    (ring_neg R (ring_of_num R 432)))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  RING_TAC);;

let TSA_A3_ORDER = prove
 (`!(A:(num->num)->int) A3.
     A (\i. 0) = &0 /\
     A3 = (\m:num->num.
             if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1 /\ m 1 = m 2
             then A (\i. if i <= 1 then m 0 else 0) else &0)
     ==> !n. ~(A3 n = &0) ==> 1 <= n 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[ARITH_RULE `~(1 <= x) <=> x = 0`] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[COND_ID]);;

let TSA_DISC_NZ = prove
 (`!R A4 A6 A43 A63.
     R = powser_ring integer_ring (:num) /\
     A43 IN ring_carrier R /\ A63 IN ring_carrier R /\
     A4 (\i. 0) = &0 /\ A6 (\i. 0) = &0 /\
     A6 (\i. if i <= 1 then 1 else 0) = -- &1 /\
     A43 = (\m:num->num.
             if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1 /\ m 1 = m 2
             then A4 (\i. if i <= 1 then m 0 else 0) else &0) /\
     A63 = (\m:num->num.
             if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1 /\ m 1 = m 2
             then A6 (\i. if i <= 1 then m 0 else 0) else &0)
     ==> ~(ec_disc(R,ring_1 R,ring_0 R,ring_0 R,A43,A63) = ring_0 R)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(TSA_LABELS ["R"; "a43"; "a63"; "A4"; "A6"; "A6Q";
                         "A43"; "A63"]) THEN
  USE_THEN "A4" (fun th1 -> USE_THEN "A43" (fun th2 ->
    LABEL_TAC "o4" (MATCH_MP TSA_A3_ORDER (CONJ th1 th2)))) THEN
  USE_THEN "A6" (fun th1 -> USE_THEN "A63" (fun th2 ->
    LABEL_TAC "o6" (MATCH_MP TSA_A3_ORDER (CONJ th1 th2)))) THEN
  USE_THEN "a43" (fun c4 -> USE_THEN "a63" (fun c6 ->
    REWRITE_TAC[MATCH_MP TSA_DISC_IDENTITY (CONJ c4 c6)])) THEN
  DISCH_THEN(MP_TAC o C AP_THM `\i:num. if i <= 2 then 1 else 0`) THEN
  USE_THEN "R" SUBST1_TAC THEN REWRITE_TAC[TSA_POWSER_COEFF] THEN
  USE_THEN "o4" (fun o4 -> USE_THEN "o6" (fun o6 ->
    let van th = REWRITE_RULE[ETA_AX; ARITH]
      (MATCH_MP TSA_MUL_VANISH (MATCH_MP TSA_POLY_MUL_ORDER th)) in
    SIMP_TAC[van(CONJ o4 o4); van(CONJ o4 o6); van(CONJ o6 o6); ARITH])) THEN
  USE_THEN "A63" (fun th -> REWRITE_TAC[th]) THEN
  SIMP_TAC[ARITH_RULE `3 <= (k:num) ==> ~(k <= 2)`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  USE_THEN "A6Q" (fun th -> REWRITE_TAC[th]) THEN CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The target T2: in R = Z[[u,v,s]] (an integral domain) Du, Dv, Dw, Nx and  *)
(* the discriminant are nonzero, the curve equations come from T2a, and      *)
(* TSA_DOMAIN_CROSS gives the cross products.                                *)
(* ------------------------------------------------------------------------- *)

let TATE_SERIES_ADD_CROSS = prove
 (`!R u v Du Dv Dw XH YH A4 A6 XHu XHv XHw YHu YHv YHw A43 A63
   Nx Ny Sx Mx.
        R = powser_ring integer_ring (:num) /\
        u = poly_var integer_ring (0:num) /\
        v = poly_var integer_ring (1:num) /\
        Du = ring_sub R (ring_1 R) u /\
        Dv = ring_sub R (ring_1 R) v /\
        Dw = ring_sub R (ring_1 R) (ring_mul R u v) /\
        XH IN ring_carrier R /\ YH IN ring_carrier R /\
        A4 IN ring_carrier R /\ A6 IN ring_carrier R /\
        (!m. ~(XH m = &0) \/ ~(YH m = &0) ==> !k. 2 <= k ==> m k = 0) /\
        (!m. ~(A4 m = &0) \/ ~(A6 m = &0)
             ==> m 0 = m 1 /\ !k. 2 <= k ==> m k = 0) /\
        (!a. XH (\i. if i = 0 then a else 0) = if a = 1 then &1 else &0) /\
        (!a. YH (\i. if i = 0 then a else 0) = if a = 2 then &1 else &0) /\
        A4 (\i. 0) = &0 /\ A6 (\i. 0) = &0 /\
        A6 (\i. if i <= 1 then 1 else 0) = -- &1 /\
        XHu = (\m:num->num.
                if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
              then XH (\i. if i = 0 then m 0 else if i = 1 then m 2 else 0)
                else &0) /\
        XHv = (\m:num->num.
                if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
              then XH (\i. if i = 0 then m 1 else if i = 1 then m 2 else 0)
                else &0) /\
        XHw = (\m:num->num.
                if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1
              then XH (\i. if i = 0 then m 0 else if i = 1 then m 2 else 0)
                else &0) /\
        YHu = (\m:num->num.
                if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
              then YH (\i. if i = 0 then m 0 else if i = 1 then m 2 else 0)
                else &0) /\
        YHv = (\m:num->num.
                if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
              then YH (\i. if i = 0 then m 1 else if i = 1 then m 2 else 0)
                else &0) /\
        YHw = (\m:num->num.
                if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1
              then YH (\i. if i = 0 then m 0 else if i = 1 then m 2 else 0)
                else &0) /\
        A43 = (\m:num->num.
                if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1 /\ m 1 = m 2
                then A4 (\i. if i <= 1 then m 0 else 0) else &0) /\
        A63 = (\m:num->num.
                if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1 /\ m 1 = m 2
                then A6 (\i. if i <= 1 then m 0 else 0) else &0) /\
        Nx = ring_sub R (ring_mul R XHv (ring_pow R Du 2))
                        (ring_mul R XHu (ring_pow R Dv 2)) /\
        Ny = ring_sub R (ring_mul R YHv (ring_pow R Du 3))
                        (ring_mul R YHu (ring_pow R Dv 3)) /\
        Sx = ring_add R
              (ring_mul R XHw
                 (ring_mul R (ring_pow R Du 2) (ring_pow R Dv 2)))
              (ring_add R
                (ring_mul R XHu
                   (ring_mul R (ring_pow R Dw 2) (ring_pow R Dv 2)))
                (ring_mul R XHv
                   (ring_mul R (ring_pow R Dw 2) (ring_pow R Du 2)))) /\
        Mx = ring_sub R (ring_mul R (ring_mul R YHu XHv) Dv)
                        (ring_mul R (ring_mul R YHv XHu) Du) /\
        ring_add R (ring_pow R YH 2) (ring_mul R (ring_mul R Du XH) YH) =
        ring_add R (ring_pow R XH 3)
          (ring_add R (ring_mul R (ring_mul R A4 (ring_pow R Du 4)) XH)
                      (ring_mul R A6 (ring_pow R Du 6))) /\
        ring_mul R (ring_mul R Sx Nx) Nx =
        ring_mul R (ring_pow R Dw 2)
          (ring_add R (ring_pow R Ny 2)
                      (ring_mul R (ring_mul R Ny Nx) (ring_mul R Du Dv))) /\
        ring_mul R (ring_mul R YHw Nx) (ring_mul R Du Dv) =
        ring_sub R
          (ring_neg R (ring_mul R (ring_mul R (ring_add R Ny
             (ring_mul R Nx (ring_mul R Du Dv))) XHw) Dw))
          (ring_mul R Mx (ring_pow R Dw 3))
        ==> !L X Y Z.
              (L = ec_padd(R,ring_1 R,ring_0 R,ring_0 R,A43,A63) \/
               L = ec_padd3(R,ring_1 R,ring_0 R,ring_0 R,A43,A63)) /\
              L (ring_mul R XHu Du,YHu,ring_pow R Du 3)
                (ring_mul R XHv Dv,YHv,ring_pow R Dv 3) = (X,Y,Z)
              ==> ring_mul R X YHw = ring_mul R Y (ring_mul R XHw Dw) /\
                  ring_mul R X (ring_pow R Dw 3) =
                  ring_mul R Z (ring_mul R XHw Dw) /\
                  ring_mul R Y (ring_pow R Dw 3) = ring_mul R Z YHw`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(TSA_LABELS
   ["R"; "u"; "v"; "Du"; "Dv"; "Dw"; "xh"; "yh"; "a4"; "a6"; "SXY"; "SA";
    "XH0"; "YH0"; "A40"; "A60"; "A6Q"; "XHU"; "XHV"; "XHW"; "YHU"; "YHV";
    "YHW"; "A43"; "A63"; "NX"; "NY"; "SX"; "MX"; "I1"; "I2A"; "I2B"]) THEN
  MP_TAC(SPECL (`R:((num->num)->int) ring` ::
                map (fun n -> mk_var(n,`:(num->num)->int`))
                 ["u"; "v"; "Du"; "Dv"; "Dw"; "XH"; "YH"; "A4"; "A6";
                  "XHu"; "XHv"; "XHw"; "YHu"; "YHv"; "YHw"; "A43"; "A63"])
              TATE_SERIES_EMBED_CURVE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(TSA_LABELS ["xhu"; "xhv"; "xhw"; "yhu"; "yhv"; "yhw";
                         "a43"; "a63"; "CU"; "CV"; "CW"]) THEN
  SUBGOAL_THEN `integral_domain(R:((num->num)->int) ring)` (LABEL_TAC "dom")
  THENL
   [USE_THEN "R" SUBST1_TAC THEN
    REWRITE_TAC[INTEGRAL_DOMAIN_POWSER_RING; INTEGRAL_DOMAIN_INTEGER_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `u IN ring_carrier R /\ v IN ring_carrier (R:((num->num)->int) ring)`
  (TSA_LABELS ["uc"; "vc"]) THENL
   [MAP_EVERY (fun l -> USE_THEN l SUBST1_TAC) ["u"; "v"; "R"] THEN
    REWRITE_TAC[POWSER_VAR_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Du IN ring_carrier R /\ Dv IN ring_carrier R /\
    Dw IN ring_carrier (R:((num->num)->int) ring)`
  (TSA_LABELS ["du"; "dv"; "dw"]) THENL
   [MAP_EVERY (fun l -> USE_THEN l SUBST1_TAC) ["Du"; "Dv"; "Dw"] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(Du = ring_0 R) /\ ~(Dv = ring_0 R) /\
    ~(Dw = ring_0 (R:((num->num)->int) ring))`
  (TSA_LABELS ["du0"; "dv0"; "dw0"]) THENL
   [MAP_EVERY (fun l -> USE_THEN l SUBST1_TAC)
     ["Du"; "Dv"; "Dw"; "u"; "v"; "R"] THEN
    REWRITE_TAC[TSA_SUB_VAR_NZ; TSA_SUB_VARMUL_NZ];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TSA_NX_NZ) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "nx0") THEN
  MP_TAC(SPEC_ALL TSA_DISC_NZ) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "disc") THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "law") (LABEL_TAC "val")) THEN
  USE_THEN "val" (fun th ->
    let lk = rator(rator(lhs(concl th)))
    and vs = map (fun n -> mk_var(n,`:(num->num)->int`)) in
    MP_TAC(ISPECL ([`R:((num->num)->int) ring`] @
                   vs ["A43"; "A63"; "XHu"; "YHu"; "XHv"; "YHv"; "XHw";
                       "YHw"; "Du"; "Dv"; "Dw"; "Nx"; "Ny"; "Sx"; "Mx"] @
                   [lk] @ vs ["X"; "Y"; "Z"]) TSA_DOMAIN_CROSS)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN ACCEPT_TAC);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ectateseries_iface;;
type_invention_error := ellport_ectateseries_tie;;
