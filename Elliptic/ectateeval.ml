(* ========================================================================= *)
(* The Tate series evaluated at points of a ring O complete for an ideal J   *)
(* (the mixed evaluation of FLT/localfield_tate.ml), and the group law       *)
(* of the Tate curve E_q0: y^2 + x y = x^3 + a4(q0) x + a6(q0) at the        *)
(* points P(w,t) = (XH(w,t)/(1-w)^2, YH(w,t)/(1-w)^3), q0 = w t:             *)
(*                                                                           *)
(*   the three-variable evaluation of the series at the points u, v and uv   *)
(*   is the two-variable evaluation at (u0, v0 s0), (v0, u0 s0) and          *)
(*   (u0 v0, s0) (TATE_EVAL_EMBED); series in q evaluate at q0 = w t         *)
(*   (TATE_EVAL_DIAGONAL); for w, t in J the mixed evaluation is the plain   *)
(*   one, which commutes with the swap of u and t (TATE_EVAL_PLAIN_SWAP)     *)
(*   Delta(q0) is q0 times a unit (TATE_EVAL_DISC) and P(w,t) is a point of  *)
(*   E_q0 for q0 <> 0 (TATE_EVAL_CURVE)                                      *)
(*   P(u0 v0) = P(u0) + P(v0) for u0, v0 in O and s0 in J with               *)
(*   q0 = u0 v0 s0 <> 0 (TATE_EVAL_ADD, from the chord rule (I2) and the     *)
(*   complete system of addition laws) and P(q0/w) = -P(w) for w, t in J     *)
(*   (TATE_EVAL_NEG, from (I3))                                              *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ectateseries.ml";;
needs "Elliptic/ectateloc.ml";;
let ectateeval_tie = !type_invention_error;;
let ectateeval_hide =
  filter (fun c -> can get_const_type c && not(is_hidden c))
         ["V"; "Z"; "PI"; "FV"];;
type_invention_error := false;;
do_list hide_constant ectateeval_hide;;
needs "FLT/localfield_tate.ml";;
do_list unhide_constant ectateeval_hide;;
type_invention_error := ectateeval_tie;;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ectateeval_iface = !the_interface;;
let ellport_ectateeval_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Evaluation along the embeddings and on series in q.                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The mixed evaluation: values of the transport on constants and            *)
(* variables (EVE_PSI_CONST_VAR); its uniqueness is                          *)
(* POWSER_EXTEND_MIXED_UNIQUE.                                               *)
(* ------------------------------------------------------------------------- *)

let EVE_PSI_CONST_VAR = prove
 (`!(r:A ring) (u:V->bool) v.
        DISJOINT u v
        ==> (!c. (\m1 m2. if monomial v m1 /\ monomial u m2
                          then poly_const r c (monomial_mul m1 m2)
                          else ring_0 r) =
                 poly_const (poly_ring r u) (poly_const r c)) /\
            (!i. i IN u
                 ==> (\m1 m2. if monomial v m1 /\ monomial u m2
                              then poly_var r i (monomial_mul m1 m2)
                              else ring_0 r) =
                     poly_const (poly_ring r u) (poly_var r i)) /\
            (!i. i IN v
                 ==> (\m1 m2. if monomial v m1 /\ monomial u m2
                              then poly_var r i (monomial_mul m1 m2)
                              else ring_0 r) =
                     poly_var (poly_ring r u) i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!m1 m2 i. monomial v m1 /\ monomial u m2 /\
              monomial_mul m1 m2 = monomial_var i
              ==> (i IN u ==> m1 = monomial_1 /\ m2 = monomial_var (i:V)) /\
                  (i IN v ==> m1 = monomial_var i /\ m2 = monomial_1)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[monomial; monomial_vars; SUBSET; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FUN_EQ_THM]) THEN
    REWRITE_TAC[monomial_mul; monomial_var; monomial_1; FUN_EQ_THM] THEN
    DISCH_TAC THEN CONJ_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
    X_GEN_TAC `j:V` THEN FIRST_X_ASSUM(MP_TAC o SPEC `j:V`) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SET_RULE
      `DISJOINT (u:V->bool) v <=> !x. ~(x IN u /\ x IN v)`]) THEN
    ASM_SMT_TAC[ARITH_RULE `a + b = 0 <=> a = 0 /\ b = 0`;
                  ARITH_RULE `a + b = 1 /\ a = 0 ==> b = 1`;
                  ARITH_RULE `a + b = 1 /\ b = 0 ==> a = 1`];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:A` THEN
    REWRITE_TAC[poly_const; MONOMIAL_MUL_EQ_1; POLY_RING; poly_0] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m1:V->num` THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m2:V->num` THEN
    REWRITE_TAC[] THEN
    MAP_EVERY ASM_CASES_TAC
     [`m1:V->num = monomial_1`; `m2:V->num = monomial_1`] THEN
    ASM_REWRITE_TAC[MONOMIAL_1; COND_ID];
    X_GEN_TAC `i:V` THEN DISCH_TAC THEN
    REWRITE_TAC[poly_const; poly_var; POLY_RING; poly_0] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m1:V->num` THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m2:V->num` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `monomial (v:V->bool) m1 /\ monomial (u:V->bool) m2 /\
      monomial_mul m1 m2 = monomial_var (i:V) <=>
      m1 = monomial_1 /\ m2 = monomial_var i`
    MP_TAC THENL
     [EQ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[MONOMIAL_1; MONOMIAL_VAR;
                                     MONOMIAL_MUL_LID];
      ALL_TAC] THEN
    MAP_EVERY ASM_CASES_TAC
     [`monomial (v:V->bool) m1`; `monomial (u:V->bool) m2`;
      `monomial_mul m1 m2 = monomial_var (i:V)`;
      `m1:V->num = monomial_1`; `m2:V->num = monomial_var (i:V)`] THEN
    ASM_REWRITE_TAC[COND_ID];
    X_GEN_TAC `i:V` THEN DISCH_TAC THEN
    REWRITE_TAC[poly_const; poly_var; POLY_RING; poly_0; poly_1] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m1:V->num` THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m2:V->num` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `monomial (v:V->bool) m1 /\ monomial (u:V->bool) m2 /\
      monomial_mul m1 m2 = monomial_var (i:V) <=>
      m1 = monomial_var i /\ m2 = monomial_1`
    MP_TAC THENL
     [EQ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[MONOMIAL_1; MONOMIAL_VAR;
                                     MONOMIAL_MUL_RID];
      ALL_TAC] THEN
    MAP_EVERY ASM_CASES_TAC
     [`monomial (v:V->bool) m1`; `monomial (u:V->bool) m2`;
      `monomial_mul m1 m2 = monomial_var (i:V)`;
      `m1:V->num = monomial_var (i:V)`; `m2:V->num = monomial_1`] THEN
    ASM_REWRITE_TAC[COND_ID]]);;

(* ------------------------------------------------------------------------- *)
(* Monomials over {a} and {0,1,2}, exponent tuples, and the finiteness       *)
(* conditions of the mixed evaluations in terms of exponent tuples;          *)
(* polynomials satisfy them (POWSER_MIXED_POLY).                             *)
(* ------------------------------------------------------------------------- *)

let EVE_SETS = prove
 (`{0:num} UNION {1} = {0,1} /\ {0:num,1} UNION {2} = {0,1,2} /\
   DISJOINT {0:num} {1} /\ DISJOINT {0:num,1} {2}`,
  REWRITE_TAC[DISJOINT; EXTENSION; IN_UNION; IN_INTER; IN_INSERT;
              NOT_IN_EMPTY] THEN
  ARITH_TAC);;

let EVE_TUPLE_HIGH = prove
 (`(!a c k. 2 <= k ==> (if k = 0 then a else if k = 1 then c else 0) = 0) /\
   (!a b c k. 3 <= k
              ==> (if k = 0 then a else if k = 1 then b
                   else if k = 2 then c else 0) = 0)`,
  REPEAT STRIP_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_ARITH_TAC);;

let EVE_COND_NZ = prove
 (`!b (x:int). ~((if b then x else &0) = &0) <=> b /\ ~(x = &0)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let EVE_FIN2_ALT = prove
 (`!p:(num->num)->int.
        (!m1. monomial {1} m1
              ==> FINITE {m2 | monomial {0} m2 /\
                               ~(p(monomial_mul m1 m2) = &0)}) <=>
        (!c. FINITE {a | ~(p (\i. if i = 0 then a else if i = 1 then c else 0)
                           = &0)})`,
  GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `c:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\i:num. if i = 1 then c else 0`) THEN
    ANTS_TAC THENL [REWRITE_TAC[MONOMIAL_SUPPORT_SING] THEN MESON_TAC[];
                    ALL_TAC] THEN
    DISCH_THEN(MP_TAC o ISPEC `\m2:num->num. m2 0` o
               MATCH_MP FINITE_IMAGE) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    EXISTS_TAC `\i:num. if i = 0 then a else 0` THEN
    REWRITE_TAC[MONOMIAL_SUPPORT_SING] THEN
    CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> ~p ==> ~q`) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[monomial_mul; FUN_EQ_THM] THEN GEN_TAC THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_ARITH_TAC;
    X_GEN_TAC `m1:num->num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(m1:num->num) 1`) THEN
    DISCH_THEN(MP_TAC o ISPEC `\a:num. \i:num. if i = 0 then a else 0` o
               MATCH_MP FINITE_IMAGE) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `m2:num->num` THEN STRIP_TAC THEN
    EXISTS_TAC `(m2:num->num) 0` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MONOMIAL_SUPPORT_SING]) THEN CONJ_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      MATCH_MP_TAC(TAUT `(p <=> q) ==> ~p ==> ~q`) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[monomial_mul; FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
      ASM_SIMP_TAC[ARITH_RULE `~(1 = 0)`; ADD_CLAUSES] THEN
      ASM_MESON_TAC[ADD_CLAUSES]]]);;

let EVE_FIN3_ALT = prove
 (`!p:(num->num)->int.
        (!c. FINITE {(a,b) | ~(p (\i. if i = 0 then a else if i = 1 then b
                                     else if i = 2 then c else 0) = &0)})
        ==> !m1. monomial {2} m1
                 ==> FINITE {m2 | monomial {0,1} m2 /\
                                  ~(p(monomial_mul m1 m2) = &0)}`,
  GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `m1:num->num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(m1:num->num) 2`) THEN
  DISCH_THEN(MP_TAC o ISPEC
   `\x:num#num. \i:num. if i = 0 then FST x else if i = 1 then SND x else 0`
   o MATCH_MP FINITE_IMAGE) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM;
              IN_ELIM_THM; FST; SND] THEN
  X_GEN_TAC `m2:num->num` THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`(m2:num->num) 0`; `(m2:num->num) 1`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MONOMIAL_SUPPORT_SING; TSE_MONOMIAL_01]) THEN
  SUBGOAL_THEN
   `(m1:num->num) 0 = 0 /\ m1 1 = 0 /\ (m2:num->num) 2 = 0 /\
    !i. 3 <= i ==> m1 i = 0 /\ m2 i = 0`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `i:num = 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `i:num = 1` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `2 <= i` (fun th -> ASM_SIMP_TAC[th]) THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> ~p ==> ~q`) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[monomial_mul; FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `i:num = 0` THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    ASM_CASES_TAC `i:num = 1` THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    ASM_CASES_TAC `i:num = 2` THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    SUBGOAL_THEN `3 <= i` (fun th -> ASM_SIMP_TAC[th; ADD_CLAUSES]) THEN
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The two- and three-variable evaluations in the target forms:              *)
(* homomorphisms, values on constants and variables, and uniqueness.         *)
(* ------------------------------------------------------------------------- *)

let EVE_EV2_HOM = prove
 (`!(O:B ring) J EV2 w t.
        ring_ideal O J /\ adically_complete O J /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        w IN ring_carrier O /\ t IN J
        ==> ring_homomorphism
             (subring_generated (powser_ring integer_ring {0,1})
               {p | p IN ring_carrier(powser_ring integer_ring {0,1}) /\
                    !m1. monomial {1} m1
                         ==> FINITE {m2 | monomial {0} m2 /\
                                          ~(p(monomial_mul m1 m2) = &0)}},
              O) (\p. EV2 p w t) /\
            (!a. EV2 (poly_const integer_ring a) w t = ring_of_int O a) /\
            EV2 (poly_var integer_ring 0) w t = w /\
            EV2 (poly_var integer_ring 1) w t = t /\
            (!p. p IN ring_carrier(poly_ring integer_ring {0,1})
                 ==> p IN ring_carrier
                       (subring_generated (powser_ring integer_ring {0,1})
                         {p | p IN
                              ring_carrier(powser_ring integer_ring {0,1}) /\
                              !m1. monomial {1} m1
                                   ==> FINITE {m2 | monomial {0} m2 /\
                                         ~(p(monomial_mul m1 m2) = &0)}}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `J:B->bool`;
                 `ring_of_int (O:B ring)`; `{0:num}`; `{1:num}`;
                 `\i:num. (w:B)`; `\i:num. (t:B)`]
    RING_HOMOMORPHISM_POWSER_EXTEND_MIXED) THEN
  MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `J:B->bool`;
                 `ring_of_int (O:B ring)`; `{0:num}`; `{1:num}`;
                 `\i:num. (w:B)`; `\i:num. (t:B)`]
    POWSER_EXTEND_MIXED_CONST_VAR) THEN
  MP_TAC(ISPECL [`integer_ring`; `{0:num}`; `{1:num}`] POWSER_MIXED_POLY) THEN
  REWRITE_TAC[EVE_SETS; INTEGER_RING; IN_UNIV; IN_SING;
              FORALL_UNWIND_THM2] THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_SING] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN ASM_SIMP_TAC[IN_ELIM_THM]);;

let EVE_EV3_HOM = prove
 (`!(O:B ring) J EV3 u0 v0 s0.
        ring_ideal O J /\ adically_complete O J /\
        EV3 = (\ps u0 v0 s0.
                 powser_extend (poly_ring integer_ring {0,1},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O)
                     (\i. if i = 0 then u0 else v0))
                  (\i. s0)
                  (\m1 m2. if monomial {2} m1 /\ monomial {0,1} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        u0 IN ring_carrier O /\ v0 IN ring_carrier O /\ s0 IN J
        ==> ring_homomorphism
             (subring_generated (powser_ring integer_ring {0,1,2})
               {p | p IN ring_carrier(powser_ring integer_ring {0,1,2}) /\
                    !m1. monomial {2} m1
                         ==> FINITE {m2 | monomial {0,1} m2 /\
                                          ~(p(monomial_mul m1 m2) = &0)}},
              O) (\p. EV3 p u0 v0 s0) /\
            (!a. EV3 (poly_const integer_ring a) u0 v0 s0 =
                 ring_of_int O a) /\
            EV3 (poly_var integer_ring 0) u0 v0 s0 = u0 /\
            EV3 (poly_var integer_ring 1) u0 v0 s0 = v0 /\
            EV3 (poly_var integer_ring 2) u0 v0 s0 = s0 /\
            (!p. p IN ring_carrier(poly_ring integer_ring {0,1,2})
                 ==> p IN ring_carrier
                       (subring_generated (powser_ring integer_ring {0,1,2})
                         {p | p IN
                              ring_carrier(powser_ring integer_ring {0,1,2}) /\
                              !m1. monomial {2} m1
                                   ==> FINITE {m2 | monomial {0,1} m2 /\
                                         ~(p(monomial_mul m1 m2) = &0)}}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `J:B->bool`;
                 `ring_of_int (O:B ring)`; `{0:num,1}`; `{2:num}`;
                 `\i:num. if i = 0 then (u0:B) else v0`; `\i:num. (s0:B)`]
    RING_HOMOMORPHISM_POWSER_EXTEND_MIXED) THEN
  MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `J:B->bool`;
                 `ring_of_int (O:B ring)`; `{0:num,1}`; `{2:num}`;
                 `\i:num. if i = 0 then (u0:B) else v0`; `\i:num. (s0:B)`]
    POWSER_EXTEND_MIXED_CONST_VAR) THEN
  MP_TAC(ISPECL [`integer_ring`; `{0:num,1}`; `{2:num}`]
    POWSER_MIXED_POLY) THEN
  REWRITE_TAC[EVE_SETS; INTEGER_RING; IN_UNIV; IN_SING; IN_INSERT;
              NOT_IN_EMPTY; TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;
              FORALL_AND_THM; FORALL_UNWIND_THM2; ARITH_EQ] THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_SING] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN ASM_SIMP_TAC[IN_ELIM_THM]);;

let EVE_EV2_UNIQUE = prove
 (`!(O:B ring) J EV2 w t k ps.
        ring_ideal O J /\ adically_complete O J /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        w IN ring_carrier O /\ t IN J /\
        ring_homomorphism
         (subring_generated (powser_ring integer_ring {0,1})
           {p | p IN ring_carrier(powser_ring integer_ring {0,1}) /\
                !m1. monomial {1} m1
                     ==> FINITE {m2 | monomial {0} m2 /\
                                      ~(p(monomial_mul m1 m2) = &0)}},
          O) k /\
        (!a. k(poly_const integer_ring a) = ring_of_int O a) /\
        k(poly_var integer_ring 0) = w /\ k(poly_var integer_ring 1) = t /\
        ps IN ring_carrier(powser_ring integer_ring {0,1}) /\
        (!m1. monomial {1} m1
              ==> FINITE {m2 | monomial {0} m2 /\
                               ~(ps(monomial_mul m1 m2) = &0)})
        ==> k ps = EV2 ps w t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `J:B->bool`;
                 `ring_of_int (O:B ring)`; `{0:num}`; `{1:num}`;
                 `\i:num. (w:B)`; `\i:num. (t:B)`;
                 `k:((num->num)->int)->B`; `ps:(num->num)->int`]
    POWSER_EXTEND_MIXED_UNIQUE) THEN
  REWRITE_TAC[EVE_SETS; INTEGER_RING; IN_UNIV; IN_SING;
              FORALL_UNWIND_THM2] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_SING]);;

(* ------------------------------------------------------------------------- *)
(* Evaluation after a ring homomorphism E from the series in u, t to         *)
(* those in u, v, s preserving the finiteness conditions.                    *)
(* ------------------------------------------------------------------------- *)

let EVE_RING_OF_INT_POWSER = prove
 (`!(s:V->bool) a.
        ring_of_int (powser_ring integer_ring s) a =
        poly_const integer_ring a`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `powser_ring integer_ring (s:V->bool)`;
                 `poly_const integer_ring:int->(V->num)->int`]
    RING_HOMOMORPHISM_RING_OF_INT) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST; INTEGER_RING_OF_INT; I_THM] THEN
  MESON_TAC[]);;

let EVE_EMBED_EVAL = prove
 (`!(O:B ring) J EV2 EV3 E X0 X1 u0 v0 s0 w t ps.
        ring_ideal O J /\ adically_complete O J /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        EV3 = (\ps u0 v0 s0.
                 powser_extend (poly_ring integer_ring {0,1},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O)
                     (\i. if i = 0 then u0 else v0))
                  (\i. s0)
                  (\m1 m2. if monomial {2} m1 /\ monomial {0,1} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        u0 IN ring_carrier O /\ v0 IN ring_carrier O /\ s0 IN J /\
        w IN ring_carrier O /\ t IN J /\
        ring_homomorphism(powser_ring integer_ring {0,1},
                          powser_ring integer_ring {0,1,2}) E /\
        (!p. p IN ring_carrier(powser_ring integer_ring {0,1}) /\
             (!m1. monomial {1} m1
                   ==> FINITE {m2 | monomial {0} m2 /\
                                    ~(p(monomial_mul m1 m2) = &0)})
             ==> !m1. monomial {2} m1
                      ==> FINITE {m2 | monomial {0,1} m2 /\
                                       ~(E p (monomial_mul m1 m2) = &0)}) /\
        E(poly_var integer_ring 0) = X0 /\ E(poly_var integer_ring 1) = X1 /\
        EV3 X0 u0 v0 s0 = w /\ EV3 X1 u0 v0 s0 = t /\
        ps IN ring_carrier(powser_ring integer_ring {0,1}) /\
        (!m1. monomial {1} m1
              ==> FINITE {m2 | monomial {0} m2 /\
                               ~(ps(monomial_mul m1 m2) = &0)})
        ==> EV3 (E ps) u0 v0 s0 = EV2 ps w t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`;
                 `EV3:((num->num)->int)->B->B->B->B`; `u0:B`; `v0:B`; `s0:B`]
    EVE_EV3_HOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `EV3:((num->num)->int)->B->B->B->B`)) THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`;
                 `EV2:((num->num)->int)->B->B->B`; `w:B`; `t:B`;
                 `\p. (EV3:((num->num)->int)->B->B->B->B)
                        ((E:((num->num)->int)->(num->num)->int) p) u0 v0 s0`;
                 `ps:(num->num)->int`] EVE_EV2_UNIQUE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\p. (EV3:((num->num)->int)->B->B->B->B)
             ((E:((num->num)->int)->(num->num)->int) p) u0 v0 s0) =
      (\p. EV3 p u0 v0 s0) o E`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `subring_generated (powser_ring integer_ring {0,1,2})
       {p | p IN ring_carrier(powser_ring integer_ring {0,1,2}) /\
            !m1. monomial {2} m1
                 ==> FINITE {m2 | monomial {0,1} m2 /\
                                  ~(p(monomial_mul m1 m2) = &0)}}` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_BETWEEN_SUBRINGS THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `p:(num->num)->int` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `powser_ring integer_ring {0,1}` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `a:int` THEN
    MP_TAC(SPEC `a:int` (MATCH_MP RING_HOMOMORPHISM_RING_OF_INT (ASSUME
     `ring_homomorphism(powser_ring integer_ring {0,1},
                        powser_ring integer_ring {0,1,2})
                       (E:((num->num)->int)->(num->num)->int)`))) THEN
    REWRITE_TAC[EVE_RING_OF_INT_POWSER] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Decoded monomial embeddings: homomorphism and images of variables;        *)
(* the three embeddings of B1.                                               *)
(* ------------------------------------------------------------------------- *)

let EVE_DECODED_FACTS = prove
 (`!(f:(V->num)->(W->num)) g P s t.
        (!m. monomial s m ==> monomial t (f m)) /\
        (!m1 m2. monomial s m1 /\ monomial s m2
                 ==> f(monomial_mul m1 m2) = monomial_mul (f m1) (f m2)) /\
        f monomial_1 = monomial_1 /\
        (!m. monomial s m ==> g(f m) = m /\ P(f m)) /\
        (!n. P n ==> monomial s (g n) /\ f(g n) = n)
        ==> ring_homomorphism(powser_ring integer_ring s,
                              powser_ring integer_ring t)
              (\p n. if P n then p(g n) else &0) /\
            (!i. i IN s
                 ==> (\n. if P n then poly_var integer_ring i (g n) else &0) =
                     (\n. if n = f(monomial_var i) then &1 else &0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `s:V->bool`; `t:W->bool`;
                   `f:(V->num)->(W->num)`; `g:(W->num)->(V->num)`;
                   `P:(W->num)->bool`] TSE_DECODED_EMBEDDING) THEN
    ASM_REWRITE_TAC[INTEGER_RING] THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    X_GEN_TAC `i:V` THEN DISCH_TAC THEN
    SUBGOAL_THEN `monomial s (monomial_var (i:V))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MONOMIAL_VAR]; ALL_TAC] THEN
    REWRITE_TAC[poly_var; INTEGER_RING] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:W->num` THEN
    BETA_TAC THEN ASM_CASES_TAC `(P:(W->num)->bool) n` THEN
    ASM_REWRITE_TAC[] THENL
     [AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[];
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]]);;

let EVE_MON_TAC =
  REWRITE_TAC[TSE_MONOMIAL_01; MONOMIAL_SUPPORT_012; MONOMIAL_SUPPORT_SING;
              FUN_EQ_THM; monomial_mul; monomial_1; ARITH_EQ] THEN
  REPEAT STRIP_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH_EQ; ADD_CLAUSES]) THEN
  TRY ASM_ARITH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_forall o concl))) THEN
  ASM_MESON_TAC[ARITH_RULE `~((x:num) = 0) ==> 1 <= x`;
                ARITH_RULE `~((x:num) = 0) /\ ~(x = 1) ==> 2 <= x`;
                ARITH_RULE `~((x:num) = 0) /\ ~(x = 1) /\ ~(x = 2)
                            ==> 3 <= x`];;

let EVE_EMBED_U = prove
 (`!E. E = (\p m. if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
                  then p (\i. if i = 0 then m 0 else if i = 1 then m 2 else 0)
                  else &0)
       ==> ring_homomorphism(powser_ring integer_ring {0,1},
                             powser_ring integer_ring {0,1,2}) E /\
           (!p. p IN ring_carrier(powser_ring integer_ring {0,1}) /\
                (!m1. monomial {1} m1
                      ==> FINITE {m2 | monomial {0} m2 /\
                                       ~(p(monomial_mul m1 m2) = &0)})
                ==> !m1. monomial {2} m1
                         ==> FINITE {m2 | monomial {0,1} m2 /\
                                          ~(E p (monomial_mul m1 m2) = &0)}) /\
           E (poly_var integer_ring 0) = poly_var integer_ring 0 /\
           E (poly_var integer_ring 1) =
           ring_mul (powser_ring integer_ring {0,1,2})
             (poly_var integer_ring 1) (poly_var integer_ring 2)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\m:num->num. \i:num. if i = 0 then m 0 else if i = 1 then m 1
                          else if i = 2 then m 1 else 0`;
    `\n:num->num. \i:num. if i = 0 then n 0 else if i = 1 then n 2 else 0`;
    `\n:num->num. (!k. 3 <= k ==> n k = 0) /\ n 1 = n 2`;
    `{0:num,1}`; `{0:num,1,2}`] EVE_DECODED_FACTS) THEN
  ANTS_TAC THENL [REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN EVE_MON_TAC;
                  ALL_TAC] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY;
              TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;
              FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
  MP_TAC(prove
   (`(\m:num->num. \i:num. if i = 0 then m 0 else if i = 1 then m 1
                           else if i = 2 then m 1 else 0) (monomial_var 0) =
     monomial_var 0 /\
     (\m:num->num. \i:num. if i = 0 then m 0 else if i = 1 then m 1
                           else if i = 2 then m 1 else 0) (monomial_var 1) =
     monomial_mul (monomial_var 1) (monomial_var 2)`,
    REWRITE_TAC[FUN_EQ_THM; monomial_var; monomial_mul] THEN
    CONJ_TAC THEN GEN_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC)) THEN
  REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `p:(num->num)->int` THEN REWRITE_TAC[EVE_FIN2_ALT] THEN
    STRIP_TAC THEN MATCH_MP_TAC EVE_FIN3_ALT THEN X_GEN_TAC `c:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:num`) THEN
    DISCH_THEN(MP_TAC o ISPEC `\a:num. (a,c:num)` o MATCH_MP FINITE_IMAGE) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_IMAGE;
                    IN_ELIM_THM; PAIR_EQ; EVE_TUPLE_HIGH; ARITH_EQ;
                    EVE_COND_NZ] THEN
    MESON_TAC[];
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[poly_var; INTEGER_RING];
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[POWSER_RING_CLAUSES; TSE_POLY_VAR_MUL_VAR; INTEGER_RING]]);;

let EVE_EMBED_V = prove
 (`!E. E = (\p m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
                  then p (\i. if i = 0 then m 1 else if i = 1 then m 2 else 0)
                  else &0)
       ==> ring_homomorphism(powser_ring integer_ring {0,1},
                             powser_ring integer_ring {0,1,2}) E /\
           (!p. p IN ring_carrier(powser_ring integer_ring {0,1}) /\
                (!m1. monomial {1} m1
                      ==> FINITE {m2 | monomial {0} m2 /\
                                       ~(p(monomial_mul m1 m2) = &0)})
                ==> !m1. monomial {2} m1
                         ==> FINITE {m2 | monomial {0,1} m2 /\
                                          ~(E p (monomial_mul m1 m2) = &0)}) /\
           E (poly_var integer_ring 0) = poly_var integer_ring 1 /\
           E (poly_var integer_ring 1) =
           ring_mul (powser_ring integer_ring {0,1,2})
             (poly_var integer_ring 0) (poly_var integer_ring 2)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\m:num->num. \i:num. if i = 0 then m 1 else if i = 1 then m 0
                          else if i = 2 then m 1 else 0`;
    `\n:num->num. \i:num. if i = 0 then n 1 else if i = 1 then n 2 else 0`;
    `\n:num->num. (!k. 3 <= k ==> n k = 0) /\ n 0 = n 2`;
    `{0:num,1}`; `{0:num,1,2}`] EVE_DECODED_FACTS) THEN
  ANTS_TAC THENL [REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN EVE_MON_TAC;
                  ALL_TAC] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY;
              TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;
              FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
  MP_TAC(prove
   (`(\m:num->num. \i:num. if i = 0 then m 1 else if i = 1 then m 0
                           else if i = 2 then m 1 else 0) (monomial_var 0) =
     monomial_var 1 /\
     (\m:num->num. \i:num. if i = 0 then m 1 else if i = 1 then m 0
                           else if i = 2 then m 1 else 0) (monomial_var 1) =
     monomial_mul (monomial_var 0) (monomial_var 2)`,
    REWRITE_TAC[FUN_EQ_THM; monomial_var; monomial_mul] THEN
    CONJ_TAC THEN GEN_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC)) THEN
  REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `p:(num->num)->int` THEN REWRITE_TAC[EVE_FIN2_ALT] THEN
    STRIP_TAC THEN MATCH_MP_TAC EVE_FIN3_ALT THEN X_GEN_TAC `c:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:num`) THEN
    DISCH_THEN(MP_TAC o ISPEC `\a:num. (c:num,a)` o MATCH_MP FINITE_IMAGE) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_IMAGE;
                    IN_ELIM_THM; PAIR_EQ; EVE_TUPLE_HIGH; ARITH_EQ;
                    EVE_COND_NZ] THEN
    MESON_TAC[];
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[poly_var; INTEGER_RING];
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[POWSER_RING_CLAUSES; TSE_POLY_VAR_MUL_VAR; INTEGER_RING]]);;

let EVE_EMBED_W = prove
 (`!E. E = (\p m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1
                  then p (\i. if i = 0 then m 0 else if i = 1 then m 2 else 0)
                  else &0)
       ==> ring_homomorphism(powser_ring integer_ring {0,1},
                             powser_ring integer_ring {0,1,2}) E /\
           (!p. p IN ring_carrier(powser_ring integer_ring {0,1}) /\
                (!m1. monomial {1} m1
                      ==> FINITE {m2 | monomial {0} m2 /\
                                       ~(p(monomial_mul m1 m2) = &0)})
                ==> !m1. monomial {2} m1
                         ==> FINITE {m2 | monomial {0,1} m2 /\
                                          ~(E p (monomial_mul m1 m2) = &0)}) /\
           E (poly_var integer_ring 0) =
           ring_mul (powser_ring integer_ring {0,1,2})
             (poly_var integer_ring 0) (poly_var integer_ring 1) /\
           E (poly_var integer_ring 1) = poly_var integer_ring 2`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\m:num->num. \i:num. if i = 0 then m 0 else if i = 1 then m 0
                          else if i = 2 then m 1 else 0`;
    `\n:num->num. \i:num. if i = 0 then n 0 else if i = 1 then n 2 else 0`;
    `\n:num->num. (!k. 3 <= k ==> n k = 0) /\ n 0 = n 1`;
    `{0:num,1}`; `{0:num,1,2}`] EVE_DECODED_FACTS) THEN
  ANTS_TAC THENL [REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN EVE_MON_TAC;
                  ALL_TAC] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY;
              TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;
              FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
  MP_TAC(prove
   (`(\m:num->num. \i:num. if i = 0 then m 0 else if i = 1 then m 0
                           else if i = 2 then m 1 else 0) (monomial_var 0) =
     monomial_mul (monomial_var 0) (monomial_var 1) /\
     (\m:num->num. \i:num. if i = 0 then m 0 else if i = 1 then m 0
                           else if i = 2 then m 1 else 0) (monomial_var 1) =
     monomial_var 2`,
    REWRITE_TAC[FUN_EQ_THM; monomial_var; monomial_mul] THEN
    CONJ_TAC THEN GEN_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC)) THEN
  REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `p:(num->num)->int` THEN REWRITE_TAC[EVE_FIN2_ALT] THEN
    STRIP_TAC THEN MATCH_MP_TAC EVE_FIN3_ALT THEN X_GEN_TAC `c:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:num`) THEN
    DISCH_THEN(MP_TAC o ISPEC `\a:num. (a,a)` o MATCH_MP FINITE_IMAGE) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_IMAGE;
                    IN_ELIM_THM; PAIR_EQ; EVE_TUPLE_HIGH; ARITH_EQ;
                    EVE_COND_NZ] THEN
    MESON_TAC[];
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[POWSER_RING_CLAUSES; TSE_POLY_VAR_MUL_VAR; INTEGER_RING];
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[poly_var; INTEGER_RING]]);;

(* ------------------------------------------------------------------------- *)
(* B1. Evaluation along the three monomial embeddings.                       *)
(* ------------------------------------------------------------------------- *)

let TATE_EVAL_EMBED = prove
 ( `!(O:B ring) J EV2 EV3 ps u0 v0 s0.
        ring_ideal O J /\ adically_complete O J /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        EV3 = (\ps u0 v0 s0.
                 powser_extend (poly_ring integer_ring {0,1},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O)
                     (\i. if i = 0 then u0 else v0))
                  (\i. s0)
                  (\m1 m2. if monomial {2} m1 /\ monomial {0,1} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        ps IN ring_carrier(powser_ring integer_ring {0,1}) /\
        (!m1. monomial {1} m1
              ==> FINITE {m2 | monomial {0} m2 /\
                               ~(ps(monomial_mul m1 m2) = &0)}) /\
        u0 IN ring_carrier O /\ v0 IN ring_carrier O /\ s0 IN J
        ==> EV3 (\m. if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
                     then ps (\i. if i = 0 then m 0 else if i = 1 then m 2
                                 else 0)
                     else &0) u0 v0 s0 =
            EV2 ps u0 (ring_mul O v0 s0) /\
            EV3 (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
                     then ps (\i. if i = 0 then m 1 else if i = 1 then m 2
                                 else 0)
                     else &0) u0 v0 s0 =
            EV2 ps v0 (ring_mul O u0 s0) /\
            EV3 (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1
                     then ps (\i. if i = 0 then m 0 else if i = 1 then m 2
                                 else 0)
                     else &0) u0 v0 s0 =
            EV2 ps (ring_mul O u0 v0) s0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(fun th -> if is_eq(concl th) && is_var(lhs(concl th))
                           then SYM th else th) THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`;
                 `EV3:((num->num)->int)->B->B->B->B`; `u0:B`; `v0:B`; `s0:B`]
    EVE_EV3_HOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!i j. i IN {0,1,2} /\ j IN {0,1,2}
          ==> (EV3:((num->num)->int)->B->B->B->B)
                (ring_mul (powser_ring integer_ring {0,1,2})
                  (poly_var integer_ring i) (poly_var integer_ring j))
                u0 v0 s0 =
              ring_mul O (EV3 (poly_var integer_ring i) u0 v0 s0)
                         (EV3 (poly_var integer_ring j) u0 v0 s0)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    REWRITE_TAC[el 5 (CONJUNCTS SUBRING_GENERATED)] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[POLY_VAR];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (i,j) ->
    MP_TAC(REWRITE_RULE[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ]
      (SPECL [i; j] th))) [`1`,`2`; `0`,`2`; `0`,`1`]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(REWRITE_RULE[] (ISPEC
     `\p:(num->num)->int. \m:num->num.
       if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
       then p (\i. if i = 0 then m 0 else if i = 1 then m 2 else 0)
       else &0` EVE_EMBED_U)) THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
     [`O:B ring`; `J:B->bool`; `EV2:((num->num)->int)->B->B->B`;
      `EV3:((num->num)->int)->B->B->B->B`;
      `\p:(num->num)->int. \m:num->num.
       if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
       then p (\i. if i = 0 then m 0 else if i = 1 then m 2 else 0)
       else &0`;
      `poly_var integer_ring 0`;
      `ring_mul (powser_ring integer_ring {0,1,2})
        (poly_var integer_ring 1) (poly_var integer_ring 2)`;
      `u0:B`; `v0:B`; `s0:B`; `u0:B`; `ring_mul O v0 (s0:B)`;
      `ps:(num->num)->int`] EVE_EMBED_EVAL)) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(FIRST_ASSUM(ACCEPT_TAC o SYM)) THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[];
    MP_TAC(REWRITE_RULE[] (ISPEC
     `\p:(num->num)->int. \m:num->num.
       if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
       then p (\i. if i = 0 then m 1 else if i = 1 then m 2 else 0)
       else &0` EVE_EMBED_V)) THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
     [`O:B ring`; `J:B->bool`; `EV2:((num->num)->int)->B->B->B`;
      `EV3:((num->num)->int)->B->B->B->B`;
      `\p:(num->num)->int. \m:num->num.
       if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
       then p (\i. if i = 0 then m 1 else if i = 1 then m 2 else 0)
       else &0`;
      `poly_var integer_ring 1`;
      `ring_mul (powser_ring integer_ring {0,1,2})
        (poly_var integer_ring 0) (poly_var integer_ring 2)`;
      `u0:B`; `v0:B`; `s0:B`; `v0:B`; `ring_mul O u0 (s0:B)`;
      `ps:(num->num)->int`] EVE_EMBED_EVAL)) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(FIRST_ASSUM(ACCEPT_TAC o SYM)) THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[];
    MP_TAC(REWRITE_RULE[] (ISPEC
     `\p:(num->num)->int. \m:num->num.
       if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1
       then p (\i. if i = 0 then m 0 else if i = 1 then m 2 else 0)
       else &0` EVE_EMBED_W)) THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
     [`O:B ring`; `J:B->bool`; `EV2:((num->num)->int)->B->B->B`;
      `EV3:((num->num)->int)->B->B->B->B`;
      `\p:(num->num)->int. \m:num->num.
       if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1
       then p (\i. if i = 0 then m 0 else if i = 1 then m 2 else 0)
       else &0`;
      `ring_mul (powser_ring integer_ring {0,1,2})
        (poly_var integer_ring 0) (poly_var integer_ring 1)`;
      `poly_var integer_ring 2`;
      `u0:B`; `v0:B`; `s0:B`; `ring_mul O u0 (v0:B)`; `s0:B`;
      `ps:(num->num)->int`] EVE_EMBED_EVAL)) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(FIRST_ASSUM(ACCEPT_TAC o SYM)) THEN
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The diagonal embedding q -> u t and the one-variable evaluation.          *)
(* ------------------------------------------------------------------------- *)

let EVE_DIAG2 = prove
 (`!E. E = (\p m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                  then p (\i. if i = 0 then m 0 else 0) else &0)
       ==> ring_homomorphism(powser_ring integer_ring {0},
                             powser_ring integer_ring {0,1}) E /\
           (!p. p IN ring_carrier(powser_ring integer_ring {0})
                ==> !m1. monomial {1} m1
                         ==> FINITE {m2 | monomial {0} m2 /\
                                          ~(E p (monomial_mul m1 m2) = &0)}) /\
           E (poly_var integer_ring 0) =
           ring_mul (powser_ring integer_ring {0,1})
             (poly_var integer_ring 0) (poly_var integer_ring 1)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\m:num->num. \i:num. if i = 0 then m 0 else if i = 1 then m 0 else 0`;
    `\n:num->num. \i:num. if i = 0 then n 0 else 0`;
    `\n:num->num. (!k. 2 <= k ==> n k = 0) /\ n 0 = n 1`;
    `{0:num}`; `{0:num,1}`] EVE_DECODED_FACTS) THEN
  ANTS_TAC THENL [REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN EVE_MON_TAC;
                  ALL_TAC] THEN
  REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
  MP_TAC(prove
   (`(\m:num->num. \i:num. if i = 0 then m 0 else if i = 1 then m 0 else 0)
     (monomial_var 0) =
     monomial_mul (monomial_var 0) (monomial_var 1)`,
    REWRITE_TAC[FUN_EQ_THM; monomial_var; monomial_mul] THEN
    GEN_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC)) THEN
  REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `p:(num->num)->int` THEN DISCH_TAC THEN
    REWRITE_TAC[EVE_FIN2_ALT] THEN X_GEN_TAC `c:num` THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{c:num}` THEN
    REWRITE_TAC[FINITE_SING] THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING; EVE_TUPLE_HIGH; ARITH_EQ;
                    EVE_COND_NZ] THEN
    MESON_TAC[];
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[POWSER_RING_CLAUSES; TSE_POLY_VAR_MUL_VAR; INTEGER_RING]]);;

let EVE_DIAG2_EVAL = prove
 (`!(O:B ring) J EV1 EV2 E X0 w t f.
        ring_ideal O J /\ adically_complete O J /\
        EV1 = (\f q0. powser_extend (integer_ring,O) J (ring_of_int O)
                                  (\i. q0) f) /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        w IN ring_carrier O /\ t IN J /\
        ring_homomorphism(powser_ring integer_ring {0},
                          powser_ring integer_ring {0,1}) E /\
        (!p. p IN ring_carrier(powser_ring integer_ring {0})
             ==> !m1. monomial {1} m1
                      ==> FINITE {m2 | monomial {0} m2 /\
                                       ~(E p (monomial_mul m1 m2) = &0)}) /\
        E(poly_var integer_ring 0) = X0 /\ EV2 X0 w t = ring_mul O w t /\
        f IN ring_carrier(powser_ring integer_ring {0})
        ==> EV2 (E f) w t = EV1 f (ring_mul O w t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `EV1:((num->num)->int)->B->B`)) THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`;
                 `EV2:((num->num)->int)->B->B->B`; `w:B`; `t:B`]
    EVE_EV2_HOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `EV2:((num->num)->int)->B->B->B`)) THEN
  SUBGOAL_THEN `ring_mul O w t IN (J:B->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `J:B->bool`;
                 `ring_of_int (O:B ring)`; `{0:num}`;
                 `\i:num. ring_mul O w (t:B)`;
                 `(\p. (EV2:((num->num)->int)->B->B->B) p w t) o
                  (E:((num->num)->int)->(num->num)->int)`;
                 `f:(num->num)->int`] POWSER_EXTEND_UNIQUE) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_SING;
                  IN_SING; FORALL_UNWIND_THM2; o_THM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `subring_generated (powser_ring integer_ring {0,1})
       {p | p IN ring_carrier(powser_ring integer_ring {0,1}) /\
            !m1. monomial {1} m1
                 ==> FINITE {m2 | monomial {0} m2 /\
                                  ~(p(monomial_mul m1 m2) = &0)}}` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `p:(num->num)->int` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(E:((num->num)->int)->(num->num)->int) p IN
      ring_carrier(powser_ring integer_ring {0,1})`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `powser_ring integer_ring {0}` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    X_GEN_TAC `a:int` THEN
    MP_TAC(SPEC `a:int` (MATCH_MP RING_HOMOMORPHISM_RING_OF_INT (ASSUME
     `ring_homomorphism(powser_ring integer_ring {0},
                        powser_ring integer_ring {0,1})
                       (E:((num->num)->int)->(num->num)->int)`))) THEN
    REWRITE_TAC[EVE_RING_OF_INT_POWSER] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* B2. The diagonal series.                                                  *)
(* ------------------------------------------------------------------------- *)

let EVE_DIAG3_EQ = prove
 (`!f:(num->num)->int.
        (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1 /\ m 1 = m 2
             then f (\i. if i = 0 then m 0 else 0) else &0) =
        (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1
             then (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                       then f (\i. if i = 0 then m 0 else 0) else &0)
                  (\i. if i = 0 then m 0 else if i = 1 then m 2 else 0)
             else &0)`,
  GEN_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:num->num` THEN
  REWRITE_TAC[EVE_TUPLE_HIGH; ARITH_EQ] THEN
  ASM_CASES_TAC `!k. 3 <= k ==> (m:num->num) k = 0` THEN
  ASM_CASES_TAC `(m:num->num) 0 = m 1` THEN ASM_REWRITE_TAC[]);;

let TATE_EVAL_DIAGONAL = prove
 ( `!(O:B ring) J EV1 EV2 EV3 f w t u0 v0 s0.
        ring_ideal O J /\ adically_complete O J /\
        EV1 = (\f q0. powser_extend (integer_ring,O) J (ring_of_int O)
                                  (\i. q0) f) /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        EV3 = (\ps u0 v0 s0.
                 powser_extend (poly_ring integer_ring {0,1},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O)
                     (\i. if i = 0 then u0 else v0))
                  (\i. s0)
                  (\m1 m2. if monomial {2} m1 /\ monomial {0,1} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        f IN ring_carrier(powser_ring integer_ring {0}) /\
        w IN ring_carrier O /\ t IN J /\
        u0 IN ring_carrier O /\ v0 IN ring_carrier O /\ s0 IN J
        ==> EV2 (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                     then f (\i. if i = 0 then m 0 else 0) else &0) w t =
            EV1 f (ring_mul O w t) /\
            EV3 (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1 /\ m 1 = m 2
                     then f (\i. if i = 0 then m 0 else 0) else &0) u0 v0 s0 =
            EV1 f (ring_mul O u0 (ring_mul O v0 s0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(fun th -> if is_eq(concl th) && is_var(lhs(concl th))
                           then SYM th else th) THEN
  MP_TAC(REWRITE_RULE[] (ISPEC
   `\p:(num->num)->int. \m:num->num.
       if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
       then p (\i. if i = 0 then m 0 else 0) else &0` EVE_DIAG2)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!w t. w IN ring_carrier O /\ t IN J
          ==> (EV2:((num->num)->int)->B->B->B)
               (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                    then f (\i. if i = 0 then m 0 else 0) else &0) w t =
              (EV1:((num->num)->int)->B->B) f (ring_mul O w t)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`w1:B`; `t1:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`O:B ring`; `J:B->bool`;
                   `EV2:((num->num)->int)->B->B->B`; `w1:B`; `t1:B`]
      EVE_EV2_HOM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
     [`O:B ring`; `J:B->bool`; `EV1:((num->num)->int)->B->B`;
      `EV2:((num->num)->int)->B->B->B`;
      `\p:(num->num)->int. \m:num->num.
       if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
       then p (\i. if i = 0 then m 0 else 0) else &0`;
      `ring_mul (powser_ring integer_ring {0,1})
         (poly_var integer_ring 0) (poly_var integer_ring 1)`;
      `w1:B`; `t1:B`; `f:(num->num)->int`] EVE_DIAG2_EVAL)) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(FIRST_ASSUM(ACCEPT_TAC o SYM)) THEN
    FIRST_X_ASSUM(MP_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_MUL o check
     (fun th -> can (find_term ((=) `EV2:((num->num)->int)->B->B->B`))
                    (concl th))) THEN
    REWRITE_TAC[el 5 (CONJUNCTS SUBRING_GENERATED)] THEN
    DISCH_THEN(MP_TAC o SPECL [`poly_var integer_ring 0`;
                               `poly_var integer_ring 1`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[POLY_VAR; IN_INSERT];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RATOR_CONV o RATOR_CONV o
                   RAND_CONV) [EVE_DIAG3_EQ] THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`; `EV2:((num->num)->int)->B->B->B`;
                 `EV3:((num->num)->int)->B->B->B->B`;
                 `\m:num->num.
       if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
       then (f:(num->num)->int) (\i. if i = 0 then m 0 else 0) else &0`;
                 `u0:B`; `v0:B`; `s0:B`] TATE_EVAL_EMBED) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(FIRST_ASSUM(ACCEPT_TAC o SYM)) THENL
     [MP_TAC(ISPECL
       [`powser_ring integer_ring {0}`; `powser_ring integer_ring {0,1}`;
        `\p:(num->num)->int. \m:num->num.
           if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
           then p (\i. if i = 0 then m 0 else 0) else &0`;
        `f:(num->num)->int`] RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(SUBST1_TAC o last o CONJUNCTS)] THEN
  SUBGOAL_THEN `(s0:B) IN ring_carrier O` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; RING_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The plain evaluation and the swap.                                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The backward map of RING_ISOMORPHISMS_POWSER_POWSER_RING on series in u   *)
(* only (constants of the outer ring) and on the variables in v.             *)
(* ------------------------------------------------------------------------- *)

let EVP_PSI_CONST = prove
 (`!(r:A ring) (u:V->bool) v a.
        DISJOINT u v /\ a IN ring_carrier(powser_ring r u)
        ==> (\m1 m2. if monomial v m1 /\ monomial u m2
                     then a(monomial_mul m1 m2) else ring_0 r) =
            poly_const (poly_ring r u) a`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[poly_const; POLY_RING; poly_0] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m1:V->num` THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m2:V->num` THEN
  REWRITE_TAC[] THEN
  ASM_CASES_TAC `m1:V->num = monomial_1` THEN
  ASM_REWRITE_TAC[MONOMIAL_1; MONOMIAL_MUL_LID; COND_ID] THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[POWSER_MONOMIALS];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC(MESON[POWSER_MONOMIALS]
   `!p:(V->num)->A m. p IN ring_carrier(powser_ring r u) /\ ~monomial u m
          ==> p m = ring_0 r`) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(m1:V->num = monomial_1)` THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  REWRITE_TAC[monomial; monomial_vars; monomial_mul; monomial_1; FUN_EQ_THM;
              SUBSET; IN_ELIM_THM; SET_RULE
   `DISJOINT (u:V->bool) v <=> !x. ~(x IN u /\ x IN v)`] THEN
  MESON_TAC[ADD_EQ_0]);;

let EVP_PSI_VAR = prove
 (`!(r:A ring) (u:V->bool) v i.
        DISJOINT u v /\ i IN v
        ==> (\m1 m2. if monomial v m1 /\ monomial u m2
                     then poly_var r i (monomial_mul m1 m2) else ring_0 r) =
            poly_var (poly_ring r u) i`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[poly_var; poly_const; POLY_RING; poly_0; poly_1] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m1:V->num` THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m2:V->num` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `monomial (v:V->bool) m1 /\ monomial (u:V->bool) m2 /\
    monomial_mul m1 m2 = monomial_var (i:V) <=>
    m1 = monomial_var i /\ m2 = monomial_1`
  MP_TAC THENL
   [EQ_TAC THENL
     [ALL_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[MONOMIAL_1; MONOMIAL_VAR;
                                     MONOMIAL_MUL_RID]] THEN
    REWRITE_TAC[monomial; monomial_vars; SUBSET; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FUN_EQ_THM]) THEN
    REWRITE_TAC[monomial_mul; monomial_var; monomial_1; FUN_EQ_THM] THEN
    DISCH_TAC THEN CONJ_TAC THEN X_GEN_TAC `j:V` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:V`) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SET_RULE
      `DISJOINT (u:V->bool) v <=> !x. ~(x IN u /\ x IN v)`]) THEN
    ASM_SMT_TAC[ARITH_RULE `a + b = 0 <=> a = 0 /\ b = 0`;
                  ARITH_RULE `a + b = 1 /\ b = 0 ==> a = 1`];
    ALL_TAC] THEN
  MAP_EVERY ASM_CASES_TAC
   [`monomial (v:V->bool) m1`; `monomial (u:V->bool) m2`;
    `monomial_mul m1 m2 = monomial_var (i:V)`;
    `m1:V->num = monomial_var (i:V)`; `m2:V->num = monomial_1`] THEN
  ASM_REWRITE_TAC[COND_ID]);;

(* ------------------------------------------------------------------------- *)
(* The transport: for any inverse pair Phi, Psi of the isomorphism with the  *)
(* values above on constants and variables, the mixed evaluation of Psi p is *)
(* the plain evaluation of p.                                                *)
(* ------------------------------------------------------------------------- *)

let EVP_TRANSPORT = prove
 (`!(r:A ring) (R:B ring) J (h:A->B) (u:V->bool) v xu xv x Phi Psi p.
        ring_isomorphisms(powser_ring (powser_ring r u) v,
                          powser_ring r (u UNION v)) (Phi,Psi) /\
        (!a. a IN ring_carrier(poly_ring r u)
             ==> Psi a = poly_const (poly_ring r u) a) /\
        (!i. i IN v ==> Psi(poly_var r i) = poly_var (poly_ring r u) i) /\
        ring_homomorphism(r,R) h /\ ring_ideal R J /\ adically_complete R J /\
        FINITE u /\ FINITE v /\
        (!i. i IN u ==> x i = xu i) /\ (!i. i IN v ==> x i = xv i) /\
        (!i. i IN u UNION v ==> x i IN J) /\
        p IN ring_carrier(powser_ring r (u UNION v)) /\
        Psi p IN ring_carrier(powser_ring (poly_ring r u) v)
        ==> powser_extend (poly_ring r u,R) J (poly_extend (r,R) h xu) xv
              (Psi p) =
            powser_extend (r,R) J h x p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SUBGOAL_THEN `!i. i IN u UNION v ==> (x:V->B) i IN ring_carrier R`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(powser_ring r (u UNION v),R)
      (powser_extend (r,R) J (h:A->B) (x:V->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_EXTEND THEN
    ASM_REWRITE_TAC[FINITE_UNION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(powser_ring (poly_ring r u) v,
                      powser_ring (powser_ring r u) v)
      (\q:(V->num)->(V->num)->A. q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (r:A ring) (u:V->bool)`;
                   `powser_ring (r:A ring) (u:V->bool)`;
                   `\x:(V->num)->A. x`; `v:V->bool`]
      RING_HOMOMORPHISM_POWSER_RINGS) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      REWRITE_TAC[RING_MONOMORPHISM_POLY_POWSER];
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; o_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) (u:V->bool)`; `R:B ring`; `J:B->bool`;
    `poly_extend (r:A ring,R:B ring) (h:A->B) (xu:V->B)`; `v:V->bool`;
    `xv:V->B`;
    `\q. powser_extend (r:A ring,R:B ring) J (h:A->B) (x:V->B)
           ((Phi:((V->num)->(V->num)->A)->(V->num)->A) q)`;
    `(Psi:((V->num)->A)->(V->num)->(V->num)->A) p`]
   POWSER_EXTEND_UNIQUE) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_SMT_TAC[IN_UNION];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[IN_UNION];
    SUBGOAL_THEN
     `(\q. powser_extend (r,R) J (h:A->B) (x:V->B)
             ((Phi:((V->num)->(V->num)->A)->(V->num)->A) q)) =
      powser_extend (r,R) J h x o Phi o (\q:(V->num)->(V->num)->A. q)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `powser_ring (r:A ring) ((u:V->bool) UNION v)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `powser_ring (powser_ring (r:A ring) (u:V->bool)) (v:V->bool)`
    THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `a:(V->num)->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `poly_const (poly_ring r u) a =
      (Psi:((V->num)->A)->(V->num)->(V->num)->A) a`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(a:(V->num)->A) IN ring_carrier(powser_ring r (u UNION v))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC POWSER_RING_MONO THEN EXISTS_TAC `u:V->bool` THEN
      ASM_SIMP_TAC[POLY_IN_POWSER_RING; SUBSET_UNION];
      ASM_SIMP_TAC[]] THEN
    TRANS_TAC EQ_TRANS `poly_extend (r,R) (h:A->B) (x:V->B) a` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC POWSER_EXTEND_POLY THEN EXISTS_TAC `u UNION v:V->bool` THEN
      ASM_REWRITE_TAC[FINITE_UNION] THEN MATCH_MP_TAC POLY_RING_MONO THEN
      EXISTS_TAC `u:V->bool` THEN ASM_REWRITE_TAC[SUBSET_UNION];
      MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `u:V->bool` THEN
      ASM_SIMP_TAC[IN_UNION]];
    X_GEN_TAC `i:V` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `poly_var (poly_ring r u) i =
      (Psi:((V->num)->A)->(V->num)->(V->num)->A) (poly_var r i)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[POWSER_VAR; IN_UNION] THEN
    TRANS_TAC EQ_TRANS `(x:V->B) i` THEN CONJ_TAC THENL
     [MATCH_MP_TAC POWSER_EXTEND_VAR THEN EXISTS_TAC `u UNION v:V->bool` THEN
      ASM_REWRITE_TAC[FINITE_UNION; IN_UNION];
      ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The mixed evaluation on the series with finitely many u-monomials over    *)
(* each v-monomial, when every variable is evaluated in J.                   *)
(* ------------------------------------------------------------------------- *)

let EVP_MIXED_PLAIN = prove
 (`!(r:A ring) (R:B ring) J (h:A->B) (u:V->bool) v xu xv x p.
        ring_homomorphism(r,R) h /\ ring_ideal R J /\ adically_complete R J /\
        DISJOINT u v /\ FINITE u /\ FINITE v /\
        (!i. i IN u ==> x i = xu i) /\ (!i. i IN v ==> x i = xv i) /\
        (!i. i IN u UNION v ==> x i IN J) /\
        p IN ring_carrier(powser_ring r (u UNION v)) /\
        (!m1. monomial v m1
              ==> FINITE {m2 | monomial u m2 /\
                               ~(p(monomial_mul m1 m2) = ring_0 r)})
        ==> powser_extend (poly_ring r u,R) J (poly_extend (r,R) h xu) xv
              (\m1 m2. if monomial v m1 /\ monomial u m2
                       then p(monomial_mul m1 m2) else ring_0 r) =
            powser_extend (r,R) J h x p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `u:V->bool`; `v:V->bool`]
    RING_ISOMORPHISMS_POWSER_POWSER_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ph,ps = dest_pair(rand(concl th)) in
    MP_TAC(BETA_RULE(ISPECL
     [`r:A ring`; `R:B ring`; `J:B->bool`; `h:A->B`; `u:V->bool`;
      `v:V->bool`; `xu:V->B`; `xv:V->B`; `x:V->B`; ph; ps;
      `p:(V->num)->A`] EVP_TRANSPORT)) THEN
    REWRITE_TAC[th]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [X_GEN_TAC `a:(V->num)->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC EVP_PSI_CONST THEN ASM_SIMP_TAC[POLY_IN_POWSER_RING];
    X_GEN_TAC `i:V` THEN DISCH_TAC THEN
    MATCH_MP_TAC EVP_PSI_VAR THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC POWSER_MIXED_IN_POWSER_POLY THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* B3.                                                                       *)
(* ------------------------------------------------------------------------- *)

let TATE_EVAL_PLAIN_SWAP = prove
 (`!(O:B ring) J EV2 ps G w t.
        ring_ideal O J /\ adically_complete O J /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        ps IN ring_carrier(powser_ring integer_ring {0,1}) /\
        (!m1. monomial {1} m1
              ==> FINITE {m2 | monomial {0} m2 /\
                               ~(ps(monomial_mul m1 m2) = &0)}) /\
        G IN ring_carrier(powser_ring integer_ring {0,1}) /\
        w IN J /\ t IN J
        ==> EV2 ps w t =
            powser_extend (integer_ring,O) J (ring_of_int O)
                          (\i. if i = 0 then w else t) ps /\
            powser_extend (integer_ring,O) J (ring_of_int O)
              (\i. if i = 0 then w else t)
              (\m. G (\i. if i = 0 then m 1 else if i = 1 then m 0 else m i)) =
            powser_extend (integer_ring,O) J (ring_of_int O)
                          (\i. if i = 0 then t else w) G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
  BETA_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `J:B->bool`;
                   `ring_of_int (O:B ring)`;
                   `{0}:num->bool`; `{1}:num->bool`; `\i:num. (w:B)`;
                   `\i:num. (t:B)`; `\i:num. if i = 0 then (w:B) else t`;
                   `ps:(num->num)->int`] EVP_MIXED_PLAIN) THEN
    REWRITE_TAC[INTEGER_RING; SET_RULE `{0} UNION {1} = {0,1}`] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; DISJOINT_SING;
                    FINITE_SING; IN_SING; IN_INSERT; NOT_IN_EMPTY] THEN
    REWRITE_TAC[ARITH_EQ] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `sw = \i:num. if i = 0 then 1 else if i = 1 then 0 else i` THEN
  SUBGOAL_THEN `BIJ (sw:num->num) {0,1} {0,1}` ASSUME_TAC THENL
   [EXPAND_TAC "sw" THEN
    REWRITE_TAC[BIJ; INJ; SURJ; IN_INSERT; NOT_IN_EMPTY] THEN
    REWRITE_TAC[TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;
                FORALL_AND_THM; FORALL_UNWIND_THM2; IMP_CONJ] THEN
    CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k IN {0,1} ==> (@a. a IN {0,1} /\ (sw:num->num) a = k) = sw k`
  ASSUME_TAC THENL
   [EXPAND_TAC "sw" THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    CONV_TAC NUM_REDUCE_CONV THEN X_GEN_TAC `y:num` THEN
    ASM_CASES_TAC `y = 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `y = 1` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\m. (G:(num->num)->int)
           (\i. if i = 0 then m 1 else if i = 1 then m 0 else m i)) =
    poly_reindex integer_ring G sw {0,1} {0,1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[poly_reindex] THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `m:num->num` THEN REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
      X_GEN_TAC `k:num` THEN REWRITE_TAC[] THEN
      ASM_CASES_TAC `k IN {0,1}` THEN ASM_SIMP_TAC[] THENL
       [EXPAND_TAC "sw" THEN
        FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o
          REWRITE_RULE[IN_INSERT; NOT_IN_EMPTY]) THEN
        CONV_TAC NUM_REDUCE_CONV;
        RULE_ASSUM_TAC(REWRITE_RULE[IN_INSERT; NOT_IN_EMPTY;
                                    DE_MORGAN_THM]) THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `monomial_vars (m:num->num) SUBSET {0,1}` THEN
        REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM; IN_INSERT;
                    NOT_IN_EMPTY] THEN
        ASM_SMT_TAC[]];
      MATCH_MP_TAC(MESON[POWSER_MONOMIALS]
       `!p:(num->num)->int m.
            p IN ring_carrier(powser_ring integer_ring {0,1}) /\
            ~monomial {0,1} m
            ==> p m = ring_0 integer_ring`) THEN
      ASM_REWRITE_TAC[monomial] THEN
      UNDISCH_TAC `~(monomial_vars (m:num->num) SUBSET {0,1})` THEN
      REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM; IN_INSERT;
                  NOT_IN_EMPTY; NOT_FORALL_THM; NOT_IMP; DE_MORGAN_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
      DISJ2_TAC THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sw:num->num) 0 = 1 /\ sw 1 = 0` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "sw" THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:num->B. (!i. i IN {0,1} ==> x i IN J)
               ==> ring_homomorphism(powser_ring integer_ring {0,1},O)
                     (powser_extend (integer_ring,O) J (ring_of_int O) x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_EXTEND THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_INSERT;
                    FINITE_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. i IN {0,1} ==> (\i:num. if i = 0 then (w:B) else t) i IN J) /\
    (!i. i IN {0,1} ==> (\i:num. if i = 0 then (t:B) else w) i IN J)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `O:B ring`; `J:B->bool`; `ring_of_int (O:B ring)`;
    `{0,1}:num->bool`; `\i:num. if i = 0 then (t:B) else w`;
    `\q. powser_extend (integer_ring,O:B ring) J (ring_of_int O)
           (\i:num. if i = 0 then (w:B) else t)
           (poly_reindex integer_ring q (sw:num->num) {0,1} {0,1})`;
    `G:(num->num)->int`] POWSER_EXTEND_UNIQUE) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_INSERT;
                  FINITE_EMPTY] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\q. powser_extend (integer_ring,O) J (ring_of_int O)
             (\i:num. if i = 0 then (w:B) else t)
             (poly_reindex integer_ring q (sw:num->num) {0,1} {0,1})) =
      powser_extend (integer_ring,O) J (ring_of_int O)
        (\i:num. if i = 0 then w else t) o
      (\q. poly_reindex integer_ring q sw {0,1} {0,1})`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `powser_ring integer_ring {0,1}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC RING_ISOMORPHISM_POWSER_REINDEX THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:int` THEN DISCH_TAC THEN ASM_SIMP_TAC[POLY_REINDEX_CONST] THEN
    MATCH_MP_TAC POWSER_EXTEND_CONST THEN EXISTS_TAC `{0,1}:num->bool` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_INSERT;
                    FINITE_EMPTY];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[ARITH_EQ] THENL
   [SUBGOAL_THEN
     `poly_reindex integer_ring (poly_var integer_ring 0) sw {0,1} {0,1} =
      poly_var integer_ring 1`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `sw:num->num`; `{0,1}:num->bool`;
                     `{0,1}:num->bool`; `1`] POLY_REINDEX_VAR) THEN
      ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `J:B->bool`;
                   `ring_of_int (O:B ring)`; `{0,1}:num->bool`;
                   `\i:num. if i = 0 then (w:B) else t`; `1`]
      POWSER_EXTEND_VAR) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_INSERT;
                    FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY; ARITH_EQ];
    SUBGOAL_THEN
     `poly_reindex integer_ring (poly_var integer_ring 1) sw {0,1} {0,1} =
      poly_var integer_ring 0`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `sw:num->num`; `{0,1}:num->bool`;
                     `{0,1}:num->bool`; `0`] POLY_REINDEX_VAR) THEN
      ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `J:B->bool`;
                   `ring_of_int (O:B ring)`; `{0,1}:num->bool`;
                   `\i:num. if i = 0 then (w:B) else t`; `0`]
      POWSER_EXTEND_VAR) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_INSERT;
                    FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY; ARITH_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The discriminant and the points.                                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Remove (or use) the assumption v = t for the variable named s.            *)
(* ------------------------------------------------------------------------- *)

let EVC_VAR_TAC (s:string) (ttac:thm_tactic) : tactic =
  FIRST_X_ASSUM(ttac o check (fun th ->
    let l = lhs(concl th) in is_var l && fst(dest_var l) = s));;

(* ------------------------------------------------------------------------- *)
(* C2. Delta of E_q0 is q0 times a unit of O.                                *)
(* ------------------------------------------------------------------------- *)

let TATE_EVAL_DISC = prove
 (`!(L:B ring) Vs O J EV1 a4q a6q q0.
        field L /\ O = subring_generated L Vs /\
        ring_ideal O J /\ adically_complete O J /\
        EV1 = (\f q0. powser_extend (integer_ring,O) J (ring_of_int O)
                                  (\i. q0) f) /\
        a4q IN ring_carrier(powser_ring integer_ring {0}) /\
        a6q IN ring_carrier(powser_ring integer_ring {0}) /\
        a4q monomial_1 = &0 /\ a6q monomial_1 = &0 /\
        a6q (monomial_var 0) = -- &1 /\
        q0 IN J
        ==> ?e. ring_unit O e /\
                ec_disc(L,ring_1 L,ring_0 L,ring_0 L,EV1 a4q q0,EV1 a6q q0) =
                ring_mul L q0 e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_1 L = ring_1 (O:B ring) /\ ring_0 L = ring_0 O /\
    ring_mul L = ring_mul O /\
    (!a b. ec_disc(L,ring_1 L,ring_0 L,ring_0 L,a,b) =
           ec_disc(O,ring_1 O,ring_0 O,ring_0 O,a,b))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; SUBRING_GENERATED;
                    RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
                    RING_OF_NUM_SUBRING_GENERATED];
    ALL_TAC] THEN
  EVC_VAR_TAC "O" (K ALL_TAC) THEN EVC_VAR_TAC "EV1" SUBST1_TAC THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`; `q0:B`; `a4q:(num->num)->int`;
                 `a6q:(num->num)->int`] TPL_EVAL_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(SPECL
   [`a4q:(num->num)->int`; `a6q:(num->num)->int`;
    `ec_c4(powser_ring integer_ring {0:num},
           ring_1(powser_ring integer_ring {0:num}),
           ring_0(powser_ring integer_ring {0:num}),
           ring_0(powser_ring integer_ring {0:num}),
           a4q:(num->num)->int,a6q)`;
    `ec_disc(powser_ring integer_ring {0:num},
             ring_1(powser_ring integer_ring {0:num}),
             ring_0(powser_ring integer_ring {0:num}),
             ring_0(powser_ring integer_ring {0:num}),
             a4q:(num->num)->int,a6q)`] TATE_DISC_SERIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `wd:(num->num)->int` STRIP_ASSUME_TAC o
             CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`; `q0:B`] TPC_EVAL_HOM) THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`; `q0:B`] TPC_EVAL_VAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `powser_extend (integer_ring,O) J (ring_of_int O)
                (\i:num. q0:B) wd` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `powser_ring integer_ring {0:num}` THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o ISPECL [`poly_var integer_ring 0`;
                                 `wd:(num->num)->int`] o
                MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[TPC_VAR; RING_UNIT_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* The two-variable evaluation EV2 at (w, t), w in O and t in J: a ring      *)
(* homomorphism on the subring generated by the FIN2 series                  *)
(* (RING_HOMOMORPHISM_POWSER_EXTEND_MIXED with u = {0}, v = {1}) sending u   *)
(* to w; the subring has the operations of Z[[u,t]] and contains every       *)
(* series supported in {0,1} with m 0 <= 2 m 1 + c (POWSER_BOUNDED_MIXED_2). *)
(* ------------------------------------------------------------------------- *)

let EVC_EV2_HOM = prove
 (`!(O:B ring) J EV2 w t.
        ring_ideal O J /\ adically_complete O J /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        w IN ring_carrier O /\ t IN J
        ==> ring_homomorphism
             (subring_generated (powser_ring integer_ring ({0} UNION {1}))
               {p | p IN ring_carrier
                          (powser_ring integer_ring ({0} UNION {1})) /\
                    !m1. monomial {1} m1
                         ==> FINITE {m2 | monomial {0} m2 /\
                                          ~(p(monomial_mul m1 m2) = &0)}},
              O)
             (\p. EV2 p w t) /\
            EV2 (poly_var integer_ring 0) w t = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `J:B->bool`;
                 `ring_of_int (O:B ring)`; `{0:num}`; `{1:num}`;
                 `\i:num. (w:B)`; `\i:num. (t:B)`]
    RING_HOMOMORPHISM_POWSER_EXTEND_MIXED) THEN
  MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `J:B->bool`;
                 `ring_of_int (O:B ring)`; `{0:num}`; `{1:num}`;
                 `\i:num. (w:B)`; `\i:num. (t:B)`]
    POWSER_EXTEND_MIXED_CONST_VAR) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; IN_SING;
                  FINITE_SING; DISJOINT_SING; FORALL_UNWIND_THM2;
                  INTEGER_RING; ARITH_EQ] THEN
  SIMP_TAC[]);;

let EVC_FIN2 = prove
 (`!(x:(num->num)->int) c.
        (!m. ~(x m = &0) ==> (!k. 2 <= k ==> m k = 0) /\ m 0 <= 2 * m 1 + c)
        ==> x IN ring_carrier
             (subring_generated (powser_ring integer_ring ({0} UNION {1}))
               {p | p IN ring_carrier
                          (powser_ring integer_ring ({0} UNION {1})) /\
                    !m1. monomial {1} m1
                         ==> FINITE {m2 | monomial {0} m2 /\
                                          ~(p(monomial_mul m1 m2) = &0)}})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `x:(num->num)->int`; `c:num`]
    POWSER_BOUNDED_MIXED_2) THEN
  REWRITE_TAC[INTEGER_RING; TSS_IN_POWSER_01] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[IN_ELIM_THM]);;

let EVC_EV2_SUBRING = prove
 (`!(O:B ring) J EV2 w t.
        ring_ideal O J /\ adically_complete O J /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        w IN ring_carrier O /\ t IN J
        ==> ?S. ring_homomorphism(S,O) (\p. EV2 p w t) /\
                (ring_1 (powser_ring integer_ring (:num)) = ring_1 S /\
                 ring_add (powser_ring integer_ring (:num)) = ring_add S /\
                 ring_sub (powser_ring integer_ring (:num)) = ring_sub S /\
                 ring_mul (powser_ring integer_ring (:num)) = ring_mul S /\
                 ring_pow (powser_ring integer_ring (:num)) = ring_pow S) /\
                (!x:(num->num)->int c.
                     (!m. ~(x m = &0)
                          ==> (!k. 2 <= k ==> m k = 0) /\
                              m 0 <= 2 * m 1 + c)
                     ==> x IN ring_carrier S)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP EVC_EV2_HOM) THEN
  DISCH_TAC THEN
  EXISTS_TAC
   `subring_generated (powser_ring integer_ring ({0} UNION {1}))
     {p | p IN ring_carrier(powser_ring integer_ring ({0} UNION {1})) /\
          !m1. monomial {1} m1
               ==> FINITE {m2 | monomial {0} m2 /\
                                ~(p(monomial_mul m1 m2) = &0)}}` THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
                  RING_POW_SUBRING_GENERATED;
                  ISPECL [`integer_ring`; `{0:num} UNION {1}`; `(:num)`]
                    TSS_POWSER_RING_OPS] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EVC_FIN2 THEN
  EXISTS_TAC `c:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* EV2 of a diagonal series is EV1 at q0 = w t (B2, TATE_EVAL_DIAGONAL).     *)
(* ------------------------------------------------------------------------- *)

let EVC_DIAG2 = prove
 (`!(O:B ring) J EV1 EV2 f w t.
        ring_ideal O J /\ adically_complete O J /\
        EV1 = (\f q0. powser_extend (integer_ring,O) J (ring_of_int O)
                                  (\i. q0) f) /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        f IN ring_carrier(powser_ring integer_ring {0}) /\
        w IN ring_carrier O /\ t IN J
        ==> EV2 (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                     then f (\i. if i = 0 then m 0 else 0) else &0) w t =
            EV1 f (ring_mul O w t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`O:B ring`; `J:B->bool`;
    `EV1:((num->num)->int)->B->B`; `EV2:((num->num)->int)->B->B->B`;
    `\(ps:(num->num)->int) (u0:B) (v0:B) (s0:B).
       powser_extend (poly_ring integer_ring {0,1},(O:B ring)) (J:B->bool)
        (poly_extend (integer_ring,O) (ring_of_int O)
           (\i. if i = 0 then u0 else v0))
        (\i. s0)
        (\m1 m2. if monomial {2} m1 /\ monomial {0,1} m2
                 then ps(monomial_mul m1 m2) else &0)`;
    `f:(num->num)->int`; `w:B`; `t:B`; `w:B`; `w:B`; `t:B`]
   TATE_EVAL_DIAGONAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* (I1) evaluated by EV2 at (w, t): the cleared curve equation in O.         *)
(* ------------------------------------------------------------------------- *)

let EVC_EV2_CURVE = prove
 (`!(O:B ring) J EV1 EV2 R u Du XH YH a4q a6q A4 A6 w t.
        ring_ideal O J /\ adically_complete O J /\
        EV1 = (\f q0. powser_extend (integer_ring,O) J (ring_of_int O)
                                  (\i. q0) f) /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        R = powser_ring integer_ring (:num) /\
        u = poly_var integer_ring (0:num) /\
        Du = ring_sub R (ring_1 R) u /\
        XH IN ring_carrier R /\ YH IN ring_carrier R /\
        (!m. ~(XH m = &0) \/ ~(YH m = &0) ==> !k. 2 <= k ==> m k = 0) /\
        (?c. !m. ~(XH m = &0) \/ ~(YH m = &0) ==> m 0 <= 2 * m 1 + c) /\
        a4q IN ring_carrier(powser_ring integer_ring {0}) /\
        a6q IN ring_carrier(powser_ring integer_ring {0}) /\
        A4 = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                  then a4q (\i. if i = 0 then m 0 else 0) else &0) /\
        A6 = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                  then a6q (\i. if i = 0 then m 0 else 0) else &0) /\
        ring_add R (ring_pow R YH 2) (ring_mul R (ring_mul R Du XH) YH) =
        ring_add R (ring_pow R XH 3)
          (ring_add R (ring_mul R (ring_mul R A4 (ring_pow R Du 4)) XH)
                      (ring_mul R A6 (ring_pow R Du 6))) /\
        w IN ring_carrier O /\ t IN J
        ==> EV2 XH w t IN ring_carrier O /\ EV2 YH w t IN ring_carrier O /\
            EV1 a4q (ring_mul O w t) IN ring_carrier O /\
            EV1 a6q (ring_mul O w t) IN ring_carrier O /\
            ring_add O (ring_pow O (EV2 YH w t) 2)
              (ring_mul O (ring_mul O (ring_sub O (ring_1 O) w) (EV2 XH w t))
                          (EV2 YH w t)) =
            ring_add O (ring_pow O (EV2 XH w t) 3)
              (ring_add O
                (ring_mul O
                  (ring_mul O (EV1 a4q (ring_mul O w t))
                              (ring_pow O (ring_sub O (ring_1 O) w) 4))
                  (EV2 XH w t))
                (ring_mul O (EV1 a6q (ring_mul O w t))
                            (ring_pow O (ring_sub O (ring_1 O) w) 6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EVC_VAR_TAC "R" SUBST_ALL_TAC THEN EVC_VAR_TAC "u" SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`; `EV2:((num->num)->int)->B->B->B`;
                 `w:B`; `t:B`] EVC_EV2_SUBRING) THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`; `EV2:((num->num)->int)->B->B->B`;
                 `w:B`; `t:B`] EVC_EV2_HOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:((num->num)->int) ring`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `(XH:(num->num)->int) IN ring_carrier S /\ YH IN ring_carrier S /\
    A4 IN ring_carrier S /\ A6 IN ring_carrier S /\
    poly_var integer_ring 0 IN ring_carrier S`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THENL
     [EXISTS_TAC `c:num` THEN ASM_MESON_TAC[];
      EXISTS_TAC `c:num` THEN ASM_MESON_TAC[];
      EXISTS_TAC `0` THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      EXISTS_TAC `0` THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      EXISTS_TAC `1` THEN REWRITE_TAC[poly_var; INTEGER_RING] THEN
      GEN_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[monomial_var; INT_OF_NUM_EQ; ARITH_EQ] THEN
      CONJ_TAC THENL [GEN_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
                      ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(EV2:((num->num)->int)->B->B->B) A4 w t =
    (EV1:((num->num)->int)->B->B) a4q (ring_mul (O:B ring) w t) /\
    EV2 A6 w t = EV1 a6q (ring_mul O w t)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EVC_VAR_TAC "A4" SUBST1_TAC; EVC_VAR_TAC "A6" SUBST1_TAC] THEN
    MATCH_MP_TAC EVC_DIAG2 THEN EXISTS_TAC `J:B->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EVC_VAR_TAC "EV2" (K ALL_TAC) THEN EVC_VAR_TAC "EV1" (K ALL_TAC) THEN
  EVC_VAR_TAC "A4" (K ALL_TAC) THEN EVC_VAR_TAC "A6" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `(Du:(num->num)->int) IN ring_carrier S /\
    (EV2:((num->num)->int)->B->B->B) Du w t = ring_sub O (ring_1 O) w`
  STRIP_ASSUME_TAC THENL
   [EVC_VAR_TAC "Du" SUBST1_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_1] THEN
    FIRST_ASSUM(MP_TAC o ISPECL [`ring_1 S:(num->num)->int`;
                                 `poly_var integer_ring 0`] o
                MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:(num->num)->int.
      x IN ring_carrier S
      ==> (EV2:((num->num)->int)->B->B->B) x w t IN ring_carrier O`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`S:((num->num)->int) ring`; `O:B ring`;
                   `\p:(num->num)->int.
                      (EV2:((num->num)->int)->B->B->B) p w t`;
                   `x:(num->num)->int`] RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EVC_VAR_TAC "Du" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`S:((num->num)->int) ring`; `O:B ring`;
                 `\p:(num->num)->int.
                    (EV2:((num->num)->int)->B->B->B) p w t`;
                 `XH:(num->num)->int`; `YH:(num->num)->int`;
                 `Du:(num->num)->int`; `A4:(num->num)->int`;
                 `A6:(num->num)->int`] TSE_CURVE_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_THEN `(EV2:((num->num)->int)->B->B->B) A4 w t =
                  (EV1:((num->num)->int)->B->B) a4q (ring_mul O w t)`
     (SUBST1_TAC o SYM);
    UNDISCH_THEN `(EV2:((num->num)->int)->B->B->B) A6 w t =
                  (EV1:((num->num)->int)->B->B) a6q (ring_mul O w t)`
     (SUBST1_TAC o SYM)] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* C1. P(w,t) is a point of E_q0 over L.                                     *)
(* ------------------------------------------------------------------------- *)

let TATE_EVAL_CURVE = prove
 (`!(L:B ring) Vs O J EV1 EV2 P R u Du XH YH a4q a6q A4 A6 w t.
        field L /\ O = subring_generated L Vs /\
        ring_ideal O J /\ adically_complete O J /\
        EV1 = (\f q0. powser_extend (integer_ring,O) J (ring_of_int O)
                                  (\i. q0) f) /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        R = powser_ring integer_ring (:num) /\
        u = poly_var integer_ring (0:num) /\
        Du = ring_sub R (ring_1 R) u /\
        XH IN ring_carrier R /\ YH IN ring_carrier R /\
        (!m. ~(XH m = &0) \/ ~(YH m = &0) ==> !k. 2 <= k ==> m k = 0) /\
        (?c. !m. ~(XH m = &0) \/ ~(YH m = &0) ==> m 0 <= 2 * m 1 + c) /\
        (!a. XH (\i. if i = 0 then a else 0) = if a = 1 then &1 else &0) /\
        (!a. YH (\i. if i = 0 then a else 0) = if a = 2 then &1 else &0) /\
        a4q IN ring_carrier(powser_ring integer_ring {0}) /\
        a6q IN ring_carrier(powser_ring integer_ring {0}) /\
        a4q monomial_1 = &0 /\ a6q monomial_1 = &0 /\
        a6q (monomial_var 0) = -- &1 /\
        A4 = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                  then a4q (\i. if i = 0 then m 0 else 0) else &0) /\
        A6 = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                  then a6q (\i. if i = 0 then m 0 else 0) else &0) /\
        ring_add R (ring_pow R YH 2) (ring_mul R (ring_mul R Du XH) YH) =
        ring_add R (ring_pow R XH 3)
          (ring_add R (ring_mul R (ring_mul R A4 (ring_pow R Du 4)) XH)
                      (ring_mul R A6 (ring_pow R Du 6))) /\
        P = (\w t. if w = ring_1 L then NONE
                   else SOME(ring_div L (EV2 XH w t)
                              (ring_pow L (ring_sub L (ring_1 L) w) 2),
                             ring_div L (EV2 YH w t)
                              (ring_pow L (ring_sub L (ring_1 L) w) 3))) /\
        w IN ring_carrier O /\ t IN J /\ ~(ring_mul O w t = ring_0 O)
        ==> P w t IN
            ec_points(L,ring_1 L,ring_0 L,ring_0 L,EV1 a4q (ring_mul O w t),
                      EV1 a6q (ring_mul O w t))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  EVC_VAR_TAC "O" (ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `ring_mul (O:B ring) w t IN J` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `Vs:B->bool`; `O:B ring`; `J:B->bool`;
                 `EV1:((num->num)->int)->B->B`; `a4q:(num->num)->int`;
                 `a6q:(num->num)->int`; `ring_mul (O:B ring) w t`]
    TATE_EVAL_DISC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`; `EV1:((num->num)->int)->B->B`;
                 `EV2:((num->num)->int)->B->B->B`;
                 `R:((num->num)->int) ring`;
                 `u:(num->num)->int`; `Du:(num->num)->int`;
                 `XH:(num->num)->int`; `YH:(num->num)->int`;
                 `a4q:(num->num)->int`; `a6q:(num->num)->int`;
                 `A4:(num->num)->int`; `A6:(num->num)->int`; `w:B`; `t:B`]
    EVC_EV2_CURVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_1 (O:B ring) = ring_1 L /\ ring_0 O = ring_0 L /\
    ring_add O = ring_add L /\ ring_sub O = ring_sub L /\
    ring_mul O = ring_mul L /\ ring_pow O = ring_pow L`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [UNDISCH_THEN `subring_generated (L:B ring) Vs = O` (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
                RING_POW_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (O:B ring) SUBSET ring_carrier L` ASSUME_TAC THENL
   [UNDISCH_THEN `subring_generated (L:B ring) Vs = O` (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  EVC_VAR_TAC "P" SUBST1_TAC THEN BETA_TAC THEN
  COND_CASES_TAC THENL [REWRITE_TAC[IN; ec_points]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(O:B ring,L) (\x. x)` ASSUME_TAC THENL
   [UNDISCH_THEN `subring_generated (L:B ring) Vs = O` (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `(e:B) IN ring_carrier L /\ ~(e = ring_0 L)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`O:B ring`; `L:B ring`; `\x:B. x`; `e:B`]
      RING_UNIT_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
    concl th = `ring_carrier (O:B ring) SUBSET ring_carrier L`)) THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier O` ASSUME_TAC THENL
   [UNDISCH_TAC `(t:B) IN J` THEN
    MATCH_MP_TAC(SET_RULE `(j:B->bool) SUBSET k ==> x IN j ==> x IN k`) THEN
    MATCH_MP_TAC RING_IDEAL_IMP_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub L (ring_1 L) (w:B) IN ring_carrier L /\
                ~(ring_sub L (ring_1 L) w = ring_0 L)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_div; RING_INV_POW] THEN
  MATCH_MP_TAC TSA_FIELD_POINT THEN ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The group law.                                                            *)
(* ------------------------------------------------------------------------- *)

let EVA_LABELS (names:string list) (th:thm) : tactic =
  EVERY (map2 LABEL_TAC names (CONJUNCTS th));;

(* ------------------------------------------------------------------------- *)
(* Rings with the same operations: the derived operations and both           *)
(* projective addition laws agree.                                           *)
(* ------------------------------------------------------------------------- *)

let EVA_SAME_OPS = prove
 (`!(R:A ring) S.
        ring_0 S = ring_0 R /\ ring_1 S = ring_1 R /\
        ring_neg S = ring_neg R /\ ring_add S = ring_add R /\
        ring_mul S = ring_mul R
        ==> ring_sub S = ring_sub R /\ ring_pow S = ring_pow R /\
            ring_of_num S = ring_of_num R /\ ring_of_int S = ring_of_int R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow (S:A ring) = ring_pow R /\ ring_of_num S = ring_of_num R`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REWRITE_TAC[FUN_EQ_THM] THENL
     [GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ring_pow];
      INDUCT_TAC THEN ASM_REWRITE_TAC[ring_of_num]];
    ASM_REWRITE_TAC[FUN_EQ_THM; ring_sub; ring_of_int]]);;

let EVA_LAWS_OPS = prove
 (`!(R:A ring) S.
        ring_0 S = ring_0 R /\ ring_1 S = ring_1 R /\
        ring_neg S = ring_neg R /\ ring_add S = ring_add R /\
        ring_mul S = ring_mul R
        ==> !a1 a2 a3 a4 a6.
              ec_padd (S,a1,a2,a3,a4,a6) = ec_padd (R,a1,a2,a3,a4,a6) /\
              ec_padd3 (S,a1,a2,a3,a4,a6) = ec_padd3 (R,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
                       STRIP_ASSUME_TAC(MATCH_MP EVA_SAME_OPS th)) THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; ec_padd; ec_ppolar; ec_padd3] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Both laws along a ring homomorphism h : S -> K, for the triples           *)
(* (x d, y, d^3): cross products against a third such triple vanish in K if  *)
(* they vanish in S.                                                         *)
(* ------------------------------------------------------------------------- *)

let EVA_LAW_TAC (padd:string) (homth:thm) (carth:thm) : tactic =
  let lawS = parse_term
   ("("^padd^")(S:A ring,ring_1 S,ring_0 S,ring_0 S,a4:A,a6:A)") in
  let t1 = `(ring_mul (S:A ring) x1 d1,y1:A,ring_pow S d1 3)`
  and t2 = `(ring_mul (S:A ring) x2 d2,y2:A,ring_pow S d2 3)` in
  X_CHOOSE_THEN `X0:A` (X_CHOOSE_THEN `Y0:A` (X_CHOOSE_TAC `Z0:A`))
    (ISPEC (mk_comb(mk_comb(lawS,t1),t2)) PLC_TRIPLE) THEN
  MP_TAC(ISPECL [`S:A ring`; `ring_1 S:A`; `ring_0 S:A`; `ring_0 S:A`;
                 `a4:A`; `a6:A`; `ring_mul S x1 d1:A`; `y1:A`;
                 `ring_pow S d1 3:A`; `ring_mul S x2 d2:A`; `y2:A`;
                 `ring_pow S d2 3:A`; `X0:A`; `Y0:A`; `Z0:A`] carth) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_1; RING_0; RING_MUL; RING_POW]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`S:A ring`; `K:B ring`; `h:A->B`; `ring_1 S:A`;
                 `ring_0 S:A`; `ring_0 S:A`; `a4:A`; `a6:A`;
                 `ring_mul S x1 d1:A`; `y1:A`; `ring_pow S d1 3:A`;
                 `ring_mul S x2 d2:A`; `y2:A`; `ring_pow S d2 3:A`;
                 `X0:A`; `Y0:A`; `Z0:A`] homth) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_1; RING_0; RING_MUL; RING_POW]; ALL_TAC] THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
  REMOVE_THEN "cross" (MP_TAC o SPECL [lawS; `X0:A`; `Y0:A`; `Z0:A`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (MP_TAC o AP_TERM `h:A->B`)) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL; RING_POW]);;

let EVA_LAW_IMAGE = prove
 (`!(S:A ring) (K:B ring) h a4 a6 x1 y1 d1 x2 y2 d2 x3 y3 d3.
        ring_homomorphism(S,K) h /\
        a4 IN ring_carrier S /\ a6 IN ring_carrier S /\
        x1 IN ring_carrier S /\ y1 IN ring_carrier S /\ d1 IN ring_carrier S /\
        x2 IN ring_carrier S /\ y2 IN ring_carrier S /\ d2 IN ring_carrier S /\
        x3 IN ring_carrier S /\ y3 IN ring_carrier S /\ d3 IN ring_carrier S /\
        (!law X Y Z.
           (law = ec_padd(S,ring_1 S,ring_0 S,ring_0 S,a4,a6) \/
            law = ec_padd3(S,ring_1 S,ring_0 S,ring_0 S,a4,a6)) /\
           law (ring_mul S x1 d1,y1,ring_pow S d1 3)
               (ring_mul S x2 d2,y2,ring_pow S d2 3) = (X,Y,Z)
           ==> ring_mul S X y3 = ring_mul S Y (ring_mul S x3 d3) /\
               ring_mul S X (ring_pow S d3 3) =
               ring_mul S Z (ring_mul S x3 d3) /\
               ring_mul S Y (ring_pow S d3 3) = ring_mul S Z y3)
        ==> !law X Y Z.
              (law = ec_padd(K,ring_1 K,ring_0 K,ring_0 K,h a4,h a6) \/
               law = ec_padd3(K,ring_1 K,ring_0 K,ring_0 K,h a4,h a6)) /\
              law (ring_mul K (h x1) (h d1),h y1,ring_pow K (h d1) 3)
                  (ring_mul K (h x2) (h d2),h y2,ring_pow K (h d2) 3) =
              (X,Y,Z)
              ==> ring_mul K X (h y3) =
                  ring_mul K Y (ring_mul K (h x3) (h d3)) /\
                  ring_mul K X (ring_pow K (h d3) 3) =
                  ring_mul K Z (ring_mul K (h x3) (h d3)) /\
                  ring_mul K Y (ring_pow K (h d3) 3) =
                  ring_mul K Z (h y3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "cross" o check (is_forall o concl)) THEN
  SUBGOAL_THEN
   `(h:A->B)(ring_1 S) = ring_1 K /\ h(ring_0 S) = ring_0 K /\
    h(ring_mul S x1 d1) = ring_mul K (h x1) (h d1) /\
    h(ring_mul S x2 d2) = ring_mul K (h x2) (h d2) /\
    h(ring_mul S x3 d3) = ring_mul K (h x3) (h d3) /\
    h(ring_pow S d1 3) = ring_pow K (h d1) 3 /\
    h(ring_pow S d2 3) = ring_pow K (h d2) 3 /\
    h(ring_pow S d3 3) = ring_pow K (h d3) 3`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 th;
      MATCH_MP RING_HOMOMORPHISM_0 th; MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_POW th]);
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
  DISCH_THEN(LABEL_TAC "lawK") THENL
   [EVA_LAW_TAC "ec_padd" EC_PADD_HOMOMORPHISM PLC_PADD_CARRIER;
    EVA_LAW_TAC "ec_padd3" EC_PADD3_HOMOMORPHISM PLC_PADD3_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Over a field: dehomogenizing ec_proj, the triples (x(1-w), y, (1-w)^3) as *)
(* nonzero multiples of ec_proj of the points, and the sum from the cross    *)
(* products of both laws.                                                    *)
(* ------------------------------------------------------------------------- *)

let EVA_DEH_PROJ = prove
 (`!(f:A ring) P X Y Z.
        field f /\ ec_proj f P = (X,Y,Z) /\
        X IN ring_carrier f /\ Y IN ring_carrier f
        ==> (if Z = ring_0 f then NONE
             else SOME(ring_div f X Z,ring_div f Y Z)) = P`,
  GEN_TAC THEN REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[ec_proj; PAIR_EQ] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
                       check (is_var o rhs o concl))) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL; RING_DIV_1]);;

let EVA_PROJ_SCALE = prove
 (`!(f:A ring) w x y.
        field f /\ w IN ring_carrier f /\ x IN ring_carrier f /\
        y IN ring_carrier f /\ (w = ring_1 f ==> ~(y = ring_0 f))
        ==> ?c X Y Z.
              ec_proj f
               (if w = ring_1 f then NONE
                else SOME(ring_div f x
                           (ring_pow f (ring_sub f (ring_1 f) w) 2),
                          ring_div f y
                           (ring_pow f (ring_sub f (ring_1 f) w) 3))) =
              (X,Y,Z) /\
              X IN ring_carrier f /\ Y IN ring_carrier f /\
              Z IN ring_carrier f /\
              c IN ring_carrier f /\ ~(c = ring_0 f) /\
              ring_mul f x (ring_sub f (ring_1 f) w) = ring_mul f c X /\
              y = ring_mul f c Y /\
              ring_pow f (ring_sub f (ring_1 f) w) 3 = ring_mul f c Z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `w = ring_1 (f:A ring)` THEN
  ASM_REWRITE_TAC[ec_proj; PAIR_EQ] THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`y:A`; `ring_0 f:A`; `ring_1 f:A`; `ring_0 f:A`] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_1; RING_0; RING_POW_ZERO; ARITH_EQ;
                 RING_MUL_RZERO; RING_MUL_RID] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `d = ring_sub f (ring_1 f) (w:A)` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier f /\ ~(d = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_pow f d 3:A`; `ring_div f x (ring_pow f d 2):A`;
    `ring_div f y (ring_pow f d 3):A`; `ring_1 f:A`] THEN
  ASM_SIMP_TAC[RING_DIV; RING_POW; RING_1; RING_MUL_RID; FIELD_POW_EQ_0] THEN
  REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_pow f d 2:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_pow f d 3:A`] FIELD_MUL_RINV) THEN
  ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN
  SUBGOAL_THEN
   `ring_inv f (ring_pow f d 2) IN ring_carrier (f:A ring) /\
    ring_inv f (ring_pow f d 3) IN ring_carrier f`
  MP_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_POW]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv f (ring_pow f d 2):A`,`e2:A`) THEN
  SPEC_TAC(`ring_inv f (ring_pow f d 3):A`,`e3:A`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT DISCH_TAC THEN
  CONJ_TAC THEN RING_TAC);;

let EVA_CANCEL_CROSS = prove
 (`!(f:A ring) d c U V W X3 Y3 Z3.
        field f /\
        d IN ring_carrier f /\ c IN ring_carrier f /\
        U IN ring_carrier f /\ V IN ring_carrier f /\ W IN ring_carrier f /\
        X3 IN ring_carrier f /\ Y3 IN ring_carrier f /\
        Z3 IN ring_carrier f /\
        ~(d = ring_0 f) /\ ~(c = ring_0 f) /\
        ring_mul f (ring_mul f d U) (ring_mul f c Y3) =
        ring_mul f (ring_mul f d V) (ring_mul f c X3) /\
        ring_mul f (ring_mul f d U) (ring_mul f c Z3) =
        ring_mul f (ring_mul f d W) (ring_mul f c X3) /\
        ring_mul f (ring_mul f d V) (ring_mul f c Z3) =
        ring_mul f (ring_mul f d W) (ring_mul f c Y3)
        ==> ring_mul f U Y3 = ring_mul f X3 V /\
            ring_mul f U Z3 = ring_mul f X3 W /\
            ring_mul f V Z3 = ring_mul f Y3 W`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_mul f d c:A`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL; FIELD_MUL_EQ_0] THEN
  RING_TAC);;

let EVA_PROJ_NZ = prove
 (`!(f:A ring) P X Y Z.
        field f /\ ec_proj f P = (X,Y,Z)
        ==> ~(X = ring_0 f /\ Y = ring_0 f /\ Z = ring_0 f)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[ec_proj; PAIR_EQ] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
                       check (is_var o rhs o concl))) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL]);;

let EVA_FIELD_TAC (padd:string) (sumth:thm) (homth:thm) (carth:thm) : tactic =
  let law = parse_term ("("^padd^")(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A)") in
  let t1 = `(X1:A,Y1:A,Z1:A)` and t2 = `(X2:A,Y2:A,Z2:A)` in
  let lt = mk_comb(mk_comb(law,t1),t2) in
  let dd = `ring_pow f (ring_mul f c1 c2) 2:A` in
  X_CHOOSE_THEN `U:A` (X_CHOOSE_THEN `V:A` (X_CHOOSE_TAC `W:A`))
    (ISPEC lt PLC_TRIPLE) THEN
  SUBGOAL_THEN `~(U = ring_0 f /\ V = ring_0 f /\ W = ring_0 (f:A ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC (mk_neg(mk_eq(lt,`(ring_0 f,ring_0 f,ring_0 (f:A ring))`)))
    THEN ASM_REWRITE_TAC[PAIR_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `P1:(A#A)option`; `P2:(A#A)option`;
                 `U:A`; `V:A`; `W:A`] sumth) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `U:A`; `V:A`; `W:A`] carth) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `c1:A`; `c2:A`; `U:A`; `V:A`; `W:A`] homth) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "cross" (MP_TAC o SPECL
   [law; mk_comb(mk_comb(`ring_mul (f:A ring)`,dd),`U:A`);
    mk_comb(mk_comb(`ring_mul (f:A ring)`,dd),`V:A`);
    mk_comb(mk_comb(`ring_mul (f:A ring)`,dd),`W:A`)]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; dd; `c3:A`; `U:A`; `V:A`; `W:A`;
                 `X3:A`; `Y3:A`; `Z3:A`] EVA_CANCEL_CROSS) THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL; FIELD_POW_EQ_0; FIELD_MUL_EQ_0] THEN
  STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `if Z3 = ring_0 f then NONE
    else SOME(ring_div f X3 Z3,ring_div (f:A ring) Y3 Z3)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PLC_PROPORTIONAL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EVA_PROJ_NZ THEN EXISTS_TAC `P3:(A#A)option` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC EVA_DEH_PROJ THEN ASM_REWRITE_TAC[]];;

let EVA_FIELD_ADD = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 P1 P2 P3 A1 B1 C1 A2 B2 C2 A3 B3 C3
    c1 c2 c3 X1 Y1 Z1 X2 Y2 Z2 X3 Y3 Z3.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        P1 IN ec_points(f,a1,a2,a3,a4,a6) /\
        P2 IN ec_points(f,a1,a2,a3,a4,a6) /\
        ec_proj f P1 = (X1,Y1,Z1) /\ ec_proj f P2 = (X2,Y2,Z2) /\
        ec_proj f P3 = (X3,Y3,Z3) /\
        X3 IN ring_carrier f /\ Y3 IN ring_carrier f /\ Z3 IN ring_carrier f /\
        c1 IN ring_carrier f /\ c2 IN ring_carrier f /\ c3 IN ring_carrier f /\
        ~(c1 = ring_0 f) /\ ~(c2 = ring_0 f) /\ ~(c3 = ring_0 f) /\
        A1 = ring_mul f c1 X1 /\ B1 = ring_mul f c1 Y1 /\
        C1 = ring_mul f c1 Z1 /\
        A2 = ring_mul f c2 X2 /\ B2 = ring_mul f c2 Y2 /\
        C2 = ring_mul f c2 Z2 /\
        A3 = ring_mul f c3 X3 /\ B3 = ring_mul f c3 Y3 /\
        C3 = ring_mul f c3 Z3 /\
        (!law X Y Z.
           (law = ec_padd(f,a1,a2,a3,a4,a6) \/
            law = ec_padd3(f,a1,a2,a3,a4,a6)) /\
           law (A1,B1,C1) (A2,B2,C2) = (X,Y,Z)
           ==> ring_mul f X B3 = ring_mul f Y A3 /\
               ring_mul f X C3 = ring_mul f Z A3 /\
               ring_mul f Y C3 = ring_mul f Z B3)
        ==> ec_add(f,a1,a2,a3,a4,a6) P1 P2 = P3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "cross" o check (is_forall o concl)) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `P1:(A#A)option`; `X1:A`; `Y1:A`; `Z1:A`] PLC_PROJ_CURVE) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `P2:(A#A)option`; `X2:A`; `Y2:A`; `Z2:A`] PLC_PROJ_CURVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o butlast o CONJUNCTS) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o butlast o CONJUNCTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `P1:(A#A)option`; `P2:(A#A)option`] EC_PADD_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [EVA_FIELD_TAC "ec_padd" EC_PADD_SUM EC_PADD_HOMOGENEOUS
      PLC_PADD_CARRIER;
    EVA_FIELD_TAC "ec_padd3" EC_PADD3_SUM EC_PADD3_HOMOGENEOUS
      PLC_PADD3_CARRIER]);;

let EVA_MUL3 = prove
 (`!(r:A ring) x y z.
        x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_mul r y (ring_mul r x z) = ring_mul r x (ring_mul r y z) /\
            ring_mul r (ring_mul r x y) z = ring_mul r x (ring_mul r y z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Series facts: monomials over {0} and {0,1,2}, the domains of the mixed    *)
(* evaluations (finitely many u-monomials over each t- or s-monomial) for    *)
(* the variables, the embedded and the diagonal series, and the structure    *)
(* facts of the diagonal series A4, A6.                                      *)
(* ------------------------------------------------------------------------- *)

let EVA_MONOMIAL_0 = prove
 (`!m:num->num. monomial {0} m <=> !k. 1 <= k ==> m k = 0`,
  GEN_TAC THEN
  REWRITE_TAC[monomial; monomial_vars; SUBSET; IN_ELIM_THM; IN_SING] THEN
  EQ_TAC THENL
   [MESON_TAC[ARITH_RULE `1 <= (k:num) ==> ~(k = 0)`]; DISCH_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{0}:num->bool` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING];
    ALL_TAC] THEN
  ASM_MESON_TAC[ARITH_RULE `~((k:num) = 0) ==> 1 <= k`]);;

let EVA_FIN3 = prove
 (`!(p:(num->num)->int) c.
        (!m. ~(p m = &0)
             ==> (!k. 3 <= k ==> m k = 0) /\
                 m 0 <= 2 * m 2 + c /\ m 1 <= 2 * m 2 + c)
        ==> p IN ring_carrier(powser_ring integer_ring ({0,1} UNION {2})) /\
            !m1. monomial {2} m1
                 ==> FINITE {m2 | monomial {0,1} m2 /\
                                  ~(p(monomial_mul m1 m2) = &0)}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `p:(num->num)->int`; `c:num`]
    POWSER_BOUNDED_MIXED_3) THEN
  REWRITE_TAC[INTEGER_RING] THEN ANTS_TAC THENL
   [REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM; INTEGER_RING;
                IN_UNIV; MONOMIAL_SUPPORT_012] THEN
    ASM_MESON_TAC[];
    SIMP_TAC[]]);;

let EVA_VAR_FIN3 = prove
 (`!i. i <= 1
       ==> poly_var integer_ring i IN
           ring_carrier(powser_ring integer_ring ({0,1} UNION {2})) /\
           !m1. monomial {2} m1
                ==> FINITE {m2 | monomial {0,1} m2 /\
                                 ~(poly_var integer_ring i
                                    (monomial_mul m1 m2) = &0)}`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC EVA_FIN3 THEN EXISTS_TAC `1` THEN
  REWRITE_TAC[poly_var; INTEGER_RING; monomial_var] THEN GEN_TAC THEN
  COND_CASES_TAC THEN CONV_TAC INT_REDUCE_CONV THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
   (ARITH_RULE `i <= 1 ==> i = 0 \/ i = 1`)) THEN
  REWRITE_TAC[ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[ARITH_RULE `3 <= k ==> ~(k = 0) /\ ~(k = 1)`]);;

let EVA_EMBED_FIN3 = prove
 (`!(ps:(num->num)->int) c X1 X2 X3.
        (!m. ~(ps m = &0) ==> m 0 <= 2 * m 1 + c) /\
        X1 = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
                  then ps (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        X2 = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
                  then ps (\i. if i = 0 then m 1 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        X3 = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1
                  then ps (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0)
        ==> !X. X = X1 \/ X = X2 \/ X = X3
                ==> X IN ring_carrier(powser_ring integer_ring
                                       ({0,1} UNION {2})) /\
                    !m1. monomial {2} m1
                         ==> FINITE {m2 | monomial {0,1} m2 /\
                                          ~(X(monomial_mul m1 m2) = &0)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC EVA_FIN3 THEN EXISTS_TAC `c:num` THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THEN POP_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  REWRITE_TAC[ARITH_EQ] THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let EVA_DIAG_FIN3 = prove
 (`!f:(num->num)->int.
        (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1 /\ m 1 = m 2
             then f (\i. if i = 0 then m 0 else 0) else &0) IN
        ring_carrier(powser_ring integer_ring ({0,1} UNION {2})) /\
        !m1. monomial {2} m1
             ==> FINITE {m2 | monomial {0,1} m2 /\
                              ~((\m. if (!k. 3 <= k ==> m k = 0) /\
                                        m 0 = m 1 /\ m 1 = m 2
                                     then f (\i. if i = 0 then m 0 else 0)
                                     else &0) (monomial_mul m1 m2) = &0)}`,
  GEN_TAC THEN MATCH_MP_TAC EVA_FIN3 THEN EXISTS_TAC `0` THEN
  GEN_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  POP_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

let EVA_DIAG_FACTS = prove
 (`!(f:(num->num)->int) dg.
        dg = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                  then f (\i. if i = 0 then m 0 else 0) else &0)
        ==> dg IN ring_carrier(powser_ring integer_ring (:num)) /\
            (!m. ~(dg m = &0) ==> m 0 = m 1 /\ !k. 2 <= k ==> m k = 0) /\
            dg (\i. 0) = f monomial_1 /\
            dg (\i. if i <= 1 then 1 else 0) = f (monomial_var 0) /\
            (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1 /\ m 1 = m 2
                 then f (\i. if i = 0 then m 0 else 0) else &0) =
            (\m:num->num.
                if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1 /\ m 1 = m 2
                then dg (\i. if i <= 1 then m 0 else 0) else &0)`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM; INTEGER_RING;
                IN_UNIV] THEN
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MATCH_MP_TAC TSE_MONOMIAL_BOUND THEN EXISTS_TAC `2` THEN ASM_MESON_TAC[];
    GEN_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[];
    REWRITE_TAC[monomial_1; COND_ID];
    REWRITE_TAC[monomial_var] THEN CONV_TAC NUM_REDUCE_CONV THEN
    SIMP_TAC[ARITH_RULE `2 <= k ==> ~(k <= 1)`];
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:num->num` THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_LE] THEN CONV_TAC NUM_REDUCE_CONV THEN
    SIMP_TAC[ARITH_RULE `2 <= k ==> ~(k <= 1)`]]);;

(* ------------------------------------------------------------------------- *)
(* The t^0 term: for a series p with t^0 term u^k, the mixed evaluation at   *)
(* (w,t), t in J, is congruent to w^k modulo J; at w = 1 and k = 2 it is a   *)
(* unit (J lies in the Jacobson radical).                                    *)
(* ------------------------------------------------------------------------- *)

let EVA_EV2_T0 = prove
 (`!(O:B ring) J p k w t.
        ring_ideal O J /\ adically_complete O J /\
        p IN ring_carrier(powser_ring integer_ring {0,1}) /\
        (!m1. monomial {1} m1
              ==> FINITE {m2 | monomial {0} m2 /\
                               ~(p(monomial_mul m1 m2) = &0)}) /\
        (!a. p (\i. if i = 0 then a else 0) = if a = k then &1 else &0) /\
        w IN ring_carrier O /\ t IN J
        ==> powser_extend (poly_ring integer_ring {0},O) J
              (poly_extend (integer_ring,O) (ring_of_int O) (\i. w)) (\i. t)
              (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                       then p(monomial_mul m1 m2) else &0) IN
            ring_carrier O /\
            ring_sub O
             (powser_extend (poly_ring integer_ring {0},O) J
               (poly_extend (integer_ring,O) (ring_of_int O) (\i. w)) (\i. t)
               (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                        then p(monomial_mul m1 m2) else &0))
             (ring_pow O w k) IN J`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring integer_ring {0},O)
      (poly_extend (integer_ring,O) (ring_of_int O) (\i:num. w:B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\m1 m2:num->num. if monomial {1} m1 /\ monomial {0} m2
                      then p(monomial_mul m1 m2) else &0) IN
    ring_carrier(powser_ring (poly_ring integer_ring {0}) {1})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `{0:num}`; `{1:num}`;
                   `p:(num->num)->int`] POWSER_MIXED_IN_POWSER_POLY) THEN
    REWRITE_TAC[INTEGER_RING; SET_RULE `{0} UNION {1} = {0,1}`] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring integer_ring {0:num}`; `O:B ring`; `J:B->bool`;
    `poly_extend (integer_ring,O) (ring_of_int O) (\i:num. w:B)`; `{1:num}`;
    `\i:num. t:B`;
    `\m1 m2:num->num. if monomial {1} m1 /\ monomial {0} m2
                      then (p:(num->num)->int)(monomial_mul m1 m2)
                      else &0`]
    POWSER_EXTEND) THEN
  ASM_REWRITE_TAC[FINITE_SING; IN_SING] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  MP_TAC(ISPECL [`poly_ring integer_ring {0:num}`; `O:B ring`; `J:B->bool`;
    `poly_extend (integer_ring,O) (ring_of_int O) (\i:num. w:B)`; `{1:num}`;
    `\i:num. t:B`;
    `\m1 m2:num->num. if monomial {1} m1 /\ monomial {0} m2
                      then (p:(num->num)->int)(monomial_mul m1 m2)
                      else &0`]
    POWSER_EXTEND_SUB_CONSTANT) THEN
  ASM_REWRITE_TAC[FINITE_SING; IN_SING] THEN
  SUBGOAL_THEN
   `poly_extend (integer_ring,O) (ring_of_int O) (\i:num. w:B)
     (\m2. if monomial {1} monomial_1 /\ monomial {0} m2
           then (p:(num->num)->int) (monomial_mul monomial_1 m2) else &0) =
    ring_pow O w k`
  SUBST1_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `(\m2. if monomial {1} monomial_1 /\ monomial {0} m2
          then p (monomial_mul monomial_1 m2) else &0) =
    ring_pow (poly_ring integer_ring {0}) (poly_var integer_ring 0) k`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:num->num` THEN
    REWRITE_TAC[POLY_RING_VAR_POW; MONOMIAL_1; MONOMIAL_MUL_LID;
                INTEGER_RING] THEN
    ASM_CASES_TAC `monomial {0} (m:num->num)` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `m = (\i:num. if i = 0 then m 0 else 0)` SUBST1_TAC THENL
       [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
        REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[EVA_MONOMIAL_0]) THEN
        ASM_ARITH_TAC;
        ASM_REWRITE_TAC[TSS_MONO_U_EQ]];
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[EVA_MONOMIAL_0]) THEN
      REWRITE_TAC[] THEN
      SIMP_TAC[ARITH_RULE `1 <= j ==> ~(j = 0)`]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
                                 POLY_VAR; IN_SING]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `ring_of_int (O:B ring)`;
                 `\i:num. w:B`; `0`] POLY_EXTEND_VAR) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

let EVA_EV2_UNIT = prove
 (`!(O:B ring) J EV2 p t.
        ring_ideal O J /\ adically_complete O J /\
        ~(ring_1 O = ring_0 O) /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        p IN ring_carrier(powser_ring integer_ring {0,1}) /\
        (!m1. monomial {1} m1
              ==> FINITE {m2 | monomial {0} m2 /\
                               ~(p(monomial_mul m1 m2) = &0)}) /\
        (!a. p (\i. if i = 0 then a else 0) = if a = 2 then &1 else &0) /\
        t IN J
        ==> ~(EV2 p (ring_1 O) t = ring_0 O)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`; `p:(num->num)->int`; `2`;
                 `ring_1 O:B`; `t:B`] EVA_EV2_T0) THEN
  ASM_REWRITE_TAC[RING_1; RING_POW_ONE] THEN
  SPEC_TAC(`powser_extend (poly_ring integer_ring {0},O) J
             (poly_extend (integer_ring,O) (ring_of_int O) (\i. ring_1 O))
             (\i. t)
             (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                      then p (monomial_mul m1 m2) else &0):B`,`e:B`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`]
    ADICALLY_COMPLETE_SUBSET_JACOBSON_RADICAL) THEN
  ASM_REWRITE_TAC[SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_sub O e (ring_1 O):B`) THEN
  ASM_REWRITE_TAC[IN_JACOBSON_RADICAL] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_neg O (ring_1 O):B` o CONJUNCT2) THEN
  ASM_SIMP_TAC[RING_NEG; RING_1; RING_RULE
   `ring_sub (r:A ring) (ring_1 r)
      (ring_mul r (ring_sub r e (ring_1 r)) (ring_neg r (ring_1 r))) = e`]
  THEN
  ASM_SMT_TAC[RING_UNIT_0; TRIVIAL_RING_10]);;

(* ------------------------------------------------------------------------- *)
(* The three-variable mixed evaluation at (u0,v0,s0): a ring homomorphism on *)
(* the series with finitely many (u,v)-monomials over each s-monomial, with  *)
(* the values u0 and v0 at the variables 0 and 1.                            *)
(* ------------------------------------------------------------------------- *)

let EVA_EV3_HOM = prove
 (`!(O:B ring) J u0 v0 s0.
        ring_ideal O J /\ adically_complete O J /\
        u0 IN ring_carrier O /\ v0 IN ring_carrier O /\ s0 IN J
        ==> ring_homomorphism
             (subring_generated
               (powser_ring integer_ring ({0,1} UNION {2}))
               {p:(num->num)->int |
                p IN ring_carrier(powser_ring integer_ring
                                   ({0,1} UNION {2})) /\
                !m1. monomial {2} m1
                     ==> FINITE {m2 | monomial {0,1} m2 /\
                                      ~(p(monomial_mul m1 m2) = &0)}},
              O)
             (\p. powser_extend (poly_ring integer_ring {0,1},O) J
                   (poly_extend (integer_ring,O) (ring_of_int O)
                      (\i. if i = 0 then u0 else v0))
                   (\i. s0)
                   (\m1 m2. if monomial {2} m1 /\ monomial {0,1} m2
                            then p(monomial_mul m1 m2) else &0)) /\
            powser_extend (poly_ring integer_ring {0,1},O) J
              (poly_extend (integer_ring,O) (ring_of_int O)
                 (\i. if i = 0 then u0 else v0))
              (\i. s0)
              (\m1 m2. if monomial {2} m1 /\ monomial {0,1} m2
                       then poly_var integer_ring 0 (monomial_mul m1 m2)
                       else &0) = u0 /\
            powser_extend (poly_ring integer_ring {0,1},O) J
              (poly_extend (integer_ring,O) (ring_of_int O)
                 (\i. if i = 0 then u0 else v0))
              (\i. s0)
              (\m1 m2. if monomial {2} m1 /\ monomial {0,1} m2
                       then poly_var integer_ring 1 (monomial_mul m1 m2)
                       else &0) = v0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `DISJOINT {0,1} {2:num} /\ FINITE {2:num} /\
    (!i:num. i IN {0,1} ==> (if i = 0 then u0 else v0:B) IN ring_carrier O) /\
    (!i:num. i IN {2} ==> (s0:B) IN J)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[DISJOINT_INSERT; DISJOINT_EMPTY; IN_SING; ARITH_EQ;
                FINITE_SING; IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `J:B->bool`;
                 `ring_of_int (O:B ring)`; `{0:num,1}`; `{2:num}`;
                 `\i:num. if i = 0 then u0 else v0:B`; `\i:num. s0:B`]
    RING_HOMOMORPHISM_POWSER_EXTEND_MIXED) THEN
  MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `J:B->bool`;
                 `ring_of_int (O:B ring)`; `{0:num,1}`; `{2:num}`;
                 `\i:num. if i = 0 then u0 else v0:B`; `\i:num. s0:B`]
    POWSER_EXTEND_MIXED_CONST_VAR) THEN
  ASM_REWRITE_TAC[INTEGER_RING; RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th)) THEN
  REWRITE_TAC[IN_INSERT; ARITH_EQ] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The points P(w,t): the two-variable values lie in O, and the triple       *)
(* (EV2 XH w t (1-w), EV2 YH w t, (1-w)^3) is a nonzero multiple of          *)
(* ec_proj L (P w t) (at w = 1, EV2 YH 1 t is a unit of O).                  *)
(* ------------------------------------------------------------------------- *)

let EVA_EV2_FACTS = prove
 (`!(O:B ring) J EV2 p k w t.
        ring_ideal O J /\ adically_complete O J /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        p IN ring_carrier(powser_ring integer_ring {0,1}) /\
        (!m1. monomial {1} m1
              ==> FINITE {m2 | monomial {0} m2 /\
                               ~(p(monomial_mul m1 m2) = &0)}) /\
        (!a. p (\i. if i = 0 then a else 0) = if a = k then &1 else &0) /\
        w IN ring_carrier O /\ t IN J
        ==> EV2 p w t IN ring_carrier O /\
            ring_sub O (EV2 p w t) (ring_pow O w k) IN J`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EVA_EV2_T0 THEN ASM_REWRITE_TAC[]);;

let EVA_POINT_SCALE = prove
 (`!(L:B ring) Vs O J EV2 P XH YH w t.
        field L /\ O = subring_generated L Vs /\
        ring_ideal O J /\ adically_complete O J /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        XH IN ring_carrier(powser_ring integer_ring {0,1}) /\
        YH IN ring_carrier(powser_ring integer_ring {0,1}) /\
        (!m1. monomial {1} m1
              ==> FINITE {m2 | monomial {0} m2 /\
                               ~(XH(monomial_mul m1 m2) = &0)}) /\
        (!m1. monomial {1} m1
              ==> FINITE {m2 | monomial {0} m2 /\
                               ~(YH(monomial_mul m1 m2) = &0)}) /\
        (!a. XH (\i. if i = 0 then a else 0) = if a = 1 then &1 else &0) /\
        (!a. YH (\i. if i = 0 then a else 0) = if a = 2 then &1 else &0) /\
        P = (\w t. if w = ring_1 L then NONE
                   else SOME(ring_div L (EV2 XH w t)
                              (ring_pow L (ring_sub L (ring_1 L) w) 2),
                             ring_div L (EV2 YH w t)
                              (ring_pow L (ring_sub L (ring_1 L) w) 3))) /\
        w IN ring_carrier O /\ t IN J
        ==> ?c X Y Z.
              ec_proj L (P w t) = (X,Y,Z) /\
              X IN ring_carrier L /\ Y IN ring_carrier L /\
              Z IN ring_carrier L /\
              c IN ring_carrier L /\ ~(c = ring_0 L) /\
              ring_mul L (EV2 XH w t) (ring_sub L (ring_1 L) w) =
              ring_mul L c X /\
              EV2 YH w t = ring_mul L c Y /\
              ring_pow L (ring_sub L (ring_1 L) w) 3 = ring_mul L c Z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_1 O = ring_1 L /\ ring_0 O = ring_0 (L:B ring) /\
    ring_carrier O SUBSET ring_carrier L`
  (EVA_LABELS ["O1"; "O0"; "OL"]) THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `O:B ring`)) THEN
    REWRITE_TAC[SUBRING_GENERATED; RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`;
                 `EV2:((num->num)->int)->B->B->B`; `XH:(num->num)->int`;
                 `1`; `w:B`; `t:B`] EVA_EV2_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`;
                 `EV2:((num->num)->int)->B->B->B`; `YH:(num->num)->int`;
                 `2`; `w:B`; `t:B`] EVA_EV2_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`;
                 `EV2:((num->num)->int)->B->B->B`; `YH:(num->num)->int`;
                 `t:B`] EVA_EV2_UNIT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "O1" SUBST1_TAC THEN USE_THEN "O0" SUBST1_TAC THEN
    MATCH_MP_TAC FIELD_NONTRIVIAL THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    fst(dest_var(lhs(concl th))) = "P")) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EVA_PROJ_SCALE THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "OL" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "OL" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "OL" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "O1" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    USE_THEN "O0" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The cross products evaluated: the identities of TATE_SERIES_ADD_CROSS,    *)
(* mapped to L by the three-variable evaluation at (u0,v0,s0), a ring        *)
(* homomorphism on the series with finitely many (u,v)-monomials over each   *)
(* s-monomial; B1 and B2 identify the values with the two- and one-variable  *)
(* evaluations.                                                              *)
(* ------------------------------------------------------------------------- *)

let eva_cross_labels =
  ["O"; "J"; "cpl"; "EV1"; "EV2"; "R"; "u"; "Du"; "XHc"; "YHc"; "supp";
   "bd"; "XH0"; "YH0"; "a4c"; "a6c"; "a41"; "a61"; "a6X"; "A4"; "A6";
   "I1"; "v"; "Dv"; "Dw"; "XHu"; "XHv"; "XHw"; "YHu"; "YHv"; "YHw";
   "Nx"; "Ny"; "Sx"; "Mx"; "I2a"; "I2b"; "u0"; "v0"; "s0"];;

let EVA_EVAL_CROSS = prove
 (`!(L:B ring) Vs O J EV1 EV2 R u v Du Dv Dw XH YH a4q a6q A4 A6
   XHu XHv XHw YHu YHv YHw Nx Ny Sx Mx u0 v0 s0 c.
        O = subring_generated L Vs /\
        ring_ideal O J /\ adically_complete O J /\
        EV1 = (\f q0. powser_extend (integer_ring,O) J (ring_of_int O)
                                  (\i. q0) f) /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        R = powser_ring integer_ring (:num) /\
        u = poly_var integer_ring (0:num) /\
        Du = ring_sub R (ring_1 R) u /\
        XH IN ring_carrier R /\ YH IN ring_carrier R /\
        (!m. ~(XH m = &0) \/ ~(YH m = &0) ==> !k. 2 <= k ==> m k = 0) /\
        (!m. ~(XH m = &0) \/ ~(YH m = &0) ==> m 0 <= 2 * m 1 + c) /\
        (!a. XH (\i. if i = 0 then a else 0) = if a = 1 then &1 else &0) /\
        (!a. YH (\i. if i = 0 then a else 0) = if a = 2 then &1 else &0) /\
        a4q IN ring_carrier(powser_ring integer_ring {0}) /\
        a6q IN ring_carrier(powser_ring integer_ring {0}) /\
        a4q monomial_1 = &0 /\ a6q monomial_1 = &0 /\
        a6q (monomial_var 0) = -- &1 /\
        A4 = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                  then a4q (\i. if i = 0 then m 0 else 0) else &0) /\
        A6 = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                  then a6q (\i. if i = 0 then m 0 else 0) else &0) /\
        ring_add R (ring_pow R YH 2) (ring_mul R (ring_mul R Du XH) YH) =
        ring_add R (ring_pow R XH 3)
          (ring_add R (ring_mul R (ring_mul R A4 (ring_pow R Du 4)) XH)
                      (ring_mul R A6 (ring_pow R Du 6))) /\
        v = poly_var integer_ring (1:num) /\
        Dv = ring_sub R (ring_1 R) v /\
        Dw = ring_sub R (ring_1 R) (ring_mul R u v) /\
        XHu = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
                  then XH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        XHv = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
                  then XH (\i. if i = 0 then m 1 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        XHw = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1
                  then XH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        YHu = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
                  then YH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        YHv = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
                  then YH (\i. if i = 0 then m 1 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        YHw = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1
                  then YH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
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
        ring_mul R (ring_mul R Sx Nx) Nx =
        ring_mul R (ring_pow R Dw 2)
          (ring_add R (ring_pow R Ny 2)
                      (ring_mul R (ring_mul R Ny Nx) (ring_mul R Du Dv))) /\
        ring_mul R (ring_mul R YHw Nx) (ring_mul R Du Dv) =
        ring_sub R
          (ring_neg R (ring_mul R (ring_mul R (ring_add R Ny
             (ring_mul R Nx (ring_mul R Du Dv))) XHw) Dw))
          (ring_mul R Mx (ring_pow R Dw 3)) /\
        u0 IN ring_carrier O /\ v0 IN ring_carrier O /\ s0 IN J
        ==> !law X Y Z.
              (law = ec_padd(L,ring_1 L,ring_0 L,ring_0 L,
                             EV1 a4q (ring_mul O u0 (ring_mul O v0 s0)),
                             EV1 a6q (ring_mul O u0 (ring_mul O v0 s0))) \/
               law = ec_padd3(L,ring_1 L,ring_0 L,ring_0 L,
                              EV1 a4q (ring_mul O u0 (ring_mul O v0 s0)),
                              EV1 a6q (ring_mul O u0 (ring_mul O v0 s0)))) /\
              law (ring_mul L (EV2 XH u0 (ring_mul O v0 s0))
                              (ring_sub L (ring_1 L) u0),
                   EV2 YH u0 (ring_mul O v0 s0),
                   ring_pow L (ring_sub L (ring_1 L) u0) 3)
                  (ring_mul L (EV2 XH v0 (ring_mul O u0 s0))
                              (ring_sub L (ring_1 L) v0),
                   EV2 YH v0 (ring_mul O u0 s0),
                   ring_pow L (ring_sub L (ring_1 L) v0) 3) = (X,Y,Z)
              ==> ring_mul L X (EV2 YH (ring_mul O u0 v0) s0) =
                  ring_mul L Y
                   (ring_mul L (EV2 XH (ring_mul O u0 v0) s0)
                      (ring_sub L (ring_1 L) (ring_mul O u0 v0))) /\
                  ring_mul L X
                   (ring_pow L (ring_sub L (ring_1 L) (ring_mul O u0 v0)) 3) =
                  ring_mul L Z
                   (ring_mul L (EV2 XH (ring_mul O u0 v0) s0)
                      (ring_sub L (ring_1 L) (ring_mul O u0 v0))) /\
                  ring_mul L Y
                   (ring_pow L (ring_sub L (ring_1 L) (ring_mul O u0 v0)) 3) =
                  ring_mul L Z (EV2 YH (ring_mul O u0 v0) s0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(EVA_LABELS eva_cross_labels) THEN
  SUBGOAL_THEN
   `XH IN ring_carrier(powser_ring integer_ring {0,1}) /\
    YH IN ring_carrier(powser_ring integer_ring {0,1})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[TSS_IN_POWSER_01] THEN USE_THEN "supp" MP_TAC THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!m1. monomial {1} m1
          ==> FINITE {m2 | monomial {0} m2 /\
                           ~((XH:(num->num)->int)(monomial_mul m1 m2) =
                             &0)}) /\
    (!m1. monomial {1} m1
          ==> FINITE {m2 | monomial {0} m2 /\
                           ~((YH:(num->num)->int)(monomial_mul m1 m2) =
                             &0)})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `XH:(num->num)->int`; `c:num`]
        POWSER_BOUNDED_MIXED_2);
      MP_TAC(ISPECL [`integer_ring`; `YH:(num->num)->int`; `c:num`]
        POWSER_BOUNDED_MIXED_2)] THEN
    (REWRITE_TAC[INTEGER_RING] THEN ANTS_TAC THENL
      [CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; USE_THEN "bd" MP_TAC THEN MESON_TAC[]];
       SIMP_TAC[]]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a4q:(num->num)->int`; `A4:(num->num)->int`]
    EVA_DIAG_FACTS) THEN
  ANTS_TAC THENL [USE_THEN "A4" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(EVA_LABELS ["A4c"; "A4s"; "A40"; "A4X"; "A43"]) THEN
  MP_TAC(ISPECL [`a6q:(num->num)->int`; `A6:(num->num)->int`]
    EVA_DIAG_FACTS) THEN
  ANTS_TAC THENL [USE_THEN "A6" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(EVA_LABELS ["A6c"; "A6s"; "A60"; "A6X"; "A63"]) THEN
  ABBREV_TAC
   `A43 = (\m:num->num.
             if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1 /\ m 1 = m 2
             then (a4q:(num->num)->int) (\i. if i = 0 then m 0 else 0)
             else &0)` THEN
  ABBREV_TAC
   `A63 = (\m:num->num.
             if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1 /\ m 1 = m 2
             then (a6q:(num->num)->int) (\i. if i = 0 then m 0 else 0)
             else &0)` THEN
  ABBREV_TAC
   `EV3 = (\ps u0 v0 s0.
             powser_extend (poly_ring integer_ring {0,1},(O:B ring)) J
              (poly_extend (integer_ring,O) (ring_of_int O)
                 (\i. if i = 0 then u0 else v0))
              (\i. s0)
              (\m1 m2. if monomial {2} m1 /\ monomial {0,1} m2
                       then ps(monomial_mul m1 m2) else &0))` THEN
  ABBREV_TAC
   `S3 = subring_generated
          (powser_ring integer_ring ({0,1} UNION {2}))
          {p:(num->num)->int |
           p IN ring_carrier(powser_ring integer_ring ({0,1} UNION {2})) /\
           !m1. monomial {2} m1
                ==> FINITE {m2 | monomial {0,1} m2 /\
                                 ~(p(monomial_mul m1 m2) = &0)}}` THEN
  SUBGOAL_THEN
   `ring_1 O = ring_1 L /\ ring_0 O = ring_0 (L:B ring) /\
    ring_mul O = ring_mul L /\ ring_sub O = ring_sub L /\
    ring_pow O = ring_pow L /\
    (!(r:((num->num)->int) ring) f.
       ring_homomorphism(r,O) f ==> ring_homomorphism(r,L) f)`
  (EVA_LABELS ["O1"; "O0"; "Omul"; "Osub"; "Opow"; "Ohom"]) THENL
   [USE_THEN "O" SUBST1_TAC THEN
    SIMP_TAC[SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
             RING_POW_SUBRING_GENERATED;
             RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN];
    REMOVE_THEN "O" (K ALL_TAC)] THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`; `u0:B`; `v0:B`; `s0:B`]
    EVA_EV3_HOM) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(EVA_LABELS ["homO"; "h_u"; "h_v"]) THEN
  SUBGOAL_THEN
   `ring_homomorphism(S3:((num->num)->int) ring,L:B ring)
      (\p. (EV3:((num->num)->int)->B->B->B->B) p u0 v0 s0)`
  (LABEL_TAC "hom") THENL
   [USE_THEN "Ohom" MATCH_MP_TAC THEN EXPAND_TAC "S3" THEN
    EXPAND_TAC "EV3" THEN USE_THEN "homO" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 (S3:((num->num)->int) ring) = ring_0 R /\
    ring_1 S3 = ring_1 R /\ ring_neg S3 = ring_neg R /\
    ring_add S3 = ring_add R /\ ring_mul S3 = ring_mul R`
  (LABEL_TAC "ops") THENL
   [EXPAND_TAC "S3" THEN USE_THEN "R" SUBST1_TAC THEN
    REWRITE_TAC[SUBRING_GENERATED; POWSER_RING_CLAUSES];
    ALL_TAC] THEN
  USE_THEN "ops" (EVA_LABELS ["Ssub"; "Spow"; "Snum"; "Sint"] o
                  MATCH_MP EVA_SAME_OPS) THEN
  USE_THEN "ops" (LABEL_TAC "laws" o MATCH_MP EVA_LAWS_OPS) THEN
  SUBGOAL_THEN
   `ring_carrier (S3:((num->num)->int) ring) =
    {p:(num->num)->int |
     p IN ring_carrier(powser_ring integer_ring ({0,1} UNION {2})) /\
     !m1. monomial {2} m1
          ==> FINITE {m2 | monomial {0,1} m2 /\
                           ~(p(monomial_mul m1 m2) = &0)}}`
  (LABEL_TAC "S3c") THENL
   [EXPAND_TAC "S3" THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    MP_TAC(ISPECL [`integer_ring`; `{0:num,1}`; `{2:num}`]
      POWSER_MIXED_SUBRING) THEN
    REWRITE_TAC[INTEGER_RING; DISJOINT_INSERT; DISJOINT_EMPTY; IN_SING;
                ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `u IN ring_carrier (S3:((num->num)->int) ring) /\
    v IN ring_carrier S3 /\
    XHu IN ring_carrier S3 /\ XHv IN ring_carrier S3 /\
    XHw IN ring_carrier S3 /\ YHu IN ring_carrier S3 /\
    YHv IN ring_carrier S3 /\ YHw IN ring_carrier S3 /\
    A43 IN ring_carrier S3 /\ A63 IN ring_carrier S3`
  (LABEL_TAC "atoms") THENL
   [USE_THEN "S3c" SUBST1_TAC THEN
    MP_TAC(ISPECL [`XH:(num->num)->int`; `c:num`; `XHu:(num->num)->int`;
                   `XHv:(num->num)->int`; `XHw:(num->num)->int`]
      EVA_EMBED_FIN3) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "bd" MP_TAC THEN MESON_TAC[];
      DISCH_THEN(LABEL_TAC "eX")] THEN
    MP_TAC(ISPECL [`YH:(num->num)->int`; `c:num`; `YHu:(num->num)->int`;
                   `YHv:(num->num)->int`; `YHw:(num->num)->int`]
      EVA_EMBED_FIN3) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "bd" MP_TAC THEN MESON_TAC[];
      DISCH_THEN(LABEL_TAC "eY")] THEN
    REPEAT CONJ_TAC THEN REWRITE_TAC[IN_ELIM_THM] THENL
     [USE_THEN "u" SUBST1_TAC THEN MATCH_MP_TAC EVA_VAR_FIN3 THEN ARITH_TAC;
      USE_THEN "v" SUBST1_TAC THEN MATCH_MP_TAC EVA_VAR_FIN3 THEN ARITH_TAC;
      USE_THEN "eX" (MP_TAC o SPEC `XHu:(num->num)->int`) THEN REWRITE_TAC[];
      USE_THEN "eX" (MP_TAC o SPEC `XHv:(num->num)->int`) THEN REWRITE_TAC[];
      USE_THEN "eX" (MP_TAC o SPEC `XHw:(num->num)->int`) THEN REWRITE_TAC[];
      USE_THEN "eY" (MP_TAC o SPEC `YHu:(num->num)->int`) THEN REWRITE_TAC[];
      USE_THEN "eY" (MP_TAC o SPEC `YHv:(num->num)->int`) THEN REWRITE_TAC[];
      USE_THEN "eY" (MP_TAC o SPEC `YHw:(num->num)->int`) THEN REWRITE_TAC[];
      FIRST_ASSUM(SUBST1_TAC o SYM o check
        (fun th -> rhs(concl th) = `A43:(num->num)->int`)) THEN
      ACCEPT_TAC(ISPEC `a4q:(num->num)->int` EVA_DIAG_FIN3);
      FIRST_ASSUM(SUBST1_TAC o SYM o check
        (fun th -> rhs(concl th) = `A63:(num->num)->int`)) THEN
      ACCEPT_TAC(ISPEC `a6q:(num->num)->int` EVA_DIAG_FIN3)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Du IN ring_carrier (S3:((num->num)->int) ring) /\
    Dv IN ring_carrier S3 /\ Dw IN ring_carrier S3`
  (LABEL_TAC "Ds") THENL
   [USE_THEN "Du" SUBST1_TAC THEN USE_THEN "Dv" SUBST1_TAC THEN
    USE_THEN "Dw" SUBST1_TAC THEN
    USE_THEN "ops" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "Ssub" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "atoms" (fun th -> SIMP_TAC[RING_SUB; RING_1; RING_MUL; th]);
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`R:((num->num)->int) ring`; `u:(num->num)->int`; `v:(num->num)->int`;
    `Du:(num->num)->int`; `Dv:(num->num)->int`; `Dw:(num->num)->int`;
    `XH:(num->num)->int`; `YH:(num->num)->int`; `A4:(num->num)->int`;
    `A6:(num->num)->int`; `XHu:(num->num)->int`; `XHv:(num->num)->int`;
    `XHw:(num->num)->int`; `YHu:(num->num)->int`; `YHv:(num->num)->int`;
    `YHw:(num->num)->int`; `A43:(num->num)->int`; `A63:(num->num)->int`;
    `Nx:(num->num)->int`; `Ny:(num->num)->int`; `Sx:(num->num)->int`;
    `Mx:(num->num)->int`] TATE_SERIES_ADD_CROSS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           USE_THEN "R" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
           USE_THEN "A40" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
           USE_THEN "A60" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
           USE_THEN "A6X" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
           USE_THEN "A4s" MP_TAC THEN USE_THEN "A6s" MP_TAC THEN
           MESON_TAC[]];
    DISCH_THEN(LABEL_TAC "crossR")] THEN
  USE_THEN "ops" (fun ops -> USE_THEN "Spow" (fun spow ->
    USE_THEN "laws" (fun laws -> USE_THEN "crossR" (MP_TAC o
      REWRITE_RULE[GSYM ops; GSYM spow; GSYM laws])))) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`S3:((num->num)->int) ring`; `L:B ring`;
    `\p. (EV3:((num->num)->int)->B->B->B->B) p u0 v0 s0`;
    `A43:(num->num)->int`; `A63:(num->num)->int`;
    `XHu:(num->num)->int`; `YHu:(num->num)->int`; `Du:(num->num)->int`;
    `XHv:(num->num)->int`; `YHv:(num->num)->int`; `Dv:(num->num)->int`;
    `XHw:(num->num)->int`; `YHw:(num->num)->int`; `Dw:(num->num)->int`]
   EVA_LAW_IMAGE) THEN
  ANTS_TAC THENL
   [USE_THEN "atoms" (fun th -> USE_THEN "Ds" (fun th' ->
      REWRITE_TAC[th; th'])) THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    BETA_TAC THEN DISCH_THEN(LABEL_TAC "crossL")] THEN
  SUBGOAL_THEN
   `(EV3:((num->num)->int)->B->B->B->B) u u0 v0 s0 = u0 /\
    EV3 v u0 v0 s0 = v0`
  (EVA_LABELS ["Eu"; "Ev"]) THENL
   [EXPAND_TAC "EV3" THEN USE_THEN "u" SUBST1_TAC THEN
    USE_THEN "v" SUBST1_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(EV3:((num->num)->int)->B->B->B->B) Du u0 v0 s0 =
    ring_sub L (ring_1 L) u0 /\
    EV3 Dv u0 v0 s0 = ring_sub L (ring_1 L) v0 /\
    EV3 Dw u0 v0 s0 = ring_sub L (ring_1 L) (ring_mul O u0 v0)`
  (EVA_LABELS ["EDu"; "EDv"; "EDw"]) THENL
   [USE_THEN "Omul" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "Du" SUBST1_TAC THEN USE_THEN "Dv" SUBST1_TAC THEN
    USE_THEN "Dw" SUBST1_TAC THEN
    USE_THEN "ops" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "Ssub" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "hom" (fun hth -> USE_THEN "atoms" (fun ath ->
      SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB hth);
               BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL hth);
               BETA_RULE(MATCH_MP RING_HOMOMORPHISM_1 hth);
               RING_1; RING_MUL; ath])) THEN
    USE_THEN "Eu" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "Ev" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`;
                 `EV2:((num->num)->int)->B->B->B`;
                 `EV3:((num->num)->int)->B->B->B->B`;
                 `XH:(num->num)->int`; `u0:B`; `v0:B`; `s0:B`]
    TATE_EVAL_EMBED) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  USE_THEN "XHu" (fun a -> USE_THEN "XHv" (fun b -> USE_THEN "XHw" (fun c ->
    REWRITE_TAC[GSYM a; GSYM b; GSYM c]))) THEN
  DISCH_THEN(EVA_LABELS ["EXu"; "EXv"; "EXw"]) THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`;
                 `EV2:((num->num)->int)->B->B->B`;
                 `EV3:((num->num)->int)->B->B->B->B`;
                 `YH:(num->num)->int`; `u0:B`; `v0:B`; `s0:B`]
    TATE_EVAL_EMBED) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  USE_THEN "YHu" (fun a -> USE_THEN "YHv" (fun b -> USE_THEN "YHw" (fun c ->
    REWRITE_TAC[GSYM a; GSYM b; GSYM c]))) THEN
  DISCH_THEN(EVA_LABELS ["EYu"; "EYv"; "EYw"]) THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`;
                 `EV1:((num->num)->int)->B->B`;
                 `EV2:((num->num)->int)->B->B->B`;
                 `EV3:((num->num)->int)->B->B->B->B`;
                 `a4q:(num->num)->int`; `u0:B`; `s0:B`;
                 `u0:B`; `v0:B`; `s0:B`]
    TATE_EVAL_DIAGONAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM(ACCEPT_TAC o SYM)];
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  FIRST_ASSUM(fun th -> if rhs(concl th) = `A43:(num->num)->int`
                        then REWRITE_TAC[th] else NO_TAC) THEN
  DISCH_THEN(LABEL_TAC "EA4") THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`;
                 `EV1:((num->num)->int)->B->B`;
                 `EV2:((num->num)->int)->B->B->B`;
                 `EV3:((num->num)->int)->B->B->B->B`;
                 `a6q:(num->num)->int`; `u0:B`; `s0:B`;
                 `u0:B`; `v0:B`; `s0:B`]
    TATE_EVAL_DIAGONAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM(ACCEPT_TAC o SYM)];
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  FIRST_ASSUM(fun th -> if rhs(concl th) = `A63:(num->num)->int`
                        then REWRITE_TAC[th] else NO_TAC) THEN
  DISCH_THEN(LABEL_TAC "EA6") THEN
  REMOVE_THEN "crossL" (MP_TAC o REWRITE_RULE[]) THEN
  MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
   ["EA4"; "EA6"; "EXu"; "EXv"; "EXw"; "EYu"; "EYv"; "EYw";
    "EDu"; "EDv"; "EDw"] THEN
  DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* C3. The group law at the points P(w,t): P(u0) + P(v0) = P(u0 v0) on E_q0, *)
(* q0 = u0 v0 s0. The triples of the three points are nonzero multiples of  *)
(* their projective coordinates (EVA_POINT_SCALE), the evaluated cross       *)
(* products vanish for both laws (EVA_EVAL_CROSS), the points are on E_q0    *)
(* and Delta <> 0 (C1, C2), so EVA_FIELD_ADD applies.                        *)
(* ------------------------------------------------------------------------- *)

let eva_add_labels =
  ["fL"; "O"; "J"; "cpl"; "EV1"; "EV2"; "R"; "u"; "Du"; "XHc"; "YHc";
   "supp"; "bd"; "XH0"; "YH0"; "a4c"; "a6c"; "a41"; "a61"; "a6X"; "A4";
   "A6"; "I1"; "v"; "Dv"; "Dw"; "XHu"; "XHv"; "XHw"; "YHu"; "YHv"; "YHw";
   "Nx"; "Ny"; "Sx"; "Mx"; "I2a"; "I2b"; "P"; "u0"; "v0"; "s0"; "q0nz"];;

let EVA_SCALE_TAC (w,t,n) =
  let cv s = mk_var(s^n,`:B`) in
  MP_TAC(ISPECL
   [`L:B ring`; `Vs:B->bool`; `O:B ring`; `J:B->bool`;
    `EV2:((num->num)->int)->B->B->B`; `P:B->B->(B#B)option`;
    `XH:(num->num)->int`; `YH:(num->num)->int`; w; t]
   EVA_POINT_SCALE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN (cv "c") (X_CHOOSE_THEN (cv "X")
   (X_CHOOSE_THEN (cv "Y") (X_CHOOSE_THEN (cv "Z")
    (EVA_LABELS (map (fun s -> s^n)
      ["p"; "Xc"; "Yc"; "Zc"; "cc"; "cnz"; "A"; "B"; "C"]))))));;

let EVA_FINAL_TAC : tactic =
  fun (asl,w as g) ->
    let lab s = concl(assoc s asl) in
    let l,p3 = dest_eq w in
    let f,args = strip_comb l in
    let tup,p1,p2 =
      match args with [a;b;c] -> a,b,c | _ -> failwith "EVA_FINAL_TAC" in
    let rec untup t = try let a,b = dest_pair t in a::untup b with _ -> [t] in
    let cs = untup tup in
    let side n = map (fun s -> lhs(lab(s^n))) ["A";"B";"C"] in
    let vs n = map (fun s -> mk_var(s^n,`:B`)) ["c";"X";"Y";"Z"] in
    let v1 = vs "1" and v2 = vs "2" and v3 = vs "3" in
    let insts =
      cs @ [p1; p2; p3] @ side "1" @ side "2" @ side "3" @
      [hd v1; hd v2; hd v3] @ tl v1 @ tl v2 @ tl v3 in
    (MP_TAC(ISPECL insts EVA_FIELD_ADD) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN
       FIRST [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[RING_0; RING_1]];
       DISCH_THEN ACCEPT_TAC]) g;;

let TATE_EVAL_ADD = prove
 (`!(L:B ring) Vs O J EV1 EV2 P R u v Du Dv Dw XH YH a4q a6q A4 A6
   XHu XHv XHw YHu YHv YHw Nx Ny Sx Mx u0 v0 s0.
        field L /\ O = subring_generated L Vs /\
        ring_ideal O J /\ adically_complete O J /\
        EV1 = (\f q0. powser_extend (integer_ring,O) J (ring_of_int O)
                                  (\i. q0) f) /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        R = powser_ring integer_ring (:num) /\
        u = poly_var integer_ring (0:num) /\
        Du = ring_sub R (ring_1 R) u /\
        XH IN ring_carrier R /\ YH IN ring_carrier R /\
        (!m. ~(XH m = &0) \/ ~(YH m = &0) ==> !k. 2 <= k ==> m k = 0) /\
        (?c. !m. ~(XH m = &0) \/ ~(YH m = &0) ==> m 0 <= 2 * m 1 + c) /\
        (!a. XH (\i. if i = 0 then a else 0) = if a = 1 then &1 else &0) /\
        (!a. YH (\i. if i = 0 then a else 0) = if a = 2 then &1 else &0) /\
        a4q IN ring_carrier(powser_ring integer_ring {0}) /\
        a6q IN ring_carrier(powser_ring integer_ring {0}) /\
        a4q monomial_1 = &0 /\ a6q monomial_1 = &0 /\
        a6q (monomial_var 0) = -- &1 /\
        A4 = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                  then a4q (\i. if i = 0 then m 0 else 0) else &0) /\
        A6 = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                  then a6q (\i. if i = 0 then m 0 else 0) else &0) /\
        ring_add R (ring_pow R YH 2) (ring_mul R (ring_mul R Du XH) YH) =
        ring_add R (ring_pow R XH 3)
          (ring_add R (ring_mul R (ring_mul R A4 (ring_pow R Du 4)) XH)
                      (ring_mul R A6 (ring_pow R Du 6))) /\
        v = poly_var integer_ring (1:num) /\
        Dv = ring_sub R (ring_1 R) v /\
        Dw = ring_sub R (ring_1 R) (ring_mul R u v) /\
        XHu = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
                  then XH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        XHv = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
                  then XH (\i. if i = 0 then m 1 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        XHw = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1
                  then XH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        YHu = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
                  then YH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        YHv = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
                  then YH (\i. if i = 0 then m 1 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        YHw = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1
                  then YH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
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
        ring_mul R (ring_mul R Sx Nx) Nx =
        ring_mul R (ring_pow R Dw 2)
          (ring_add R (ring_pow R Ny 2)
                      (ring_mul R (ring_mul R Ny Nx) (ring_mul R Du Dv))) /\
        ring_mul R (ring_mul R YHw Nx) (ring_mul R Du Dv) =
        ring_sub R
          (ring_neg R (ring_mul R (ring_mul R (ring_add R Ny
             (ring_mul R Nx (ring_mul R Du Dv))) XHw) Dw))
          (ring_mul R Mx (ring_pow R Dw 3)) /\
        P = (\w t. if w = ring_1 L then NONE
                   else SOME(ring_div L (EV2 XH w t)
                              (ring_pow L (ring_sub L (ring_1 L) w) 2),
                             ring_div L (EV2 YH w t)
                              (ring_pow L (ring_sub L (ring_1 L) w) 3))) /\
        u0 IN ring_carrier O /\ v0 IN ring_carrier O /\ s0 IN J /\
        ~(ring_mul O u0 (ring_mul O v0 s0) = ring_0 O)
        ==> ec_add(L,ring_1 L,ring_0 L,ring_0 L,
                   EV1 a4q (ring_mul O u0 (ring_mul O v0 s0)),
                   EV1 a6q (ring_mul O u0 (ring_mul O v0 s0)))
                  (P u0 (ring_mul O v0 s0)) (P v0 (ring_mul O u0 s0)) =
            P (ring_mul O u0 v0) s0`,
  REPEAT GEN_TAC THEN DISCH_THEN(EVA_LABELS eva_add_labels) THEN
  REMOVE_THEN "bd" (X_CHOOSE_THEN `c:num` (LABEL_TAC "bd")) THEN
  MP_TAC(ISPECL
   [`L:B ring`; `Vs:B->bool`; `O:B ring`; `J:B->bool`;
    `EV1:((num->num)->int)->B->B`; `EV2:((num->num)->int)->B->B->B`;
    `R:((num->num)->int) ring`; `u:(num->num)->int`; `v:(num->num)->int`;
    `Du:(num->num)->int`; `Dv:(num->num)->int`; `Dw:(num->num)->int`;
    `XH:(num->num)->int`; `YH:(num->num)->int`;
    `a4q:(num->num)->int`; `a6q:(num->num)->int`;
    `A4:(num->num)->int`; `A6:(num->num)->int`;
    `XHu:(num->num)->int`; `XHv:(num->num)->int`; `XHw:(num->num)->int`;
    `YHu:(num->num)->int`; `YHv:(num->num)->int`; `YHw:(num->num)->int`;
    `Nx:(num->num)->int`; `Ny:(num->num)->int`; `Sx:(num->num)->int`;
    `Mx:(num->num)->int`; `u0:B`; `v0:B`; `s0:B`; `c:num`]
   EVA_EVAL_CROSS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "cross")] THEN
  SUBGOAL_THEN
   `ring_1 O = ring_1 L /\ ring_0 O = ring_0 (L:B ring) /\
    ring_carrier O SUBSET ring_carrier L /\ J SUBSET ring_carrier O`
  (EVA_LABELS ["O1"; "O0"; "OL"; "JO"]) THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "O" SUBST1_TAC THEN REWRITE_TAC[SUBRING_GENERATED];
      USE_THEN "O" SUBST1_TAC THEN REWRITE_TAC[SUBRING_GENERATED];
      USE_THEN "O" SUBST1_TAC THEN
      REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET];
      MATCH_MP_TAC RING_IDEAL_IMP_SUBSET THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s0:B) IN ring_carrier O` (LABEL_TAC "s0O") THENL
   [USE_THEN "JO" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul O v0 s0 IN (J:B->bool) /\ ring_mul O u0 s0 IN J`
  (EVA_LABELS ["vsJ"; "usJ"]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul O u0 (ring_mul O v0 s0) IN (J:B->bool) /\
    ring_mul O u0 v0 IN ring_carrier O`
  (EVA_LABELS ["q0J"; "uvO"]) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `u0:B`; `v0:B`; `s0:B`] EVA_MUL3) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(EVA_LABELS ["q0v"; "q0w"]) THEN
  MP_TAC(ISPECL
   [`L:B ring`; `Vs:B->bool`; `O:B ring`; `J:B->bool`;
    `EV1:((num->num)->int)->B->B`; `EV2:((num->num)->int)->B->B->B`;
    `P:B->B->(B#B)option`; `R:((num->num)->int) ring`;
    `u:(num->num)->int`; `Du:(num->num)->int`;
    `XH:(num->num)->int`; `YH:(num->num)->int`;
    `a4q:(num->num)->int`; `a6q:(num->num)->int`;
    `A4:(num->num)->int`; `A6:(num->num)->int`;
    `u0:B`; `ring_mul O v0 s0:B`] TATE_EVAL_CURVE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           EXISTS_TAC `c:num` THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "P1c")] THEN
  MP_TAC(ISPECL
   [`L:B ring`; `Vs:B->bool`; `O:B ring`; `J:B->bool`;
    `EV1:((num->num)->int)->B->B`; `EV2:((num->num)->int)->B->B->B`;
    `P:B->B->(B#B)option`; `R:((num->num)->int) ring`;
    `u:(num->num)->int`; `Du:(num->num)->int`;
    `XH:(num->num)->int`; `YH:(num->num)->int`;
    `a4q:(num->num)->int`; `a6q:(num->num)->int`;
    `A4:(num->num)->int`; `A6:(num->num)->int`;
    `v0:B`; `ring_mul O u0 s0:B`] TATE_EVAL_CURVE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           EXISTS_TAC `c:num` THEN FIRST_ASSUM ACCEPT_TAC;
           USE_THEN "q0v" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    USE_THEN "q0v" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(LABEL_TAC "P2c")] THEN
  MP_TAC(ISPECL
   [`L:B ring`; `Vs:B->bool`; `O:B ring`; `J:B->bool`;
    `EV1:((num->num)->int)->B->B`;
    `a4q:(num->num)->int`; `a6q:(num->num)->int`;
    `ring_mul O u0 (ring_mul O v0 s0):B`] TATE_EVAL_DISC) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `e:B` (EVA_LABELS ["eu"; "disc"]))] THEN
  SUBGOAL_THEN
   `~(ec_disc(L,ring_1 L,ring_0 L,ring_0 L,
              EV1 (a4q:(num->num)->int)
                  (ring_mul (O:B ring) u0 (ring_mul O v0 s0)),
              EV1 (a6q:(num->num)->int)
                  (ring_mul (O:B ring) u0 (ring_mul O v0 s0))) =
      ring_0 (L:B ring))`
  (LABEL_TAC "dnz") THENL
   [USE_THEN "disc" SUBST1_TAC THEN
    SUBGOAL_THEN `(e:B) IN ring_carrier O /\ ~(e = ring_0 O)`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "eu" (fun th -> REWRITE_TAC[MATCH_MP RING_UNIT_IN_CARRIER th])
      THEN DISCH_THEN SUBST_ALL_TAC THEN
      USE_THEN "eu" (MP_TAC o REWRITE_RULE[RING_UNIT_0; TRIVIAL_RING_10]) THEN
      USE_THEN "O1" SUBST1_TAC THEN USE_THEN "O0" SUBST1_TAC THEN
      MATCH_MP_TAC(TAUT `~p ==> p ==> F`) THEN
      MATCH_MP_TAC FIELD_NONTRIVIAL THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`L:B ring`; `ring_mul O u0 (ring_mul O v0 s0):B`;
                   `e:B`] FIELD_MUL_EQ_0) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "OL" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "JO" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "O0" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `EV1 (a4q:(num->num)->int) (ring_mul (O:B ring) u0 (ring_mul O v0 s0)) IN
    ring_carrier (L:B ring) /\
    EV1 (a6q:(num->num)->int) (ring_mul (O:B ring) u0 (ring_mul O v0 s0)) IN
    ring_carrier L`
  (EVA_LABELS ["a4L"; "a6L"]) THENL
   [CONJ_TAC THEN USE_THEN "OL" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    USE_THEN "EV1" SUBST1_TAC THEN REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `J:B->bool`;
                     `ring_of_int (O:B ring)`; `{0:num}`;
                     `\i:num. ring_mul (O:B ring) u0 (ring_mul O v0 s0)`;
                     `a4q:(num->num)->int`] POWSER_EXTEND);
      MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `J:B->bool`;
                     `ring_of_int (O:B ring)`; `{0:num}`;
                     `\i:num. ring_mul (O:B ring) u0 (ring_mul O v0 s0)`;
                     `a6q:(num->num)->int`] POWSER_EXTEND)] THEN
    (ANTS_TAC THENL
      [REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_SING;
                   IN_SING] THEN
       REPEAT CONJ_TAC THEN TRY GEN_TAC THEN TRY DISCH_TAC THEN
       FIRST_ASSUM ACCEPT_TAC;
       SIMP_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `XH IN ring_carrier(powser_ring integer_ring {0,1}) /\
    YH IN ring_carrier(powser_ring integer_ring {0,1})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[TSS_IN_POWSER_01] THEN USE_THEN "supp" MP_TAC THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!m1. monomial {1} m1
          ==> FINITE {m2 | monomial {0} m2 /\
                           ~((XH:(num->num)->int)(monomial_mul m1 m2) =
                             &0)}) /\
    (!m1. monomial {1} m1
          ==> FINITE {m2 | monomial {0} m2 /\
                           ~((YH:(num->num)->int)(monomial_mul m1 m2) =
                             &0)})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `XH:(num->num)->int`; `c:num`]
        POWSER_BOUNDED_MIXED_2);
      MP_TAC(ISPECL [`integer_ring`; `YH:(num->num)->int`; `c:num`]
        POWSER_BOUNDED_MIXED_2)] THEN
    (REWRITE_TAC[INTEGER_RING] THEN ANTS_TAC THENL
      [CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; USE_THEN "bd" MP_TAC THEN MESON_TAC[]];
       SIMP_TAC[]]);
    ALL_TAC] THEN
  MAP_EVERY EVA_SCALE_TAC
   [`u0:B`,`ring_mul (O:B ring) v0 s0`,"1";
    `v0:B`,`ring_mul (O:B ring) u0 s0`,"2";
    `ring_mul (O:B ring) u0 v0`,`s0:B`,"3"] THEN
  EVA_FINAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The inverse.                                                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The algebra: the (I3) identities through a ring homomorphism, and the     *)
(* division in a field.                                                      *)
(* ------------------------------------------------------------------------- *)

let EVN_HOM_I3 = prove
 (`!(S:A ring) (O:B ring) h X Y X' Y' D E.
        ring_homomorphism(S,O) h /\
        X IN ring_carrier S /\ Y IN ring_carrier S /\
        X' IN ring_carrier S /\ Y' IN ring_carrier S /\
        D IN ring_carrier S /\ E IN ring_carrier S /\
        ring_mul S X' (ring_pow S D 2) = ring_mul S X (ring_pow S E 2) /\
        ring_mul S Y' (ring_pow S D 3) =
        ring_neg S (ring_mul S (ring_pow S E 3)
                               (ring_add S (ring_mul S X D) Y))
        ==> ring_mul O (h X') (ring_pow O (h D) 2) =
            ring_mul O (h X) (ring_pow O (h E) 2) /\
            ring_mul O (h Y') (ring_pow O (h D) 3) =
            ring_neg O (ring_mul O (ring_pow O (h E) 3)
                          (ring_add O (ring_mul O (h X) (h D)) (h Y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `h:A->B`) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `h:A->B`) THEN
  SUBGOAL_THEN `ring_mul S (ring_pow S E 3) (ring_add S (ring_mul S X D) Y) IN
                ring_carrier (S:A ring)` ASSUME_TAC THENL
   [RING_CARRIER_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_MUL; RING_POW; RING_ADD;
    MATCH_MP RING_HOMOMORPHISM_MUL th; MATCH_MP RING_HOMOMORPHISM_POW th;
    MATCH_MP RING_HOMOMORPHISM_ADD th; MATCH_MP RING_HOMOMORPHISM_NEG th]));;

let EVN_FIELD_NEG = prove
 (`!(f:A ring) a b a' b' d e.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        a' IN ring_carrier f /\ b' IN ring_carrier f /\
        d IN ring_carrier f /\ e IN ring_carrier f /\
        ~(d = ring_0 f) /\ ~(e = ring_0 f) /\
        ring_mul f a' (ring_pow f d 2) = ring_mul f a (ring_pow f e 2) /\
        ring_mul f b' (ring_pow f d 3) =
        ring_neg f (ring_mul f (ring_pow f e 3)
                               (ring_add f (ring_mul f a d) b))
        ==> ring_div f a' (ring_pow f e 2) = ring_div f a (ring_pow f d 2) /\
            ring_div f b' (ring_pow f e 3) =
            ring_neg f (ring_add f (ring_div f b (ring_pow f d 3))
                         (ring_add f (ring_mul f (ring_1 f)
                                        (ring_div f a (ring_pow f d 2)))
                                     (ring_0 f)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* The plain evaluation at (w, t) with w, t in J: a ring homomorphism on     *)
(* powser_ring integer_ring {0,1} with the values 1 - w and 1 - t at the     *)
(* series 1 - u and 1 - tv, u and tv the variables 0 and 1 (EVN_PLAIN_HOM);  *)
(* the supports of XH, YH and of their swaps, and the finiteness condition   *)
(* of the mixed evaluation for XH and YH (EVN_SUPPORT, EVN_FIN2).            *)
(* ------------------------------------------------------------------------- *)

let EVN_PLAIN_HOM = prove
 (`!(O:B ring) J w t.
        ring_ideal O J /\ adically_complete O J /\ w IN J /\ t IN J
        ==> ring_homomorphism(powser_ring integer_ring {0,1},O)
              (powser_extend (integer_ring,O) J (ring_of_int O)
                             (\i. if i = 0 then w else t)) /\
            powser_extend (integer_ring,O) J (ring_of_int O)
              (\i. if i = 0 then w else t)
              (ring_sub (powser_ring integer_ring {0,1})
                 (ring_1 (powser_ring integer_ring {0,1}))
                 (poly_var integer_ring 0)) =
            ring_sub O (ring_1 O) w /\
            powser_extend (integer_ring,O) J (ring_of_int O)
              (\i. if i = 0 then w else t)
              (ring_sub (powser_ring integer_ring {0,1})
                 (ring_1 (powser_ring integer_ring {0,1}))
                 (poly_var integer_ring 1)) =
            ring_sub O (ring_1 O) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!v:num. v IN {0,1} ==> (\i. if i = 0 then (w:B) else t) v IN J`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(powser_ring integer_ring {0,1},O)
      (powser_extend (integer_ring,O) J (ring_of_int O)
                     (\i:num. if i = 0 then w else (t:B)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_EXTEND THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_INSERT;
                    FINITE_EMPTY];
    ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_1 th; RING_1; POWSER_VAR;
                 IN_INSERT]) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `J:B->bool`;
      `ring_of_int (O:B ring)`; `{0:num,1}`;
      `\i:num. if i = 0 then w else (t:B)`; `0:num`] POWSER_EXTEND_VAR);
    MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `J:B->bool`;
      `ring_of_int (O:B ring)`; `{0:num,1}`;
      `\i:num. if i = 0 then w else (t:B)`; `1:num`] POWSER_EXTEND_VAR)] THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_INSERT;
                  FINITE_EMPTY; IN_INSERT; ARITH_EQ] THEN
  SIMP_TAC[]);;

let EVN_SUPPORT = prove
 (`!(XH:(num->num)->int) YH.
        (!m. ~(XH m = &0) \/ ~(YH m = &0) ==> !k. 2 <= k ==> m k = 0)
        ==> XH IN ring_carrier(powser_ring integer_ring {0,1}) /\
            YH IN ring_carrier(powser_ring integer_ring {0,1}) /\
            (\m. XH (\i. if i = 0 then m 1 else if i = 1 then m 0 else m i))
            IN ring_carrier(powser_ring integer_ring {0,1}) /\
            (\m. YH (\i. if i = 0 then m 1 else if i = 1 then m 0 else m i))
            IN ring_carrier(powser_ring integer_ring {0,1})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[TSS_IN_POWSER_01] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `m:num->num` THEN DISCH_TAC THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THENL
   [ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC
     `(\i. if i = 0 then m 1 else if i = 1 then m 0 else m i):num->num`);
    FIRST_X_ASSUM(MP_TAC o SPEC
     `(\i. if i = 0 then m 1 else if i = 1 then m 0 else m i):num->num`)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `k:num`) THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= (k:num) ==> ~(k = 0) /\ ~(k = 1)`]);;

let EVN_FIN2 = prove
 (`!(XH:(num->num)->int) (YH:(num->num)->int) c.
        (!m. ~(XH m = &0) \/ ~(YH m = &0) ==> !k. 2 <= k ==> m k = 0) /\
        (!m. ~(XH m = &0) \/ ~(YH m = &0) ==> m 0 <= 2 * m 1 + c)
        ==> (!m1. monomial {1} m1
                  ==> FINITE {m2 | monomial {0} m2 /\
                                   ~(XH(monomial_mul m1 m2) = &0)}) /\
            (!m1. monomial {1} m1
                  ==> FINITE {m2 | monomial {0} m2 /\
                                   ~(YH(monomial_mul m1 m2) = &0)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EVN_SUPPORT) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `XH:(num->num)->int`; `c:num`]
      POWSER_BOUNDED_MIXED_2);
    MP_TAC(ISPECL [`integer_ring`; `YH:(num->num)->int`; `c:num`]
      POWSER_BOUNDED_MIXED_2)] THEN
  REWRITE_TAC[INTEGER_RING] THEN
  (ANTS_TAC THENL [ASM_SMT_TAC[]; SIMP_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* The evaluated identities in O (EVN_SWAP_EVAL), the points in L            *)
(* (EVN_NEG_POINT) and C4.                                                   *)
(* ------------------------------------------------------------------------- *)

let EVN_SWAP_EVAL = prove
 (`!(O:B ring) J EV2 R u tv Du Dt (XH:(num->num)->int) (YH:(num->num)->int)
    w t0 c.
        ring_ideal O J /\ adically_complete O J /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        R = powser_ring integer_ring (:num) /\
        u = poly_var integer_ring (0:num) /\
        Du = ring_sub R (ring_1 R) u /\
        (!m. ~(XH m = &0) \/ ~(YH m = &0) ==> !k. 2 <= k ==> m k = 0) /\
        (!m. ~(XH m = &0) \/ ~(YH m = &0) ==> m 0 <= 2 * m 1 + c) /\
        tv = poly_var integer_ring (1:num) /\
        Dt = ring_sub R (ring_1 R) tv /\
        ring_mul R
          (\m. XH (\i. if i = 0 then m 1 else if i = 1 then m 0 else m i))
          (ring_pow R Du 2) =
        ring_mul R XH (ring_pow R Dt 2) /\
        ring_mul R
          (\m. YH (\i. if i = 0 then m 1 else if i = 1 then m 0 else m i))
          (ring_pow R Du 3) =
        ring_neg R
          (ring_mul R (ring_pow R Dt 3) (ring_add R (ring_mul R XH Du) YH)) /\
        w IN J /\ t0 IN J
        ==> EV2 XH w t0 IN ring_carrier O /\ EV2 YH w t0 IN ring_carrier O /\
            EV2 XH t0 w IN ring_carrier O /\ EV2 YH t0 w IN ring_carrier O /\
            ring_mul O (EV2 XH t0 w)
                       (ring_pow O (ring_sub O (ring_1 O) w) 2) =
            ring_mul O (EV2 XH w t0)
                       (ring_pow O (ring_sub O (ring_1 O) t0) 2) /\
            ring_mul O (EV2 YH t0 w)
                       (ring_pow O (ring_sub O (ring_1 O) w) 3) =
            ring_neg O
              (ring_mul O (ring_pow O (ring_sub O (ring_1 O) t0) 3)
                 (ring_add O (ring_mul O (EV2 XH w t0)
                                         (ring_sub O (ring_1 O) w))
                             (EV2 YH w t0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EVN_SUPPORT) THEN
  MP_TAC(ISPECL [`XH:(num->num)->int`; `YH:(num->num)->int`; `c:num`]
    EVN_FIN2) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    let l = lhs(concl th) in is_var l && not(fst(dest_var l) = "EV2")))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ISPECL [`integer_ring`; `(:num)`; `{0:num,1}`]
    TSS_POWSER_RING_OPS]) THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`; `w:B`; `t0:B`] EVN_PLAIN_HOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`; `t0:B`; `w:B`] EVN_PLAIN_HOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MAP_EVERY (fun (p,a,b) ->
    MP_TAC(ISPECL [`O:B ring`; `J:B->bool`; `EV2:((num->num)->int)->B->B->B`;
                   p; p; a; b] TATE_EVAL_PLAIN_SWAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC])
   [`XH:(num->num)->int`,`w:B`,`t0:B`; `XH:(num->num)->int`,`t0:B`,`w:B`;
    `YH:(num->num)->int`,`w:B`,`t0:B`; `YH:(num->num)->int`,`t0:B`,`w:B`] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    lhs(concl th) = `EV2:((num->num)->int)->B->B->B`)) THEN
  MP_TAC(ISPECL [`powser_ring integer_ring {0,1}`; `O:B ring`;
    `powser_extend (integer_ring,O) J (ring_of_int O)
       (\i:num. if i = 0 then w else (t0:B))`;
    `XH:(num->num)->int`; `YH:(num->num)->int`;
    `(\m. XH (\i. if i = 0 then m 1 else if i = 1 then m 0 else m i)):
     (num->num)->int`;
    `(\m. YH (\i. if i = 0 then m 1 else if i = 1 then m 0 else m i)):
     (num->num)->int`;
    `ring_sub (powser_ring integer_ring {0,1})
       (ring_1 (powser_ring integer_ring {0,1})) (poly_var integer_ring 0)`;
    `ring_sub (powser_ring integer_ring {0,1})
       (ring_1 (powser_ring integer_ring {0,1})) (poly_var integer_ring 1)`]
    EVN_HOM_I3) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_1; POWSER_VAR; IN_INSERT];
                  ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `powser_ring integer_ring {0,1}` THEN ASM_REWRITE_TAC[]);;

let EVN_NEG_POINT = prove
 (`!(L:B ring) Vs O J EV2 P (XH:(num->num)->int) (YH:(num->num)->int) w t0.
        field L /\ O = subring_generated L Vs /\ ring_ideal O J /\
        P = (\w t. if w = ring_1 L then NONE
                   else SOME(ring_div L (EV2 XH w t)
                              (ring_pow L (ring_sub L (ring_1 L) w) 2),
                             ring_div L (EV2 YH w t)
                              (ring_pow L (ring_sub L (ring_1 L) w) 3))) /\
        w IN J /\ t0 IN J /\ ~(ring_1 O IN J) /\
        EV2 XH w t0 IN ring_carrier O /\ EV2 YH w t0 IN ring_carrier O /\
        EV2 XH t0 w IN ring_carrier O /\ EV2 YH t0 w IN ring_carrier O /\
        ring_mul O (EV2 XH t0 w)
                   (ring_pow O (ring_sub O (ring_1 O) w) 2) =
        ring_mul O (EV2 XH w t0)
                   (ring_pow O (ring_sub O (ring_1 O) t0) 2) /\
        ring_mul O (EV2 YH t0 w)
                   (ring_pow O (ring_sub O (ring_1 O) w) 3) =
        ring_neg O
          (ring_mul O (ring_pow O (ring_sub O (ring_1 O) t0) 3)
             (ring_add O (ring_mul O (EV2 XH w t0)
                                     (ring_sub O (ring_1 O) w))
                         (EV2 YH w t0)))
        ==> !a4 a6. P t0 w =
                    ec_neg(L,ring_1 L,ring_0 L,ring_0 L,a4,a6) (P w t0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    lhs(concl th) = `O:B ring`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 SUBRING_GENERATED;
    RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED]) THEN
  MP_TAC(ISPECL [`L:B ring`; `Vs:B->bool`]
    RING_CARRIER_SUBRING_GENERATED_SUBSET) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  REWRITE_TAC[IMP_IMP; SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier L /\ (t0:B) IN ring_carrier L /\
                (EV2:((num->num)->int)->B->B->B) XH w t0 IN ring_carrier L /\
                EV2 YH w t0 IN ring_carrier L /\
                EV2 XH t0 w IN ring_carrier L /\
                EV2 YH t0 w IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(w = ring_1 (L:B ring)) /\ ~(t0 = ring_1 L)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_1 (L:B ring) IN J)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN
  MATCH_MP_TAC EVN_FIELD_NEG THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0]);;

let TATE_EVAL_NEG = prove
 (`!(L:B ring) Vs O J EV1 EV2 P R u tv Du Dt XH YH a4q a6q A4 A6 w t0.
        field L /\ O = subring_generated L Vs /\
        ring_ideal O J /\ adically_complete O J /\
        EV1 = (\f q0. powser_extend (integer_ring,O) J (ring_of_int O)
                                  (\i. q0) f) /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        R = powser_ring integer_ring (:num) /\
        u = poly_var integer_ring (0:num) /\
        Du = ring_sub R (ring_1 R) u /\
        XH IN ring_carrier R /\ YH IN ring_carrier R /\
        (!m. ~(XH m = &0) \/ ~(YH m = &0) ==> !k. 2 <= k ==> m k = 0) /\
        (?c. !m. ~(XH m = &0) \/ ~(YH m = &0) ==> m 0 <= 2 * m 1 + c) /\
        (!a. XH (\i. if i = 0 then a else 0) = if a = 1 then &1 else &0) /\
        (!a. YH (\i. if i = 0 then a else 0) = if a = 2 then &1 else &0) /\
        a4q IN ring_carrier(powser_ring integer_ring {0}) /\
        a6q IN ring_carrier(powser_ring integer_ring {0}) /\
        a4q monomial_1 = &0 /\ a6q monomial_1 = &0 /\
        a6q (monomial_var 0) = -- &1 /\
        A4 = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                  then a4q (\i. if i = 0 then m 0 else 0) else &0) /\
        A6 = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                  then a6q (\i. if i = 0 then m 0 else 0) else &0) /\
        ring_add R (ring_pow R YH 2) (ring_mul R (ring_mul R Du XH) YH) =
        ring_add R (ring_pow R XH 3)
          (ring_add R (ring_mul R (ring_mul R A4 (ring_pow R Du 4)) XH)
                      (ring_mul R A6 (ring_pow R Du 6))) /\
        tv = poly_var integer_ring (1:num) /\
        Dt = ring_sub R (ring_1 R) tv /\
        ring_mul R
          (\m. XH (\i. if i = 0 then m 1 else if i = 1 then m 0 else m i))
          (ring_pow R Du 2) =
        ring_mul R XH (ring_pow R Dt 2) /\
        ring_mul R
          (\m. YH (\i. if i = 0 then m 1 else if i = 1 then m 0 else m i))
          (ring_pow R Du 3) =
        ring_neg R
          (ring_mul R (ring_pow R Dt 3) (ring_add R (ring_mul R XH Du) YH)) /\
        P = (\w t. if w = ring_1 L then NONE
                   else SOME(ring_div L (EV2 XH w t)
                              (ring_pow L (ring_sub L (ring_1 L) w) 2),
                             ring_div L (EV2 YH w t)
                              (ring_pow L (ring_sub L (ring_1 L) w) 3))) /\
        w IN J /\ t0 IN J /\ ~(ring_1 O IN J)
        ==> P t0 w =
            ec_neg(L,ring_1 L,ring_0 L,ring_0 L,EV1 a4q (ring_mul O w t0),
                   EV1 a6q (ring_mul O w t0)) (P w t0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:B ring`; `J:B->bool`; `EV2:((num->num)->int)->B->B->B`;
    `R:((num->num)->int)ring`; `u:(num->num)->int`; `tv:(num->num)->int`;
    `Du:(num->num)->int`; `Dt:(num->num)->int`; `XH:(num->num)->int`;
    `YH:(num->num)->int`; `w:B`; `t0:B`; `c:num`] EVN_SWAP_EVAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `Vs:B->bool`; `O:B ring`; `J:B->bool`;
    `EV2:((num->num)->int)->B->B->B`; `P:B->B->(B#B)option`;
    `XH:(num->num)->int`; `YH:(num->num)->int`; `w:B`; `t0:B`]
    EVN_NEG_POINT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN MATCH_ACCEPT_TAC]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ectateeval_iface;;
type_invention_error := ellport_ectateeval_tie;;
