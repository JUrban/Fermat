(* ========================================================================= *)
(* Modularity lifting: THE RUNG OF LINE TYPE ON CORNER REALIZATIONS at a     *)
(* prime q that does not divide the level N (level N to N q, the operator    *)
(* U_q of the upper level acting through a root of X^2 - T_q X + q).         *)
(*                                                                           *)
(* The setting is that of FLT/ml_aut_rungsq.ml: corner realizations          *)
(* (eT, bT, n, es, ms, i0, pik, e) of the level N and (eT', .., e') of the   *)
(* level N q, the localized modules Mo, Mo' with the actions of the local    *)
(* anemic Hecke algebras Th, Th'. New: an element a of Th with               *)
(*   a a + q = tq a  on Mo,  tq an element of Th that acts on Mo as T_q,     *)
(* and whose residue is the value thetabar' (INL q) of the system of the     *)
(* upper level at U_q.                                                       *)
(*                                                                           *)
(* MAIN STATEMENTS                                                           *)
(*  MLRLN_RUNG_MAPS: there are O-linear maps io : Mo -> Mo', jo : Mo' -> Mo  *)
(*    with: jo adjoint to io for the pairings; io commutes with the T_l, l   *)
(*    outside sp; jo o io = eT dl with dl = (a tq a - a (q + 1)) -           *)
(*    ((q + 1) a - tq); io x in w Mo' only for x in w Mo (w a generator of   *)
(*    the maximal ideal of O: Ihara's lemma); io injective.                  *)
(*  MLRLN_RUNG_MAPS_UP: the same with the operator A of a on the classes of  *)
(*    the level N and the two equations that say what the maps are:          *)
(*    e' o io = (i_1 o A - i_q) o e and e o jo = es i0 o (A o j_q - j_1) o   *)
(*    e'. MLRLN_RUNG_MAPS is derived from it.                                *)
(*  MLRLN_DELTA_IDEAL: for a ring homomorphism ev with ev a and              *)
(*    (ev a)^2 - q units, ev dl generates the ideal of (ev a)^2 - 1.         *)
(*                                                                           *)
(* HOW THE PROOFS GO. On H^1, for an operator A of the operator algebra of   *)
(* the level N that acts on the corner as a: io is e'^-1 o up o e with up =  *)
(* i_1 o A - i_q (mlrln_up) and jo is e^-1 o es i0 o down o e' with down =   *)
(* A o j_q - j_1 (mlrln_down). The table of the degeneracy maps at a prime   *)
(* (COHCARRIER_DEGENERACY_TABLE_PRIME: j_q i_1 = T_q = j_1 i_q, j_1 i_1 =    *)
(* q + 1 = j_q i_q) gives down o up; U_q i_1 = i_1 T_q - i_q and U_q i_q =   *)
(* q i_1 (COHCARRIER_HECKE_T_I_DEG_INTERCHANGE, .._Q_EQ_SMUL) give U_q o     *)
(* up = up o A on the corner, so that up maps the corner of the level N      *)
(* into the corner of the level N q whose system has the residue of a at     *)
(* U_q (MLRCOMB_CORNER_INTERTWINING). IHARA'S LEMMA for the pair of levels   *)
(* N, N q (ML_IHARA_KERNEL_PAIR), reduced modulo w and divided on the        *)
(* non-Eisenstein corner, gives saturation and injectivity.                  *)
(*                                                                           *)
(* The file defines two constants (mlrln_up, mlrln_down), pins the numeral   *)
(* priorities after its needs lines and restores the interface at its end;   *)
(* two type abbreviations are used inside the file only.                     *)
(* ========================================================================= *)

let ml_aut_rungln_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* The corner of a level with primes of line type; in its closure the        *)
(* insert rung (FLT/ml_aut_rungsq.ml), the raising combination, Ihara's      *)
(* lemma and the proof tools MLHK_LABELS, MLRK_USE.                          *)
needs "FLT/ml_aut_cornermult_ln.ml";;
(* COHCARRIER_DEGENERACY_TABLE_PRIME *)
type_invention_error := false;;
needs "FLT/cohdescent.ml";;
(* COHCARRIER_HECKE_T_I_DEG_INTERCHANGE; with it COHCARRIER_HECKE_T_I_DEG_   *)
(* Q_EQ_SMUL (FLT/cohuq.ml)                                                  *)
type_invention_error := false;;
(* COHCARRIER_HECKE_LOWER_EQ_HECKE_T_TOP_PRIME *)
type_invention_error := false;;
(* COHCARRIER_PRE_H_FULL_UNIT_GROUP *)
type_invention_error := false;;
needs "FLT/cohrungtside.ml";;
type_invention_error := true;;

let ml_aut_rungln_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* Two type abbreviations for the quotations of the last proofs: the type    *)
(* of the elements of the localized modules and of the local Hecke algebras. *)

new_type_abbrev("mlrln_xt",
  hd(snd(dest_type(type_of
   `FST(cohcarrier_ml_at (O:R ring) N
         (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
         thetabar)`))));;
new_type_abbrev("mlrln_th",
  hd(snd(dest_type(type_of
   `hecke_local_algebra (O:R ring) (gamma0_hecke_algebra N sp) (k:K ring)
      pl theta`))));;

(* ========================================================================= *)
(* The constant of a rung of line type. Let x be a root of X^2 - y X + c.    *)
(* The element d = (x y x - x (c + 1)) - ((c + 1) x - y) satisfies x d =     *)
(* (x^2 - 1) (x^2 - c); so where x and x^2 - c are units, d generates the    *)
(* ideal of x^2 - 1.                                                         *)
(* ========================================================================= *)

(* Membership in the carrier of a ring for a term made of ring operations,  *)
(* from the memberships of its atoms among the assumptions.                 *)

let MLRLN_RING_CARRIER_TAC : tactic =
  REPEAT CONJ_TAC THEN
  REPEAT(FIRST [MATCH_MP_TAC RING_SUB; MATCH_MP_TAC RING_MUL;
                MATCH_MP_TAC RING_ADD; MATCH_MP_TAC RING_POW;
                MATCH_MP_TAC RING_NEG] THEN
         REPEAT CONJ_TAC) THEN
  ASM_REWRITE_TAC[RING_OF_NUM; RING_1; RING_0];;

let MLRLN_DELTA_IDENTITY = prove
 (`!(r:A ring) x y c.
        x IN ring_carrier r /\ y IN ring_carrier r /\ c IN ring_carrier r /\
        ring_add r (ring_mul r x x) c = ring_mul r y x
        ==> ring_mul r x
             (ring_sub r
               (ring_sub r (ring_mul r (ring_mul r x y) x)
                           (ring_mul r x (ring_add r c (ring_1 r))))
               (ring_sub r (ring_mul r (ring_add r c (ring_1 r)) x) y)) =
            ring_mul r (ring_sub r (ring_pow r x 2) (ring_1 r))
                       (ring_sub r (ring_pow r x 2) c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  TRANS_TAC EQ_TRANS
   `ring_add r
     (ring_mul r (ring_sub r (ring_pow r x 2) (ring_1 r))
                 (ring_sub r (ring_pow r x 2) c))
     (ring_mul r (ring_add r (ring_mul r x x) (ring_1 r))
        (ring_sub r (ring_mul r y x) (ring_add r (ring_mul r x x) c))):A` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl)) THEN
    REPEAT(POP_ASSUM MP_TAC) THEN REPEAT DISCH_TAC THEN RING_TAC;
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL; RING_MUL_RZERO; RING_ADD_RZERO;
                 RING_ADD; RING_SUB; RING_POW; RING_1] THEN
    RING_TAC]);;

let MLRLN_UNIT_SCALE = prove
 (`!(r:A ring) x xi d s1 s2.
        x IN ring_carrier r /\ xi IN ring_carrier r /\
        d IN ring_carrier r /\ s1 IN ring_carrier r /\
        s2 IN ring_carrier r /\
        ring_mul r xi x = ring_1 r /\
        ring_mul r x d = ring_mul r s1 s2
        ==> d = ring_mul r (ring_mul r xi s2) s1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN RING_TAC);;

let MLRLN_DELTA_IDEAL = prove
 (`!(t:T ring) (l:L ring) (ev:T->L) a tq q.
        ring_homomorphism (t,l) ev /\ a IN ring_carrier t /\
        tq IN ring_carrier t /\
        ring_add l (ring_mul l (ev a) (ev a)) (ring_of_num l q) =
        ring_mul l (ev tq) (ev a) /\
        ring_unit l (ev a) /\
        ring_unit l (ring_sub l (ring_pow l (ev a) 2) (ring_of_num l q))
        ==> ideal_generated l
             {ev (ring_sub t
                   (ring_sub t (ring_mul t (ring_mul t a tq) a)
                               (ring_mul t a (ring_of_num t (q + 1))))
                   (ring_sub t (ring_mul t (ring_of_num t (q + 1)) a) tq))} =
            ideal_generated l {ring_sub l (ring_pow l (ev a) 2) (ring_1 l)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(ev:T->L) a IN ring_carrier l /\ ev tq IN ring_carrier l /\
    ring_inv l (ev a) IN ring_carrier l /\
    ring_unit l (ring_inv l (ev a)) /\
    ring_mul l (ring_inv l (ev a)) (ev a) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_INV; RING_UNIT_INV;
                  RING_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul t a tq IN ring_carrier t /\
    ring_mul t (ring_mul t a tq) a IN ring_carrier t /\
    ring_mul t a (ring_of_num t (q + 1)) IN ring_carrier t /\
    ring_mul t (ring_of_num t (q + 1)) a IN ring_carrier t /\
    ring_sub t (ring_mul t (ring_mul t a tq) a)
               (ring_mul t a (ring_of_num t (q + 1))) IN ring_carrier t /\
    ring_sub t (ring_mul t (ring_of_num t (q + 1)) a) (tq:T) IN
    ring_carrier t`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_SUB; RING_MUL; RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ev:T->L)
     (ring_sub t
       (ring_sub t (ring_mul t (ring_mul t a tq) a)
                   (ring_mul t a (ring_of_num t (q + 1))))
       (ring_sub t (ring_mul t (ring_of_num t (q + 1)) a) tq)) =
    ring_sub l
     (ring_sub l (ring_mul l (ring_mul l (ev a) (ev tq)) (ev a))
                 (ring_mul l (ev a)
                    (ring_add l (ring_of_num l q) (ring_1 l))))
     (ring_sub l (ring_mul l (ring_add l (ring_of_num l q) (ring_1 l))
                             (ev a)) (ev tq))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_OF_NUM;
      MATCH_MP RING_HOMOMORPHISM_SUB th; MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l
     (ring_sub l (ring_mul l (ring_mul l ((ev:T->L) a) (ev tq)) (ev a))
                 (ring_mul l (ev a)
                    (ring_add l (ring_of_num l q) (ring_1 l))))
     (ring_sub l (ring_mul l (ring_add l (ring_of_num l q) (ring_1 l))
                             (ev a)) (ev tq)) IN ring_carrier l /\
    ring_sub l (ring_pow l ((ev:T->L) a) 2) (ring_1 l) IN ring_carrier l /\
    ring_sub l (ring_pow l (ev a) 2) (ring_of_num l q) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [MLRLN_RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `(ev:T->L) a`; `(ev:T->L) tq`;
                 `ring_of_num (l:L ring) q`] MLRLN_DELTA_IDENTITY) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`l:L ring`; `(ev:T->L) a`; `ring_inv l ((ev:T->L) a)`;
    `ring_sub l
     (ring_sub l (ring_mul l (ring_mul l ((ev:T->L) a) (ev tq)) (ev a))
                 (ring_mul l (ev a)
                    (ring_add l (ring_of_num l q) (ring_1 l))))
     (ring_sub l (ring_mul l (ring_add l (ring_of_num l q) (ring_1 l))
                             (ev a)) (ev tq))`;
    `ring_sub l (ring_pow l ((ev:T->L) a) 2) (ring_1 l)`;
    `ring_sub l (ring_pow l ((ev:T->L) a) 2) (ring_of_num l q)`]
   MLRLN_UNIT_SCALE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[IDEALS_GENERATED_SING_EQ; RING_MUL] THEN
  MATCH_MP_TAC RING_ASSOCIATES_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_UNIT_MUL THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE TWO MAPS OF THE RUNG at a prime q that does not divide N, for an      *)
(* endomorphism A of the classes of the level N with coefficients in any     *)
(* module am:                                                                *)
(*   mlrln_up N q am A   = i_1 o A - i_q   from the level N to N q,          *)
(*   mlrln_down N q am A = A o j_q - j_1   from the level N q to N.          *)
(* ========================================================================= *)

let mlrln_up = new_definition
 `mlrln_up N q (am:B group#(R->B->B)) (A:(int^2^2->B)->(int^2^2->B))
           (f:int^2^2->B) =
    group_div (FST(cohcarrier_h1 (N * q)
        (group_carrier(unit_group(integer_mod_ring (N * q)))) am))
     (cohcarrier_i_deg (N * q)
        (group_carrier(unit_group(integer_mod_ring (N * q)))) 1 (A f))
     (cohcarrier_i_deg (N * q)
        (group_carrier(unit_group(integer_mod_ring (N * q)))) q f)`;;

let mlrln_down = new_definition
 `mlrln_down N q (am:B group#(R->B->B)) (A:(int^2^2->B)->(int^2^2->B))
             (y:int^2^2->B) =
    group_div (FST(cohcarrier_h1 N
        (group_carrier(unit_group(integer_mod_ring N))) am))
     (A (cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
          (N * q) (group_carrier(unit_group(integer_mod_ring (N * q))))
          q am y))
     (cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
        (N * q) (group_carrier(unit_group(integer_mod_ring (N * q))))
        1 am y)`;;

(* ------------------------------------------------------------------------- *)
(* The degeneracy maps of the levels N and N q with the full unit groups (H  *)
(* and H' in the statement): they are module maps; the table j_q i_1 = T_q = *)
(* j_1 i_q, j_q i_q = q + 1 = j_1 i_1; U_q i_1 = i_1 T_q - i_q and U_q i_q = *)
(* q i_1; T_l i_d = i_d T_l for the primes l other than q.                   *)
(* ------------------------------------------------------------------------- *)

let mlrln_legs_tm =
 `!(r:R ring) (W:B group) (e:R->B->B) N q (H:int->bool) (H':int->bool).
     ~(N = 0) /\ prime q /\ ~(q divides N) /\ module r (W,e) /\
     H = group_carrier(unit_group(integer_mod_ring N)) /\
     H' = group_carrier(unit_group(integer_mod_ring (N * q)))
     ==> ~(q = 0) /\ ~(N * q = 0) /\
         cohcarrier_level_le N (N * q) H H' 1 /\
         cohcarrier_level_le N (N * q) H H' q /\
         module r (cohcarrier_h1 N H (W,e)) /\
         module r (cohcarrier_h1 (N * q) H' (W,e)) /\
         module_homomorphism r
          (cohcarrier_h1 N H (W,e),cohcarrier_h1 (N * q) H' (W,e))
          (cohcarrier_i_deg (N * q) H' 1) /\
         module_homomorphism r
          (cohcarrier_h1 N H (W,e),cohcarrier_h1 (N * q) H' (W,e))
          (cohcarrier_i_deg (N * q) H' q) /\
         module_homomorphism r
          (cohcarrier_h1 (N * q) H' (W,e),cohcarrier_h1 N H (W,e))
          (cohcarrier_j_deg N H (N * q) H' 1 (W,e)) /\
         module_homomorphism r
          (cohcarrier_h1 (N * q) H' (W,e),cohcarrier_h1 N H (W,e))
          (cohcarrier_j_deg N H (N * q) H' q (W,e)) /\
         module_homomorphism r
          (cohcarrier_h1 N H (W,e),cohcarrier_h1 N H (W,e))
          (cohcarrier_hecke_t N H q (W,e)) /\
         (!f. f IN group_carrier(FST(cohcarrier_h1 N H (W,e)))
              ==> cohcarrier_j_deg N H (N * q) H' q (W,e)
                    (cohcarrier_i_deg (N * q) H' 1 f) =
                  cohcarrier_hecke_t N H q (W,e) f /\
                  cohcarrier_j_deg N H (N * q) H' q (W,e)
                    (cohcarrier_i_deg (N * q) H' q f) =
                  SND(cohcarrier_h1 N H (W,e)) (ring_of_num r (q + 1)) f /\
                  cohcarrier_j_deg N H (N * q) H' 1 (W,e)
                    (cohcarrier_i_deg (N * q) H' 1 f) =
                  SND(cohcarrier_h1 N H (W,e)) (ring_of_num r (q + 1)) f /\
                  cohcarrier_j_deg N H (N * q) H' 1 (W,e)
                    (cohcarrier_i_deg (N * q) H' q f) =
                  cohcarrier_hecke_t N H q (W,e) f /\
                  cohcarrier_hecke_t (N * q) H' q (W,e)
                    (cohcarrier_i_deg (N * q) H' 1 f) =
                  group_div (FST(cohcarrier_h1 (N * q) H' (W,e)))
                   (cohcarrier_i_deg (N * q) H' 1
                     (cohcarrier_hecke_t N H q (W,e) f))
                   (cohcarrier_i_deg (N * q) H' q f) /\
                  cohcarrier_hecke_t (N * q) H' q (W,e)
                    (cohcarrier_i_deg (N * q) H' q f) =
                  SND(cohcarrier_h1 (N * q) H' (W,e)) (ring_of_num r q)
                    (cohcarrier_i_deg (N * q) H' 1 f)) /\
         (!l f. prime l /\ ~(l = q) /\
                f IN group_carrier(FST(cohcarrier_h1 N H (W,e)))
                ==> cohcarrier_hecke_t (N * q) H' l (W,e)
                      (cohcarrier_i_deg (N * q) H' 1 f) =
                    cohcarrier_i_deg (N * q) H' 1
                      (cohcarrier_hecke_t N H l (W,e) f) /\
                    cohcarrier_hecke_t (N * q) H' l (W,e)
                      (cohcarrier_i_deg (N * q) H' q f) =
                    cohcarrier_i_deg (N * q) H' q
                      (cohcarrier_hecke_t N H l (W,e) f))`;;

let MLRLN_LEGS = prove
 (mlrln_legs_tm,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(N * q = 0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `q:num`; `1`] AUXLEVEL_LEVEL_LE_TOP) THEN
  MP_TAC(SPECL [`N:num`; `q:num`; `q:num`] AUXLEVEL_LEVEL_LE_TOP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    MATCH_MP_TAC COHCARRIER_I_DEG_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; ARITH_EQ];
    MATCH_MP_TAC COHCARRIER_I_DEG_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    MATCH_MP_TAC COHCARRIER_J_DEG_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; ARITH_EQ];
    MATCH_MP_TAC COHCARRIER_J_DEG_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    MATCH_MP_TAC COHCARRIER_HECKE_T_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    X_GEN_TAC `f:int^2^2->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:R ring`; `N:num`; `q:num`;
      `group_carrier(unit_group(integer_mod_ring N))`; `W:B group`;
      `e:R->B->B`; `f:int^2^2->B`] COHCARRIER_DEGENERACY_TABLE_PRIME) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_PRE_H_FULL_UNIT_GROUP] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
    MP_TAC(ISPECL
     [`r:R ring`; `N:num`; `q:num`; `W:B group`; `e:R->B->B`;
      `f:int^2^2->B`] COHCARRIER_HECKE_LOWER_EQ_HECKE_T_TOP_PRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COHCARRIER_HECKE_T_I_DEG_INTERCHANGE THEN
      EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC COHCARRIER_HECKE_T_I_DEG_Q_EQ_SMUL THEN
      EXISTS_TAC `group_carrier(unit_group(integer_mod_ring N))` THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]];
    MAP_EVERY X_GEN_TAC [`l:num`; `f:int^2^2->B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(l = 0) /\ coprime(l:num,1) /\ coprime(l,q)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_NZ; COPRIME_1; DISTINCT_PRIME_COPRIME];
      ALL_TAC] THEN
    ASM_CASES_TAC `(l:num) divides N` THENL
     [CONJ_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC COHCARRIER_I_DEG_HECKE_T_COMM_OF_DVD THEN
      EXISTS_TAC `r:R ring` THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; ARITH_EQ];
      SUBGOAL_THEN `~((l:num) divides N * q)` ASSUME_TAC THENL
       [ASM_MESON_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
      CONJ_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC COHCARRIER_I_DEG_HECKE_T_COMM_OF_COPRIME THEN
      EXISTS_TAC `r:R ring` THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; ARITH_EQ]]]);;

(* ------------------------------------------------------------------------- *)
(* Tools: the pointwise facts of a module homomorphism (values, products,    *)
(* quotients, scalars); a swap in an abelian group.                          *)
(* ------------------------------------------------------------------------- *)

let mlrln_homfacts (th:thm) =
  let gh = MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th in
  [MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th;
   MATCH_MP GROUP_HOMOMORPHISM_MUL gh;
   MATCH_MP GROUP_HOMOMORPHISM_DIV gh;
   CONJUNCT2(GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] th)];;

let MLRLN_ABELIAN_DIV_SWAP = prove
 (`!G a b (c:A).
        abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G /\
        c IN group_carrier G
        ==> group_div G (group_div G a b) c = group_div G (group_div G a c) b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ; ABELIAN_GROUP_MUL_AC] THEN
  REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[group_div; GROUP_INV; GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The two maps are module maps; up commutes with the T_l that commute with  *)
(* A; and U_q (up f) = up (A f) where T_q (A f) - q f = A (A f).             *)
(* ------------------------------------------------------------------------- *)

let mlrln_up_facts_tm =
 `!(r:R ring) (W:B group) (e:R->B->B) N q A (H:int->bool) (H':int->bool).
     ~(N = 0) /\ prime q /\ ~(q divides N) /\ module r (W,e) /\
     H = group_carrier(unit_group(integer_mod_ring N)) /\
     H' = group_carrier(unit_group(integer_mod_ring (N * q))) /\
     module_homomorphism r
      (cohcarrier_h1 N H (W,e),cohcarrier_h1 N H (W,e)) A
     ==> module_homomorphism r
          (cohcarrier_h1 N H (W,e),cohcarrier_h1 (N * q) H' (W,e))
          (mlrln_up N q (W,e) A) /\
         module_homomorphism r
          (cohcarrier_h1 (N * q) H' (W,e),cohcarrier_h1 N H (W,e))
          (mlrln_down N q (W,e) A) /\
         (!l f. prime l /\ ~(l = q) /\
                f IN group_carrier(FST(cohcarrier_h1 N H (W,e))) /\
                cohcarrier_hecke_t N H l (W,e) (A f) =
                A (cohcarrier_hecke_t N H l (W,e) f)
                ==> cohcarrier_hecke_t (N * q) H' l (W,e)
                      (mlrln_up N q (W,e) A f) =
                    mlrln_up N q (W,e) A
                      (cohcarrier_hecke_t N H l (W,e) f)) /\
         (!f. f IN group_carrier(FST(cohcarrier_h1 N H (W,e))) /\
              group_div (FST(cohcarrier_h1 N H (W,e)))
                (cohcarrier_hecke_t N H q (W,e) (A f))
                (SND(cohcarrier_h1 N H (W,e)) (ring_of_num r q) f) =
              A (A f)
              ==> cohcarrier_hecke_t (N * q) H' q (W,e)
                    (mlrln_up N q (W,e) A f) =
                  mlrln_up N q (W,e) A (A f))`;;

(* The facts of MLRLN_LEGS as assumptions, for a goal whose hypotheses are   *)
(* those of mlrln_up_facts_tm (already stripped): the full unit groups are   *)
(* written H, H' again; the maps and A with their pointwise facts.           *)

let MLRLN_LEGS_TAC : tactic =
  SUBGOAL_THEN
   `(H:int->bool) subgroup_of unit_group(integer_mod_ring N) /\
    (H':int->bool) subgroup_of unit_group(integer_mod_ring (N * q))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `N:num`; `q:num`;
                 `H:int->bool`; `H':int->bool`] MLRLN_LEGS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["q0",0; "nq0",1; "le1",2; "leq",3; "m0",4; "m1",5; "i1",6; "iq",7;
      "j1",8; "jq",9; "tq",10; "tab",11; "tl",12]) THEN
  SUBGOAL_THEN
   `abelian_group (FST(cohcarrier_h1 N H (W:B group,e:R->B->B))) /\
    abelian_group (FST(cohcarrier_h1 (N * q) H' (W:B group,e:R->B->B))) /\
    (!c x. c IN ring_carrier r /\
           x IN group_carrier(FST(cohcarrier_h1 N H (W,e)))
           ==> SND(cohcarrier_h1 N H (W,e)) c x IN
               group_carrier(FST(cohcarrier_h1 N H (W,e)))) /\
    (!c x. c IN ring_carrier r /\
           x IN group_carrier(FST(cohcarrier_h1 (N * q) H' (W,e)))
           ==> SND(cohcarrier_h1 (N * q) H' (W,e)) c x IN
               group_carrier(FST(cohcarrier_h1 (N * q) H' (W,e))))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "m0" (ASSUME_TAC o GEN_REWRITE_RULE RAND_CONV [GSYM PAIR]) THEN
    USE_THEN "m1" (ASSUME_TAC o GEN_REWRITE_RULE RAND_CONV [GSYM PAIR]) THEN
    ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP; MODULE_SMUL];
    ALL_TAC] THEN
  MAP_EVERY (fun (s,l) -> USE_THEN s (fun th ->
      MAP_EVERY ASSUME_TAC (mlrln_homfacts th)))
   ["i1",(); "iq",(); "j1",(); "jq",(); "tq",()] THEN
  FIRST_ASSUM(fun th ->
    if rand(concl th) = `A:(int^2^2->B)->(int^2^2->B)` &&
       fst(dest_const(fst(strip_comb(concl th)))) = "module_homomorphism"
    then MAP_EVERY ASSUME_TAC (mlrln_homfacts th) else failwith "no");;

let MLRLN_UP_FACTS = prove
 (mlrln_up_facts_tm,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MLRLN_LEGS_TAC THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `mlrln_up N q (W:B group,e:R->B->B) A =
      (\f. group_div (FST(cohcarrier_h1 (N * q) H' (W,e)))
            (cohcarrier_i_deg (N * q) H' 1 (A f))
            (cohcarrier_i_deg (N * q) H' q f))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM; mlrln_up]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_DIV_GEN THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC(REWRITE_RULE[o_DEF] MODULE_HOMOMORPHISM_COMPOSE) THEN
    EXISTS_TAC `cohcarrier_h1 N H (W:B group,e:R->B->B)` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `mlrln_down N q (W:B group,e:R->B->B) A =
      (\y. group_div (FST(cohcarrier_h1 N H (W,e)))
            (A (cohcarrier_j_deg N H (N * q) H' q (W,e) y))
            (cohcarrier_j_deg N H (N * q) H' 1 (W,e) y))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM; mlrln_down]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_DIV_GEN THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC(REWRITE_RULE[o_DEF] MODULE_HOMOMORPHISM_COMPOSE) THEN
    EXISTS_TAC `cohcarrier_h1 N H (W:B group,e:R->B->B)` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `f:int^2^2->B`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[mlrln_up] THEN
    MP_TAC(ISPECL [`r:R ring`; `N * q`; `H':int->bool`; `l:num`;
                   `W:B group`; `e:R->B->B`]
      COHCARRIER_HECKE_T_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC(mlrln_homfacts th));
    ALL_TAC] THEN
  X_GEN_TAC `f:int^2^2->B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[mlrln_up] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(rhs(concl th)) &&
    rator(rhs(concl th)) = `A:(int^2^2->B)->(int^2^2->B)`)) THEN
  MP_TAC(ISPECL [`r:R ring`; `N * q`; `H':int->bool`; `q:num`;
                 `W:B group`; `e:R->B->B`]
    COHCARRIER_HECKE_T_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC(RING_OF_NUM :: mlrln_homfacts th)) THEN
  MATCH_MP_TAC MLRLN_ABELIAN_DIV_SWAP THEN ASM_SIMP_TAC[RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* down o up on a class, from the table.                                     *)
(* ------------------------------------------------------------------------- *)

let MLRLN_DOWN_UP = prove
 (`!(r:R ring) (W:B group) (e:R->B->B) N q A (H:int->bool) (H':int->bool).
     ~(N = 0) /\ prime q /\ ~(q divides N) /\ module r (W,e) /\
     H = group_carrier(unit_group(integer_mod_ring N)) /\
     H' = group_carrier(unit_group(integer_mod_ring (N * q))) /\
     module_homomorphism r
      (cohcarrier_h1 N H (W,e),cohcarrier_h1 N H (W,e)) A
     ==> !f. f IN group_carrier(FST(cohcarrier_h1 N H (W,e)))
             ==> mlrln_down N q (W,e) A (mlrln_up N q (W,e) A f) =
                 group_div (FST(cohcarrier_h1 N H (W,e)))
                  (group_div (FST(cohcarrier_h1 N H (W,e)))
                    (A (cohcarrier_hecke_t N H q (W,e) (A f)))
                    (A (SND(cohcarrier_h1 N H (W,e))
                          (ring_of_num r (q + 1)) f)))
                  (group_div (FST(cohcarrier_h1 N H (W,e)))
                    (SND(cohcarrier_h1 N H (W,e))
                       (ring_of_num r (q + 1)) (A f))
                    (cohcarrier_hecke_t N H q (W,e) f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MLRLN_LEGS_TAC THEN
  X_GEN_TAC `f:int^2^2->B` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[mlrln_down; mlrln_up] THEN
  ASM_SIMP_TAC[RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* IHARA'S LEMMA MODULO w. If rho : (W,e) -> (W',e') is a module map with    *)
(* kernel w W, w injective on W, and W' has no element of order 2, then a    *)
(* class f of the level N with up f divisible by w has (T_l0 - (l0 + 1)) f   *)
(* divisible by w: reduce by rho, apply ML_IHARA_KERNEL_PAIR over W' to the  *)
(* pair (- rho (A f), rho f), lift by COHCARRIER_COEFF_MAP_KERNEL.           *)
(* ------------------------------------------------------------------------- *)

let mlrln_up_divisible_tm =
 `!(r:R ring) (W:B group) (e:R->B->B) (W':C group) (e':R->C->C) rho w N q
   l0 A f z (H:int->bool) (H':int->bool).
     ~(N = 0) /\ prime q /\ ~(q divides N) /\ module r (W,e) /\
     H = group_carrier(unit_group(integer_mod_ring N)) /\
     H' = group_carrier(unit_group(integer_mod_ring (N * q))) /\
     module_homomorphism r
      (cohcarrier_h1 N H (W,e),cohcarrier_h1 N H (W,e)) A /\
     prime l0 /\ ~(l0 divides N * q) /\ module r (W',e') /\
     module_homomorphism r ((W,e),(W',e')) rho /\ w IN ring_carrier r /\
     (!x. x IN group_carrier W
          ==> (rho x = group_id W' <=>
               ?y. y IN group_carrier W /\ x = e w y)) /\
     (!x y. x IN group_carrier W /\ y IN group_carrier W /\ e w x = e w y
            ==> x = y) /\
     (!a. a IN group_carrier W' /\ group_pow W' a 2 = group_id W'
          ==> a = group_id W') /\
     f IN group_carrier(FST(cohcarrier_h1 N H (W,e))) /\
     z IN group_carrier(FST(cohcarrier_h1 (N * q) H' (W,e))) /\
     mlrln_up N q (W,e) A f = SND(cohcarrier_h1 (N * q) H' (W,e)) w z
     ==> ?y. y IN group_carrier(FST(cohcarrier_h1 N H (W,e))) /\
             mlrsq_eis r N l0 (W,e) f = SND(cohcarrier_h1 N H (W,e)) w y`;;

let MLRLN_UP_DIVISIBLE_EIS = prove
 (mlrln_up_divisible_tm,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l0 = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  MLRLN_LEGS_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `W':C group`; `e':R->C->C`; `N:num`; `q:num`;
                 `H:int->bool`; `H':int->bool`] MLRLN_LEGS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "i1'" (el 6 cs) THEN LABEL_TAC "iq'" (el 7 cs)) THEN
  MP_TAC(ISPECL [`r:R ring`; `N:num`; `H:int->bool`; `W:B group`;
                 `e:R->B->B`; `W':C group`; `e':R->C->C`; `rho:B->C`]
    COHCARRIER_COEFF_MAP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:R ring`; `N * q`; `H':int->bool`; `W:B group`;
                 `e:R->B->B`; `W':C group`; `e':R->C->C`; `rho:B->C`]
    COHCARRIER_COEFF_MAP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "cm1") THEN DISCH_THEN(LABEL_TAC "cm0") THEN
  SUBGOAL_THEN
   `cohcarrier_coeff_map N (H:int->bool) (rho:B->C)
      ((A:(int^2^2->B)->(int^2^2->B)) f) IN
    group_carrier(FST(cohcarrier_h1 N H (W':C group,e':R->C->C))) /\
    cohcarrier_coeff_map N (H:int->bool) (rho:B->C) (f:int^2^2->B) IN
    group_carrier(FST(cohcarrier_h1 N H (W':C group,e':R->C->C)))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "cm0" (fun th -> ASM_SIMP_TAC[el 0 (mlrln_homfacts th)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_i_deg (N * q) (H':int->bool) 1
      (cohcarrier_coeff_map N (H:int->bool) (rho:B->C)
        ((A:(int^2^2->B)->(int^2^2->B)) f)) =
    cohcarrier_i_deg (N * q) H' q (cohcarrier_coeff_map N H rho f)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`N:num`; `N * q`; `H:int->bool`; `H':int->bool`; `1`;
                   `rho:B->C`; `(A:(int^2^2->B)->(int^2^2->B)) f`]
      COHCARRIER_COEFF_MAP_I_DEG) THEN
    MP_TAC(ISPECL [`N:num`; `N * q`; `H:int->bool`; `H':int->bool`; `q:num`;
                   `rho:B->C`; `f:int^2^2->B`]
      COHCARRIER_COEFF_MAP_I_DEG) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    MP_TAC(ISPECL [`r:R ring`; `N * q`; `H':int->bool`; `W:B group`;
                   `e:R->B->B`; `W':C group`; `e':R->C->C`; `rho:B->C`;
                   `w:R`; `z:int^2^2->B`]
      COHCARRIER_COEFF_MAP_SMUL_KERNEL) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t ->
        is_const t && fst(dest_const t) = "mlrln_up")) (concl th))) THEN
    ASM_REWRITE_TAC[mlrln_up] THEN
    SUBGOAL_THEN
     `cohcarrier_i_deg (N * q) (H':int->bool) 1
        ((A:(int^2^2->B)->(int^2^2->B)) f) IN
      group_carrier(FST(cohcarrier_h1 (N * q) H' (W:B group,e:R->B->B))) /\
      cohcarrier_i_deg (N * q) H' q f IN
      group_carrier(FST(cohcarrier_h1 (N * q) H' (W,e)))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "cm1" (fun th -> ASM_SIMP_TAC(mlrln_homfacts th)) THEN
    USE_THEN "cm1" (fun th ->
      ASM_SIMP_TAC[GROUP_DIV_EQ_ID; el 0 (mlrln_homfacts th)]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `W':C group`; `e':R->C->C`; `l0:num`; `N:num`;
                 `q:num`] ML_IHARA_KERNEL_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`group_inv (FST(cohcarrier_h1 N H (W':C group,e':R->C->C)))
      (cohcarrier_coeff_map N (H:int->bool) (rho:B->C)
        ((A:(int^2^2->B)->(int^2^2->B)) f))`;
    `cohcarrier_coeff_map N (H:int->bool) (rho:B->C) (f:int^2^2->B)`]) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN
  ANTS_TAC THENL
   [USE_THEN "i1'" (fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_INV
      (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th)]) THEN
    MATCH_MP_TAC GROUP_MUL_LINV THEN
    USE_THEN "iq'" (fun th -> ASM_SIMP_TAC[el 0 (mlrln_homfacts th)]);
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:R ring`; `W':C group`; `e':R->C->C`; `N:num`; `l0:num`;
                 `cohcarrier_coeff_map N (H:int->bool) (rho:B->C)
                    (f:int^2^2->B)`] MLRSQ_EIS_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `W':C group`;
                 `e':R->C->C`; `rho:B->C`; `N:num`; `l0:num`;
                 `f:int^2^2->B`] MLRSQ_COEFF_MAP_EIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  MATCH_MP_TAC COHCARRIER_COEFF_MAP_KERNEL THEN
  MAP_EVERY EXISTS_TAC
   [`r:R ring`; `W':C group`; `e':R->C->C`; `rho:B->C`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `N:num`; `l0:num`]
    MLRSQ_EIS_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[el 0 (mlrln_homfacts th)]));;

(* ========================================================================= *)
(* THE CORNER ALONG TWO LEGS.                                                *)
(* Operator algebras T, T' of commuting families on (W,e), (W',e') with      *)
(* splittings and characters pik, pik' as there; module maps u1, ut : W ->   *)
(* W' (the legs); an endomorphism tt of W that commutes with the generators; *)
(* a generator g0 of T' with op' g0 o u1 = u1 o tt - ut and op' g0 o ut = cq *)
(* u1; an element a of T with tt a x - cq x = a a x on the corner of es i0   *)
(* and with the residue of op' g0. If the other generators of T' and the     *)
(* generators of T have partners along both legs, then u1 o a - ut maps the  *)
(* corner of es i0 into the corner of es' i0'.                               *)
(* ========================================================================= *)

let mlrln_ci_tm =
 `!(r:A ring) (W:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B)
   (W':C group) (e':A->C->C) (gens':H->bool) (op':H->C->C)
   (k:K ring) (kappa:A->K) (u1:B->C) (ut:B->C) (a:B->B) (tt:B->B) g0 cq
   n (es:num->B->B) ms i0 pik n' (es':num->C->C) ms' i0' pik'.
     module r (W,e) /\
     (!gn. gn IN gens ==> module_homomorphism r ((W,e),(W,e)) (op gn)) /\
     (!gn gn' x. gn IN gens /\ gn' IN gens /\ x IN group_carrier W
                 ==> op gn (op gn' x) = op gn' (op gn x)) /\
     module r (W',e') /\
     (!gn. gn IN gens'
           ==> module_homomorphism r ((W',e'),(W',e')) (op' gn)) /\
     (!gn gn' x. gn IN gens' /\ gn' IN gens' /\ x IN group_carrier W'
                 ==> op' gn (op' gn' x) = op' gn' (op' gn x)) /\
     field k /\ ring_homomorphism (r,k) kappa /\
     IMAGE kappa (ring_carrier r) = ring_carrier k /\
     ihara_idempotent_splitting
       (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) n es ms /\
     i0 < n /\
     ring_homomorphism
       (ihara_corner_ring
          (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) (es i0),k)
       pik /\
     (!c. c IN ring_carrier r
          ==> pik (ring_mul
                    (cohcarrier_heckedata_op_subalgebra r (W,e) gens op)
                    (es i0) (RESTRICTION (group_carrier W) (e c))) =
              kappa c) /\
     ihara_idempotent_splitting
       (cohcarrier_heckedata_op_subalgebra r (W',e') gens' op') n' es' ms' /\
     i0' < n' /\
     ring_homomorphism
       (ihara_corner_ring
          (cohcarrier_heckedata_op_subalgebra r (W',e') gens' op')
          (es' i0'),k) pik' /\
     (!c. c IN ring_carrier r
          ==> pik' (ring_mul
                     (cohcarrier_heckedata_op_subalgebra r (W',e') gens' op')
                     (es' i0') (RESTRICTION (group_carrier W') (e' c))) =
              kappa c) /\
     module_homomorphism r ((W,e),(W',e')) u1 /\
     module_homomorphism r ((W,e),(W',e')) ut /\
     a IN ring_carrier (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) /\
     module_homomorphism r ((W,e),(W,e)) tt /\
     (!gn x. gn IN gens /\ x IN group_carrier W
             ==> tt (op gn x) = op gn (tt x)) /\
     g0 IN gens' /\ cq IN ring_carrier r /\
     (!x. x IN group_carrier W
          ==> op' g0 (u1 x) = group_div W' (u1 (tt x)) (ut x) /\
              op' g0 (ut x) = e' cq (u1 x)) /\
     (!x. x IN IMAGE (es i0) (group_carrier W)
          ==> group_div W (tt (a x)) (e cq x) = a (a x)) /\
     pik (ring_mul (cohcarrier_heckedata_op_subalgebra r (W,e) gens op)
           (es i0) a) =
     pik' (ring_mul (cohcarrier_heckedata_op_subalgebra r (W',e') gens' op')
            (es' i0') (RESTRICTION (group_carrier W') (op' g0))) /\
     (!gn. gn IN gens' /\ ~(gn = g0)
           ==> ?t. t IN ring_carrier
                         (cohcarrier_heckedata_op_subalgebra r (W,e) gens
                            op) /\
                   (!x. x IN group_carrier W
                        ==> op' gn (u1 x) = u1 (t x) /\
                            op' gn (ut x) = ut (t x)) /\
                   pik (ring_mul
                         (cohcarrier_heckedata_op_subalgebra r (W,e) gens op)
                         (es i0) t) =
                   pik' (ring_mul
                          (cohcarrier_heckedata_op_subalgebra r (W',e')
                             gens' op')
                          (es' i0')
                          (RESTRICTION (group_carrier W') (op' gn)))) /\
     (!gn. gn IN gens
           ==> ?t'. t' IN ring_carrier
                          (cohcarrier_heckedata_op_subalgebra r (W',e')
                             gens' op') /\
                    !x. x IN group_carrier W
                        ==> u1 (op gn x) = t' (u1 x) /\
                            ut (op gn x) = t' (ut x))
     ==> !x. x IN IMAGE (es i0) (group_carrier W)
             ==> group_div W' (u1 (a x)) (ut x) IN
                 IMAGE (es' i0') (group_carrier W')`;;

(* The setup of the proof: the hypotheses with labels, the pointwise rules   *)
(* of the two operator algebras, es i0, the commutations.                    *)

let MLRLN_CI_SETUP_TAC : tactic =
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `tb = cohcarrier_heckedata_op_subalgebra (r:A ring)
           (W:B group,e:A->B->B) (gens:G->bool) (op:G->B->B)` THEN
  ABBREV_TAC
   `tb' = cohcarrier_heckedata_op_subalgebra (r:A ring)
            (W':C group,e':A->C->C) (gens':H->bool) (op':H->C->C)` THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC cs THEN
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["oph'",4; "u1",17; "ut",18; "ain",19; "tt",20; "ttc",21; "uq",24;
      "rel",25; "pup",27; "pdn",28]) THEN
  MP_TAC(ISPECL [`r:A ring`; `W:B group`; `e:A->B->B`; `gens:G->bool`;
                 `op:G->B->B`] MLRCOMB_OP_SUBALGEBRA_APPLY) THEN
  MP_TAC(ISPECL [`r:A ring`; `W':C group`; `e':A->C->C`; `gens':H->bool`;
                 `op':H->C->C`] MLRCOMB_OP_SUBALGEBRA_APPLY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "hm'" o el 7 o CONJUNCTS) THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["ap",5; "in",6; "hm",7; "gn",9]) THEN
  MP_TAC(ISPECL [`tb:(B->B)ring`; `n:num`; `es:num->B->B`;
                 `ms:num->(B->B)->bool`; `i0:num`; `k:K ring`;
                 `pik:(B->B)->K`] MLRCOMB_CORNER_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> LABEL_TAC "esin" (CONJUNCT1 th) THEN
                       LABEL_TAC "esid" (CONJUNCT1(CONJUNCT2 th))) THEN
  SUBGOAL_THEN
   `abelian_group (W':C group) /\
    (!c x. c IN ring_carrier (r:A ring) /\ x IN group_carrier W'
           ==> (e':A->C->C) c x IN group_carrier W') /\
    (!c x. c IN ring_carrier r /\ x IN group_carrier (W:B group)
           ==> (e:A->B->B) c x IN group_carrier W)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP; MODULE_SMUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b c x. b IN ring_carrier (tb:(B->B)ring) /\ c IN ring_carrier tb /\
            x IN group_carrier (W:B group)
            ==> b (c x) = c (b x)`
  (LABEL_TAC "comm") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`tb:(B->B)ring`; `b:B->B`; `c:B->B`] RING_MUL_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `x:B`) THEN
    USE_THEN "ap" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gn b x. gn IN (gens:G->bool) /\ b IN ring_carrier (tb:(B->B)ring) /\
             x IN group_carrier (W:B group)
             ==> b ((op:G->B->B) gn x) = op gn (b x)`
  (LABEL_TAC "gcomm") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "comm" (MP_TAC o SPECL
     [`b:B->B`; `RESTRICTION (group_carrier (W:B group)) ((op:G->B->B) gn)`;
      `x:B`]) THEN
    USE_THEN "gn" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "in" (fun th -> ASM_SIMP_TAC[RESTRICTION; th]);
    ALL_TAC] THEN
  MAP_EVERY (fun s -> USE_THEN s (fun th ->
      MAP_EVERY ASSUME_TAC
       (map (REWRITE_RULE[FST; SND]) (mlrln_homfacts th))))
   ["u1"; "ut"; "tt"] THEN
  USE_THEN "esin" (fun ei -> USE_THEN "ain" (fun ai -> USE_THEN "in"
   (fun th -> ASSUME_TAC(GEN `x:B` (DISCH `(x:B) IN group_carrier W`
       (CONJ (MATCH_MP th (CONJ ei (ASSUME `(x:B) IN group_carrier W`)))
             (MATCH_MP th (CONJ ai (ASSUME `(x:B) IN group_carrier W`)))))))))
  ;;

(* The partners of the generators of T' for w = (u1 o a - ut) o es i0: a at  *)
(* g0 (by the two relations of op' g0 and the quadratic relation on the      *)
(* corner), the given partner elsewhere.                                     *)

let MLRLN_CI_UP_TAC : tactic =
  X_GEN_TAC `gn:H` THEN DISCH_TAC THEN
  USE_THEN "oph'" (fun th ->
    let hf = map (REWRITE_RULE[FST; SND])
     (mlrln_homfacts (MATCH_MP th (ASSUME `(gn:H) IN gens'`))) in
    MAP_EVERY ASSUME_TAC hf THEN LABEL_TAC "gdiv" (el 2 hf)) THEN
  ASM_CASES_TAC `gn:H = g0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    EXISTS_TAC `a:B->B` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(es:num->B->B) i0 x IN IMAGE (es i0) (group_carrier (W:B group)) /\
      es i0 ((a:B->B) x) = a (es i0 x)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
        USE_THEN "comm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "rel" (fun th -> SUBST1_TAC(SYM(MATCH_MP th (ASSUME
     `(es:num->B->B) i0 x IN IMAGE (es i0) (group_carrier (W:B group))`))))
    THEN
    SUBGOAL_THEN
     `(es:num->B->B) i0 x IN group_carrier (W:B group) /\
      (a:B->B) (es i0 x) IN group_carrier W /\
      (tt:B->B) (a (es i0 x)) IN group_carrier W`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "uq" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC MLRLN_ABELIAN_DIV_SWAP THEN ASM_SIMP_TAC[];
    USE_THEN "pup" (MP_TAC o SPEC `gn:H`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:B->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "pt") ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(es:num->B->B) i0 x IN group_carrier (W:B group) /\
      (a:B->B) (es i0 x) IN group_carrier W /\
      (t:B->B) x IN group_carrier W`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN USE_THEN "in" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(es:num->B->B) i0 ((t:B->B) x) = t (es i0 x) /\
      (a:B->B) (t (es i0 x)) = t (a (es i0 x))`
    (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
     [CONJ_TAC THEN USE_THEN "comm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "pt" (fun th -> REWRITE_TAC
     [GSYM(MATCH_MP th
        (ASSUME `(a:B->B) ((es:num->B->B) i0 x) IN group_carrier W`));
      GSYM(MATCH_MP th
        (ASSUME `(es:num->B->B) i0 x IN group_carrier W`))]) THEN
    USE_THEN "gdiv" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];;

let MLRLN_CORNER_INTERTWINE = prove
 (mlrln_ci_tm,
  MLRLN_CI_SETUP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `W:B group`; `e:A->B->B`; `gens:G->bool`; `op:G->B->B`;
    `W':C group`; `e':A->C->C`; `gens':H->bool`; `op':H->C->C`;
    `k:K ring`; `kappa:A->K`;
    `\z:B. group_div (W':C group)
             ((u1:B->C) ((a:B->B) ((es:num->B->B) i0 z)))
             ((ut:B->C) (es i0 z))`;
    `n:num`; `es:num->B->B`; `ms:num->(B->B)->bool`; `i0:num`;
    `pik:(B->B)->K`; `n':num`; `es':num->C->C`; `ms':num->(C->C)->bool`;
    `i0':num`; `pik':(C->C)->K`] MLRCOMB_CORNER_INTERTWINING) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[FST] (ISPECL
       [`r:A ring`; `(W:B group,e:A->B->B)`; `(W':C group,e':A->C->C)`]
       MODULE_HOMOMORPHISM_GROUP_DIV_GEN)) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `(\z:B. (u1:B->C) ((a:B->B) ((es:num->B->B) i0 z))) =
          u1 o a o es i0`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `(W:B group,e:A->B->B)` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `(W:B group,e:A->B->B)` THEN
        USE_THEN "hm" (fun th -> ASM_SIMP_TAC[th]);
        SUBGOAL_THEN
         `(\z:B. (ut:B->C) ((es:num->B->B) i0 z)) = ut o es i0`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `(W:B group,e:A->B->B)` THEN
        USE_THEN "hm" (fun th -> ASM_SIMP_TAC[th])];
      ALL_TAC] THEN
    CONJ_TAC THENL [MLRLN_CI_UP_TAC; ALL_TAC] THEN
    X_GEN_TAC `gn:G` THEN DISCH_TAC THEN
    USE_THEN "pdn" (MP_TAC o SPEC `gn:G`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t':C->C` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pt'")) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "hm'" (fun th ->
      let hf = map (REWRITE_RULE[FST; SND])
       (mlrln_homfacts (MATCH_MP th
         (ASSUME `(t':C->C) IN ring_carrier tb'`))) in
      MAP_EVERY ASSUME_TAC hf THEN LABEL_TAC "tdiv" (el 2 hf)) THEN
    SUBGOAL_THEN
     `(es:num->B->B) i0 x IN group_carrier (W:B group) /\
      (a:B->B) (es i0 x) IN group_carrier W`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(es:num->B->B) i0 ((op:G->B->B) gn x) = op gn (es i0 x) /\
      (a:B->B) (op gn (es i0 x)) = op gn (a (es i0 x))`
    (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
     [CONJ_TAC THEN USE_THEN "gcomm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "pt'" (fun th -> REWRITE_TAC
     [MATCH_MP th
        (ASSUME `(a:B->B) ((es:num->B->B) i0 x) IN group_carrier W`);
      MATCH_MP th (ASSUME `(es:num->B->B) i0 x IN group_carrier W`)]) THEN
    CONV_TAC SYM_CONV THEN USE_THEN "tdiv" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN MP_TAC(SPEC `x:B` th)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(es:num->B->B) i0 x = x` (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `(x:B) IN IMAGE ((es:num->B->B) i0) (group_carrier W)` THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
  THEN
  USE_THEN "esid" (MP_TAC o C AP_THM `x0:B`) THEN
  USE_THEN "ap" (fun th -> ASM_SIMP_TAC[th]));;

(* ========================================================================= *)
(* A ring r generated by a set s acts on a group Mg; c is an additive map of *)
(* Mg into a group W on which a ring tb of maps acts pointwise; chi and pt   *)
(* are characters of tb and r. If every generator a has a partner b in tb    *)
(* with c (a x) = b (c x) on Mg and chi b = pt a, then so has every element  *)
(* of r.                                                                     *)
(* ========================================================================= *)

let MLRLN_GENERATED_OPERATOR = prove
 (`!(r:X ring) s (Mg:M group) (eT:X->M->M) (tb:(B->B)ring) (W:B group)
    (c:M->B) (k:K ring) (chi:(B->B)->K) (pt:X->K).
        ring_carrier(subring_generated r s) = ring_carrier r /\
        module r (Mg,eT) /\ group_homomorphism (Mg,W) c /\
        ring_homomorphism (tb,k) chi /\ ring_homomorphism (r,k) pt /\
        (!x. x IN group_carrier W ==> ring_0 tb x = group_id W) /\
        (!x. x IN group_carrier W ==> ring_1 tb x = x) /\
        (!a x. x IN group_carrier W
               ==> ring_neg tb a x = group_inv W (a x)) /\
        (!a b x. x IN group_carrier W
                 ==> ring_add tb a b x = group_mul W (a x) (b x)) /\
        (!a b x. x IN group_carrier W ==> ring_mul tb a b x = a (b x)) /\
        (!a. a IN ring_carrier r /\ a IN s
             ==> ?b. b IN ring_carrier tb /\
                     (!x. x IN group_carrier Mg ==> c (eT a x) = b (c x)) /\
                     chi b = pt a)
        ==> !a. a IN ring_carrier r
                ==> ?b. b IN ring_carrier tb /\
                        (!x. x IN group_carrier Mg
                             ==> c (eT a x) = b (c x)) /\
                        chi b = pt a`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "gen mT ch chi pt z0 o1 ng ad ml gens" THEN
  USE_THEN "ch" (STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  MP_TAC(ISPECL
   [`r:X ring`;
    `\a:X. a IN ring_carrier r /\
           ?b:B->B. b IN ring_carrier tb /\
                    (!x:M. x IN group_carrier Mg
                           ==> (c:M->B) ((eT:X->M->M) a x) = b (c x)) /\
                    (chi:(B->B)->K) b = (pt:X->K) a`;
    `s:X->bool`] SUBRING_GENERATED_INDUCT) THEN
  REWRITE_TAC[RING_0; RING_1] THEN ANTS_TAC THENL
   [ALL_TAC; USE_THEN "gen" SUBST1_TAC THEN SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "gens" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `ring_0 (tb:(B->B)ring)` THEN REWRITE_TAC[RING_0] THEN
    USE_THEN "chi" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    USE_THEN "pt" (fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th])
    THEN MODULE_ASM_SIMP_TAC[];
    EXISTS_TAC `ring_1 (tb:(B->B)ring)` THEN REWRITE_TAC[RING_1] THEN
    USE_THEN "chi" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    USE_THEN "pt" (fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th])
    THEN MODULE_ASM_SIMP_TAC[];
    X_GEN_TAC `a:X` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:B->B` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[RING_NEG] THEN EXISTS_TAC `ring_neg tb (b:B->B)` THEN
    USE_THEN "chi" (fun th ->
      ASM_SIMP_TAC[RING_NEG; MATCH_MP RING_HOMOMORPHISM_NEG th]) THEN
    USE_THEN "pt" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th]) THEN
    MODULE_ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:X`; `a':X`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `b1:B->B` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `b2:B->B` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    EXISTS_TAC `ring_add tb (b1:B->B) b2` THEN
    USE_THEN "chi" (fun th ->
      ASM_SIMP_TAC[RING_ADD; MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
    USE_THEN "pt" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
    MODULE_ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:X`; `a':X`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `b1:B->B` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `b2:B->B` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    EXISTS_TAC `ring_mul tb (b1:B->B) b2` THEN
    USE_THEN "chi" (fun th ->
      ASM_SIMP_TAC[RING_MUL; MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    USE_THEN "pt" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    MODULE_ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* IHARA'S LEMMA for the kernel of up: over a module without elements of     *)
(* order 2, a class f with up f = 0 is Eisenstein at every prime l0 that     *)
(* does not divide N q.                                                      *)
(* ------------------------------------------------------------------------- *)

let MLRLN_UP_KERNEL_EIS = prove
 (`!(r:R ring) (W:B group) (e:R->B->B) N q l0 A f (H:int->bool)
    (H':int->bool).
     ~(N = 0) /\ prime q /\ ~(q divides N) /\ module r (W,e) /\
     H = group_carrier(unit_group(integer_mod_ring N)) /\
     H' = group_carrier(unit_group(integer_mod_ring (N * q))) /\
     module_homomorphism r
      (cohcarrier_h1 N H (W,e),cohcarrier_h1 N H (W,e)) A /\
     prime l0 /\ ~(l0 divides N * q) /\
     (!a. a IN group_carrier W /\ group_pow W a 2 = group_id W
          ==> a = group_id W) /\
     f IN group_carrier(FST(cohcarrier_h1 N H (W,e))) /\
     mlrln_up N q (W,e) A f =
     group_id (FST(cohcarrier_h1 (N * q) H' (W,e)))
     ==> mlrsq_eis r N l0 (W,e) f =
         group_id (FST(cohcarrier_h1 N H (W,e)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l0 = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MLRLN_LEGS_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_i_deg (N * q) (H':int->bool) 1
      ((A:(int^2^2->B)->(int^2^2->B)) f) =
    cohcarrier_i_deg (N * q) H' q f`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t ->
        is_const t && fst(dest_const t) = "mlrln_up")) (concl th))) THEN
    ASM_REWRITE_TAC[mlrln_up] THEN ASM_SIMP_TAC[GROUP_DIV_EQ_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `l0:num`; `N:num`;
                 `q:num`] ML_IHARA_KERNEL_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`group_inv (FST(cohcarrier_h1 N H (W:B group,e:R->B->B)))
      ((A:(int^2^2->B)->(int^2^2->B)) f)`; `f:int^2^2->B`]) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN
  ANTS_TAC THENL
   [USE_THEN "i1" (fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_INV
      (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th)]) THEN
    MATCH_MP_TAC GROUP_MUL_LINV THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `N:num`; `l0:num`;
                 `f:int^2^2->B`] MLRSQ_EIS_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE CORNER REALIZATIONS OF THE LEVELS N AND N q. The statements are built *)
(* from the statement of MLRSQ_RUNG_MAPS (FLT/ml_aut_rungsq.ml) with N       *)
(* q in the place of N q^2: its common antecedent                            *)
(* (without "q <> p" and "thetabar' (INL q) = 0") and its two corner         *)
(* realizations. The texts that occur again and again are strings, read      *)
(* with the types of the variables of the goal (MLRK_CTX_TAC).               *)
(* ========================================================================= *)

let mlrln_s_top n =
  "(group_carrier(unit_group(integer_mod_ring " ^ n ^ ")))";;
let mlrln_s_h1 n =
  "(cohcarrier_h1 " ^ n ^ " " ^ mlrln_s_top n ^ " (ring_module O))";;
let mlrln_s_tb n =
  "(cohcarrier_heckedata_op_subalgebra O " ^ mlrln_s_h1 n ^
  " (cohcarrier_gens " ^ n ^ " sp) (cohcarrier_op_family " ^ n ^ " " ^
  mlrln_s_top n ^ " (ring_module O)))";;
let mlrln_s_cor n es =
  "(IMAGE (" ^ es ^ ") (group_carrier (FST " ^ mlrln_s_h1 n ^ ")))";;
let mlrln_s_th n th =
  "(hecke_local_algebra O (gamma0_hecke_algebra " ^ n ^ " sp) k pl " ^
  th ^ ")";;
let mlrln_s_ht n th =
  "(hecke_local_structure O (gamma0_hecke_algebra " ^ n ^ " sp) k pl " ^
  th ^ ")";;
let mlrln_s_pj n th =
  "(hecke_local_projection O (gamma0_hecke_algebra " ^ n ^ " sp) k pl " ^
  th ^ ")";;
let mlrln_s_pt n th =
  "(hecke_local_residue O (gamma0_hecke_algebra " ^ n ^ " sp) k pl " ^
  th ^ ")";;
let mlrln_s_mo n tb =
  "(FST (cohcarrier_ml_at O " ^ n ^ " " ^ mlrln_s_top n ^ " sp k pl " ^
  tb ^ "))";;
let mlrln_s_tn n l =
  "(cohcarrier_hecke_t " ^ n ^ " " ^ mlrln_s_top n ^ " " ^ l ^
  " (ring_module O))";;
let mlrln_s_par n =
  "(period_parabolic_homs (cohcarrier_gamma_h " ^ n ^ " " ^ mlrln_s_top n ^
  ") (ring_module O))";;

(* The parts of that theorem: its 28 variables, its 67 hypotheses and the    *)
(* nine clauses of its conclusion, with N q for N q^2.                       *)

let mlrln_card_vs,mlrln_card_ants,mlrln_card_wit,mlrln_card_cls =
  let vs,bod = strip_forall(concl MLRSQ_RUNG_MAPS) in
  let down = subst [`N * q`,`N * q EXP 2`] in
  let ants = map down (conjuncts(lhand bod)) in
  let wit,cb = strip_exists(down(rand bod)) in
  if length vs = 28 && length ants = 67 && length wit = 2 &&
     length(conjuncts cb) = 9
  then vs,ants,wit,conjuncts cb else failwith "mlrln: the card";;
let mlrln_var (s:string) =
  find (fun v -> fst(dest_var v) = s) mlrln_card_vs;;
let mlrln_ant0 = map (fun i -> el i mlrln_card_ants) (0--16);;
let mlrln_link =
  map (fun i -> el i mlrln_card_ants)
      [17; 18; 19; 21; 22; 23; 25; 26; 27; 28];;
let mlrln_corner = map (fun i -> el i mlrln_card_ants) (29--47);;
let mlrln_corner' = map (fun i -> el i mlrln_card_ants) (48--66);;
let mlrln_lab_link =
  ["pq"; "qn"; "qsp"; "tbk'"; "tbo"; "tbn"; "tbd'"; "l0c'"; "theta'"; "tht'"];;
let mlrln_lab_corner' = map (fun s -> s ^ "'") mlhk_lab_corner;;

(* ------------------------------------------------------------------------- *)
(* The corner of an idempotent of a splitting of the operator algebra of a   *)
(* commuting family is a submodule, it is the carrier of the subgroup that   *)
(* it generates, and the idempotent fixes its elements.                      *)
(* ------------------------------------------------------------------------- *)

let MLRLN_CORNER_CARRIER = prove
 (`!(r:A ring) (W:B group) (e:A->B->B) (gens:G->bool) (op:G->B->B)
    n (es:num->B->B) ms i0.
     module r (W,e) /\
     (!gn. gn IN gens ==> module_homomorphism r ((W,e),(W,e)) (op gn)) /\
     (!gn gn' x. gn IN gens /\ gn' IN gens /\ x IN group_carrier W
                 ==> op gn (op gn' x) = op gn' (op gn x)) /\
     ihara_idempotent_splitting
       (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) n es ms /\
     i0 < n
     ==> es i0 IN ring_carrier
                   (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) /\
         submodule r (W,e) (IMAGE (es i0) (group_carrier W)) /\
         group_carrier
          (subgroup_generated W (IMAGE (es i0) (group_carrier W))) =
         IMAGE (es i0) (group_carrier W) /\
         (!x. x IN IMAGE (es i0) (group_carrier W)
              ==> x IN group_carrier W /\ es i0 x = x)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `tb = cohcarrier_heckedata_op_subalgebra (r:A ring)
           (W:B group,e:A->B->B) (gens:G->bool) (op:G->B->B)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `W:B group`; `e:A->B->B`; `gens:G->bool`;
                 `op:G->B->B`] MLRCOMB_OP_SUBALGEBRA_APPLY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["ap",5; "in",6; "hm",7]) THEN
  SUBGOAL_THEN
   `(es:num->B->B) i0 IN ring_carrier (tb:(B->B)ring) /\
    ring_mul tb (es i0) (es i0) = es i0`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [ihara_idempotent_splitting]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (W:B group,e:A->B->B)
      (IMAGE ((es:num->B->B) i0) (group_carrier W))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLRSQ_IMAGE_SUBMODULE THEN
    USE_THEN "hm" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o C AP_THM `x:B` o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `(es:num->B->B) i0`)) THEN
      USE_THEN "ap" (fun th -> ASM_SIMP_TAC[th])]]);;

(* ------------------------------------------------------------------------- *)
(* The facts of one level as labelled assumptions. pr is the suffix of the   *)
(* letters and labels of the level ("" for N, "'" for N q), n the text of    *)
(* the level. Asked: the labels n0, primes, theta and those of the corner    *)
(* realization with the suffix; dvro, res, adic. Given, with the suffix:     *)
(* homHT, homPJ, gen (the local algebra); mh1, oph, opc, dia, z0, o1, ng,    *)
(* ad, sb, ml, in, hm, sct, gnt (the operator algebra, pointwise); esin,     *)
(* crsub, crc, fix (the corner); esid, chi (the character of the corner);    *)
(* e0in, e0inj, e0sur, e0lin, e0id, e0div, egh (the map e).                  *)
(* ------------------------------------------------------------------------- *)

let MLRLN_LEVEL_TAC (pr:string) (n:string) : tactic =
  let lb s = s ^ pr in
  let labs th l = MAP_EVERY (fun (s,i) -> LABEL_TAC (lb s) (el i th)) l in
  let es = "es" ^ pr and i0 = "i0" ^ pr in
  MLRK_USE [lb "n0"; lb "primes"; "dvro"; "res"; "adic"; lb "theta"]
   (fun ths -> labs (CONJUNCTS(MATCH_MP MLRSQ_HECKE_LOCAL_FACTS
                       (end_itlist CONJ ths)))
                    ["homHT",0; "homPJ",1; "gen",2]) THEN
  MLRK_CTX_TAC ["O"; n; "sp"] (fun tms -> USE_THEN (lb "n0") (fun th ->
    labs (CONJUNCTS(MATCH_MP (ISPECL tms MLRSQ_LEVEL_FACTS) th))
     ["mh1",0; "oph",1; "opc",2; "dia",3; "z0",4; "o1",5; "ng",6; "ad",7;
      "sb",8; "ml",9; "in",10; "hm",11; "sct",12; "gnt",13])) THEN
  MLRK_CTX_TAC
   ["O"; "FST " ^ mlrln_s_h1 n; "SND " ^ mlrln_s_h1 n;
    "cohcarrier_gens " ^ n ^ " sp";
    "cohcarrier_op_family " ^ n ^ " " ^ mlrln_s_top n ^ " (ring_module O)";
    "n" ^ pr; es; "ms" ^ pr; i0]
   (fun tms -> MLRK_USE (map lb ["mh1"; "oph"; "opc"; "split"; "i0n"])
     (fun ths ->
        labs (CONJUNCTS(MATCH_MP
               (REWRITE_RULE[PAIR] (ISPECL tms MLRLN_CORNER_CARRIER))
               (end_itlist CONJ ths)))
             ["esin",0; "crsub",1; "crc",2; "fix",3])) THEN
  MLRK_USE (map lb ["split"; "i0n"; "pikh"]) (fun ths ->
    let cs = CONJUNCTS(MATCH_MP MLRCOMB_CORNER_RESIDUE_FACTS
                        (end_itlist CONJ ths)) in
    LABEL_TAC (lb "esid") (el 1 cs) THEN
    LABEL_TAC (lb "chi") (MATCH_MP MLRCOMB_CORNER_CHARACTER
      (end_itlist CONJ [el 0 cs; el 1 cs; el 2 ths]))) THEN
  MLRK_USE (map lb ["eiso"; "crc"]) (fun ths ->
    labs (CONJUNCTS(BETA_RULE(MATCH_MP MLRSQ_ISO_FACTS
            (CONJ (el 0 ths) (el 1 ths)))))
     ["e0in",0; "e0inj",1; "e0sur",2; "e0lin",3; "e0id",4; "e0div",5]) THEN
  USE_THEN (lb "eiso") (fun th -> LABEL_TAC (lb "egh")
    (CONJUNCT1(GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ_GEN]
      (REWRITE_RULE[FST]
        (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN
          (MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM th))))));;

let mlrln_v17 = map mlrln_var
 ["N"; "sp"; "O"; "k"; "pl"; "theta"; "thetabar"; "l0"; "p"; "eT"; "bT";
  "n"; "es"; "ms"; "i0"; "pik"; "e"];;

let mlrln_operator_tm =
  list_mk_forall(mlrln_v17,
    mk_imp(list_mk_conj(mlrln_ant0 @ mlrln_corner),
      mlrk_parse_ctx mlrln_v17
       ("!a. a IN ring_carrier " ^ mlrln_s_th "N" "theta" ^
        " ==> ?A. A IN ring_carrier " ^ mlrln_s_tb "N" ^ " /\\ " ^
        "(!x. x IN group_carrier " ^ mlrln_s_mo "N" "thetabar" ^
        " ==> e (eT a x) = A (e x)) /\\ " ^
        "pik (ring_mul " ^ mlrln_s_tb "N" ^ " (es i0) A) = " ^
        mlrln_s_pt "N" "theta" ^ " a")));;

let MLRLN_OPERATOR_OF_HECKE = prove
 (mlrln_operator_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS (mlhk_lab_ant0 @ mlhk_lab_corner)) THEN
  MLRK_USE
   ["n0"; "primes"; "dvro"; "ch0"; "res"; "adic"; "theta"; "tbk"; "tht";
    "pl0"; "l0sp"; "l0c"; "l0ne"; "ial"]
   (fun ths ->
      let cs = CONJUNCTS(MATCH_MP ML_T1_RING (end_itlist CONJ ths)) in
      LABEL_TAC "ptc" (el 2 cs) THEN LABEL_TAC "ptt" (el 7 cs) THEN
      LABEL_TAC "pth" (CONJUNCT1(REWRITE_RULE[ring_epimorphism]
        (CONJUNCT1(REWRITE_RULE[residue_map] (el 0 cs)))))) THEN
  MLRLN_LEVEL_TAC "" "N" THEN
  MLRK_CTX_TAC
   [mlrln_s_th "N" "theta";
    "IMAGE " ^ mlrln_s_ht "N" "theta" ^ " (ring_carrier O) UNION IMAGE " ^
    mlrln_s_pj "N" "theta" ^
    " {heckerest N (hecke l 2) | l | prime l /\\ ~(l IN sp)}";
    mlrln_s_mo "N" "thetabar"; "eT"; mlrln_s_tb "N";
    "FST " ^ mlrln_s_h1 "N"; "e"; "k";
    "\\b. pik (ring_mul " ^ mlrln_s_tb "N" ^ " (es i0) b)";
    mlrln_s_pt "N" "theta"]
   (fun tms -> MP_TAC(ISPECL tms MLRLN_GENERATED_OPERATOR)) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  MLRK_X_GEN_TAC "a" THEN REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2
   (X_CHOOSE_THEN `c:R` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
   (X_CHOOSE_THEN `t:(complex->complex)->complex->complex`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC
       (X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC))))) THENL
   [MLRK_CTX_TAC
     ["RESTRICTION (group_carrier (FST " ^ mlrln_s_h1 "N" ^ ")) (SND " ^
      mlrln_s_h1 "N" ^ " c)"] (fun tms -> EXISTS_TAC (hd tms)) THEN
    USE_THEN "sct" (fun th -> MLRK_SAFE_SIMP_TAC[th]) THEN
    USE_THEN "pikc" (fun th -> MLRK_SAFE_SIMP_TAC[th]) THEN
    USE_THEN "ptc" (fun th -> MLRK_SAFE_SIMP_TAC[th]) THEN
    MLRK_X_GEN_TAC "x" THEN DISCH_TAC THEN
    USE_THEN "e0lin" (fun th -> MLRK_SAFE_SIMP_TAC[th]) THEN
    USE_THEN "e0in" (fun th -> USE_THEN "fix" (fun fx ->
      MLRK_SAFE_SIMP_TAC[RESTRICTION; th; fx]));
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `~(l divides N) /\ INL l IN cohcarrier_gens N sp`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[MLRCOMB_GENS_CASES; injectivity "sum";
                  distinctness "sum"; UNWIND_THM1] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MLRK_CTX_TAC
     ["RESTRICTION (group_carrier (FST " ^ mlrln_s_h1 "N" ^
      ")) (cohcarrier_op_family N " ^ mlrln_s_top "N" ^
      " (ring_module O) (INL l))"] (fun tms -> EXISTS_TAC (hd tms)) THEN
    USE_THEN "gnt" (fun th -> MLRK_SAFE_SIMP_TAC[th]) THEN
    USE_THEN "pikg" (fun th -> MLRK_SAFE_SIMP_TAC[th]) THEN
    USE_THEN "ptt" (fun th -> USE_THEN "tht" (fun tt ->
      MLRK_SAFE_SIMP_TAC[th; tt; GAMMA0_HECKE_ALGEBRA_T])) THEN
    MLRK_X_GEN_TAC "x" THEN DISCH_TAC THEN
    USE_THEN "etl" (fun th -> MLRK_SAFE_SIMP_TAC[th]) THEN
    USE_THEN "e0in" (fun th -> USE_THEN "fix" (fun fx ->
      MLRK_SAFE_SIMP_TAC[RESTRICTION; COHCARRIER_OP_FAMILY; th; fx]))]);;

(* ------------------------------------------------------------------------- *)
(* Tools. A term from a pool of theorems, up to alpha, conjunctions by       *)
(* parts (it names the conjunct that is missing); modus ponens of a theorem  *)
(* with its antecedent taken from the assumptions and some more theorems.    *)
(* ------------------------------------------------------------------------- *)

let rec mlrln_from_pool (pool:thm list) (tm:term) =
  try find (fun th -> aconv (concl th) tm) pool
  with Failure _ ->
    if is_conj tm then
      let a,b = dest_conj tm in
      CONJ (mlrln_from_pool pool a) (mlrln_from_pool pool b)
    else
      (print_string "mlrln_from_pool: not in the pool: ";
       print_term tm; print_newline();
       failwith "mlrln_from_pool");;

let MLRLN_USE_TAC (extra:thm list) (th:thm) : tactic =
  fun (asl,w) ->
    MP_TAC (MP th (mlrln_from_pool (extra @ map snd asl)
                     (lhand(concl th)))) (asl,w);;

(* ========================================================================= *)
(* THE CORNER. For corner realizations of the levels N and N q, an element A *)
(* of the operator algebra of the level N with T_q A y - q y = A A y on the  *)
(* corner and with the residue thetabar' (INL q): up maps the corner of the  *)
(* level N into the corner of the level N q. The partners for                *)
(* MLRLN_CORNER_INTERTWINE: T_l -> T_l for the primes l other than q (the    *)
(* residues agree by the hypotheses on thetabar, thetabar'), U_q -> A, a     *)
(* diamond -> 1.                                                             *)
(* ========================================================================= *)

let mlrln_Av = mk_var("A",`:(int^2^2->R)->(int^2^2->R)`);;

let mlrln_mem_tm =
  let vs = mlrln_card_vs @ [mlrln_Av] in
  let x1 = mlrk_parse_ctx vs ("A IN ring_carrier " ^ mlrln_s_tb "N")
  and x2 = mlrk_parse_ctx vs
   ("!x. x IN " ^ mlrln_s_cor "N" "es i0" ^
    " ==> group_div (FST " ^ mlrln_s_h1 "N" ^ ") (" ^ mlrln_s_tn "N" "q" ^
    " (A x)) (SND " ^ mlrln_s_h1 "N" ^ " (ring_of_num O q) x) = A (A x)")
  and x3 = mlrk_parse_ctx vs
   ("pik (ring_mul " ^ mlrln_s_tb "N" ^ " (es i0) A) = thetabar' (INL q)")
  and con = mlrk_parse_ctx vs
   ("!y. y IN " ^ mlrln_s_cor "N" "es i0" ^
    " ==> mlrln_up N q (ring_module O) A y IN " ^
    mlrln_s_cor "(N * q)" "es' i0'") in
  list_mk_forall(vs,mk_imp(list_mk_conj
    (mlrln_ant0 @ mlrln_link @ mlrln_corner @ mlrln_corner' @ [x1; x2; x3]),
    con));;

(* The facts of the two levels and of the legs with coefficients O, from the *)
(* labelled hypotheses (ant0, link, the two corners).                        *)

let MLRLN_TWO_LEVELS_TAC : tactic =
  SUBGOAL_THEN
   `~(N * q = 0) /\
    (!r1. prime r1 /\ r1 divides N * q ==> r1 IN (sp:num->bool)) /\
    ~(q = 0)`
   (CONJUNCTS_THEN2 (LABEL_TAC "n0'")
     (CONJUNCTS_THEN2 (LABEL_TAC "primes'") (LABEL_TAC "q0"))) THENL
   [MLRK_USE ["n0"; "primes"; "pq"; "qsp"] (fun ths ->
      MP_TAC(end_itlist CONJ ths)) THEN
    REWRITE_TAC[MULT_EQ_0] THEN
    MESON_TAC[PRIME_0; PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME];
    ALL_TAC] THEN
  MLRLN_LEVEL_TAC "" "N" THEN MLRLN_LEVEL_TAC "'" "(N * q)" THEN
  USE_THEN "res" (fun th ->
    let ep = REWRITE_RULE[ring_epimorphism]
              (CONJUNCT1(REWRITE_RULE[residue_map] th)) in
    LABEL_TAC "fk" (MATCH_MP RESIDUE_MAP_FIELD th) THEN
    LABEL_TAC "plh" (CONJUNCT1 ep) THEN LABEL_TAC "pls" (CONJUNCT2 ep)) THEN
  MLRK_CTX_TAC
   ["O"; "FST(ring_module O)"; "SND(ring_module O)"; "N"; "q";
    mlrln_s_top "N"; mlrln_s_top "(N * q)"]
   (fun tms -> MLRLN_USE_TAC []
     (REWRITE_RULE[PAIR; MODULE_RING_MODULE] (ISPECL tms MLRLN_LEGS))) THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["le1",2; "leq",3; "i1",6; "iq",7; "j1",8; "jq",9; "tqh",10;
      "tab",11; "tl",12]) THEN
  MAP_EVERY (fun s -> USE_THEN s (fun th ->
      MAP_EVERY ASSUME_TAC (mlrln_homfacts th)))
   ["i1"; "iq"; "j1"; "jq"; "tqh"] THEN
  MLRK_CTX_TAC
   ["!gn x. gn IN cohcarrier_gens N sp /\\ x IN group_carrier (FST " ^
    mlrln_s_h1 "N" ^ ") ==> " ^ mlrln_s_tn "N" "q" ^
    " (cohcarrier_op_family N " ^ mlrln_s_top "N" ^
    " (ring_module O) gn x) = cohcarrier_op_family N " ^ mlrln_s_top "N" ^
    " (ring_module O) gn (" ^ mlrln_s_tn "N" "q" ^ " x)"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "tqc")) THENL
   [MAP_EVERY X_GEN_TAC [`gn:num+int`; `x:int^2^2->R`] THEN STRIP_TAC THEN
    MLRK_CTX_TAC
     ["O"; "N"; "sp"; "q";
      "RESTRICTION (group_carrier (FST " ^ mlrln_s_h1 "N" ^
      ")) (cohcarrier_op_family N " ^ mlrln_s_top "N" ^
      " (ring_module O) gn)"]
     (fun tms -> MP_TAC(ISPECL tms MLRSQ_HECKE_T_COMMUTES)) THEN
    USE_THEN "gnt" (fun th -> ASM_SIMP_TAC[th]) THEN
    DISCH_THEN(MP_TAC o SPEC `x:int^2^2->R`) THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC];;

(* The partners of the generators of the level N q other than U_q.           *)

let MLRLN_MEM_UP_TAC : tactic =
  X_GEN_TAC `gn:num+int` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN MP_TAC th)
                             (LABEL_TAC "gne")) THEN
  REWRITE_TAC[MLRCOMB_GENS_CASES] THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `l:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "lp") (LABEL_TAC "ldj"))))
   (X_CHOOSE_THEN `d:int` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))
  THENL
   [SUBGOAL_THEN `~(l:num = q)` (LABEL_TAC "lq") THENL
     [USE_THEN "gne" MP_TAC THEN REWRITE_TAC[injectivity "sum"];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `INL l IN cohcarrier_gens N sp /\
      (thetabar':num+int->K) (INL l) = (thetabar:num+int->K) (INL l)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[MLRCOMB_GENS_CASES; injectivity "sum";
                  distinctness "sum"; UNWIND_THM1] THEN
      MLRK_USE ["primes"; "pq"; "tbo"; "tbn"; "lp"; "ldj"; "lq"]
       (fun ths -> MP_TAC(end_itlist CONJ ths)) THEN
      MESON_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME; DIVIDES_RMUL];
      ALL_TAC] THEN
    MLRK_CTX_TAC
     ["RESTRICTION (group_carrier (FST " ^ mlrln_s_h1 "N" ^
      ")) (cohcarrier_op_family N " ^ mlrln_s_top "N" ^
      " (ring_module O) (INL l))"] (fun tms -> EXISTS_TAC (hd tms)) THEN
    USE_THEN "gnt" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "pikg" (fun th -> USE_THEN "pikg'" (fun th' ->
      ASM_SIMP_TAC[th; th'])) THEN
    X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
    USE_THEN "tl" (fun th ->
      ASM_SIMP_TAC[RESTRICTION; COHCARRIER_OP_FAMILY; th]);
    MLRK_CTX_TAC ["ring_1 " ^ mlrln_s_tb "N"]
     (fun tms -> EXISTS_TAC (hd tms)) THEN
    REWRITE_TAC[RING_1] THEN
    USE_THEN "chi" (fun th ->
      REWRITE_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_1 th)]) THEN
    USE_THEN "pikg'" (fun th -> USE_THEN "tbd'" (fun td ->
      ASM_SIMP_TAC[th; td])) THEN
    X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
    USE_THEN "dia'" (fun th -> USE_THEN "o1" (fun o1 ->
      ASM_SIMP_TAC[th; o1]))];;

(* The partners of the generators of the level N.                            *)

let MLRLN_MEM_DOWN_TAC : tactic =
  X_GEN_TAC `gn:num+int` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[MLRCOMB_GENS_CASES] THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `l:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "lp") (LABEL_TAC "ldj"))))
   (X_CHOOSE_THEN `d:int` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))
  THENL
   [SUBGOAL_THEN `~(l:num = q) /\ INL l IN cohcarrier_gens (N * q) sp`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[MLRCOMB_GENS_CASES; injectivity "sum";
                  distinctness "sum"; UNWIND_THM1] THEN
      MLRK_USE ["pq"; "qn"; "qsp"; "lp"; "ldj"]
       (fun ths -> MP_TAC(end_itlist CONJ ths)) THEN
      MESON_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME; DIVIDES_RMUL];
      ALL_TAC] THEN
    MLRK_CTX_TAC
     ["RESTRICTION (group_carrier (FST " ^ mlrln_s_h1 "(N * q)" ^
      ")) (cohcarrier_op_family (N * q) " ^ mlrln_s_top "(N * q)" ^
      " (ring_module O) (INL l))"] (fun tms -> EXISTS_TAC (hd tms)) THEN
    USE_THEN "gnt'" (fun th -> ASM_SIMP_TAC[th]) THEN
    X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
    USE_THEN "tl" (fun th ->
      ASM_SIMP_TAC[RESTRICTION; COHCARRIER_OP_FAMILY; th]);
    MLRK_CTX_TAC ["ring_1 " ^ mlrln_s_tb "(N * q)"]
     (fun tms -> EXISTS_TAC (hd tms)) THEN
    REWRITE_TAC[RING_1] THEN
    X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
    USE_THEN "dia" (fun th -> USE_THEN "o1'" (fun o1 ->
      ASM_SIMP_TAC[th; o1]))];;

let mlrln_ci_strings =
  ["O"; "FST " ^ mlrln_s_h1 "N"; "SND " ^ mlrln_s_h1 "N";
   "cohcarrier_gens N sp";
   "cohcarrier_op_family N " ^ mlrln_s_top "N" ^ " (ring_module O)";
   "FST " ^ mlrln_s_h1 "(N * q)"; "SND " ^ mlrln_s_h1 "(N * q)";
   "cohcarrier_gens (N * q) sp";
   "cohcarrier_op_family (N * q) " ^ mlrln_s_top "(N * q)" ^
   " (ring_module O)";
   "k"; "pl";
   "(cohcarrier_i_deg (N * q) " ^ mlrln_s_top "(N * q)" ^
   " 1):(int^2^2->R)->(int^2^2->R)";
   "(cohcarrier_i_deg (N * q) " ^ mlrln_s_top "(N * q)" ^
   " q):(int^2^2->R)->(int^2^2->R)";
   "A:(int^2^2->R)->(int^2^2->R)"; mlrln_s_tn "N" "q"; "(INL q):num+int";
   "ring_of_num O q"; "n"; "es"; "ms"; "i0"; "pik"; "n'"; "es'"; "ms'";
   "i0'"; "pik'"];;

let MLRLN_UP_MEM_CORNER = prove
 (mlrln_mem_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS
   (mlhk_lab_ant0 @ mlrln_lab_link @ mlhk_lab_corner @ mlrln_lab_corner' @
    ["Ain"; "rel"; "ares"])) THEN
  MLRLN_TWO_LEVELS_TAC THEN
  MLRK_CTX_TAC mlrln_ci_strings (fun tms ->
    let th = REWRITE_RULE[PAIR] (ISPECL tms MLRLN_CORNER_INTERTWINE) in
    let hy i = el i (conjuncts(lhand(concl th))) in
    SUBGOAL_THEN (hy 22) (LABEL_TAC "g0in") THENL
     [REWRITE_TAC[MLRCOMB_GENS_CASES; injectivity "sum";
                  distinctness "sum"; UNWIND_THM1] THEN
      USE_THEN "pq" (fun pq ->
        REWRITE_TAC[pq; NUMBER_RULE `(q:num) divides N * q`]);
      ALL_TAC] THEN
    SUBGOAL_THEN (hy 24) ASSUME_TAC THENL
     [X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
      REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
      USE_THEN "tab" (fun tb -> ASM_SIMP_TAC[tb]);
      ALL_TAC] THEN
    SUBGOAL_THEN (hy 26) ASSUME_TAC THENL
     [USE_THEN "ares" SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "pikg'" MATCH_MP_TAC THEN USE_THEN "g0in" ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (hy 27) ASSUME_TAC THENL [MLRLN_MEM_UP_TAC; ALL_TAC] THEN
    SUBGOAL_THEN (hy 28) ASSUME_TAC THENL [MLRLN_MEM_DOWN_TAC; ALL_TAC] THEN
    MLRLN_USE_TAC [ISPECL [el 0 tms; `q:num`] RING_OF_NUM] th) THEN
  REWRITE_TAC[mlrln_up] THEN DISCH_THEN ACCEPT_TAC);;

(* ========================================================================= *)
(* IHARA'S LEMMA ON THE CORNER. On the corner of es i0 of the level N (not   *)
(* Eisenstein at l0), for A in the operator algebra: if up v is w z then v   *)
(* is w v1 with v1 in the corner (MLRLN_UP_DIVISIBLE_EIS, then               *)
(* MLRSQ_CORNER_EIS_DIVIDES at the second defect); and up is injective on    *)
(* the corner (MLRLN_UP_KERNEL_EIS, then the same at w = 0).                 *)
(* ========================================================================= *)

let mlrln_ihara_vs = mlrln_v17 @ [mlrln_var "q"; mlrln_Av];;

let mlrln_ihara_tm =
  let vs = mlrln_ihara_vs in
  let x1 = mlrk_parse_ctx vs ("A IN ring_carrier " ^ mlrln_s_tb "N")
  and c1 = mlrk_parse_ctx vs
   ("!w v z. w IN ring_carrier O /\\ " ^
    "maximal_ideal O (ideal_generated O {w}) /\\ v IN " ^
    mlrln_s_cor "N" "es i0" ^ " /\\ z IN group_carrier (FST " ^
    mlrln_s_h1 "(N * q)" ^ ") /\\ mlrln_up N q (ring_module O) A v = SND " ^
    mlrln_s_h1 "(N * q)" ^ " w z ==> ?v1. v1 IN " ^
    mlrln_s_cor "N" "es i0" ^ " /\\ v = SND " ^ mlrln_s_h1 "N" ^ " w v1")
  and c2 = mlrk_parse_ctx vs
   ("!v. v IN " ^ mlrln_s_cor "N" "es i0" ^
    " /\\ mlrln_up N q (ring_module O) A v = group_id (FST " ^
    mlrln_s_h1 "(N * q)" ^ ") ==> v = group_id (FST " ^ mlrln_s_h1 "N" ^
    ")") in
  list_mk_forall(vs,mk_imp(list_mk_conj
    (mlrln_ant0 @ map (fun i -> el i mlrln_link) [0; 1; 2] @
     mlrln_corner @ [x1]),mk_conj(c1,c2)));;

(* The setup: l0 does not divide N q; the facts of the level N; A is a       *)
(* module map; 2 is a unit of O; the defect is a module map.                 *)

let MLRLN_IHARA_SETUP_TAC : tactic =
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS
   (mlhk_lab_ant0 @ ["pq"; "qn"; "qsp"] @ mlhk_lab_corner @ ["Ain"])) THEN
  SUBGOAL_THEN `~(l0 divides N * q) /\ ~(l0 divides N) /\ ~(l0 = 0)`
  STRIP_ASSUME_TAC THENL
   [MLRK_USE ["primes"; "pq"; "qsp"; "pl0"; "l0sp"] (fun ths ->
      MP_TAC(end_itlist CONJ ths)) THEN
    MESON_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME; PRIME_0];
    ALL_TAC] THEN
  MLRLN_LEVEL_TAC "" "N" THEN
  USE_THEN "Ain" (fun ai -> USE_THEN "hm" (fun hm ->
    LABEL_TAC "Ah" (MATCH_MP hm ai))) THEN
  SUBGOAL_THEN `ring_unit (O:R ring) (ring_of_num O 2)` (LABEL_TAC "two")
  THENL
   [MATCH_MP_TAC ML_A0_RESIDUE_MAP_TWO_UNIT THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `pl:R->K`; `p:num`] THEN
    USE_THEN "res" (fun th ->
      ASM_REWRITE_TAC[MATCH_MP RESIDUE_MAP_FIELD th]) THEN
    MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`;
                   `ring_of_num (O:R ring) p`] RESIDUE_MAP_UNIT) THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  MLRK_CTX_TAC
   ["O"; "FST(ring_module O)"; "SND(ring_module O)"; "N"; "l0"]
   (fun tms -> MP_TAC(REWRITE_RULE[PAIR; MODULE_RING_MODULE]
     (ISPECL tms MLRSQ_EIS_HOMOMORPHISM))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "eish");;

let MLRLN_UP_CORNER_IHARA = prove
 (mlrln_ihara_tm,
  MLRLN_IHARA_SETUP_TAC THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`w:R`; `v:int^2^2->R`; `z:int^2^2->R`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`O:R ring`; `k:K ring`; `pl:R->K`; `w:R`]
      MLRSQ_UNIFORMIZER_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MLRK_CTX_TAC
     ["O"; "FST(ring_module O)"; "SND(ring_module O)";
      "FST(algebra_module (O,k) pl)"; "SND(algebra_module (O,k) pl)";
      "pl"; "w"; "N"; "q"; "l0"; "A:(int^2^2->R)->(int^2^2->R)"; "v"; "z";
      mlrln_s_top "N"; mlrln_s_top "(N * q)"]
     (fun tms -> MP_TAC(REWRITE_RULE[PAIR; MODULE_RING_MODULE]
       (ISPECL tms MLRLN_UP_DIVISIBLE_EIS))) THEN
    USE_THEN "fix" (fun fx ->
      FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP fx)) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [MLRK_CTX_TAC
       ["O"; "FST(algebra_module (O,k) pl)"; "SND(algebra_module (O,k) pl)"]
       (fun tms -> MP_TAC(REWRITE_RULE[PAIR]
         (ISPECL tms ML_A0_MODULE_NO_TWO_TORSION))) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `y:int^2^2->R` STRIP_ASSUME_TAC)] THEN
    MATCH_MP_TAC MLRSQ_CORNER_EIS_DIVIDES THEN
    MLRK_CTX_TAC
     ["k"; "pl"; "sp"; "thetabar"; "n"; "ms"; "pik"; "l0";
      "mlrsq_eis O N l0 (ring_module O) y"]
     (fun tms -> MAP_EVERY EXISTS_TAC tms) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "eish" (fun th ->
      let fs = mlrln_homfacts th in ASM_SIMP_TAC[el 0 fs; el 3 fs]);
    ALL_TAC] THEN
  X_GEN_TAC `v:int^2^2->R` THEN STRIP_TAC THEN
  MLRK_CTX_TAC
   ["O"; "FST(ring_module O)"; "SND(ring_module O)"; "N"; "q"; "l0";
    "A:(int^2^2->R)->(int^2^2->R)"; "v"; mlrln_s_top "N";
    mlrln_s_top "(N * q)"]
   (fun tms -> MP_TAC(REWRITE_RULE[PAIR; MODULE_RING_MODULE]
     (ISPECL tms MLRLN_UP_KERNEL_EIS))) THEN
  USE_THEN "fix" (fun fx -> ASM_SIMP_TAC[fx]) THEN
  ANTS_TAC THENL
   [MLRK_CTX_TAC ["O"; "FST(ring_module O)"; "SND(ring_module O)"]
     (fun tms -> MATCH_MP_TAC(REWRITE_RULE[PAIR; MODULE_RING_MODULE]
       (ISPECL tms ML_A0_MODULE_NO_TWO_TORSION))) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`O:R ring`; `k:K ring`; `pl:R->K`; `N:num`; `sp:num->bool`;
    `thetabar:num+int->K`; `n:num`; `es:num->(int^2^2->R)->int^2^2->R`;
    `ms:num->((int^2^2->R)->int^2^2->R)->bool`; `i0:num`;
    `pik:((int^2^2->R)->int^2^2->R)->K`; `l0:num`; `ring_0 (O:R ring)`;
    `v:int^2^2->R`; `v:int^2^2->R`] MLRSQ_CORNER_EIS_DIVIDES) THEN
  USE_THEN "mh1" (fun th -> USE_THEN "fix" (fun fx ->
    USE_THEN "eish" (fun eh ->
      let m0 = MATCH_MP MODULE_0_SMUL
                (GEN_REWRITE_RULE RAND_CONV [GSYM PAIR] th)
      and e0 = CONJUNCT1(CONJUNCT2(REWRITE_RULE[group_homomorphism]
                (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN
                  eh))) in
      ASM_SIMP_TAC[RING_0; fx; m0; e0] THEN
      DISCH_THEN(X_CHOOSE_THEN `v1:int^2^2->R`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      ASM_SIMP_TAC[fx; m0]))));;

(* ========================================================================= *)
(* PARABOLIC CLASSES AND ADJOINTNESS. For a pairing family bp with the block *)
(* property (cusp_form_bfam0_block) and A in the operator algebra of the     *)
(* level N: up and down map parabolic classes to parabolic classes, and down *)
(* is the adjoint of up (j_q is adjoint to i_1, j_1 to i_q, A is             *)
(* self-adjoint).                                                            *)
(* ========================================================================= *)

let mlrln_adj_tm =
 `!(r:R ring) (bp:num->(int^2^2->R)->(int^2^2->R)->R) N q (sp:num->bool)
   A (Hm:int->bool) (Hm':int->bool) W0 W1.
     cusp_form_bfam0_block r bp /\ ~(N = 0) /\ prime q /\ ~(q divides N) /\
     Hm = group_carrier(unit_group(integer_mod_ring N)) /\
     Hm' = group_carrier(unit_group(integer_mod_ring (N * q))) /\
     W0 = period_parabolic_homs (cohcarrier_gamma_h N Hm) (ring_module r) /\
     W1 = period_parabolic_homs (cohcarrier_gamma_h (N * q) Hm')
            (ring_module r) /\
     A IN ring_carrier
           (cohcarrier_heckedata_op_subalgebra r
             (cohcarrier_h1 N Hm (ring_module r)) (cohcarrier_gens N sp)
             (cohcarrier_op_family N Hm (ring_module r)))
     ==> (!x. x IN W0 ==> mlrln_up N q (ring_module r) A x IN W1) /\
         (!y. y IN W1 ==> mlrln_down N q (ring_module r) A y IN W0) /\
         (!x y. x IN W0 /\ y IN W1
                ==> bp N (mlrln_down N q (ring_module r) A y) x =
                    bp (N * q) y (mlrln_up N q (ring_module r) A x))`;;

(* The setup: the subgroups, the facts of MLRLN_LEGS, of the block at both   *)
(* levels and of A on the parabolic classes, with H, H', W0, W1 folded.      *)

let MLRLN_ADJ_SETUP_TAC : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(Hm:int->bool) subgroup_of unit_group(integer_mod_ring N) /\
    (Hm':int->bool) subgroup_of unit_group(integer_mod_ring (N * q))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "deg" o CONJUNCT2 o
    REWRITE_RULE[cusp_form_bfam0_block] o check (fun th ->
      fst(dest_const(fst(strip_comb(concl th)))) =
      "cusp_form_bfam0_block")) THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
  MP_TAC(ISPECL [`r:R ring`; `FST(ring_module (r:R ring))`;
                 `SND(ring_module (r:R ring))`; `N:num`; `q:num`;
                 `Hm:int->bool`; `Hm':int->bool`] MLRLN_LEGS) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["q0",0; "nq0",1; "le1",2; "leq",3; "i1",6; "iq",7; "j1",8; "jq",9])
  THEN
  MP_TAC(ISPECL
   [`r:R ring`; `bp:num->(int^2^2->R)->(int^2^2->R)->R`; `N:num`;
    `Hm:int->bool`; `cohcarrier_h1 N (Hm:int->bool) (ring_module (r:R ring))`;
    `W0:(int^2^2->R)->bool`] MLRCOMB_BFAM0_BLOCK_LEVEL) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `bp:num->(int^2^2->R)->(int^2^2->R)->R`; `N * q`;
    `Hm':int->bool`;
    `cohcarrier_h1 (N * q) (Hm':int->bool) (ring_module (r:R ring))`;
    `W1:(int^2^2->R)->bool`] MLRCOMB_BFAM0_BLOCK_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["sg1",0; "dv21",13]) THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["sg0",0; "dv10",14]) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `bp:num->(int^2^2->R)->(int^2^2->R)->R`; `N:num`;
    `sp:num->bool`; `A:(int^2^2->R)->(int^2^2->R)`]
   MLRCOMB_OP_SUBALGEBRA_PARABOLIC_SELF_ADJOINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Ap") (LABEL_TAC "Asa"));;

let MLRLN_UP_DOWN_ADJOINT = prove
 (mlrln_adj_tm,
  let degtac d d' =
    USE_THEN "deg" (MP_TAC o SPECL
     [`N:num`; `N * q`; `Hm:int->bool`; `Hm':int->bool`; d; d';
      `W0:(int^2^2->R)->bool`; `W1:(int^2^2->R)->bool`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ARITH_EQ; DIV_MULT; MULT_CLAUSES];
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]] in
  MLRLN_ADJ_SETUP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN W0
         ==> cohcarrier_i_deg (N * q) Hm' 1 x IN
             (W1:(int^2^2->R)->bool) /\
             cohcarrier_i_deg (N * q) Hm' q x IN W1) /\
    (!y. y IN W1
         ==> cohcarrier_j_deg N Hm (N * q) Hm' 1 (ring_module (r:R ring))
               y IN (W0:(int^2^2->R)->bool) /\
             cohcarrier_j_deg N Hm (N * q) Hm' q (ring_module r) y IN W0)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ip") (LABEL_TAC "jp")) THENL
   [CONJ_TAC THEN X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:R ring`; `N:num`; `N * q`; `Hm:int->bool`; `Hm':int->bool`; `1`;
        `FST(ring_module (r:R ring))`; `SND(ring_module (r:R ring))`;
        `x:int^2^2->R`] MLRCOMB_I_DEG_MEM_PARABOLIC_HOMS);
      MP_TAC(ISPECL
       [`r:R ring`; `N:num`; `N * q`; `Hm:int->bool`; `Hm':int->bool`;
        `q:num`; `FST(ring_module (r:R ring))`;
        `SND(ring_module (r:R ring))`; `x:int^2^2->R`]
       MLRCOMB_I_DEG_MEM_PARABOLIC_HOMS);
      MP_TAC(ISPECL
       [`r:R ring`; `N:num`; `Hm:int->bool`; `N * q`; `Hm':int->bool`; `1`;
        `FST(ring_module (r:R ring))`; `SND(ring_module (r:R ring))`;
        `x:int^2^2->R`] COHCARRIER_J_DEG_MEM_PARABOLIC_HOMS);
      MP_TAC(ISPECL
       [`r:R ring`; `N:num`; `Hm:int->bool`; `N * q`; `Hm':int->bool`;
        `q:num`; `FST(ring_module (r:R ring))`;
        `SND(ring_module (r:R ring))`; `x:int^2^2->R`]
       COHCARRIER_J_DEG_MEM_PARABOLIC_HOMS)] THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE; ARITH_EQ];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[mlrln_up] THEN
    MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_SIMP_TAC[];
    X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[mlrln_down] THEN
    MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:int^2^2->R`; `y:int^2^2->R`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[mlrln_down; mlrln_up] THEN
    USE_THEN "dv10" (fun th -> USE_THEN "dv21" (fun th' ->
      ASM_SIMP_TAC[th; th'])) THEN
    BINOP_TAC THENL
     [USE_THEN "Asa" (fun th -> ASM_SIMP_TAC[th]) THEN
      degtac `1` `q:num`;
      degtac `q:num` `1`]]);;

(* ========================================================================= *)
(* THE MAPS OF THE RUNG. The statement: the hypotheses of MLRSQ_RUNG_MAPS    *)
(* with N q for N q^2 (without "q <> p" and "thetabar' (INL q) = 0"), and    *)
(* two elements a, tq of the local algebra Th of the level N: tq acts on Mo  *)
(* as T_q; a a + q = tq a on Mo; the residue of a is thetabar' (INL q). The  *)
(* conclusion: the clauses 1 to 4, 7, 8 of that theorem for io, jo, and      *)
(* jo o io = eT dl.                                                          *)
(* ========================================================================= *)

let mlrln_av = mk_var("a",`:mlrln_th`)
and mlrln_tqv = mk_var("tq",`:mlrln_th`);;

let mlrln_io,mlrln_jo =
  let im = el 0 mlrln_card_wit and jm = el 1 mlrln_card_wit in
  mk_var("io",type_of im),mk_var("jo",type_of jm);;

let mlrln_s_dl =
  let th = mlrln_s_th "N" "theta" in
  "(ring_sub " ^ th ^ " (ring_sub " ^ th ^ " (ring_mul " ^ th ^
  " (ring_mul " ^ th ^ " a tq) a) (ring_mul " ^ th ^ " a (ring_of_num " ^
  th ^ " (q + 1)))) (ring_sub " ^ th ^ " (ring_mul " ^ th ^
  " (ring_of_num " ^ th ^ " (q + 1)) a) tq))";;

let mlrln_maps_vs = mlrln_card_vs @ [mlrln_av; mlrln_tqv];;

let mlrln_maps_extra =
  let vs = mlrln_maps_vs in
  let th = mlrln_s_th "N" "theta" and mo = mlrln_s_mo "N" "thetabar" in
  map (mlrk_parse_ctx vs)
   ["a IN ring_carrier " ^ th;
    "tq IN ring_carrier " ^ th;
    "!x. x IN group_carrier " ^ mo ^ " ==> e (eT tq x) = " ^
    mlrln_s_tn "N" "q" ^ " (e x)";
    "!x. x IN group_carrier " ^ mo ^ " ==> eT (ring_add " ^ th ^
    " (ring_mul " ^ th ^ " a a) (ring_of_num " ^ th ^
    " q)) x = eT (ring_mul " ^ th ^ " tq a) x";
    mlrln_s_pt "N" "theta" ^ " a = thetabar' (INL q)"];;

let mlrln_maps_cls =
  let sub = vsubst [mlrln_io,el 0 mlrln_card_wit;
                    mlrln_jo,el 1 mlrln_card_wit] in
  let cl i = sub(el i mlrln_card_cls) in
  let c5 = mlrk_parse_ctx (mlrln_maps_vs @ [mlrln_io; mlrln_jo])
   ("!x. x IN group_carrier " ^ mlrln_s_mo "N" "thetabar" ^
    " ==> jo (io x) = eT " ^ mlrln_s_dl ^ " x") in
  [cl 0; cl 1; cl 2; cl 3; c5; cl 6; cl 7];;

let mlrln_maps_tm =
  list_mk_forall(mlrln_maps_vs,mk_imp(list_mk_conj
    (mlrln_ant0 @ mlrln_link @ mlrln_corner @ mlrln_corner' @
     mlrln_maps_extra),
    list_mk_exists([mlrln_io; mlrln_jo],list_mk_conj mlrln_maps_cls)));;

(* The values of a ring homomorphism (a form for the simplifier).            *)

let MLRLN_HOM_IN = prove
 (`!r r' (f:A->B).
        ring_homomorphism (r,r') f
        ==> !x. x IN ring_carrier r ==> f x IN ring_carrier r'`,
  SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

(* Two identities in a module.                                               *)

let MLRLN_QUAD_MODULE = prove
 (`!(t:T ring) (G:M group) s a tq c x.
        module t (G,s) /\ a IN ring_carrier t /\ tq IN ring_carrier t /\
        c IN ring_carrier t /\ x IN group_carrier G /\
        s (ring_add t (ring_mul t a a) c) x = s (ring_mul t tq a) x
        ==> group_div G (s tq (s a x)) (s c x) = s a (s a x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  MODULE_ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MODULE_ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                      GROUP_MUL_RINV; GROUP_MUL_RID]);;

let MLRLN_DL_MODULE = prove
 (`!(t:T ring) (G:M group) s a tq c x.
        module t (G,s) /\ a IN ring_carrier t /\ tq IN ring_carrier t /\
        c IN ring_carrier t /\ x IN group_carrier G
        ==> s (ring_sub t
                (ring_sub t (ring_mul t (ring_mul t a tq) a)
                            (ring_mul t a c))
                (ring_sub t (ring_mul t c a) tq)) x =
            group_div G
             (group_div G (s a (s tq (s a x))) (s a (s c x)))
             (group_div G (s c (s a x)) (s tq x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul t a tq IN ring_carrier t /\
    ring_mul t (ring_mul t a tq) a IN ring_carrier t /\
    ring_mul t a c IN ring_carrier t /\
    ring_mul t c a IN ring_carrier t /\
    ring_sub t (ring_mul t (ring_mul t a tq) a) (ring_mul t a c) IN
    ring_carrier t /\
    ring_sub t (ring_mul t c a) (tq:T) IN ring_carrier t`
  STRIP_ASSUME_TAC THENL [MLRLN_RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:T->M->M) a x IN group_carrier G /\ s c x IN group_carrier G /\
    s tq x IN group_carrier G /\ s tq (s a x) IN group_carrier G /\
    s a (s tq (s a x)) IN group_carrier G /\
    s a (s c x) IN group_carrier G /\ s c (s a x) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      let sm = MATCH_MP MODULE_SMUL th in
      REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC sm THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  MODULE_ASM_SIMP_TAC[]);;

(* The setup of the main proof: the hypotheses with labels, the two levels,  *)
(* the operator A of a with its residue (ares), A A y + q y = A T_q y on the *)
(* corner (rel).                                                             *)

let MLRLN_MAPS_SETUP_TAC : tactic =
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS
   (mlhk_lab_ant0 @ mlrln_lab_link @ mlhk_lab_corner @ mlrln_lab_corner' @
    ["ain"; "tqin"; "tqe"; "quad"; "ares0"])) THEN
  MLRLN_TWO_LEVELS_TAC THEN
  MLRK_USE (mlhk_lab_ant0 @ mlhk_lab_corner) (fun ths ->
    USE_THEN "ain" (fun ai -> MP_TAC(MATCH_MP
      (MATCH_MP MLRLN_OPERATOR_OF_HECKE (end_itlist CONJ ths)) ai))) THEN
  DISCH_THEN(X_CHOOSE_THEN `A:(int^2^2->R)->(int^2^2->R)` (fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "Ain" (el 0 cs) THEN LABEL_TAC "Ae" (el 1 cs) THEN
    LABEL_TAC "Ares" (el 2 cs))) THEN
  USE_THEN "Ain" (fun ai -> USE_THEN "hm" (fun hm ->
    let ah = MATCH_MP hm ai in
    LABEL_TAC "Ah" ah THEN MAP_EVERY ASSUME_TAC (mlrln_homfacts ah))) THEN
  USE_THEN "Ares" (fun th -> USE_THEN "ares0" (fun th0 ->
    LABEL_TAC "ares" (TRANS th th0))) THEN
  USE_THEN "homHT" (fun th ->
    LABEL_TAC "hTn" (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)) THEN
  MLRK_CTX_TAC
   ["!x. x IN " ^ mlrln_s_cor "N" "es i0" ^
    " ==> group_div (FST " ^ mlrln_s_h1 "N" ^ ") (" ^ mlrln_s_tn "N" "q" ^
    " (A x)) (SND " ^ mlrln_s_h1 "N" ^ " (ring_of_num O q) x) = A (A x)"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "rel")) THENL
   [X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
    USE_THEN "e0sur" (fun th -> FIRST_X_ASSUM(MP_TAC o MATCH_MP th)) THEN
    DISCH_THEN(MLRK_X_CHOOSE_THEN "x"
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    MLRK_CTX_TAC
     [mlrln_s_th "N" "theta"; mlrln_s_mo "N" "thetabar"; "eT"; "a"; "tq";
      "ring_of_num " ^ mlrln_s_th "N" "theta" ^ " q"; "x"]
     (fun tms -> MP_TAC(ISPECL tms MLRLN_QUAD_MODULE)) THEN
    MLRK_USE ["quad"; "modT"; "ain"; "tqin"] (fun ths ->
      MLRK_SAFE_SIMP_TAC(RING_OF_NUM :: ths)) THEN
    DISCH_THEN(MP_TAC o AP_TERM `e:mlrln_xt->int^2^2->R`) THEN
    USE_THEN "hTn" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MLRK_USE ["modT"; "homHT"; "e0div"; "tqe"; "Ae"; "e0lin"] (fun ths ->
      MLRK_SAFE_SIMP_TAC([MATCH_MP MODULE_SMUL (el 0 ths);
                          MATCH_MP MLRLN_HOM_IN (el 1 ths); RING_OF_NUM] @
                         tl(tl ths)));
    ALL_TAC];;

(* The facts of the maps on H^1 for the operator A: membership of the        *)
(* corner (mem), Ihara on the corner (sat, inj), the module maps up, down    *)
(* (uph, dnh), T_l o up = up o T_l (uptl), down o up (dnup), parabolic       *)
(* classes and adjointness (upp, dnp, adj); es i0 preserves the parabolic    *)
(* classes and is self-adjoint (esp, essa).                                  *)

let MLRLN_MAPS_FACTS_TAC : tactic =
  MLRK_USE
   (mlhk_lab_ant0 @ mlrln_lab_link @ mlhk_lab_corner @ mlrln_lab_corner' @
    ["Ain"; "rel"; "ares"])
   (fun ths -> LABEL_TAC "mem"
     (MATCH_MP MLRLN_UP_MEM_CORNER (end_itlist CONJ ths))) THEN
  MLRK_USE
   (mlhk_lab_ant0 @ ["pq"; "qn"; "qsp"] @ mlhk_lab_corner @ ["Ain"])
   (fun ths ->
      let th = MATCH_MP MLRLN_UP_CORNER_IHARA (end_itlist CONJ ths) in
      LABEL_TAC "sat" (CONJUNCT1 th) THEN
      LABEL_TAC "inj" (CONJUNCT2 th)) THEN
  MLRK_CTX_TAC
   ["O"; "FST(ring_module O)"; "SND(ring_module O)"; "N"; "q";
    "A:(int^2^2->R)->(int^2^2->R)"; mlrln_s_top "N"; mlrln_s_top "(N * q)"]
   (fun tms ->
      MLRLN_USE_TAC [] (REWRITE_RULE[PAIR; MODULE_RING_MODULE]
        (ISPECL tms MLRLN_UP_FACTS)) THEN
      DISCH_THEN(fun th ->
        let cs = CONJUNCTS th in
        MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
         ["uph",0; "dnh",1; "uptl",2]) THEN
      MLRLN_USE_TAC [] (REWRITE_RULE[PAIR; MODULE_RING_MODULE]
        (ISPECL tms MLRLN_DOWN_UP)) THEN
      DISCH_THEN(LABEL_TAC "dnup")) THEN
  SUBGOAL_THEN `cusp_form_bfam0_block (O:R ring) (cusp_form_bfam0 O)`
  (LABEL_TAC "blk") THENL
   [REWRITE_TAC[cusp_form_bfam0] THEN CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC(INST_TYPE [`:R`,`:L`] MLJD_Q1A) THEN EXISTS_TAC `p:num` THEN
    MLRK_USE ["dvro"; "res"] (fun ths ->
      ASM_REWRITE_TAC[] THEN MP_TAC(end_itlist CONJ ths)) THEN
    MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN; RESIDUE_MAP_IMP_LOCAL_RING];
    ALL_TAC] THEN
  MLRK_CTX_TAC
   ["O"; "cusp_form_bfam0 O"; "N"; "q"; "sp";
    "A:(int^2^2->R)->(int^2^2->R)"; mlrln_s_top "N"; mlrln_s_top "(N * q)";
    mlrln_s_par "N"; mlrln_s_par "(N * q)"]
   (fun tms -> MLRLN_USE_TAC []
     (REWRITE_RULE[] (ISPECL tms MLRLN_UP_DOWN_ADJOINT))) THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["upp",0; "dnp",1; "adj",2]) THEN
  MLRK_CTX_TAC ["O"; "cusp_form_bfam0 O"; "N"; "sp"; "es i0"] (fun tms ->
    MLRK_USE ["blk"; "n0"; "esin"] (fun ths ->
      let th = MATCH_MP
        (ISPECL tms MLRCOMB_OP_SUBALGEBRA_PARABOLIC_SELF_ADJOINT)
        (end_itlist CONJ ths) in
      LABEL_TAC "esp" (CONJUNCT1 th) THEN
      LABEL_TAC "essa" (CONJUNCT2 th)));;

(* The transport: Mo, Mo' and the two corners as modules over O (moO, moO',  *)
(* crm, crm'); up and es i0 o down between the corners (upr, dnr); then      *)
(* MLRSQ_ISO_TRANSPORT leaves "?im jm. .." as an antecedent of the goal.     *)

let mlrln_s_mom n th tb et =
  "(" ^ mlrln_s_mo n tb ^ ",(\\c x. " ^ et ^ " (" ^ mlrln_s_ht n th ^
  " c) x))";;
let mlrln_s_crm n es =
  "(subgroup_generated (FST " ^ mlrln_s_h1 n ^ ") " ^ mlrln_s_cor n es ^
  ",SND " ^ mlrln_s_h1 n ^ ")";;
let mlrln_s_up = "(mlrln_up N q (ring_module O) A)"
and mlrln_s_dn = "(mlrln_down N q (ring_module O) A)";;

let MLRLN_MAPS_TRANSPORT_TAC : tactic =
  MLRK_CTX_TAC
   ["module O " ^ mlrln_s_mom "N" "theta" "thetabar" "eT" ^ " /\\ module O " ^
    mlrln_s_mom "(N * q)" "theta'" "thetabar'" "eT'"]
   (fun tms -> SUBGOAL_THEN (hd tms)
     (CONJUNCTS_THEN2 (LABEL_TAC "moO") (LABEL_TAC "moO'"))) THENL
   [REWRITE_TAC[ETA_AX] THEN CONJ_TAC THEN
    MATCH_MP_TAC MODULE_RESTRICT_SCALARS THENL
     [MLRK_CTX_TAC [mlrln_s_th "N" "theta"]
       (fun tms -> EXISTS_TAC (hd tms));
      MLRK_CTX_TAC [mlrln_s_th "(N * q)" "theta'"]
       (fun tms -> EXISTS_TAC (hd tms))] THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MLRK_CTX_TAC
   ["O"; "FST " ^ mlrln_s_h1 "N"; "SND " ^ mlrln_s_h1 "N";
    mlrln_s_cor "N" "es i0"]
   (fun tms -> MLRLN_USE_TAC []
     (REWRITE_RULE[PAIR] (ISPECL tms MODULE_SUBMODULE))) THEN
  DISCH_THEN(LABEL_TAC "crm") THEN
  MLRK_CTX_TAC
   ["O"; "FST " ^ mlrln_s_h1 "(N * q)"; "SND " ^ mlrln_s_h1 "(N * q)";
    mlrln_s_cor "(N * q)" "es' i0'"]
   (fun tms -> MLRLN_USE_TAC []
     (REWRITE_RULE[PAIR] (ISPECL tms MODULE_SUBMODULE))) THEN
  DISCH_THEN(LABEL_TAC "crm'") THEN
  MLRK_CTX_TAC
   ["module_homomorphism O (" ^ mlrln_s_crm "N" "es i0" ^ "," ^
    mlrln_s_crm "(N * q)" "es' i0'" ^ ") " ^ mlrln_s_up;
    "O"; mlrln_s_crm "N" "es i0"; mlrln_s_h1 "(N * q)"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "upr") THENL
     [MATCH_MP_TAC(REWRITE_RULE[FST; SND]
        (ISPECL (tl tms) MODULE_HOMOMORPHISM_INTO_SUBMODULE)) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
        ASM_REWRITE_TAC[];
        USE_THEN "crc" SUBST1_TAC THEN
        MATCH_MP_TAC(SET_RULE
         `(!x:A. x IN s ==> (f:A->B) x IN t) ==> IMAGE f s SUBSET t`) THEN
        USE_THEN "mem" ACCEPT_TAC];
      ALL_TAC]) THEN
  MLRK_CTX_TAC
   ["module_homomorphism O (" ^ mlrln_s_crm "(N * q)" "es' i0'" ^ "," ^
    mlrln_s_crm "N" "es i0" ^ ") (es i0 o " ^ mlrln_s_dn ^ ")";
    "O"; mlrln_s_crm "(N * q)" "es' i0'"; mlrln_s_h1 "N"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "dnr") THENL
     [MATCH_MP_TAC(REWRITE_RULE[FST; SND]
        (ISPECL (tl tms) MODULE_HOMOMORPHISM_INTO_SUBMODULE)) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC (el 3 tms) THEN
        USE_THEN "hm" (fun th -> ASM_SIMP_TAC[th]);
        USE_THEN "crc'" SUBST1_TAC THEN
        MATCH_MP_TAC(SET_RULE
         `(!x:A. x IN s ==> (f:A->B) x IN t) ==> IMAGE f s SUBSET t`) THEN
        X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
        REWRITE_TAC[o_THM] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
        USE_THEN "dnh" (fun th -> USE_THEN "fix'" (fun fx ->
          ASM_SIMP_TAC[el 0 (mlrln_homfacts th); fx]))];
      ALL_TAC]) THEN
  MLRK_CTX_TAC
   ["O"; mlrln_s_mom "N" "theta" "thetabar" "eT";
    mlrln_s_mom "(N * q)" "theta'" "thetabar'" "eT'";
    mlrln_s_crm "N" "es i0"; mlrln_s_crm "(N * q)" "es' i0'"; "e"; "e'";
    mlrln_s_up; "es i0 o " ^ mlrln_s_dn]
   (fun tms -> MLRLN_USE_TAC []
     (REWRITE_RULE[FST; o_THM] (ISPECL tms MLRSQ_ISO_TRANSPORT)));;

(* The clauses, from e' (io x) = up (e x) (eq1) and e (jo y) =               *)
(* es i0 (down (e' y)) (eq2). Clause 3: jo is adjoint to io.                 *)

let MLRLN_C3_TAC : tactic =
  MAP_EVERY MLRK_X_GEN_TAC ["y"; "x"] THEN STRIP_TAC THEN
  MLRK_USE ["bt1"; "bt1'"; "eq1"; "eq2"; "ioc"; "joc"]
   (fun ths -> MLRK_SAFE_SIMP_TAC ths) THEN
  MLRK_CTX_TAC
   ["e x IN " ^ mlrln_s_par "N" ^ " /\\ e' y IN " ^ mlrln_s_par "(N * q)" ^
    " /\\ e x IN " ^ mlrln_s_cor "N" "es i0" ^ " /\\ " ^ mlrln_s_dn ^
    " (e' y) IN " ^ mlrln_s_par "N"]
   (fun tms -> SUBGOAL_THEN (hd tms) STRIP_ASSUME_TAC) THENL
   [MLRK_USE ["e0in"; "e0in'"; "dnp"; "cpar"; "cpar'"] (fun ths ->
      MLRK_SAFE_SIMP_TAC
       (el 0 ths :: el 1 ths :: el 2 ths ::
        map (REWRITE_RULE[SUBSET]) [el 3 ths; el 4 ths]));
    ALL_TAC] THEN
  MLRK_USE ["essa"; "fix"; "adj"] (fun ths -> MLRK_SAFE_SIMP_TAC ths);;

(* Clause 4: io commutes with the T_l, l outside sp.                         *)

let MLRLN_C4_TAC : tactic =
  X_GEN_TAC `l:num` THEN MLRK_X_GEN_TAC "x" THEN
  DISCH_THEN(MLHK_LABELS ["lp"; "lsp"; "xin"]) THEN
  SUBGOAL_THEN
   `~(l:num = q) /\ ~(l divides N) /\ ~(l divides N * q) /\
    INL l IN cohcarrier_gens N sp`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MLRCOMB_GENS_CASES; injectivity "sum"; distinctness "sum";
                UNWIND_THM1] THEN
    MLRK_USE ["primes"; "primes'"; "qsp"; "lp"; "lsp"] (fun ths ->
      MP_TAC(end_itlist CONJ ths)) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MLRK_CTX_TAC
   [mlrln_s_pj "N" "theta" ^ " (heckerest N (hecke l 2)) IN ring_carrier " ^
    mlrln_s_th "N" "theta" ^ " /\\ " ^ mlrln_s_pj "(N * q)" "theta'" ^
    " (heckerest (N * q) (hecke l 2)) IN ring_carrier " ^
    mlrln_s_th "(N * q)" "theta'"]
   (fun tms -> SUBGOAL_THEN (hd tms) STRIP_ASSUME_TAC) THENL
   [CONJ_TAC THENL
     [USE_THEN "homPJ" (fun th -> MATCH_MP_TAC(MATCH_MP MLRLN_HOM_IN th));
      USE_THEN "homPJ'" (fun th -> MATCH_MP_TAC(MATCH_MP MLRLN_HOM_IN th))]
    THEN MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MLRK_CTX_TAC
   ["e x IN group_carrier (FST " ^ mlrln_s_h1 "N" ^
    ") /\\ (A:(int^2^2->R)->(int^2^2->R)) (e x) IN group_carrier (FST " ^
    mlrln_s_h1 "N" ^ ")"]
   (fun tms -> SUBGOAL_THEN (hd tms) STRIP_ASSUME_TAC) THENL
   [MLRK_USE ["e0in"; "fix"; "Ah"; "xin"] (fun ths ->
      MESON_TAC(el 0 (mlrln_homfacts (el 2 ths)) ::
                [el 0 ths; el 1 ths; el 3 ths]));
    ALL_TAC] THEN
  MLRK_CTX_TAC
   [mlrln_s_tn "N" "l" ^ " (A (e x)) = A (" ^ mlrln_s_tn "N" "l" ^
    " (e x))";
    mlrln_s_tb "N";
    "RESTRICTION (group_carrier (FST " ^ mlrln_s_h1 "N" ^
    ")) (cohcarrier_op_family N " ^ mlrln_s_top "N" ^
    " (ring_module O) (INL l))";
    "A:(int^2^2->R)->(int^2^2->R)"]
   (fun tms -> SUBGOAL_THEN (hd tms) ASSUME_TAC THENL
     [MP_TAC(ISPECL (tl tms) RING_MUL_SYM) THEN
      MLRK_USE ["gnt"; "Ain"] (fun ths -> MLRK_SAFE_SIMP_TAC ths) THEN
      DISCH_THEN(MP_TAC o C AP_THM `(e:mlrln_xt->int^2^2->R) x`) THEN
      MLRK_USE ["ml"] (fun ths ->
        MLRK_SAFE_SIMP_TAC(RESTRICTION :: COHCARRIER_OP_FAMILY :: ths));
      ALL_TAC]) THEN
  USE_THEN "e0inj'" MATCH_MP_TAC THEN
  MLRK_USE ["eq1"; "etl"; "etl'"; "ioc"; "modT"; "modT'"] (fun ths ->
    MLRK_SAFE_SIMP_TAC
     (MATCH_MP MODULE_SMUL (el 4 ths) :: MATCH_MP MODULE_SMUL (el 5 ths) ::
      [el 0 ths; el 1 ths; el 2 ths; el 3 ths])) THEN
  CONV_TAC SYM_CONV THEN USE_THEN "uptl" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[];;

(* Clause 5: jo o io = eT dl. The key: e (eT dl x) = down (up (e x)), by     *)
(* MLRLN_DL_MODULE in Mo carried along e, and down o up on H^1 (dnup).       *)

let MLRLN_C5_TAC : tactic =
  let hq = mlrln_s_ht "N" "theta" ^ " (ring_of_num O (q + 1))"
  and mo = "group_carrier " ^ mlrln_s_mo "N" "thetabar" in
  MLRK_X_GEN_TAC "x" THEN DISCH_TAC THEN
  MLRK_CTX_TAC
   ["e (eT " ^ mlrln_s_dl ^ " x) = " ^ mlrln_s_dn ^ " (" ^ mlrln_s_up ^
    " (e x))"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "key")) THENL
   [USE_THEN "dnup" (fun th -> MLRK_USE ["e0in"; "fix"] (fun ths ->
      MLRK_SAFE_SIMP_TAC(th :: ths))) THEN
    MLRK_CTX_TAC
     [mlrln_s_th "N" "theta"; mlrln_s_mo "N" "thetabar"; "eT"; "a"; "tq";
      "ring_of_num " ^ mlrln_s_th "N" "theta" ^ " (q + 1)"; "x"]
     (fun tms -> MP_TAC(ISPECL tms MLRLN_DL_MODULE)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "hTn" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MLRK_CTX_TAC
     ["eT a x IN " ^ mo ^ " /\\ eT tq x IN " ^ mo ^
      " /\\ eT (" ^ hq ^ ") x IN " ^ mo ^
      " /\\ eT tq (eT a x) IN " ^ mo ^
      " /\\ eT a (eT tq (eT a x)) IN " ^ mo ^
      " /\\ eT a (eT (" ^ hq ^ ") x) IN " ^ mo ^
      " /\\ eT (" ^ hq ^ ") (eT a x) IN " ^ mo]
     (fun tms -> SUBGOAL_THEN (hd tms) STRIP_ASSUME_TAC) THENL
     [MLRK_USE ["modT"; "homHT"] (fun ths ->
        let sm = MATCH_MP MODULE_SMUL (el 0 ths)
        and hi = MATCH_MP MLRLN_HOM_IN (el 1 ths) in
        REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC sm THEN CONJ_TAC) THEN
        TRY(MATCH_MP_TAC hi) THEN ASM_REWRITE_TAC[RING_OF_NUM]);
      ALL_TAC] THEN
    MLRK_USE ["homHT"; "e0div"; "tqe"; "Ae"; "e0lin"] (fun ths ->
      MLRK_SAFE_SIMP_TAC
       ([MATCH_MP MLRLN_HOM_IN (el 0 ths); RING_OF_NUM; GROUP_DIV] @
        tl ths));
    ALL_TAC] THEN
  MLRK_CTX_TAC ["eT " ^ mlrln_s_dl ^ " x IN group_carrier " ^
                mlrln_s_mo "N" "thetabar"]
   (fun tms -> SUBGOAL_THEN (hd tms) ASSUME_TAC) THENL
   [USE_THEN "modT" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
    MLRLN_RING_CARRIER_TAC;
    ALL_TAC] THEN
  USE_THEN "e0inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MLRK_USE ["ioc"; "joc"] (fun ths -> MLRK_SAFE_SIMP_TAC ths);
    ALL_TAC] THEN
  USE_THEN "key" SUBST1_TAC THEN
  MLRK_USE ["eq2"; "eq1"; "ioc"] (fun ths -> MLRK_SAFE_SIMP_TAC ths) THEN
  USE_THEN "key" (SUBST1_TAC o SYM) THEN
  USE_THEN "fix" (fun fx -> MATCH_MP_TAC(MATCH_MP (MESON[]
   `(!v:A. v IN s ==> P v /\ f v = v) ==> !z. z IN s ==> f z = z`) fx)) THEN
  USE_THEN "e0in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];;

(* Clause 6: io is saturated at a generator of the maximal ideal of O.       *)

let MLRLN_C6_TAC : tactic =
  X_GEN_TAC `w:R` THEN MAP_EVERY MLRK_X_GEN_TAC ["x"; "y"] THEN
  STRIP_TAC THEN
  USE_THEN "sat" (MP_TAC o SPECL
   [`w:R`; `(e:mlrln_xt->int^2^2->R) x`; `(e':mlrln_xt->int^2^2->R) y`]) THEN
  ANTS_TAC THENL
   [MLRK_USE ["e0in"; "e0in'"; "fix'"; "eq1"; "e0lin'"] (fun ths ->
      MLRK_SAFE_SIMP_TAC
       [el 0 ths; el 1 ths; el 2 ths; GSYM(el 3 ths); el 4 ths]);
    DISCH_THEN(X_CHOOSE_THEN `v1:int^2^2->R` STRIP_ASSUME_TAC)] THEN
  USE_THEN "e0sur" (fun th -> FIRST_X_ASSUM(MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "x1" STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x1:mlrln_xt` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "e0inj" MATCH_MP_TAC THEN
  MLRK_USE ["e0lin"; "modT"; "homHT"] (fun ths ->
    MLRK_SAFE_SIMP_TAC
     [el 0 ths; MATCH_MP MODULE_SMUL (el 1 ths);
      MATCH_MP MLRLN_HOM_IN (el 2 ths)]);;

(* Clause 7: io is injective.                                                *)

let MLRLN_C7_TAC : tactic =
  MLRK_X_GEN_TAC "x" THEN STRIP_TAC THEN
  USE_THEN "e0inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[GROUP_ID] THEN
  USE_THEN "e0id" SUBST1_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
  MLRK_USE ["e0in"; "eq1"; "e0id'"] (fun ths ->
    MLRK_SAFE_SIMP_TAC[el 0 ths; GSYM(el 1 ths); el 2 ths]);;

(* The statement with the operator A of a and the two equations that say    *)
(* what the maps are: e' o io = up o e and e o jo = es i0 o down o e'.       *)

let mlrln_maps_up_tm =
  let ctx = mlrln_maps_vs @ [mlrln_io; mlrln_jo; mlrln_Av] in
  let p s = mlrk_parse_ctx ctx s in
  let av = "(A:(int^2^2->R)->(int^2^2->R))" in
  let mo = "group_carrier " ^ mlrln_s_mo "N" "thetabar"
  and mo' = "group_carrier " ^ mlrln_s_mo "(N * q)" "thetabar'" in
  let acl =
   [p (av ^ " IN ring_carrier " ^ mlrln_s_tb "N");
    p ("!x. x IN " ^ mo ^ " ==> e (eT a x) = " ^ av ^ " (e x)");
    p ("pik (ring_mul " ^ mlrln_s_tb "N" ^ " (es i0) " ^ av ^ ") = " ^
       mlrln_s_pt "N" "theta" ^ " a")]
  and eqs =
   [p ("!x. x IN " ^ mo ^ " ==> e' (io x) = " ^ mlrln_s_up ^ " (e x)");
    p ("!y. y IN " ^ mo' ^ " ==> e (jo y) = es i0 (" ^ mlrln_s_dn ^
       " (e' y))")] in
  list_mk_forall(mlrln_maps_vs,mk_imp(list_mk_conj
    (mlrln_ant0 @ mlrln_link @ mlrln_corner @ mlrln_corner' @
     mlrln_maps_extra),
    list_mk_exists([mlrln_Av; mlrln_io; mlrln_jo],
      list_mk_conj(acl @ mlrln_maps_cls @ eqs))));;

let MLRLN_RUNG_MAPS_UP = prove
 (mlrln_maps_up_tm,
  MLRLN_MAPS_SETUP_TAC THEN
  EXISTS_TAC `A:(int^2^2->R)->(int^2^2->R)` THEN
  USE_THEN "Ain" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "Ae" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "Ares" (fun th -> REWRITE_TAC[th]) THEN
  MLRLN_MAPS_FACTS_TAC THEN MLRLN_MAPS_TRANSPORT_TAC THEN
  MATCH_MP_TAC MONO_EXISTS THEN MLRK_X_GEN_TAC "io" THEN
  MATCH_MP_TAC MONO_EXISTS THEN MLRK_X_GEN_TAC "jo" THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let fi = map (REWRITE_RULE[FST; SND]) (mlrln_homfacts (el 0 cs))
    and fj = map (REWRITE_RULE[FST; SND]) (mlrln_homfacts (el 1 cs)) in
    LABEL_TAC "ioh" (el 0 cs) THEN LABEL_TAC "joh" (el 1 cs) THEN
    LABEL_TAC "eq1" (el 2 cs) THEN LABEL_TAC "eq2" (el 3 cs) THEN
    LABEL_TAC "ioc" (el 0 fi) THEN LABEL_TAC "joc" (el 0 fj)) THEN
  USE_THEN "ioh" (fun a -> USE_THEN "joh" (fun b -> REWRITE_TAC[a; b])) THEN
  REPEAT CONJ_TAC THENL
   [MLRLN_C3_TAC; MLRLN_C4_TAC; MLRLN_C5_TAC; MLRLN_C6_TAC; MLRLN_C7_TAC;
    USE_THEN "eq1" ACCEPT_TAC; USE_THEN "eq2" ACCEPT_TAC]);;

let MLRLN_RUNG_MAPS = prove
 (mlrln_maps_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP MLRLN_RUNG_MAPS_UP) THEN
  DISCH_THEN(X_CHOOSE_THEN `A:(int^2^2->R)->(int^2^2->R)` MP_TAC) THEN
  MATCH_MP_TAC MONO_EXISTS THEN MLRK_X_GEN_TAC "io" THEN
  MATCH_MP_TAC MONO_EXISTS THEN MLRK_X_GEN_TAC "jo" THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

remove_type_abbrev "mlrln_xt";;
remove_type_abbrev "mlrln_th";;

the_interface := ml_aut_rungln_saved_interface;;
type_invention_error := ml_aut_rungln_saved_tie;;
