(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the Weil     *)
(* representation of a quadratic algebra over a nonarchimedean local field,  *)
(* part 5: the special vectors (the indicator of the integers at an          *)
(* unramified place, the vectors chi^-1 on the units with their level) and   *)
(* the Hecke identities at split and inert places.                           *)
(*                                                                           *)
(* Setting and notation as in FLT/weildatum.ml: D = (k,l,h,nv,p0,psi,        *)
(* mu), weil_datum D n top (n the level of psi), weil_selfdual D; N the norm *)
(* of l over k; O_l = weil_ball D 0 the integers of l, IND0 its indicator;   *)
(* UNR the hypothesis weil_dual D O_l = O_l; n(b), d(a), w, r(g), L(t),      *)
(* rho(g,t) the operators weil_n, weil_d, weil_w, weil_rep, weil_torus,      *)
(* weil_pair; eta = weil_eta D; rs a set of representatives of the integers  *)
(* of k modulo p0 (finite, integral, every integral x has exactly one b in   *)
(* rs with nv(x - b) < 1); q = 1 / nv p0.                                    *)
(*                                                                           *)
(* The statements:                                                           *)
(*  WEIL_PAIR_UNRAMIFIED  level 0 and UNR: rho(g,t) IND0 = IND0 for g in     *)
(*     GL2(k) with integral entries and t in O_l with nv(N t) = 1 and        *)
(*     det g = N t.                                                          *)
(*  WEIL_UNIT_VECTOR  n >= 0, U the set of the x in O_l with nv(N x) = 1,    *)
(*     chi a nowhere zero multiplicative function on U that is 1 on the x    *)
(*     in U with x - 1 in weil_ball D c (c >= 1), PHC = 1 / chi on U and 0   *)
(*     elsewhere: PHC is in S(l); n(b) PHC = PHC for integral b; d(a) PHC =  *)
(*     eta(a) / chi(h a) * PHC for a with nv a = 1; chi(t) L(t) PHC = PHC    *)
(*     for t in U; and for some m, chi(t) rho(g,t) PHC = PHC for g in GL2(k) *)
(*     with integral entries, nv(g21) and nv(g22 - 1) at most nv p0 ^ m, t   *)
(*     in U, det g = N t.                                                    *)
(*  WEIL_HECKE_SPLIT  level 0, UNR, e an idempotent of l other than 0, 1,    *)
(*     H1 = p0 e + (1 - e), H2 = e + p0 (1 - e), PH1 (PH2) the indicator of  *)
(*     the x in O_l with nv(N(x e + (1 - e))) = 1 (< 1): eta(p0) = 1, N H1   *)
(*     = N H2 = p0, H1 and H2 are units, IND0, PH1, PH2 are in S(l), and     *)
(*       sum over b in rs of rho([p0 b; 0 1],H1) IND0                        *)
(*         = sqrt q * (IND0 + rho(1,H1 / H2) PH1),                           *)
(*       rho([1 0; 0 p0],H2) IND0 = sqrt q * PH2,   PH1 + PH2 = IND0.        *)
(*  WEIL_HECKE_INERT  level 0, UNR, N x = 0 only for x = 0: eta(p0) = -1 and *)
(*     IND0 + sum over b in rs of rho([p0 b; 0 1 / p0],1) IND0 = 0.          *)
(* The identities are equalities of functions on the whole type of l.        *)
(*                                                                           *)
(* Further theorems:                                                         *)
(*  WVEC_REP_IND0  level 0 and UNR: r(g) IND0 = IND0 for g in SL2(k) with    *)
(*     integral entries.                                                     *)
(*  WVEC_REP_UNIT_CORNER  (Iwahori factorization) for f in S(l) and g = [a   *)
(*     b; c d] in SL2(k) with a not 0: if n(b / a) f = f, d(a) f = f and     *)
(*     n(- c / a) w f = w f, then r(g) f = f.                                *)
(*  WVEC_REP_LEVEL  f in S(l) fixed by the n(b), b integral, and by the g    *)
(*     in SL2 congruent to 1 modulo p0^m is fixed by the [a b; c d] in SL2   *)
(*     with b integral and (c,d) congruent to (0,1) modulo p0^(m+1).         *)
(*  WVEC_PAIR_REDUCE  for t in O_l with nv(N t) = 1 and det g = N t:         *)
(*     rho(g,t) f = L(t) r(g1) f with g1 in SL2, the first row of g times a  *)
(*     unit u of k.                                                          *)
(*  WVEC_HECKE_SPLIT_1, WVEC_HECKE_SPLIT_2, WVEC_SPLIT_PARTS,                *)
(*  WVEC_SPLIT_SCHWARTZ  the three identities and the membership in S(l) of  *)
(*     the split case without UNR (the last three at every level).           *)
(*  WVEC_PSI_SUM  level 0, nv y <= q: the sum over b in rs of psi(b y) is q  *)
(*     if nv y <= 1 and 0 otherwise; WVEC_DATUM_CARD: rs has q elements.     *)
(*  General lemmas (first section): WVEC_CHARACTER_SUM_REPS (the sum of a    *)
(*     character of O / p over representatives), WVEC_CARD_RESIDUE_REPS (the *)
(*     number of residue classes from a Haar measure scaled by nv),          *)
(*     WVEC_SL2_INTEGRAL_CASES (in SL2 of the integers the lower left entry  *)
(*     is a unit or the diagonal entries are), WVEC_SPLIT_ALGEBRA (the       *)
(*     coordinates for an idempotent).                                       *)
(*                                                                           *)
(* Route. (a) rho(g,t) = L(t) r(g1) with g1 in SL2 of the integers           *)
(* (WVEC_PAIR_REDUCE). The n(b), b integral, the d(a), a a unit (eta(a) = 1  *)
(* by WEIL_UNRAMIFIED_CONSTANTS), w (WEIL_COSET_TRANSFORM at the coset O_l,  *)
(* with gamma = 1, mu(O_l) = 1 and UNR) and the L(t) fix IND0. For g1 = [a   *)
(* b; c d]: if c is a unit, r(g1) = n(a / c) d(- 1 / c) w n(d / c) by the    *)
(* definition of weil_rep; otherwise a is a unit and WVEC_REP_UNIT_CORNER    *)
(* applies: r(w0 g1) = w r(g1) for w0 = [0 1; -1 0] (WEIL_REP_MUL), r(w0 g1) *)
(* f = n(- c / a) d(1 / a) w n(b / a) f by the definition, which is w f by   *)
(* the hypotheses and w d(a) = d(1 / a) w (WEIL_RELATIONS), and w is         *)
(* injective on S(l) (WEIL_FOURIER_INVERSION, WEIL_GAMMA_ETA). (d) rho(g,1)  *)
(* = r(g) (WEIL_PAIR_MUL) and r([p0 b; 0 1 / p0]) = n(p0 b) d(p0) by the     *)
(* definition; d(p0) IND0 is eta(p0) nv(p0) times the indicator of           *)
(* weil_ball D (-1); the sum over b of psi(b p0 N x) is q if nv(p0 N x) <= 1 *)
(* and 0 otherwise (WVEC_PSI_SUM: the character sum, the number q of residue *)
(* classes from the Haar measure of k in weil_datum, the level 0); and x in  *)
(* weil_ball D (-1) with nv(p0 N x) <= 1 is in O_l by the last clause of     *)
(* WEIL_UNRAMIFIED_CONSTANTS at p0 x. (c) In the coordinates x = h x1 e +    *)
(* h x2 (1 - e) of WEIL_SPLIT_COORDINATES the norm is x1 x2, the integers    *)
(* are nv x1, nv x2 <= 1, products are coordinatewise (WVEC_SPLIT_ALGEBRA),  *)
(* H1 = (p0,1), H2 = (1,p0), and both sides of the identities are explicit   *)
(* (rho([p0 b; 0 1],H1) = L(H1) n(b / p0), rho([1 0; 0 p0],H2) = L(H2)       *)
(* d(1 / p0), rho(1,H1 / H2) = L(H1 / H2), by WEIL_REP_MUL); the supports    *)
(* are compared in WVEC_SPLIT_REAL. PH2 is in S(l) by the second identity    *)
(* (WEIL_PAIR_MUL, WEIL_PAIR_LINEAR) and PH1 = IND0 - PH2 (WEIL_SCHWARTZ_    *)
(* OPERATORS). UNR is not used. (b) U is a group (WVEC_UNITS); for x in U    *)
(* and y in weil_ball D c, x + y is in U and (x + y) / x is congruent to 1   *)
(* (WVEC_UNIT_TRANSLATE: N(x + y) = N x + N y + B(x,y)), so PHC is periodic  *)
(* and in S(l); n(b), d(a), L(t) by the definitions. The level is m0 + 1     *)
(* with m0 the exponent of WEIL_REP_SMOOTH for PHC (WVEC_REP_LEVEL).         *)
(*                                                                           *)
(* The main theorems of FLT/weillattice.ml, weilfourier.ml,                  *)
(* weilconst.ml and weilrep.ml are used, and four lemmas:                    *)
(* WLAT_BALL_IN_CARRIER of weillattice.ml and                                *)
(* WREP_MAT2_MUL_WEYL, WREP_SCHWARTZ_ZERO, WREP_NORM_1 of weilrep.ml.        *)
(*                                                                           *)
(* Loading: the five needs lines below in this order; the file sets its      *)
(* numeral priorities and restores the interface at its end.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let weilvectors_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/weildatum.ml";;
type_invention_error := false;;
needs "FLT/weillattice.ml";;
type_invention_error := false;;
needs "FLT/weilfourier.ml";;
type_invention_error := false;;
needs "FLT/weilconst.ml";;
type_invention_error := false;;
needs "FLT/weilrep.ml";;
type_invention_error := weilvectors_saved_tie;;

let weilvectors_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

let wvec_clause i th dat = el i (CONJUNCTS (MATCH_MP th dat));;

let wvec_inst lev th = INST [lev,`n:int`] (SPEC_ALL th);;

(* ------------------------------------------------------------------------- *)
(* A ring identity (possibly under equational hypotheses written in the      *)
(* goal) by RING_RULE; the carrier conditions of its atoms from the          *)
(* assumptions and the closure theorems. Unlike RING_TAC it does not pull    *)
(* the equations of the assumption list into the goal.                       *)
(* ------------------------------------------------------------------------- *)

let wvec_ring_tac ths =
  W(fun (asl,w) ->
        let th = RING_RULE w in
        (MATCH_ACCEPT_TAC th ORELSE
         ((fun g -> MATCH_MP_TAC th g) THEN
          ASM_SIMP_TAC(ths @ [RING_INV; RING_NEG; RING_MUL; RING_ADD;
                              RING_SUB; RING_DIV; RING_0; RING_1]))));;

let WVEC_RING_TAC = wvec_ring_tac [];;

(* ------------------------------------------------------------------------- *)
(* Terms that the tactics below instantiate with: the components of the      *)
(* datum and the indicator of the integers.                                  *)
(* ------------------------------------------------------------------------- *)

let wvec_d_tms =
 [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
  `psi:A->complex`; `mu:B measure_space`];;

let wvec_ind_tm =
 `\x:B. if x IN weil_ball (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu) (&0)
        then Cx(&1) else Cx(&0)`;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A square root (from REAL_SQRT_DIV of Multivariate/misc.ml); division by   *)
(* a positive number.                                                        *)
(* ------------------------------------------------------------------------- *)

let WVEC_SQRT_INV = prove
 (`!q:real. &0 < q ==> sqrt q * inv q = sqrt(inv q)`,
  SIMP_TAC[SQRT_INV; GSYM real_div; REAL_SQRT_DIV; REAL_LT_IMP_LE]);;

let WVEC_REAL_INV_LE = prove
 (`!(q:real) a.
        &0 < q
        ==> (a * inv q <= &1 <=> a <= q) /\ (inv q * a <= &1 <=> a <= q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_ARITH `inv q * a = a * inv q`] THEN
  ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ; REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* A discrete absolute value (the values are the powers of |p0| < 1):        *)
(* below 1 means at most |p0|, above 1 means at least 1 / |p0| (from         *)
(* ABSOLUTE_VALUE_DISCRETE_STEP of ANT/dedekind_absolute.ml).                *)
(* ------------------------------------------------------------------------- *)

let WVEC_ABS_LT_1 = prove
 (`!(k:A ring) (nv:A->real) p0 x.
        absolute_value k nv /\ &0 < nv p0 /\ nv p0 < &1 /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> ?j:int. nv x = nv p0 zpow j) /\
        x IN ring_carrier k /\ nv x < &1
        ==> nv x <= nv p0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `(nv:A->real) p0`; `x:A`;
                 `&0:int`] ABSOLUTE_VALUE_DISCRETE_STEP) THEN
  ASM_REWRITE_TAC[INT_ADD_LID; REAL_ZPOW_0; REAL_ZPOW_1]);;

let WVEC_ABS_GT_1 = prove
 (`!(k:A ring) (nv:A->real) p0 x.
        absolute_value k nv /\ &0 < nv p0 /\ nv p0 < &1 /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> ?j:int. nv x = nv p0 zpow j) /\
        x IN ring_carrier k /\ &1 < nv x
        ==> inv(nv p0) <= nv x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `(nv:A->real) p0`; `x:A`;
                 `-- &1:int`] ABSOLUTE_VALUE_DISCRETE_STEP) THEN
  ASM_REWRITE_TAC[INT_ADD_LINV; REAL_ZPOW_0; REAL_ZPOW_MINUS1] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The sum of a character of the integers O of a field with a                *)
(* nonarchimedean absolute value that is trivial on the ideal p of the x     *)
(* with |x| < 1, over a set of representatives of O / p: the number of       *)
(* representatives if the character is trivial, and zero otherwise.          *)
(* ------------------------------------------------------------------------- *)

let WVEC_CHARACTER_SUM_REPS = prove
 (`!(k:A ring) (nv:A->real) rs (c:A->complex).
        field k /\ nonarchimedean_absolute_value k nv /\ FINITE rs /\
        (!b. b IN rs ==> b IN ring_carrier k /\ nv b <= &1) /\
        (!x. x IN ring_carrier k /\ nv x <= &1
             ==> ?!b. b IN rs /\ nv(ring_sub k x b) < &1) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               nv x <= &1 /\ nv y <= &1
               ==> c(ring_add k x y) = c x * c y) /\
        (!x. x IN ring_carrier k /\ nv x < &1 ==> c x = Cx(&1))
        ==> vsum rs c =
            if !x. x IN ring_carrier k /\ nv x <= &1 ==> c x = Cx(&1)
            then Cx(&(CARD rs)) else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  COND_CASES_TAC THENL
   [TRANS_TAC EQ_TRANS `vsum rs (\b:A. Cx(&1))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[VSUM_CONST; COMPLEX_CMUL; COMPLEX_MUL_RID]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!b:A. b IN rs
          ==> ring_add k b x0 IN ring_carrier k /\
              nv(ring_add k b x0) <= &1`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `b:A`; `x0:A`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(nv:A->real) b <= &1` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(nv:A->real) x0 <= &1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?s:A->A. !b. b IN rs
                 ==> s b IN rs /\
                     nv(ring_sub k (ring_add k b x0) (s b)) < &1`
  (X_CHOOSE_TAC `s:A->A`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_add k b x0:A` o
      check (is_forall o concl) o
      check (free_in `(?!):(A->bool)->bool` o concl)) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  SUBGOAL_THEN `!b:A. b IN rs ==> c(s b:A):complex = c x0 * c b`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(c:A->complex)(ring_add k b x0) =
      c(ring_add k (s b)
                 (ring_sub k (ring_add k b x0) (s b)))`
    MP_TAC THENL
     [AP_TERM_TAC THEN WVEC_RING_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:A->A) b IN rs /\
      nv(ring_sub k (ring_add k b x0) ((s:A->A) b)) < &1`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:A->A) b IN ring_carrier k /\ nv(s b) <= &1 /\
      b IN ring_carrier k /\ (nv:A->real) b <= &1`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub k (ring_add k b x0) ((s:A->A) b) IN ring_carrier k`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_ADD]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; COMPLEX_MUL_RID] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[COMPLEX_MUL_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b b':A. b IN rs /\ b' IN rs /\ (s:A->A) b = s b' ==> b = b'`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`b1:A`; `b2:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `nv(ring_sub k (ring_add k b1 x0) ((s:A->A) b2)) < &1 /\
      nv(ring_sub k (ring_add k b2 x0) ((s:A->A) b2)) < &1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(b1:A) IN ring_carrier k /\ b2 IN ring_carrier k /\
      (s:A->A) b2 IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `nv(ring_sub k (b1:A) b2) < &1` ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `nv:A->real`;
        `ring_sub k (ring_add k b1 x0) ((s:A->A) b2)`;
        `ring_sub k (ring_add k b2 x0) ((s:A->A) b2)`]
       NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE) THEN
      ASM_SIMP_TAC[RING_SUB; RING_ADD] THEN
      SUBGOAL_THEN
       `ring_sub k (ring_sub k (ring_add k b1 x0) ((s:A->A) b2))
                   (ring_sub k (ring_add k b2 x0) (s b2)) =
        ring_sub k b1 b2`
      SUBST1_TAC THENL
       [WVEC_RING_TAC;
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `b1:A` o
      check (is_forall o concl) o
      check (free_in `(?!):(A->bool)->bool` o concl)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`b1:A`; `b2:A`] o CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SUB_REFL] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP ABSOLUTE_VALUE_0) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (s:A->A) rs = rs` ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
      MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `vsum rs (c:A->complex) = c x0 * vsum rs c` MP_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM th]) THEN
    MP_TAC(ISPECL [`s:A->A`; `c:A->complex`; `rs:A->bool`] VSUM_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[o_THM];
    UNDISCH_TAC `~((c:A->complex) x0 = Cx(&1))` THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The closed balls around 0 of a field with a nonarchimedean absolute       *)
(* value: closed balls of the metric, subgroups, open.                       *)
(* ------------------------------------------------------------------------- *)

let WVEC_BALL_MCBALL = prove
 (`!(k:A ring) (nv:A->real) r.
        field k /\ absolute_value k nv
        ==> {x | x IN ring_carrier k /\ nv x <= r} =
            mcball (absolute_value_metric k nv) (ring_0 k,r)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[EXTENSION; IN_ELIM_THM; IN_MCBALL; ABSOLUTE_VALUE_METRIC_FIELD;
               RING_0] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_SUB_LZERO] THEN
  ASM_MESON_TAC[ABSOLUTE_VALUE_NEG]);;

let WVEC_BALL_SUBGROUP = prove
 (`!(k:A ring) (nv:A->real) r.
        nonarchimedean_absolute_value k nv /\ &0 <= r
        ==> {x | x IN ring_carrier k /\ nv x <= r} subgroup_of
            ring_additive_group k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[RING_0; RING_NEG; RING_ADD] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_0];
    ASM_MESON_TAC[ABSOLUTE_VALUE_NEG];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `x:A`; `y:A`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let WVEC_BALL_OPEN = prove
 (`!(k:A ring) (nv:A->real) r.
        field k /\ nonarchimedean_absolute_value k nv /\ &0 < r
        ==> open_in (mtopology(absolute_value_metric k nv))
                    {x | x IN ring_carrier k /\ nv x <= r}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ASM_SIMP_TAC[WVEC_BALL_MCBALL] THEN
  MATCH_MP_TAC OPEN_IN_NONARCHIMEDEAN_MCBALL_FIELD THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The number of residue classes: a set of representatives of O / p has      *)
(* 1 / |p0| elements, for a field with a discrete nonarchimedean absolute    *)
(* value, compact balls and a Haar measure that multiplication by a          *)
(* scales by |a| (O is the disjoint union of the cosets b + p0 O).           *)
(* ------------------------------------------------------------------------- *)

let WVEC_CARD_RESIDUE_REPS = prove
 (`!(k:A ring) (nv:A->real) p0 mk rs.
        field k /\ nonarchimedean_absolute_value k nv /\
        p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> ?j:int. nv x = nv p0 zpow j) /\
        (!r. compact_in (mtopology(absolute_value_metric k nv))
                        {x | x IN ring_carrier k /\ nv x <= r}) /\
        haar_measure (ring_additive_group k)
                     (mtopology(absolute_value_metric k nv)) mk /\
        (!a s. a IN ring_carrier k /\ ~(a = ring_0 k) /\
               s IN measure_finite mk
               ==> IMAGE (ring_mul k a) s IN measure_finite mk /\
                   measure_value mk (IMAGE (ring_mul k a) s) =
                   nv a * measure_value mk s) /\
        FINITE rs /\
        (!b. b IN rs ==> b IN ring_carrier k /\ nv b <= &1) /\
        (!x. x IN ring_carrier k /\ nv x <= &1
             ==> ?!b. b IN rs /\ nv(ring_sub k x b) < &1)
        ==> &(CARD rs) = inv(nv p0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `~(p0:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_0; REAL_LT_REFL]; ALL_TAC] THEN
  ABBREV_TAC `oo = {x:A | x IN ring_carrier k /\ (nv:A->real) x <= &1}` THEN
  ABBREV_TAC
   `pp = {x:A | x IN ring_carrier k /\ (nv:A->real) x <= nv(p0:A)}` THEN
  SUBGOAL_THEN `(oo:A->bool) IN measure_finite mk` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [haar_measure]) THEN
    REWRITE_TAC[radon_measure] THEN
    DISCH_THEN(MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
    EXPAND_TAC "oo" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(pp:A->bool) IN measure_finite mk /\
    measure_value mk pp = nv(p0:A) * measure_value mk oo`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `pp = IMAGE (ring_mul k (p0:A)) oo` SUBST1_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[]] THEN
    MAP_EVERY EXPAND_TAC ["pp"; "oo"] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
    EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `ring_div k (x:A) p0` THEN
      ASM_SIMP_TAC[RING_DIV; ABSOLUTE_VALUE_DIV; REAL_LE_LDIV_EQ;
                   REAL_MUL_LID] THEN
      REWRITE_TAC[ring_div] THEN
      MP_TAC(ISPECL [`k:A ring`; `p0:A`] FIELD_MUL_RINV) THEN
      ASM_REWRITE_TAC[] THEN WVEC_RING_TAC;
      DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(pp:A->bool) subgroup_of ring_additive_group k /\
    open_in (mtopology(absolute_value_metric k (nv:A->real))) pp /\
    open_in (mtopology(absolute_value_metric k (nv:A->real))) oo`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "pp" THEN MATCH_MP_TAC WVEC_BALL_SUBGROUP THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      EXPAND_TAC "pp" THEN MATCH_MP_TAC WVEC_BALL_OPEN THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "oo" THEN MATCH_MP_TAC WVEC_BALL_OPEN THEN
      ASM_REWRITE_TAC[REAL_LT_01]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b x:A. b IN rs /\ x IN ring_carrier k /\ nv(ring_sub k x b) < &1
            ==> nv x <= &1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier k /\ nv b <= &1`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `ring_sub k x b:A`; `b:A`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    SUBGOAL_THEN `ring_add k (ring_sub k x b) b:A = x` SUBST1_TAC THENL
     [WVEC_RING_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:A. b IN rs
          ==> {x | x IN ring_carrier k /\ nv(ring_sub k x b) < &1} IN
              measure_finite mk /\
              measure_value mk
                {x | x IN ring_carrier k /\ nv(ring_sub k x b) < &1} =
              measure_value mk pp`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{x:A | x IN ring_carrier k /\ nv(ring_sub k x b) < &1} SUBSET oo`
    ASSUME_TAC THENL
     [EXPAND_TAC "oo" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `b:A` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x:A | x IN ring_carrier k /\ nv(ring_sub k x b) < &1} =
      left_coset (ring_additive_group k) b pp`
    SUBST_ALL_TAC THENL
     [REWRITE_TAC[LEFT_COSET_AS_IMAGE; RING_ADDITIVE_GROUP] THEN
      EXPAND_TAC "pp" THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN EQ_TAC THENL
       [STRIP_TAC THEN EXISTS_TAC `ring_sub k x b:A` THEN
        ASM_SIMP_TAC[RING_SUB] THEN CONJ_TAC THENL
         [WVEC_RING_TAC;
          MATCH_MP_TAC WVEC_ABS_LT_1 THEN EXISTS_TAC `k:A ring` THEN
          ASM_SIMP_TAC[RING_SUB]];
        DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
        ASM_SIMP_TAC[RING_ADD] THEN
        SUBGOAL_THEN `ring_sub k (ring_add k b y) b:A = y` SUBST1_TAC THENL
         [WVEC_RING_TAC; ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ring_additive_group (k:A ring)`;
      `mtopology(absolute_value_metric k (nv:A->real))`;
      `mk:A measure_space`; `pp:A->bool`; `b:A`]
     HAAR_MEASURE_LEFT_COSET) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC `oo:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mk:A measure_space`;
    `\b:A. {x | x IN ring_carrier k /\ (nv:A->real)(ring_sub k x b) < &1}`;
    `rs:A->bool`] MEASURE_VALUE_FINITE_DISJOINT_UNIONS) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`b1:A`; `b2:A`] THEN STRIP_TAC THEN
    REWRITE_TAC[SET_RULE
     `DISJOINT (s:A->bool) t <=> !x. x IN s /\ x IN t ==> F`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    UNDISCH_TAC `~(b1:A = b2)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o
      check (is_forall o concl) o
      check (free_in `(?!):(A->bool)->bool` o concl)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `b1:A` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `UNIONS (IMAGE (\b:A. {x | x IN ring_carrier k /\
                             (nv:A->real)(ring_sub k x b) < &1}) rs) = oo`
  SUBST1_TAC THENL
   [EXPAND_TAC "oo" THEN
    REWRITE_TAC[EXTENSION; UNIONS_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o
        check (is_forall o concl) o
        check (free_in `(?!):(A->bool)->bool` o concl)) THEN
      ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `sum rs (\b:A. measure_value mk
                    {x | x IN ring_carrier k /\ nv(ring_sub k x b) < &1}) =
    sum rs (\b:A. nv(p0:A) * measure_value mk (oo:A->bool))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CONST] THEN
  MP_TAC(ISPECL
   [`ring_additive_group (k:A ring)`;
    `mtopology(absolute_value_metric k (nv:A->real))`;
    `mk:A measure_space`; `oo:A->bool`] HAAR_MEASURE_OPEN_POS) THEN
  ASM_REWRITE_TAC[measure_null] THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `ring_0 k:A` THEN
    EXPAND_TAC "oo" THEN REWRITE_TAC[IN_ELIM_THM; RING_0] THEN
    ASM_SMT_TAC[ABSOLUTE_VALUE_0; REAL_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mk:A measure_space`; `oo:A->bool`] MEASURE_VALUE_POS) THEN
  UNDISCH_TAC `&0 < (nv:A->real) p0` THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* SL2 of the integers of a field with a nonarchimedean absolute value:      *)
(* the lower left entry is a unit, or the upper left and lower right         *)
(* entries are units and the lower left entry is not; three identities of    *)
(* fractions in a field.                                                     *)
(* ------------------------------------------------------------------------- *)

let WVEC_SL_1 = prove
 (`!k:A ring.
        (ring_matrix_1 k:A^2^2) IN group_carrier(special_linear_group k)`,
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_1]);;

let WVEC_SL2_INTEGRAL_CASES = prove
 (`!(k:A ring) (nv:A->real) a b c d.
        field k /\ nonarchimedean_absolute_value k nv /\
        ring_mat2 a b c d IN group_carrier(special_linear_group k) /\
        nv a <= &1 /\ nv b <= &1 /\ nv c <= &1 /\ nv d <= &1
        ==> nv c = &1 \/ nv a = &1 /\ nv d = &1 /\ nv c < &1`,
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ASM_CASES_TAC `(nv:A->real) c = &1` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(nv:A->real) c < &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(nv:A->real)(ring_1 k) = &1` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(nv:A->real)(ring_mul k b c) < &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&1 * (nv:A->real) c` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_MESON_TAC[ABSOLUTE_VALUE_POS];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(nv:A->real) a * nv d = &1` MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `ring_1 k:A`;
                   `ring_mul k b c:A`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL] THEN
    SUBGOAL_THEN
     `ring_add k (ring_1 k) (ring_mul k b c):A = ring_mul k a d`
    SUBST1_TAC THENL
     [UNDISCH_TAC
       `ring_sub k (ring_mul k a d) (ring_mul k b c):A = ring_1 k` THEN
      WVEC_RING_TAC;
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (nv:A->real) a /\ &0 <= nv d` MP_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_POS]; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC [`(nv:A->real) a <= &1`; `(nv:A->real) d <= &1`] THEN
  MAP_EVERY SPEC_TAC
   [`(nv:A->real) d`,`y:real`; `(nv:A->real) a`,`x:real`] THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `x * y <= x * &1 /\ x * y <= &1 * y` MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL; MATCH_MP_TAC REAL_LE_RMUL] THEN
    ASM_REWRITE_TAC[];
    ASM_REAL_ARITH_TAC]);;

let WVEC_FIELD_FRACTIONS = prove
 (`!(k:A ring) a b c.
        field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ ~(a = ring_0 k)
        ==> ring_div k c (ring_neg k a) = ring_neg k (ring_div k c a) /\
            ring_neg k (ring_inv k (ring_neg k a)) = ring_inv k a /\
            ring_div k (ring_neg k b) (ring_neg k a) = ring_div k b a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv k (ring_neg k a):A = ring_neg k (ring_inv k a)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_LINV_UNIQUE THEN ASM_SIMP_TAC[RING_NEG; RING_INV] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`] FIELD_MUL_LINV) THEN
    ASM_REWRITE_TAC[] THEN WVEC_RING_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_div; RING_NEG_NEG; RING_INV; RING_MUL_RNEG;
               RING_MUL_LNEG; RING_NEG; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* A ring l with a homomorphism h from k and an idempotent e: the            *)
(* elements h x1 e + h x2 (1 - e) multiply coordinatewise.                   *)
(* ------------------------------------------------------------------------- *)

let WVEC_SPLIT_ALGEBRA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) e.
        ring_homomorphism (k,l) h /\ e IN ring_carrier l /\
        ring_mul l e e = e
        ==> (!x1 x2. x1 IN ring_carrier k /\ x2 IN ring_carrier k
                     ==> ring_add l (ring_mul l (h x1) e)
                           (ring_mul l (h x2) (ring_sub l (ring_1 l) e))
                         IN ring_carrier l) /\
            (!x1 x2 y1 y2.
                 x1 IN ring_carrier k /\ x2 IN ring_carrier k /\
                 y1 IN ring_carrier k /\ y2 IN ring_carrier k
                 ==> ring_mul l
                       (ring_add l (ring_mul l (h x1) e)
                          (ring_mul l (h x2) (ring_sub l (ring_1 l) e)))
                       (ring_add l (ring_mul l (h y1) e)
                          (ring_mul l (h y2) (ring_sub l (ring_1 l) e))) =
                     ring_add l (ring_mul l (h(ring_mul k x1 y1)) e)
                       (ring_mul l (h(ring_mul k x2 y2))
                                   (ring_sub l (ring_1 l) e))) /\
            (!x1 x2. x1 IN ring_carrier k /\ x2 IN ring_carrier k
                     ==> ring_add l
                           (ring_mul l
                              (ring_add l (ring_mul l (h x1) e)
                                 (ring_mul l (h x2)
                                             (ring_sub l (ring_1 l) e)))
                              e)
                           (ring_sub l (ring_1 l) e) =
                         ring_add l (ring_mul l (h x1) e)
                           (ring_mul l (h(ring_1 k))
                                       (ring_sub l (ring_1 l) e))) /\
            (!a x1 x2.
                 a IN ring_carrier k /\ x1 IN ring_carrier k /\
                 x2 IN ring_carrier k
                 ==> ring_mul l (h a)
                       (ring_add l (ring_mul l (h x1) e)
                          (ring_mul l (h x2) (ring_sub l (ring_1 l) e))) =
                     ring_add l (ring_mul l (h(ring_mul k a x1)) e)
                       (ring_mul l (h(ring_mul k a x2))
                                   (ring_sub l (ring_1 l) e))) /\
            (!a. a IN ring_carrier k
                 ==> ring_add l (ring_mul l (h a) e)
                                (ring_sub l (ring_1 l) e) =
                     ring_add l (ring_mul l (h a) e)
                       (ring_mul l (h(ring_1 k)) (ring_sub l (ring_1 l) e)) /\
                     ring_add l e
                       (ring_mul l (h a) (ring_sub l (ring_1 l) e)) =
                     ring_add l (ring_mul l (h(ring_1 k)) e)
                       (ring_mul l (h a) (ring_sub l (ring_1 l) e))) /\
            ring_add l (ring_mul l (h(ring_1 k)) e)
              (ring_mul l (h(ring_1 k)) (ring_sub l (ring_1 l) e)) =
            ring_1 l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY(DISCH_THEN STRIP_ASSUME_TAC) THEN TRY CONJ_TAC THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_SUB; RING_1] THEN
  UNDISCH_TAC `ring_mul l e e:B = e` THEN WVEC_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The comparison of the supports in the first Hecke identity at a split     *)
(* place, in terms of the absolute values a1, a2 of the coordinates, q =     *)
(* |p0| and the character sum s.                                             *)
(* ------------------------------------------------------------------------- *)

let WVEC_SPLIT_REAL = prove
 (`!(q:real) a1 a2 (s:complex).
        &0 < q /\ q < &1 /\ &0 <= a1 /\ &0 <= a2 /\
        (a1 * q <= &1 /\ a2 <= &1
         ==> s = if a1 * a2 <= &1 then Cx(inv q) else Cx(&0)) /\
        (a1 <= &1 \/ inv q <= a1)
        ==> (if a1 * q <= &1 /\ a2 <= &1 then Cx(sqrt q) * s else Cx(&0)) =
            Cx(sqrt(inv q)) *
            ((if a1 <= &1 /\ a2 <= &1 then Cx(&1) else Cx(&0)) +
             (if (a1 * q <= &1 /\ a2 * inv q <= &1) /\ a1 * q = &1
              then Cx(&1) else Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[WVEC_REAL_INV_LE] THENL
   [SUBGOAL_THEN `a1 * q <= &1 /\ ~(a1 * q = &1)` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `a1 * q <= &1 * q` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_RID] THEN
    ASM_CASES_TAC `a2 <= &1` THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `a1 * a2 <= &1` (fun th -> REWRITE_TAC[th]) THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[GSYM CX_MUL; WVEC_SQRT_INV; REAL_MUL_RID]];
    SUBGOAL_THEN `&1 < inv q` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_INV_1_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(a1 <= &1)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_LID] THEN
    ASM_CASES_TAC `a1 * q <= &1` THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    SUBGOAL_THEN `a1 = inv q` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `y <= x /\ x <= y ==> x = y`) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `a1 * q <= &1` THEN
      ASM_SIMP_TAC[GSYM REAL_LE_RDIV_EQ; real_div; REAL_MUL_LID];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_LE_REFL;
                 WVEC_REAL_INV_LE] THEN
    ASM_CASES_TAC `a2 <= q` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `a2 <= &1` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[GSYM CX_MUL; WVEC_SQRT_INV; REAL_MUL_RID];
      COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO]]]);;

(* ========================================================================= *)
(* The datum: the clauses of weil_datum that the proofs below use; the       *)
(* integers; the number of residue classes; the sum of psi(b y) over the     *)
(* representatives b of O / p at level 0, for |y| <= 1 / |p0|; B(x,0) = 0;   *)
(* the balls are groups.                                                     *)
(* ========================================================================= *)

let WVEC_DATUM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> field k /\ nonarchimedean_absolute_value k nv /\
            absolute_value k nv /\
            p0 IN ring_carrier k /\ ~(p0 = ring_0 k) /\
            &0 < nv p0 /\ nv p0 < &1 /\
            (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                 ==> ?j:int. nv x = nv p0 zpow j) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> psi(ring_add k x y) = psi x * psi y) /\
            (!x. x IN ring_carrier k ==> norm(psi x) = &1) /\
            (!x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow n
                 ==> psi x = Cx(&1)) /\
            ring_homomorphism (k,l) h /\
            psi(ring_0 k) = Cx(&1) /\
            (!j. weil_ball (k,l,h,nv,p0,psi,mu) j SUBSET ring_carrier l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[weil_datum] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  (CONJ_TAC THENL
    [ASM_SMT_TAC[ABSOLUTE_VALUE_0; REAL_LT_REFL]; ALL_TAC] THEN
   CONJ_TAC THENL
    [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[RING_0] THEN
     FIRST_ASSUM(SUBST1_TAC o MATCH_MP ABSOLUTE_VALUE_0) THEN
     MATCH_MP_TAC REAL_ZPOW_LE THEN MATCH_MP_TAC REAL_LE_INV THEN
     ASM_REAL_ARITH_TAC;
     REWRITE_TAC[weil_ball; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]]));;

let WVEC_BALL_0 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu x.
        x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) <=>
        x IN ring_carrier l /\
        nv(algebra_norm (k,l) h x) <= &1 /\
        nv(algebra_trace (k,l) h x) <= &1`,
  REWRITE_TAC[weil_ball; IN_ELIM_THM; INT_MUL_RZERO; REAL_ZPOW_0]);;

let WVEC_DATUM_CARD = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top rs.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        FINITE rs /\
        (!b. b IN rs ==> b IN ring_carrier k /\ nv b <= &1) /\
        (!x. x IN ring_carrier k /\ nv x <= &1
             ==> ?!b. b IN rs /\ nv(ring_sub k x b) < &1)
        ==> &(CARD rs) = inv(nv p0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[weil_datum] THEN STRIP_TAC THEN
  MATCH_MP_TAC WVEC_CARD_RESIDUE_REPS THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `mk:A measure_space`] THEN
  ASM_REWRITE_TAC[]);;

let WVEC_DATUM_NONTRIVIAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> ?x. x IN ring_carrier k /\
                nv x <= inv(nv p0) zpow (n + &1) /\
                ~(psi x = Cx(&1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[weil_datum] THEN STRIP_TAC THEN
  EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]);;

let WVEC_PSI_SUM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu top rs y.
        weil_datum (k,l,h,nv,p0,psi,mu) (&0) top /\
        FINITE rs /\
        (!b. b IN rs ==> b IN ring_carrier k /\ nv b <= &1) /\
        (!x. x IN ring_carrier k /\ nv x <= &1
             ==> ?!b. b IN rs /\ nv(ring_sub k x b) < &1) /\
        y IN ring_carrier k /\ nv y <= inv(nv p0)
        ==> vsum rs (\b. psi(ring_mul k b y)) =
            if nv y <= &1 then Cx(inv(nv p0)) else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP WVEC_DATUM_NONTRIVIAL) THEN
  REWRITE_TAC[INT_ADD_LID; REAL_ZPOW_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[REAL_ZPOW_0]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
    `psi:A->complex`; `mu:B measure_space`; `&0:int`; `top:B topology`;
    `rs:A->bool`] WVEC_DATUM_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `nv:A->real`; `rs:A->bool`;
    `\b:A. (psi:A->complex)(ring_mul k b y)`]
   WVEC_CHARACTER_SUM_REPS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:A`; `x':A`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_ADD_RDISTRIB; RING_MUL];
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
      SUBGOAL_THEN `&1 = nv(p0:A) * inv(nv p0)` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < (nv:A->real) p0` THEN CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      MATCH_MP_TAC ABSOLUTE_VALUE_MUL_BOUND THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC WVEC_ABS_LT_1 THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_MUL_BOUND THEN ASM_REWRITE_TAC[]] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[REAL_NOT_LE; NOT_FORALL_THM; NOT_IMP] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(y:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `&1 < (nv:A->real)(ring_0 k)` THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP ABSOLUTE_VALUE_0) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(nv:A->real) y = inv(nv(p0:A))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `y:A`]
      WVEC_ABS_GT_1) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `ring_div k x0 y:A` THEN
  ASM_SIMP_TAC[RING_DIV; ABSOLUTE_VALUE_DIV] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LT_INV_EQ; REAL_MUL_LID];
    SUBGOAL_THEN `ring_mul k (ring_div k x0 y) y:A = x0`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                 RING_MUL_RID]]);;

let WVEC_POLAR_0 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top x.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\ x IN ring_carrier l
        ==> weil_polar (k,l,h,nv,p0,psi,mu) x (ring_0 l) = ring_0 k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `ring_0 l:B`] o
    wvec_clause 0 WEIL_POLAR_BILINEAR) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`ring_0 k:A`; `x:B`; `x:B`] o
    wvec_clause 2 WEIL_POLAR_BILINEAR) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_MUL_LZERO THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `x:B`] o
    wvec_clause 0 WEIL_POLAR_BILINEAR) THEN
  ASM_SIMP_TAC[]);;

let WVEC_BALL_GROUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top j.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> ring_0 l IN weil_ball (k,l,h,nv,p0,psi,mu) j /\
            (!x. x IN weil_ball (k,l,h,nv,p0,psi,mu) j
                 ==> ring_neg l x IN weil_ball (k,l,h,nv,p0,psi,mu) j) /\
            (!x y. x IN weil_ball (k,l,h,nv,p0,psi,mu) j /\
                   y IN weil_ball (k,l,h,nv,p0,psi,mu) j
                   ==> ring_add l x y IN weil_ball (k,l,h,nv,p0,psi,mu) j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `j:int` o wvec_clause 0 WEIL_BALL_LATTICE) THEN
  REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* w is injective on S(l) (Fourier inversion). The Iwahori factorization:    *)
(* r(g) f = f if the upper left entry a of g is not 0, n(b / a) and d(a)     *)
(* fix f, and n(- c / a) fixes w f (by r(w0 g) = w r(g) and the Bruhat       *)
(* form of w0 g). The pair (g,t) with a unit t of the integers: rho(g,t)     *)
(* = L(t) r(g1) with g1 in SL2, its first row divided by N t.                *)
(* ========================================================================= *)

let WVEC_W_INJECTIVE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f f'.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f' /\
        weil_w (k,l,h,nv,p0,psi,mu) f = weil_w (k,l,h,nv,p0,psi,mu) f'
        ==> f = f'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THENL
   [ALL_TAC;
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
      `psi:A->complex`; `mu:B measure_space`; `f:B->complex`; `x:B`]
     WREP_SCHWARTZ_ZERO) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
      `psi:A->complex`; `mu:B measure_space`; `f':B->complex`; `x:B`]
     WREP_SCHWARTZ_ZERO) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `!f0:B->complex.
        weil_schwartz (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu) f0
        ==> weil_w (k,l,h,nv,p0,psi,mu) (weil_w (k,l,h,nv,p0,psi,mu) f0)
              (ring_neg l x) =
            weil_gamma (k,l,h,nv,p0,psi,mu) pow 2 * f0 x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
      `psi:A->complex`; `mu:B measure_space`; `n:int`; `top:B topology`;
      `f0:B->complex`; `ring_neg l x:B`] WEIL_FOURIER_INVERSION) THEN
    ASM_SIMP_TAC[RING_NEG; RING_NEG_NEG];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `ring_neg l x:B` o
    AP_TERM `weil_w (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu)` o
    check (is_eq o concl)) THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPEC_ALL WEIL_GAMMA_ETA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ASM_CASES_TAC
   `weil_gamma (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu) = Cx(&0)` THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_0; COMPLEX_EQ_MUL_LCANCEL; COMPLEX_POW_EQ_0;
                  REAL_OF_NUM_EQ; ARITH_EQ] THEN
  SIMP_TAC[]);;

let WVEC_REP_UNIT_CORNER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f a b c d.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f /\
        ring_mat2 a b c d IN group_carrier(special_linear_group k) /\
        ~(a = ring_0 k) /\
        weil_n (k,l,h,nv,p0,psi,mu) (ring_div k b a) f = f /\
        weil_d (k,l,h,nv,p0,psi,mu) a f = f /\
        weil_n (k,l,h,nv,p0,psi,mu) (ring_neg k (ring_div k c a))
          (weil_w (k,l,h,nv,p0,psi,mu) f) =
        weil_w (k,l,h,nv,p0,psi,mu) f
        ==> weil_rep (k,l,h,nv,p0,psi,mu) (ring_mat2 a b c d) f = f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_SPECIAL_LINEAR_GROUP_MAT2]) THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_0 k) (ring_1 k) (ring_neg k (ring_1 k)) (ring_0 k:A)
    IN group_carrier(special_linear_group k)`
  ASSUME_TAC THENL
   [SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_NEG] THEN
    WVEC_RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
    `psi:A->complex`; `mu:B measure_space`; `n:int`; `top:B topology`;
    `f:B->complex`; `f:B->complex`;
    `ring_mat2 (ring_0 k) (ring_1 k) (ring_neg k (ring_1 k)) (ring_0 k:A)`;
    `ring_mat2 (a:A) b c d`] WEIL_REP_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 6 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
    `psi:A->complex`; `mu:B measure_space`; `n:int`; `top:B topology`;
    `f:B->complex`; `f:B->complex`;
    `ring_mat2 (a:A) b c d`; `ring_mat2 (a:A) b c d`] WEIL_REP_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
    `psi:A->complex`; `mu:B measure_space`; `n:int`; `top:B topology`;
    `weil_rep (k,l,h,nv,p0,psi,mu) (ring_mat2 (a:A) b c d)
       (f:B->complex)`;
    `f:B->complex`;
    `ring_mat2 (ring_0 k) (ring_1 k) (ring_neg k (ring_1 k)) (ring_0 k:A)`;
    `ring_mat2 (a:A) b c d`] WEIL_REP_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o el 6 o CONJUNCTS) THEN
  MATCH_MP_TAC WVEC_W_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
    `psi:A->complex`; `mu:B measure_space`; `n:int`; `top:B topology`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check
    (free_in `ring_matrix_mul (k:A ring):A^2^2->A^2^2->A^2^2` o concl)) THEN
  ASM_SIMP_TAC[WREP_MAT2_MUL_WEYL] THEN
  REWRITE_TAC[weil_rep; RING_MAT2_COMPONENT] THEN
  ASM_SIMP_TAC[RING_NEG_EQ_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] WVEC_FIELD_FRACTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
    `psi:A->complex`; `mu:B measure_space`; `n:int`; `top:B topology`;
    `f:B->complex`] WEIL_RELATIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `a:A` o el 1 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[]);;

let WVEC_PAIR_REDUCE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top (f:B->complex)
    a b c d t.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        ring_mat2 a b c d IN group_carrier(general_linear_group k) /\
        t IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
        nv(algebra_norm (k,l) h t) = &1 /\
        ring_matrix_det k (ring_mat2 a b c d) = algebra_norm (k,l) h t
        ==> ?u. u IN ring_carrier k /\ nv u = &1 /\
                ring_mat2 (ring_mul k u a) (ring_mul k u b) c d IN
                group_carrier(special_linear_group k) /\
                weil_pair (k,l,h,nv,p0,psi,mu) (ring_mat2 a b c d,t) f =
                weil_torus (k,l,h,nv,p0,psi,mu) t
                  (weil_rep (k,l,h,nv,p0,psi,mu)
                     (ring_mat2 (ring_mul k u a) (ring_mul k u b) c d) f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  ABBREV_TAC `v:A = algebra_norm (k,l) (h:A->B) t` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WLAT_BALL_IN_CARRIER) THEN
  SUBGOAL_THEN `(v:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN
    FIRST_ASSUM(MP_TAC o SPEC `t:B` o wvec_clause 0 WEIL_NORM_TRACE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(v:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(nv:A->real)(ring_0 k) = &1` THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP ABSOLUTE_VALUE_0) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `ring_inv k (v:A)` THEN
  ASM_SIMP_TAC[RING_INV; ABSOLUTE_VALUE_INV; REAL_INV_1] THEN
  REWRITE_TAC[weil_pair; IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL_LZERO;
               RING_MUL_LID; RING_ADD_RZERO; RING_ADD_LZERO; RING_MUL;
               RING_INV] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A`] FIELD_MUL_LINV) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_matrix_det k (ring_mat2 (a:A) b c d) = v` THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN WVEC_RING_TAC);;

(* ========================================================================= *)
(* The indicator of the integers at an unramified place is fixed by the      *)
(* n(b), b integral, the d(a), a a unit, by w and by L(t), t a unit of       *)
(* O_l; hence by SL2 of the integers and by the pairs.                       *)
(* ========================================================================= *)

let WVEC_N_IND0 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu top b.
        weil_datum (k,l,h,nv,p0,psi,mu) (&0) top /\
        b IN ring_carrier k /\ nv b <= &1
        ==> weil_n (k,l,h,nv,p0,psi,mu) b
              (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                   then Cx(&1) else Cx(&0)) =
            (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                 then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  REWRITE_TAC[FUN_EQ_THM; weil_n] THEN X_GEN_TAC `x:B` THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_RID] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [WVEC_BALL_0]) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:B` o wvec_clause 0 WEIL_NORM_TRACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; REAL_ZPOW_0] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC ABSOLUTE_VALUE_MUL_BOUND THEN ASM_REWRITE_TAC[]);;

let WVEC_D_IND0 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu top a.
        weil_datum (k,l,h,nv,p0,psi,mu) (&0) top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        weil_dual (k,l,h,nv,p0,psi,mu)
          (weil_ball (k,l,h,nv,p0,psi,mu) (&0)) =
        weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
        a IN ring_carrier k /\ nv a = &1
        ==> weil_d (k,l,h,nv,p0,psi,mu) a
              (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                   then Cx(&1) else Cx(&0)) =
            (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                 then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  MP_TAC(SPEC_ALL WEIL_UNRAMIFIED_CONSTANTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `a:A` o el 2 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `~(a:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(nv:A->real)(ring_0 k) = &1` THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP ABSOLUTE_VALUE_0) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; weil_d] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`a:A`; `x:B`; `&0:int`; `&0:int`] o
      wvec_clause 6 WEIL_BALL_LATTICE) THEN
    ASM_REWRITE_TAC[REAL_ZPOW_0; INT_ADD_LID] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LID];
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM SET_TAC[]]);;

let WVEC_W_IND0 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu top.
        weil_datum (k,l,h,nv,p0,psi,mu) (&0) top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        weil_dual (k,l,h,nv,p0,psi,mu)
          (weil_ball (k,l,h,nv,p0,psi,mu) (&0)) =
        weil_ball (k,l,h,nv,p0,psi,mu) (&0)
        ==> weil_w (k,l,h,nv,p0,psi,mu)
              (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                   then Cx(&1) else Cx(&0)) =
            (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                 then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  MP_TAC(SPEC_ALL WEIL_UNRAMIFIED_CONSTANTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 1 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `(\x:B. if x IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (&0)
           then Cx(&1) else Cx(&0)) =
    (\x. if x IN ring_carrier l /\
            ring_sub l x (ring_0 l) IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
         then Cx(&1) else Cx(&0))`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
    ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN
    ASM_SIMP_TAC[RING_SUB_RZERO] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
    `psi:A->complex`; `mu:B measure_space`; `&0:int`; `top:B topology`;
    `ring_0 l:B`; `&0:int`] WEIL_COSET_TRANSFORM) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
    `psi:A->complex`; `mu:B measure_space`; `&0:int`; `top:B topology`;
    `x:B`] WVEC_POLAR_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID]);;

let WVEC_TORUS_IND0 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top t.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        t IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
        nv(algebra_norm (k,l) h t) = &1
        ==> weil_torus (k,l,h,nv,p0,psi,mu) t
              (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                   then Cx(&1) else Cx(&0)) =
            (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                 then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  REWRITE_TAC[FUN_EQ_THM; weil_torus] THEN X_GEN_TAC `x:B` THEN
  ASM_REWRITE_TAC[SQRT_1; COMPLEX_MUL_LID] THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM SET_TAC[]] THEN
  FIRST_ASSUM(MP_TAC o SPEC `t:B` o wvec_clause 7 WEIL_BALL_LATTICE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      SPECL [`ring_mul l x t:B`; `ring_inv l t:B`; `&0:int`; `&0:int`] o
      wvec_clause 5 WEIL_BALL_LATTICE) THEN
    ASM_REWRITE_TAC[INT_ADD_LID] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_RINV;
                 RING_MUL_RID] THEN
    SIMP_TAC[];
    FIRST_ASSUM(MP_TAC o
      SPECL [`x:B`; `t:B`; `&0:int`; `&0:int`] o
      wvec_clause 5 WEIL_BALL_LATTICE) THEN
    ASM_REWRITE_TAC[INT_ADD_LID] THEN SIMP_TAC[]]);;

let WVEC_REP_IND0 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu top a b c d.
        weil_datum (k,l,h,nv,p0,psi,mu) (&0) top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        weil_dual (k,l,h,nv,p0,psi,mu)
          (weil_ball (k,l,h,nv,p0,psi,mu) (&0)) =
        weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
        ring_mat2 a b c d IN group_carrier(special_linear_group k) /\
        nv a <= &1 /\ nv b <= &1 /\ nv c <= &1 /\ nv d <= &1
        ==> weil_rep (k,l,h,nv,p0,psi,mu) (ring_mat2 a b c d)
              (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                   then Cx(&1) else Cx(&0)) =
            (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                 then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_SPECIAL_LINEAR_GROUP_MAT2]) THEN
  SUBGOAL_THEN
   `!s:A. s IN ring_carrier k /\ nv s <= &1
          ==> weil_n (k,l,h,nv,p0,psi,mu) s
                (\x:B. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                       then Cx(&1) else Cx(&0)) =
              (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                   then Cx(&1) else Cx(&0))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC WVEC_N_IND0 THEN
    EXISTS_TAC `top:B topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:A. s IN ring_carrier k /\ nv s = &1
          ==> weil_d (k,l,h,nv,p0,psi,mu) s
                (\x:B. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                       then Cx(&1) else Cx(&0)) =
              (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                   then Cx(&1) else Cx(&0))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC WVEC_D_IND0 THEN
    EXISTS_TAC `top:B topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL WVEC_W_IND0) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `a:A`; `b:A`; `c:A`; `d:A`]
    WVEC_SL2_INTEGRAL_CASES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `(nv:A->real)(ring_0 k) = &1` THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP ABSOLUTE_VALUE_0) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[weil_rep; RING_MAT2_COMPONENT] THEN
    SUBGOAL_THEN
     `ring_div k d c IN ring_carrier k /\ nv(ring_div k (d:A) c) <= &1 /\
      ring_neg k (ring_inv k c) IN ring_carrier k /\
      nv(ring_neg k (ring_inv k (c:A))) = &1 /\
      ring_div k a c IN ring_carrier k /\ nv(ring_div k (a:A) c) <= &1`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_DIV; RING_NEG; RING_INV; ABSOLUTE_VALUE_DIV;
                   ABSOLUTE_VALUE_NEG; ABSOLUTE_VALUE_INV; REAL_DIV_1;
                   REAL_INV_1];
      ASM_SIMP_TAC[]];
    SUBGOAL_THEN `~(a:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `(nv:A->real)(ring_0 k) = &1` THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP ABSOLUTE_VALUE_0) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC WVEC_REP_UNIT_CORNER THEN
    MAP_EVERY EXISTS_TAC [`&0:int`; `top:B topology`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[wvec_clause 0 WEIL_SCHWARTZ_INDICATOR th]) THEN
    SUBGOAL_THEN
     `ring_div k b a IN ring_carrier k /\ nv(ring_div k (b:A) a) <= &1 /\
      ring_neg k (ring_div k c a) IN ring_carrier k /\
      nv(ring_neg k (ring_div k (c:A) a)) <= &1`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_DIV; RING_NEG; ABSOLUTE_VALUE_DIV;
                   ABSOLUTE_VALUE_NEG; REAL_DIV_1; REAL_LT_IMP_LE];
      ASM_SIMP_TAC[]]]);;

let WEIL_PAIR_UNRAMIFIED = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu top (g:A^2^2) t.
        weil_datum (k,l,h,nv,p0,psi,mu) (&0) top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        weil_dual (k,l,h,nv,p0,psi,mu)
          (weil_ball (k,l,h,nv,p0,psi,mu) (&0)) =
        weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
        g IN group_carrier(general_linear_group k) /\
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> nv(g$i$j) <= &1) /\
        t IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
        nv(algebra_norm (k,l) h t) = &1 /\
        ring_matrix_det k g = algebra_norm (k,l) h t
        ==> weil_pair (k,l,h,nv,p0,psi,mu) (g,t)
              (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                   then Cx(&1) else Cx(&0)) =
            (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                 then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN
  SUBST1_TAC(ISPEC `g:A^2^2` RING_MAT2_EXPAND) THEN
  REWRITE_TAC[FORALL_1_2_2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY SPEC_TAC
   [`(g:A^2^2)$2$2`,`d:A`; `(g:A^2^2)$2$1`,`c:A`;
    `(g:A^2^2)$1$2`,`b:A`; `(g:A^2^2)$1$1`,`a:A`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  MP_TAC(ISPECL
   (wvec_d_tms @ [`&0:int`; `top:B topology`; wvec_ind_tm;
                  `a:A`; `b:A`; `c:A`; `d:A`; `t:B`])
   WVEC_PAIR_REDUCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `weil_rep (k,l,h,nv,p0,psi,mu)
      (ring_mat2 (ring_mul k u a) (ring_mul k u b) (c:A) d)
      (\x:B. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
             then Cx(&1) else Cx(&0)) =
    (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
         then Cx(&1) else Cx(&0))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC WVEC_REP_IND0 THEN EXISTS_TAC `top:B topology` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2]) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; REAL_MUL_LID];
    MATCH_MP_TAC WVEC_TORUS_IND0 THEN
    MAP_EVERY EXISTS_TAC [`&0:int`; `top:B topology`] THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The Hecke identity at an inert place.                                     *)
(* ========================================================================= *)

let WEIL_HECKE_INERT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu top rs.
        weil_datum (k,l,h,nv,p0,psi,mu) (&0) top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        weil_dual (k,l,h,nv,p0,psi,mu)
          (weil_ball (k,l,h,nv,p0,psi,mu) (&0)) =
        weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
        FINITE rs /\
        (!b. b IN rs ==> b IN ring_carrier k /\ nv b <= &1) /\
        (!x. x IN ring_carrier k /\ nv x <= &1
             ==> ?!b. b IN rs /\ nv(ring_sub k x b) < &1) /\
        (!x. x IN ring_carrier l /\ algebra_norm (k,l) h x = ring_0 k
             ==> x = ring_0 l)
        ==> weil_eta (k,l,h,nv,p0,psi,mu) p0 = --Cx(&1) /\
            !x. (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                     then Cx(&1) else Cx(&0)) x +
                vsum rs (\b. weil_pair (k,l,h,nv,p0,psi,mu)
                               (ring_mat2 p0 b (ring_0 k) (ring_inv k p0),
                                ring_1 l)
                               (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu)
                                                      (&0)
                                    then Cx(&1) else Cx(&0)) x) =
                Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  MP_TAC(SPEC_ALL WEIL_UNRAMIFIED_CONSTANTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 3 o CONJUNCTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN
  ABBREV_TAC
   `ind = \x:B. if x IN weil_ball (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu)
                                  (&0)
                then Cx(&1) else Cx(&0)` THEN
  SUBGOAL_THEN `weil_schwartz (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu) ind`
  ASSUME_TAC THENL
   [EXPAND_TAC "ind" THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[wvec_clause 0 WEIL_SCHWARTZ_INDICATOR th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (p0:A) IN ring_carrier k /\
    ring_mul k p0 (ring_inv k p0) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:A. b IN rs
          ==> weil_pair (k,l,h,nv,p0,psi,mu)
                (ring_mat2 p0 b (ring_0 k) (ring_inv k p0),ring_1 l)
                (ind:B->complex) =
              weil_n (k,l,h,nv,p0,psi,mu) (ring_mul k p0 b)
                (weil_d (k,l,h,nv,p0,psi,mu) p0 ind)`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
      `psi:A->complex`; `mu:B measure_space`; `&0:int`; `top:B topology`;
      `ind:B->complex`; `ind:B->complex`;
      `ring_mat2 (p0:A) b (ring_0 k) (ring_inv k p0)`;
      `ring_mat2 (p0:A) b (ring_0 k) (ring_inv k p0)`;
      `ring_1 l:B`; `ring_1 l:B`] WEIL_PAIR_MUL) THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_UNIT_1; RING_0] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_MUL_RZERO;
                 RING_SUB_RZERO; RING_1; RING_UNIT_1] THEN
    ANTS_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC WREP_NORM_1 THEN
      MAP_EVERY EXISTS_TAC
       [`nv:A->real`; `p0:A`; `psi:A->complex`; `mu:B measure_space`;
        `&0:int`; `top:B topology`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[weil_rep; RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum rs (\b:A. weil_pair (k,l,h,nv,p0,psi,mu)
                    (ring_mat2 p0 b (ring_0 k) (ring_inv k p0),ring_1 l)
                    (ind:B->complex) x) =
    vsum rs (\b. weil_n (k,l,h,nv,p0,psi,mu) (ring_mul k p0 b)
                   (weil_d (k,l,h,nv,p0,psi,mu) p0 ind) x)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[weil_n; weil_d] THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ADD_RID] THEN
    EXPAND_TAC "ind" THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP WLAT_BALL_IN_CARRIER) THEN
    ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:B` o wvec_clause 0 WEIL_NORM_TRACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`p0:A`; `x:B`; `&1:int`; `-- &1:int`] o
    wvec_clause 6 WEIL_BALL_LATTICE) THEN
  ASM_REWRITE_TAC[REAL_ZPOW_1; INT_ADD_RINV] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(ind:B->complex)(ring_mul l (h(p0:A)) x) =
    if x IN weil_ball (k,l,h,nv,p0,psi,mu) (-- &1)
    then Cx(&1) else Cx(&0)`
  SUBST1_TAC THENL
   [EXPAND_TAC "ind" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:B) IN weil_ball (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu) (&0)
    ==> x IN weil_ball (k,l,h,nv,p0,psi,mu) (-- &1)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`-- &1:int`; `&0:int`] o
      wvec_clause 1 WEIL_BALL_LATTICE) THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(ACCEPT_TAC o SPEC `x:B`);
    ALL_TAC] THEN
  ASM_CASES_TAC
   `(x:B) IN weil_ball (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu) (-- &1)`
  THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    UNDISCH_TAC
     `(x:B) IN weil_ball (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu) (&0)
      ==> x IN weil_ball (k,l,h,nv,p0,psi,mu) (-- &1)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ADD_RID] THEN
    EXPAND_TAC "ind" THEN ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC `y:A = ring_mul k p0 (algebra_norm (k,l) (h:A->B) x)` THEN
  SUBGOAL_THEN
   `!c. vsum rs (\b:A. psi(ring_mul k (ring_mul k p0 b)
                                   (algebra_norm (k,l) (h:A->B) x)) * c) =
        c * vsum rs (\b. psi(ring_mul k b y))`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `b:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_mul k p0 b) (algebra_norm (k,l) (h:A->B) x) =
      ring_mul k b y`
    SUBST1_TAC THENL
     [EXPAND_TAC "y" THEN WVEC_RING_TAC;
      REWRITE_TAC[COMPLEX_MUL_SYM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `nv(y:A) = nv p0 * nv(algebra_norm (k,l) (h:A->B) x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `nv(algebra_norm (k,l) (h:A->B) x) <= inv(nv p0 pow 2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(x:B) IN weil_ball (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu)
                         (-- &1)` THEN
    REWRITE_TAC[weil_ball; IN_ELIM_THM] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
    `psi:A->complex`; `mu:B measure_space`; `top:B topology`;
    `rs:A->bool`; `y:A`] WVEC_PSI_SUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `nv(p0:A) * inv(nv p0 pow 2)` THEN
    ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < (nv:A->real) p0` THEN CONV_TAC REAL_FIELD;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(x:B) IN weil_ball (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu) (&0) <=>
    nv(p0:A) * nv(algebra_norm (k,l) (h:A->B) x) <= &1`
  ASSUME_TAC THENL
   [EQ_TAC THEN DISCH_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [WVEC_BALL_0]) THEN
      STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `nv(p0:A) * &1` THEN
      ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
      FIRST_ASSUM(MP_TAC o SPECL [`p0:A`; `x:B`; `&1:int`; `&0:int`] o
        wvec_clause 6 WEIL_BALL_LATTICE) THEN
      ASM_REWRITE_TAC[REAL_ZPOW_1; INT_ADD_RID] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`p0:A`; `x:B`] o
        wvec_clause 2 WEIL_NORM_TRACE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_MUL] THEN
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `nv(p0:A) * &1` THEN
      ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXPAND_TAC "ind" THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[GSYM CX_NEG; GSYM CX_MUL; GSYM CX_ADD; CX_INJ] THEN
    UNDISCH_TAC `&0 < (nv:A->real) p0` THEN CONV_TAC REAL_FIELD;
    CONV_TAC COMPLEX_RING]);;

(* ========================================================================= *)
(* The split case: the units H1 = p0 e + (1 - e), H2 = e + p0 (1 - e);       *)
(* the integers and the e-coordinate in the coordinates x = h x1 e +         *)
(* h x2 (1 - e); the two parts PH1, PH2 of the indicator of the integers.    *)
(* ========================================================================= *)

let WVEC_SPLIT_UNITS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top e.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        e IN ring_carrier l /\ ring_mul l e e = e /\
        ~(e = ring_0 l) /\ ~(e = ring_1 l)
        ==> algebra_norm (k,l) h
              (ring_add l (ring_mul l (h p0) e) (ring_sub l (ring_1 l) e)) =
            p0 /\
            algebra_norm (k,l) h
              (ring_add l e (ring_mul l (h p0) (ring_sub l (ring_1 l) e))) =
            p0 /\
            ring_unit l
              (ring_add l (ring_mul l (h p0) e) (ring_sub l (ring_1 l) e)) /\
            ring_unit l
              (ring_add l e (ring_mul l (h p0) (ring_sub l (ring_1 l) e))) /\
            ring_mul l
              (ring_add l (ring_mul l (h p0) e) (ring_sub l (ring_1 l) e))
              (ring_inv l
                 (ring_add l e
                    (ring_mul l (h p0) (ring_sub l (ring_1 l) e)))) =
            ring_add l (ring_mul l (h p0) e)
              (ring_mul l (h(ring_inv k p0)) (ring_sub l (ring_1 l) e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `e:B`]
    WVEC_SPLIT_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL WEIL_SPLIT_COORDINATES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_inv k (p0:A) IN ring_carrier k /\
    ring_mul k p0 (ring_inv k p0) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `p0:A` o check
   (fun th -> can (find_term (fun t -> t = `ring_add l (e:B)`)) (concl th)) o
   check (is_forall o concl)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  SUBGOAL_THEN
   `ring_inv l
      (ring_add l (ring_mul l ((h:A->B)(ring_1 k)) e)
         (ring_mul l (h p0) (ring_sub l (ring_1 l) e))) =
    ring_add l (ring_mul l (h(ring_1 k)) e)
      (ring_mul l (h(ring_inv k p0)) (ring_sub l (ring_1 l) e))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_LID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID; RING_MUL_LID] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      SPEC `ring_add l (ring_mul l ((h:A->B) p0) e)
              (ring_mul l (h(ring_1 k)) (ring_sub l (ring_1 l) e))` o
      wvec_clause 4 WEIL_NORM_TRACE);
    FIRST_ASSUM(MP_TAC o
      SPEC `ring_add l (ring_mul l ((h:A->B)(ring_1 k)) e)
              (ring_mul l (h p0) (ring_sub l (ring_1 l) e))` o
      wvec_clause 4 WEIL_NORM_TRACE)] THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID; RING_MUL_LID]);;

let WVEC_SPLIT_EVAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top e x1 x2.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        e IN ring_carrier l /\ ring_mul l e e = e /\
        ~(e = ring_0 l) /\ ~(e = ring_1 l) /\
        x1 IN ring_carrier k /\ x2 IN ring_carrier k
        ==> (ring_add l (ring_mul l (h x1) e)
               (ring_mul l (h x2) (ring_sub l (ring_1 l) e)) IN
             weil_ball (k,l,h,nv,p0,psi,mu) (&0) <=>
             nv x1 <= &1 /\ nv x2 <= &1) /\
            algebra_norm (k,l) h
              (ring_add l
                 (ring_mul l
                    (ring_add l (ring_mul l (h x1) e)
                       (ring_mul l (h x2) (ring_sub l (ring_1 l) e)))
                    e)
                 (ring_sub l (ring_1 l) e)) = x1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `e:B`]
    WVEC_SPLIT_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL WEIL_SPLIT_COORDINATES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID; REAL_ZPOW_0]);;

let WVEC_SPLIT_PARTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top e x.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        e IN ring_carrier l /\ ring_mul l e e = e /\
        ~(e = ring_0 l) /\ ~(e = ring_1 l)
        ==> (if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                nv(algebra_norm (k,l) h
                    (ring_add l (ring_mul l x e)
                                (ring_sub l (ring_1 l) e))) = &1
             then Cx(&1) else Cx(&0)) +
            (if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                nv(algebra_norm (k,l) h
                    (ring_add l (ring_mul l x e)
                                (ring_sub l (ring_1 l) e))) < &1
             then Cx(&1) else Cx(&0)) =
            (if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
             then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `(x:B) IN weil_ball (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu) (&0)` THEN
  ASM_REWRITE_TAC[COMPLEX_ADD_LID] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WLAT_BALL_IN_CARRIER) THEN
  MP_TAC(SPEC_ALL WEIL_SPLIT_COORDINATES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:B` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `x2:A`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(SPEC_ALL WVEC_SPLIT_EVAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC) THEN
  ASM_CASES_TAC `(nv:A->real) x1 = &1` THEN
  ASM_REWRITE_TAC[REAL_LT_REFL; COMPLEX_ADD_LID; COMPLEX_ADD_RID] THEN
  SUBGOAL_THEN `(nv:A->real) x1 < &1` (fun th -> REWRITE_TAC[th]) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The facts of the split case that the identities use, for the goal         *)
(* variables k, l, h, nv, p0, psi, mu, top, e and the level lev; the         *)
(* element H2, the matrix [1 0; 0 p0] and the function PH1 as terms.         *)
(* ------------------------------------------------------------------------- *)

let wvec_split_facts_tac lev =
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `e:B`]
    WVEC_SPLIT_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(wvec_inst lev WEIL_SPLIT_COORDINATES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "coords") ASSUME_TAC) THEN
  MP_TAC(wvec_inst lev WVEC_SPLIT_UNITS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_inv k (p0:A) IN ring_carrier k /\
    ring_mul k p0 (ring_inv k p0) = ring_1 k /\
    ring_mul k (ring_inv k p0) p0 = ring_1 k /\
    ~(ring_inv k (p0:A) = ring_0 k) /\
    ring_inv k (ring_inv k (p0:A)) = p0 /\
    (nv:A->real)(ring_inv k p0) = inv(nv p0) /\
    (nv:A->real)(ring_1 k) = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; FIELD_MUL_LINV;
                 ABSOLUTE_VALUE_INV; FIELD_INV_EQ_0; RING_INV_INV;
                 FIELD_UNIT] THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_1 THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC];;

let wvec_h2_tm =
 `ring_add l e (ring_mul l ((h:A->B) p0) (ring_sub l (ring_1 l) e))`;;

let wvec_g2_tm = `ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (p0:A)`;;

let wvec_ph1_tm =
 `\x:B. if x IN weil_ball (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu) (&0) /\
           nv(algebra_norm (k,l) h
               (ring_add l (ring_mul l x e) (ring_sub l (ring_1 l) e))) = &1
        then Cx(&1) else Cx(&0)`;;

(* ------------------------------------------------------------------------- *)
(* The Hecke identities at a split place: the second identity; PH2 and       *)
(* PH1 are in S(l); the two torus translates of the first identity in        *)
(* coordinates; the first identity.                                          *)
(* ------------------------------------------------------------------------- *)

let WVEC_HECKE_SPLIT_2 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top e.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        e IN ring_carrier l /\ ring_mul l e e = e /\
        ~(e = ring_0 l) /\ ~(e = ring_1 l)
        ==> weil_pair (k,l,h,nv,p0,psi,mu)
              (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) p0,
               ring_add l e (ring_mul l (h p0) (ring_sub l (ring_1 l) e)))
              (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                   then Cx(&1) else Cx(&0)) =
            (\x. Cx(sqrt(inv(nv p0))) *
                 (if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                     nv(algebra_norm (k,l) h
                         (ring_add l (ring_mul l x e)
                                     (ring_sub l (ring_1 l) e))) < &1
                  then Cx(&1) else Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  wvec_split_facts_tac `n:int` THEN
  MP_TAC(SPEC_ALL WEIL_SPLIT_CONSTANTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_inv k (p0:A)` o el 1 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[weil_pair] THEN
  SUBGOAL_THEN
   `ring_matrix_mul k
      (ring_mat2 (ring_inv k p0) (ring_0 k) (ring_0 k) (ring_1 k))
      (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (p0:A)) =
    ring_mat2 (ring_inv k p0) (ring_0 k) (ring_0 k)
              (ring_inv k (ring_inv k p0))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN WVEC_RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
    `psi:A->complex`; `mu:B measure_space`; `n:int`; `top:B topology`;
    `\x:B. if x IN weil_ball (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu) (&0)
           then Cx(&1) else Cx(&0)`;
    `\x:B. if x IN weil_ball (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu) (&0)
           then Cx(&1) else Cx(&0)`;
    `ring_matrix_1 k:A^2^2`; `ring_matrix_1 k:A^2^2`] WEIL_REP_MUL) THEN
  ASM_REWRITE_TAC[WVEC_SL_1] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[wvec_clause 0 WEIL_SCHWARTZ_INDICATOR th]) THEN
  DISCH_THEN(MP_TAC o SPEC `ring_inv k (p0:A)` o el 5 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; weil_torus; weil_d] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP WLAT_BALL_IN_CARRIER o CONJUNCT1) THEN
    ASM_REWRITE_TAC[]] THEN
  USE_THEN "coords" (MP_TAC o SPEC `x:B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `x2:A`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(SPEC_ALL WVEC_SPLIT_EVAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) SUBST1_TAC) THEN
  ASM_SIMP_TAC[RING_1; RING_MUL; RING_MUL_RID] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_inv k p0) (ring_mul k x2 (p0:A)) = x2`
  SUBST1_TAC THENL
   [UNDISCH_TAC `ring_mul k (ring_inv k p0) (p0:A) = ring_1 k` THEN
    WVEC_RING_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; REAL_ZPOW_0] THEN
  SUBGOAL_THEN `inv(nv(p0:A)) * nv(x1:A) <= &1 <=> nv x1 < &1`
  SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
    EQ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      DISCH_TAC THEN MATCH_MP_TAC WVEC_ABS_LT_1 THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(nv:A->real) x1 < &1` THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; COMPLEX_MUL_RZERO] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_RID; COMPLEX_MUL_LID] THEN
  ASM_SIMP_TAC[GSYM CX_MUL; WVEC_SQRT_INV]);;

let WVEC_SPLIT_SCHWARTZ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top e.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        e IN ring_carrier l /\ ring_mul l e e = e /\
        ~(e = ring_0 l) /\ ~(e = ring_1 l)
        ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
              (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                      nv(algebra_norm (k,l) h
                          (ring_add l (ring_mul l x e)
                                      (ring_sub l (ring_1 l) e))) = &1
                   then Cx(&1) else Cx(&0)) /\
            weil_schwartz (k,l,h,nv,p0,psi,mu)
              (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                      nv(algebra_norm (k,l) h
                          (ring_add l (ring_mul l x e)
                                      (ring_sub l (ring_1 l) e))) < &1
                   then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  MP_TAC(SPEC_ALL WVEC_SPLIT_UNITS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `&0:int` o
    wvec_clause 0 WEIL_SCHWARTZ_INDICATOR) THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (p0:A) IN
    group_carrier(general_linear_group k) /\
    ring_matrix_det k (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (p0:A)) =
    p0`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_MUL_LID;
                 RING_MUL_LZERO; RING_SUB_RZERO; FIELD_UNIT];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     (wvec_d_tms @ [`n:int`; `top:B topology`; wvec_ind_tm; wvec_ind_tm;
                    wvec_g2_tm; wvec_g2_tm; wvec_h2_tm; wvec_h2_tm])
     WEIL_PAIR_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MP_TAC(SPEC_ALL WVEC_HECKE_SPLIT_2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     (wvec_d_tms @ [`n:int`; `top:B topology`; wvec_g2_tm; wvec_h2_tm])
     WEIL_PAIR_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> DISCH_THEN(fun th2 ->
      MP_TAC(CONJUNCT1(MATCH_MP
       (SPEC `Cx(sqrt(nv(p0:A)))` (CONJUNCT1 th)) th2)))) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL; SQRT_INV] THEN
    SUBGOAL_THEN `sqrt(nv(p0:A)) * inv(sqrt(nv p0)) = &1` SUBST1_TAC THENL
     [MATCH_MP_TAC REAL_MUL_RINV THEN
      ASM_SIMP_TAC[SQRT_EQ_0; REAL_LT_IMP_LE; REAL_LT_IMP_NZ];
      REWRITE_TAC[COMPLEX_MUL_LID]];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     (wvec_d_tms @ [`n:int`; `top:B topology`;
       `\x:B. if x IN weil_ball (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu)
                                (&0) /\
                 nv(algebra_norm (k,l) h
                     (ring_add l (ring_mul l x e)
                                 (ring_sub l (ring_1 l) e))) < &1
              then Cx(&1) else Cx(&0)`;
       wvec_ind_tm]) WEIL_SCHWARTZ_OPERATORS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `--Cx(&1)` o el 4 o CONJUNCTS) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
    MP_TAC(SPEC_ALL WVEC_SPLIT_PARTS) THEN ASM_REWRITE_TAC[] THEN
    MATCH_ACCEPT_TAC(COMPLEX_RING
     `a + b = c ==> --Cx(&1) * b + c = a`)]);;

let WVEC_SPLIT_TORUS_N = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top e x1 x2 b.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        e IN ring_carrier l /\ ring_mul l e e = e /\
        ~(e = ring_0 l) /\ ~(e = ring_1 l) /\
        x1 IN ring_carrier k /\ x2 IN ring_carrier k /\ b IN ring_carrier k
        ==> weil_torus (k,l,h,nv,p0,psi,mu)
              (ring_add l (ring_mul l (h p0) e) (ring_sub l (ring_1 l) e))
              (weil_n (k,l,h,nv,p0,psi,mu) (ring_mul k (ring_inv k p0) b)
                 (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                      then Cx(&1) else Cx(&0)))
              (ring_add l (ring_mul l (h x1) e)
                 (ring_mul l (h x2) (ring_sub l (ring_1 l) e))) =
            if nv x1 * nv p0 <= &1 /\ nv x2 <= &1
            then Cx(sqrt(nv p0)) * psi(ring_mul k b (ring_mul k x1 x2))
            else Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  wvec_split_facts_tac `n:int` THEN
  REWRITE_TAC[weil_torus; weil_n] THEN
  ASM_SIMP_TAC[RING_1; RING_MUL; RING_MUL_RID; REAL_ZPOW_0;
               ABSOLUTE_VALUE_MUL] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_mul k (ring_inv k p0) b)
               (ring_mul k (ring_mul k x1 p0) x2) =
    ring_mul k b (ring_mul k x1 (x2:A))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `ring_mul k (ring_inv k p0) (p0:A) = ring_1 k` THEN
    WVEC_RING_TAC;
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_RID]]);;

let WVEC_SPLIT_TORUS_PH1 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top e x1 x2.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        e IN ring_carrier l /\ ring_mul l e e = e /\
        ~(e = ring_0 l) /\ ~(e = ring_1 l) /\
        x1 IN ring_carrier k /\ x2 IN ring_carrier k
        ==> weil_torus (k,l,h,nv,p0,psi,mu)
              (ring_mul l
                 (ring_add l (ring_mul l (h p0) e) (ring_sub l (ring_1 l) e))
                 (ring_inv l
                    (ring_add l e
                       (ring_mul l (h p0) (ring_sub l (ring_1 l) e)))))
              (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                      nv(algebra_norm (k,l) h
                          (ring_add l (ring_mul l x e)
                                      (ring_sub l (ring_1 l) e))) = &1
                   then Cx(&1) else Cx(&0))
              (ring_add l (ring_mul l (h x1) e)
                 (ring_mul l (h x2) (ring_sub l (ring_1 l) e))) =
            if (nv x1 * nv p0 <= &1 /\ nv x2 * inv(nv p0) <= &1) /\
               nv x1 * nv p0 = &1
            then Cx(&1) else Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  wvec_split_facts_tac `n:int` THEN
  REWRITE_TAC[weil_torus] THEN
  ASM_SIMP_TAC[RING_1; RING_MUL; RING_MUL_RID; REAL_ZPOW_0;
               ABSOLUTE_VALUE_MUL; SQRT_1; COMPLEX_MUL_LID]);;

let WVEC_HECKE_SPLIT_1 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu top e rs x.
        weil_datum (k,l,h,nv,p0,psi,mu) (&0) top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        FINITE rs /\
        (!b. b IN rs ==> b IN ring_carrier k /\ nv b <= &1) /\
        (!x. x IN ring_carrier k /\ nv x <= &1
             ==> ?!b. b IN rs /\ nv(ring_sub k x b) < &1) /\
        e IN ring_carrier l /\ ring_mul l e e = e /\
        ~(e = ring_0 l) /\ ~(e = ring_1 l)
        ==> vsum rs
              (\b. weil_pair (k,l,h,nv,p0,psi,mu)
                     (ring_mat2 p0 b (ring_0 k) (ring_1 k),
                      ring_add l (ring_mul l (h p0) e)
                                 (ring_sub l (ring_1 l) e))
                     (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                          then Cx(&1) else Cx(&0)) x) =
            Cx(sqrt(inv(nv p0))) *
            ((if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
              then Cx(&1) else Cx(&0)) +
             weil_pair (k,l,h,nv,p0,psi,mu)
               (ring_matrix_1 k,
                ring_mul l
                  (ring_add l (ring_mul l (h p0) e)
                              (ring_sub l (ring_1 l) e))
                  (ring_inv l
                     (ring_add l e
                        (ring_mul l (h p0) (ring_sub l (ring_1 l) e)))))
               (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                       nv(algebra_norm (k,l) h
                           (ring_add l (ring_mul l x e)
                                       (ring_sub l (ring_1 l) e))) = &1
                    then Cx(&1) else Cx(&0)) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  MP_TAC(wvec_inst `&0:int` WVEC_SPLIT_UNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tt"))))) THEN
  MP_TAC(wvec_inst `&0:int` WVEC_SPLIT_SCHWARTZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `&0:int` o
    wvec_clause 0 WEIL_SCHWARTZ_INDICATOR) THEN
  SUBGOAL_THEN
   `ring_inv k (p0:A) IN ring_carrier k /\
    ring_mul k (ring_inv k p0) p0 = ring_1 k /\
    ring_mul k p0 (ring_inv k p0) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV; FIELD_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:A. b IN rs
          ==> weil_pair (k,l,h,nv,p0,psi,mu)
                (ring_mat2 p0 b (ring_0 k) (ring_1 k),
                 ring_add l (ring_mul l (h p0) e) (ring_sub l (ring_1 l) e))
                (\x:B. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                       then Cx(&1) else Cx(&0)) =
              weil_torus (k,l,h,nv,p0,psi,mu)
                (ring_add l (ring_mul l (h p0) e) (ring_sub l (ring_1 l) e))
                (weil_n (k,l,h,nv,p0,psi,mu) (ring_mul k (ring_inv k p0) b)
                   (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                        then Cx(&1) else Cx(&0)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[weil_pair] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul k
        (ring_mat2 (ring_inv k p0) (ring_0 k) (ring_0 k) (ring_1 k))
        (ring_mat2 p0 b (ring_0 k) (ring_1 k)) =
      ring_mat2 (ring_1 k) (ring_mul k (ring_inv k p0) (b:A))
                (ring_0 k) (ring_1 k)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ] THEN
      REPEAT CONJ_TAC THEN
      UNDISCH_TAC `ring_mul k (ring_inv k p0) (p0:A) = ring_1 k` THEN
      WVEC_RING_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     (wvec_d_tms @ [`&0:int`; `top:B topology`; wvec_ind_tm; wvec_ind_tm;
                    `ring_matrix_1 k:A^2^2`; `ring_matrix_1 k:A^2^2`])
     WEIL_REP_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[WVEC_SL_1]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `weil_pair (k,l,h,nv,p0,psi,mu)
      (ring_matrix_1 k,
       ring_mul l
         (ring_add l (ring_mul l ((h:A->B) p0) e) (ring_sub l (ring_1 l) e))
         (ring_inv l
            (ring_add l e (ring_mul l (h p0) (ring_sub l (ring_1 l) e)))))
      (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
              nv(algebra_norm (k,l) h
                  (ring_add l (ring_mul l x e)
                              (ring_sub l (ring_1 l) e))) = &1
           then Cx(&1) else Cx(&0)) =
    weil_torus (k,l,h,nv,p0,psi,mu)
      (ring_mul l
         (ring_add l (ring_mul l (h p0) e) (ring_sub l (ring_1 l) e))
         (ring_inv l
            (ring_add l e (ring_mul l (h p0) (ring_sub l (ring_1 l) e)))))
      (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
              nv(algebra_norm (k,l) h
                  (ring_add l (ring_mul l x e)
                              (ring_sub l (ring_1 l) e))) = &1
           then Cx(&1) else Cx(&0))`
  (LABEL_TAC "p2") THENL
   [REWRITE_TAC[weil_pair] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `algebra_norm (k,l) h
       (ring_mul l
         (ring_add l (ring_mul l ((h:A->B) p0) e) (ring_sub l (ring_1 l) e))
         (ring_inv l
            (ring_add l e (ring_mul l (h p0) (ring_sub l (ring_1 l) e))))) =
      ring_1 k`
    SUBST1_TAC THENL
     [USE_THEN "tt" SUBST1_TAC THEN
      MP_TAC(wvec_inst `&0:int` WEIL_SPLIT_COORDINATES) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`p0:A`; `ring_inv k (p0:A)`; `&0:int`] o
        CONJUNCT2) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[RING_INV_1; GSYM RING_MATRIX_1_MAT2] THEN
    SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_1] THEN
    MP_TAC(ISPECL
     (wvec_d_tms @ [`&0:int`; `top:B topology`; wvec_ph1_tm; wvec_ph1_tm;
                    `ring_matrix_1 k:A^2^2`; `ring_matrix_1 k:A^2^2`])
     WEIL_REP_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[WVEC_SL_1]; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o el 2 o CONJUNCTS);
    ALL_TAC] THEN
  REMOVE_THEN "p2" SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum rs
     (\b:A. weil_torus (k,l,h,nv,p0,psi,mu)
              (ring_add l (ring_mul l (h p0) e) (ring_sub l (ring_1 l) e))
              (weil_n (k,l,h,nv,p0,psi,mu) (ring_mul k (ring_inv k p0) b)
                 (\x:B. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                        then Cx(&1) else Cx(&0))) x)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[weil_torus] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ADD_RID] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP WLAT_BALL_IN_CARRIER) THEN
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(wvec_inst `&0:int` WEIL_SPLIT_COORDINATES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:B` o CONJUNCT1) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `x2:A`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(wvec_inst `&0:int` WVEC_SPLIT_TORUS_PH1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(wvec_inst `&0:int` WVEC_SPLIT_EVAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  TRANS_TAC EQ_TRANS
   `vsum rs
     (\b:A. if nv(x1:A) * nv(p0:A) <= &1 /\ nv(x2:A) <= &1
            then Cx(sqrt(nv p0)) * psi(ring_mul k b (ring_mul k x1 x2))
            else Cx(&0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC WVEC_SPLIT_TORUS_N THEN
    MAP_EVERY EXISTS_TAC [`&0:int`; `top:B topology`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `if nv(x1:A) * nv(p0:A) <= &1 /\ nv(x2:A) <= &1
    then Cx(sqrt(nv p0)) *
         vsum rs (\b:A. (psi:A->complex)(ring_mul k b (ring_mul k x1 x2)))
    else Cx(&0)` THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC `nv(x1:A) * nv(p0:A) <= &1 /\ nv(x2:A) <= &1` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0];
    ALL_TAC] THEN
  MATCH_MP_TAC WVEC_SPLIT_REAL THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_POS];
    ASM_SMT_TAC[ABSOLUTE_VALUE_POS];
    STRIP_TAC THEN
    MP_TAC(ISPECL
     (wvec_d_tms @ [`top:B topology`; `rs:A->bool`; `ring_mul k x1 x2:A`])
     WVEC_PSI_SUM) THEN
    ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(nv(p0:A)) * &1` THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[ABSOLUTE_VALUE_POS];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ];
      ASM_SMT_TAC[ABSOLUTE_VALUE_POS]];
    ASM_CASES_TAC `nv(x1:A) <= &1` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC WVEC_ABS_GT_1 THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[GSYM REAL_NOT_LE]]);;

let WEIL_HECKE_SPLIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu top e rs.
        weil_datum (k,l,h,nv,p0,psi,mu) (&0) top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        weil_dual (k,l,h,nv,p0,psi,mu)
          (weil_ball (k,l,h,nv,p0,psi,mu) (&0)) =
        weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
        FINITE rs /\
        (!b. b IN rs ==> b IN ring_carrier k /\ nv b <= &1) /\
        (!x. x IN ring_carrier k /\ nv x <= &1
             ==> ?!b. b IN rs /\ nv(ring_sub k x b) < &1) /\
        e IN ring_carrier l /\ ring_mul l e e = e /\
        ~(e = ring_0 l) /\ ~(e = ring_1 l)
        ==> weil_eta (k,l,h,nv,p0,psi,mu) p0 = Cx(&1) /\
            algebra_norm (k,l) h
              (ring_add l (ring_mul l (h p0) e) (ring_sub l (ring_1 l) e)) =
            p0 /\
            algebra_norm (k,l) h
              (ring_add l e (ring_mul l (h p0) (ring_sub l (ring_1 l) e))) =
            p0 /\
            ring_unit l
              (ring_add l (ring_mul l (h p0) e) (ring_sub l (ring_1 l) e)) /\
            ring_unit l
              (ring_add l e (ring_mul l (h p0) (ring_sub l (ring_1 l) e))) /\
            weil_schwartz (k,l,h,nv,p0,psi,mu)
              (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                   then Cx(&1) else Cx(&0)) /\
            weil_schwartz (k,l,h,nv,p0,psi,mu)
              (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                      nv(algebra_norm (k,l) h
                          (ring_add l (ring_mul l x e)
                                      (ring_sub l (ring_1 l) e))) = &1
                   then Cx(&1) else Cx(&0)) /\
            weil_schwartz (k,l,h,nv,p0,psi,mu)
              (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                      nv(algebra_norm (k,l) h
                          (ring_add l (ring_mul l x e)
                                      (ring_sub l (ring_1 l) e))) < &1
                   then Cx(&1) else Cx(&0)) /\
            (!x. vsum rs
                   (\b. weil_pair (k,l,h,nv,p0,psi,mu)
                          (ring_mat2 p0 b (ring_0 k) (ring_1 k),
                           ring_add l (ring_mul l (h p0) e)
                                      (ring_sub l (ring_1 l) e))
                          (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                               then Cx(&1) else Cx(&0)) x) =
                 Cx(sqrt(inv(nv p0))) *
                 ((\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                       then Cx(&1) else Cx(&0)) x +
                  weil_pair (k,l,h,nv,p0,psi,mu)
                    (ring_matrix_1 k,
                     ring_mul l
                       (ring_add l (ring_mul l (h p0) e)
                                   (ring_sub l (ring_1 l) e))
                       (ring_inv l
                          (ring_add l e
                             (ring_mul l (h p0)
                                         (ring_sub l (ring_1 l) e)))))
                    (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                            nv(algebra_norm (k,l) h
                                (ring_add l (ring_mul l x e)
                                            (ring_sub l (ring_1 l) e))) =
                            &1
                         then Cx(&1) else Cx(&0)) x)) /\
            weil_pair (k,l,h,nv,p0,psi,mu)
              (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) p0,
               ring_add l e (ring_mul l (h p0) (ring_sub l (ring_1 l) e)))
              (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                   then Cx(&1) else Cx(&0)) =
            (\x. Cx(sqrt(inv(nv p0))) *
                 (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                         nv(algebra_norm (k,l) h
                             (ring_add l (ring_mul l x e)
                                         (ring_sub l (ring_1 l) e))) < &1
                      then Cx(&1) else Cx(&0)) x) /\
            (!x. (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                         nv(algebra_norm (k,l) h
                             (ring_add l (ring_mul l x e)
                                         (ring_sub l (ring_1 l) e))) = &1
                      then Cx(&1) else Cx(&0)) x +
                 (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                         nv(algebra_norm (k,l) h
                             (ring_add l (ring_mul l x e)
                                         (ring_sub l (ring_1 l) e))) < &1
                      then Cx(&1) else Cx(&0)) x =
                 (\x. if x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
                      then Cx(&1) else Cx(&0)) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  MP_TAC(wvec_inst `&0:int` WVEC_SPLIT_UNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    REWRITE_TAC[el 0 cs; el 1 cs; el 2 cs; el 3 cs]) THEN
  MP_TAC(wvec_inst `&0:int` WVEC_SPLIT_SCHWARTZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC
   [SPEC `&0:int` (wvec_clause 0 WEIL_SCHWARTZ_INDICATOR th)]) THEN
  MP_TAC(wvec_inst `&0:int` WEIL_SPLIT_CONSTANTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `p0:A` o el 1 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN MATCH_MP_TAC WVEC_HECKE_SPLIT_1 THEN
    EXISTS_TAC `top:B topology` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC WVEC_HECKE_SPLIT_2 THEN
    MAP_EVERY EXISTS_TAC [`&0:int`; `top:B topology`] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN MATCH_MP_TAC WVEC_SPLIT_PARTS THEN
    MAP_EVERY EXISTS_TAC [`&0:int`; `top:B topology`] THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The vectors chi^-1 on the units U of the integers of l: U is a group      *)
(* that contains the h a, a a unit of k; x + y is a unit with (x + y) / x    *)
(* congruent to 1 for a unit x and y in weil_ball D c; PHC is periodic       *)
(* and in S(l); n(b), d(a), L(t).                                            *)
(* ========================================================================= *)

let WVEC_UNITS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> (!x. x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                           nv(algebra_norm (k,l) h x) = &1}
                 ==> x IN ring_carrier l /\ ring_unit l x /\
                     ring_inv l x IN
                     {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                          nv(algebra_norm (k,l) h x) = &1}) /\
            (!x y. x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                             nv(algebra_norm (k,l) h x) = &1} /\
                   y IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                             nv(algebra_norm (k,l) h x) = &1}
                   ==> ring_mul l x y IN
                       {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                            nv(algebra_norm (k,l) h x) = &1}) /\
            ring_1 l IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                             nv(algebra_norm (k,l) h x) = &1} /\
            (!a. a IN ring_carrier k /\ nv a = &1
                 ==> h a IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                                 nv(algebra_norm (k,l) h x) = &1})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  SUBGOAL_THEN `(nv:A->real)(ring_1 k) = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_1 THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WREP_NORM_1) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP WLAT_BALL_IN_CARRIER) THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:B` o wvec_clause 7 WEIL_BALL_LATTICE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `ring_inv l x:B`] o
      wvec_clause 1 WEIL_NORM_TRACE) THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_RINV] THEN
    DISCH_THEN(MP_TAC o AP_TERM `nv:A->real` o CONJUNCT1) THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:B` o wvec_clause 0 WEIL_NORM_TRACE) THEN
    FIRST_ASSUM(MP_TAC o SPEC `ring_inv l x:B` o
      wvec_clause 0 WEIL_NORM_TRACE) THEN
    ASM_SIMP_TAC[RING_INV; ABSOLUTE_VALUE_MUL] THEN REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `y:B`; `&0:int`; `&0:int`] o
      wvec_clause 5 WEIL_BALL_LATTICE) THEN
    ASM_REWRITE_TAC[INT_ADD_LID] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l /\ y IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[WLAT_BALL_IN_CARRIER]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `y:B`] o
      wvec_clause 1 WEIL_NORM_TRACE) THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:B` o wvec_clause 0 WEIL_NORM_TRACE) THEN
    FIRST_ASSUM(MP_TAC o SPEC `y:B` o wvec_clause 0 WEIL_NORM_TRACE) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN REAL_ARITH_TAC;
    FIRST_ASSUM(ACCEPT_TAC o wvec_clause 4 WEIL_BALL_LATTICE);
    ASM_REWRITE_TAC[];
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `a:A` o wvec_clause 3 WEIL_NORM_TRACE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[WVEC_BALL_0; ABSOLUTE_VALUE_MUL; REAL_MUL_LID;
                 REAL_LE_REFL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `a:A`; `a:A`]
        NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]]);;

let WVEC_UNIT_TRANSLATE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top c x y.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\ 1 <= c /\
        x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                  nv(algebra_norm (k,l) h x) = &1} /\
        y IN weil_ball (k,l,h,nv,p0,psi,mu) (&c)
        ==> ring_add l x y IN
            {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                 nv(algebra_norm (k,l) h x) = &1} /\
            ring_sub l (ring_mul l (ring_add l x y) (ring_inv l x))
                       (ring_1 l) IN
            weil_ball (k,l,h,nv,p0,psi,mu) (&c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l /\ y IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[WLAT_BALL_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(y:B) IN weil_ball (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu) (&0)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`&0:int`; `&c:int`] o
      wvec_clause 1 WEIL_BALL_LATTICE) THEN
    REWRITE_TAC[INT_POS; SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:B` o wvec_clause 7 WEIL_BALL_LATTICE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nv(p0:A) zpow (&c) < &1 /\ nv(p0:A) zpow (&2 * &c) < &1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_MUL; REAL_ZPOW_NUM] THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_POW_1_LT THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `&0:int` o MATCH_MP WVEC_BALL_GROUP) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `y:B`] o
      wvec_clause 0 WEIL_POLAR_BILINEAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> SUBST1_TAC(el 3 (CONJUNCTS th)) THEN
                         ASSUME_TAC(el 0 (CONJUNCTS th))) THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:B` o wvec_clause 0 WEIL_NORM_TRACE) THEN
    FIRST_ASSUM(MP_TAC o SPEC `y:B` o wvec_clause 0 WEIL_NORM_TRACE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_ADD_ASSOC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `nv:A->real`; `algebra_norm (k,l) (h:A->B) x`;
      `ring_add k (algebra_norm (k,l) (h:A->B) y)
                  (weil_polar (k,l,h,nv,p0,psi,mu) x y)`]
     NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT) THEN
    ASM_SIMP_TAC[RING_ADD] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `nv:A->real`; `algebra_norm (k,l) (h:A->B) y`;
      `weil_polar (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu) x y`]
     NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `y:B`; `&0:int`; `&c:int`] o
      wvec_clause 5 WEIL_BALL_LATTICE) THEN
    ASM_REWRITE_TAC[INT_ADD_LID] THEN
    UNDISCH_TAC
     `(y:B) IN weil_ball (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu) (&c)` THEN
    REWRITE_TAC[weil_ball; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN
     `ring_sub l (ring_mul l (ring_add l x y) (ring_inv l x)) (ring_1 l) =
      ring_mul l y (ring_inv l (x:B))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `x:B`] RING_MUL_RINV) THEN
      ASM_REWRITE_TAC[] THEN WVEC_RING_TAC;
      FIRST_ASSUM(MP_TAC o
        SPECL [`y:B`; `ring_inv l x:B`; `&c:int`; `&0:int`] o
        wvec_clause 5 WEIL_BALL_LATTICE) THEN
      ASM_REWRITE_TAC[INT_ADD_RID] THEN SIMP_TAC[]]]);;

let WVEC_UNIT_PERIODIC = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top (chi:B->complex)
    c x y.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\ 1 <= c /\
        (!x y. x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                         nv(algebra_norm (k,l) h x) = &1} /\
               y IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                         nv(algebra_norm (k,l) h x) = &1}
               ==> chi(ring_mul l x y) = chi x * chi y) /\
        (!x. x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                       nv(algebra_norm (k,l) h x) = &1} /\
             ring_sub l x (ring_1 l) IN weil_ball (k,l,h,nv,p0,psi,mu) (&c)
             ==> chi x = Cx(&1)) /\
        x IN ring_carrier l /\ y IN weil_ball (k,l,h,nv,p0,psi,mu) (&c)
        ==> (if ring_add l x y IN
                {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                     nv(algebra_norm (k,l) h x) = &1}
             then inv(chi(ring_add l x y)) else Cx(&0)) =
            (if x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                          nv(algebra_norm (k,l) h x) = &1}
             then inv(chi x) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL WVEC_UNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uinv")
    (CONJUNCTS_THEN2 (LABEL_TAC "umul") (K ALL_TAC))) THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[WLAT_BALL_IN_CARRIER]; ALL_TAC] THEN
  ASM_CASES_TAC
   `(x:B) IN {x | x IN weil_ball (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu)
                                 (&0) /\
                  nv(algebra_norm (k,l) h x) = &1}` THEN
  ASM_REWRITE_TAC[] THENL
   [MP_TAC(SPEC_ALL WVEC_UNIT_TRANSLATE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
    USE_THEN "uinv" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
    ABBREV_TAC `u:B = ring_mul l (ring_add l x y) (ring_inv l x)` THEN
    SUBGOAL_THEN
     `(u:B) IN {x | x IN weil_ball (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu)
                                   (&0) /\
                    nv(algebra_norm (k,l) h x) = &1}`
    ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN USE_THEN "umul" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_add l x y = ring_mul l x (u:B)` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `x:B`] RING_MUL_RINV) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "u" THEN WVEC_RING_TAC;
      ASM_SIMP_TAC[COMPLEX_MUL_RID]];
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_neg l (y:B) IN
      weil_ball (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu) (&c)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `&c:int` o MATCH_MP WVEC_BALL_GROUP) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     (wvec_d_tms @ [`n:int`; `top:B topology`; `c:num`;
                    `ring_add l x y:B`; `ring_neg l y:B`])
     WVEC_UNIT_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_add l (ring_add l x y) (ring_neg l y) = (x:B)`
    SUBST1_TAC THENL [WVEC_RING_TAC; ASM_REWRITE_TAC[]]]);;

let WVEC_UNIT_SCHWARTZ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top (chi:B->complex) c.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\ 1 <= c /\
        (!x y. x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                         nv(algebra_norm (k,l) h x) = &1} /\
               y IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                         nv(algebra_norm (k,l) h x) = &1}
               ==> chi(ring_mul l x y) = chi x * chi y) /\
        (!x. x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                       nv(algebra_norm (k,l) h x) = &1} /\
             ring_sub l x (ring_1 l) IN weil_ball (k,l,h,nv,p0,psi,mu) (&c)
             ==> chi x = Cx(&1))
        ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
              (\x. if x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                                nv(algebra_norm (k,l) h x) = &1}
                   then inv(chi x) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[weil_schwartz] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP WLAT_BALL_IN_CARRIER o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`&0:int`; `&c:int`] THEN
    REWRITE_TAC[INT_NEG_0] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      MATCH_MP_TAC WVEC_UNIT_PERIODIC THEN
      MAP_EVERY EXISTS_TAC [`n:int`; `top:B topology`; `c:num`] THEN
      ASM_REWRITE_TAC[]]]);;

let WVEC_UNIT_N = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top (chi:B->complex) b.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\ &0 <= n /\
        b IN ring_carrier k /\ nv b <= &1
        ==> weil_n (k,l,h,nv,p0,psi,mu) b
              (\x. if x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                                nv(algebra_norm (k,l) h x) = &1}
                   then inv(chi x) else Cx(&0)) =
            (\x. if x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                              nv(algebra_norm (k,l) h x) = &1}
                 then inv(chi x) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  REWRITE_TAC[FUN_EQ_THM; weil_n] THEN X_GEN_TAC `x:B` THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `psi(ring_mul k b (algebra_norm (k,l) (h:A->B) x)) = Cx(&1)`
   (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LID]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WLAT_BALL_IN_CARRIER) THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:B` o wvec_clause 0 WEIL_NORM_TRACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL; REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `inv(nv(p0:A)) zpow (&0)` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[REAL_ZPOW_0];
    MATCH_MP_TAC REAL_ZPOW_MONO THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_INV_1_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

let WVEC_UNIT_D = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top (chi:B->complex) a.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        (!x y. x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                         nv(algebra_norm (k,l) h x) = &1} /\
               y IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                         nv(algebra_norm (k,l) h x) = &1}
               ==> chi(ring_mul l x y) = chi x * chi y) /\
        a IN ring_carrier k /\ nv a = &1
        ==> weil_d (k,l,h,nv,p0,psi,mu) a
              (\x. if x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                                nv(algebra_norm (k,l) h x) = &1}
                   then inv(chi x) else Cx(&0)) =
            (\x. weil_eta (k,l,h,nv,p0,psi,mu) a * inv(chi(h a)) *
                 (if x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                               nv(algebra_norm (k,l) h x) = &1}
                  then inv(chi x) else Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  MP_TAC(SPEC_ALL WVEC_UNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `a:A` o el 3 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(a:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(nv:A->real)(ring_0 k) = &1` THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP ABSOLUTE_VALUE_0) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; weil_d] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP WLAT_BALL_IN_CARRIER o CONJUNCT1 o
      GEN_REWRITE_RULE I [IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) a) x IN
    {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
         nv(algebra_norm (k,l) h x) = &1} <=>
    x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
              nv(algebra_norm (k,l) h x) = &1}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`a:A`; `x:B`; `&0:int`; `&0:int`] o
      wvec_clause 6 WEIL_BALL_LATTICE) THEN
    ASM_REWRITE_TAC[REAL_ZPOW_0; INT_ADD_LID] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`a:A`; `x:B`] o
      wvec_clause 2 WEIL_NORM_TRACE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:B` o wvec_clause 0 WEIL_NORM_TRACE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_MUL; REAL_MUL_LID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  ASM_SIMP_TAC[COMPLEX_INV_MUL; COMPLEX_MUL_LID]);;

let WVEC_UNIT_TORUS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top (chi:B->complex) t.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        (!x y. x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                         nv(algebra_norm (k,l) h x) = &1} /\
               y IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                         nv(algebra_norm (k,l) h x) = &1}
               ==> chi(ring_mul l x y) = chi x * chi y) /\
        (!x. x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                       nv(algebra_norm (k,l) h x) = &1}
             ==> ~(chi x = Cx(&0))) /\
        t IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                  nv(algebra_norm (k,l) h x) = &1}
        ==> (\x. chi t *
                 weil_torus (k,l,h,nv,p0,psi,mu) t
                   (\x. if x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu)
                                                    (&0) /\
                                     nv(algebra_norm (k,l) h x) = &1}
                        then inv(chi x) else Cx(&0)) x) =
            (\x. if x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                              nv(algebra_norm (k,l) h x) = &1}
                 then inv(chi x) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  MP_TAC(SPEC_ALL WVEC_UNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uinv")
    (CONJUNCTS_THEN2 (LABEL_TAC "umul") (K ALL_TAC))) THEN
  USE_THEN "uinv" (MP_TAC o SPEC `t:B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `nv(algebra_norm (k,l) (h:A->B) t) = &1` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(t:B) IN {x | x IN weil_ball (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu)
                                   (&0) /\
                    nv(algebra_norm (k,l) h x) = &1}` THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; weil_torus] THEN X_GEN_TAC `x:B` THEN
  ASM_REWRITE_TAC[SQRT_1; COMPLEX_MUL_LID] THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP WLAT_BALL_IN_CARRIER o CONJUNCT1 o
      GEN_REWRITE_RULE I [IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `ring_mul l x (t:B) IN
    {x | x IN weil_ball (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu) (&0) /\
         nv(algebra_norm (k,l) h x) = &1} <=>
    x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
              nv(algebra_norm (k,l) h x) = &1}`
  ASSUME_TAC THENL
   [EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `x = ring_mul l (ring_mul l x t) (ring_inv l (t:B))`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`l:B ring`; `t:B`] RING_MUL_RINV) THEN
        ASM_REWRITE_TAC[] THEN WVEC_RING_TAC;
        USE_THEN "umul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      USE_THEN "umul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  ASM_SIMP_TAC[COMPLEX_INV_MUL] THEN
  SUBGOAL_THEN `~((chi:B->complex) t = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[]; CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The level: a function of S(l) fixed by the n(b), b integral, and by       *)
(* the elements of SL2 congruent to 1 modulo p^m is fixed by the elements    *)
(* [a b; c d] of SL2 with b integral and (c,d) congruent to (0,1) modulo     *)
(* p^(m+1): d is a unit and [a b; c d] = n(b / d) [1 / d, 0; c, d].          *)
(* ------------------------------------------------------------------------- *)

let WVEC_REP_LEVEL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f m a b c d.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f /\
        (!s. s IN ring_carrier k /\ nv s <= &1
             ==> weil_n (k,l,h,nv,p0,psi,mu) s f = f) /\
        (!g:A^2^2.
             g IN group_carrier(special_linear_group k) /\
             (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                    ==> nv(ring_sub k (g$i$j)
                             (if i = j then ring_1 k else ring_0 k)) <=
                        nv p0 pow m)
             ==> weil_rep (k,l,h,nv,p0,psi,mu) g f = f) /\
        ring_mat2 a b c d IN group_carrier(special_linear_group k) /\
        nv b <= &1 /\ nv c <= nv p0 pow (SUC m) /\
        nv(ring_sub k d (ring_1 k)) <= nv p0 pow (SUC m)
        ==> weil_rep (k,l,h,nv,p0,psi,mu) (ring_mat2 a b c d) f = f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_SPECIAL_LINEAR_GROUP_MAT2]) THEN
  SUBGOAL_THEN `(nv:A->real)(ring_1 k) = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_1 THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nv(p0:A) pow (SUC m) <= nv p0 pow m /\ nv(p0:A) pow (SUC m) < &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO_INV THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ARITH_TAC;
      MATCH_MP_TAC REAL_POW_1_LT THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; NOT_SUC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(nv:A->real) d = &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `ring_1 k:A`;
                   `ring_sub k d (ring_1 k):A`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT) THEN
    ASM_SIMP_TAC[RING_1; RING_SUB] THEN
    SUBGOAL_THEN `ring_add k (ring_1 k) (ring_sub k d (ring_1 k)) = (d:A)`
    SUBST1_TAC THENL [WVEC_RING_TAC; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(d:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(nv:A->real)(ring_0 k) = &1` THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP ABSOLUTE_VALUE_0) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (d:A) IN ring_carrier k /\
    ring_mul k (ring_inv k d) d = ring_1 k /\
    (nv:A->real)(ring_inv k d) = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV; ABSOLUTE_VALUE_INV;
                 REAL_INV_1];
    ALL_TAC] THEN
  ABBREV_TAC `t0:A = ring_mul k b (ring_inv k d)` THEN
  SUBGOAL_THEN `(t0:A) IN ring_carrier k /\ (nv:A->real) t0 <= &1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t0" THEN
    ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL; REAL_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (a:A) b c d =
    ring_matrix_mul k
      (ring_mat2 (ring_1 k) t0 (ring_0 k) (ring_1 k))
      (ring_mat2 (ring_inv k d) (ring_0 k) c d)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ] THEN
    EXPAND_TAC "t0" THEN REPEAT CONJ_TAC THEN
    UNDISCH_TAC `ring_mul k (ring_inv k d) (d:A) = ring_1 k` THEN
    UNDISCH_TAC
     `ring_sub k (ring_mul k a d) (ring_mul k b c):A = ring_1 k` THEN
    WVEC_RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   (wvec_d_tms @ [`n:int`; `top:B topology`; `f:B->complex`; `f:B->complex`;
                  `ring_mat2 (ring_1 k) (t0:A) (ring_0 k) (ring_1 k)`;
                  `ring_mat2 (ring_inv k d) (ring_0 k) (c:A) d`])
   WEIL_REP_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2; RING_0; RING_1] THEN
    CONJ_TAC THENL
     [WVEC_RING_TAC;
      UNDISCH_TAC `ring_mul k (ring_inv k d) (d:A) = ring_1 k` THEN
      WVEC_RING_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    SUBST1_TAC(el 1 (CONJUNCTS th)) THEN
    MP_TAC(SPEC `t0:A` (el 4 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `weil_rep (k,l,h,nv,p0,psi,mu)
      (ring_mat2 (ring_inv k d) (ring_0 k) (c:A) d) (f:B->complex) = f`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2; RING_0; FORALL_1_2_2;
                    RING_MAT2_COMPONENT; ARITH_EQ] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `ring_mul k (ring_inv k d) (d:A) = ring_1 k` THEN
      WVEC_RING_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_0; RING_SUB_RZERO] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0 th]) THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_sub k (ring_inv k d) (ring_1 k) =
        ring_mul k (ring_inv k d) (ring_sub k (ring_1 k) (d:A))`
      SUBST1_TAC THENL
       [UNDISCH_TAC `ring_mul k (ring_inv k d) (d:A) = ring_1 k` THEN
        WVEC_RING_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_SUB; RING_1; REAL_MUL_LID] THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `ring_1 k:A`; `d:A`]
        ABSOLUTE_VALUE_SUB) THEN
      ASM_REWRITE_TAC[RING_1] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ASM_SIMP_TAC[]]);;

let wvec_phc_tm =
 `\x:B. if x IN {x | x IN weil_ball (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu)
                                    (&0) /\
                     nv(algebra_norm (k,l) h x) = &1}
        then inv((chi:B->complex) x) else Cx(&0)`;;

let WEIL_UNIT_VECTOR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top chi c.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\ &0 <= n /\ 1 <= c /\
        (!x y. x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                         nv(algebra_norm (k,l) h x) = &1} /\
               y IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                         nv(algebra_norm (k,l) h x) = &1}
               ==> chi(ring_mul l x y) = chi x * chi y) /\
        (!x. x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                       nv(algebra_norm (k,l) h x) = &1}
             ==> ~(chi x = Cx(&0))) /\
        (!x. x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                       nv(algebra_norm (k,l) h x) = &1} /\
             ring_sub l x (ring_1 l) IN weil_ball (k,l,h,nv,p0,psi,mu) (&c)
             ==> chi x = Cx(&1))
        ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
              (\x. if x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                                nv(algebra_norm (k,l) h x) = &1}
                   then inv(chi x) else Cx(&0)) /\
            (!b. b IN ring_carrier k /\ nv b <= &1
                 ==> weil_n (k,l,h,nv,p0,psi,mu) b
                       (\x. if x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu)
                                                        (&0) /\
                                         nv(algebra_norm (k,l) h x) = &1}
                            then inv(chi x) else Cx(&0)) =
                     (\x. if x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu)
                                                      (&0) /\
                                       nv(algebra_norm (k,l) h x) = &1}
                          then inv(chi x) else Cx(&0))) /\
            (!a. a IN ring_carrier k /\ nv a = &1
                 ==> weil_d (k,l,h,nv,p0,psi,mu) a
                       (\x. if x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu)
                                                        (&0) /\
                                         nv(algebra_norm (k,l) h x) = &1}
                            then inv(chi x) else Cx(&0)) =
                     (\x. weil_eta (k,l,h,nv,p0,psi,mu) a * inv(chi(h a)) *
                          (\x. if x IN {x | x IN weil_ball
                                              (k,l,h,nv,p0,psi,mu) (&0) /\
                                            nv(algebra_norm (k,l) h x) = &1}
                               then inv(chi x) else Cx(&0)) x)) /\
            (!t. t IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                           nv(algebra_norm (k,l) h x) = &1}
                 ==> (\x. chi t *
                          weil_torus (k,l,h,nv,p0,psi,mu) t
                            (\x. if x IN {x | x IN weil_ball
                                                (k,l,h,nv,p0,psi,mu) (&0) /\
                                              nv(algebra_norm (k,l) h x) =
                                              &1}
                                 then inv(chi x) else Cx(&0)) x) =
                     (\x. if x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu)
                                                      (&0) /\
                                       nv(algebra_norm (k,l) h x) = &1}
                          then inv(chi x) else Cx(&0))) /\
            ?m. !(g:A^2^2) t.
                  g IN group_carrier(general_linear_group k) /\
                  (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                         ==> nv(g$i$j) <= &1) /\
                  nv(g$2$1) <= nv p0 pow m /\
                  nv(ring_sub k (g$2$2) (ring_1 k)) <= nv p0 pow m /\
                  t IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                            nv(algebra_norm (k,l) h x) = &1} /\
                  ring_matrix_det k g = algebra_norm (k,l) h t
                  ==> (\x. chi t *
                           weil_pair (k,l,h,nv,p0,psi,mu) (g,t)
                             (\x. if x IN {x | x IN weil_ball
                                                 (k,l,h,nv,p0,psi,mu) (&0) /\
                                               nv(algebra_norm (k,l) h x) =
                                               &1}
                                  then inv(chi x) else Cx(&0)) x) =
                      (\x. if x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu)
                                                       (&0) /\
                                        nv(algebra_norm (k,l) h x) = &1}
                           then inv(chi x) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WVEC_DATUM) THEN
  MP_TAC(SPEC_ALL WVEC_UNIT_SCHWARTZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!b:A. b IN ring_carrier k /\ nv b <= &1
          ==> weil_n (k,l,h,nv,p0,psi,mu) b
                (\x:B. if x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu)
                                                   (&0) /\
                                    nv(algebra_norm (k,l) h x) = &1}
                       then inv(chi x) else Cx(&0)) =
              (\x. if x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                                nv(algebra_norm (k,l) h x) = &1}
                   then inv(chi x) else Cx(&0))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC WVEC_UNIT_N THEN
    MAP_EVERY EXISTS_TAC [`n:int`; `top:B topology`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:B. t IN {x | x IN weil_ball (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu)
                                   (&0) /\
                    nv(algebra_norm (k,l) h x) = &1}
          ==> (\x. chi t *
                   weil_torus (k,l,h,nv,p0,psi,mu) t
                     (\x. if x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu)
                                                      (&0) /\
                                       nv(algebra_norm (k,l) h x) = &1}
                          then inv(chi x) else Cx(&0)) x) =
              (\x. if x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                                nv(algebra_norm (k,l) h x) = &1}
                   then inv(chi x) else Cx(&0))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC WVEC_UNIT_TORUS THEN
    MAP_EVERY EXISTS_TAC [`n:int`; `top:B topology`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC WVEC_UNIT_D THEN
    MAP_EVERY EXISTS_TAC [`n:int`; `top:B topology`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL (wvec_d_tms @ [`n:int`; `top:B topology`; wvec_phc_tm])
    WEIL_REP_SMOOTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (ASSUME_TAC o CONJUNCT1)) THEN
  EXISTS_TAC `SUC m` THEN MAP_EVERY X_GEN_TAC [`g:A^2^2`; `t:B`] THEN
  SUBST1_TAC(ISPEC `g:A^2^2` RING_MAT2_EXPAND) THEN
  REWRITE_TAC[FORALL_1_2_2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY SPEC_TAC
   [`(g:A^2^2)$2$2`,`d:A`; `(g:A^2^2)$2$1`,`c1:A`;
    `(g:A^2^2)$1$2`,`b:A`; `(g:A^2^2)$1$1`,`a:A`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   (wvec_d_tms @ [`n:int`; `top:B topology`; wvec_phc_tm;
                  `a:A`; `b:A`; `c1:A`; `d:A`; `t:B`])
   WVEC_PAIR_REDUCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(t:B) IN {x | x IN weil_ball (k:A ring,l:B ring,h:A->B,nv,p0,psi,mu)
                                   (&0) /\
                    nv(algebra_norm (k,l) h x) = &1}` THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `weil_rep (k,l,h,nv,p0,psi,mu)
      (ring_mat2 (ring_mul k u a) (ring_mul k u b) (c1:A) d)
      (\x:B. if x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                          nv(algebra_norm (k,l) h x) = &1}
             then inv(chi x) else Cx(&0)) =
    (\x. if x IN {x | x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                      nv(algebra_norm (k,l) h x) = &1}
         then inv(chi x) else Cx(&0))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC WVEC_REP_LEVEL THEN
    MAP_EVERY EXISTS_TAC [`n:int`; `top:B topology`; `m:num`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2]) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; REAL_MUL_LID];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

the_interface := weilvectors_saved_interface;;
