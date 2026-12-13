(* ========================================================================= *)
(* Formal-group height one at a multiplicative prime: at a prime q with q |  *)
(* Delta and q !| c4, at most q points of E[q] are O or have non-integral    *)
(* x, so some q-torsion point lies outside the zero component E_0, and       *)
(* E_0[q] has exactly q points.                                              *)
(*                                                                           *)
(*   the formal group laws of y^2 = x^3 + a x^2 + b x + c for congruent      *)
(*   b, c are congruent (EC_FGL_CONGRUENCE, EC_FGL_EVAL_CONGRUENCE)          *)
(*   the nodal cubic y^2 = x^3 + a x^2 has the formal group law              *)
(*   (T + S)/(1 + a T S) (EC_NODAL_FGL_EVAL), whose multiplication by q is   *)
(*   N_q/D_q (nodal_mulpair) with N_q = q t (1 + t^2 e) + a^((q-1)/2) t^q    *)
(*   (EC_NODAL_MULPAIR_PRIME)                                                *)
(*   at a prime of a number field over q: a nonzero q-torsion point of E_1   *)
(*   has level e/(q - 1) and q/t^(q-1) == -a^((q-1)/2), and E_1[q] has at    *)
(*   most q points (EC_FILT_MULT_TORSION_LEVEL, EC_FILT_MULT_TORSION_CARD)   *)
(*   q = 2 by the 2-division cubic (EC_TWO_TORSION_KERNEL_CARD)              *)
(*   over Q-bar: EC_RESIDUE_TORSION_KERNEL_CARD,                             *)
(*   EC_TORSION_RESIDUE_NOT_ZERO_COMPONENT,                                  *)
(*   EC_TORSION_NOT_ZERO_COMPONENT_MULTIPLICATIVE (every prime l) and        *)
(*   EC_ZERO_COMPONENT_RESIDUE_TORSION_CARD (#E_0[q] = q)                    *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecmultvelu.ml";;
needs "Elliptic/formalgroup.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_echeightone_iface = !the_interface;;
let ellport_echeightone_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The multiplication law of the formal group (T + S)/(1 + a T S) of the     *)
(* nodal cubic y^2 = x^3 + a x^2: [n](t) = N_n/D_n with N_0 = 0, D_0 = 1,    *)
(* N_(n+1) = N_n + t D_n and D_(n+1) = D_n + a t N_n.                        *)
(* ------------------------------------------------------------------------- *)

let nodal_mulpair = define
 `(nodal_mulpair (k:A ring) a t 0 = (ring_0 k,ring_1 k)) /\
  (nodal_mulpair k a t (SUC n) =
        (ring_add k (FST(nodal_mulpair k a t n))
                    (ring_mul k t (SND(nodal_mulpair k a t n))),
         ring_add k (SND(nodal_mulpair k a t n))
          (ring_mul k a (ring_mul k t (FST(nodal_mulpair k a t n))))))`;;

(* ------------------------------------------------------------------------- *)
(* Congruence of formal group laws.                                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Ring homomorphisms applied coefficientwise to power series: compositions  *)
(* and the series w(t).                                                      *)
(* ------------------------------------------------------------------------- *)

let FGC_HOM_COMPOSE = prove
 (`!R1 R2 (h:A->B) (f:(1->num)->A) (g:(V->num)->A).
        ring_homomorphism(R1,R2) h /\ ring_powerseries R1 f /\
        g IN ring_carrier(powser_ring R1 (:V))
        ==> h o powser_compose R1 f g = powser_compose R2 (h o f) (h o g)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; powser_compose] THEN
  X_GEN_TAC `m:V->num` THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP RING_HOMOMORPHISM_SUM
      (ASSUME `ring_homomorphism(R1,R2) (h:A->B)`)) o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[COEFF_IN_CARRIER; SVC_POW_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(R1,R2) (h:A->B)`)) o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[COEFF_IN_CARRIER; SVC_POW_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THENL [REWRITE_TAC[COEFF; o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`; `(:V)`]
    RING_HOMOMORPHISM_POWSER_RINGS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`g:(V->num)->A`; `n:num`] o
             MATCH_MP RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o C AP_THM `m:V->num`) THEN
  REWRITE_TAC[o_THM]);;

let FGC_WSER_ITER_HOM = prove
 (`!R1 R2 (h:A->B) a b c n.
        ring_homomorphism(R1,R2) h /\
        a IN ring_carrier R1 /\ b IN ring_carrier R1 /\ c IN ring_carrier R1
        ==> h o ec_wser_iter R1 a b c n =
            ec_wser_iter R2 (h a) (h b) (h c) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ec_wser_iter] THENL
   [REWRITE_TAC[MATCH_MP ECFBASE_POLY_01
                 (ASSUME `ring_homomorphism(R1,R2) (h:A->B)`)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`; `(:1)`]
    RING_HOMOMORPHISM_POWSER_RINGS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`powser_ring (R1:A ring) (:1)`; `powser_ring (R2:B ring) (:1)`;
    `\p:(1->num)->A. (h:A->B) o p`;
    `poly_const R1 a:(1->num)->A`; `poly_const R1 b:(1->num)->A`;
    `poly_const R1 c:(1->num)->A`; `poly_var R1 one:(1->num)->A`;
    `ec_wser_iter (R1:A ring) a b c n`] SVW_TSFORM_HOM)) THEN
  ASM_SIMP_TAC[POWSER_CONST; POWSER_VAR_UNIV; SVW_ITER_IN_CARRIER] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`]
                 POLY_COMPOSE_HOMOMORPHISM_CONST;
               ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`]
                 POLY_COMPOSE_HOMOMORPHISM_VAR]);;

let FGC_WSER_HOM = prove
 (`!R1 R2 (h:A->B) a b c.
        ring_homomorphism(R1,R2) h /\
        a IN ring_carrier R1 /\ b IN ring_carrier R1 /\ c IN ring_carrier R1
        ==> h o ec_wser R1 a b c = ec_wser R2 (h a) (h b) (h c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_wser; FUN_EQ_THM; o_THM] THEN
  X_GEN_TAC `m:1->num` THEN
  MP_TAC(SPECL [`R1:A ring`; `R2:B ring`; `h:A->B`; `a:A`; `b:A`; `c:A`;
                `(m:1->num) one`] FGC_WSER_ITER_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o C AP_THM `m:1->num`) THEN REWRITE_TAC[o_THM]);;

let FGC_SLOPE_HOM = prove
 (`!R1 R2 (h:A->B) a b c.
        ring_homomorphism(R1,R2) h /\
        a IN ring_carrier R1 /\ b IN ring_carrier R1 /\ c IN ring_carrier R1
        ==> h o ec_fgl_slope R1 a b c = ec_fgl_slope R2 (h a) (h b) (h c)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_fgl_slope; FUN_EQ_THM; o_THM] THEN
  X_GEN_TAC `m:num->num` THEN COND_CASES_TAC THEN
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
               (ASSUME `ring_homomorphism(R1,R2) (h:A->B)`)] THEN
  MP_TAC(SPECL [`R1:A ring`; `R2:B ring`; `h:A->B`; `a:A`; `b:A`; `c:A`]
    FGC_WSER_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[COEFF; o_THM]);;

let FGC_COMPOSE_VAR_HOM = prove
 (`!R1 R2 (h:A->B) a b c (v:V).
        ring_homomorphism(R1,R2) h /\
        a IN ring_carrier R1 /\ b IN ring_carrier R1 /\ c IN ring_carrier R1
        ==> h o powser_compose R1 (ec_wser R1 a b c) (poly_var R1 v) =
            powser_compose R2 (ec_wser R2 (h a) (h b) (h c)) (poly_var R2 v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`;
                 `ec_wser (R1:A ring) a b c`; `poly_var (R1:A ring) (v:V)`]
    FGC_HOM_COMPOSE) THEN
  ASM_SIMP_TAC[SVF_WSER_POWERSERIES; POWSER_VAR_UNIV] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`R1:A ring`; `R2:B ring`; `h:A->B`; `a:A`; `b:A`; `c:A`]
    FGC_WSER_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MATCH_MP POLY_COMPOSE_HOMOMORPHISM_VAR
               (ASSUME `ring_homomorphism(R1,R2) (h:A->B)`)]);;

(* ------------------------------------------------------------------------- *)
(* The formal group law commutes with ring homomorphisms (coefficientwise).  *)
(* FGC_PUSH_TAC hth, on a goal f tm = tm', pushes the power series map of    *)
(* hth through tm (RING_HOMOMORPHISM_IMAGE_RULE) and adds the resulting      *)
(* equation as an antecedent; carrier facts not among the assumptions        *)
(* become antecedents too.                                                   *)
(* ------------------------------------------------------------------------- *)

let FGC_PUSH_TAC (hth:thm) : tactic =
  fun (asl,w) ->
    let th = BETA_RULE(RING_HOMOMORPHISM_IMAGE_RULE hth (rand(lhs w))) in
    let asms = map (concl o snd) asl in
    let hs = filter (fun t -> not(mem t asms)) (hyp th) in
    MP_TAC(itlist DISCH hs th) (asl,w);;

let FGC_FGL_HOM = prove
 (`!R1 R2 (h:A->B) a b c.
        ring_homomorphism(R1,R2) h /\
        a IN ring_carrier R1 /\ b IN ring_carrier R1 /\ c IN ring_carrier R1
        ==> h o ec_fgl_icept R1 a b c = ec_fgl_icept R2 (h a) (h b) (h c) /\
            h o ec_fgl_lead R1 a b c = ec_fgl_lead R2 (h a) (h b) (h c) /\
            h o ec_fgl_next R1 a b c = ec_fgl_next R2 (h a) (h b) (h c) /\
            h o ec_fgl R1 a b c = ec_fgl R2 (h a) (h b) (h c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`; `(:num)`]
    RING_HOMOMORPHISM_POWSER_RINGS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier R1 /\ b IN ring_carrier R1 /\ c IN ring_carrier R1`
  MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(MATCH_MP SVF_ATOMS th) THEN
    STRIP_ASSUME_TAC(MATCH_MP SVF_ICEPT th) THEN
    STRIP_ASSUME_TAC(MATCH_MP SVF_LEAD th) THEN
    ASSUME_TAC(MATCH_MP SVF_NEXT th)) THEN
  RULE_ASSUM_TAC(fun th -> try MATCH_MP SVF_R01_R th with Failure _ -> th) THEN
  MP_TAC(SPECL [`R1:A ring`; `R2:B ring`; `h:A->B`; `a:A`; `b:A`; `c:A`]
    FGC_SLOPE_HOM) THEN
  MP_TAC(ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`; `a:A`; `b:A`; `c:A`;
                 `0`] FGC_COMPOSE_VAR_HOM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(h:A->B)(ring_mul R1 (ring_of_num R1 2) b) =
    ring_mul R2 (ring_of_num R2 2) (h b) /\
    h(ring_mul R1 (ring_of_num R1 3) c) =
    ring_mul R2 (ring_of_num R2 3) (h c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(R1,R2) (h:A->B)`);
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
                  (ASSUME `ring_homomorphism(R1,R2) (h:A->B)`);
                 RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `h o poly_var R1 0 = poly_var R2 0 /\
    h o poly_var R1 1 = poly_var R2 1 /\
    h o (poly_const R1 a:(num->num)->A) = poly_const R2 ((h:A->B) a) /\
    h o (poly_const R1 b:(num->num)->A) = poly_const R2 (h b) /\
    h o (poly_const R1 c:(num->num)->A) = poly_const R2 (h c) /\
    h o (poly_const R1 (ring_mul R1 (ring_of_num R1 2) b):(num->num)->A) =
    poly_const R2 (ring_mul R2 (ring_of_num R2 2) (h b)) /\
    h o (poly_const R1 (ring_mul R1 (ring_of_num R1 3) c):(num->num)->A) =
    poly_const R2 (ring_mul R2 (ring_of_num R2 3) (h c))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`]
                   POLY_COMPOSE_HOMOMORPHISM_CONST;
                 ISPECL [`R1:A ring`; `R2:B ring`; `h:A->B`]
                   POLY_COMPOSE_HOMOMORPHISM_VAR;
                 RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `h o ec_fgl_icept R1 a b c = ec_fgl_icept R2 ((h:A->B) a) (h b) (h c)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_fgl_icept] THEN
    FGC_PUSH_TAC (ASSUME
     `ring_homomorphism(powser_ring R1 (:num),powser_ring R2 (:num))
                       (\p. (h:A->B) o p)`) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `h o ec_fgl_lead R1 a b c = ec_fgl_lead R2 ((h:A->B) a) (h b) (h c)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_fgl_lead] THEN
    FGC_PUSH_TAC (ASSUME
     `ring_homomorphism(powser_ring R1 (:num),powser_ring R2 (:num))
                       (\p. (h:A->B) o p)`) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `h o ec_fgl_next R1 a b c = ec_fgl_next R2 ((h:A->B) a) (h b) (h c)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_fgl_next] THEN
    FGC_PUSH_TAC (ASSUME
     `ring_homomorphism(powser_ring R1 (:num),powser_ring R2 (:num))
                       (\p. (h:A->B) o p)`) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `h o ring_inv (powser_ring R1 (:num)) (ec_fgl_lead R1 a b c) =
    ring_inv (powser_ring R2 (:num))
             (ec_fgl_lead R2 ((h:A->B) a) (h b) (h c))`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `ec_fgl_lead R1 a b (c:A)` (MATCH_MP RING_HOMOMORPHISM_INV
      (ASSUME `ring_homomorphism(powser_ring R1 (:num),powser_ring R2 (:num))
                                (\p. (h:A->B) o p)`))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_fgl; ring_div] THEN
  FGC_PUSH_TAC (ASSUME
   `ring_homomorphism(powser_ring R1 (:num),powser_ring R2 (:num))
                     (\p. (h:A->B) o p)`) THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Congruence of formal group laws: the formal group law of a subring is     *)
(* that of the ring, an S-submodule J of S is an ideal of the subring, and   *)
(* the quotient map by J identifies the laws for b, c and b', c'.            *)
(* ------------------------------------------------------------------------- *)

let FGC_FGL_SUBRING = prove
 (`!(k:A ring) S a b c.
        S subring_of k /\ a IN S /\ b IN S /\ c IN S
        ==> ec_fgl (subring_generated k S) a b c = ec_fgl k a b c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated (k:A ring) S`; `k:A ring`; `\x:A. x`;
                 `a:A`; `b:A`; `c:A`] FGC_FGL_HOM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INCLUSION;
               CARRIER_SUBRING_GENERATED_SUBRING] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  REWRITE_TAC[o_DEF; ETA_AX]);;

let FGC_SUBRING_IDEAL = prove
 (`!(k:A ring) S J.
        S subring_of k /\ J SUBSET S /\ ring_0 k IN J /\
        (!x y. x IN J /\ y IN J ==> ring_add k x y IN J) /\
        (!x y. x IN S /\ y IN J ==> ring_mul k x y IN J)
        ==> ring_ideal (subring_generated k S) J`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ring_ideal; CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_neg k x = ring_mul k (ring_neg k (ring_1 k)) (x:A)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_1];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_NEG; IN_SUBRING_1]]);;

let EC_FGL_CONGRUENCE = prove
 (`!(k:A ring) S J a b c b' c' (m:num->num).
        S subring_of k /\ J SUBSET S /\ ring_0 k IN J /\
        (!x y. x IN J /\ y IN J ==> ring_add k x y IN J) /\
        (!x y. x IN S /\ y IN J ==> ring_mul k x y IN J) /\
        a IN S /\ b IN S /\ c IN S /\ b' IN S /\ c' IN S /\
        ring_sub k b b' IN J /\ ring_sub k c c' IN J
        ==> ring_sub k (ec_fgl k a b c m) (ec_fgl k a b' c' m) IN J`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `S:A->bool`;
                 `m:num->num`] EC_FGL_INTEGRAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b':A`; `c':A`; `S:A->bool`;
                 `m:num->num`] EC_FGL_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `S:A->bool`; `J:A->bool`] FGC_SUBRING_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `S:A->bool`; `a:A`; `b:A`; `c:A`]
    FGC_FGL_SUBRING) THEN
  MP_TAC(ISPECL [`k:A ring`; `S:A->bool`; `a:A`; `b':A`; `c':A`]
    FGC_FGL_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST_ALL_TAC o SYM)) THEN
  ABBREV_TAC `R1 = subring_generated (k:A ring) S` THEN
  SUBGOAL_THEN `ring_carrier R1 = (S:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "R1" THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub R1 = ring_sub (k:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "R1" THEN REWRITE_TAC[RING_SUB_SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R1:A ring`; `J:A->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_coset R1 J b = ring_coset R1 J (b':A) /\
    ring_coset R1 J c = ring_coset R1 J (c':A)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_COSET_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset R1 J o ec_fgl R1 a b c =
    ring_coset R1 J o ec_fgl R1 a b' (c':A)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`R1:A ring`; `quotient_ring (R1:A ring) J`;
                   `ring_coset (R1:A ring) J`; `a:A`; `b:A`; `c:A`]
      FGC_FGL_HOM) THEN
    MP_TAC(ISPECL [`R1:A ring`; `quotient_ring (R1:A ring) J`;
                   `ring_coset (R1:A ring) J`; `a:A`; `b':A`; `c':A`]
      FGC_FGL_HOM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
    DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN REFL_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `m:num->num`) THEN REWRITE_TAC[o_THM] THEN
  ASM_SIMP_TAC[RING_COSET_EQ]);;

(* ------------------------------------------------------------------------- *)
(* At a prime of a number field: the truncations of the two laws differ by   *)
(* P^(r + 3 mu) at points of P^mu (the laws agree in degrees <= 2).          *)
(* ------------------------------------------------------------------------- *)

let FGC_POLY_EVALUATE_PMULT = prove
 (`!(k:A ring) P (p:(V->num)->A) s x r N mu.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        p IN ring_carrier(poly_ring k s) /\ (!m. nf_pmult k P r (p m)) /\
        (!m. ~(p m = ring_0 k) ==> N <= monomial_deg m) /\
        (!i. i IN s ==> nf_pmult k P mu (x i))
        ==> nf_pmult k P (r + N * mu) (poly_evaluate k p x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_evaluate; poly_extend; I_THM] THEN
  MATCH_MP_TAC SVV_RING_SUM_PMULT THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(V->num)->A`; `s:V->bool`; `m:V->num`]
    SVV_POLY_MONOMIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NF_PMULT_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NF_PMULT_MONO THEN
  EXISTS_TAC `monomial_deg (m:V->num) * mu` THEN
  ASM_SIMP_TAC[LE_MULT_RCANCEL] THEN
  REWRITE_TAC[monomial_deg; GSYM NSUM_RMUL] THEN
  MATCH_MP_TAC SVV_RING_PRODUCT_PMULT THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC NF_PMULT_POW THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]);;

let EC_FGL_EVAL_CONGRUENCE = prove
 (`!(k:A ring) P a b c b' c' r N mu t1 t2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        nf_pint k P b' /\ nf_pint k P c' /\
        nf_pmult k P r (ring_sub k b b') /\ nf_pmult k P r (ring_sub k c c') /\
        nf_pmult k P mu t1 /\ nf_pmult k P mu t2
        ==> nf_pmult k P (r + 3 * mu)
             (ring_sub k (ec_fgl_eval k a b c N t1 t2)
                         (ec_fgl_eval k a b' c' N t1 t2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
    b' IN ring_carrier k /\ c' IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[nf_pint]; ALL_TAC] THEN
  MP_TAC(GEN_REWRITE_RULE I [RIGHT_FORALL_IMP_THM] (ISPECL
   [`k:A ring`; `{x:A | nf_pint k P x}`; `{x:A | nf_pmult k P r x}`;
    `a:A`; `b:A`; `c:A`; `b':A`; `c':A`] EC_FGL_CONGRUENCE)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SVB_PINT_SUBRING; IN_ELIM_THM; SUBSET; NF_PMULT_ZERO;
                 NF_PMULT_ADD] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [REWRITE_TAC[GSYM NF_PMULT_0] THEN MATCH_MP_TAC NF_PMULT_MONO THEN
      EXISTS_TAC `r:num` THEN ASM_REWRITE_TAC[LE_0];
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `0`; `r:num`; `x:A`; `y:A`]
        NF_PMULT_MUL) THEN
      ASM_REWRITE_TAC[ADD_CLAUSES; NF_PMULT_0]];
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] EC_FGL_LOW) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b':A`; `c':A`] EC_FGL_LOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[SVC_TRUNC_EQ] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] SVF_FGL) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b':A`; `c':A`] SVF_FGL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_fgl_eval] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `ec_fgl (k:A ring) a b c`;
                 `{0,1}:num->bool`] POWSER_TRUNC_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `ec_fgl (k:A ring) a b' c'`;
                 `{0,1}:num->bool`] POWSER_TRUNC_IN_CARRIER) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
    `poly_sub k (powser_trunc k N (ec_fgl k a b c))
                (powser_trunc k N (ec_fgl (k:A ring) a b' c'))`;
    `{0,1}:num->bool`; `\i:num. if i = 0 then t1 else (t2:A)`;
    `r:num`; `3`; `mu:num`] FGC_POLY_EVALUATE_PMULT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SVA_POLY_RING_ADD_SUB] THEN
    REWRITE_TAC[poly_sub; powser_trunc] THEN
    SUBGOAL_THEN
     `!m. ec_fgl k a b c m IN ring_carrier k /\
          ec_fgl k a b' c' m IN ring_carrier (k:A ring)`
    ASSUME_TAC THENL [ASM_SMT_TAC[POWSER_MONOMIAL_IN_CARRIER]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `m:num->num` THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_0; NF_PMULT_ZERO];
      X_GEN_TAC `m:num->num` THEN
      ASM_CASES_TAC `monomial_deg(m:num->num) <= 2` THENL
       [ALL_TAC; ASM_ARITH_TAC] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_SUB_REFL; RING_0];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    MATCH_MP_TAC POLY_EVALUATE_SUB THEN
    ASM_SMT_TAC[SVA_POLY_RING_POLYNOMIAL]]);;

(* ------------------------------------------------------------------------- *)
(* The formal group of the nodal cubic.                                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The third point of a chord or tangent through two points with slopes      *)
(* m1, m2 from the node (x = m^2 - a, y = m x).                              *)
(* ------------------------------------------------------------------------- *)

let NOD_THIRD_POLY = prove
 (`!(f:A ring) a m1 m2 l.
        a IN ring_carrier f /\ m1 IN ring_carrier f /\
        m2 IN ring_carrier f /\ l IN ring_carrier f /\
        ring_mul f l (ring_add f m1 m2) =
        ring_sub f (ring_add f (ring_pow f m1 2)
                      (ring_add f (ring_mul f m1 m2) (ring_pow f m2 2))) a
        ==> ring_mul f
             (ring_sub f
               (ring_add f (ring_pow f l 2) (ring_mul f (ring_0 f) l))
               (ring_add f a (ring_add f (ring_sub f (ring_pow f m1 2) a)
                                         (ring_sub f (ring_pow f m2 2) a))))
             (ring_pow f (ring_add f m1 m2) 2) =
            ring_mul f (ring_sub f (ring_pow f m1 2) a)
                       (ring_sub f (ring_pow f m2 2) a) /\
            ring_mul f
             (ring_sub f
               (ring_neg f
                 (ring_add f
                   (ring_mul f (ring_add f l (ring_0 f))
                     (ring_sub f
                       (ring_add f (ring_pow f l 2) (ring_mul f (ring_0 f) l))
                       (ring_add f a
                         (ring_add f (ring_sub f (ring_pow f m1 2) a)
                                     (ring_sub f (ring_pow f m2 2) a)))))
                   (ring_sub f
                     (ring_mul f m1 (ring_sub f (ring_pow f m1 2) a))
                     (ring_mul f l (ring_sub f (ring_pow f m1 2) a)))))
               (ring_0 f))
             (ring_pow f (ring_add f m1 m2) 3) =
            ring_mul f (ring_add f (ring_mul f m1 m2) a)
              (ring_mul f (ring_sub f (ring_pow f m1 2) a)
                          (ring_sub f (ring_pow f m2 2) a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  UNDISCH_TAC
   `ring_mul f l (ring_add f m1 m2) =
    ring_sub f (ring_add f (ring_pow f m1 2)
                  (ring_add f (ring_mul f m1 m2) (ring_pow f m2 2)))
               (a:A)` THEN
  RING_TAC);;

let NOD_DIV_STEP = prove
 (`!(f:A ring) x y s c w.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        s IN ring_carrier f /\ c IN ring_carrier f /\ w IN ring_carrier f /\
        ring_mul f x (ring_pow f s 2) = w /\
        ring_mul f y (ring_pow f s 3) = ring_mul f c w /\
        ~(s = ring_0 f) /\ ~(c = ring_0 f) /\ ~(w = ring_0 f)
        ==> ring_div f x y = ring_div f s c`,
  FIELD_TAC);;

let NOD_THIRD = prove
 (`!(f:A ring) a m1 m2 l.
        field f /\ a IN ring_carrier f /\ m1 IN ring_carrier f /\
        m2 IN ring_carrier f /\ l IN ring_carrier f /\
        ring_mul f l (ring_add f m1 m2) =
        ring_sub f (ring_add f (ring_pow f m1 2)
                      (ring_add f (ring_mul f m1 m2) (ring_pow f m2 2))) a /\
        ~(ring_add f m1 m2 = ring_0 f) /\
        ~(ring_add f (ring_mul f m1 m2) a = ring_0 f) /\
        ~(ring_sub f (ring_pow f m1 2) a = ring_0 f) /\
        ~(ring_sub f (ring_pow f m2 2) a = ring_0 f)
        ==> nf_ec_tcoord f
             (let x3 = ring_sub f
                        (ring_add f (ring_pow f l 2) (ring_mul f (ring_0 f) l))
                        (ring_add f a
                          (ring_add f (ring_sub f (ring_pow f m1 2) a)
                                      (ring_sub f (ring_pow f m2 2) a))) in
              let y3 = ring_sub f
                        (ring_neg f
                          (ring_add f (ring_mul f (ring_add f l (ring_0 f)) x3)
                            (ring_sub f
                              (ring_mul f m1 (ring_sub f (ring_pow f m1 2) a))
                              (ring_mul f l
                                (ring_sub f (ring_pow f m1 2) a)))))
                        (ring_0 f) in
              SOME(x3,y3)) =
            ring_div f (ring_add f m1 m2)
                       (ring_add f (ring_mul f m1 m2) a)`,
  REPEAT STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[nf_ec_tcoord] THEN MATCH_MP_TAC NOD_DIV_STEP THEN
  EXISTS_TAC `ring_mul f (ring_sub f (ring_pow f m1 2) a)
                         (ring_sub f (ring_pow f m2 2) a):A` THEN
  MP_TAC(SPECL [`f:A ring`; `a:A`; `m1:A`; `m2:A`; `l:A`]
    NOD_THIRD_POLY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_SUB; RING_POW] THEN
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

let NOD_CHORD_SLOPE = prove
 (`!(f:A ring) a m1 m2.
        field f /\ a IN ring_carrier f /\ m1 IN ring_carrier f /\
        m2 IN ring_carrier f /\
        ~(m1 = m2) /\ ~(ring_add f m1 m2 = ring_0 f)
        ==> ring_mul f
             (ring_div f
               (ring_sub f (ring_mul f m2 (ring_sub f (ring_pow f m2 2) a))
                           (ring_mul f m1 (ring_sub f (ring_pow f m1 2) a)))
               (ring_sub f (ring_sub f (ring_pow f m2 2) a)
                           (ring_sub f (ring_pow f m1 2) a)))
             (ring_add f m1 m2) =
            ring_sub f (ring_add f (ring_pow f m1 2)
                         (ring_add f (ring_mul f m1 m2) (ring_pow f m2 2))) a`,
  FIELD_TAC);;

let NOD_TANGENT_CANCEL = prove
 (`!(f:A ring) a m l.
        integral_domain f /\ a IN ring_carrier f /\ m IN ring_carrier f /\
        l IN ring_carrier f /\
        ~(ring_sub f (ring_pow f m 2) a = ring_0 f) /\
        ring_mul f l
          (ring_add f
            (ring_mul f (ring_of_num f 2)
              (ring_mul f m (ring_sub f (ring_pow f m 2) a)))
            (ring_add f
              (ring_mul f (ring_0 f) (ring_sub f (ring_pow f m 2) a))
              (ring_0 f))) =
        ring_sub f
          (ring_add f
            (ring_mul f (ring_of_num f 3)
              (ring_pow f (ring_sub f (ring_pow f m 2) a) 2))
            (ring_add f
              (ring_mul f (ring_of_num f 2)
                (ring_mul f a (ring_sub f (ring_pow f m 2) a)))
              (ring_0 f)))
          (ring_mul f (ring_0 f)
            (ring_mul f m (ring_sub f (ring_pow f m 2) a)))
        ==> ring_mul f l (ring_add f m m) =
            ring_sub f (ring_add f (ring_pow f m 2)
                         (ring_add f (ring_mul f m m) (ring_pow f m 2))) a`,
  REPEAT GEN_TAC THEN CONV_TAC INTEGRAL_DOMAIN_RULE);;

let NOD_TANGENT_SLOPE = prove
 (`!(f:A ring) a m.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a IN ring_carrier f /\ m IN ring_carrier f /\
        ~(m = ring_0 f) /\ ~(ring_sub f (ring_pow f m 2) a = ring_0 f)
        ==> ring_mul f
             (ring_div f
               (ring_sub f
                 (ring_add f
                   (ring_mul f (ring_of_num f 3)
                     (ring_pow f (ring_sub f (ring_pow f m 2) a) 2))
                   (ring_add f
                     (ring_mul f (ring_of_num f 2)
                       (ring_mul f a (ring_sub f (ring_pow f m 2) a)))
                     (ring_0 f)))
                 (ring_mul f (ring_0 f)
                   (ring_mul f m (ring_sub f (ring_pow f m 2) a))))
               (ring_add f
                 (ring_mul f (ring_of_num f 2)
                   (ring_mul f m (ring_sub f (ring_pow f m 2) a)))
                 (ring_add f
                   (ring_mul f (ring_0 f) (ring_sub f (ring_pow f m 2) a))
                   (ring_0 f))))
             (ring_add f m m) =
            ring_sub f (ring_add f (ring_pow f m 2)
                         (ring_add f (ring_mul f m m) (ring_pow f m 2))) a`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NOD_TANGENT_CANCEL THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  MATCH_MP_TAC FIELD_DIV_RMUL THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `m:A`; `ring_sub f (ring_pow f m 2) a:A`]
   (INTEGRAL_DOMAIN_RULE
    `!(f:A ring) m x.
        integral_domain f /\ m IN ring_carrier f /\ x IN ring_carrier f /\
        ~(ring_of_num f 2 = ring_0 f) /\ ~(m = ring_0 f) /\ ~(x = ring_0 f)
        ==> ~(ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f m x))
                (ring_add f (ring_mul f (ring_0 f) x) (ring_0 f)) =
              ring_0 f)`)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN RING_CARRIER_TAC;
    REWRITE_TAC[]]);;

let NOD_X_EQ = prove
 (`!(f:A ring) a m1 m2.
        integral_domain f /\ a IN ring_carrier f /\ m1 IN ring_carrier f /\
        m2 IN ring_carrier f
        ==> (ring_sub f (ring_pow f m1 2) a =
             ring_sub f (ring_pow f m2 2) a <=>
             m1 = m2 \/ ring_add f m1 m2 = ring_0 f)`,
  REPEAT GEN_TAC THEN CONV_TAC INTEGRAL_DOMAIN_RULE);;

let NOD_Y_NEG = prove
 (`!(f:A ring) a m1 m2.
        a IN ring_carrier f /\ m1 IN ring_carrier f /\
        m2 IN ring_carrier f /\ ring_add f m1 m2 = ring_0 f
        ==> ring_add f (ring_mul f m1 (ring_sub f (ring_pow f m1 2) a))
             (ring_add f (ring_mul f m2 (ring_sub f (ring_pow f m2 2) a))
               (ring_add f
                 (ring_mul f (ring_0 f) (ring_sub f (ring_pow f m2 2) a))
                 (ring_0 f))) =
            ring_0 f`,
  REPEAT GEN_TAC THEN CONV_TAC RING_RULE);;

let NOD_Y_DOUBLE = prove
 (`!(f:A ring) a m.
        integral_domain f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a IN ring_carrier f /\ m IN ring_carrier f /\
        ~(m = ring_0 f) /\ ~(ring_sub f (ring_pow f m 2) a = ring_0 f)
        ==> ~(ring_add f (ring_mul f m (ring_sub f (ring_pow f m 2) a))
               (ring_add f (ring_mul f m (ring_sub f (ring_pow f m 2) a))
                 (ring_add f
                   (ring_mul f (ring_0 f) (ring_sub f (ring_pow f m 2) a))
                   (ring_0 f))) =
              ring_0 f)`,
  REPEAT GEN_TAC THEN CONV_TAC INTEGRAL_DOMAIN_RULE);;

let NOD_ADD_SOME = prove
 (`!(f:A ring) a m1 m2.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a IN ring_carrier f /\ m1 IN ring_carrier f /\
        m2 IN ring_carrier f /\
        ~(m1 = ring_0 f) /\ ~(m2 = ring_0 f) /\
        ~(ring_sub f (ring_pow f m1 2) a = ring_0 f) /\
        ~(ring_sub f (ring_pow f m2 2) a = ring_0 f) /\
        ~(ring_add f (ring_mul f m1 m2) a = ring_0 f)
        ==> nf_ec_tcoord f
             (ec_add(f,ring_0 f,a,ring_0 f,ring_0 f,ring_0 f)
               (SOME(ring_sub f (ring_pow f m1 2) a,
                     ring_mul f m1 (ring_sub f (ring_pow f m1 2) a)))
               (SOME(ring_sub f (ring_pow f m2 2) a,
                     ring_mul f m2 (ring_sub f (ring_pow f m2 2) a)))) =
            ring_div f (ring_add f m1 m2)
                       (ring_add f (ring_mul f m1 m2) a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  REWRITE_TAC[ec_add] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `m1:A`; `m2:A`] NOD_X_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `ring_add f m1 m2 = ring_0 f:A` THENL
   [MP_TAC(ISPECL [`f:A ring`; `a:A`; `m1:A`; `m2:A`] NOD_Y_NEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[nf_ec_tcoord; ring_div] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `m1:A = m2` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    MP_TAC(ISPECL [`f:A ring`; `a:A`; `m1:A`] NOD_Y_DOUBLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    MATCH_MP_TAC NOD_THIRD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NOD_TANGENT_SLOPE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    MATCH_MP_TAC NOD_THIRD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NOD_CHORD_SLOPE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The points Q(u) in the parameter t = x / y = u, and the sum               *)
(* t(Q(u) + Q(t)) = (u + t) / (1 + a u t).                                   *)
(* ------------------------------------------------------------------------- *)

let NOD_INV_X = prove
 (`!(f:A ring) a u.
        field f /\ a IN ring_carrier f /\ u IN ring_carrier f /\
        ~(u = ring_0 f) /\
        ~(ring_sub f (ring_1 f) (ring_mul f a (ring_pow f u 2)) = ring_0 f)
        ==> ~(ring_sub f (ring_pow f (ring_inv f u) 2) a = ring_0 f)`,
  FIELD_TAC);;

let NOD_INV_C = prove
 (`!(f:A ring) a u t.
        field f /\ a IN ring_carrier f /\ u IN ring_carrier f /\
        t IN ring_carrier f /\ ~(u = ring_0 f) /\ ~(t = ring_0 f) /\
        ~(ring_add f (ring_1 f) (ring_mul f a (ring_mul f u t)) = ring_0 f)
        ==> ~(ring_add f (ring_mul f (ring_inv f u) (ring_inv f t)) a =
              ring_0 f)`,
  FIELD_TAC);;

let NOD_INV_DIV = prove
 (`!(f:A ring) a u t.
        field f /\ a IN ring_carrier f /\ u IN ring_carrier f /\
        t IN ring_carrier f /\ ~(u = ring_0 f) /\ ~(t = ring_0 f) /\
        ~(ring_add f (ring_1 f) (ring_mul f a (ring_mul f u t)) = ring_0 f)
        ==> ring_div f (ring_add f (ring_inv f u) (ring_inv f t))
                       (ring_add f (ring_mul f (ring_inv f u) (ring_inv f t))
                                   a) =
            ring_div f (ring_add f u t)
              (ring_add f (ring_1 f) (ring_mul f a (ring_mul f u t)))`,
  FIELD_TAC);;

let NOD_INV_T = prove
 (`!(f:A ring) a u.
        field f /\ a IN ring_carrier f /\ u IN ring_carrier f /\
        ~(u = ring_0 f) /\
        ~(ring_sub f (ring_1 f) (ring_mul f a (ring_pow f u 2)) = ring_0 f)
        ==> ring_div f (ring_sub f (ring_pow f (ring_inv f u) 2) a)
                       (ring_mul f (ring_inv f u)
                          (ring_sub f (ring_pow f (ring_inv f u) 2) a)) = u`,
  FIELD_TAC);;

let NOD_INV_Y = prove
 (`!(f:A ring) a u.
        field f /\ a IN ring_carrier f /\ u IN ring_carrier f /\
        ~(u = ring_0 f) /\
        ~(ring_sub f (ring_1 f) (ring_mul f a (ring_pow f u 2)) = ring_0 f)
        ==> ring_inv f (ring_mul f (ring_inv f u)
                          (ring_sub f (ring_pow f (ring_inv f u) 2) a)) =
            ring_mul f (ring_pow f u 3)
              (ring_inv f (ring_sub f (ring_1 f)
                             (ring_mul f a (ring_pow f u 2))))`,
  FIELD_TAC);;

let NOD_TCOORD_PT = prove
 (`!(f:A ring) a u.
        field f /\ a IN ring_carrier f /\ u IN ring_carrier f /\
        ~(ring_sub f (ring_1 f) (ring_mul f a (ring_pow f u 2)) = ring_0 f)
        ==> nf_ec_tcoord f
             (if u = ring_0 f then NONE
              else SOME(ring_sub f (ring_pow f (ring_inv f u) 2) a,
                        ring_mul f (ring_inv f u)
                          (ring_sub f (ring_pow f (ring_inv f u) 2) a))) =
            u`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[nf_ec_tcoord] THEN MATCH_MP_TAC NOD_INV_T THEN
  ASM_REWRITE_TAC[]);;

let NOD_CURVE_PT = prove
 (`!(f:A ring) a u.
        a IN ring_carrier f /\ u IN ring_carrier f
        ==> ec_curve(f,ring_0 f,a,ring_0 f,ring_0 f,ring_0 f)
             (if u = ring_0 f then NONE
              else SOME(ring_sub f (ring_pow f (ring_inv f u) 2) a,
                        ring_mul f (ring_inv f u)
                          (ring_sub f (ring_pow f (ring_inv f u) 2) a)))`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[ec_curve] THEN
  SUBGOAL_THEN `ring_inv f (u:A) IN ring_carrier f` MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv f (u:A)`,`m:A`) THEN GEN_TAC THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_TAC]);;

let NOD_ADD_TCOORD = prove
 (`!(f:A ring) a u t.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a IN ring_carrier f /\ u IN ring_carrier f /\ t IN ring_carrier f /\
        ~(ring_sub f (ring_1 f) (ring_mul f a (ring_pow f u 2)) = ring_0 f) /\
        ~(ring_sub f (ring_1 f) (ring_mul f a (ring_pow f t 2)) = ring_0 f) /\
        ~(ring_add f (ring_1 f) (ring_mul f a (ring_mul f u t)) = ring_0 f)
        ==> nf_ec_tcoord f
             (ec_add(f,ring_0 f,a,ring_0 f,ring_0 f,ring_0 f)
               (if u = ring_0 f then NONE
                else SOME(ring_sub f (ring_pow f (ring_inv f u) 2) a,
                          ring_mul f (ring_inv f u)
                            (ring_sub f (ring_pow f (ring_inv f u) 2) a)))
               (if t = ring_0 f then NONE
                else SOME(ring_sub f (ring_pow f (ring_inv f t) 2) a,
                          ring_mul f (ring_inv f t)
                            (ring_sub f (ring_pow f (ring_inv f t) 2) a)))) =
            ring_div f (ring_add f u t)
              (ring_add f (ring_1 f) (ring_mul f a (ring_mul f u t)))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `u:A = ring_0 f` THENL
   [ASM_REWRITE_TAC[ec_add] THEN
    ASM_SIMP_TAC[NOD_TCOORD_PT; RING_ADD_LZERO; RING_MUL_LZERO;
                 RING_MUL_RZERO; RING_ADD_RZERO; RING_1; RING_DIV_1];
    ALL_TAC] THEN
  ASM_CASES_TAC `t:A = ring_0 f` THENL
   [ASM_REWRITE_TAC[ec_add] THEN
    ASM_SIMP_TAC[nf_ec_tcoord; NOD_INV_T; RING_ADD_RZERO; RING_MUL_LZERO;
                 RING_MUL_RZERO; RING_1; RING_DIV_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `ring_inv f u:A`; `ring_inv f t:A`]
    NOD_ADD_SOME) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; NOD_INV_X; NOD_INV_C];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC NOD_INV_DIV THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* At a prime of a number field: Q(u) lies in E_mu for u in P^mu, and        *)
(* the truncated formal group law of the nodal cubic.                        *)
(* ------------------------------------------------------------------------- *)

let NOD_POINT_FILT = prove
 (`!(k:A ring) P a mu u.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 1 <= mu /\
        nf_pint k P a /\ nf_pmult k P mu u
        ==> ~(ring_sub k (ring_1 k) (ring_mul k a (ring_pow k u 2)) =
              ring_0 k) /\
            ec_curve(k,ring_0 k,a,ring_0 k,ring_0 k,ring_0 k)
             (if u = ring_0 k then NONE
              else SOME(ring_sub k (ring_pow k (ring_inv k u) 2) a,
                        ring_mul k (ring_inv k u)
                          (ring_sub k (ring_pow k (ring_inv k u) 2) a))) /\
            nf_ec_filt k P mu
             (if u = ring_0 k then NONE
              else SOME(ring_sub k (ring_pow k (ring_inv k u) 2) a,
                        ring_mul k (ring_inv k u)
                          (ring_sub k (ring_pow k (ring_inv k u) 2) a)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (u:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[nf_pint; nf_pmult]; ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P 1 (ring_mul k a (ring_pow k u 2):A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `0 + 2 * (mu:num)` THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NF_PMULT_MUL THEN ASM_REWRITE_TAC[NF_PMULT_0] THEN
    MATCH_MP_TAC NF_PMULT_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `ring_neg k (ring_mul k a (ring_pow k u 2)):A`]
    NF_PMULT_ONE_ADD) THEN
  ASM_SIMP_TAC[NF_PMULT_NEG; GSYM ring_sub] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `ring_sub k (ring_1 k) (ring_mul k a (ring_pow k u 2)):A`]
    NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[NOD_CURVE_PT] THEN
  COND_CASES_TAC THEN REWRITE_TAC[nf_ec_filt] THEN
  SUBGOAL_THEN
   `ring_inv k (u:A) IN ring_carrier k /\
    ring_sub k (ring_pow k (ring_inv k u) 2) (a:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NOD_INV_T; NOD_INV_Y; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; FIELD_INV_EQ_0; NOD_INV_X] THEN
  ONCE_REWRITE_TAC[ARITH_RULE `3 * (mu:num) = 3 * mu + 0`] THEN
  MATCH_MP_TAC NF_PMULT_MUL THEN ASM_REWRITE_TAC[NF_PMULT_0] THEN
  MATCH_MP_TAC NF_PMULT_POW THEN ASM_REWRITE_TAC[]);;

let EC_NODAL_FGL_EVAL = prove
 (`!(k:A ring) P a N mu u t.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 1 <= mu /\
        nf_pint k P a /\ nf_pmult k P mu u /\ nf_pmult k P mu t
        ==> nf_pmult k P ((N + 1) * mu)
             (ring_sub k (ec_fgl_eval k a (ring_0 k) (ring_0 k) N u t)
                (ring_div k (ring_add k u t)
                   (ring_add k (ring_1 k) (ring_mul k a (ring_mul k u t)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SVA_NUMBER_FIELD_CHAR) THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ (u:A) IN ring_carrier k /\
    (t:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[nf_pint; nf_pmult]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `mu:num`; `u:A`]
    NOD_POINT_FILT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `mu:num`; `t:A`]
    NOD_POINT_FILT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_add k (ring_1 k) (ring_mul k a (ring_mul k u t)) = ring_0 k:A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `ring_mul k a (ring_mul k u t):A`] NF_PMULT_ONE_ADD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NF_PMULT_MONO THEN
      EXISTS_TAC `0 + (mu + mu:num)` THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NF_PMULT_MUL THEN ASM_REWRITE_TAC[NF_PMULT_0] THEN
      MATCH_MP_TAC NF_PMULT_MUL THEN ASM_REWRITE_TAC[];
      MESON_TAC[NF_PMULT_ZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `P:A->bool`; `a:A`; `ring_0 k:A`; `ring_0 k:A`;
    `if u = ring_0 k then NONE
     else SOME(ring_sub k (ring_pow k (ring_inv k u) 2) a,
               ring_mul k (ring_inv k u)
                 (ring_sub k (ring_pow k (ring_inv k u) 2) (a:A)))`;
    `if t = ring_0 k then NONE
     else SOME(ring_sub k (ring_pow k (ring_inv k t) 2) a,
               ring_mul k (ring_inv k t)
                 (ring_sub k (ring_pow k (ring_inv k t) 2) (a:A)))`;
    `mu:num`; `N:num`] EC_TCOORD_ADD_APPROX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[nf_pint; RING_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k 2 = ring_0 k:A)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[NOD_TCOORD_PT; NOD_ADD_TCOORD] THEN
  DISCH_THEN(MP_TAC o MATCH_MP NF_PMULT_NEG) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_NEG_SUB THEN
  REWRITE_TAC[ec_fgl_eval; POLY_EVALUATE] THEN RING_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Closed forms of the multiplication pairs (Pascal's rule).                 *)
(* ------------------------------------------------------------------------- *)

let NOD_SUM_LAST = prove
 (`!(k:A ring) f n.
        f (SUC n) = ring_0 k
        ==> ring_sum k (0..SUC n) f = ring_sum k (0..n) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG] THEN
  ASM_SIMP_TAC[RING_ADD_RZERO; RING_SUM; COND_ID]);;

let NOD_SUM_ADD_LMUL = prove
 (`!(k:A ring) c (f:num->A) g n.
        c IN ring_carrier k /\ (!i. f i IN ring_carrier k) /\
        (!i. g i IN ring_carrier k)
        ==> ring_sum k (0..n) (\i. ring_add k (f i) (ring_mul k c (g i))) =
            ring_add k (ring_sum k (0..n) f)
                       (ring_mul k c (ring_sum k (0..n) g))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_SUM_ADD; RING_SUM_LMUL; FINITE_NUMSEG; RING_MUL] THEN
  REWRITE_TAC[ETA_AX]);;

let NOD_SUM_ADD_SHIFT = prove
 (`!(k:A ring) c (f:num->A) g n.
        c IN ring_carrier k /\ (!i. f i IN ring_carrier k) /\
        (!i. g i IN ring_carrier k)
        ==> ring_sum k (0..SUC n)
             (\i. ring_add k (f i)
                    (if i = 0 then ring_0 k
                     else ring_mul k c (g (i - 1)))) =
            ring_add k (ring_sum k (0..SUC n) f)
                       (ring_mul k c (ring_sum k (0..n) g))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN AP_TERM_TAC THEN
  REWRITE_TAC[ADD1] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SVD_RING_SUM_SHIFT o lhand o snd) THEN
  ANTS_TAC THENL [REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB] THEN
  ASM_SIMP_TAC[RING_SUM_LMUL; FINITE_NUMSEG] THEN REWRITE_TAC[ETA_AX]);;

let NOD_SUM_DELTA_LMUL = prove
 (`!(k:A ring) (g:num->A) c x i0 n.
        c IN ring_carrier k /\ x IN ring_carrier k /\
        (!i. g i IN ring_carrier k) /\ i0 <= n
        ==> ring_sum k (0..n)
             (\i. ring_add k (if i = i0 then x else ring_0 k)
                             (ring_mul k c (g i))) =
            ring_add k x (ring_mul k c (ring_sum k (0..n) g))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    TRY COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0] THEN
  ASM_SIMP_TAC[RING_SUM_LMUL; FINITE_NUMSEG] THEN REWRITE_TAC[ETA_AX]);;

let NOD_TERM_ODD = prove
 (`!(k:A ring) a t n i.
        a IN ring_carrier k /\ t IN ring_carrier k
        ==> ring_mul k (ring_of_num k (binom(SUC n,2 * i + 1)))
              (ring_mul k (ring_pow k a i) (ring_pow k t (2 * i + 1))) =
            ring_add k
             (ring_mul k (ring_of_num k (binom(n,2 * i + 1)))
               (ring_mul k (ring_pow k a i) (ring_pow k t (2 * i + 1))))
             (ring_mul k t
               (ring_mul k (ring_of_num k (binom(n,2 * i)))
                 (ring_mul k (ring_pow k a i) (ring_pow k t (2 * i)))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ADD1; binom; RING_OF_NUM_ADD] THEN
  REWRITE_TAC[ring_pow] THEN RING_TAC);;

let NOD_TERM_EVEN = prove
 (`!(k:A ring) a t n i.
        a IN ring_carrier k /\ t IN ring_carrier k
        ==> ring_mul k (ring_of_num k (binom(SUC n,2 * i)))
              (ring_mul k (ring_pow k a i) (ring_pow k t (2 * i))) =
            ring_add k
             (ring_mul k (ring_of_num k (binom(n,2 * i)))
               (ring_mul k (ring_pow k a i) (ring_pow k t (2 * i))))
             (if i = 0 then ring_0 k
              else ring_mul k (ring_mul k a t)
                    (ring_mul k (ring_of_num k (binom(n,2 * (i - 1) + 1)))
                      (ring_mul k (ring_pow k a (i - 1))
                                  (ring_pow k t (2 * (i - 1) + 1)))))`,
  REPEAT STRIP_TAC THEN
  STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THENL
   [REWRITE_TAC[MULT_CLAUSES; binom; ring_pow] THEN RING_TAC;
    REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN
    REWRITE_TAC[ARITH_RULE `2 * SUC j = SUC(SUC(2 * j))`; GSYM ADD1] THEN
    REWRITE_TAC[binom; RING_OF_NUM_ADD; ring_pow] THEN RING_TAC]);;

let NOD_MULPAIR_CLOSED = prove
 (`!(k:A ring) a t (no:num->num->A) (ne:num->num->A).
        a IN ring_carrier k /\ t IN ring_carrier k /\
        (!n i. no n i =
               ring_mul k (ring_of_num k (binom(n,2 * i + 1)))
                 (ring_mul k (ring_pow k a i) (ring_pow k t (2 * i + 1)))) /\
        (!n i. ne n i =
               ring_mul k (ring_of_num k (binom(n,2 * i)))
                 (ring_mul k (ring_pow k a i) (ring_pow k t (2 * i))))
        ==> !n. nodal_mulpair k a t n =
                (ring_sum k (0..n) (no n),ring_sum k (0..n) (ne n))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "no") (LABEL_TAC "ne")))) THEN
  SUBGOAL_THEN
   `!n i. (no:num->num->A) n i IN ring_carrier k /\
          (ne:num->num->A) n i IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN CONJ_TAC THEN
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(no:num->num->A) 0 0 = ring_0 k /\ (ne:num->num->A) 0 0 = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; BINOM_0; ARITH_EQ] THEN
    CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (no:num->num->A) n (SUC n) = ring_0 k /\
        (ne:num->num->A) n (SUC n) = ring_0 k`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[BINOM_LT; ARITH_RULE `n < 2 * SUC n + 1 /\ n < 2 * SUC n`] THEN
    REWRITE_TAC[RING_OF_NUM_0] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (no:num->num->A) (SUC n) =
        \i. ring_add k (no n i) (ring_mul k t ((ne:num->num->A) n i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NOD_TERM_ODD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (ne:num->num->A) (SUC n) =
        \i. ring_add k (ne n i)
              (if i = 0 then ring_0 k
               else ring_mul k (ring_mul k a t)
                      ((no:num->num->A) n (i - 1)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NOD_TERM_EVEN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "no" (K ALL_TAC) THEN REMOVE_THEN "ne" (K ALL_TAC) THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[nodal_mulpair; RING_SUM_CLAUSES_NUMSEG];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[nodal_mulpair; PAIR_EQ] THEN
  ASM_SIMP_TAC[NOD_SUM_ADD_LMUL; NOD_SUM_ADD_SHIFT; NOD_SUM_LAST;
               RING_MUL] THEN
  REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[RING_MUL_ASSOC; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* At an odd prime q: C(q,j) is a multiple of q for 0 < j < q.               *)
(* ------------------------------------------------------------------------- *)

let NOD_ODD_SUM = prove
 (`!(k:A ring) a t q h (no:num->A) (g:num->A).
        a IN ring_carrier k /\ t IN ring_carrier k /\ prime q /\
        2 * h + 1 = q /\ 1 <= h /\
        (!i. no i =
             ring_mul k (ring_of_num k (binom(q,2 * i + 1)))
               (ring_mul k (ring_pow k a i) (ring_pow k t (2 * i + 1)))) /\
        (!i. g i =
             if 1 <= i /\ ~(i = h)
             then ring_mul k (ring_of_num k (binom(q,2 * i + 1) DIV q))
                    (ring_mul k (ring_pow k a i) (ring_pow k t (2 * (i - 1))))
             else ring_0 k)
        ==> ring_sum k (0..q) no =
            ring_add k (ring_mul k (ring_pow k a h) (ring_pow k t q))
              (ring_mul k (ring_of_num k q)
                (ring_add k t (ring_mul k (ring_pow k t 3)
                                          (ring_sum k (0..q) g))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "no") (LABEL_TAC "g"))))))) THEN
  SUBGOAL_THEN `!i. (g:num->A) i IN ring_carrier k` ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[RING_0] THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(0 = h) /\ h <= q` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (0..q)
     (\i. ring_add k
           (if i = h then ring_mul k (ring_pow k a h) (ring_pow k t q)
            else ring_0 k)
           (ring_mul k (ring_of_num k q)
             (ring_add k (if i = 0 then t else ring_0 k)
                (ring_mul k (ring_pow k t 3) ((g:num->A) i)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `i = 0` THENL
     [ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; BINOM_1; ARITH_LE] THEN
      RING_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `i:num = h` THENL
     [ASM_REWRITE_TAC[BINOM_REFL] THEN RING_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(q:num) divides binom(q,2 * i + 1)` MP_TAC THENL
     [ASM_CASES_TAC `2 * (i:num) + 1 < q` THENL
       [MATCH_MP_TAC DIVIDES_PRIME_BINOM THEN
        ASM_REWRITE_TAC[] THEN ARITH_TAC;
        SUBGOAL_THEN `binom(q,2 * i + 1) = 0` SUBST1_TAC THENL
         [MATCH_MP_TAC BINOM_LT THEN ASM_ARITH_TAC;
          REWRITE_TAC[DIVIDES_0]]];
      ALL_TAC] THEN
    REWRITE_TAC[DIVIDES_DIV_MULT] THEN
    ABBREV_TAC `c = binom(q,2 * i + 1) DIV q` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `2 * (i:num) + 1 = 3 + 2 * (i - 1)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= i <=> ~(i = 0)`] THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_OF_NUM_MUL] THEN RING_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "no" (K ALL_TAC) THEN REMOVE_THEN "g" (K ALL_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\i. ring_add k (if i = 0 then t else ring_0 k)
                    (ring_mul k (ring_pow k t 3) ((g:num->A) i))`;
    `ring_of_num k q:A`; `ring_mul k (ring_pow k a h) (ring_pow k t q):A`;
    `h:num`; `q:num`] NOD_SUM_DELTA_LMUL) THEN
  CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
    GEN_TAC THEN COND_CASES_TAC THEN RING_CARRIER_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `g:num->A`; `ring_pow k t 3:A`; `t:A`; `0`; `q:num`]
   NOD_SUM_DELTA_LMUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LE_0] THEN RING_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REFL_TAC);;

let NOD_EVEN_SUM = prove
 (`!(k:A ring) a t q h (ne:num->A) (g:num->A).
        a IN ring_carrier k /\ t IN ring_carrier k /\ prime q /\
        2 * h + 1 = q /\
        (!i. ne i =
             ring_mul k (ring_of_num k (binom(q,2 * i)))
               (ring_mul k (ring_pow k a i) (ring_pow k t (2 * i)))) /\
        (!i. g i =
             if 1 <= i
             then ring_mul k (ring_of_num k (binom(q,2 * i) DIV q))
                    (ring_mul k (ring_pow k a i) (ring_pow k t (2 * (i - 1))))
             else ring_0 k)
        ==> ring_sum k (0..q) ne =
            ring_add k (ring_1 k)
              (ring_mul k (ring_of_num k q)
                (ring_mul k (ring_pow k t 2) (ring_sum k (0..q) g)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ne") (LABEL_TAC "g")))))) THEN
  SUBGOAL_THEN `!i. (g:num->A) i IN ring_carrier k` ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[RING_0] THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (0..q)
     (\i. ring_add k (if i = 0 then ring_1 k else ring_0 k)
           (ring_mul k (ring_of_num k q)
             (ring_mul k (ring_pow k t 2) ((g:num->A) i))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `i = 0` THENL
     [ASM_REWRITE_TAC[MULT_CLAUSES; binom; ARITH_LE] THEN RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(2 * i = 2 * h + 1)` ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
      REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH];
      ALL_TAC] THEN
    SUBGOAL_THEN `(q:num) divides binom(q,2 * i)` MP_TAC THENL
     [ASM_CASES_TAC `2 * (i:num) < q` THENL
       [MATCH_MP_TAC DIVIDES_PRIME_BINOM THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        SUBGOAL_THEN `binom(q,2 * i) = 0` SUBST1_TAC THENL
         [MATCH_MP_TAC BINOM_LT THEN ASM_ARITH_TAC;
          REWRITE_TAC[DIVIDES_0]]];
      ALL_TAC] THEN
    REWRITE_TAC[DIVIDES_DIV_MULT] THEN
    ABBREV_TAC `c = binom(q,2 * i) DIV q` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `2 * (i:num) = 2 + 2 * (i - 1)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= i <=> ~(i = 0)`] THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_OF_NUM_MUL] THEN RING_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "ne" (K ALL_TAC) THEN REMOVE_THEN "g" (K ALL_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `\i. ring_mul k (ring_pow k t 2) ((g:num->A) i)`;
    `ring_of_num k q:A`; `ring_1 k:A`; `0`; `q:num`]
   NOD_SUM_DELTA_LMUL) THEN
  CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LE_0] THEN REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
    GEN_TAC THEN RING_CARRIER_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_LMUL; FINITE_NUMSEG; RING_POW] THEN
  REWRITE_TAC[ETA_AX]);;

let EC_NODAL_MULPAIR_PRIME = prove
 (`!(k:A ring) S a t q.
        S subring_of k /\ a IN S /\ t IN S /\ prime q /\ ~(q = 2)
        ==> ?e d. e IN S /\ d IN S /\
                  FST(nodal_mulpair k a t q) =
                  ring_add k
                   (ring_mul k (ring_of_num k q)
                      (ring_mul k t
                         (ring_add k (ring_1 k)
                                     (ring_mul k (ring_pow k t 2) e))))
                   (ring_mul k (ring_pow k a ((q - 1) DIV 2))
                               (ring_pow k t q)) /\
                  SND(nodal_mulpair k a t q) =
                  ring_add k (ring_1 k)
                   (ring_mul k (ring_of_num k q)
                               (ring_mul k (ring_pow k t 2) d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (t:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `h = (q - 1) DIV 2` THEN
  SUBGOAL_THEN `2 * h + 1 = q /\ 1 <= h` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `q:num` PRIME_ODD) THEN ASM_REWRITE_TAC[ODD_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
    EXPAND_TAC "h" THEN
    SIMP_TAC[SUC_SUB1; DIV_MULT; ARITH_EQ; ADD1] THEN
    MP_TAC(SPEC `SUC(2 * m)` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(SUC(2 * m) = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `a:A`; `t:A`;
    `\n i. ring_mul k (ring_of_num k (binom(n,2 * i + 1)))
             (ring_mul k (ring_pow k a i) (ring_pow k (t:A) (2 * i + 1)))`;
    `\n i. ring_mul k (ring_of_num k (binom(n,2 * i)))
             (ring_mul k (ring_pow k a i) (ring_pow k (t:A) (2 * i)))`]
   NOD_MULPAIR_CLOSED) THEN
  CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_sum k (0..q)
      (\i. if 1 <= i /\ ~(i = h)
           then ring_mul k (ring_of_num k (binom(q,2 * i + 1) DIV q))
                  (ring_mul k (ring_pow k a i)
                              (ring_pow k (t:A) (2 * (i - 1))))
           else ring_0 k)`;
    `ring_sum k (0..q)
      (\i. if 1 <= i
           then ring_mul k (ring_of_num k (binom(q,2 * i) DIV q))
                  (ring_mul k (ring_pow k a i)
                              (ring_pow k (t:A) (2 * (i - 1))))
           else ring_0 k)`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_MUL; IN_SUBRING_NUM;
                 IN_SUBRING_POW];
    MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_MUL; IN_SUBRING_NUM;
                 IN_SUBRING_POW];
    MP_TAC(ISPECL
     [`k:A ring`; `a:A`; `t:A`; `q:num`; `h:num`;
      `\i. ring_mul k (ring_of_num k (binom(q,2 * i + 1)))
             (ring_mul k (ring_pow k a i) (ring_pow k (t:A) (2 * i + 1)))`;
      `\i. if 1 <= i /\ ~(i = h)
           then ring_mul k (ring_of_num k (binom(q,2 * i + 1) DIV q))
                  (ring_mul k (ring_pow k a i)
                              (ring_pow k (t:A) (2 * (i - 1))))
           else ring_0 k`] NOD_ODD_SUM) THEN
    CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    RING_TAC THEN REWRITE_TAC[RING_SUM];
    MP_TAC(ISPECL
     [`k:A ring`; `a:A`; `t:A`; `q:num`; `h:num`;
      `\i. ring_mul k (ring_of_num k (binom(q,2 * i)))
             (ring_mul k (ring_pow k a i) (ring_pow k (t:A) (2 * i)))`;
      `\i. if 1 <= i
           then ring_mul k (ring_of_num k (binom(q,2 * i) DIV q))
                  (ring_mul k (ring_pow k a i)
                              (ring_pow k (t:A) (2 * (i - 1))))
           else ring_0 k`] NOD_EVEN_SUM) THEN
    CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Height one at a number field prime over q.                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Valuation bookkeeping at a prime P of a number field.                     *)
(* ------------------------------------------------------------------------- *)

let CNT_PMULT_CANCEL = prove
 (`!k:A ring P m n x z.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P x = &m /\
        z IN ring_carrier k /\ nf_pmult k P (m + n) (ring_mul k x z)
        ==> nf_pmult k P n z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `z:A = ring_0 k` THEN ASM_REWRITE_TAC[NF_PMULT_ZERO] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  UNDISCH_TAC `nf_pmult k P (m + n) (ring_mul k x (z:A))` THEN
  ASM_SIMP_TAC[NF_PMULT_VALUATION; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; NUMBER_FIELD_VALUATION_MUL] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

let CNT_PMULT_ADD_DISTINCT = prove
 (`!k:A ring P m n B x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\
        y IN ring_carrier k /\ ~(y = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P x = &m /\
        dedekind_valuation (ring_of_integers k,k) I P y = &n /\
        ~(m = n) /\ nf_pmult k P B (ring_add k x y)
        ==> B <= MIN m n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_add k x y = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `y = ring_neg k (x:A)` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `ring_add k x y = ring_0 (k:A ring)` THEN
      MAP_EVERY UNDISCH_TAC
       [`(x:A) IN ring_carrier k`; `(y:A) IN ring_carrier k`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT DISCH_TAC THEN RING_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC
     `dedekind_valuation (ring_of_integers k,k) I P
       (ring_neg k (x:A)) = &n` THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_NEG; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  UNDISCH_TAC `nf_pmult k P B (ring_add k x (y:A))` THEN
  ASM_SIMP_TAC[NF_PMULT_VALUATION; RING_ADD] THEN
  ASM_CASES_TAC `m < (n:num)` THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`; `y:A`]
      NUMBER_FIELD_VALUATION_ADD_STRICT) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_OF_NUM_LE] THEN
    UNDISCH_TAC `m < (n:num)` THEN ARITH_TAC;
    SUBGOAL_THEN `n < (m:num)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(m:num = n)` THEN UNDISCH_TAC `~(m < (n:num))` THEN
      ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `y:A`; `x:A`]
      NUMBER_FIELD_VALUATION_ADD_STRICT) THEN
    MP_TAC(ISPECL [`k:A ring`; `x:A`; `y:A`] RING_ADD_SYM) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_OF_NUM_LE] THEN
    UNDISCH_TAC `n < (m:num)` THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Levels of the nodal multiplication pairs, and the Moebius map             *)
(* u |-> (t + u) / (1 + a t u).                                              *)
(* ------------------------------------------------------------------------- *)

let CNT_MULPAIR_LEVELS = prove
 (`!k:A ring P a t mu n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pmult k P mu t
        ==> nf_pmult k P mu (FST(nodal_mulpair k a t n)) /\
            nf_pint k P (SND(nodal_mulpair k a t n)) /\
            nf_pmult k P mu
             (ring_sub k (SND(nodal_mulpair k a t n)) (ring_1 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[nodal_mulpair; FST; SND] THENL
   [ASM_SIMP_TAC[NF_PMULT_ZERO; RING_SUB_REFL; RING_1];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN
  SPEC_TAC(`FST(nodal_mulpair (k:A ring) a t n)`,`N:A`) THEN
  SPEC_TAC(`SND(nodal_mulpair (k:A ring) a t n)`,`D:A`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ (t:A) IN ring_carrier k /\
    (N:A) IN ring_carrier k /\ (D:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NFF_PINT_CARRIER; NFF_PMULT_CARRIER]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [NFF_PMULT_ASM_TAC `mu:num`;
    REWRITE_TAC[GSYM NF_PMULT_0] THEN NFF_PMULT_ASM_TAC `mu:num`;
    SUBGOAL_THEN
     `ring_sub k (ring_add k D (ring_mul k a (ring_mul k t N)))
                 (ring_1 k) =
      ring_add k (ring_sub k D (ring_1 k))
                 (ring_mul k a (ring_mul k t N)):A`
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(a:A) IN ring_carrier k`; `(t:A) IN ring_carrier k`;
        `(N:A) IN ring_carrier k`; `(D:A) IN ring_carrier k`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT DISCH_TAC THEN RING_TAC;
      NFF_PMULT_ASM_TAC `mu:num`]]);;

(* A P-adic unit of the form 1 + x with x in P. *)

let CNT_ONE_ADD_UNIT = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pmult k P 1 x
        ==> ~(ring_add k (ring_1 k) x = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P
              (ring_add k (ring_1 k) x) = &0 /\
            nf_pint k P (ring_add k (ring_1 k) x) /\
            ~nf_pmult k P 1 (ring_add k (ring_1 k) x) /\
            nf_pint k P (ring_inv k (ring_add k (ring_1 k) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`] NF_PMULT_ONE_ADD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_add k (ring_1 k) x:A`]
    NF_PINT_UNIT) THEN
  ASM_SIMP_TAC[]);;

(* An element D with D - 1 in P is a P-adic unit. *)

let CNT_SUB_ONE_UNIT = prove
 (`!k:A ring P mu d.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 1 <= mu /\
        d IN ring_carrier k /\ nf_pmult k P mu (ring_sub k d (ring_1 k))
        ==> ~(d = ring_0 k) /\ nf_pint k P d /\ ~nf_pmult k P 1 d /\
            dedekind_valuation (ring_of_integers k,k) I P d = &0 /\
            nf_pint k P (ring_inv k d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_sub k d (ring_1 k):A`]
    CNT_ONE_ADD_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NF_PMULT_MONO THEN
    EXISTS_TAC `mu:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_add k (ring_1 k) (ring_sub k d (ring_1 k)) = d:A`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(d:A) IN ring_carrier k` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN RING_TAC;
    SIMP_TAC[]]);;

(* The difference of two values of the Moebius map. *)

let CNT_MOEB_DIFF = prove
 (`!k:A ring a t u u'.
        field k /\ a IN ring_carrier k /\ t IN ring_carrier k /\
        u IN ring_carrier k /\ u' IN ring_carrier k /\
        ~(ring_add k (ring_1 k) (ring_mul k a (ring_mul k t u)) = ring_0 k) /\
        ~(ring_add k (ring_1 k) (ring_mul k a (ring_mul k t u')) = ring_0 k)
        ==> ring_sub k
             (ring_div k (ring_add k t u)
                (ring_add k (ring_1 k) (ring_mul k a (ring_mul k t u))))
             (ring_div k (ring_add k t u')
                (ring_add k (ring_1 k) (ring_mul k a (ring_mul k t u')))) =
            ring_mul k (ring_sub k u u')
             (ring_mul k
               (ring_sub k (ring_1 k) (ring_mul k a (ring_pow k t 2)))
               (ring_mul k
                 (ring_inv k
                   (ring_add k (ring_1 k) (ring_mul k a (ring_mul k t u))))
                 (ring_inv k
                   (ring_add k (ring_1 k)
                      (ring_mul k a (ring_mul k t u'))))))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `d = ring_add k (ring_1 k) (ring_mul k a (ring_mul k t u)):A` THEN
  ABBREV_TAC
   `d' = ring_add k (ring_1 k) (ring_mul k a (ring_mul k t u')):A` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k /\ (d':A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["d"; "d'"] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `d:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `d':A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `d:A`] RING_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `d':A`] RING_INV) THEN
  ASM_REWRITE_TAC[ring_div] THEN
  SPEC_TAC(`ring_inv k (d:A)`,`i1:A`) THEN
  SPEC_TAC(`ring_inv k (d':A)`,`i2:A`) THEN
  MAP_EVERY EXPAND_TAC ["d"; "d'"] THEN
  MAP_EVERY UNDISCH_TAC
   [`(a:A) IN ring_carrier k`; `(t:A) IN ring_carrier k`;
    `(u:A) IN ring_carrier k`; `(u':A) IN ring_carrier k`] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC);;

(* The Moebius map takes N / D to the next pair of nodal_mulpair. *)

let CNT_MOEB_STEP = prove
 (`!k:A ring a t g d.
        field k /\ a IN ring_carrier k /\ t IN ring_carrier k /\
        g IN ring_carrier k /\ d IN ring_carrier k /\ ~(d = ring_0 k) /\
        ~(ring_add k d (ring_mul k a (ring_mul k t g)) = ring_0 k)
        ==> ring_div k (ring_add k t (ring_div k g d))
              (ring_add k (ring_1 k)
                 (ring_mul k a (ring_mul k t (ring_div k g d)))) =
            ring_div k (ring_add k g (ring_mul k t d))
                       (ring_add k d (ring_mul k a (ring_mul k t g)))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `e = ring_add k d (ring_mul k a (ring_mul k t g)):A` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `d:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `d:A`] RING_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A`] RING_INV) THEN
  ASM_REWRITE_TAC[ring_div] THEN
  SPEC_TAC(`ring_inv k (d:A)`,`i1:A`) THEN
  SPEC_TAC(`ring_inv k (e:A)`,`i2:A`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_inv k (ring_add k (ring_1 k)
                 (ring_mul k a (ring_mul k t (ring_mul k g i1)))) =
    ring_mul k d i2:A`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN
    REPEAT CONJ_TAC THENL [RING_CARRIER_TAC; RING_CARRIER_TAC; ALL_TAC] THEN
    UNDISCH_TAC `ring_mul k e i2 = ring_1 (k:A ring)` THEN
    EXPAND_TAC "e" THEN
    MAP_EVERY UNDISCH_TAC
     [`ring_mul k d i1 = ring_1 (k:A ring)`;
      `(a:A) IN ring_carrier k`; `(t:A) IN ring_carrier k`;
      `(g:A) IN ring_carrier k`; `(d:A) IN ring_carrier k`;
      `(i1:A) IN ring_carrier k`; `(i2:A) IN ring_carrier k`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT DISCH_TAC THEN RING_TAC;
    MAP_EVERY UNDISCH_TAC
     [`ring_mul k d i1 = ring_1 (k:A ring)`;
      `(a:A) IN ring_carrier k`; `(t:A) IN ring_carrier k`;
      `(g:A) IN ring_carrier k`; `(d:A) IN ring_carrier k`;
      `(i1:A) IN ring_carrier k`; `(i2:A) IN ring_carrier k`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT DISCH_TAC THEN RING_TAC]);;

(* The Moebius map is 1-Lipschitz on P-integral elements when t is in P. *)

let CNT_MOEB_LIP = prove
 (`!k:A ring P a t u u' B.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pmult k P 1 t /\
        nf_pint k P u /\ nf_pint k P u' /\
        nf_pmult k P B (ring_sub k u u')
        ==> nf_pmult k P B
             (ring_sub k
               (ring_div k (ring_add k t u)
                  (ring_add k (ring_1 k) (ring_mul k a (ring_mul k t u))))
               (ring_div k (ring_add k t u')
                  (ring_add k (ring_1 k)
                     (ring_mul k a (ring_mul k t u')))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `nf_pint k P (t:A)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NF_PMULT_0] THEN MATCH_MP_TAC NF_PMULT_MONO THEN
    EXISTS_TAC `1` THEN ASM_REWRITE_TAC[ARITH_RULE `0 <= 1`];
    ALL_TAC] THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = v))) [`a:A`; `t:A`; `u:A`; `u':A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `ring_mul k a (ring_mul k t u):A`] CNT_ONE_ADD_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN NFF_PMULT_ASM_TAC `1`; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `ring_mul k a (ring_mul k t u'):A`] CNT_ONE_ADD_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN NFF_PMULT_ASM_TAC `1`; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `t:A`; `u:A`; `u':A`]
    CNT_MOEB_DIFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  NFF_PMULT_ASM_TAC `B:num`);;

(* ------------------------------------------------------------------------- *)
(* t([n]R) == N_n / D_n (nodal_mulpair at t(R)) modulo P^B, for a point R of *)
(* E_mu on y^2 = x^3 + a x^2 + b x + c with b, c in P^r and any             *)
(* B <= min((N + 1) mu, r + 3 mu): one step of the induction, then all n.   *)
(* ------------------------------------------------------------------------- *)

let CNT_TCOORD_STEP = prove
 (`!k:A ring P a b c R Q mu r N B g d.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        nf_pmult k P r b /\ nf_pmult k P r c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) R /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\
        1 <= mu /\ nf_ec_filt k P mu R /\ nf_ec_filt k P mu Q /\
        B <= (N + 1) * mu /\ B <= r + 3 * mu /\
        nf_pmult k P mu g /\ nf_pint k P d /\
        nf_pmult k P mu (ring_sub k d (ring_1 k)) /\
        nf_pmult k P mu
         (ring_sub k
           (ring_add k d (ring_mul k a (ring_mul k (nf_ec_tcoord k R) g)))
           (ring_1 k)) /\
        nf_pmult k P B (ring_sub k (nf_ec_tcoord k Q) (ring_div k g d))
        ==> nf_pmult k P B
             (ring_sub k
               (nf_ec_tcoord k (ec_add(k,ring_0 k,a,ring_0 k,b,c) R Q))
               (ring_div k
                 (ring_add k g (ring_mul k (nf_ec_tcoord k R) d))
                 (ring_add k d
                   (ring_mul k a (ring_mul k (nf_ec_tcoord k R) g)))))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `t0 = nf_ec_tcoord k (R:(A#A)option)` THEN
  ABBREV_TAC `tn = nf_ec_tcoord k (Q:(A#A)option)` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = v))) [`a:A`; `b:A`; `c:A`; `d:A`] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th -> rand(concl th) = `g:A`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `R:(A#A)option`]
    SVA_FILT_TCOORD) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `Q:(A#A)option`]
    SVA_FILT_TCOORD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `nf_pint k P (t0:A) /\ nf_pint k P (tn:A) /\ nf_pmult k P 1 (t0:A)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NF_PMULT_0] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `mu:num` THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `1 <= mu` THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = v))) [`t0:A`; `tn:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `d:A`]
    CNT_SUB_ONE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`;
    `ring_add k d (ring_mul k a (ring_mul k t0 g)):A`]
    CNT_SUB_ONE_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `nf_pint k P (ring_div k g d:A)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_div; GSYM NF_PMULT_0] THEN
    NFF_PMULT_ASM_TAC `mu:num`;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `t0:A`; `g:A`; `d:A`]
    CNT_MOEB_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `t0:A`; `tn:A`;
                 `ring_div k g d:A`; `B:num`] CNT_MOEB_LIP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `N:num`; `mu:num`;
                 `t0:A`; `tn:A`] EC_NODAL_FGL_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `nf_pint k P (ring_0 k:A) /\ nf_pmult k P r (ring_sub k b (ring_0 k)) /\
    nf_pmult k P r (ring_sub k c (ring_0 k:A))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_RZERO] THEN
    REWRITE_TAC[GSYM NF_PMULT_0; NF_PMULT_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `ring_0 k:A`; `ring_0 k:A`; `r:num`; `N:num`; `mu:num`;
                 `t0:A`; `tn:A`] EC_FGL_EVAL_CONGRUENCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `R:(A#A)option`; `Q:(A#A)option`; `mu:num`; `N:num`]
    EC_TCOORD_ADD_APPROX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `nf_ec_tcoord k (ec_add(k,ring_0 k,a,ring_0 k,b,c) R Q)
      IN ring_carrier k /\
    ec_fgl_eval k a b c N t0 tn IN ring_carrier k /\
    ec_fgl_eval k a (ring_0 k) (ring_0 k) N t0 tn IN ring_carrier k /\
    ring_div k (ring_add k t0 tn)
      (ring_add k (ring_1 k) (ring_mul k a (ring_mul k t0 tn)))
      IN ring_carrier k /\
    ring_div k (ring_add k t0 (ring_div k g d))
      (ring_add k (ring_1 k) (ring_mul k a (ring_mul k t0 (ring_div k g d))))
      IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_fgl_eval; POLY_EVALUATE] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NFF_TCOORD_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `c:A`] THEN
      MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[RING_0];
      RING_CARRIER_TAC;
      RING_CARRIER_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC SVA_PMULT_TRANS THEN
  EXISTS_TAC
   `ring_div k (ring_add k t0 tn)
     (ring_add k (ring_1 k) (ring_mul k a (ring_mul k t0 tn))):A` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SVA_PMULT_TRANS THEN
  EXISTS_TAC `ec_fgl_eval k a (ring_0 k) (ring_0 k) N t0 tn:A` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SVA_PMULT_TRANS THEN
    EXISTS_TAC `ec_fgl_eval k a b c N t0 tn:A` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC NF_PMULT_MONO THENL
     [EXISTS_TAC `(N + 1) * mu`; EXISTS_TAC `r + 3 * mu`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `(N + 1) * mu` THEN
    ASM_REWRITE_TAC[]]);;

let CNT_TCOORD_MULPAIR = prove
 (`!k:A ring P a b c R mu r N B n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        nf_pmult k P r b /\ nf_pmult k P r c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) R /\
        1 <= mu /\ nf_ec_filt k P mu R /\
        B <= (N + 1) * mu /\ B <= r + 3 * mu
        ==> nf_pmult k P B
             (ring_sub k
               (nf_ec_tcoord k
                  (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) R n))
               (ring_div k (FST(nodal_mulpair k a (nf_ec_tcoord k R) n))
                           (SND(nodal_mulpair k a (nf_ec_tcoord k R) n))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = v))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`] EC_GROUP) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `R:(A#A)option`]
    SVA_FILT_TCOORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_REWRITE_TAC[group_pow; nodal_mulpair; nf_ec_tcoord] THEN
    REWRITE_TAC[ring_div] THEN
    SIMP_TAC[RING_MUL_LZERO; RING_INV; RING_1; RING_SUB_REFL; RING_0;
             NF_PMULT_ZERO];
    ALL_TAC] THEN
  REWRITE_TAC[group_pow] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
    `R:(A#A)option`; `group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
     (R:(A#A)option) n`; `mu:num`; `r:num`; `N:num`; `B:num`;
    `FST(nodal_mulpair k a (nf_ec_tcoord k R) n):A`;
    `SND(nodal_mulpair k a (nf_ec_tcoord k R) n):A`] CNT_TCOORD_STEP) THEN
  REWRITE_TAC[nodal_mulpair; FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `a:A`; `b:A`; `c:A`;
                 `R:(A#A)option`; `n:num`] NFF_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `nf_ec_tcoord k R:A`;
                 `mu:num`; `SUC n`] CNT_MULPAIR_LEVELS) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `nf_ec_tcoord k R:A`;
                 `mu:num`; `n:num`] CNT_MULPAIR_LEVELS) THEN
  ASM_REWRITE_TAC[nodal_mulpair; SND] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Exact valuations of products, powers and quotients.                       *)
(* ------------------------------------------------------------------------- *)

let CNT_VAL_MUL = prove
 (`!k:A ring P x y m n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P x = m /\
        y IN ring_carrier k /\ ~(y = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P y = n
        ==> ring_mul k x y IN ring_carrier k /\
            ~(ring_mul k x y = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P (ring_mul k x y) =
            m + n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               NUMBER_FIELD_VALUATION_MUL]);;

let CNT_VAL_POW = prove
 (`!k:A ring P x m n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P x = m
        ==> ring_pow k x n IN ring_carrier k /\
            ~(ring_pow k x n = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P (ring_pow k x n) =
            &n * m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               NUMBER_FIELD_VALUATION_POW]);;

let CNT_VAL_DIV = prove
 (`!k:A ring P x y m n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P x = m /\
        y IN ring_carrier k /\ ~(y = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P y = n
        ==> ring_div k x y IN ring_carrier k /\
            ~(ring_div k x y = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P (ring_div k x y) =
            m - n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0; NUMBER_FIELD_VALUATION_DIV]);;

(* Units and integrality from exact valuations. *)

let CNT_VAL_ZERO = prove
 (`!k:A ring P x.
        x IN ring_carrier k /\ ~(x = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P x = &0
        ==> nf_pint k P x /\ ~nf_pmult k P 1 x`,
  SIMP_TAC[nf_pint; nf_pmult] THEN INT_ARITH_TAC);;

(* b in P^r from b / y P-integral and y in P^r. *)

let CNT_PMULT_FROM_DIV = prove
 (`!k:A ring P r x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ ~(y = ring_0 k) /\
        nf_pmult k P r y /\ nf_pint k P (ring_div k x y)
        ==> nf_pmult k P r x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `y:A`] FIELD_DIV_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `r:num`; `0`; `y:A`;
                 `ring_div k x y:A`] NF_PMULT_MUL) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; NF_PMULT_0]);;

(* From 0 - g / d in P^B with d a P-unit, g is in P^B. *)

let CNT_PMULT_NUMER = prove
 (`!k:A ring P B g d.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        g IN ring_carrier k /\ nf_pint k P d /\ ~(d = ring_0 k) /\
        nf_pmult k P B (ring_sub k (ring_0 k) (ring_div k g d))
        ==> nf_pmult k P B g`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A`; `d:A`] FIELD_DIV_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `0`; `B:num`; `d:A`;
                 `ring_div k g d:A`] NF_PMULT_MUL) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; NF_PMULT_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP NF_PMULT_NEG) THEN
  ASM_SIMP_TAC[RING_SUB_LZERO; RING_NEG_NEG; RING_DIV]);;

(* The factorization N_q = t^q (w (1 + t^2 e) + a^h) for q = w t^(q-1). *)

let CNT_FACTOR_ID = prove
 (`!k:A ring w s t u h.
        w IN ring_carrier k /\ s IN ring_carrier k /\ t IN ring_carrier k /\
        u IN ring_carrier k /\ h IN ring_carrier k
        ==> ring_add k (ring_mul k (ring_mul k w s) (ring_mul k t u))
                       (ring_mul k h (ring_mul k t s)) =
            ring_mul k (ring_mul k t s) (ring_add k (ring_mul k w u) h)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let CNT_RESIDUE_ID = prove
 (`!k:A ring w h t e.
        w IN ring_carrier k /\ h IN ring_carrier k /\ t IN ring_carrier k /\
        e IN ring_carrier k
        ==> ring_sub k w (ring_neg k h) =
            ring_sub k
             (ring_add k
               (ring_mul k w
                 (ring_add k (ring_1 k) (ring_mul k (ring_pow k t 2) e)))
               h)
             (ring_mul k w (ring_mul k (ring_pow k t 2) e))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let EC_FILT_MULT_TORSION_LEVEL = prove
 (`!(k:A ring) P a b c q R mu.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ring_char(nf_residue_field k P) = q /\
        ~(q = 2) /\
        nf_pint k P a /\ ~nf_pmult k P 1 a /\
        nf_pint k P b /\ nf_pint k P c /\
        nf_pint k P (ring_div k b (ring_of_num k q)) /\
        nf_pint k P (ring_div k c (ring_of_num k q)) /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        R IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) q /\ ~(R = NONE) /\
        1 <= mu /\ nf_ec_filt k P mu R /\
        ~nf_pmult k P (mu + 1) (nf_ec_tcoord k R)
        ==> (q - 1) * mu =
            ramification_index (integer_ring,ring_of_integers k)
              (ring_of_int k) P /\
            nf_pint k P
             (ring_div k (ring_of_num k q)
                         (ring_pow k (nf_ec_tcoord k R) (q - 1))) /\
            nf_residue k P
             (ring_div k (ring_of_num k q)
                         (ring_pow k (nf_ec_tcoord k R) (q - 1))) =
            nf_residue k P (ring_neg k (ring_pow k a ((q - 1) DIV 2)))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `r = ramification_index (integer_ring,ring_of_integers k)
                    (ring_of_int k) (P:A->bool)` THEN
  ABBREV_TAC `t = nf_ec_tcoord k (R:(A#A)option)` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = v))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT2)) THEN
  SUBGOAL_THEN `3 <= q /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(q = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num k q IN ring_carrier k /\
    ~(ring_of_num k q = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [number_field] o
      check (fun th -> concl th = `number_field (k:A ring)`)) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P r (ring_of_num k q:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NF_PMULT_VALUATION; INT_LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P r (b:A) /\ nf_pmult k P r (c:A)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CNT_PMULT_FROM_DIV THEN
    EXISTS_TAC `ring_of_num k q:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `R IN ec_tors(k:A ring,ring_0 k,a,ring_0 k,b,c) q` THEN
  REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `R:(A#A)option`]
    SVA_FILT_TCOORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `t:A`]
    NWA_PMULT_EXACT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th -> rand(concl th) = `t:A`)) THEN
  SUBGOAL_THEN `nf_pint k P (t:A) /\ nf_pmult k P 1 (t:A)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NF_PMULT_0] THEN CONJ_TAC THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `mu:num` THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `1 <= mu` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`;
                 `R:(A#A)option`; `mu:num`; `r:num`; `q:num`;
                 `MIN ((q + 1) * mu) (r + 3 * mu)`; `q:num`]
    CNT_TCOORD_MULPAIR) THEN
  ASM_REWRITE_TAC[ARITH_RULE `!a b. MIN (a:num) b <= a /\ MIN a b <= b`;
                  nf_ec_tcoord] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `t:A`; `mu:num`; `q:num`]
    CNT_MULPAIR_LEVELS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th ->
      rand(concl th) = `SND(nodal_mulpair (k:A ring) a t q)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th ->
      rand(concl th) = `FST(nodal_mulpair (k:A ring) a t q)`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`;
                 `SND(nodal_mulpair k a t q):A`] CNT_SUB_ONE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `MIN ((q + 1) * mu) (r + 3 * mu)`;
                 `FST(nodal_mulpair k a t q):A`;
                 `SND(nodal_mulpair k a t q):A`] CNT_PMULT_NUMER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `{x | nf_pint k P x}:A->bool`; `a:A`; `t:A`;
                 `q:num`] EC_NODAL_MULPAIR_PRIME) THEN
  ASM_SIMP_TAC[SVB_PINT_SUBRING; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:A` (X_CHOOSE_THEN `d0:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `FST(nodal_mulpair (k:A ring) a t q)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = `e0:A`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `ring_mul k (ring_pow k t 2) e0:A`] CNT_ONE_ADD_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NFF_PMULT_ASM_TAC `1`; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `t:A`;
    `ring_add k (ring_1 k) (ring_mul k (ring_pow k t 2) e0):A`;
    `&mu:int`; `&0:int`] CNT_VAL_MUL) THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_POW; RING_1] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_num k q:A`;
    `ring_mul k t (ring_add k (ring_1 k) (ring_mul k (ring_pow k t 2) e0)):A`;
    `&r:int`; `&mu + &0:int`] CNT_VAL_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `&0:int`;
                 `(q - 1) DIV 2`] CNT_VAL_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `t:A`; `&mu:int`; `q:num`]
    CNT_VAL_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_pow k a ((q - 1) DIV 2):A`;
    `ring_pow k t q:A`; `&((q - 1) DIV 2) * &0:int`; `&q * &mu:int`]
    CNT_VAL_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `r + mu = (q:num) * mu` THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `r + mu:num`; `(q * mu):num`;
      `MIN ((q + 1) * mu) (r + 3 * mu)`;
      `ring_mul k (ring_of_num k q)
        (ring_mul k t (ring_add k (ring_1 k)
          (ring_mul k (ring_pow k t 2) e0))):A`;
      `ring_mul k (ring_pow k a ((q - 1) DIV 2)) (ring_pow k t q):A`]
      CNT_PMULT_ADD_DISTINCT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `1 <= mu` THEN UNDISCH_TAC `~(r + mu = (q:num) * mu)` THEN
    REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN ARITH_TAC] THEN
  SUBGOAL_THEN `(q - 1) * mu = r` ASSUME_TAC THENL
   [UNDISCH_TAC `r + mu = (q:num) * mu` THEN UNDISCH_TAC `3 <= q` THEN
    REWRITE_TAC[RIGHT_SUB_DISTRIB; MULT_CLAUSES] THEN ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC `w = ring_div k (ring_of_num k q) (ring_pow k t (q - 1)):A` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `t:A`; `&mu:int`; `q - 1`]
    CNT_VAL_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_num k q:A`;
    `ring_pow k t (q - 1):A`; `&r:int`; `&(q - 1) * &mu:int`]
    CNT_VAL_DIV) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_MUL; INT_SUB_REFL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`] CNT_VAL_ZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `nf_pmult k P (MIN ((q + 1) * mu) (r + 3 * mu))
     (ring_add k
       (ring_mul k (ring_of_num k q)
         (ring_mul k t (ring_add k (ring_1 k)
           (ring_mul k (ring_pow k t 2) e0))))
       (ring_mul k (ring_pow k a ((q - 1) DIV 2))
                   (ring_pow (k:A ring) t q)))` THEN
  SUBGOAL_THEN
   `ring_add k
     (ring_mul k (ring_of_num k q)
       (ring_mul k t (ring_add k (ring_1 k)
         (ring_mul k (ring_pow k t 2) e0))))
     (ring_mul k (ring_pow k a ((q - 1) DIV 2)) (ring_pow k t q)) =
    ring_mul k (ring_pow k t q)
     (ring_add k
       (ring_mul k w (ring_add k (ring_1 k)
         (ring_mul k (ring_pow k t 2) e0)))
       (ring_pow k a ((q - 1) DIV 2))):A`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `ring_of_num k q = ring_mul k w (ring_pow k t (q - 1)):A`
    SUBST1_TAC THENL
     [EXPAND_TAC "w" THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC FIELD_DIV_RMUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow k t q = ring_mul k t (ring_pow k t (q - 1)):A`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `q = SUC(q - 1)`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [UNDISCH_TAC `3 <= q` THEN ARITH_TAC; REWRITE_TAC[ring_pow]];
      ALL_TAC] THEN
    MATCH_MP_TAC CNT_FACTOR_ID THEN ASM_REWRITE_TAC[] THEN
    RING_CARRIER_TAC;
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `(q * mu):num`; `mu:num`;
    `ring_pow k t q:A`;
    `ring_add k
      (ring_mul k w (ring_add k (ring_1 k)
         (ring_mul k (ring_pow k t 2) e0)))
      (ring_pow k a ((q - 1) DIV 2)):A`] CNT_PMULT_CANCEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_MUL] THEN CONJ_TAC THENL
     [RING_CARRIER_TAC;
      MATCH_MP_TAC NF_PMULT_MONO THEN
      EXISTS_TAC `MIN ((q + 1) * mu) (r + 3 * mu)` THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `r + mu = (q:num) * mu` THEN
      REWRITE_TAC[ARITH_RULE
       `!a b c. (a:num) <= MIN b c <=> a <= b /\ a <= c`;
       RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN ARITH_TAC];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P 1
     (ring_add k
       (ring_mul k w (ring_add k (ring_1 k)
          (ring_mul k (ring_pow k t 2) e0)))
       (ring_pow k a ((q - 1) DIV 2)):A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `mu:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `w:A`;
    `ring_neg k (ring_pow k a ((q - 1) DIV 2)):A`] NF_RESIDUE_EQ) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`; `ring_pow k a ((q - 1) DIV 2):A`;
                 `t:A`; `e0:A`] CNT_RESIDUE_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NF_PMULT_SUB THEN ASM_REWRITE_TAC[] THEN
  NFF_PMULT_ASM_TAC `1`);;

(* ------------------------------------------------------------------------- *)
(* Counting E_1[q]: every nonzero point has exact level r / (q - 1), the     *)
(* t-coordinates of two of them differ at that level, and the ratios to one *)
(* of them are (q - 1)-th roots of unity mod P.                              *)
(* ------------------------------------------------------------------------- *)

let CNT_LEVEL_EXISTS = prove
 (`!(k:A ring) P a b c q R.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ring_char(nf_residue_field k P) = q /\
        ~(q = 2) /\
        nf_pint k P a /\ ~nf_pmult k P 1 a /\
        nf_pint k P b /\ nf_pint k P c /\
        nf_pint k P (ring_div k b (ring_of_num k q)) /\
        nf_pint k P (ring_div k c (ring_of_num k q)) /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        R IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) q /\ ~(R = NONE) /\
        nf_ec_filt k P 1 R
        ==> ?mu. 1 <= mu /\
                 (q - 1) * mu =
                 ramification_index (integer_ring,ring_of_integers k)
                   (ring_of_int k) P /\
                 nf_ec_filt k P mu R /\
                 ~nf_pmult k P (mu + 1) (nf_ec_tcoord k R) /\
                 nf_pint k P
                  (ring_div k (ring_of_num k q)
                              (ring_pow k (nf_ec_tcoord k R) (q - 1))) /\
                 nf_residue k P
                  (ring_div k (ring_of_num k q)
                              (ring_pow k (nf_ec_tcoord k R) (q - 1))) =
                 nf_residue k P (ring_neg k (ring_pow k a ((q - 1) DIV 2)))`,
  REPEAT GEN_TAC THEN SPEC_TAC(`R:(A#A)option`,`R:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x:A,y:A))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:A,y:A) IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) q` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `x:A`; `y:A`]
    NF_EC_FILT_MAXLEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `nu:num` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `nu:num` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `q:num`;
                 `SOME(x:A,y:A)`; `nu:num`] EC_FILT_MULT_TORSION_LEVEL) THEN
  ASM_REWRITE_TAC[nf_ec_tcoord; option_DISTINCT] THEN SIMP_TAC[]);;

let CNT_RATIO_POW_ID = prove
 (`!k:A ring n0 t0 t1 m.
        field k /\ n0 IN ring_carrier k /\
        t0 IN ring_carrier k /\ ~(t0 = ring_0 k) /\
        t1 IN ring_carrier k /\ ~(t1 = ring_0 k)
        ==> ring_mul k (ring_pow k (ring_div k t1 t0) m)
              (ring_div k n0 (ring_pow k t1 m)) =
            ring_div k n0 (ring_pow k t0 m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_INV; RING_INV_POW] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k t1 m) (ring_pow k (ring_inv k t1) m) =
    ring_1 (k:A ring)`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_INV; FIELD_MUL_RINV; RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k t1 m IN ring_carrier k /\
    ring_pow k (ring_inv k t1) m IN ring_carrier k /\
    ring_pow k (ring_inv k t0) m IN ring_carrier (k:A ring)`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_INV]; ALL_TAC] THEN
  SPEC_TAC(`ring_pow k t1 m:A`,`s:A`) THEN
  SPEC_TAC(`ring_pow k (ring_inv k t1) m:A`,`u:A`) THEN
  SPEC_TAC(`ring_pow k (ring_inv k t0) m:A`,`v:A`) THEN
  UNDISCH_TAC `(n0:A) IN ring_carrier k` THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC);;

(* The ratio t1 / t0 of two such t-coordinates is a root of unity mod P. *)

let CNT_RATIO_ROOT = prove
 (`!k:A ring P q z t0 t1 mu.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P z /\ ~nf_pmult k P 1 z /\
        ring_of_num k q IN ring_carrier k /\
        nf_pmult k P mu t0 /\ ~nf_pmult k P (mu + 1) t0 /\
        nf_pmult k P mu t1 /\ ~nf_pmult k P (mu + 1) t1 /\
        nf_pint k P
          (ring_div k (ring_of_num k q) (ring_pow k t0 (q - 1))) /\
        nf_residue k P
          (ring_div k (ring_of_num k q) (ring_pow k t0 (q - 1))) =
        nf_residue k P z /\
        nf_pint k P
          (ring_div k (ring_of_num k q) (ring_pow k t1 (q - 1))) /\
        nf_residue k P
          (ring_div k (ring_of_num k q) (ring_pow k t1 (q - 1))) =
        nf_residue k P z
        ==> nf_pint k P (ring_div k t1 t0) /\
            ring_pow (nf_residue_field k P)
              (nf_residue k P (ring_div k t1 t0)) (q - 1) =
            ring_1 (nf_residue_field k P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `t0:A`]
    NWA_PMULT_EXACT) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `t1:A`]
    NWA_PMULT_EXACT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th -> rand(concl th) = v))) [`t0:A`; `t1:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `t1:A`; `t0:A`;
                 `&mu:int`; `&mu:int`] CNT_VAL_DIV) THEN
  ASM_REWRITE_TAC[INT_SUB_REFL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_div k t1 t0:A`]
    CNT_VAL_ZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_num k q:A`; `t0:A`; `t1:A`; `q - 1`]
    CNT_RATIO_POW_ID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `nf_residue k (P:A->bool)`) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFV_PINT_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NF_RESIDUE_MUL; NF_RESIDUE_POW] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nf_residue k P (z:A) IN ring_carrier(nf_residue_field k P) /\
    ~(nf_residue k P z = ring_0(nf_residue_field k P)) /\
    nf_residue k P (ring_div k t1 t0:A) IN
    ring_carrier(nf_residue_field k P)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NF_RESIDUE; NF_RESIDUE_EQ_0]; ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  EXISTS_TAC `nf_residue_field (k:A ring) P` THEN
  EXISTS_TAC `nf_residue k P (z:A)` THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_1; RING_MUL_LID]);;

(* R - R' for two points of E[q], and (R - R') + R' = R. *)

let CNT_EC_SUB_FACTS = prove
 (`!k:A ring a b c q R R'.
        field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        R IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) q /\
        R' IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) q
        ==> ec_add(k,ring_0 k,a,ring_0 k,b,c) R
             (ec_neg(k,ring_0 k,a,ring_0 k,b,c) R')
            IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) q /\
            ec_add(k,ring_0 k,a,ring_0 k,b,c)
             (ec_add(k,ring_0 k,a,ring_0 k,b,c) R
               (ec_neg(k,ring_0 k,a,ring_0 k,b,c) R')) R' = R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`; `q:num`] EC_TORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[RING_0; subgroup_of] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`] EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2 th))]) THEN
  SUBGOAL_THEN
   `(R:(A#A)option) IN group_carrier(ec_group(k,ring_0 k,a,ring_0 k,b,c)) /\
    (R':(A#A)option) IN group_carrier(ec_group(k,ring_0 k,a,ring_0 k,b,c))`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
               GROUP_MUL_RID]);;

(* Two distinct nonzero points of E_1[q], all of exact level mu: their      *)
(* t-coordinates differ at level exactly mu (R - R' is a third one).        *)

let CNT_TCOORD_DIFF = prove
 (`!k:A ring P a b c q mu R R'.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\ 1 <= mu /\
        (!Q. Q IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) q /\
             nf_ec_filt k P 1 Q /\ ~(Q = NONE)
             ==> nf_ec_filt k P mu Q /\
                 ~nf_pmult k P (mu + 1) (nf_ec_tcoord k Q)) /\
        R IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) q /\
        nf_ec_filt k P 1 R /\ ~(R = NONE) /\
        R' IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) q /\
        nf_ec_filt k P 1 R' /\ ~(R' = NONE) /\ ~(R = R')
        ==> ~nf_pmult k P (mu + 1)
               (ring_sub k (nf_ec_tcoord k R) (nf_ec_tcoord k R'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "lev" o check (is_forall o concl)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = v))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `q:num`;
                 `R:(A#A)option`; `R':(A#A)option`] CNT_EC_SUB_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_0 k,a,ring_0 k,b,c) R /\
    ec_curve(k,ring_0 k,a,ring_0 k,b,c) (R':(A#A)option) /\
    ec_curve(k,ring_0 k,a,ring_0 k,b,c)
     (ec_add(k,ring_0 k,a,ring_0 k,b,c) R
       (ec_neg(k,ring_0 k,a,ring_0 k,b,c) R'))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`R IN ec_tors(k:A ring,ring_0 k,a,ring_0 k,b,c) q`;
      `R' IN ec_tors(k:A ring,ring_0 k,a,ring_0 k,b,c) q`;
      `ec_add(k,ring_0 k,a,ring_0 k,b,c) R
        (ec_neg(k,ring_0 k,a,ring_0 k,b,c) R')
       IN ec_tors(k:A ring,ring_0 k,a,ring_0 k,b,c) q`] THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `a:A`; `b:A`; `c:A`;
                 `R':(A#A)option`] NF_EC_FILT_NEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`; `R':(A#A)option`] EC_CURVE_NEG) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `a:A`; `b:A`; `c:A`;
                 `R:(A#A)option`;
                 `ec_neg(k,ring_0 k,a,ring_0 k,b,c) (R':(A#A)option)`]
    NF_EC_FILT_ADD) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`; `R:(A#A)option`; `R':(A#A)option`]
    EC_ADD_NEG_EQ_NONE) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_TAC THEN
  USE_THEN "lev" (MP_TAC o SPEC
   `ec_add(k,ring_0 k,a,ring_0 k,b,c) R
     (ec_neg(k,ring_0 k,a,ring_0 k,b,c) (R':(A#A)option))`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REMOVE_THEN "lev" (MP_TAC o SPEC `R':(A#A)option`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `a:A`; `b:A`; `c:A`;
                 `ec_add(k,ring_0 k,a,ring_0 k,b,c) R
                   (ec_neg(k,ring_0 k,a,ring_0 k,b,c) (R':(A#A)option))`;
                 `R':(A#A)option`] NF_EC_FILT_ADD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; t]
    NFF_TCOORD_CARRIER) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [`R:(A#A)option`; `R':(A#A)option`;
    `ec_add(k,ring_0 k,a,ring_0 k,b,c) R
      (ec_neg(k,ring_0 k,a,ring_0 k,b,c) (R':(A#A)option))`] THEN
  UNDISCH_TAC
   `~nf_pmult k P (mu + 1)
      (nf_ec_tcoord k (ec_add(k,ring_0 k,a,ring_0 k,b,c) R
        (ec_neg(k,ring_0 k,a,ring_0 k,b,c) (R':(A#A)option))))` THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN
  SUBGOAL_THEN
   `nf_ec_tcoord k (ec_add(k,ring_0 k,a,ring_0 k,b,c) R
      (ec_neg(k,ring_0 k,a,ring_0 k,b,c) (R':(A#A)option))) =
    ring_sub k (ring_sub k (nf_ec_tcoord k R) (nf_ec_tcoord k R'))
     (ring_sub k
       (ring_sub k (nf_ec_tcoord k R)
         (nf_ec_tcoord k (ec_add(k,ring_0 k,a,ring_0 k,b,c) R
           (ec_neg(k,ring_0 k,a,ring_0 k,b,c) R'))))
       (nf_ec_tcoord k R'))`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`nf_ec_tcoord k (R:(A#A)option) IN ring_carrier k`;
      `nf_ec_tcoord k (R':(A#A)option) IN ring_carrier k`;
      `nf_ec_tcoord k (ec_add(k,ring_0 k,a,ring_0 k,b,c) R
        (ec_neg(k,ring_0 k,a,ring_0 k,b,c) (R':(A#A)option)))
       IN ring_carrier k`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT DISCH_TAC THEN RING_TAC;
    DISCH_TAC THEN MATCH_MP_TAC NF_PMULT_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `3 * mu` THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `1 <= mu` THEN ARITH_TAC]);;

(* E_1[q] has at most q - 1 nonzero points. *)

let CNT_CARD_NONZERO = prove
 (`!(k:A ring) P a b c q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ring_char(nf_residue_field k P) = q /\
        ~(q = 2) /\
        nf_pint k P a /\ ~nf_pmult k P 1 a /\
        nf_pint k P b /\ nf_pint k P c /\
        nf_pint k P (ring_div k b (ring_of_num k q)) /\
        nf_pint k P (ring_div k c (ring_of_num k q)) /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k)
        ==> FINITE {R | R IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) q /\
                        nf_ec_filt k P 1 R /\ ~(R = NONE)} /\
            CARD {R | R IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) q /\
                      nf_ec_filt k P 1 R /\ ~(R = NONE)} <= q - 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = v))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `3 <= q` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(q = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (ec_tors(k:A ring,ring_0 k,a,ring_0 k,b,c) q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                   `c:A`; `q:num`] EC_TORSION_CARD_LE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_0] THEN UNDISCH_TAC `3 <= q` THEN ARITH_TAC;
      SIMP_TAC[ec_tors]];
    ALL_TAC] THEN
  ABBREV_TAC
   `S = {R | R IN ec_tors(k:A ring,ring_0 k,a,ring_0 k,b,c) q /\
             nf_ec_filt k P 1 R /\ ~(R = NONE)}` THEN
  SUBGOAL_THEN `FINITE (S:(A#A)option->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ec_tors(k:A ring,ring_0 k,a,ring_0 k,b,c) q` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `S:(A#A)option->bool = {}` THENL
   [ASM_REWRITE_TAC[CARD_CLAUSES; LE_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `R0:(A#A)option` o
    REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  SUBGOAL_THEN
   `R0 IN ec_tors(k:A ring,ring_0 k,a,ring_0 k,b,c) q /\
    nf_ec_filt k P 1 R0 /\ ~(R0 = NONE)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(R0:(A#A)option) IN S` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `q:num`;
                 `R0:(A#A)option`] CNT_LEVEL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `mu:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!R. R IN (S:(A#A)option->bool)
        ==> nf_pmult (k:A ring) P mu (nf_ec_tcoord k R) /\
            nf_ec_filt k P mu R /\
            ~nf_pmult k P (mu + 1) (nf_ec_tcoord k R) /\
            nf_pint k P
             (ring_div k (ring_of_num k q)
                         (ring_pow k (nf_ec_tcoord k R) (q - 1))) /\
            nf_residue k P
             (ring_div k (ring_of_num k q)
                         (ring_pow k (nf_ec_tcoord k R) (q - 1))) =
            nf_residue k P (ring_neg k (ring_pow k a ((q - 1) DIV 2)))`
  (LABEL_TAC "all") THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `R:(A#A)option` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `q:num`;
                   `R:(A#A)option`] CNT_LEVEL_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `nu:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `nu:num = mu` SUBST_ALL_TAC THENL
     [UNDISCH_TAC
       `(q - 1) * nu = ramification_index (integer_ring,ring_of_integers k)
                         (ring_of_int k) (P:A->bool)` THEN
      UNDISCH_TAC
       `(q - 1) * mu = ramification_index (integer_ring,ring_of_integers k)
                         (ring_of_int k) (P:A->bool)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[EQ_MULT_LCANCEL] THEN
      UNDISCH_TAC `3 <= q` THEN ARITH_TAC;
      ASM_SIMP_TAC[SVA_FILT_TCOORD]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `&0:int`;
                 `(q - 1) DIV 2`] CNT_VAL_POW) THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
    `ring_neg k (ring_pow k a ((q - 1) DIV 2)):A`] CNT_VAL_ZERO) THEN
  ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0; NUMBER_FIELD_VALUATION_NEG] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`nf_residue_field (k:A ring) P`; `q - 1`]
    ROOTS_OF_UNITY_BOUND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NF_RESIDUE_FIELD; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    UNDISCH_TAC `3 <= q` THEN ARITH_TAC;
    STRIP_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC
   `CARD {z | z IN ring_carrier(nf_residue_field (k:A ring) P) /\
              ring_pow (nf_residue_field k P) z (q - 1) =
              ring_1 (nf_residue_field k P)}` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC
   `CARD (IMAGE (\R. nf_residue k P
                      (ring_div k (nf_ec_tcoord k R)
                                  (nf_ec_tcoord k (R0:(A#A)option))))
                (S:(A#A)option->bool))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`x:(A#A)option`; `y:(A#A)option`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!Q. Q IN ec_tors(k:A ring,ring_0 k,a,ring_0 k,b,c) q /\
          nf_ec_filt k P 1 Q /\ ~(Q = NONE)
          ==> nf_ec_filt k P mu Q /\
              ~nf_pmult k P (mu + 1) (nf_ec_tcoord k Q)`
    ASSUME_TAC THENL
     [X_GEN_TAC `Q:(A#A)option` THEN STRIP_TAC THEN
      USE_THEN "all" (MP_TAC o SPEC `Q:(A#A)option`) THEN
      EXPAND_TAC "S" THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY (fun t -> UNDISCH_TAC (mk_comb(mk_comb(`(IN):(A#A)option->
        ((A#A)option->bool)->bool`,t),`S:(A#A)option->bool`)) THEN
      EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC)
     [`x:(A#A)option`; `y:(A#A)option`] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `q:num`;
                   `mu:num`; `x:(A#A)option`; `y:(A#A)option`]
      CNT_TCOORD_DIFF) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY (fun t -> USE_THEN "all" (MP_TAC o SPEC t) THEN
      EXPAND_TAC "S" THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM]; STRIP_TAC])
     [`x:(A#A)option`; `y:(A#A)option`; `R0:(A#A)option`] THEN
    MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `q:num`;
        `ring_neg k (ring_pow k a ((q - 1) DIV 2)):A`;
        `nf_ec_tcoord k (R0:(A#A)option)`; t; `mu:num`] CNT_RATIO_ROOT) THEN
      ASM_REWRITE_TAC[RING_OF_NUM] THEN STRIP_TAC)
     [`nf_ec_tcoord k (x:(A#A)option)`;
      `nf_ec_tcoord k (y:(A#A)option)`] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`;
                   `nf_ec_tcoord k (R0:(A#A)option)`] NWA_PMULT_EXACT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
      check (fun th -> rand(concl th) = t)))
     [`nf_ec_tcoord k (x:(A#A)option)`;
      `nf_ec_tcoord k (y:(A#A)option)`;
      `nf_ec_tcoord k (R0:(A#A)option)`] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
      `ring_div k (nf_ec_tcoord k x) (nf_ec_tcoord k R0):A`;
      `ring_div k (nf_ec_tcoord k y) (nf_ec_tcoord k R0):A`]
      NF_RESIDUE_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_sub k (nf_ec_tcoord k x) (nf_ec_tcoord k y) =
      ring_mul k (nf_ec_tcoord k R0)
       (ring_sub k (ring_div k (nf_ec_tcoord k x) (nf_ec_tcoord k R0))
                   (ring_div k (nf_ec_tcoord k y) (nf_ec_tcoord k R0))):A`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_LDISTRIB; RING_DIV; FIELD_DIV_LMUL];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `1`;
      `nf_ec_tcoord k (R0:(A#A)option)`;
      `ring_sub k (ring_div k (nf_ec_tcoord k x) (nf_ec_tcoord k R0))
                  (ring_div k (nf_ec_tcoord k y) (nf_ec_tcoord k R0)):A`]
      NF_PMULT_MUL) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CARD_SUBSET THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    MAP_EVERY (fun t -> USE_THEN "all" (MP_TAC o SPEC t) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC])
     [`R:(A#A)option`; `R0:(A#A)option`] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `q:num`;
      `ring_neg k (ring_pow k a ((q - 1) DIV 2)):A`;
      `nf_ec_tcoord k (R0:(A#A)option)`; `nf_ec_tcoord k (R:(A#A)option)`;
      `mu:num`] CNT_RATIO_ROOT) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[NF_RESIDUE]]);;

let EC_FILT_MULT_TORSION_CARD = prove
 (`!(k:A ring) P a b c q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ring_char(nf_residue_field k P) = q /\
        ~(q = 2) /\
        nf_pint k P a /\ ~nf_pmult k P 1 a /\
        nf_pint k P b /\ nf_pint k P c /\
        nf_pint k P (ring_div k b (ring_of_num k q)) /\
        nf_pint k P (ring_div k c (ring_of_num k q)) /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k)
        ==> FINITE {R | R IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) q /\
                        nf_ec_filt k P 1 R} /\
            CARD {R | R IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) q /\
                      nf_ec_filt k P 1 R} <= q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`; `b:A`; `c:A`; `q:num`]
    CNT_CARD_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ o CONJUNCT1) THEN
  MATCH_MP_TAC(MESON[FINITE_SUBSET; CARD_SUBSET; LE_TRANS]
   `!s t:(A#A)option->bool n.
        FINITE t /\ CARD t <= n /\ s SUBSET t
        ==> FINITE s /\ CARD s <= n`) THEN
  EXISTS_TAC
   `(NONE:(A#A)option) INSERT
    {R | R IN ec_tors(k,ring_0 k,a,ring_0 k,b,c) q /\
         nf_ec_filt k P 1 R /\ ~(R = NONE)}` THEN
  ASM_SIMP_TAC[FINITE_INSERT; CARD_CLAUSES; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(q = 0)`;
      `CARD {R | R IN ec_tors(k:A ring,ring_0 k,a,ring_0 k,b,c) q /\
                 nf_ec_filt k P 1 R /\ ~(R = NONE)} <= q - 1`] THEN
    ARITH_TAC;
    REWRITE_TAC[SUBSET; IN_INSERT; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The case q = 2.                                                           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A set with at most one element besides z has at most two elements.        *)
(* ------------------------------------------------------------------------- *)

let TWO_CARD_LE_2 = prove
 (`!(s:B->bool) z.
        (!a b. a IN s /\ b IN s /\ ~(a = z) /\ ~(b = z) ==> a = b)
        ==> FINITE s /\ CARD s <= 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `?a:B. s SUBSET {z,a}` STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `?a:B. a IN s /\ ~(a = z)` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `a:B`;
      EXISTS_TAC `z:B`] THEN
    REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(s:B->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{z:B,a}` THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY];
    ASM_REWRITE_TAC[]] THEN
  TRANS_TAC LE_TRANS `CARD{z:B,a}` THEN REWRITE_TAC[CARD_LE_2] THEN
  MATCH_MP_TAC CARD_SUBSET THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY]);;

(* ------------------------------------------------------------------------- *)
(* The x-coordinate of a point with 2y + a1 x + a3 = 0 is a root of          *)
(* 4x^3 + b2 x^2 + 2 b4 x + b6.                                              *)
(* ------------------------------------------------------------------------- *)

let TWO_PSI2_ROOT = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 x y.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ec_vgy(k,a1,a2,a3,a4,a6) (x,y) = ring_0 k
        ==> ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k x 3))
             (ring_add k (ring_mul k (ec_b2(k,a1,a2,a3,a4,a6))
                                     (ring_pow k x 2))
               (ring_add k
                 (ring_mul k (ring_of_num k 2)
                             (ring_mul k (ec_b4(k,a1,a2,a3,a4,a6)) x))
                 (ec_b6(k,a1,a2,a3,a4,a6)))) =
            ring_0 k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve; ec_vgy; ec_b2; ec_b4; ec_b6] THEN
  STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* If b2 is a unit of v and b4, b6 are in v, the cubic 4x^3 + b2 x^2 +       *)
(* 2 b4 x + b6 has at most one root outside v.                               *)
(* ------------------------------------------------------------------------- *)

let TWO_ROOTS_UNIQUE = prove
 (`!(k:A ring) v m b2 b4 b6 x1 x2.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        b2 IN v /\ ~(b2 IN m) /\ b4 IN v /\ b6 IN v /\
        x1 IN ring_carrier k /\ ~(x1 IN v) /\
        x2 IN ring_carrier k /\ ~(x2 IN v) /\
        ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k x1 3))
         (ring_add k (ring_mul k b2 (ring_pow k x1 2))
           (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k b4 x1))
                       b6)) = ring_0 k /\
        ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k x2 3))
         (ring_add k (ring_mul k b2 (ring_pow k x2 2))
           (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k b4 x2))
                       b6)) = ring_0 k
        ==> x1 = x2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "add") (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "neg") (CONJUNCTS_THEN2
    (LABEL_TAC "lmul") (K ALL_TAC))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x1:A`]
    VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x2:A`]
    VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x1:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `x2:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `u1 = ring_inv k (x1:A)` THEN
  ABBREV_TAC `u2 = ring_inv k (x2:A)` THEN
  SUBGOAL_THEN
   `(u1:A) IN ring_carrier k /\ u2 IN ring_carrier k /\
    b2 IN ring_carrier k /\ b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
    u1 IN v /\ u2 IN v`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `x1:A = x2` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(u1:A = u2)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(x1:A = x2)` THEN
    REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_mul k x1 u2 = ring_1 k:A` THEN
    UNDISCH_TAC `ring_mul k x2 u2 = ring_1 k:A` THEN
    ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `c = ring_add k
         (ring_mul k (ring_of_num k 2) (ring_mul k b4 (ring_add k u1 u2)))
         (ring_mul k b6 (ring_add k (ring_mul k u1 (ring_add k u1 u2))
                                    (ring_mul k u2 u2))):A` THEN
  SUBGOAL_THEN `(c:A) IN m` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    SUBGOAL_THEN `ring_add k u1 u2 IN (m:A->bool)` ASSUME_TAC THENL
     [USE_THEN "add" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THEN
    USE_THEN "lmul" MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_sub k u1 u2) (ring_add k b2 c) = ring_0 k:A`
  MP_TAC THENL
   [EXPAND_TAC "c" THEN
    UNDISCH_TAC `ring_mul k x1 u1 = ring_1 k:A` THEN
    UNDISCH_TAC `ring_mul k x2 u2 = ring_1 k:A` THEN
    UNDISCH_TAC
     `ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k x1 3))
       (ring_add k (ring_mul k b2 (ring_pow k x1 2))
         (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k b4 x1))
                     b6)) = ring_0 k:A` THEN
    UNDISCH_TAC
     `ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k x2 3))
       (ring_add k (ring_mul k b2 (ring_pow k x2 2))
         (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k b4 x2))
                     b6)) = ring_0 k:A` THEN
    ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB;
               RING_ADD; RING_SUB_EQ_0] THEN
  DISCH_TAC THEN UNDISCH_TAC `~((b2:A) IN m)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `b2 = ring_neg k c:A` SUBST1_TAC THENL
   [UNDISCH_TAC `ring_add k b2 c = ring_0 k:A` THEN ZCC_PURE_RING_TAC;
    USE_THEN "neg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A point of E[2] other than O has 2y + a1 x + a3 = 0.                      *)
(* ------------------------------------------------------------------------- *)

let TWO_TORS_VGY = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        SOME(x,y) IN ec_tors(f,a1,a2,a3,a4,a6) 2
        ==> ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
            ec_vgy(f,a1,a2,a3,a4,a6) (x,y) = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `SOME(x:A,y:A) IN ec_tors(f,a1,a2,a3,a4,a6) 2` THEN
  REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] VLB_TWO_TORSION_IFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`ec_group(f,a1,a2,a3,a4,a6):((A#A)option)group`;
                 `SOME(x:A,y:A)`] GROUP_POW_2) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* If 2 does not divide c4 = b2^2 - 24 b4, then b2 is odd.                   *)
(* ------------------------------------------------------------------------- *)

let TWO_B2_ODD = prove
 (`!A1 A2 A3 A4 A6.
        ~((&2:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))
        ==> ~((&2:int) divides ec_b2(integer_ring,A1,A2,A3,A4,A6))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CONTRAPOS_THM; ec_c4; ring_sub; INTEGER_RING;
              INTEGER_RING_OF_NUM; INTEGER_RING_POW] THEN
  SPEC_TAC(`ec_b4(integer_ring,A1,A2,A3,A4,A6)`,`c:int`) THEN
  SPEC_TAC(`ec_b2(integer_ring,A1,A2,A3,A4,A6)`,`b:int`) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int` SUBST1_TAC) THEN
  EXISTS_TAC `(&2 * d pow 2 - &12 * c):int` THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* At a place over 2, two points of E[2] other than O with x outside v       *)
(* are equal (b2 is odd, so a unit of v).                                    *)
(* ------------------------------------------------------------------------- *)

let TWO_KERNEL_PAIR = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 v m x1 y1 x2 y2.
        field k /\ ring_char k = 0 /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ~((&2:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) 2 /\
        SOME(x1,y1) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) 2 /\
        ~(x1 IN v) /\
        SOME(x2,y2) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) 2 /\
        ~(x2 IN v)
        ==> x1 = x2 /\ y1 = y2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `2`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun (x,y) ->
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; x; y] TWO_TORS_VGY) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; x; y] TWO_PSI2_ROOT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; x; y] MRE_CURVE_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [`x1:A`,`y1:A`; `x2:A`,`y2:A`] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC TWO_ROOTS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `v:A->bool`; `m:A->bool`;
      `ec_b2(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6):A`;
      `ec_b4(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6):A`;
      `ec_b6(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6):A`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ZCC_INT_INVARIANTS] THEN
    ASM_SIMP_TAC[IN_SUBRING_INT; TWO_B2_ODD] THEN
    REWRITE_TAC[ec_b4; ec_b6] THEN CONJ_TAC THEN ZCC_VIN_TAC;
    DISCH_THEN SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `2`; `y1:A`; `y2:A`] ZCC_CANCEL_NUM_EQ) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC
     `ec_vgy(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) (x2,y1) = ring_0 k:A` THEN
    UNDISCH_TAC
     `ec_vgy(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) (x2,y2) = ring_0 k:A` THEN
    REWRITE_TAC[ec_vgy] THEN ZCC_PURE_RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The target.                                                               *)
(* ------------------------------------------------------------------------- *)

let EC_TWO_TORSION_KERNEL_CARD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ~((&2:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) 2
        ==> FINITE {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) 2 /\
                        (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))} /\
            CARD {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) 2 /\
                      (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))} <= 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MATCH_MP_TAC TWO_CARD_LE_2 THEN EXISTS_TAC `NONE:(A#A)option` THEN
  REWRITE_TAC[IN_ELIM_THM; FORALL_OPTION_THM; FORALL_PAIR_THM;
              option_DISTINCT; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN
  MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `v:A->bool`; `m:A->bool`; `x1:A`; `y1:A`;
                 `x2:A`; `y2:A`] TWO_KERNEL_PAIR) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Over Q-bar: q-torsion outside the zero component.                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* ASM part 1: lifting the node. For an odd prime q dividing Delta but not   *)
(* c4, some integer r makes q divide g'(r) and g(r), where g(X) = X^3 +      *)
(* b2 X^2 + 8 b4 X + 16 b6 (Y^2 = g(X) for X = 4x, Y = 8y + 4 a1 x + 4 a3):  *)
(* with 2 c4 r == 144 b6 - 8 b2 b4 (mod q), (2 c4)^2 g'(r) and (2 c4)^3 g(r) *)
(* are multiples of disc g = 64 (4 Delta) modulo q. Then q does not divide   *)
(* 3r + b2, as (3r + b2)^2 - 3 g'(r) = c4.                                   *)
(* ------------------------------------------------------------------------- *)

let ASM_PRIME_CANCEL = prove
 (`!p x y n.
        prime p /\ ~((&p:int) divides x) /\ (&p:int) divides (x pow n * y)
        ==> (&p:int) divides y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(&p:int) divides (x pow n * y)` THEN
  ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ] THEN
  ASM_MESON_TAC[INT_PRIME_DIVPOW; INT_PRIME]);;

let ASM_NODE_INT = prove
 (`!b2 b4 b6:int q.
        prime q /\ ~(q = 2) /\
        (&q:int) divides
         (b2 pow 2 * b4 pow 2 - &32 * b4 pow 3 - b2 pow 3 * b6 -
          &108 * b6 pow 2 + &36 * b2 * b4 * b6) /\
        ~((&q:int) divides (b2 pow 2 - &24 * b4))
        ==> ?r. (&q:int) divides (&3 * r pow 2 + &2 * b2 * r + &8 * b4) /\
                (&q:int) divides
                 (r pow 3 + b2 * r pow 2 + &8 * b4 * r + &16 * b6) /\
                ~((&q:int) divides (&3 * r + b2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `d:int` o REWRITE_RULE[int_divides])
                    ASSUME_TAC))) THEN
  SUBGOAL_THEN `int_prime(&q)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `~((&q:int) divides (&2 * (b2 pow 2 - &24 * b4)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ; GSYM num_divides; DIVIDES_PRIME_PRIME;
                 PRIME_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&2 * (b2 pow 2 - &24 * b4):int`;
                 `&144 * b6 - &8 * b2 * b4:int`; `&q:int`] INT_CONG_SOLVE) THEN
  ANTS_TAC THENL
   [ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:int` THEN
  REWRITE_TAC[int_congruent] THEN DISCH_THEN(X_CHOOSE_TAC `t:int`) THEN
  MATCH_MP_TAC(TAUT `(a /\ b) /\ (a ==> c) ==> a /\ b /\ c`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ASM_PRIME_CANCEL THEN
    EXISTS_TAC `&2 * (b2 pow 2 - &24 * b4):int` THENL
     [EXISTS_TAC `2`; EXISTS_TAC `3`] THEN
    ASM_REWRITE_TAC[int_divides] THENL
     [EXISTS_TAC
       `--(&576) * d + &6 * (&144 * b6 - &8 * b2 * b4) * t +
        &3 * &q * t pow 2 + &4 * b2 * (b2 pow 2 - &24 * b4) * t:int`;
      EXISTS_TAC
       `--(&64) * (&2 * b2 pow 3 - &72 * b2 * b4 + &432 * b6) * d +
        &3 * (&144 * b6 - &8 * b2 * b4) pow 2 * t +
        &3 * &q * (&144 * b6 - &8 * b2 * b4) * t pow 2 +
        &q pow 2 * t pow 3 +
        &4 * b2 * (b2 pow 2 - &24 * b4) * (&144 * b6 - &8 * b2 * b4) * t +
        &2 * b2 * (b2 pow 2 - &24 * b4) * &q * t pow 2 +
        &32 * b4 * (b2 pow 2 - &24 * b4) pow 2 * t:int`] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    DISCH_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~((&q:int) divides (b2 pow 2 - &24 * b4))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `b2 pow 2 - &24 * b4:int =
      (&3 * r + b2) * (&3 * r + b2) -
      &3 * (&3 * r pow 2 + &2 * b2 * r + &8 * b4)`
    SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC INT_DIVIDES_SUB THEN
    ASM_SIMP_TAC[INT_DIVIDES_LMUL; INT_DIVIDES_RMUL]]);;

let ASM_NODE_LIFT = prove
 (`!A1 A2 A3 A4 A6 q.
        prime q /\ ~(q = 2) /\
        (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))
        ==> ?r a b c.
              a = &3 * r + (A1 pow 2 + &4 * A2) /\
              b = &3 * r pow 2 + &2 * (A1 pow 2 + &4 * A2) * r +
                  &8 * (&2 * A4 + A1 * A3) /\
              c = r pow 3 + (A1 pow 2 + &4 * A2) * r pow 2 +
                  &8 * (&2 * A4 + A1 * A3) * r +
                  &16 * (A3 pow 2 + &4 * A6) /\
              (&q:int) divides b /\ (&q:int) divides c /\
              ~((&q:int) divides a) /\
              ec_disc(integer_ring,&0,a,&0,b,c) =
              &4096 * ec_disc(integer_ring,A1,A2,A3,A4,A6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`A1 pow 2 + &4 * A2:int`; `&2 * A4 + A1 * A3:int`;
                 `A3 pow 2 + &4 * A6:int`; `q:num`] ASM_NODE_INT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `(&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)` THEN
      MATCH_MP_TAC(INTEGER_RULE
       `!q x y:int. y = &4 * x ==> q divides x ==> q divides y`) THEN
      REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; ring_sub;
                  INTEGER_RING; INTEGER_RING_OF_NUM; INTEGER_RING_POW] THEN
      CONV_TAC INT_RING;
      UNDISCH_TAC
       `~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))` THEN
      MATCH_MP_TAC(TAUT `(p <=> q) ==> ~p ==> ~q`) THEN AP_TERM_TAC THEN
      REWRITE_TAC[ec_c4; ec_b2; ec_b4; ring_sub;
                  INTEGER_RING; INTEGER_RING_OF_NUM; INTEGER_RING_POW] THEN
      INT_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `r:int` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`r:int`; `&3 * r + (A1 pow 2 + &4 * A2):int`;
      `&3 * r pow 2 + &2 * (A1 pow 2 + &4 * A2) * r +
       &8 * (&2 * A4 + A1 * A3):int`;
      `r pow 3 + (A1 pow 2 + &4 * A2) * r pow 2 +
       &8 * (&2 * A4 + A1 * A3) * r + &16 * (A3 pow 2 + &4 * A6):int`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; ring_sub;
                INTEGER_RING; INTEGER_RING_OF_NUM; INTEGER_RING_POW] THEN
    CONV_TAC INT_RING]);;

(* ------------------------------------------------------------------------- *)
(* ASM part 2: the change of variables. With a = 3r + b2, b = g'(r) and      *)
(* c = g(r), the model Y^2 = X^3 + a X^2 + b X + c becomes the given model   *)
(* under (u,r,s,t) = (2,-r,a1,4 a3), that is X = 4x - r and                  *)
(* Y = 8y + 4 a1 x + 4 a3.                                                   *)
(* ------------------------------------------------------------------------- *)

let ASM_COV_SHIFT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 r a b c.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        a = &3 * r + (A1 pow 2 + &4 * A2) /\
        b = &3 * r pow 2 + &2 * (A1 pow 2 + &4 * A2) * r +
            &8 * (&2 * A4 + A1 * A3) /\
        c = r pow 3 + (A1 pow 2 + &4 * A2) * r pow 2 +
            &8 * (&2 * A4 + A1 * A3) * r + &16 * (A3 pow 2 + &4 * A6)
        ==> ec_cov(k,ring_0 k,ring_of_int k a,ring_0 k,ring_of_int k b,
                   ring_of_int k c)
                  (ring_of_num k 2,ring_neg k (ring_of_int k r),
                   ring_of_int k A1,ring_mul k (ring_of_num k 4)
                                               (ring_of_int k A3)) =
            (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC))) THEN
  REWRITE_TAC[ec_cov; PAIR_EQ] THEN
  REWRITE_TAC[RING_OF_INT_ADD; RING_OF_INT_MUL; RING_OF_INT_POW;
              RING_OF_INT_NEG; RING_OF_INT_SUB; RING_OF_INT_OF_NUM] THEN
  MAP_EVERY (fun (t,v) ->
     MP_TAC(ISPECL [`k:A ring`; t] RING_OF_INT) THEN
     SPEC_TAC(mk_comb(`ring_of_int (k:A ring)`,t),v) THEN GEN_TAC THEN
     DISCH_TAC)
   [`A1:int`,`x1:A`; `A2:int`,`x2:A`; `A3:int`,`x3:A`; `A4:int`,`x4:A`;
    `A6:int`,`x6:A`; `r:int`,`rr:A`] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
  ASM_SIMP_TAC[RING_POW; RING_OF_NUM; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
  TRY RING_CARRIER_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* ASM part 3: the model y^2 = x^3 + a x^2 + b x + c (a, b, c integers,      *)
(* q | b, q | c, q !| a, q odd) over Q-bar. Its q-torsion lies over a       *)
(* number field e (EC_VREDUCE_NUMBER_FIELD) where membership in v is         *)
(* P-integrality for P = m INTER O_e and E_1 is "x not P-integral"           *)
(* (NF_EC_FILT_POINT): EC_FILT_MULT_TORSION_CARD bounds the points that are *)
(* O or have x not in v.                                                     *)
(* ------------------------------------------------------------------------- *)

(* Integers at P: residue characteristic q, P-integral, in P iff q | z.     *)

let ASM_NF_INT_FACTS = prove
 (`!(k:A ring) v m q e.
        prime q /\ valuation_lies_over k (v,m) q /\
        number_field(subfield_generated k e) /\
        prime_ideal (ring_of_integers(subfield_generated k e))
          (m INTER ring_carrier(ring_of_integers(subfield_generated k e))) /\
        ~(m INTER ring_carrier(ring_of_integers(subfield_generated k e)) =
          {ring_0 k})
        ==> ring_char(nf_residue_field (subfield_generated k e)
                (m INTER ring_carrier(ring_of_integers
                                        (subfield_generated k e)))) = q /\
            (!z. nf_pint (subfield_generated k e)
                   (m INTER ring_carrier(ring_of_integers
                                          (subfield_generated k e)))
                   (ring_of_int k z)) /\
            (!z. nf_pmult (subfield_generated k e)
                   (m INTER ring_carrier(ring_of_integers
                                          (subfield_generated k e)))
                   1 (ring_of_int k z) <=> (&q:int) divides z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(m INTER ring_carrier(ring_of_integers(subfield_generated k e)) =
      {ring_0(subfield_generated k (e:A->bool))})`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. ring_of_int k z IN
        ring_carrier(ring_of_integers(subfield_generated k (e:A->bool)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `z:int`]
      RING_OF_INT_IN_RING_OF_INTEGERS) THEN
    REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. nf_pmult (subfield_generated k e)
          (m INTER ring_carrier(ring_of_integers
                                 (subfield_generated k (e:A->bool))))
          1 (ring_of_int k z) <=> (&q:int) divides z`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) NFV_PMULT_ONE_INTEGER o
      lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[IN_INTER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NF_PINT_INTEGER] THEN
  MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`;
                 `m INTER ring_carrier(ring_of_integers
                                       (subfield_generated k (e:A->bool)))`]
    NF_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPEC `q:num` o CONJUNCT1)) THEN
  REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED; GSYM RING_OF_INT_OF_NUM] THEN
  ASM_SIMP_TAC[DIVIDES_PRIME_PRIME] THEN
  REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED] THEN
  ASM_REWRITE_TAC[INT_DIVIDES_REFL]);;

(* Exact division by q in characteristic 0.                                 *)

let ASM_DIV_INT = prove
 (`!(f:A ring) q b.
        field f /\ ring_char f = 0 /\ ~(q = 0)
        ==> ring_div f (ring_of_int f (&q * b)) (ring_of_num f q) =
            ring_of_int f b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
  ASM_REWRITE_TAC[RING_OF_INT; RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO;
                  RING_OF_INT_MUL; RING_OF_INT_OF_NUM] THEN
  MATCH_MP_TAC RING_MUL_SYM THEN REWRITE_TAC[RING_OF_INT; RING_OF_NUM]);;

(* The kernel set over k is the E_1 part of E[q] over the number field.     *)

let ASM_KERNEL_TRANSFER = prove
 (`!(k:A ring) a b c q v m e.
        field k /\ ring_char k = 0 /\
        ~(ec_disc(integer_ring,&0,a,&0,b,c) = &0) /\
        e subfield_of k /\ ring_carrier(subfield_generated k e) = e /\
        number_field(subfield_generated k e) /\
        prime_ideal (ring_of_integers(subfield_generated k e))
          (m INTER ring_carrier(ring_of_integers(subfield_generated k e))) /\
        ~(m INTER ring_carrier(ring_of_integers(subfield_generated k e)) =
          {ring_0 k}) /\
        (!x. x IN e
             ==> (x IN v <=>
                  nf_pint (subfield_generated k e)
                   (m INTER ring_carrier(ring_of_integers
                                          (subfield_generated k e))) x)) /\
        (!x y. SOME(x,y) IN
               ec_tors (k,ring_0 k,ring_of_int k a,ring_0 k,ring_of_int k b,
                        ring_of_int k c) q
               ==> x IN e /\ y IN e) /\
        (!z. nf_pint (subfield_generated k e)
               (m INTER ring_carrier(ring_of_integers
                                      (subfield_generated k e)))
               (ring_of_int k z))
        ==> {R | R IN ec_tors (k,ring_0 k,ring_of_int k a,ring_0 k,
                               ring_of_int k b,ring_of_int k c) q /\
                 (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))} =
            {R | R IN ec_tors (subfield_generated k e,ring_0 k,
                               ring_of_int k a,ring_0 k,
                               ring_of_int k b,ring_of_int k c) q /\
                 nf_ec_filt (subfield_generated k e)
                   (m INTER ring_carrier(ring_of_integers
                                          (subfield_generated k e))) 1 R}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `&0:int`; `a:int`; `&0:int`; `b:int`; `c:int`;
                 `e:A->bool`] GXA_SUBFIELD_CURVE) THEN
  ASM_REWRITE_TAC[RING_OF_INT_0] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; IN_ELIM_THM; ec_tors;
              option_DISTINCT; option_INJ; CONJUNCT1 nf_ec_filt] THEN
  REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[CONJUNCT1 ec_curve]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; UNWIND_THM1; EXISTS_REFL;
              GSYM CONJ_ASSOC] THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_0 k,ring_of_int k a,ring_0 k,ring_of_int k b,
              ring_of_int k c) (SOME(x,y)) /\
    group_pow (ec_group (k,ring_0 k,ring_of_int k a,ring_0 k,
                         ring_of_int k b,ring_of_int k c)) (SOME(x,y)) q =
    NONE
    ==> (x:A) IN e /\ (y:A) IN e`
  MP_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_CASES_TAC `(x:A) IN e /\ (y:A) IN e` THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `ec_curve (k,ring_0 k,ring_of_int k a,ring_0 k,ring_of_int k b,
                ring_of_int k c) (SOME(x:A,y:A))` THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`;
                   `m INTER ring_carrier(ring_of_integers
                                         (subfield_generated k (e:A->bool)))`;
                   `ring_of_int k a:A`; `ring_of_int k b:A`;
                   `ring_of_int k c:A`; `x:A`; `y:A`] NF_EC_FILT_POINT) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]);
    UNDISCH_TAC `~((x:A) IN e /\ (y:A) IN e)` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC TAUT]);;

(* The bound for the shifted model.                                          *)

let ASM_NODAL_KERNEL_CARD = prove
 (`!(k:A ring) a b c q v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,&0,a,&0,b,c) = &0) /\
        prime q /\ ~(q = 2) /\
        (&q:int) divides b /\ (&q:int) divides c /\ ~((&q:int) divides a) /\
        valuation_lies_over k (v,m) q
        ==> FINITE {R | R IN ec_tors (k,ring_0 k,ring_of_int k a,ring_0 k,
                                      ring_of_int k b,ring_of_int k c) q /\
                        (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))} /\
            CARD {R | R IN ec_tors (k,ring_0 k,ring_of_int k a,ring_0 k,
                                    ring_of_int k b,ring_of_int k c) q /\
                      (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))} <= q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `&0:int`; `a:int`; `&0:int`; `b:int`; `c:int`;
                 `q:num`; `q:num`; `v:A->bool`; `m:A->bool`]
    EC_VREDUCE_NUMBER_FIELD) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; RING_OF_INT_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`; `e:A->bool`]
    ASM_NF_INT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `q:num`; `v:A->bool`;
                 `m:A->bool`; `e:A->bool`] ASM_KERNEL_TRANSFER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `field(subfield_generated k (e:A->bool)) /\
    ring_char(subfield_generated k (e:A->bool)) = 0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; RING_CHAR_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pint (subfield_generated k e)
     (m INTER ring_carrier(ring_of_integers
                            (subfield_generated k (e:A->bool))))
     (ring_div (subfield_generated k e) (ring_of_int k b)
               (ring_of_num (subfield_generated k e) q)) /\
    nf_pint (subfield_generated k e)
     (m INTER ring_carrier(ring_of_integers
                            (subfield_generated k (e:A->bool))))
     (ring_div (subfield_generated k e) (ring_of_int k c)
               (ring_of_num (subfield_generated k e) q))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `q:num`]
      ASM_DIV_INT) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ; RING_OF_INT_SUBFIELD_GENERATED] THEN
    DISCH_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`(&q:int) divides b`; `(&q:int) divides c`] THEN
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:int` SUBST1_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `b1:int` SUBST1_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(subfield_generated k e,ring_0 k,ring_of_int k a,ring_0 k,
              ring_of_int k b,ring_of_int k c) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `&0:int`; `a:int`;
                   `&0:int`; `b:int`; `c:int`] GXA_EC_DISC_INT) THEN
    ASM_REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED; RING_OF_INT_0;
                    CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`;
                 `m INTER ring_carrier(ring_of_integers
                                       (subfield_generated k (e:A->bool)))`;
                 `ring_of_int k a:A`; `ring_of_int k b:A`; `ring_of_int k c:A`;
                 `q:num`] EC_FILT_MULT_TORSION_CARD) THEN
  REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* ASM part 4: over Q-bar. At most q points of E[q] are O or have x not in  *)
(* v (q = 2: EC_TWO_TORSION_KERNEL_CARD; q odd: the change of variables of  *)
(* part 2 maps E'[q] onto E[q] with x = (X + r)/4, and 4 is a unit at v).    *)
(* ------------------------------------------------------------------------- *)

let ASM_VAL_QUARTER = prove
 (`!(k:A ring) v m q X r.
        prime q /\ ~(q = 2) /\ valuation_lies_over k (v,m) q /\ X IN v
        ==> ring_div k (ring_sub k X (ring_neg k (ring_of_int k r)))
                       (ring_pow k (ring_of_num k 2) 2) IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_pow k (ring_of_num k 2) 2:A`] ZCC_VAL_UNIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_POW; IN_SUBRING_NUM] THEN
    REWRITE_TAC[GSYM RING_OF_NUM_EXP] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
    ASM_REWRITE_TAC[GSYM num_divides] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`2`; `q:num`; `2`] PRIME_DIVEXP) THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_NEG; IN_SUBRING_INT]]);;

let EC_RESIDUE_TORSION_KERNEL_CARD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q
        ==> FINITE {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) q /\
                        (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))} /\
            CARD {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) q /\
                      (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))} <= q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `q = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC(ISPEC `k:A ring` EC_TWO_TORSION_KERNEL_CARD) THEN
    EXISTS_TAC `m:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `q:num`]
    ASM_NODE_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int` (X_CHOOSE_THEN `a:int`
   (X_CHOOSE_THEN `b:int` (X_CHOOSE_THEN `c:int` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `r:int`; `a:int`; `b:int`; `c:int`]
    ASM_COV_SHIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    CONV_TAC NUM_REDUCE_CONV;
    DISCH_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:int`; `b:int`; `c:int`; `q:num`;
                 `v:A->bool`; `m:A->bool`] ASM_NODAL_KERNEL_CARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_ENTIRE] THEN CONV_TAC INT_REDUCE_CONV;
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `ring_of_int k a:A`;
                 `ring_0 k:A`; `ring_of_int k b:A`; `ring_of_int k c:A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `ring_of_num k 2:A`;
                 `ring_neg k (ring_of_int k r):A`; `ring_of_int k A1:A`;
                 `ring_mul k (ring_of_num k 4) (ring_of_int k A3):A`;
                 `q:num`] QGB_EC_COV_TORS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_0; RING_OF_INT; RING_OF_NUM; RING_NEG; RING_MUL] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    CONV_TAC NUM_REDUCE_CONV;
    DISCH_TAC] THEN
  MATCH_MP_TAC(MESON[FINITE_SUBSET; FINITE_IMAGE; CARD_SUBSET_IMAGE;
                     LE_TRANS]
   `!(f:(A#A)option->(A#A)option) s t n.
        s SUBSET IMAGE f t /\ FINITE t /\ CARD t <= n
        ==> FINITE s /\ CARD s <= n`) THEN
  EXISTS_TAC
   `ec_cov_point k (ring_of_num k 2,ring_neg k (ring_of_int k r),
                    ring_of_int k A1,
                    ring_mul k (ring_of_num k 4) (ring_of_int (k:A ring) A3))`
  THEN
  EXISTS_TAC
   `{R | R IN ec_tors (k,ring_0 k,ring_of_int k a,ring_0 k,
                       ring_of_int k b,ring_of_int (k:A ring) c) q /\
         (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))}` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `R:(A#A)option` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:(A#A)option`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  EXISTS_TAC `R0:(A#A)option` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  SPEC_TAC(`R0:(A#A)option`,`R0:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point;
              option_DISTINCT; option_INJ; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`X:A`; `Y:A`] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; UNWIND_THM1; EXISTS_REFL;
              GSYM CONJ_ASSOC] THEN
  ONCE_REWRITE_TAC[CONTRAPOS_THM] THEN
  DISCH_TAC THEN MATCH_MP_TAC ASM_VAL_QUARTER THEN
  EXISTS_TAC `m:A->bool` THEN EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 5: consequences. E_0[q] lies in the kernel set                       *)
(* (EC_ZERO_COMPONENT_RESIDUE_TORSION) and E[q] has q^2 > q points, so some  *)
(* q-torsion point is outside E_0; with EC_TORSION_NOT_ZERO_COMPONENT for l  *)
(* <> q, some l-torsion point is outside E_0 for every prime l; and E_0[q]   *)
(* has exactly q points (the lower bound by                                  *)
(* EC_ZERO_COMPONENT_TORSION_CARD_GE, EC_TORSION_ZERO_COMPONENT_NONZERO for  *)
(* q = 2).                                                                   *)
(* ------------------------------------------------------------------------- *)

let EC_TORSION_RESIDUE_NOT_ZERO_COMPONENT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q
        ==> ?R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) q /\
                ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MATCH_MP_TAC(MESON[]
   `!P Q. ~(!R:(A#A)option. P R ==> Q R) ==> ?R. P R /\ ~Q R`) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `{R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) q /\
         (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))} =
    ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6) q`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `R:(A#A)option` THEN EQ_TAC THENL
     [SIMP_TAC[]; DISCH_TAC THEN ASM_REWRITE_TAC[]] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `R:(A#A)option`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `R:(A#A)option`] EC_ZERO_COMPONENT_RESIDUE_TORSION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
    EC_RESIDUE_TORSION_KERNEL_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `q:num`] EC_TORSION_CARD) THEN
  ASM_SIMP_TAC[RING_OF_INT; GXA_EC_DISC_INT; DIVIDES_ZERO; PRIME_IMP_NZ] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o REWRITE_RULE[GSYM ec_tors]) THEN
  REWRITE_TAC[EXP_2; NOT_LE] THEN
  MATCH_MP_TAC(ARITH_RULE `2 <= l /\ 2 * l <= l * l ==> l < l * l`) THEN
  ASM_SIMP_TAC[LE_MULT_RCANCEL; PRIME_GE_2]);;

let EC_TORSION_NOT_ZERO_COMPONENT_MULTIPLICATIVE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q l v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\ prime l
        ==> ?R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) l /\
                ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `l:num = q` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC EC_TORSION_RESIDUE_NOT_ZERO_COMPONENT THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC EC_TORSION_NOT_ZERO_COMPONENT THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]]);;

let EC_ZERO_COMPONENT_RESIDUE_TORSION_CARD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q
        ==> FINITE {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) q /\
                        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} /\
            CARD {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) q /\
                      ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} = q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
    EC_RESIDUE_TORSION_KERNEL_CARD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `s = {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6) q /\
             (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))}` THEN
  ABBREV_TAC
   `z = {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6) q /\
             ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(z:(A#A)option->bool) SUBSET s` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["z"; "s"] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `R:(A#A)option` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `R:(A#A)option`] EC_ZERO_COMPONENT_RESIDUE_TORSION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(z:(A#A)option->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
   [TRANS_TAC LE_TRANS `CARD(s:(A#A)option->bool)` THEN
    ASM_SIMP_TAC[CARD_SUBSET];
    ALL_TAC] THEN
  ASM_CASES_TAC `q = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `2`; `2`; `v:A->bool`; `m:A->bool`]
      EC_TORSION_ZERO_COMPONENT_NONZERO) THEN
    ASM_REWRITE_TAC[PRIME_2] THEN
    DISCH_THEN(X_CHOOSE_THEN `R:(A#A)option` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `{R,NONE} SUBSET (z:(A#A)option->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN
      REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM] THEN
      X_GEN_TAC `R':(A#A)option` THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ec_zero_component] THEN
      MATCH_MP_TAC FPC_TORS2_NONE THEN ASM_REWRITE_TAC[RING_OF_INT];
      MP_TAC(ISPECL [`{R,NONE}:(A#A)option->bool`; `z:(A#A)option->bool`]
        CARD_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
      ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN ARITH_TAC];
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `q:num`; `v:A->bool`; `m:A->bool`]
      EC_ZERO_COMPONENT_TORSION_CARD_GE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_echeightone_iface;;
type_invention_error := ellport_echeightone_tie;;
