(* ========================================================================= *)
(* Ideles and divisors. For a Dedekind domain r, divisor_group r is the free *)
(* abelian group of Library/grouptheory.ml on the nonzero primes of r. For a *)
(* Dedekind domain it is isomorphic to the group of nonzero fractional       *)
(* ideals.                                                                   *)
(*                                                                           *)
(* The content finite_idele_content r a of a finite idele a (a unit of       *)
(* finite_adele_ring r, FLT/adeles.ml) is the divisor whose coefficient at   *)
(* P is finite_adele_valuation r P a.                                        *)
(* Main results: the coefficients of the content are the valuations          *)
(* (FINITE_IDELE_CONTENT_COUNT); the content                                 *)
(* is a homomorphism from the idele group onto the divisor group             *)
(* (FINITE_IDELE_CONTENT_HOMOMORPHISM, FINITE_IDELE_CONTENT_SURJECTIVE)      *)
(* whose kernel is the unit group of the integral adeles                     *)
(* (FINITE_IDELE_CONTENT_EQ_0); the content of the diagonal idele of x is    *)
(* the principal divisor of x (FINITE_IDELE_CONTENT_PRINCIPAL); the divisors *)
(* prime to an ideal m form a subgroup                                       *)
(* (COPRIME_DIVISORS_SUBGROUP, with w dividing m                             *)
(* read as m SUBSET w), and the content lies in it iff the valuations vanish *)
(* at the primes over m (FINITE_IDELE_CONTENT_COPRIME);                      *)
(* and for a map f from the primes                                           *)
(* to an abelian group G, divisor_symbol r G f is the homomorphism from the  *)
(* divisors to G with value f P at P (DIVISOR_SYMBOL_HOMOMORPHISM,           *)
(* DIVISOR_SYMBOL_OF), whose value on a content is                           *)
(* the product of the f P to the powers of the valuations                    *)
(* (FINITE_IDELE_CONTENT_SYMBOL).                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 12 theorems of this file are kept.   *)

needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "FLT/adeles.ml";;

(* ------------------------------------------------------------------------- *)
(* Divisors and the content of an idele. The divisor group of r is the free  *)
(* abelian group on its nonzero primes. The content of a unit a of           *)
(* finite_adele_ring r has coefficient finite_adele_valuation r P a at each  *)
(* nonzero prime P (DEST_FRAG_FINITE_IDELE_CONTENT,                          *)
(* FINITE_IDELE_CONTENT_COUNT), finitely many of which are nonzero           *)
(* (FINITE_ADELE_VALUATION_FINITE), so it is a divisor                       *)
(* (FINITE_IDELE_CONTENT_DIVISOR). The valuations are additive               *)
(* (FINITE_ADELE_VALUATION_MUL), so the content is a homomorphism from the   *)
(* idele group (FINITE_IDELE_CONTENT_HOMOMORPHISM); its kernel is the unit   *)
(* group of the integral adeles (FINITE_IDELE_CONTENT_EQ_0, from             *)
(* FINITE_ADELE_VALUATION_EQ_0), and it is onto, by ideles with prescribed   *)
(* nonnegative valuations for the two halves of a divisor                    *)
(* (FINITE_IDELE_CONTENT_SURJECTIVE, from                                    *)
(* FINITE_IDELE_PRESCRIBED_VALUATIONS).                                      *)
(* ------------------------------------------------------------------------- *)

let divisor_group = new_definition
 `divisor_group (r:A ring) =
        free_abelian_group {P | prime_ideal r P /\ ~(P = {ring_0 r})}`;;

let finite_idele_content = new_definition
 `finite_idele_content (r:A ring) a =
        mk_frag (\P. if prime_ideal r P /\ ~(P = {ring_0 r})
                     then finite_adele_valuation r P a else &0)`;;

let DEST_FRAG_FINITE_IDELE_CONTENT = prove
 (`!r:A ring a.
        dedekind_domain r /\ ring_unit (finite_adele_ring r) a
        ==> dest_frag(finite_idele_content r a) =
            \P. if prime_ideal r P /\ ~(P = {ring_0 r})
                then finite_adele_valuation r P a else &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_idele_content] THEN
  REWRITE_TAC[GSYM(CONJUNCT2 frag_tybij)] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
                   ~(finite_adele_valuation r P (a:(A->bool)->
                       (num->A->bool)#(num->A->bool)->bool) = &0)}` THEN
  ASM_SIMP_TAC[FINITE_ADELE_VALUATION_FINITE] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

let FINITE_IDELE_CONTENT_COUNT = prove
 (`!r:A ring a P.
        dedekind_domain r /\ ring_unit (finite_adele_ring r) a /\
        prime_ideal r P /\ ~(P = {ring_0 r})
        ==> dest_frag(finite_idele_content r a) P =
            finite_adele_valuation r P a`,
  SIMP_TAC[DEST_FRAG_FINITE_IDELE_CONTENT]);;

let FINITE_IDELE_CONTENT_DIVISOR = prove
 (`!r:A ring a.
        dedekind_domain r /\ ring_unit (finite_adele_ring r) a
        ==> finite_idele_content r a IN group_carrier(divisor_group r)`,
  SIMP_TAC[divisor_group; FREE_ABELIAN_GROUP; IN_ELIM_THM; frag_support;
           DEST_FRAG_FINITE_IDELE_CONTENT; SUBSET] THEN
  MESON_TAC[]);;

let FINITE_IDELE_CONTENT_HOMOMORPHISM = prove
 (`!r:A ring.
        dedekind_domain r
        ==> group_homomorphism(unit_group(finite_adele_ring r),divisor_group r)
                              (finite_idele_content r)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[FINITE_IDELE_CONTENT_DIVISOR] THEN
  MAP_EVERY X_GEN_TAC
   [`a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  STRIP_TAC THEN REWRITE_TAC[divisor_group; FREE_ABELIAN_GROUP] THEN
  REWRITE_TAC[FRAG_EQ; DEST_FRAG_ADD] THEN
  ASM_SIMP_TAC[DEST_FRAG_FINITE_IDELE_CONTENT; RING_UNIT_MUL] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `P:A->bool` THEN
  REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[INT_ADD_LID] THEN
  MATCH_MP_TAC FINITE_ADELE_VALUATION_MUL THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; FINITE_IDELE_COMPONENT_NONZERO]);;

let FINITE_IDELE_CONTENT_EQ_0 = prove
 (`!r:A ring a.
        dedekind_domain r /\ ring_unit (finite_adele_ring r) a
        ==> (finite_idele_content r a = frag_0 <=>
             ring_unit (subring_generated (finite_adele_ring r)
                                          (integral_finite_adeles r)) a)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM FINITE_ADELE_VALUATION_EQ_0] THEN
  ASM_SIMP_TAC[FRAG_EQ; DEST_FRAG_FINITE_IDELE_CONTENT; DEST_FRAG_0] THEN
  GEN_REWRITE_TAC LAND_CONV [FUN_EQ_THM] THEN REWRITE_TAC[] THEN
  MESON_TAC[]);;

let FINITE_IDELE_CONTENT_SURJECTIVE = prove
 (`!r:A ring d.
        dedekind_domain r /\ d IN group_carrier(divisor_group r)
        ==> ?a. ring_unit (finite_adele_ring r) a /\
                finite_idele_content r a = d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[divisor_group; FREE_ABELIAN_GROUP] THEN
  REWRITE_TAC[IN_ELIM_THM; frag_support; SUBSET] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `\P:A->bool. num_of_int(max (--(dest_frag d P)) (&0))`]
    FINITE_IDELE_PRESCRIBED_VALUATIONS) THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `\P:A->bool. num_of_int(max (dest_frag d P) (&0))`]
    FINITE_IDELE_PRESCRIBED_VALUATIONS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `FINITE {P:A->bool | ~(dest_frag d P = &0)}` ASSUME_TAC THENL
   [REWRITE_TAC[REWRITE_RULE[frag_support] FINITE_FRAG_SUPPORT]; ALL_TAC] THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      FINITE_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC `dest_frag d (P:A->bool) = &0` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[NUM_OF_INT_OF_NUM];
    DISCH_THEN(X_CHOOSE_THEN
      `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool` STRIP_ASSUME_TAC)] THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      FINITE_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC `dest_frag d (P:A->bool) = &0` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[NUM_OF_INT_OF_NUM];
    DISCH_THEN(X_CHOOSE_THEN
      `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `ring_mul (finite_adele_ring r) a
               (ring_inv (finite_adele_ring r) (b:(A->bool)->(num->A->bool)#
                 (num->A->bool)->bool))` THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN
  ASM_SIMP_TAC[FRAG_EQ; DEST_FRAG_FINITE_IDELE_CONTENT; RING_UNIT_MUL;
               RING_UNIT_INV] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `P:A->bool` THEN
  REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [ALL_TAC; ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring r)
      (ring_inv (finite_adele_ring r) (b:(A->bool)->(num->A->bool)#
        (num->A->bool)->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `ring_inv (finite_adele_ring r) (b:(A->bool)->(num->A->bool)#
                    (num->A->bool)->bool)`; `P:A->bool`]
    FINITE_IDELE_COMPONENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) FINITE_ADELE_VALUATION_MUL o
    lhand o snd) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_UNIT_INV; RING_INV;
               FINITE_IDELE_COMPONENT_NONZERO] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[FINITE_ADELE_VALUATION_INV] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_LE_MAX; INT_LE_REFL] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Principal divisors. For a field of fractions k of r and nonzero x IN k,   *)
(* principal_divisor (r,k) h x has coefficient dedekind_valuation (r,k) h P  *)
(* x at P; it is the content of the diagonal idele of x                      *)
(* (FINITE_IDELE_CONTENT_PRINCIPAL, by FINITE_ADELE_VALUATION_MAP).          *)
(* ------------------------------------------------------------------------- *)

let principal_divisor = new_definition
 `principal_divisor (r:A ring,k:B ring) (h:A->B) x =
        mk_frag (\P. if prime_ideal r P /\ ~(P = {ring_0 r})
                     then dedekind_valuation (r,k) h P x else &0)`;;

let FINITE_IDELE_CONTENT_PRINCIPAL = prove
 (`!r k (h:A->B) x.
        dedekind_domain r /\ field_of_fractions (r,k) h /\
        x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> finite_idele_content r (finite_adele_map (r,k) h x) =
            principal_divisor (r,k) h x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[finite_idele_content; principal_divisor] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `P:A->bool` THEN
  REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FINITE_ADELE_VALUATION_MAP THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Divisors prime to a modulus, and divisor symbols. For an ideal m,         *)
(* coprime_divisors r m is the subgroup of divisors with coefficient 0 at    *)
(* the primes containing m (COPRIME_DIVISORS_SUBGROUP), and the content of   *)
(* an idele lies in it iff its valuations at those primes vanish             *)
(* (FINITE_IDELE_CONTENT_COPRIME). For f from the primes into an abelian     *)
(* group G, divisor_symbol r G f sends a divisor to the product of the       *)
(* powers f P ^ (coefficient at P); it is a homomorphism                     *)
(* (DIVISOR_SYMBOL_HOMOMORPHISM, from GROUP_SUM_MUL) with value f P on the   *)
(* prime divisor P (DIVISOR_SYMBOL_OF), and on a content it is the product   *)
(* of the f P to the powers of the valuations (FINITE_IDELE_CONTENT_SYMBOL). *)
(* ------------------------------------------------------------------------- *)

let divisor_symbol = new_definition
 `divisor_symbol (r:A ring) (G:B group) f d =
        group_sum G {P | prime_ideal r P /\ ~(P = {ring_0 r})}
                  (\P. group_zpow G (f P) (dest_frag d P))`;;

let DIVISOR_SYMBOL_HOMOMORPHISM = prove
 (`!(r:A ring) (G:B group) f.
        abelian_group G /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r}) ==> f P IN group_carrier G)
        ==> group_homomorphism(divisor_group r,G) (divisor_symbol r G f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[divisor_symbol; GROUP_SUM] THEN
  REWRITE_TAC[divisor_group; FREE_ABELIAN_GROUP; DEST_FRAG_ADD] THEN
  MAP_EVERY X_GEN_TAC [`d:(A->bool)frag`; `e:(A->bool)frag`] THEN
  DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) GROUP_SUM_MUL o rand o snd) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `frag_support(d:(A->bool)frag)` THEN
      REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET; IN_ELIM_THM; frag_support] THEN
      MESON_TAC[GROUP_ZPOW_0];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `frag_support(e:(A->bool)frag)` THEN
      REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET; IN_ELIM_THM; frag_support] THEN
      MESON_TAC[GROUP_ZPOW_0];
      ASM_SIMP_TAC[IN_ELIM_THM; GROUP_ZPOW];
      REWRITE_TAC[pairwise; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
      ASM_SIMP_TAC[GROUP_ZPOW]];
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    ASM_SIMP_TAC[IN_ELIM_THM; GROUP_ZPOW_ADD]]);;

let DIVISOR_SYMBOL_OF = prove
 (`!(r:A ring) (G:B group) f P.
        prime_ideal r P /\ ~(P = {ring_0 r}) /\ f P IN group_carrier G
        ==> divisor_symbol r G f (frag_of P) = f P`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[divisor_symbol; DEST_FRAG_OF] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (G:B group) {P:A->bool}
     (\Q. group_zpow G ((f:(A->bool)->B) Q) (if Q = P then &1 else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
    ASM_SIMP_TAC[SUBSET; IN_SING; IN_ELIM_THM; GROUP_ZPOW_0];
    ASM_SIMP_TAC[GROUP_SUM_SING; GROUP_ZPOW_1; GROUP_ZPOW]]);;
