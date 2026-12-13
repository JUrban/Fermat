(* ========================================================================= *)
(* The universal two-slot Tate series over the integers.                     *)
(*                                                                           *)
(* A power series in two variables over the integers is an element of        *)
(* powser_ring integer_ring {0,1}: a function (num->num)->int that is 0 off  *)
(* the monomials m with m i = 0 for every i other than 0 and 1. The series   *)
(* modular_tateunivx and modular_tateunivy are the coordinates of the        *)
(* universal non-toric point: at a monomial m with m 0 = m 1 = n their       *)
(* coefficients are -2 and 1 times the divisor sum of n. Off the diagonal,   *)
(* with d = |m 0 - m 1| dividing m 1, they are d and binom(d,2) when m 1 <   *)
(* m 0, d and -binom(d + 1,2) when                                           *)
(* m 0 < m 1, and both are 0 when d does not divide m 1.                     *)
(* modular_tateuniva4 and modular_tateuniva6                                 *)
(* are the diagonal copies of the Tate coefficient series                    *)
(* modular_tatea4 and modular_tatea6 (FLT/modcurve_tateformal.ml): the       *)
(* coefficient at m with m 0 = m 1 is that of the Tate series at m 0, and    *)
(* 0 off the diagonal. modular_tateunivcurve is the                          *)
(* Weierstrass curve with a1 = 1, a2 = a3 = 0 and these a4, a6 over          *)
(* powser_ring integer_ring {0,1}, as modular_tatepowser is over             *)
(* powser_ring integer_ring {0}.                                             *)
(* modular_slotfamily k p c j gives univariate                               *)
(* series (1->num)->A over k at the two slots: c X^j at slot 0 and           *)
(* c^-1 X^(p - j) at slot 1, with ring_inv k c for the inverse of the unit   *)
(* c (it repeats the series of slot 1 at every slot other than 0).           *)
(*                                                                           *)
(* modular_slotsubst k p c j f puts the slot family into a two-variable      *)
(* integer series f by powser_subst (FLT/powsubst.ml), the integer           *)
(* coefficients mapped into k by ring_of_int. It is 0 unless the             *)
(* constant terms of the two slot series are nilpotent.                      *)
(*                                                                           *)
(* modular_nontoricpoint k p c j is the pair of the Laurent series           *)
(* laurent_embed k of the slot substitutions of modular_tateunivx and        *)
(* modular_tateunivy. modular_nontoricslotset k p z b is the image of 1..p   *)
(* DIV 2 under i |-> modular_nontoricpoint k p (z^(b * i)) i.                *)
(* modular_tatebase k p maps the five coefficients of modular_tatelaurent k  *)
(* by laurent_qexpand k p. modular_toricpoint k p c is the pair of the       *)
(* Laurent series laurent_embed k of two explicit series in q, with          *)
(* coefficients at n > 0 divisor sums in c and its inverse ring_inv k c.     *)
(* modular_toricslotset k p z is the image of                                *)
(* 1..p DIV 2 under i |-> modular_toricpoint k p (z^i), and                  *)
(* modular_veluslotset k p z i is the toric slot set at i = 0 and            *)
(* modular_nontoricslotset k p z (i - 1) at i > 0.                           *)
(*                                                                           *)
(* MODULAR_TATEUNIVX_APPLY, MODULAR_TATEUNIVY_APPLY,                         *)
(* MODULAR_TATEUNIVA4_APPLY and MODULAR_TATEUNIVA6_APPLY give the four       *)
(* series at a monomial m in the variables 0 and 1, and the _COEFF forms     *)
(* their coefficients at the monomial with exponent i at 0 and j at 1.       *)
(* MODULAR_NONTORICPOINT_FST and MODULAR_NONTORICPOINT_SND give the two      *)
(* coordinates of the non-toric point, and IN_MODULAR_NONTORICSLOTSET is     *)
(* membership of the slot set.                                               *)
(*                                                                           *)
(* MODULAR_TATEBASE_ELLIPTIC says that the discriminant of modular_tatebase  *)
(* k p is a unit of laurent_field k when k is a field and p is not 0.        *)
(* MODULAR_TORICPOINT_FST and MODULAR_TORICPOINT_SND give the two            *)
(* coordinates of the toric point, MODULAR_VELUSLOTSET_ZERO and              *)
(* MODULAR_VELUSLOTSET_SUC the two cases of the Velu slot set, and           *)
(* IN_MODULAR_TORICSLOTSET, IN_MODULAR_VELUSLOTSET_ZERO and                  *)
(* IN_MODULAR_VELUSLOTSET_SUC are membership of the slot sets.               *)
(*                                                                           *)
(* MODULAR_TORICPOINT_FST_COEFF_ZERO and MODULAR_TORICPOINT_SND_COEFF_ZERO   *)
(* give the constant coefficients of the toric point, the _OF_NOT_DVD forms  *)
(* its coefficients 0 at n > 0 not divisible by p, and                       *)
(* MODULAR_TORICPOINT_FST_COEFF_MUL and                                      *)
(* MODULAR_TORICPOINT_SND_COEFF_MUL_EQ_SUM_DIVISORS its coefficients at p *  *)
(* M as divisor sums over M. MODULAR_COEFF_TWO_MUL_TATEUNIVY_ADD_TATEUNIVX   *)
(* says that 2 * Y + X = (i - j) * X at the monomial with exponent i at 0    *)
(* and j at 1, for Y and X the series modular_tateunivy and                  *)
(* modular_tateunivx, and MODULAR_MAP_SLOTSUBST that a ring homomorphism     *)
(* commutes with the slot substitution.                                      *)
(*                                                                           *)
(* MODULAR_COEFF_SLOTSUBST_TATEUNIVX and MODULAR_COEFF_SLOTSUBST_TATEUNIVY   *)
(* give the n-th coefficients of the slot substitutions of modular_tateunivx *)
(* and modular_tateunivy as a term at j dividing n plus sums over M <= n and *)
(* the divisors e of M of terms at n = p * M + j * e, n + j * e = p * M and  *)
(* n = p * M.                                                                *)
(*                                                                           *)
(* MODULAR_COEFF_SLOTSUBST gives the n-th coefficient of the slot            *)
(* substitution of any f in powser_ring integer_ring {0,1} as a double sum   *)
(* over the monomials m with m 0 = a, m 1 = b and j * a + (p - j) * b = n,   *)
(* and MODULAR_SLOTSUBST_GEN_INJECTIVE says that the slot substitution       *)
(* with p = 2, c = laurent_t and j = 1 into the Laurent series over          *)
(* rational_field is injective.                                              *)
(*                                                                           *)
(* MODULAR_COEFF_SLOTSUBST_TATEUNIVX_MUL_SUB_COEFF_MEM_SPAN_SUB_ONE says     *)
(* that for units z and c the coefficients of the slot substitutions of      *)
(* modular_tateunivx at z * c and at c differ by an element of the ideal     *)
(* generated by z - 1. MODULAR_NONTORICPOINT_INV_TSUB gives the non-toric    *)
(* point at the inverse of c and p - j from the one at c and j, and          *)
(* MODULAR_TORICPOINT_LEVEL_MUL the toric point at level a * p as the        *)
(* q-expansion by a of the toric point at level p.                           *)
(*                                                                           *)
(* The file needs FLT/modcurve_tateformal.ml, FLT/powsubst.ml and            *)
(* FLT/modcurve_phi.ml.                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 34 theorems of this file are kept.  *)

needs "FLT/modcurve_tateformal.ml";;
needs "FLT/powsubst.ml";;
needs "FLT/modcurve_phi.ml";;

(* ------------------------------------------------------------------------- *)
(* The coordinate series of the universal non-toric point.                   *)
(* ------------------------------------------------------------------------- *)

let modular_tateunivx = new_definition
 `modular_tateunivx =
        \m:num->num.
          if !i. ~(i = 0) /\ ~(i = 1) ==> m i = 0
          then if m 0 = m 1
               then --(&2) * isum {d | d divides m 1 /\ ~(m 1 = 0)} (\d. &d)
               else if m 1 < m 0
               then (if (m 0 - m 1) divides m 1 then &(m 0 - m 1) else &0)
               else (if (m 1 - m 0) divides m 1 then &(m 1 - m 0) else &0)
          else (&0:int)`;;

let MODULAR_TATEUNIVX_APPLY = prove
 (`!m. (!i. ~(i = 0) /\ ~(i = 1) ==> m i = 0)
       ==> modular_tateunivx m =
           if m 0 = m 1
           then --(&2) * isum {d | d divides m 1 /\ ~(m 1 = 0)} (\d. &d)
           else if m 1 < m 0
           then (if (m 0 - m 1) divides m 1 then &(m 0 - m 1) else &0)
           else (if (m 1 - m 0) divides m 1 then &(m 1 - m 0) else &0)`,
  SIMP_TAC[modular_tateunivx]);;

let MODULAR_TATEUNIVX_COEFF = prove
 (`!i j. modular_tateunivx (\v. if v = 0 then i else if v = 1 then j else 0) =
         if i = j then --(&2) * isum {d | d divides j /\ ~(j = 0)} (\d. &d)
         else if j < i then (if (i - j) divides j then &(i - j) else &0)
         else (if (j - i) divides j then &(j - i) else &0)`,
  SIMP_TAC[MODULAR_TATEUNIVX_APPLY; ARITH_EQ]);;

let modular_tateunivy = new_definition
 `modular_tateunivy =
        \m:num->num.
          if !i. ~(i = 0) /\ ~(i = 1) ==> m i = 0
          then if m 0 = m 1
               then isum {d | d divides m 1 /\ ~(m 1 = 0)} (\d. &d)
               else if m 1 < m 0
               then (if (m 0 - m 1) divides m 1 then &(binom(m 0 - m 1,2))
                     else &0)
               else (if (m 1 - m 0) divides m 1
                     then --(&(binom((m 1 - m 0) + 1,2))) else &0)
          else (&0:int)`;;

(* ------------------------------------------------------------------------- *)
(* The slot family: one monomial series at each of the two slots.            *)
(* ------------------------------------------------------------------------- *)

let modular_slotfamily = new_definition
 `modular_slotfamily (k:A ring) p (c:A) j =
        \v:num.
          if v = 0
          then (\m:1->num. if m one = j then c else ring_0 k)
          else (\m:1->num. if m one = p - j then ring_inv k c
                            else ring_0 k)`;;

(* ------------------------------------------------------------------------- *)
(* The slot substitution of a two-variable integer series.                   *)
(* ------------------------------------------------------------------------- *)

let modular_slotsubst = new_definition
 `modular_slotsubst (k:A ring) p (c:A) j (f:(num->num)->int) =
        if (!v. v IN {0,1}
                ==> ring_nilpotent k
                      (modular_slotfamily k p c j v monomial_1))
        then powser_subst k (modular_slotfamily k p c j)
                          (\m. ring_of_int k (f m))
        else ring_0(powser_ring k (:1))`;;

(* ------------------------------------------------------------------------- *)
(* The non-toric point of a slot.                                            *)
(* ------------------------------------------------------------------------- *)

let modular_nontoricpoint = new_definition
 `modular_nontoricpoint (k:A ring) p (c:A) j =
        (laurent_embed k (modular_slotsubst k p c j modular_tateunivx),
         laurent_embed k (modular_slotsubst k p c j modular_tateunivy))`;;

let MODULAR_NONTORICPOINT_FST = prove
 (`!k p (c:A) j.
        FST(modular_nontoricpoint k p c j) =
        laurent_embed k (modular_slotsubst k p c j modular_tateunivx)`,
  REWRITE_TAC[modular_nontoricpoint]);;

let MODULAR_NONTORICPOINT_SND = prove
 (`!k p (c:A) j.
        SND(modular_nontoricpoint k p c j) =
        laurent_embed k (modular_slotsubst k p c j modular_tateunivy)`,
  REWRITE_TAC[modular_nontoricpoint]);;

(* ------------------------------------------------------------------------- *)
(* The Tate curve over the Laurent series in q^p.                            *)
(* ------------------------------------------------------------------------- *)

let modular_tatebase = new_definition
 `modular_tatebase (k:A ring) p =
        (laurent_field k,
         laurent_qexpand k p (ring_1(laurent_field k)),
         laurent_qexpand k p (ring_0(laurent_field k)),
         laurent_qexpand k p (ring_0(laurent_field k)),
         laurent_qexpand k p (laurent_ofint k modular_tatea4),
         laurent_qexpand k p (laurent_ofint k modular_tatea6))`;;

let MODULAR_TATEBASE_ELLIPTIC = prove
 (`!(k:A ring) p.
        field k /\ ~(p = 0)
        ==> ring_unit (laurent_field k) (ec_disc(modular_tatebase k p))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULAR_TATELAURENT_ELLIPTIC) THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field k,laurent_field k)
                     (laurent_qexpand (k:A ring) p)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(powser_ring integer_ring {0})
        ==> laurent_ofint k x IN ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `powser_ring integer_ring {0}` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_OFINT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:(num->num)->int.
        (!m. ~(f m = &0) ==> !i. ~(i = 0) ==> m i = 0)
        ==> f IN ring_carrier(powser_ring integer_ring {0})`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries; poly_vars;
                INTEGER_RING; IN_UNIV] THEN
    SUBGOAL_THEN
     `!m. ~((f:(num->num)->int) m = &0) ==> monomial_vars m SUBSET {0}`
    ASSUME_TAC THENL
     [REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM; IN_SING] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `m:num->num` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC[INFINITE] THEN ASM_MESON_TAC[FINITE_SUBSET; FINITE_SING];
      REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_tatea4 IN ring_carrier(powser_ring integer_ring {0}) /\
    modular_tatea6 IN ring_carrier(powser_ring integer_ring {0})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[modular_tatea4; modular_tatea6] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[modular_tatebase; modular_tatelaurent] THEN
  MP_TAC(ISPECL [`laurent_field(k:A ring)`; `laurent_field(k:A ring)`;
                 `laurent_qexpand (k:A ring) p`;
                 `ring_1(laurent_field(k:A ring))`;
                 `ring_0(laurent_field(k:A ring))`;
                 `ring_0(laurent_field(k:A ring))`;
                 `laurent_ofint (k:A ring) modular_tatea4`;
                 `laurent_ofint (k:A ring) modular_tatea6`] EC_DISC_MAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_1; RING_0]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* The toric point of a slot.                                                *)
(* ------------------------------------------------------------------------- *)

let modular_toricpoint = new_definition
 `modular_toricpoint (k:A ring) p (c:A) =
        (laurent_embed k
          (\m:1->num.
             if m one = 0
             then ring_div k c (ring_pow k (ring_sub k (ring_1 k) c) 2)
             else ring_sub k
                   (ring_sum k {d | d divides m one /\ ~(m one = 0)}
                     (\d. if p divides d
                          then ring_mul k (ring_of_num k (m one DIV d))
                                 (ring_add k (ring_pow k c (m one DIV d))
                                    (ring_pow k (ring_inv k c) (m one DIV d)))
                          else ring_0 k))
                   (ring_mul k (ring_of_num k 2)
                     (if p divides m one
                      then ring_sum k
                            {e | e divides m one DIV p /\ ~(m one DIV p = 0)}
                            (\e. ring_of_num k e)
                      else ring_0 k))),
         laurent_embed k
          (\m:1->num.
             if m one = 0
             then ring_div k (ring_pow k c 2)
                    (ring_pow k (ring_sub k (ring_1 k) c) 3)
             else ring_add k
                   (ring_sum k {d | d divides m one /\ ~(m one = 0)}
                     (\d. if p divides d
                          then ring_sub k
                                 (ring_mul k
                                    (ring_of_num k (binom(m one DIV d,2)))
                                    (ring_pow k c (m one DIV d)))
                                 (ring_mul k
                                    (ring_of_num k (binom(m one DIV d + 1,2)))
                                    (ring_pow k (ring_inv k c) (m one DIV d)))
                          else ring_0 k))
                   (if p divides m one
                    then ring_sum k
                          {e | e divides m one DIV p /\ ~(m one DIV p = 0)}
                          (\e. ring_of_num k e)
                    else ring_0 k)))`;;

let MODULAR_TORICPOINT_FST = prove
 (`!k p (c:A).
     FST(modular_toricpoint k p c) =
     laurent_embed k
          (\m:1->num.
             if m one = 0
             then ring_div k c (ring_pow k (ring_sub k (ring_1 k) c) 2)
             else ring_sub k
                   (ring_sum k {d | d divides m one /\ ~(m one = 0)}
                     (\d. if p divides d
                          then ring_mul k (ring_of_num k (m one DIV d))
                                 (ring_add k (ring_pow k c (m one DIV d))
                                    (ring_pow k (ring_inv k c) (m one DIV d)))
                          else ring_0 k))
                   (ring_mul k (ring_of_num k 2)
                     (if p divides m one
                      then ring_sum k
                            {e | e divides m one DIV p /\ ~(m one DIV p = 0)}
                            (\e. ring_of_num k e)
                      else ring_0 k)))`,
  REWRITE_TAC[modular_toricpoint]);;

let MODULAR_TORICPOINT_SND = prove
 (`!k p (c:A).
     SND(modular_toricpoint k p c) =
     laurent_embed k
          (\m:1->num.
             if m one = 0
             then ring_div k (ring_pow k c 2)
                    (ring_pow k (ring_sub k (ring_1 k) c) 3)
             else ring_add k
                   (ring_sum k {d | d divides m one /\ ~(m one = 0)}
                     (\d. if p divides d
                          then ring_sub k
                                 (ring_mul k
                                    (ring_of_num k (binom(m one DIV d,2)))
                                    (ring_pow k c (m one DIV d)))
                                 (ring_mul k
                                    (ring_of_num k (binom(m one DIV d + 1,2)))
                                    (ring_pow k (ring_inv k c) (m one DIV d)))
                          else ring_0 k))
                   (if p divides m one
                    then ring_sum k
                          {e | e divides m one DIV p /\ ~(m one DIV p = 0)}
                          (\e. ring_of_num k e)
                    else ring_0 k))`,
  REWRITE_TAC[modular_toricpoint]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients of the toric point.                                          *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TORICPOINT_FST_COEFF_ZERO = prove
 (`!k p (c:A).
        field k /\ c IN ring_carrier k
        ==> laurent_coeff k (&0) (FST(modular_toricpoint k p c)) =
            ring_div k c (ring_pow k (ring_sub k (ring_1 k) c) 2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_TORICPOINT_FST] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LAURENT_COEFF_EMBED o lhand o snd) THEN
  ASM_REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
                  ring_powerseries; FINITE_MONOMIAL_VARS_1; INFINITE] THEN
  ANTS_TAC THENL
   [GEN_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_DIV; RING_SUB; RING_SUM; RING_POW; RING_1; RING_MUL;
                 RING_OF_NUM; RING_0];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_LE_REFL; NUM_OF_INT_OF_NUM; COEFF]]);;

let MODULAR_TORICPOINT_SND_COEFF_ZERO = prove
 (`!k p (c:A).
        field k /\ c IN ring_carrier k
        ==> laurent_coeff k (&0) (SND(modular_toricpoint k p c)) =
            ring_div k (ring_pow k c 2)
                       (ring_pow k (ring_sub k (ring_1 k) c) 3)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_TORICPOINT_SND] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LAURENT_COEFF_EMBED o lhand o snd) THEN
  ASM_REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
                  ring_powerseries; FINITE_MONOMIAL_VARS_1; INFINITE] THEN
  ANTS_TAC THENL
   [GEN_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_DIV; RING_SUB; RING_SUM; RING_ADD; RING_POW; RING_1;
                 RING_MUL;
                 RING_OF_NUM; RING_0];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_LE_REFL; NUM_OF_INT_OF_NUM; COEFF]]);;

let MODULAR_TORICPOINT_FST_COEFF_OF_NOT_DVD = prove
 (`!k p (c:A) m.
        field k /\ c IN ring_carrier k /\ ~(p divides m)
        ==> laurent_coeff k (&m) (FST(modular_toricpoint k p c)) = ring_0 k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_TORICPOINT_FST] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LAURENT_COEFF_EMBED o lhand o snd) THEN
  ASM_REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
                  ring_powerseries; FINITE_MONOMIAL_VARS_1; INFINITE] THEN
  ANTS_TAC THENL
   [GEN_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_DIV; RING_SUB; RING_SUM; RING_POW; RING_1; RING_MUL;
                 RING_OF_NUM; RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM; COEFF] THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_0]; ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM; RING_SUB_RZERO; RING_SUM] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[DIVIDES_TRANS]);;

let MODULAR_TORICPOINT_SND_COEFF_OF_NOT_DVD = prove
 (`!k p (c:A) m.
        field k /\ c IN ring_carrier k /\ ~(p divides m)
        ==> laurent_coeff k (&m) (SND(modular_toricpoint k p c)) = ring_0 k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_TORICPOINT_SND] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LAURENT_COEFF_EMBED o lhand o snd) THEN
  ASM_REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
                  ring_powerseries; FINITE_MONOMIAL_VARS_1; INFINITE] THEN
  ANTS_TAC THENL
   [GEN_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_DIV; RING_SUB; RING_SUM; RING_ADD; RING_POW; RING_1;
                 RING_MUL;
                 RING_OF_NUM; RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM; COEFF] THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_0]; ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM; RING_SUB_RZERO; RING_ADD_RZERO;
               RING_SUM] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[DIVIDES_TRANS]);;

let MODULAR_TORICPOINT_FST_COEFF_MUL =
  let tsdiv_cofactor = prove
  (`!M e. ~(M = 0) /\ e divides M
           ==> ~(e = 0) /\ (M DIV e) divides M /\ M DIV (M DIV e) = e /\
               e * (M DIV e) = M`,
    REPEAT GEN_TAC THEN REWRITE_TAC[divides] THEN STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
    ASM_SIMP_TAC[DIV_MULT] THEN
    CONJ_TAC THENL [EXISTS_TAC `e:num` THEN ARITH_TAC; ALL_TAC] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[DIV_MULT]) in
  let tsdiv_summul = prove
   (`!(k:A ring) (f:num->A) p M.
          ~(p = 0) /\ ~(M = 0)
          ==> ring_sum k {d | d divides p * M}
                (\d. if p divides d then f((p * M) DIV d) else ring_0 k) =
              ring_sum k {e | e divides M} f`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RING_SUM_RESTRICT_SET] THEN
    SUBGOAL_THEN
     `{x | x IN {d | d divides p * M} /\ p divides x} =
      IMAGE (\e. p * (M DIV e)) {e | e divides M}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `d:num` THEN
      EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_TAC `q:num` o
          REWRITE_RULE[divides])) THEN
        FIRST_X_ASSUM SUBST_ALL_TAC THEN
        REWRITE_TAC[divides; GSYM MULT_ASSOC] THEN
        ASM_REWRITE_TAC[EQ_MULT_LCANCEL] THEN STRIP_TAC THEN
        SUBGOAL_THEN `(q:num) divides M` ASSUME_TAC THENL
         [REWRITE_TAC[divides] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
        EXISTS_TAC `M DIV q` THEN ASM_MESON_TAC[tsdiv_cofactor];
        DISCH_THEN(X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 SUBST1_TAC
          ASSUME_TAC)) THEN
        CONJ_TAC THENL [ALL_TAC; SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL]] THEN
        MATCH_MP_TAC DIVIDES_MUL_L THEN ASM_MESON_TAC[tsdiv_cofactor]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; EQ_MULT_LCANCEL] THEN
      ASM_SMT_TAC[tsdiv_cofactor];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    ASM_SIMP_TAC[DIV_MULT2] THEN ASM_MESON_TAC[tsdiv_cofactor]) in
  prove
   (`!k p (c:A) M.
          field k /\ 0 < p /\ c IN ring_carrier k /\ ~(M = 0)
          ==> laurent_coeff k (&(p * M)) (FST(modular_toricpoint k p c)) =
              ring_sum k {e | e divides M /\ ~(M = 0)}
                (\e. ring_mul k (ring_of_num k e)
                       (ring_sub k
                          (ring_add k (ring_pow k c e)
                                      (ring_pow k (ring_inv k c) e))
                          (ring_of_num k 2)))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_TORICPOINT_FST] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) LAURENT_COEFF_EMBED o lhand o snd) THEN
    ASM_REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
                    ring_powerseries; FINITE_MONOMIAL_VARS_1; INFINITE] THEN
    ANTS_TAC THENL
     [GEN_TAC THEN REPEAT COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_DIV; RING_SUB; RING_SUM; RING_POW; RING_1; RING_MUL;
                   RING_OF_NUM; RING_0];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM; COEFF] THEN
    ASM_SIMP_TAC[MULT_EQ_0; LE_1; DIV_MULT; DIVIDES_RMUL; DIVIDES_REFL] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `\x. ring_mul k (ring_of_num k x)
             (ring_add k (ring_pow k (c:A) x) (ring_pow k (ring_inv k c) x))`;
      `p:num`; `M:num`] tsdiv_summul) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
     `ring_sum k {e | e divides M}
        (\e. ring_sub k
               (ring_mul k (ring_of_num k e)
                 (ring_add k (ring_pow k (c:A) e)
                             (ring_pow k (ring_inv k c) e)))
               (ring_mul k (ring_of_num k 2) (ring_of_num k e)))` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `!a. ring_mul k (ring_of_num k a)
              (ring_add k (ring_pow k (c:A) a) (ring_pow k (ring_inv k c) a))
            IN ring_carrier k`
      ASSUME_TAC THENL
       [GEN_TAC THEN
        ASM_MESON_TAC[RING_MUL; RING_ADD; RING_POW; RING_OF_NUM; RING_CLAUSES];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUM_SUB; RING_SUM_LMUL; RING_OF_NUM; RING_MUL;
                   FINITE_DIVISORS];
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_pow k (c:A) e IN ring_carrier k /\
                    ring_pow k (ring_inv k c) e IN ring_carrier k`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_POW; RING_CLAUSES];
                              ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB_LDISTRIB; RING_OF_NUM; RING_ADD; RING_MUL] THEN
      AP_TERM_TAC THEN ASM_MESON_TAC[RING_MUL_SYM; RING_OF_NUM]]);;

let MODULAR_TORICPOINT_SND_COEFF_MUL_EQ_SUM_DIVISORS =
  let tsdiv_cofactor = prove
  (`!M e. ~(M = 0) /\ e divides M
           ==> ~(e = 0) /\ (M DIV e) divides M /\ M DIV (M DIV e) = e /\
               e * (M DIV e) = M`,
    REPEAT GEN_TAC THEN REWRITE_TAC[divides] THEN STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
    ASM_SIMP_TAC[DIV_MULT] THEN
    CONJ_TAC THENL [EXISTS_TAC `e:num` THEN ARITH_TAC; ALL_TAC] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[DIV_MULT]) in
  let tsdiv_summul = prove
   (`!(k:A ring) (f:num->A) p M.
          ~(p = 0) /\ ~(M = 0)
          ==> ring_sum k {d | d divides p * M}
                (\d. if p divides d then f((p * M) DIV d) else ring_0 k) =
              ring_sum k {e | e divides M} f`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RING_SUM_RESTRICT_SET] THEN
    SUBGOAL_THEN
     `{x | x IN {d | d divides p * M} /\ p divides x} =
      IMAGE (\e. p * (M DIV e)) {e | e divides M}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `d:num` THEN
      EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_TAC `q:num` o
          REWRITE_RULE[divides])) THEN
        FIRST_X_ASSUM SUBST_ALL_TAC THEN
        REWRITE_TAC[divides; GSYM MULT_ASSOC] THEN
        ASM_REWRITE_TAC[EQ_MULT_LCANCEL] THEN STRIP_TAC THEN
        SUBGOAL_THEN `(q:num) divides M` ASSUME_TAC THENL
         [REWRITE_TAC[divides] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
        EXISTS_TAC `M DIV q` THEN ASM_MESON_TAC[tsdiv_cofactor];
        DISCH_THEN(X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 SUBST1_TAC
          ASSUME_TAC)) THEN
        CONJ_TAC THENL [ALL_TAC; SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL]] THEN
        MATCH_MP_TAC DIVIDES_MUL_L THEN ASM_MESON_TAC[tsdiv_cofactor]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; EQ_MULT_LCANCEL] THEN
      ASM_SMT_TAC[tsdiv_cofactor];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    ASM_SIMP_TAC[DIV_MULT2] THEN ASM_MESON_TAC[tsdiv_cofactor]) in
  prove
   (`!k p (c:A) M.
          field k /\ 0 < p /\ c IN ring_carrier k /\ ~(M = 0)
          ==> laurent_coeff k (&(p * M)) (SND(modular_toricpoint k p c)) =
              ring_sum k {e | e divides M /\ ~(M = 0)}
                (\e. ring_add k
                       (ring_sub k
                          (ring_mul k (ring_of_num k (binom(e,2)))
                             (ring_sub k (ring_pow k c e)
                                         (ring_pow k (ring_inv k c) e)))
                          (ring_mul k (ring_of_num k e)
                             (ring_pow k (ring_inv k c) e)))
                       (ring_of_num k e))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_TORICPOINT_SND] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) LAURENT_COEFF_EMBED o lhand o snd) THEN
    ASM_REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
                    ring_powerseries; FINITE_MONOMIAL_VARS_1; INFINITE] THEN
    ANTS_TAC THENL
     [GEN_TAC THEN REPEAT COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_DIV; RING_SUB; RING_SUM; RING_ADD; RING_POW; RING_1;
                   RING_MUL; RING_OF_NUM; RING_0];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM; COEFF] THEN
    ASM_SIMP_TAC[MULT_EQ_0; LE_1; DIV_MULT; DIVIDES_RMUL; DIVIDES_REFL] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `\x. ring_sub k
             (ring_mul k (ring_of_num k (binom(x,2))) (ring_pow k (c:A) x))
             (ring_mul k (ring_of_num k (binom(x + 1,2)))
                (ring_pow k (ring_inv k c) x))`;
      `p:num`; `M:num`] tsdiv_summul) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `!e. ring_pow k (c:A) e IN ring_carrier k /\
          ring_pow k (ring_inv k c) e IN ring_carrier k`
    ASSUME_TAC THENL [ASM_MESON_TAC[RING_POW; RING_CLAUSES]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_DIVISORS; RING_SUB; RING_MUL; RING_OF_NUM];
      DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `binom(e + 1,2) = binom(e,2) + e` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM ADD1; ARITH_RULE `2 = SUC 1`; binom; BINOM_1];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_OF_NUM_ADD; RING_OF_NUM; RING_RULE
     `ring_sub r (ring_mul r u a) (ring_mul r (ring_add r u v) b) =
      ring_sub r (ring_mul r u (ring_sub r a b)) (ring_mul r v b):A`]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients of the slot substitutions of the coordinate series.          *)
(* ------------------------------------------------------------------------- *)

let MODULAR_COEFF_SLOTSUBST =
  let tsslot_prod = prove
   (`!k p (c:A) j m n.
          ring_unit k c /\ 0 < j /\ j < p /\
          (!i. ~(i = 0) /\ ~(i = 1) ==> m i = 0)
          ==> ring_product (powser_ring k (:1)) (monomial_vars m)
               (\v. ring_pow (powser_ring k (:1))
                      (modular_slotfamily k p c j v) (m v)) (\v:1. n) =
              if j * m 0 + (p - j) * m 1 = n
              then ring_mul k (ring_pow k c (m 0))
                              (ring_pow k (ring_inv k c) (m 1))
              else ring_0 k`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier k /\ ring_inv k c IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ring_unit; RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!v. modular_slotfamily (k:A ring) p c j v
          IN ring_carrier(powser_ring k (:1))`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      REWRITE_TAC[modular_slotfamily; POWSER_RING_CLAUSES; IN_ELIM_THM;
                  ring_powerseries; SUBSET_UNIV; FINITE_MONOMIAL_VARS_1;
                  INFINITE] THEN
      REPEAT STRIP_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0]);
      ALL_TAC] THEN
    SUBGOAL_THEN `monomial_vars (m:num->num) SUBSET {0,1}` ASSUME_TAC THENL
     [REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM; IN_INSERT;
                  NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_product (powser_ring (k:A ring) (:1)) (monomial_vars m)
       (\v. ring_pow (powser_ring k (:1))
              (modular_slotfamily k p c j v) (m v)) =
      ring_mul (powser_ring k (:1))
       (ring_pow (powser_ring k (:1)) (modular_slotfamily k p c j 0) (m 0))
       (ring_pow (powser_ring k (:1)) (modular_slotfamily k p c j 1) (m 1))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `ring_product (powser_ring (k:A ring) (:1)) {0,1}
         (\v. ring_pow (powser_ring k (:1))
                (modular_slotfamily k p c j v) (m v))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_PRODUCT_SUPERSET THEN
        CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[monomial_vars; IN_ELIM_THM] THEN SIMP_TAC[ring_pow];
        SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY;
                 IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
        SUBGOAL_THEN
         `!v. ring_pow (powser_ring k (:1)) (modular_slotfamily k p c j v)
                       (m v) IN ring_carrier (powser_ring (k:A ring) (:1))`
        ASSUME_TAC THENL
         [GEN_TAC THEN MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[RING_MUL_RID]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!d (x:A). x IN ring_carrier k
                ==> (\q:1->num. if q one = d then x else ring_0 k) =
                    ring_mul (poly_ring k (:1)) (poly_const k x)
                             (ring_pow (poly_ring k (:1)) (poly_var k one) d)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      X_GEN_TAC `q:1->num` THEN
      SUBGOAL_THEN `(q:1->num) = (\v:1. q one)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[one]; ALL_TAC] THEN
      REWRITE_TAC[GSYM COEFF] THEN ASM_SIMP_TAC[COEFF_POLY_CONST_MUL_VAR_POW];
      ALL_TAC] THEN
    REWRITE_TAC[modular_slotfamily; ARITH_EQ] THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul (powser_ring (k:A ring) (:1)) = ring_mul (poly_ring k (:1)) /\
      ring_pow (powser_ring (k:A ring) (:1)) = ring_pow (poly_ring k (:1))`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[POLY_RING_AS_SUBRING; SUBRING_GENERATED;
                  RING_POW_SUBRING_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (poly_ring (k:A ring) (:1))
       (ring_pow (poly_ring k (:1))
         (ring_mul (poly_ring k (:1)) (poly_const k c)
           (ring_pow (poly_ring k (:1)) (poly_var k one) j)) (m 0))
       (ring_pow (poly_ring k (:1))
         (ring_mul (poly_ring k (:1)) (poly_const k (ring_inv k c))
           (ring_pow (poly_ring k (:1)) (poly_var k one) (p - j))) (m 1)) =
      ring_mul (poly_ring k (:1))
       (poly_const k (ring_mul k (ring_pow k c (m 0))
                                 (ring_pow k (ring_inv k c) (m 1))))
       (ring_pow (poly_ring k (:1)) (poly_var k one)
                 (j * m 0 + (p - j) * m 1))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                                       MATCH_MP RING_HOMOMORPHISM_POW th;
                                       RING_POW]) THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_POW_POW; RING_POW_ADD; RING_POW;
                   POLY_CONST; POLY_VAR; IN_UNIV; RING_MUL] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul r (ring_mul r x1 x2) (ring_mul r y1 y2) =
        ring_mul r (ring_mul r x1 y1) (ring_mul r x2 (y2:A))`) THEN
      ASM_SIMP_TAC[RING_POW; POLY_CONST; POLY_VAR; IN_UNIV];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM COEFF] THEN
    ASM_SIMP_TAC[COEFF_POLY_CONST_MUL_VAR_POW; RING_MUL; RING_POW] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[]) in
  let tsslot_coeffmono = prove
   (`!k p (c:A) j (f:(num->num)->int) n.
          ring_unit k c /\ 0 < j /\ j < p /\
          (!m. ~(!i. ~(i = 0) /\ ~(i = 1) ==> m i = 0) ==> f m = &0)
          ==> coeff n (modular_slotsubst k p c j f) =
              ring_sum k {m | (!i. ~(i = 0) /\ ~(i = 1) ==> m i = 0) /\
                              m 0 <= n /\ m 1 <= n}
               (\m. if j * m 0 + (p - j) * m 1 = n
                    then ring_mul k (ring_of_int k (f m))
                           (ring_mul k (ring_pow k c (m 0))
                                       (ring_pow k (ring_inv k c) (m 1)))
                    else ring_0 k)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier k /\ ring_inv k c IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_unit; RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `~(0 = j) /\ ~(0 = p - j)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `!v. v IN {0,1}
          ==> ring_nilpotent k
               (modular_slotfamily (k:A ring) p c j v monomial_1)`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      REWRITE_TAC[modular_slotfamily; monomial_1; COND_RATOR] THEN
      ASM_REWRITE_TAC[COND_ID; RING_NILPOTENT_0];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[modular_slotsubst; COEFF; powser_subst] THEN
    REWRITE_TAC[MONOMIAL_DEG_UNIVARIATE] THEN
    SUBGOAL_THEN
     `!m. (!i. ~(i = 0) /\ ~(i = 1) ==> m i = 0)
          ==> monomial_deg m = m 0 + m 1`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[MONOMIAL_DEG] THEN
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `nsum {0,1} (m:num->num)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NSUM_SUPERSET THEN
        REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_INSERT; NOT_IN_EMPTY;
                    DE_MORGAN_THM] THEN
        FIRST_ASSUM MATCH_ACCEPT_TAC;
        SIMP_TAC[NSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY; ARITH_EQ; ADD_CLAUSES]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x y. 1 <= y ==> x <= y * x` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`1`; `y:num`; `x:num`] LE_MULT_RCANCEL) THEN
      ASM_REWRITE_TAC[MULT_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. ~(ring_of_int k ((f:(num->num)->int) m) = ring_0 (k:A ring))
          ==> (!i. ~(i = 0) /\ ~(i = 1) ==> m i = 0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `m:num->num` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(f:(num->num)->int) m = &0` SUBST1_TAC THENL
       [ASM_MESON_TAC[]; REWRITE_TAC[RING_OF_INT_0]];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_sum k
       {m | ~(ring_of_int k ((f:(num->num)->int) m) = ring_0 k) /\
            monomial_deg m <= n}
       (\m. if j * m 0 + (p - j) * m 1 = n
            then ring_mul k (ring_of_int k (f m))
                   (ring_mul k (ring_pow k (c:A) (m 0))
                               (ring_pow k (ring_inv k c) (m 1)))
            else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:num->num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `!i. ~(i = 0) /\ ~(i = 1) ==> m i = 0` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `p:num`; `c:A`; `j:num`; `m:num->num`;
                     `n:num`] tsslot_prod) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_INT];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
       [X_GEN_TAC `m:num->num` THEN STRIP_TAC THEN
        SUBGOAL_THEN `!i. ~(i = 0) /\ ~(i = 1) ==> m i = 0` ASSUME_TAC THENL
         [ASM_MESON_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `monomial_deg (m:num->num) <= n` THEN
        ASM_SIMP_TAC[] THEN ARITH_TAC;
        X_GEN_TAC `m:num->num` THEN STRIP_TAC THEN
        ASM_CASES_TAC `ring_of_int (k:A ring) ((f:(num->num)->int) m) = ring_0
            k` THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL; RING_POW; COND_ID] THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `monomial_deg (m:num->num) <= n`
         (fun th -> ASM_SMT_TAC[th]) THEN
        ASM_SIMP_TAC[] THEN MATCH_MP_TAC LE_TRANS THEN
        EXISTS_TAC `j * (m:num->num) 0 + (p - j) * m 1` THEN
        CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[LE_REFL]] THEN
        MATCH_MP_TAC LE_ADD2 THEN CONJ_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]) in
  prove
   (`!k p (c:A) j (f:(num->num)->int) n.
          ring_unit k c /\ 0 < j /\ j < p /\
          (!m. ~(!i. ~(i = 0) /\ ~(i = 1) ==> m i = 0) ==> f m = &0)
          ==> coeff n (modular_slotsubst k p c j f) =
              ring_sum k (0..n)
               (\b. ring_sum k (0..n)
                 (\a. if j * a + (p - j) * b = n
                      then ring_mul k
                            (ring_of_int k
                              (f (\v. if v = 0 then a else if v = 1 then b
                                      else 0)))
                            (ring_mul k (ring_pow k c a)
                                        (ring_pow k (ring_inv k c) b))
                      else ring_0 k))`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tsslot_coeffmono] THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier k /\ ring_inv k c IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_unit; RING_INV]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUM_PRODUCT o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_INT; RING_0];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
    EXISTS_TAC `\m:num->num. (m 1,m 0)` THEN
    EXISTS_TAC
     `\y:num#num. (\v. if v = 0 then SND y else if v = 1 then FST y
                       else 0):num->num` THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_ELIM_PAIR_THM; IN_NUMSEG;
                LE_0; FST; SND; PAIR_EQ] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[ARITH_EQ; IN_NUMSEG; LE_0; FST; SND] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `m:num->num` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(\v. if v = 0 then m 0 else if v = 1 then m 1 else 0) = (m:num->num)`
      ASSUME_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `v:num` THEN
        ASM_CASES_TAC `v = 0` THEN ASM_REWRITE_TAC[] THEN
        ASM_CASES_TAC `v = 1` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
        ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]]);;

let MODULAR_COEFF_SLOTSUBST_TATEUNIVX =
  let tsslot_sumdelta = prove
   (`!k (c:A) j n (V:num->A).
          c IN ring_carrier k /\ 0 < j /\ (!e. V e IN ring_carrier k)
          ==> ring_sum k (0..n)
               (\a. if j * a = n then ring_mul k (V a) (ring_pow k c a)
                    else ring_0 k) =
              if j divides n
              then ring_mul k (V (n DIV j)) (ring_pow k c (n DIV j))
              else ring_0 k`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (0..n)
       (\a. if a = n DIV j
            then (if j divides n
                  then ring_mul k (V (n DIV j)) (ring_pow k (c:A) (n DIV j))
                  else ring_0 k)
            else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_CASES_TAC `(j:num) * a = n` THEN ASM_REWRITE_TAC[]
          THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[DIV_MULT; ARITH_RULE `0 < (j:num) ==> ~(j = 0)`;
                     DIVIDES_RMUL; DIVIDES_REFL];
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        UNDISCH_TAC `~((j:num) * a = n)` THEN ASM_REWRITE_TAC[] THEN
        ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_MESON_TAC[DIVIDES_DIV_MULT]];
      REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0] THEN
      ASM_SIMP_TAC[DIV_LE; ARITH_RULE `0 < (j:num) ==> ~(j = 0)`] THEN
      ASM_CASES_TAC `(j:num) divides n` THEN ASM_SIMP_TAC[RING_MUL; RING_POW;
          RING_0]]) in
  let tsslot_powcancel = prove
   (`!k (c:A) a e.
          ring_unit k c
          ==> ring_mul k (ring_pow k c a) (ring_pow k (ring_inv k c) a) =
              ring_1 k /\
              ring_mul k (ring_pow k c (a + e)) (ring_pow k (ring_inv k c) a) =
              ring_pow k c e /\
              ring_mul k (ring_pow k c a) (ring_pow k (ring_inv k c) (a + e)) =
              ring_pow k (ring_inv k c) e`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(c:A) IN ring_carrier k /\ ring_inv k c IN ring_carrier k /\
      ring_mul k c (ring_inv k c) = ring_1 k`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_unit; RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_pow k c a) (ring_pow k (ring_inv k c) a) =
      ring_1 (k:A ring)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_ONE]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_POW_ADD] THEN CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_mul k (ring_mul k (ring_pow k c a) (ring_pow k (ring_inv k c) a))
                   (ring_pow k (c:A) e)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_mul r (ring_mul r x y) z = ring_mul r (ring_mul r x z) (y:A)`)
             THEN
        ASM_SIMP_TAC[RING_POW];
        ASM_SIMP_TAC[RING_MUL_LID; RING_POW]];
      TRANS_TAC EQ_TRANS
       `ring_mul k (ring_mul k (ring_pow k c a) (ring_pow k (ring_inv k c) a))
                   (ring_pow k (ring_inv k (c:A)) e)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_mul r x (ring_mul r y z) = ring_mul r (ring_mul r x y) (z:A)`)
             THEN
        ASM_SIMP_TAC[RING_POW];
        ASM_SIMP_TAC[RING_MUL_LID; RING_POW]]]) in
  let tsslot_condin = prove
   (`!b (x:A) y s. (if b then x else y) IN s <=> if b then x IN s else y IN s`,
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]) in
  let tsslot_g2gt = prove
   (`!k p (c:A) j (V:num->A) n b.
          ring_unit k c /\ 0 < j /\ j < p /\ ~(b = 0) /\
          (!e. V e IN ring_carrier k)
          ==> ring_sum k (0..n)
               (\a. if j * a + (p - j) * b = n
                    then ring_mul k
                          (if b < a
                           then (if (a - b) divides b then V (a - b)
                                 else ring_0 k)
                           else ring_0 k)
                          (ring_mul k (ring_pow k c a)
                                      (ring_pow k (ring_inv k c) b))
                    else ring_0 k) =
              ring_sum k {d | d divides b /\ ~(b = 0)}
               (\e. if n = p * b + j * e
                    then ring_mul k (V e) (ring_pow k c e)
                    else ring_0 k)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier k /\ ring_inv k c IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ring_unit; RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `!x y:num. 1 <= y ==> x <= y * x` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`1`; `y:num`; `x:num`] LE_MULT_RCANCEL) THEN
      ASM_REWRITE_TAC[MULT_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN `?q. (p:num) = j + q` (X_CHOOSE_THEN `q:num` SUBST_ALL_TAC)
        THENL
     [ASM_MESON_TAC[LE_EXISTS; LT_IMP_LE]; REWRITE_TAC[ADD_SUB2]] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (0..n)
       (\a. if b < a /\ (a - b) divides b /\ j * a + q * b = n
            then ring_mul k ((V:num->A) (a - b)) (ring_pow k c (a - b))
            else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      ASM_CASES_TAC `(j:num) * a + q * b = n` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(b:num) < a` THEN ASM_REWRITE_TAC[] THENL
       [SUBGOAL_THEN `?e. (a:num) = b + e` (X_CHOOSE_THEN `e:num` SUBST_ALL_TAC)
           THENL
         [ASM_MESON_TAC[LE_EXISTS; LT_IMP_LE]; ALL_TAC] THEN
        ASM_SIMP_TAC[ADD_SUB2; tsslot_powcancel] THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW];
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL; RING_POW]];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM RING_SUM_RESTRICT_SET] THEN
    MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
    EXISTS_TAC `\a:num. a - b` THEN EXISTS_TAC `\e:num. b + e` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_NUMSEG; LE_0] THEN CONJ_TAC THENL
     [X_GEN_TAC `e:num` THEN STRIP_TAC THEN REWRITE_TAC[ADD_SUB2] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~((e:num) = 0)` ASSUME_TAC THENL
       [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
      SUBGOAL_THEN `(b:num) <= (j + q) * b /\ e <= j * e` MP_TAC THENL
       [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB] THEN ASM_ARITH_TAC;
      X_GEN_TAC `a:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `?e. (a:num) = b + e` (X_CHOOSE_THEN `e:num` SUBST_ALL_TAC)
          THENL
       [ASM_MESON_TAC[LE_EXISTS; LT_IMP_LE]; ALL_TAC] THEN
      REWRITE_TAC[ADD_SUB2] THEN
      UNDISCH_TAC `(j:num) * (b + e) + q * b = n` THEN
      REWRITE_TAC[LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB] THEN ARITH_TAC]) in
  let tsslot_g2lt = prove
   (`!k p (c:A) j (w:num->A) n b.
          ring_unit k c /\ 0 < j /\ j < p /\ ~(b = 0) /\
          (!e. w e IN ring_carrier k)
          ==> ring_sum k (0..n)
               (\a. if j * a + (p - j) * b = n
                    then ring_mul k
                          (if a < b
                           then (if (b - a) divides b then w (b - a)
                                 else ring_0 k)
                           else ring_0 k)
                          (ring_mul k (ring_pow k c a)
                                      (ring_pow k (ring_inv k c) b))
                    else ring_0 k) =
              ring_sum k {d | d divides b /\ ~(b = 0)}
               (\e. if n + j * e = p * b
                    then ring_mul k (w e) (ring_pow k (ring_inv k c) e)
                    else ring_0 k)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier k /\ ring_inv k c IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ring_unit; RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `!x y:num. 1 <= y ==> x <= y * x` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`1`; `y:num`; `x:num`] LE_MULT_RCANCEL) THEN
      ASM_REWRITE_TAC[MULT_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN `?q. (p:num) = j + q` (X_CHOOSE_THEN `q:num` SUBST_ALL_TAC)
        THENL
     [ASM_MESON_TAC[LE_EXISTS; LT_IMP_LE]; REWRITE_TAC[ADD_SUB2]] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (0..n)
       (\a. if a < b /\ (b - a) divides b /\ j * a + q * b = n
            then ring_mul k ((w:num->A) (b - a))
                            (ring_pow k (ring_inv k c) (b - a))
            else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      ASM_CASES_TAC `(j:num) * a + q * b = n` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(a:num) < b` THEN ASM_REWRITE_TAC[] THENL
       [SUBGOAL_THEN `?e. (b:num) = a + e` (X_CHOOSE_THEN `e:num` SUBST_ALL_TAC)
           THENL
         [ASM_MESON_TAC[LE_EXISTS; LT_IMP_LE]; ALL_TAC] THEN
        ASM_SIMP_TAC[ADD_SUB2; tsslot_powcancel] THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW];
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL; RING_POW]];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM RING_SUM_RESTRICT_SET] THEN
    MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
    EXISTS_TAC `\a:num. b - a` THEN EXISTS_TAC `\e:num. b - e` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_NUMSEG; LE_0] THEN CONJ_TAC THENL
     [X_GEN_TAC `e:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `~((e:num) = 0)` ASSUME_TAC THENL
       [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
      SUBGOAL_THEN `?d. (b:num) = e + d` (X_CHOOSE_THEN `d:num` SUBST_ALL_TAC)
          THENL
       [ASM_MESON_TAC[DIVIDES_LE; LE_EXISTS]; ALL_TAC] THEN
      REWRITE_TAC[ADD_SUB2; ADD_SUB] THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(d:num) <= j * d` MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `(n:num) + j * e = (j + q) * (e + d)` THEN
      REWRITE_TAC[LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB] THEN ASM_ARITH_TAC;
      X_GEN_TAC `a:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `?e. (b:num) = a + e` (X_CHOOSE_THEN `e:num` SUBST_ALL_TAC)
          THENL
       [ASM_MESON_TAC[LE_EXISTS; LT_IMP_LE]; ALL_TAC] THEN
      REWRITE_TAC[ADD_SUB2; ADD_SUB] THEN
      UNDISCH_TAC `(j:num) * a + q * (a + e) = n` THEN
      REWRITE_TAC[LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB] THEN ARITH_TAC]) in
  let tsslot_g2eq = prove
   (`!k p (c:A) j (U:num->A) n b.
          ring_unit k c /\ j < p /\ b <= n
          ==> ring_sum k (0..n)
               (\a. if j * a + (p - j) * b = n
                    then ring_mul k
                          (if a = b
                           then ring_sum k {d | d divides b /\ ~(b = 0)} U
                           else ring_0 k)
                          (ring_mul k (ring_pow k c a)
                                      (ring_pow k (ring_inv k c) b))
                    else ring_0 k) =
              ring_sum k {d | d divides b /\ ~(b = 0)}
               (\e. if n = p * b then U e else ring_0 k)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier k /\ ring_inv k c IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ring_unit; RING_INV]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (0..n)
       (\a. if a = b
            then (if n = p * b
                  then ring_sum k {d | d divides b /\ ~(b = 0)} (U:num->A)
                  else ring_0 k)
            else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      ASM_CASES_TAC `a:num = b` THEN ASM_REWRITE_TAC[] THENL
       [ASM_SIMP_TAC[tsslot_powcancel; RING_MUL_RID; RING_SUM] THEN
        AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[GSYM RIGHT_ADD_DISTRIB] THEN
        ASM_SIMP_TAC[ARITH_RULE `(j:num) < p ==> j + (p - j) = p`] THEN
            ARITH_TAC;
        COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL; RING_POW]];
      ALL_TAC] THEN
    REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0] THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(n:num) = p * b` THEN
    ASM_REWRITE_TAC[RING_SUM; RING_0; RING_SUM_0; ETA_AX]) in
  let tsslot_g2gen = prove
   (`!k p (c:A) j (U:num->A) (V:num->A) (w:num->A) n.
          ring_unit k c /\ 0 < j /\ j < p /\
          (!e. U e IN ring_carrier k) /\ (!e. V e IN ring_carrier k) /\
          (!e. w e IN ring_carrier k) /\ V 0 = ring_0 k
          ==> ring_sum k (0..n)
               (\b. ring_sum k (0..n)
                 (\a. if j * a + (p - j) * b = n
                      then ring_mul k
                            (if a = b
                             then ring_sum k {d | d divides b /\ ~(b = 0)} U
                             else if b < a
                             then (if (a - b) divides b then V (a - b)
                                   else ring_0 k)
                             else (if (b - a) divides b then w (b - a)
                                   else ring_0 k))
                            (ring_mul k (ring_pow k c a)
                                        (ring_pow k (ring_inv k c) b))
                      else ring_0 k)) =
              ring_add k
               (if j divides n
                then ring_mul k (V (n DIV j)) (ring_pow k c (n DIV j))
                else ring_0 k)
               (ring_sum k (0..n)
                 (\M. ring_sum k {d | d divides M /\ ~(M = 0)}
                   (\e. ring_add k
                         (ring_add k
                           (if n = p * M + j * e
                            then ring_mul k (V e) (ring_pow k c e)
                            else ring_0 k)
                           (if n + j * e = p * M
                            then ring_mul k (w e) (ring_pow k (ring_inv k c) e)
                            else ring_0 k))
                         (if n = p * M then U e else ring_0 k))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier k /\ ring_inv k c IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ring_unit; RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!e. ring_pow k (c:A) e IN ring_carrier k /\
           ring_pow k (ring_inv k c) e IN ring_carrier k) /\
      (!a b. ring_mul k (ring_pow k (c:A) a) (ring_pow k (ring_inv k c) b)
             IN ring_carrier k)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (0..n)
       (\b. ring_add k
             (if b = 0
              then (if j divides n
                    then ring_mul k ((V:num->A) (n DIV j))
                                    (ring_pow k (c:A) (n DIV j))
                    else ring_0 k)
              else ring_0 k)
             (ring_sum k {d | d divides b /\ ~(b = 0)}
               (\e. ring_add k
                     (ring_add k
                       (if n = p * b + j * e
                        then ring_mul k (V e) (ring_pow k c e)
                        else ring_0 k)
                       (if n + j * e = p * b
                        then ring_mul k ((w:num->A) e)
                                        (ring_pow k (ring_inv k c) e)
                        else ring_0 k))
                     (if n = p * b then (U:num->A) e else ring_0 k))))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SIMP_TAC[RING_SUM_ADD; FINITE_NUMSEG; tsslot_condin; COND_ID;
          RING_SUM;
                   RING_0; RING_MUL; RING_POW; RING_SUM_DELTA; IN_NUMSEG;
                   LE_0]] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
    ASM_CASES_TAC `(b:num) = 0` THENL
     [UNDISCH_TAC `(b:num) = 0` THEN DISCH_THEN SUBST_ALL_TAC THEN
      REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; SUB_0; DIVIDES_0; EMPTY_GSPEC;
                  RING_SUM_CLAUSES; RING_POW_0] THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_POW; RING_ADD_RZERO; tsslot_condin;
                   COND_ID; RING_MUL; RING_0] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum k (0..n)
         (\a. if j * a = n then ring_mul k ((V:num->A) a) (ring_pow k c a)
              else ring_0 k)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_CASES_TAC `(a:num) = 0` THEN ASM_REWRITE_TAC[LT_NZ];
        ASM_SIMP_TAC[tsslot_sumdelta]];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE {d | (d:num) divides b}` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..b` THEN
      REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
      ASM_MESON_TAC[DIVIDES_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE {d | (d:num) divides b /\ ~(b = 0)}` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (0..n)
       (\a. ring_add k
             (ring_add k
               (if j * a + (p - j) * b = n
                then ring_mul k
                      (if b < a
                       then (if (a - b) divides b then (V:num->A) (a - b)
                             else ring_0 k)
                       else ring_0 k)
                      (ring_mul k (ring_pow k (c:A) a)
                                  (ring_pow k (ring_inv k c) b))
                else ring_0 k)
               (if j * a + (p - j) * b = n
                then ring_mul k
                      (if a < b
                       then (if (b - a) divides b then (w:num->A) (b - a)
                             else ring_0 k)
                       else ring_0 k)
                      (ring_mul k (ring_pow k c a)
                                  (ring_pow k (ring_inv k c) b))
                else ring_0 k))
             (if j * a + (p - j) * b = n
              then ring_mul k
                    (if a = b
                     then ring_sum k {d | d divides b /\ ~(b = 0)} (U:num->A)
                     else ring_0 k)
                    (ring_mul k (ring_pow k c a)
                                (ring_pow k (ring_inv k c) b))
              else ring_0 k))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      COND_CASES_TAC THENL [ALL_TAC; ASM_SIMP_TAC[RING_ADD_RZERO; RING_0]] THEN
      ASM_CASES_TAC `a:num = b` THENL
       [ASM_REWRITE_TAC[LT_REFL] THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_MUL; RING_POW;
                     RING_SUM; RING_0];
        ALL_TAC] THEN
      ASM_CASES_TAC `(b:num) < a` THENL
       [ASM_SIMP_TAC[ARITH_RULE `(b:num) < a ==> ~(a < b)`] THEN COND_CASES_TAC
           THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL;
                     RING_POW; RING_0];
        ALL_TAC] THEN
      SUBGOAL_THEN `(a:num) < b` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL;
                   RING_POW; RING_0];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_ADD; FINITE_NUMSEG; tsslot_condin; COND_ID; RING_ADD;
                 RING_MUL; RING_POW; RING_0; RING_SUM; RING_ADD_LZERO;
                 tsslot_g2gt; tsslot_g2lt; tsslot_g2eq]) in
  let tsslot_univx = prove
   (`!(k:A ring) a b.
          ring_of_int k
           (modular_tateunivx (\v. if v = 0 then a else if v = 1 then b else 0))
               =
          if a = b
          then ring_sum k {d | d divides b /\ ~(b = 0)}
                (\d. ring_neg k (ring_mul k (ring_of_num k 2) (ring_of_num k
                    d)))
          else if b < a
          then (if (a - b) divides b then ring_of_num k (a - b) else ring_0 k)
          else (if (b - a) divides b then ring_of_num k (b - a) else ring_0 k)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[MODULAR_TATEUNIVX_COEFF] THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN `FINITE {d | d divides b /\ ~(b = 0)}` ASSUME_TAC THENL
       [ASM_CASES_TAC `b = 0` THEN ASM_REWRITE_TAC[EMPTY_GSPEC; FINITE_EMPTY]
           THEN
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..b` THEN
        REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
        ASM_MESON_TAC[DIVIDES_LE];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_OF_INT_MUL; RING_OF_INT_ISUM; RING_OF_INT_NEG;
                   RING_OF_INT_OF_NUM] THEN
      ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_NEG; RING_OF_NUM] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[RING_MUL_LNEG; RING_OF_NUM];
      REPEAT(COND_CASES_TAC THEN
             ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_INT_0])]) in
  prove
   (`!k p (c:A) j n.
          ring_unit k c /\ 0 < j /\ j < p
          ==> coeff n (modular_slotsubst k p c j modular_tateunivx) =
              ring_add k
               (if j divides n
                then ring_mul k (ring_of_num k (n DIV j)) (ring_pow k c (n DIV
                    j))
                else ring_0 k)
               (ring_sum k (0..n)
                 (\M. ring_sum k {e | e divides M /\ ~(M = 0)}
                       (\e. ring_mul k (ring_of_num k e)
                             (ring_sub k
                               (ring_add k
                                 (if n = p * M + j * e then ring_pow k c e
                                  else ring_0 k)
                                 (if n + j * e = p * M
                                  then ring_pow k (ring_inv k c) e
                                  else ring_0 k))
                               (if n = p * M then ring_of_num k 2
                                else ring_0 k)))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier k /\ ring_inv k c IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ring_unit; RING_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `c:A`; `j:num`; `modular_tateunivx`;
                   `n:num`] MODULAR_COEFF_SLOTSUBST) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[modular_tateunivx]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[tsslot_univx] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `p:num`; `c:A`; `j:num`;
      `\d. ring_neg k (ring_mul k (ring_of_num k 2) (ring_of_num k d)):A`;
      `\e. ring_of_num k e:A`; `\e. ring_of_num k e:A`; `n:num`]
     tsslot_g2gen) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_NEG; RING_MUL; RING_OF_NUM; RING_OF_NUM_0];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `M:num` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
     (RING_RULE
       `ring_mul r (E:A) (ring_sub r (ring_add r x y) z) =
        ring_add r (ring_add r (ring_mul r E x) (ring_mul r E y))
                   (ring_neg r (ring_mul r z E))`) o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[tsslot_condin; COND_ID; RING_OF_NUM; RING_POW; RING_0;
                   RING_INV];
      DISCH_THEN SUBST1_TAC] THEN
    REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_NEG_0; RING_OF_NUM;
                 RING_POW; RING_INV]);;

(* ------------------------------------------------------------------------- *)
(* Slot congruences, the inverse slot and levels of the toric point.         *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TORICPOINT_LEVEL_MUL =
  let ts9c3_sumlev = prove
   (`!k a p (h:num->A) n.
          ~(a = 0)
          ==> ring_sum k {d | d divides n /\ ~(n = 0)}
                (\d. if (a * p) divides d then h (n DIV d) else ring_0 k) =
              if a divides n
              then ring_sum k {d | d divides (n DIV a) /\ ~(n DIV a = 0)}
                     (\d. if p divides d then h ((n DIV a) DIV d)
                          else ring_0 k)
              else ring_0 k`,
    REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `d:num` THEN STRIP_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THEN
      ASM_MESON_TAC[DIVIDES_TRANS; NUMBER_RULE `!a p:num. a divides a * p`]]
          THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` SUBST1_TAC o REWRITE_RULE[divides]) THEN
    ASM_SIMP_TAC[DIV_MULT; MULT_EQ_0] THEN
    ASM_CASES_TAC `(q:num) = 0` THEN
    ASM_REWRITE_TAC[EMPTY_GSPEC; RING_SUM_CLAUSES] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_sum k (IMAGE (\d. a * d) {d | d divides q})
        (\d. if (a * p) divides d then (h:num->A) ((a * q) DIV d)
             else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE; IN_ELIM_THM] THEN
      CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DIVIDES_LMUL2_EQ];
        X_GEN_TAC `x:num` THEN STRIP_TAC THEN COND_CASES_TAC THEN
        REWRITE_TAC[] THEN
        FIRST_X_ASSUM(X_CHOOSE_THEN `r:num` SUBST_ALL_TAC o
                      REWRITE_RULE[divides]) THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `p * r:num` o
                      REWRITE_RULE[NOT_EXISTS_THM]) THEN
        REWRITE_TAC[MULT_ASSOC] THEN
        UNDISCH_TAC `((a:num) * p) * r divides a * q` THEN
        ASM_SIMP_TAC[GSYM MULT_ASSOC; DIVIDES_LMUL2_EQ]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[EQ_MULT_LCANCEL]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `d:num` THEN
    REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[DIVIDES_LMUL2_EQ; DIV_MULT2]) in
  let ts9c3_condlev = prove
   (`!a p n (t:num->A) z.
          ~(a = 0)
          ==> (if (a * p) divides n then t (n DIV (a * p)) else z) =
              (if a divides n
               then (if p divides (n DIV a) then t ((n DIV a) DIV p) else z)
               else z)`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `(a:num) divides n` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` SUBST1_TAC o
                    REWRITE_RULE[divides]) THEN
      ASM_SIMP_TAC[DIV_MULT; DIVIDES_LMUL2_EQ; DIV_MULT2;
                   NUMBER_RULE `!a q:num. a divides a * q`];
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      ASM_MESON_TAC[NUMBER_RULE `!a p n:num. (a * p) divides n ==> a divides
          n`]]) in
  let ts9c3_qexpemb = prove
   (`!k a (s:(1->num)->A).
          field k /\ ~(a = 0) /\ s IN ring_carrier(powser_ring k (:1))
          ==> laurent_qexpand k a (laurent_embed k s) =
              laurent_embed k
               (\m. if a divides m one then s (\v. m one DIV a) else ring_0 k)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\m:1->num. if a divides m one then (s:(1->num)->A) (\v:1. m one DIV a)
                  else ring_0 k) IN ring_carrier(powser_ring k (:1))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(s:(1->num)->A) IN ring_carrier(powser_ring k (:1))` THEN
      REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
                  RING_POWERSERIES_COEFF; coeff] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND; LRF_EMBED] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_EMBED] THEN
    X_GEN_TAC `i:int` THEN REWRITE_TAC[coeff] THEN
    ASM_CASES_TAC `&0 <= (i:int)` THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST1_TAC o
                    GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EXISTS]) THEN
      REWRITE_TAC[INT_OF_NUM_DIV; INT_POS; NUM_OF_INT_OF_NUM;
                  GSYM num_divides];
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `q:int` SUBST_ALL_TAC o
                    REWRITE_RULE[int_divides]) THEN
      ASM_SIMP_TAC[MC_INT_DIV_LMUL] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      ASM_MESON_TAC[INT_LE_MUL; INT_POS]]) in
  prove
   (`!k p a (c:A).
          field k /\ ~(a = 0) /\ c IN ring_carrier k
          ==> modular_toricpoint k (a * p) c =
              (laurent_qexpand k a (FST(modular_toricpoint k p c)),
               laurent_qexpand k a (SND(modular_toricpoint k p c)))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[modular_toricpoint; FST; SND; PAIR_EQ]
        THEN
    SUBGOAL_THEN
     `((\m:1->num.
               if m one = 0
               then ring_div k c (ring_pow k (ring_sub k (ring_1 k) c) 2)
               else ring_sub k
                     (ring_sum k {d | d divides m one /\ ~(m one = 0)}
                       (\d. if p divides d
                            then ring_mul k (ring_of_num k (m one DIV d))
                                   (ring_add k (ring_pow k c (m one DIV d))
                                      (ring_pow k (ring_inv k c) (m one DIV d)))
                            else ring_0 k))
                     (ring_mul k (ring_of_num k 2)
                       (if p divides m one
                        then ring_sum k
                              {e | e divides m one DIV p /\ ~(m one DIV p = 0)}
                              (\e. ring_of_num k e)
                        else ring_0 k))):(1->num)->A) IN
                            ring_carrier(powser_ring k (:1)) /\
      ((\m:1->num.
               if m one = 0
               then ring_div k (ring_pow k c 2)
                      (ring_pow k (ring_sub k (ring_1 k) c) 3)
               else ring_add k
                     (ring_sum k {d | d divides m one /\ ~(m one = 0)}
                       (\d. if p divides d
                            then ring_sub k
                                   (ring_mul k
                                      (ring_of_num k (binom(m one DIV d,2)))
                                      (ring_pow k c (m one DIV d)))
                                   (ring_mul k
                                      (ring_of_num k (binom(m one DIV d + 1,2)))
                                      (ring_pow k (ring_inv k c) (m one DIV d)))
                            else ring_0 k))
                     (if p divides m one
                      then ring_sum k
                            {e | e divides m one DIV p /\ ~(m one DIV p = 0)}
                            (\e. ring_of_num k e)
                      else ring_0 k)):(1->num)->A) IN ring_carrier(powser_ring k
                          (:1))`
    (fun th -> REWRITE_TAC(map (fun t -> MATCH_MP ts9c3_qexpemb
       (CONJ (ASSUME `field (k:A ring)`) (CONJ (ASSUME `~((a:num) = 0)`) t)))
       (CONJUNCTS th))) THENL
     [CONJ_TAC THEN
      REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
                  RING_POWERSERIES_COEFF; coeff] THEN
      GEN_TAC THEN REPEAT COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_DIV; RING_POW; RING_SUB; RING_1; RING_ADD; RING_MUL;
                   RING_SUM; RING_OF_NUM; RING_0; RING_INV];
      ALL_TAC] THEN
    CONJ_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `m:1->num` THEN REWRITE_TAC[] THEN
    FIRST_ASSUM(fun anz -> REWRITE_TAC(map (C MATCH_MP anz) [BETA_RULE(ISPECL
      [`k:A ring`; `a:num`; `p:num`;
       `\x. ring_mul k (ring_of_num k x)
              (ring_add k (ring_pow k (c:A) x) (ring_pow k (ring_inv k c) x))`]
      ts9c3_sumlev);
     BETA_RULE(ISPECL
      [`k:A ring`; `a:num`; `p:num`;
       `\x. ring_sub k
              (ring_mul k (ring_of_num k (binom(x,2))) (ring_pow k (c:A) x))
              (ring_mul k (ring_of_num k (binom(x + 1,2)))
                          (ring_pow k (ring_inv k c) x))`]
      ts9c3_sumlev);
     BETA_RULE(ISPECL
      [`a:num`; `p:num`; `(m:1->num) one`;
       `\x. ring_sum k {e | e divides x /\ ~(x = 0)} (\e. ring_of_num k e):A`;
       `ring_0 k:A`] ts9c3_condlev)])) THEN
    ASM_CASES_TAC `(m:1->num) one = 0` THEN ASM_REWRITE_TAC[DIVIDES_0; DIV_0]
        THEN
    ASM_CASES_TAC `a divides (m:1->num) one` THEN ASM_REWRITE_TAC[] THEN
    TRY(SUBGOAL_THEN `~((m:1->num) one DIV a = 0)` (fun th -> REWRITE_TAC[th])
        THEN
        ASM_SIMP_TAC[DIV_EQ_0; NOT_LT] THEN
        MP_TAC(SPECL [`a:num`; `(m:1->num) one`] DIVIDES_LE) THEN
        ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM; RING_SUB_REFL; RING_ADD_LZERO;
                 RING_0]);;
