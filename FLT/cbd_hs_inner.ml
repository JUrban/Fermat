(* ========================================================================= *)
(* Semi-definite inner product spaces of complex functions: Bessel's         *)
(* inequality, Parseval's identity, the Riesz-Fischer theorem, orthonormal   *)
(* bases, and the definite model of a semi-definite space.                   *)
(*                                                                           *)
(* The setting is that of FLT/cfunspectral.ml and FLT/cbd_hs_defs            *)
(* .ml: a space is a set s of functions A->complex with the pointwise        *)
(* operations and a form ip on s that is linear in its SECOND argument, with *)
(* ip x x real and nonnegative (ips_semi_space s ip); the norm is ips_norm   *)
(* ip x = sqrt(Re(ip x x)). The form need not be definite: vectors of norm   *)
(* zero other than the zero function are allowed, as in L2 of a measure      *)
(* taken as a set of functions. So an equation x = y is replaced by the      *)
(* statement that x - y has norm zero where it matters, and no proof divides *)
(* by a norm that may vanish.                                                *)
(* Orthonormal sets b are sets of vectors of any cardinality; sums over b    *)
(* are unordered sums (Multivariate/family_sums.ml), real ones written with  *)
(* lift and drop.                                                            *)
(*                                                                           *)
(* Main theorems, for ips_semi_space s ip:                                   *)
(*                                                                           *)
(*   IPS_SEMI_CAUCHY_SCHWARZ   norm(ip x y) <= ips_norm ip x * ips_norm ip y *)
(*   IPS_SEMI_INNER_NULL       a vector of norm zero is orthogonal to s      *)
(*   IPS_BESSEL_INEQUALITY     for an orthonormal subset b of s and x in s   *)
(*       the family e |-> norm(ip e x) pow 2 is summable over b, with sum at *)
(*       most ips_norm ip x pow 2 (IPS_BESSEL_INEQUALITY_FINITE for finite   *)
(*       b; IPS_ORTHONORMAL_COEFFICIENTS_COUNTABLE: only countably many of   *)
(*       the coefficients ip e x are nonzero)                                *)
(*   IPS_PARSEVAL              equality holds iff x is in the closed span    *)
(*       ips_closure s ip (ips_span b) of b; IPS_PARSEVAL_INNER: then ip x y *)
(*       is the sum over b of ip x e * ip e y, for every y in s              *)
(*   IPS_CLOSURE_ORTHONORMAL_SPAN_PARTIAL_SUMS   x is in the closed span of  *)
(*       b iff the partial sums of its Fourier series over the finite        *)
(*       subsets of b tend to x                                              *)
(*   IPS_RIESZ_FISCHER         if s is complete (ips_complete s ip), every   *)
(*       family c of coefficients on b with summable squares is the family   *)
(*       of the coefficients ip e y of some y in the closed span of b        *)
(*   IPS_PROJECTION_ORTHONORMAL_SPAN   s complete: every x in s is g + w     *)
(*       with g in the closed span of b and w orthogonal to b                *)
(*   IPS_CLOSURE_ORTHONORMAL_SPAN_EQ   s complete: x is in the closed span   *)
(*       of b iff x is orthogonal to every vector orthogonal to b            *)
(*   IPS_ORTHONORMAL_BASIS_EXISTS   s complete: every orthonormal subset of  *)
(*       s is contained in an orthonormal basis (ips_orthonormal_basis: an   *)
(*       orthonormal set with dense span); IPS_ORTHONORMAL_BASIS_EQ_MAXIMAL: *)
(*       b is a basis iff only vectors of norm zero are orthogonal to b      *)
(*   IPS_ORTHONORMAL_BASIS_PARSEVAL, IPS_ORTHONORMAL_BASIS_INNER   the two   *)
(*       forms of Parseval's identity for an orthonormal basis               *)
(*   IPS_SEMI_SPACE_DEFINITE_MODEL   there are a map q on s and a form ipq   *)
(*       such that IMAGE q s with ipq is an ips_space (definite), q is       *)
(*       linear and preserves the form, q x = q y iff x - y has norm zero,   *)
(*       the model is complete iff s is, and every linear operator on s that *)
(*       preserves the vectors of norm zero induces a linear operator on the *)
(*       model, symmetric or compact if the given one is. This transfers the *)
(*       theorems on definite spaces of FLT/cfunspectral.ml and of the       *)
(*       files built on it to semi-definite spaces.                          *)
(*                                                                           *)
(* Before these: the lemma layer of FLT/cfunspectral.ml and FLT/             *)
(* cfunspecop.ml with ips_semi_space in place of ips_space (IPS_SEMI_...),   *)
(* subspaces (IPS_SEMI_SPACE_SUBSPACE; IPS_SPACE_SUBSPACE for definite       *)
(* spaces), finite combinations (IPS_SEMI_VSUM, IPS_SEMI_INNER_VSUM and      *)
(* variants), spans, closures and orthogonal complements (IPS_SPAN_MONO,     *)
(* IPS_SEMI_ORTHOGONAL_SPAN, IPS_SEMI_ORTHOGONAL_CLOSURE), subsets of        *)
(* orthonormal sets (IPS_ORTHONORMAL_SUBSET).                                *)
(*                                                                           *)
(* Method. Cauchy-Schwarz without division: for real p and q the square of   *)
(* p x - q (ip y x) y has nonnegative real part, a quadratic form in p and   *)
(* q; the values p = ip y y, q = 1 give the inequality, and if ip y y = 0    *)
(* the form is linear in q, which forces ip x y = 0. For a finite            *)
(* orthonormal set the partial sum of the Fourier series of x is the nearest *)
(* point to x in the span (Pythagoras). Bessel's inequality for an arbitrary *)
(* orthonormal set is the bound on the finite partial sums (FAMILY_SUMMABLE_ *)
(* POS, FAMILY_SUM_POS_SUP), and Parseval's identity says that the distances *)
(* from x to the partial sums tend to zero. Riesz-Fischer: a summable family *)
(* has an increasing sequence of finite sets of indices outside which all    *)
(* finite sums are small (FAMILY_SUMMABLE_EXHAUSTION, a general lemma on     *)
(* unordered sums); the partial sums over these sets are a Cauchy sequence,  *)
(* and the coefficients of their limit are found by continuity of the form.  *)
(* Bases: ZL_SUBSETS_UNIONS_NONEMPTY (Library/wo.ml) gives a maximal         *)
(* orthonormal set above a given one; a vector of positive norm orthogonal   *)
(* to it could be scaled to norm one and added. The definite model: q x is   *)
(* the function y |-> ip y x on s, extended by zero; the form of two members *)
(* of the image is the form of representatives chosen by the epsilon         *)
(* operator, and it does not depend on the representatives.                  *)
(*                                                                           *)
(* No new constants. The lemmas CBDHSI_DEFINITE_MODEL_... are local to this  *)
(* file: they state the properties of the definite model for any map q       *)
(* with its defining equation. FLT/cfunhaarint.ml is needed for the          *)
(* definition of ips_complete only. The file sets the numeral priorities     *)
(* after its needs lines and restores the interface at its end.              *)
(* ========================================================================= *)
(* Pruned for this repository: 65 of the 75 theorems of this file are kept.  *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The text of this file is read with the flag on; the     *)
(* value on entry is put back at the end.                                    *)
(* ------------------------------------------------------------------------- *)

let cbd_hs_inner_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_hs_defs.ml";;
type_invention_error := false;;
needs "FLT/cfunhaarint.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
type_invention_error := true;;

let cbd_hs_inner_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* A general lemma on unordered sums: a summable family has an increasing    *)
(* sequence of finite sets of indices outside which all finite sums are      *)
(* small.                                                                    *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMMABLE_EXHAUSTION = prove
 (`!(s:A->bool) (f:A->real^N).
     family_summable s f
     ==> ?u. (!n. FINITE(u n) /\ u n SUBSET s) /\
             (!m n. m <= n ==> u m SUBSET u n) /\
             (!n d. FINITE d /\ d SUBSET s /\ DISJOINT (u n) d
                    ==> norm(vsum d f) < inv(&n + &1))`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [FAMILY_SUMMABLE_CAUCHY] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `!n. ?t. FINITE t /\ t SUBSET s /\
              !d. FINITE d /\ d SUBSET s /\ DISJOINT t d
                  ==> norm(vsum d (f:A->real^N)) < inv(&n + &1)`
    MP_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC th THEN
      REWRITE_TAC[REAL_LT_INV_EQ] THEN REAL_ARITH_TAC;
      ALL_TAC]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:num->A->bool`) THEN
  EXISTS_TAC `\n. UNIONS (IMAGE (t:num->A->bool) (0..n))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[FINITE_UNIONS; UNIONS_SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_UNIONS THEN
    MATCH_MP_TAC IMAGE_SUBSET THEN REWRITE_TAC[SUBSET_NUMSEG] THEN
    ASM_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`n:num`; `d:A->bool`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
     `DISJOINT (p:A->bool) d ==> !q. q SUBSET p ==> DISJOINT q d`)) THEN
    REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Definite spaces are semi-definite, and what the difference is.            *)
(* ------------------------------------------------------------------------- *)

let IPS_SPACE_IMP_SEMI_SPACE = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex).
     ips_space s ip ==> ips_semi_space s ip`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_space; ips_semi_space] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let IPS_SPACE_EQ_SEMI_SPACE = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex).
     ips_space s ip <=>
     ips_semi_space s ip /\
     (!x. x IN s /\ ip x x = Cx(&0) ==> x = (\a. Cx(&0)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_space; ips_semi_space] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The clauses of the definition, one by one.                                *)
(* ------------------------------------------------------------------------- *)

let IPS_SEMI_ZERO = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex).
     ips_semi_space s ip ==> (\a. Cx(&0)) IN s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_semi_space] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let IPS_SEMI_ADD = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) x y.
     ips_semi_space s ip /\ x IN s /\ y IN s ==> (\a. x a + y a) IN s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_semi_space] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let IPS_SEMI_CMUL = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) c x.
     ips_semi_space s ip /\ x IN s ==> (\a. c * x a) IN s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_semi_space] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let IPS_SEMI_INNER_SYM = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) x y.
     ips_semi_space s ip /\ x IN s /\ y IN s ==> ip y x = cnj(ip x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_semi_space] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let IPS_SEMI_INNER_RADD = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) x y z.
     ips_semi_space s ip /\ x IN s /\ y IN s /\ z IN s
     ==> ip x (\a. y a + z a) = ip x y + ip x z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_semi_space] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let IPS_SEMI_INNER_RMUL = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) c x y.
     ips_semi_space s ip /\ x IN s /\ y IN s
     ==> ip x (\a. c * y a) = c * ip x y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_semi_space] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let IPS_SEMI_INNER_POS_LE = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) x.
     ips_semi_space s ip /\ x IN s
     ==> real(ip x x) /\ &0 <= Re(ip x x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_semi_space] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Subspaces, differences, and the form in its first argument.               *)
(* ------------------------------------------------------------------------- *)

let IPS_SEMI_SPACE_SUBSPACE = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (v:(A->complex)->bool).
     ips_semi_space s ip /\ v SUBSET s /\
     (\a. Cx(&0)) IN v /\
     (!x y. x IN v /\ y IN v ==> (\a. x a + y a) IN v) /\
     (!c x. x IN v ==> (\a. c * x a) IN v)
     ==> ips_semi_space v ip`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_semi_space; SUBSET] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

(* A subspace of a definite space is a definite space.                       *)

let IPS_SPACE_SUBSPACE = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (v:(A->complex)->bool).
        ips_space s ip /\ v SUBSET s /\
        (\a. Cx(&0)) IN v /\
        (!x y. x IN v /\ y IN v ==> (\a. x a + y a) IN v) /\
        (!c x. x IN v ==> (\a. c * x a) IN v)
        ==> ips_space v ip`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_space; SUBSET] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let IPS_SEMI_SUB = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) x y.
     ips_semi_space s ip /\ x IN s /\ y IN s ==> (\a. x a - y a) IN s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\a:A. (x:A->complex) a - y a) = (\a. x a + --Cx(&1) * y a)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC IPS_SEMI_ADD THEN
  EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
  ASM_REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC IPS_SEMI_CMUL THEN
  EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
  ASM_REWRITE_TAC[ETA_AX]);;

let IPS_SEMI_INNER_ZERO = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) x.
     ips_semi_space s ip /\ x IN s
     ==> ip x (\a. Cx(&0)) = Cx(&0) /\ ip (\a. Cx(&0)) x = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`]
    IPS_SEMI_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `Cx(&0)`; `x:A->complex`; `x:A->complex`]
    IPS_SEMI_INNER_RMUL) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `x:A->complex`; `\a:A. Cx(&0)`]
    IPS_SEMI_INNER_SYM) THEN
  ASM_REWRITE_TAC[CNJ_CX]);;

let IPS_SEMI_INNER_LADD = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) x y z.
     ips_semi_space s ip /\ x IN s /\ y IN s /\ z IN s
     ==> ip (\a. x a + y a) z = ip x z + ip y z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\a:A. (x:A->complex) a + y a) IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_ADD THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `z:A->complex`; `\a:A. (x:A->complex) a + y a`]
    IPS_SEMI_INNER_SYM) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `z:A->complex`; `x:A->complex`]
    IPS_SEMI_INNER_SYM) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `z:A->complex`; `y:A->complex`]
    IPS_SEMI_INNER_SYM) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `z:A->complex`; `x:A->complex`; `y:A->complex`]
    IPS_SEMI_INNER_RADD) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[CNJ_ADD]);;

let IPS_SEMI_INNER_LMUL = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) c x y.
     ips_semi_space s ip /\ x IN s /\ y IN s
     ==> ip (\a. c * x a) y = cnj c * ip x y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\a:A. c * (x:A->complex) a) IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_CMUL THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `y:A->complex`; `\a:A. c * (x:A->complex) a`]
    IPS_SEMI_INNER_SYM) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `y:A->complex`; `x:A->complex`]
    IPS_SEMI_INNER_SYM) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `c:complex`; `y:A->complex`; `x:A->complex`]
    IPS_SEMI_INNER_RMUL) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[CNJ_MUL]);;

let IPS_SEMI_INNER_RSUB = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) x y z.
     ips_semi_space s ip /\ x IN s /\ y IN s /\ z IN s
     ==> ip x (\a. y a - z a) = ip x y - ip x z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\a:A. (y:A->complex) a - z a) = (\a. y a + --Cx(&1) * z a)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\a:A. --Cx(&1) * (z:A->complex) a) IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_CMUL THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `x:A->complex`; `y:A->complex`;
                 `\a:A. --Cx(&1) * (z:A->complex) a`]
    IPS_SEMI_INNER_RADD) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `--Cx(&1)`; `x:A->complex`; `z:A->complex`]
    IPS_SEMI_INNER_RMUL) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN CONV_TAC COMPLEX_RING);;

let IPS_SEMI_INNER_LSUB = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) x y z.
     ips_semi_space s ip /\ x IN s /\ y IN s /\ z IN s
     ==> ip (\a. x a - y a) z = ip x z - ip y z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\a:A. (x:A->complex) a - y a) IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_SUB THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `z:A->complex`; `\a:A. (x:A->complex) a - y a`]
    IPS_SEMI_INNER_SYM) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `z:A->complex`; `x:A->complex`]
    IPS_SEMI_INNER_SYM) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `z:A->complex`; `y:A->complex`]
    IPS_SEMI_INNER_SYM) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `z:A->complex`; `x:A->complex`; `y:A->complex`]
    IPS_SEMI_INNER_RSUB) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[CNJ_SUB]);;

(* ------------------------------------------------------------------------- *)
(* The norm: ips_norm ip x = sqrt(Re(ip x x)).                               *)
(* ------------------------------------------------------------------------- *)

let IPS_SEMI_NORM_POW_2 = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) x.
     ips_semi_space s ip /\ x IN s ==> ips_norm ip x pow 2 = Re(ip x x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ips_norm] THEN
  MATCH_MP_TAC SQRT_POW_2 THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`; `x:A->complex`]
    IPS_SEMI_INNER_POS_LE) THEN
  ASM_SIMP_TAC[]);;

let IPS_SEMI_INNER_SELF = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) x.
     ips_semi_space s ip /\ x IN s ==> ip x x = Cx(ips_norm ip x pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`; `x:A->complex`]
    IPS_SEMI_NORM_POW_2) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`; `x:A->complex`]
    IPS_SEMI_INNER_POS_LE) THEN
  ASM_REWRITE_TAC[REAL] THEN STRIP_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[]);;

let IPS_SEMI_NORM_POS_LE = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) x.
     ips_semi_space s ip /\ x IN s ==> &0 <= ips_norm ip x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ips_norm] THEN
  MATCH_MP_TAC SQRT_POS_LE THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`; `x:A->complex`]
    IPS_SEMI_INNER_POS_LE) THEN
  ASM_SIMP_TAC[]);;

let IPS_SEMI_NORM_EQ_0 = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) x.
     ips_semi_space s ip /\ x IN s
     ==> (ips_norm ip x = &0 <=> ip x x = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`; `x:A->complex`]
    IPS_SEMI_INNER_SELF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CX_INJ; REAL_POW_EQ_0; ARITH_EQ]);;

let IPS_SEMI_NORM_ZERO = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex).
     ips_semi_space s ip ==> ips_norm ip (\a. Cx(&0)) = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`]
    IPS_SEMI_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`; `\a:A. Cx(&0)`]
    IPS_SEMI_INNER_ZERO) THEN
  ASM_REWRITE_TAC[ips_norm] THEN SIMP_TAC[RE_CX; SQRT_0]);;

let IPS_SEMI_NORM_MUL = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) c x.
     ips_semi_space s ip /\ x IN s
     ==> ips_norm ip (\a. c * x a) = norm c * ips_norm ip x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\a:A. c * (x:A->complex) a) IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_CMUL THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Re((ip:(A->complex)->(A->complex)->complex) x x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`; `x:A->complex`]
      IPS_SEMI_INNER_POS_LE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ips_norm] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`; `c:complex`;
                 `\a:A. c * (x:A->complex) a`; `x:A->complex`]
    IPS_SEMI_INNER_RMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`; `c:complex`;
                 `x:A->complex`; `x:A->complex`]
    IPS_SEMI_INNER_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_CNJ; GSYM CX_POW; RE_MUL_CX] THEN
  ASM_SIMP_TAC[SQRT_MUL; REAL_LE_POW_2; POW_2_SQRT; NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The Cauchy-Schwarz inequality. The form need not be definite: for real p  *)
(* and q the vector p x - q (ip y x) y has a square of nonnegative real      *)
(* part, a quadratic form in p and q, and suitable values of p and q give    *)
(* the inequality, also when ip y y = 0.                                     *)
(* ------------------------------------------------------------------------- *)

let IPS_SEMI_CAUCHY_SCHWARZ =
  let lemma = prove
   (`!u v m:real.
        &0 <= u /\ &0 <= v /\
        (!p q. &0 <= p pow 2 * u - &2 * p * q * m + q pow 2 * m * v)
        ==> m <= u * v`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `v = &0` THENL
     [ASM_CASES_TAC `m = &0` THENL
       [ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_LE_REFL]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`&1`; `(u + &1) / m`]) THEN
      ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_MUL_RZERO; REAL_POW_ONE] THEN
      ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPECL [`v:real`; `&1`]) THEN
      REWRITE_TAC[REAL_ARITH
       `v pow 2 * u - &2 * v * &1 * m + &1 pow 2 * m * v =
        v * (u * v - m)`] THEN
      SUBGOAL_THEN `&0 < v` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_MUL_EQ] THEN REAL_ARITH_TAC]) in
  prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) x y.
     ips_semi_space s ip /\ x IN s /\ y IN s
     ==> norm(ip x y) <= ips_norm ip x * ips_norm ip y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_semi_space]) THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "add" (el 1 ths) THEN LABEL_TAC "mul" (el 2 ths) THEN
    LABEL_TAC "add2" (el 4 ths) THEN LABEL_TAC "mul2" (el 5 ths) THEN
    LABEL_TAC "pos" (el 6 ths) THEN
    MP_TAC(SPECL [`x:A->complex`; `y:A->complex`] (el 3 ths))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?u v. ip (x:A->complex) x = Cx u /\
                      ip (y:A->complex) y = Cx v /\
                      &0 <= u /\ &0 <= v`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "pos" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(x:A->complex) IN s`)) THEN
      MP_TAC(MATCH_MP th (ASSUME `(y:A->complex) IN s`))) THEN
    REWRITE_TAC[REAL] THEN REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`Re(ip (x:A->complex) x)`; `Re(ip (y:A->complex) y)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`]
    IPS_SEMI_INNER_LADD) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`]
    IPS_SEMI_INNER_LMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!p q. &0 <= p pow 2 * u -
                &2 * p * q * norm(ip (x:A->complex) (y:A->complex):complex)
                             pow 2 +
                q pow 2 * norm(ip x y:complex) pow 2 * v`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `ip (\a:A. Cx p * (x:A->complex) a + (--Cx q * cnj(ip x y)) * y a)
         (\a. Cx p * x a + (--Cx q * cnj(ip x y)) * y a) =
      Cx(p pow 2 * u - &2 * p * q * norm(ip x y) pow 2 +
         q pow 2 * norm(ip x y) pow 2 * v)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CNJ_CX; CNJ_NEG; CNJ_CNJ; CNJ_MUL; CX_MUL; CX_SUB;
                   CX_ADD; CX_POW; COMPLEX_NORM_POW_2] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REMOVE_THEN "pos" (MP_TAC o SPEC
      `\a:A. Cx p * (x:A->complex) a + (--Cx q * cnj(ip x y)) * y a`) THEN
    ANTS_TAC THENL
     [USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THEN
      USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX];
      ASM_REWRITE_TAC[RE_CX; REAL_CX]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ips_norm; RE_CX; GSYM SQRT_MUL] THEN
  MATCH_MP_TAC REAL_LE_RSQRT THEN MATCH_MP_TAC lemma THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Squared norms of sums and differences, and the triangle inequality.       *)
(* ------------------------------------------------------------------------- *)

let IPS_SEMI_NORM_ADD_POW2 = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) x y.
     ips_semi_space s ip /\ x IN s /\ y IN s
     ==> ips_norm ip (\a. x a + y a) pow 2 =
         ips_norm ip x pow 2 + &2 * Re(ip x y) + ips_norm ip y pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\a:A. (x:A->complex) a + y a) IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_ADD THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `\a:A. (x:A->complex) a + y a`]
    IPS_SEMI_NORM_POW_2) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`; `x:A->complex`]
    IPS_SEMI_NORM_POW_2) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`; `y:A->complex`]
    IPS_SEMI_NORM_POW_2) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `x:A->complex`; `y:A->complex`;
                 `\a:A. (x:A->complex) a + y a`]
    IPS_SEMI_INNER_LADD) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `x:A->complex`; `x:A->complex`; `y:A->complex`]
    IPS_SEMI_INNER_RADD) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `y:A->complex`; `x:A->complex`; `y:A->complex`]
    IPS_SEMI_INNER_RADD) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `x:A->complex`; `y:A->complex`]
    IPS_SEMI_INNER_SYM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[RE_ADD; RE_CNJ] THEN REAL_ARITH_TAC);;

let IPS_SEMI_NORM_SUB_POW2 = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) x y.
     ips_semi_space s ip /\ x IN s /\ y IN s
     ==> ips_norm ip (\a. x a - y a) pow 2 =
         ips_norm ip x pow 2 - &2 * Re(ip x y) + ips_norm ip y pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\a:A. (x:A->complex) a - y a) IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_SUB THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `\a:A. (x:A->complex) a - y a`]
    IPS_SEMI_NORM_POW_2) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`; `x:A->complex`]
    IPS_SEMI_NORM_POW_2) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`; `y:A->complex`]
    IPS_SEMI_NORM_POW_2) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `x:A->complex`; `y:A->complex`;
                 `\a:A. (x:A->complex) a - y a`]
    IPS_SEMI_INNER_LSUB) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `x:A->complex`; `x:A->complex`; `y:A->complex`]
    IPS_SEMI_INNER_RSUB) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `y:A->complex`; `x:A->complex`; `y:A->complex`]
    IPS_SEMI_INNER_RSUB) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `x:A->complex`; `y:A->complex`]
    IPS_SEMI_INNER_SYM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[RE_SUB; RE_CNJ] THEN REAL_ARITH_TAC);;

let IPS_SEMI_NORM_TRIANGLE = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) x y.
     ips_semi_space s ip /\ x IN s /\ y IN s
     ==> ips_norm ip (\a. x a + y a) <= ips_norm ip x + ips_norm ip y`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
  REWRITE_TAC[ARITH_EQ] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `x:A->complex`; `y:A->complex`]
    IPS_SEMI_NORM_ADD_POW2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`; `x:A->complex`]
    IPS_SEMI_NORM_POS_LE) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`; `y:A->complex`]
    IPS_SEMI_NORM_POS_LE) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `x:A->complex`; `y:A->complex`]
    IPS_SEMI_CAUCHY_SCHWARZ) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `(ip:(A->complex)->(A->complex)->complex) x y`
    COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[REAL_ARITH
   `((a:real) + b) pow 2 = a pow 2 + b pow 2 + &2 * (a * b)`] THEN
  REAL_ARITH_TAC);;

let IPS_SEMI_NORM_SUB_SYM = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) x y.
     ips_semi_space s ip /\ x IN s /\ y IN s
     ==> ips_norm ip (\a. x a - y a) = ips_norm ip (\a. y a - x a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\a:A. (x:A->complex) a - y a) IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_SUB THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `--Cx(&1)`; `\a:A. (x:A->complex) a - y a`] IPS_SEMI_NORM_MUL)) THEN
  ASM_REWRITE_TAC[NORM_NEG; COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_MUL_LID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let IPS_SEMI_NORM_SUB_TRIANGLE = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) x y z.
     ips_semi_space s ip /\ x IN s /\ y IN s /\ z IN s
     ==> ips_norm ip (\a. x a - z a) <=
         ips_norm ip (\a. x a - y a) + ips_norm ip (\a. y a - z a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\a:A. (x:A->complex) a - y a) IN s /\
                (\a:A. (y:A->complex) a - z a) IN s`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC IPS_SEMI_SUB THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `\a:A. (x:A->complex) a - y a`; `\a:A. (y:A->complex) a - z a`]
    IPS_SEMI_NORM_TRIANGLE)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `(a:real) = b ==> a <= c ==> b <= c`) THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Finite linear combinations: they stay in the space, and the form of a     *)
(* vector with a combination is the combination of the forms. The general    *)
(* versions are for families indexed by any type; in the others the family   *)
(* is a finite set b of vectors indexed by itself.                           *)
(* ------------------------------------------------------------------------- *)

let IPS_SEMI_VSUM_GEN = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (k:B->bool) (c:B->complex) (h:B->A->complex).
     ips_semi_space s ip /\ FINITE k /\ (!i. i IN k ==> h i IN s)
     ==> (\a. vsum k (\i. c i * h i a)) IN s`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `ips_semi_space (s:(A->complex)->bool) ip` THEN
  ASM_REWRITE_TAC[IMP_CONJ] THEN
  (* induction on the finite index set *)
  SPEC_TAC(`k:B->bool`,`k:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[VSUM_CLAUSES; NOT_IN_EMPTY; COMPLEX_VEC_0] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_ZERO THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:B`; `k:B->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[VSUM_CLAUSES] THEN
  MATCH_MP_TAC IPS_SEMI_ADD THEN
  EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_CMUL THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let IPS_SEMI_INNER_VSUM_GEN = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (k:B->bool) (c:B->complex) (h:B->A->complex) x.
     ips_semi_space s ip /\ FINITE k /\ (!i. i IN k ==> h i IN s) /\ x IN s
     ==> ip x (\a. vsum k (\i. c i * h i a)) = vsum k (\i. c i * ip x (h i))`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `ips_semi_space (s:(A->complex)->bool) ip` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(x:A->complex) IN s` THEN ASM_REWRITE_TAC[IMP_CONJ] THEN
  (* induction on the finite index set *)
  SPEC_TAC(`k:B->bool`,`k:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[VSUM_CLAUSES; NOT_IN_EMPTY; COMPLEX_VEC_0] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`; `x:A->complex`]
      IPS_SEMI_INNER_ZERO) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:B`; `k:B->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[VSUM_CLAUSES] THEN
  SUBGOAL_THEN
   `(\a:A. (c:B->complex) j * (h:B->A->complex) j a) IN s /\
    (\a:A. vsum k (\i:B. c i * (h:B->A->complex) i a)) IN s`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IPS_SEMI_CMUL THEN
      EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
      ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC IPS_SEMI_VSUM_GEN THEN
      EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `x:A->complex`; `\a:A. (c:B->complex) j * (h:B->A->complex) j a`;
    `\a:A. vsum k (\i:B. c i * (h:B->A->complex) i a)`]
    IPS_SEMI_INNER_RADD)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `(c:B->complex) j`; `x:A->complex`;
                 `(h:B->A->complex) j`]
    IPS_SEMI_INNER_RMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let IPS_SEMI_VSUM = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (b:(A->complex)->bool) (c:(A->complex)->complex).
     ips_semi_space s ip /\ FINITE b /\ b SUBSET s
     ==> (\a. vsum b (\e. c e * e a)) IN s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `b:(A->complex)->bool`; `c:(A->complex)->complex`;
                 `\e:A->complex. e`]
    IPS_SEMI_VSUM_GEN) THEN
  ASM_REWRITE_TAC[GSYM SUBSET]);;

let IPS_SEMI_INNER_VSUM = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (b:(A->complex)->bool) (c:(A->complex)->complex) x.
     ips_semi_space s ip /\ FINITE b /\ b SUBSET s /\ x IN s
     ==> ip x (\a. vsum b (\e. c e * e a)) = vsum b (\e. c e * ip x e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `b:(A->complex)->bool`; `c:(A->complex)->complex`;
                 `\e:A->complex. e`; `x:A->complex`]
    IPS_SEMI_INNER_VSUM_GEN) THEN
  ASM_REWRITE_TAC[GSYM SUBSET]);;

let IPS_SEMI_INNER_LVSUM = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (b:(A->complex)->bool) (c:(A->complex)->complex) x.
     ips_semi_space s ip /\ FINITE b /\ b SUBSET s /\ x IN s
     ==> ip (\a. vsum b (\e. c e * e a)) x =
         vsum b (\e. cnj(c e) * ip e x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\a:A. vsum b (\e:A->complex. c e * e a)) IN s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_VSUM THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`; `x:A->complex`;
                 `\a:A. vsum b (\e:A->complex. c e * e a)`]
    IPS_SEMI_INNER_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `b:(A->complex)->bool`; `c:(A->complex)->complex`;
                 `x:A->complex`]
    IPS_SEMI_INNER_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[CNJ_VSUM] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN REWRITE_TAC[CNJ_MUL] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC IPS_SEMI_INNER_SYM THEN
  EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[] THEN
  ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Spans: ips_span v is the set of the finite combinations of members of v.  *)
(* ------------------------------------------------------------------------- *)

let IPS_SEMI_SPAN_SUBSET = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (v:(A->complex)->bool).
     ips_semi_space s ip /\ v SUBSET s ==> ips_span v SUBSET s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; ips_span; IN_ELIM_THM] THEN
  X_GEN_TAC `f:A->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `c:num->complex`
    (X_CHOOSE_THEN `h:num->A->complex`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MATCH_MP_TAC IPS_SEMI_VSUM_GEN THEN
  EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; ETA_AX] THEN ASM SET_TAC[]);;

(* Monotonicity of the span.                                                 *)

let IPS_SPAN_MONO = prove
 (`!(u:(A->complex)->bool) (v:(A->complex)->bool).
     u SUBSET v ==> ips_span u SUBSET ips_span v`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SUBSET; ips_span; IN_ELIM_THM] THEN GEN_TAC THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

let IPS_SPAN_VSUM = prove
 (`!(b:(A->complex)->bool) (c:(A->complex)->complex).
     FINITE b ==> (\a. vsum b (\e. c e * e a)) IN ips_span b`,
  (* enumerate b without repetition as f 1, ..., f (CARD b) *)
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [FINITE_INDEX_NUMSEG] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->A->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  REWRITE_TAC[ips_span; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`CARD(b:(A->complex)->bool)`;
    `\i:num. (c:(A->complex)->complex) (f i)`; `f:num->A->complex`] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `a:A` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `vsum (IMAGE (f:num->A->complex) (1..CARD(b:(A->complex)->bool)))
         (\e. c e * e (a:A)) =
    vsum (1..CARD b) (\i. c (f i) * f i a)`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`f:num->A->complex`;
      `\e:A->complex. (c:(A->complex)->complex) e * e (a:A)`;
      `1..CARD(b:(A->complex)->bool)`] VSUM_IMAGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[FINITE_NUMSEG]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF];
    ASM_REWRITE_TAC[]]);;

let IPS_SPAN_FINITE_SUBSET = prove
 (`!(v:(A->complex)->bool) y.
     y IN ips_span v <=>
     ?f. FINITE f /\ f SUBSET v /\ y IN ips_span f`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[ips_span; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `c:num->complex`
      (X_CHOOSE_THEN `h:num->A->complex` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `IMAGE (h:num->A->complex) (1..p)` THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `c:num->complex`; `h:num->A->complex`] THEN
    SIMP_TAC[FUN_IN_IMAGE];
    DISCH_THEN(X_CHOOSE_THEN `f:(A->complex)->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`f:(A->complex)->bool`; `v:(A->complex)->bool`]
      IPS_SPAN_MONO) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Closures.                                                                 *)
(* ------------------------------------------------------------------------- *)

let IPS_CLOSURE_SUBSET = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (v:(A->complex)->bool).
     ips_semi_space s ip /\ v SUBSET s
     ==> v SUBSET ips_closure s ip v /\ ips_closure s ip v SUBSET s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ips_closure; SUBSET; IN_ELIM_THM] THENL
   [X_GEN_TAC `x:A->complex` THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN EXISTS_TAC `x:A->complex` THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_REFL] THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`]
      IPS_SEMI_NORM_ZERO) THEN
    ASM_SIMP_TAC[];
    SIMP_TAC[]]);;

let IPS_CLOSURE_NORM_SUB_EQ_0 = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (v:(A->complex)->bool) x y.
     ips_semi_space s ip /\ v SUBSET s /\ y IN ips_closure s ip v /\
     x IN s /\ ips_norm ip (\a. x a - y a) = &0
     ==> x IN ips_closure s ip v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_closure; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:A->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `x:A->complex`; `y:A->complex`; `z:A->complex`]
    IPS_SEMI_NORM_SUB_TRIANGLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Orthogonal complements: a vector orthogonal to a set is orthogonal to its *)
(* span and to its closure.                                                  *)
(* ------------------------------------------------------------------------- *)

let IPS_SEMI_ORTHOGONAL_SPAN = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (v:(A->complex)->bool).
     ips_semi_space s ip /\ v SUBSET s
     ==> ips_orthogonal s ip (ips_span v) = ips_orthogonal s ip v`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; ips_orthogonal; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A->complex` THEN
  ASM_CASES_TAC `(x:A->complex) IN s` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `y:A->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC IPS_SPAN_INC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ips_span; IN_ELIM_THM] THEN X_GEN_TAC `y:A->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `c:num->complex`
    (X_CHOOSE_THEN `h:num->A->complex`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  SUBGOAL_THEN `!i. i IN 1..p ==> (h:num->A->complex) i IN s`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\a:A. vsum (1..p) (\i. c i * (h:num->A->complex) i a)) IN s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_VSUM_GEN THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`; `x:A->complex`;
                 `\a:A. vsum (1..p) (\i. c i * (h:num->A->complex) i a)`]
    IPS_SEMI_INNER_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `1..p`; `c:num->complex`; `h:num->A->complex`;
                 `x:A->complex`]
    IPS_SEMI_INNER_VSUM_GEN) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `vsum (1..p) (\i. c i * ip (x:A->complex) ((h:num->A->complex) i)) =
    Cx(&0)`
   (fun th -> REWRITE_TAC[th; CNJ_CX]) THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `(h:num->A->complex) i`; `x:A->complex`]
    IPS_SEMI_INNER_SYM) THEN
  ASM_SIMP_TAC[CNJ_CX]);;

let IPS_SEMI_ORTHOGONAL_CLOSURE = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (v:(A->complex)->bool).
     ips_semi_space s ip /\ v SUBSET s
     ==> ips_orthogonal s ip (ips_closure s ip v) = ips_orthogonal s ip v`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; ips_orthogonal; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A->complex` THEN
  ASM_CASES_TAC `(x:A->complex) IN s` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `y:A->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `v:(A->complex)->bool`]
      IPS_CLOSURE_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  (* if ip y x were not zero, a member z of v near y would contradict the
     Cauchy-Schwarz inequality for y - z and x *)
  X_GEN_TAC `y:A->complex` THEN REWRITE_TAC[ips_closure; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "close")) THEN
  REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= n /\ ~(&0 < n) ==> n = &0`) THEN
  REWRITE_TAC[NORM_POS_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= ips_norm ip (x:A->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_NORM_POS_LE THEN
    EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `d = norm((ip:(A->complex)->(A->complex)->complex) y x) /
        (ips_norm ip x + &1)` THEN
  SUBGOAL_THEN
   `&0 < d /\
    d * (ips_norm ip (x:A->complex) + &1) =
    norm((ip:(A->complex)->(A->complex)->complex) y x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_DIV_RMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "close" (MP_TAC o SPEC `d:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(z:A->complex) IN s` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(\a:A. (y:A->complex) a - z a) IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_SUB THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `ip (z:A->complex) (x:A->complex) = Cx(&0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `y:A->complex`; `z:A->complex`; `x:A->complex`]
    IPS_SEMI_INNER_LSUB) THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_RZERO] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `\a:A. (y:A->complex) a - z a`; `x:A->complex`]
    IPS_SEMI_CAUCHY_SCHWARZ) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ips_norm ip (\a:A. (y:A->complex) a - z a)`; `d:real`;
                 `ips_norm ip (x:A->complex)`]
    REAL_LE_RMUL) THEN
  ASM_REAL_ARITH_TAC);;

let IPS_CLOSURE_SPAN_ORTHOGONAL = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (v:(A->complex)->bool) x w.
     ips_semi_space s ip /\ v SUBSET s /\
     x IN ips_closure s ip (ips_span v) /\
     w IN s /\ (!e. e IN v ==> ip e w = Cx(&0))
     ==> ip x w = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ips_span (v:(A->complex)->bool) SUBSET s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_SPAN_SUBSET THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:A->complex) IN ips_orthogonal s ip (ips_closure s ip (ips_span v))`
  MP_TAC THENL
   [ASM_SIMP_TAC[IPS_SEMI_ORTHOGONAL_CLOSURE; IPS_SEMI_ORTHOGONAL_SPAN] THEN
    ASM_REWRITE_TAC[ips_orthogonal; IN_ELIM_THM];
    REWRITE_TAC[ips_orthogonal; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A->complex` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Orthonormal sets: the coefficients and the norm of a finite combination.  *)
(* ------------------------------------------------------------------------- *)

(* A subset of an orthonormal set is orthonormal.                            *)

let IPS_ORTHONORMAL_SUBSET = prove
 (`!(ip:(A->complex)->(A->complex)->complex) b t.
     ips_orthonormal ip b /\ t SUBSET b ==> ips_orthonormal ip t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_orthonormal; SUBSET] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let IPS_ORTHONORMAL_NORM = prove
 (`!(ip:(A->complex)->(A->complex)->complex) b e.
     ips_orthonormal ip b /\ e IN b ==> ips_norm ip e = &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_orthonormal; ips_norm] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPECL [`e:A->complex`; `e:A->complex`]) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RE_CX; SQRT_1]);;

let IPS_ORTHONORMAL_INNER_VSUM = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (b:(A->complex)->bool) (t:(A->complex)->bool)
    (c:(A->complex)->complex) e.
     ips_semi_space s ip /\ b SUBSET s /\ ips_orthonormal ip b /\
     FINITE t /\ t SUBSET b /\ e IN b
     ==> ip e (\a. vsum t (\e'. c e' * e' a)) =
         if e IN t then c e else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `t:(A->complex)->bool`; `c:(A->complex)->complex`;
                 `e:A->complex`]
    IPS_SEMI_INNER_VSUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM VSUM_DELTA] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e':A->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`e:A->complex`; `e':A->complex`] o
    GEN_REWRITE_RULE I [ips_orthonormal]) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `e':A->complex = e` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0]);;

let IPS_ORTHONORMAL_VSUM_NORM = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (b:(A->complex)->bool) (c:(A->complex)->complex).
     ips_semi_space s ip /\ b SUBSET s /\ FINITE b /\ ips_orthonormal ip b
     ==> ips_norm ip (\a. vsum b (\e. c e * e a)) pow 2 =
         sum b (\e. norm(c e) pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\a:A. vsum b (\e:A->complex. c e * e a)) IN s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_VSUM THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `\a:A. vsum b (\e:A->complex. c e * e a)`]
    IPS_SEMI_NORM_POW_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `b:(A->complex)->bool`; `c:(A->complex)->complex`;
                 `\a:A. vsum b (\e:A->complex. c e * e a)`]
    IPS_SEMI_INNER_LVSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `vsum b (\e:A->complex.
              cnj(c e) * ip e (\a:A. vsum b (\e:A->complex. c e * e a))) =
    vsum b (\e. Cx(norm(c e:complex) pow 2))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `b:(A->complex)->bool`; `b:(A->complex)->bool`;
                   `c:(A->complex)->complex`; `e:A->complex`]
      IPS_ORTHONORMAL_INNER_VSUM) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_CNJ; CX_POW];
    REWRITE_TAC[VSUM_CX; RE_CX]]);;

let IPS_SEMI_NORM_SUB_ORTHOGONAL_LE = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) x y.
     ips_semi_space s ip /\ x IN s /\ y IN s /\ ip y x = Cx(&0)
     ==> ips_norm ip x <= ips_norm ip (\a. x a - y a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\a:A. (x:A->complex) a - y a) IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_SUB THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
  REWRITE_TAC[ARITH_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_NORM_POS_LE THEN
    EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `x:A->complex`; `y:A->complex`]
    IPS_SEMI_NORM_SUB_POW2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `y:A->complex`; `x:A->complex`]
    IPS_SEMI_INNER_SYM) THEN
  ASM_REWRITE_TAC[CNJ_CX] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RE_CX] THEN
  MP_TAC(ISPEC `ips_norm ip (y:A->complex)` REAL_LE_POW_2) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The partial sums of the Fourier series of x with respect to a finite      *)
(* orthonormal set b: the distance from x (Pythagoras), Bessel's inequality  *)
(* for b, and the best approximation property: no member of the span of b    *)
(* is nearer to x than the partial sum.                                      *)
(* ------------------------------------------------------------------------- *)

let IPS_ORTHONORMAL_PARTIAL_SUM_NORM = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (b:(A->complex)->bool) x.
     ips_semi_space s ip /\ b SUBSET s /\ FINITE b /\ ips_orthonormal ip b /\
     x IN s
     ==> ips_norm ip (\a. x a - vsum b (\e. ip e x * e a)) pow 2 =
         ips_norm ip x pow 2 - sum b (\e. norm(ip e x) pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\a:A. vsum b (\e:A->complex. ip e (x:A->complex) * e a)) IN s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_VSUM THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `x:A->complex`;
    `\a:A. vsum b (\e:A->complex. ip e (x:A->complex) * e a)`]
    IPS_SEMI_NORM_SUB_POW2)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `b:(A->complex)->bool`;
                 `\e:A->complex.
                    (ip:(A->complex)->(A->complex)->complex) e x`]
    IPS_ORTHONORMAL_VSUM_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `b:(A->complex)->bool`;
                 `\e:A->complex.
                    (ip:(A->complex)->(A->complex)->complex) e x`;
                 `x:A->complex`]
    IPS_SEMI_INNER_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `vsum b (\e:A->complex. ip e (x:A->complex) * ip x e) =
    vsum b (\e. Cx(norm(ip e x:complex) pow 2))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `e:A->complex`; `x:A->complex`]
      IPS_SEMI_INNER_SYM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_CNJ; CX_POW];
    REWRITE_TAC[VSUM_CX; RE_CX] THEN REAL_ARITH_TAC]);;

let IPS_BESSEL_INEQUALITY_FINITE = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (b:(A->complex)->bool) x.
     ips_semi_space s ip /\ b SUBSET s /\ FINITE b /\ ips_orthonormal ip b /\
     x IN s
     ==> sum b (\e. norm(ip e x) pow 2) <= ips_norm ip x pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `b:(A->complex)->bool`; `x:A->complex`]
    IPS_ORTHONORMAL_PARTIAL_SUM_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC
   `ips_norm ip (\a:A. (x:A->complex) a - vsum b (\e. ip e x * e a))`
   REAL_LE_POW_2) THEN
  REAL_ARITH_TAC);;

let IPS_ORTHONORMAL_PARTIAL_SUM_NORM_LE = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (b:(A->complex)->bool) x y.
     ips_semi_space s ip /\ b SUBSET s /\ FINITE b /\ ips_orthonormal ip b /\
     x IN s /\ y IN ips_span b
     ==> ips_norm ip (\a. x a - vsum b (\e. ip e x * e a)) <=
         ips_norm ip (\a. x a - y a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\a:A. vsum b (\e:A->complex. ip e (x:A->complex) * e a)) IN s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_VSUM THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:A->complex) IN s` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `b:(A->complex)->bool`]
      IPS_SEMI_SPAN_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\a:A. (x:A->complex) a - vsum b (\e. ip e x * e a)) IN s /\
    (\a:A. (y:A->complex) a - vsum b (\e. ip e (x:A->complex) * e a)) IN s`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(BETA_RULE(ISPECL
       [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
        `x:A->complex`;
        `\a:A. vsum b (\e:A->complex. ip e (x:A->complex) * e a)`]
        IPS_SEMI_SUB)) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(BETA_RULE(ISPECL
       [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
        `y:A->complex`;
        `\a:A. vsum b (\e:A->complex. ip e (x:A->complex) * e a)`]
        IPS_SEMI_SUB)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* x minus its partial sum is orthogonal to b, hence to the span of b *)
  SUBGOAL_THEN
   `(\a:A. (x:A->complex) a - vsum b (\e. ip e x * e a)) IN
    ips_orthogonal s ip (ips_span b)`
  MP_TAC THENL
   [ASM_SIMP_TAC[IPS_SEMI_ORTHOGONAL_SPAN] THEN
    ASM_REWRITE_TAC[ips_orthogonal; IN_ELIM_THM] THEN
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
     [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `e:A->complex`; `x:A->complex`;
      `\a:A. vsum b (\e:A->complex. ip e (x:A->complex) * e a)`]
      IPS_SEMI_INNER_RSUB)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `b:(A->complex)->bool`; `b:(A->complex)->bool`;
                   `\e:A->complex.
                      (ip:(A->complex)->(A->complex)->complex) e x`;
                   `e:A->complex`]
      IPS_ORTHONORMAL_INNER_VSUM) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[ips_orthogonal; IN_ELIM_THM] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `y:A->complex` (CONJUNCT2 th)) THEN
    MP_TAC(SPEC `\a:A. vsum b (\e:A->complex. ip e (x:A->complex) * e a)`
     (CONJUNCT2 th))) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC IPS_SPAN_VSUM THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* Pythagoras: x - y is the difference of x minus the partial sum and of
     y minus the partial sum, which are orthogonal *)
  MP_TAC(BETA_RULE(ISPECL
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `\a:A. (x:A->complex) a - vsum b (\e. ip e x * e a)`;
    `\a:A. (y:A->complex) a - vsum b (\e. ip e (x:A->complex) * e a)`]
    IPS_SEMI_NORM_SUB_ORTHOGONAL_LE)) THEN
  REWRITE_TAC[COMPLEX_RING `(x - p) - (y - p):complex = x - y`] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `y:A->complex`;
    `\a:A. vsum b (\e:A->complex. ip e (x:A->complex) * e a)`;
    `\a:A. (x:A->complex) a - vsum b (\e. ip e x * e a)`]
    IPS_SEMI_INNER_LSUB)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_SUB_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Bessel's inequality for an orthonormal set of any cardinality: the        *)
(* squares of the coefficients are summable (as an unordered sum), with sum  *)
(* at most the square of the norm, and only countably many coefficients are  *)
(* nonzero.                                                                  *)
(* ------------------------------------------------------------------------- *)

let IPS_BESSEL_INEQUALITY = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (b:(A->complex)->bool) x.
     ips_semi_space s ip /\ b SUBSET s /\ ips_orthonormal ip b /\ x IN s
     ==> family_summable b (\e. lift(norm(ip e x) pow 2)) /\
         drop(family_sum b (\e. lift(norm(ip e x) pow 2))) <=
         ips_norm ip x pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. FINITE t /\ t SUBSET b
        ==> drop(vsum t (\e:A->complex.
                           lift(norm(ip e (x:A->complex):complex) pow 2))) <=
            ips_norm ip x pow 2`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:(A->complex)->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[DROP_VSUM; o_DEF; LIFT_DROP] THEN
    MATCH_MP_TAC IPS_BESSEL_INEQUALITY_FINITE THEN
    EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC IPS_ORTHONORMAL_SUBSET THEN
    EXISTS_TAC `b:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`b:(A->complex)->bool`;
      `\e:A->complex. lift(norm(ip e (x:A->complex):complex) pow 2)`]
     FAMILY_SUMMABLE_POS) THEN
    REWRITE_TAC[LIFT_DROP; REAL_LE_POW_2] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `ips_norm ip (x:A->complex) pow 2` THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`b:(A->complex)->bool`;
      `\e:A->complex. lift(norm(ip e (x:A->complex):complex) pow 2)`]
     FAMILY_SUM_POS_SUP) THEN
    ASM_REWRITE_TAC[LIFT_DROP; REAL_LE_POW_2] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC REAL_SUP_LE THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      ONCE_REWRITE_TAC[SWAP_EXISTS_THM] THEN
      EXISTS_TAC `{}:(A->complex)->bool` THEN
      REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET] THEN MESON_TAC[];
      ASM_REWRITE_TAC[FORALL_IN_GSPEC]]]);;

let IPS_ORTHONORMAL_COEFFICIENTS_COUNTABLE = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (b:(A->complex)->bool) x.
     ips_semi_space s ip /\ b SUBSET s /\ ips_orthonormal ip b /\ x IN s
     ==> COUNTABLE {e | e IN b /\ ~(ip e x = Cx(&0))}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `b:(A->complex)->bool`; `x:A->complex`]
    IPS_BESSEL_INEQUALITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMMABLE_COUNTABLE_SUPPORT o
    CONJUNCT1) THEN
  REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ; REAL_POW_EQ_0; COMPLEX_NORM_ZERO;
              ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The closed span of an orthonormal set b: x belongs to it iff the partial  *)
(* sums of its Fourier series over the finite subsets of b tend to x; the    *)
(* limit is taken along the finite subsets, as for unordered sums.           *)
(* ------------------------------------------------------------------------- *)

let IPS_CLOSURE_ORTHONORMAL_SPAN_PARTIAL_SUMS = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (b:(A->complex)->bool) x.
     ips_semi_space s ip /\ b SUBSET s /\ ips_orthonormal ip b /\ x IN s
     ==> (x IN ips_closure s ip (ips_span b) <=>
          !d. &0 < d
              ==> ?t. FINITE t /\ t SUBSET b /\
                      !u. FINITE u /\ t SUBSET u /\ u SUBSET b
                          ==> ips_norm ip
                               (\a. x a - vsum u (\e. ip e x * e a)) < d)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ips_closure; IN_ELIM_THM] THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `d:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:real`) THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:A->complex` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IPS_SPAN_FINITE_SUBSET]) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:(A->complex)->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:(A->complex)->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `ips_norm ip (\a:A. (x:A->complex) a - y a)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IPS_ORTHONORMAL_PARTIAL_SUM_NORM_LE THEN
    EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM SET_TAC[];
      MATCH_MP_TAC IPS_ORTHONORMAL_SUBSET THEN
      EXISTS_TAC `b:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`t:(A->complex)->bool`; `u:(A->complex)->bool`]
        IPS_SPAN_MONO) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `t:(A->complex)->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\a:A. vsum t (\e:A->complex. ip e (x:A->complex) * e a)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`t:(A->complex)->bool`; `b:(A->complex)->bool`]
        IPS_SPAN_MONO) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(SET_RULE
       `(y:A->complex) IN u ==> u SUBSET v ==> y IN v`) THEN
      MATCH_MP_TAC IPS_SPAN_VSUM THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[SUBSET_REFL]]]);;

(* ------------------------------------------------------------------------- *)
(* Parseval's identity characterizes the closed span of an orthonormal set.  *)
(* ------------------------------------------------------------------------- *)

let IPS_PARSEVAL = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (b:(A->complex)->bool) x.
     ips_semi_space s ip /\ b SUBSET s /\ ips_orthonormal ip b /\ x IN s
     ==> (x IN ips_closure s ip (ips_span b) <=>
          drop(family_sum b (\e. lift(norm(ip e x) pow 2))) =
          ips_norm ip x pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `b:(A->complex)->bool`; `x:A->complex`]
    IPS_BESSEL_INEQUALITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o REWRITE_RULE[GSYM FAMILY_SUMS_FAMILY_SUM]) ASSUME_TAC) THEN
  ABBREV_TAC
   `l = family_sum b
         (\e:A->complex. lift(norm(ip e (x:A->complex):complex) pow 2))` THEN
  (* the partial sums over the finite subsets u of b *)
  SUBGOAL_THEN
   `!u. FINITE u /\ u SUBSET b
        ==> &0 <= ips_norm ip
                   (\a:A. (x:A->complex) a - vsum u (\e. ip e x * e a)) /\
            ips_norm ip (\a. x a - vsum u (\e. ip e x * e a)) pow 2 =
            ips_norm ip x pow 2 - sum u (\e. norm(ip e x:complex) pow 2) /\
            sum u (\e. norm(ip e x:complex) pow 2) <= drop l`
  (LABEL_TAC "fin") THENL
   [X_GEN_TAC `u:(A->complex)->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(u:(A->complex)->bool) SUBSET s /\ ips_orthonormal ip u`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM SET_TAC[];
        MATCH_MP_TAC IPS_ORTHONORMAL_SUBSET THEN
        EXISTS_TAC `b:(A->complex)->bool` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IPS_SEMI_NORM_POS_LE THEN
      EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(BETA_RULE(ISPECL
       [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
        `x:A->complex`;
        `\a:A. vsum u (\e:A->complex. ip e (x:A->complex) * e a)`]
        IPS_SEMI_SUB)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC IPS_SEMI_VSUM THEN
      EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IPS_ORTHONORMAL_PARTIAL_SUM_NORM THEN
      EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`b:(A->complex)->bool`;
        `\e:A->complex. lift(norm(ip e (x:A->complex):complex) pow 2)`;
        `l:real^1`; `u:(A->complex)->bool`]
       FAMILY_SUMS_DROP_PARTIAL_LE) THEN
      ASM_REWRITE_TAC[REWRITE_RULE[o_DEF] (GSYM LIFT_SUM); LIFT_DROP;
                      REAL_LE_POW_2]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `b:(A->complex)->bool`; `x:A->complex`]
    IPS_CLOSURE_ORTHONORMAL_SPAN_PARTIAL_SUMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN EQ_TAC THENL
   [(* if the partial sums tend to x, the sum is not less than the norm *)
    DISCH_THEN(LABEL_TAC "conv") THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b /\ ~(a < b) ==> a = b`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "conv" (MP_TAC o SPEC
     `sqrt(ips_norm ip (x:A->complex) pow 2 - drop l)`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:(A->complex)->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:(A->complex)->bool`) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_TAC THEN
    REMOVE_THEN "fin" (MP_TAC o SPEC `t:(A->complex)->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`2`;
      `ips_norm ip (\a:A. (x:A->complex) a - vsum t (\e. ip e x * e a))`;
      `sqrt(ips_norm ip (x:A->complex) pow 2 - drop l)`]
     REAL_POW_LT2) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    MP_TAC(ISPEC `ips_norm ip (x:A->complex) pow 2 - drop l` SQRT_POW_2) THEN
    ASM_REAL_ARITH_TAC;
    (* if the sum is the norm, the partial sums tend to x *)
    DISCH_TAC THEN X_GEN_TAC `d:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(d:real) pow 2` o
      GEN_REWRITE_RULE I [family_sums]) THEN
    ASM_SIMP_TAC[REAL_POW_LT] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:(A->complex)->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:(A->complex)->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_POW_LT2_REV THEN EXISTS_TAC `2` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    REMOVE_THEN "fin" (MP_TAC o SPEC `u:(A->complex)->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:(A->complex)->bool`) THEN
    ASM_REWRITE_TAC[REWRITE_RULE[o_DEF] (GSYM LIFT_SUM); DIST_REAL;
                    GSYM drop; LIFT_DROP] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The polarized form: on the closed span the form is the unordered sum of   *)
(* the products of the coefficients.                                         *)
(* ------------------------------------------------------------------------- *)

let IPS_PARSEVAL_INNER = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (b:(A->complex)->bool) x y.
     ips_semi_space s ip /\ b SUBSET s /\ ips_orthonormal ip b /\
     x IN ips_closure s ip (ips_span b) /\ y IN s
     ==> ((\e. ip x e * ip e y) family_sums ip x y) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A->complex) IN s` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [ips_closure]) THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `b:(A->complex)->bool`; `x:A->complex`]
    IPS_CLOSURE_ORTHONORMAL_SPAN_PARTIAL_SUMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "conv") THEN
  SUBGOAL_THEN `&0 <= ips_norm ip (y:A->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_NORM_POS_LE THEN
    EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[family_sums] THEN X_GEN_TAC `d:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < d / (ips_norm ip (y:A->complex) + &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "conv" (MP_TAC o SPEC
   `d / (ips_norm ip (y:A->complex) + &1)`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:(A->complex)->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:(A->complex)->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:(A->complex)->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(u:(A->complex)->bool) SUBSET s` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\a:A. vsum u (\e:A->complex. ip e (x:A->complex) * e a)) IN s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_VSUM THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the partial sum of the series is the form of the partial sum of x *)
  SUBGOAL_THEN
   `vsum u (\e:A->complex. ip (x:A->complex) e * ip e (y:A->complex)) =
    ip (\a:A. vsum u (\e:A->complex. ip e x * e a)) y`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `u:(A->complex)->bool`;
                   `\e:A->complex.
                      (ip:(A->complex)->(A->complex)->complex) e x`;
                   `y:A->complex`]
      IPS_SEMI_INNER_LVSUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC IPS_SEMI_INNER_SYM THEN
    EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  (* and its distance from ip x y is bounded by Cauchy-Schwarz *)
  REWRITE_TAC[dist] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `\a:A. vsum u (\e:A->complex. ip e (x:A->complex) * e a)`;
    `x:A->complex`; `y:A->complex`]
    IPS_SEMI_INNER_LSUB)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `(\a:A. vsum u (\e:A->complex. ip e (x:A->complex) * e a) - x a) IN s`
  ASSUME_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `\a:A. vsum u (\e:A->complex. ip e (x:A->complex) * e a)`;
      `x:A->complex`]
      IPS_SEMI_SUB)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `\a:A. vsum u (\e:A->complex. ip e (x:A->complex) * e a) - x a`;
    `y:A->complex`]
    IPS_SEMI_CAUCHY_SCHWARZ) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `\a:A. vsum u (\e:A->complex. ip e (x:A->complex) * e a)`;
    `x:A->complex`]
    IPS_SEMI_NORM_SUB_SYM)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`ips_norm ip (\a:A. (x:A->complex) a - vsum u (\e. ip e x * e a))`;
    `d / (ips_norm ip (y:A->complex) + &1)`;
    `ips_norm ip (y:A->complex)`]
    REAL_LE_RMUL) THEN
  MP_TAC(ISPECL [`d:real`; `ips_norm ip (y:A->complex) + &1`]
    REAL_DIV_RMUL) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Riesz-Fischer theorem: in a complete space every family c of          *)
(* coefficients on an orthonormal set b with summable squares is the family  *)
(* of the Fourier coefficients of a vector of the closed span of b. The      *)
(* vector is the limit of the partial sums over an increasing sequence of    *)
(* finite subsets of b that exhausts the sum of the squares; these partial   *)
(* sums are a Cauchy sequence by Pythagoras.                                 *)
(* ------------------------------------------------------------------------- *)

let IPS_RIESZ_FISCHER = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (b:(A->complex)->bool) (c:(A->complex)->complex).
     ips_semi_space s ip /\ ips_complete s ip /\ b SUBSET s /\
     ips_orthonormal ip b /\
     family_summable b (\e. lift(norm(c e) pow 2))
     ==> ?y. y IN ips_closure s ip (ips_span b) /\
             !e. e IN b ==> ip e y = c e`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP FAMILY_SUMMABLE_EXHAUSTION) THEN
  REWRITE_TAC[REWRITE_RULE[o_DEF] (GSYM LIFT_SUM); NORM_LIFT] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->(A->complex)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "mono") (LABEL_TAC "tail")))) THEN
  (* the partial sums over the sets u n are in the space *)
  SUBGOAL_THEN
   `!n. (u:num->(A->complex)->bool) n SUBSET s /\
        ips_orthonormal ip (u n) /\
        (\a:A. vsum (u n) (\e:A->complex. c e * e a)) IN s`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ q /\ (p ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `b:(A->complex)->bool` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IPS_ORTHONORMAL_SUBSET THEN
      EXISTS_TAC `b:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC IPS_SEMI_VSUM THEN
      EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the difference of two partial sums is small in norm *)
  SUBGOAL_THEN
   `!m n. m <= n
          ==> ips_norm ip
               (\a:A. vsum (u n) (\e:A->complex. c e * e a) -
                      vsum (u m) (\e. c e * e a)) pow 2 < inv(&m + &1)`
  (LABEL_TAC "cauchy") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\a:A. vsum (u (n:num)) (\e:A->complex. c e * e a) -
             vsum (u (m:num)) (\e. c e * e a)) =
      (\a. vsum (u n DIFF u m) (\e. c e * e a))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `a:A` THEN REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_DIFF THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `(u:num->(A->complex)->bool) n DIFF u m`;
                   `c:(A->complex)->complex`]
      IPS_ORTHONORMAL_VSUM_NORM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_DIFF] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(SET_RULE
         `(p:(A->complex)->bool) SUBSET q ==> p DIFF r SUBSET q`) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC IPS_ORTHONORMAL_SUBSET THEN
        EXISTS_TAC `(u:num->(A->complex)->bool) n` THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `abs y < e ==> y < e`) THEN
    USE_THEN "tail" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_DIFF] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `(p:(A->complex)->bool) SUBSET q ==> p DIFF r SUBSET q`) THEN
      ASM_REWRITE_TAC[];
      SET_TAC[]];
    ALL_TAC] THEN
  (* so they are a Cauchy sequence, and they converge *)
  FIRST_ASSUM(MP_TAC o SPEC
   `\(n:num) (a:A). vsum (u n) (\e:A->complex. c e * e a)` o
   GEN_REWRITE_RULE I [ips_complete]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `d:real` THEN DISCH_TAC THEN
    MP_TAC(SPEC `(d:real) pow 2` REAL_ARCH_INV) THEN
    ASM_SIMP_TAC[REAL_POW_LT] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `k:num` THEN
    SUBGOAL_THEN
     `!m n. (k:num) <= m /\ m <= n
            ==> ips_norm ip
                 (\a:A. vsum (u n) (\e:A->complex. c e * e a) -
                        vsum (u m) (\e. c e * e a)) < d`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC REAL_POW_LT2_REV THEN EXISTS_TAC `2` THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      REMOVE_THEN "cauchy" (MP_TAC o SPECL [`m:num`; `n:num`]) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `inv(&m + &1) <= inv(&k)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_INV2 THEN
        REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN
        MAP_EVERY UNDISCH_TAC [`~(k = 0)`; `k <= m:num`] THEN ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN STRIP_TAC THEN
    DISJ_CASES_TAC(SPECL [`m:num`; `n:num`] LE_CASES) THENL
     [MP_TAC(BETA_RULE(ISPECL
       [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
        `\a:A. vsum (u (m:num)) (\e:A->complex. c e * e a)`;
        `\a:A. vsum (u (n:num)) (\e:A->complex. c e * e a)`]
        IPS_SEMI_NORM_SUB_SYM)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lim"))) THEN
  EXISTS_TAC `l:A->complex` THEN CONJ_TAC THENL
   [(* the limit is in the closed span *)
    ASM_REWRITE_TAC[ips_closure; IN_ELIM_THM] THEN
    X_GEN_TAC `d:real` THEN DISCH_TAC THEN
    REMOVE_THEN "lim" (MP_TAC o SPEC `d:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` (MP_TAC o SPEC `k:num`)) THEN
    REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
    EXISTS_TAC `\a:A. vsum (u (k:num)) (\e:A->complex. c e * e a)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`(u:num->(A->complex)->bool) k`;
                     `b:(A->complex)->bool`] IPS_SPAN_MONO) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(SET_RULE
       `(y:A->complex) IN p ==> p SUBSET q ==> y IN q`) THEN
      MATCH_MP_TAC IPS_SPAN_VSUM THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[] THEN
      MP_TAC(BETA_RULE(ISPECL
       [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
        `l:A->complex`;
        `\a:A. vsum (u (k:num)) (\e:A->complex. c e * e a)`]
        IPS_SEMI_NORM_SUB_SYM)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* its coefficients: far out in the sequence the coefficient of the
     partial sum is near c e, and near the coefficient of the limit *)
  X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(e:A->complex) IN s` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= n /\ ~(&0 < n) ==> n = &0`) THEN
  REWRITE_TAC[NORM_POS_LE] THEN DISCH_TAC THEN
  ABBREV_TAC
   `d = norm(ip (e:A->complex) (l:A->complex) - c e:complex) / &2` THEN
  SUBGOAL_THEN `&0 < d` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "lim" (MP_TAC o SPEC `d:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `k2:num`) THEN
  MP_TAC(SPEC `(d:real) pow 2` REAL_ARCH_INV) THEN
  ASM_SIMP_TAC[REAL_POW_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `k1:num` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `n = k1 + k2:num` THEN
  SUBGOAL_THEN `(k1:num) <= n /\ (k2:num) <= n` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `norm(ip (e:A->complex)
            (\a:A. vsum (u (n:num)) (\e:A->complex. c e * e a)) -
         ip e (l:A->complex):complex) < d`
  ASSUME_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `e:A->complex`;
      `\a:A. vsum (u (n:num)) (\e:A->complex. c e * e a)`;
      `l:A->complex`]
      IPS_SEMI_INNER_RSUB)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `e:A->complex`;
      `\a:A. vsum (u (n:num)) (\e:A->complex. c e * e a) - l a`]
      IPS_SEMI_CAUCHY_SCHWARZ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(BETA_RULE(ISPECL
       [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
        `\a:A. vsum (u (n:num)) (\e:A->complex. c e * e a)`;
        `l:A->complex`]
        IPS_SEMI_SUB)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ip:(A->complex)->(A->complex)->complex`;
                   `b:(A->complex)->bool`; `e:A->complex`]
      IPS_ORTHONORMAL_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm((c:(A->complex)->complex) e -
         ip e (\a:A. vsum (u (n:num)) (\e:A->complex. c e * e a))) < d`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `b:(A->complex)->bool`;
                   `(u:num->(A->complex)->bool) n`;
                   `c:(A->complex)->complex`; `e:A->complex`]
      IPS_ORTHONORMAL_INNER_VSUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_0];
      REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
      MATCH_MP_TAC REAL_POW_LT2_REV THEN EXISTS_TAC `2` THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      REMOVE_THEN "tail" (MP_TAC o SPECL [`n:num`; `{e:A->complex}`]) THEN
      ASM_REWRITE_TAC[SUM_SING; FINITE_SING; SING_SUBSET; SET_RULE
       `DISJOINT (p:(A->complex)->bool) {a} <=> ~(a IN p)`] THEN
      SUBGOAL_THEN `inv(&n + &1) <= inv(&k1)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_INV2 THEN
        REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN
        MAP_EVERY UNDISCH_TAC [`~(k1 = 0)`; `k1 <= n:num`] THEN ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(c:(A->complex)->complex) e`;
    `ip (e:A->complex)
        (\a:A. vsum (u (n:num)) (\e:A->complex. c e * e a)):complex`;
    `ip (e:A->complex) (l:A->complex):complex`]
   (NORM_ARITH
     `!x y z:complex. norm(z - x) <= norm(x - y) + norm(y - z)`)) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Hence, in a complete space, the projection on the closed span of an       *)
(* orthonormal set, and the closed span as a double orthogonal complement.   *)
(* ------------------------------------------------------------------------- *)

let IPS_PROJECTION_ORTHONORMAL_SPAN = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (b:(A->complex)->bool) x.
     ips_semi_space s ip /\ ips_complete s ip /\ b SUBSET s /\
     ips_orthonormal ip b /\ x IN s
     ==> ?g. g IN ips_closure s ip (ips_span b) /\
             !e. e IN b ==> ip e (\a. x a - g a) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `b:(A->complex)->bool`;
                 `\e:A->complex.
                    (ip:(A->complex)->(A->complex)->complex) e x`]
    IPS_RIESZ_FISCHER) THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `b:(A->complex)->bool`; `x:A->complex`]
    IPS_BESSEL_INEQUALITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:A->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `e:A->complex`; `x:A->complex`; `y:A->complex`]
    IPS_SEMI_INNER_RSUB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [ips_closure]) THEN
      SIMP_TAC[IN_ELIM_THM]];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[COMPLEX_SUB_REFL]]);;

let IPS_CLOSURE_ORTHONORMAL_SPAN_EQ = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (b:(A->complex)->bool) x.
     ips_semi_space s ip /\ ips_complete s ip /\ b SUBSET s /\
     ips_orthonormal ip b /\ x IN s
     ==> (x IN ips_closure s ip (ips_span b) <=>
          !w. w IN s /\ (!e. e IN b ==> ip e w = Cx(&0))
              ==> ip x w = Cx(&0))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `w:A->complex` THEN STRIP_TAC THEN
    MATCH_MP_TAC IPS_CLOSURE_SPAN_ORTHOGONAL THEN
    MAP_EVERY EXISTS_TAC
     [`s:(A->complex)->bool`; `b:(A->complex)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "hyp") THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `b:(A->complex)->bool`; `x:A->complex`]
    IPS_PROJECTION_ORTHONORMAL_SPAN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ips_span (b:(A->complex)->bool) SUBSET s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_SPAN_SUBSET THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:A->complex) IN s` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [ips_closure]) THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\a:A. (x:A->complex) a - p a) IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_SUB THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  (* x - p is orthogonal to x and to p, hence has norm zero *)
  MATCH_MP_TAC IPS_CLOSURE_NORM_SUB_EQ_0 THEN EXISTS_TAC `p:A->complex` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `\a:A. (x:A->complex) a - p a`]
    IPS_SEMI_NORM_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `x:A->complex`; `p:A->complex`;
                 `\a:A. (x:A->complex) a - p a`]
    IPS_SEMI_INNER_LSUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ip (x:A->complex) (\a:A. x a - p a) = Cx(&0) /\
    ip (p:A->complex) (\a:A. (x:A->complex) a - p a) = Cx(&0)`
   (fun th -> REWRITE_TAC[th; COMPLEX_SUB_REFL]) THEN
  CONJ_TAC THENL
   [USE_THEN "hyp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC IPS_CLOSURE_SPAN_ORTHOGONAL THEN
    MAP_EVERY EXISTS_TAC
     [`s:(A->complex)->bool`; `b:(A->complex)->bool`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Orthonormal bases. In a complete space an orthonormal set is a basis iff  *)
(* only vectors of norm zero are orthogonal to it, and every orthonormal     *)
(* set extends to a basis (Zorn's lemma: a maximal orthonormal set is a      *)
(* basis, since a vector of positive norm orthogonal to it could be scaled   *)
(* to norm one and added).                                                   *)
(* ------------------------------------------------------------------------- *)

let IPS_ORTHONORMAL_BASIS_EQ_MAXIMAL = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (b:(A->complex)->bool).
     ips_semi_space s ip /\ ips_complete s ip /\ b SUBSET s /\
     ips_orthonormal ip b
     ==> (ips_orthonormal_basis s ip b <=>
          !x. x IN s /\ (!e. e IN b ==> ip e x = Cx(&0))
              ==> ip x x = Cx(&0))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ips_orthonormal_basis] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `x:A->complex` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `b:(A->complex)->bool`; `x:A->complex`]
      IPS_CLOSURE_ORTHONORMAL_SPAN_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A->complex`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "hyp") THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[ips_closure] THEN SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `b:(A->complex)->bool`; `x:A->complex`]
    IPS_PROJECTION_ORTHONORMAL_SPAN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ips_span (b:(A->complex)->bool) SUBSET s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_SPAN_SUBSET THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:A->complex) IN s` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [ips_closure]) THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\a:A. (x:A->complex) a - p a) IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_SUB THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC IPS_CLOSURE_NORM_SUB_EQ_0 THEN EXISTS_TAC `p:A->complex` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `\a:A. (x:A->complex) a - p a`]
    IPS_SEMI_NORM_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "hyp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let IPS_ORTHONORMAL_BASIS_EXISTS = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (b0:(A->complex)->bool).
     ips_semi_space s ip /\ ips_complete s ip /\ b0 SUBSET s /\
     ips_orthonormal ip b0
     ==> ?b. b0 SUBSET b /\ ips_orthonormal_basis s ip b`,
  REPEAT STRIP_TAC THEN
  (* a maximal orthonormal subset b of s that contains b0 *)
  MP_TAC(ISPEC
   `\t:(A->complex)->bool.
        b0 SUBSET t /\ t SUBSET s /\ ips_orthonormal ip t`
   ZL_SUBSETS_UNIONS_NONEMPTY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `b0:(A->complex)->bool` THEN
      ASM_REWRITE_TAC[SUBSET_REFL];
      ALL_TAC] THEN
    X_GEN_TAC `c:((A->complex)->bool)->bool` THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM SET_TAC[];
      ASM SET_TAC[];
      REWRITE_TAC[ips_orthonormal; IN_UNIONS] THEN
      MAP_EVERY X_GEN_TAC [`e:A->complex`; `e':A->complex`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `?w:(A->complex)->bool. w IN c /\ e IN w /\ e' IN w`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ips_orthonormal ip (w:(A->complex)->bool)` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ips_orthonormal] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(A->complex)->bool`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "max"))) THEN
  EXISTS_TAC `b:(A->complex)->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`;
                 `b:(A->complex)->bool`]
    IPS_ORTHONORMAL_BASIS_EQ_MAXIMAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `x:A->complex` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:(A->complex)->bool`;
                 `ip:(A->complex)->(A->complex)->complex`; `x:A->complex`]
    IPS_SEMI_NORM_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_CASES_TAC `ips_norm ip (x:A->complex) = &0` THEN ASM_REWRITE_TAC[] THEN
  (* otherwise x scaled to norm one could be added to b *)
  ABBREV_TAC `u = \a:A. Cx(inv(ips_norm ip (x:A->complex))) * x a` THEN
  SUBGOAL_THEN `(u:A->complex) IN s` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN MATCH_MP_TAC IPS_SEMI_CMUL THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `ip (u:A->complex) u = Cx(&1)` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `Cx(inv(ips_norm ip (x:A->complex)))`;
                   `u:A->complex`; `x:A->complex`]
      IPS_SEMI_INNER_RMUL) THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`;
                   `Cx(inv(ips_norm ip (x:A->complex)))`;
                   `x:A->complex`; `x:A->complex`]
      IPS_SEMI_INNER_LMUL) THEN
    MP_TAC(ISPECL [`s:(A->complex)->bool`;
                   `ip:(A->complex)->(A->complex)->complex`; `x:A->complex`]
      IPS_SEMI_INNER_SELF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CNJ_CX; GSYM CX_MUL; CX_INJ] THEN
    UNDISCH_TAC `~(ips_norm ip (x:A->complex) = &0)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e:A->complex. e IN b ==> ip e u = Cx(&0) /\ ip u e = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(e:A->complex) IN s` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "u" THEN
      MP_TAC(ISPECL [`s:(A->complex)->bool`;
                     `ip:(A->complex)->(A->complex)->complex`;
                     `Cx(inv(ips_norm ip (x:A->complex)))`;
                     `e:A->complex`; `x:A->complex`]
        IPS_SEMI_INNER_RMUL) THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RZERO];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`s:(A->complex)->bool`;
                     `ip:(A->complex)->(A->complex)->complex`;
                     `e:A->complex`; `u:A->complex`]
        IPS_SEMI_INNER_SYM) THEN
      ASM_REWRITE_TAC[CNJ_CX]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((u:A->complex) IN b)` ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `u:A->complex`) THEN
    ASM_REWRITE_TAC[CX_INJ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "max" (MP_TAC o SPEC `(u:A->complex) INSERT b`) THEN
  ANTS_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM SET_TAC[];
    ASM SET_TAC[];
    REWRITE_TAC[ips_orthonormal; IN_INSERT] THEN
    FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [ips_orthonormal]) THEN
    MAP_EVERY X_GEN_TAC [`e:A->complex`; `e':A->complex`] THEN
    ASM_CASES_TAC `e:A->complex = u` THEN
    ASM_CASES_TAC `e':A->complex = u` THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* For an orthonormal basis: Parseval's identity and its polarized form.     *)
(* ------------------------------------------------------------------------- *)

let IPS_ORTHONORMAL_BASIS_PARSEVAL = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (b:(A->complex)->bool) x.
     ips_semi_space s ip /\ ips_orthonormal_basis s ip b /\ x IN s
     ==> ((\e. lift(norm(ip e x) pow 2)) family_sums
          lift(ips_norm ip x pow 2)) b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_orthonormal_basis] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:(A->complex)->bool`;
                `ip:(A->complex)->(A->complex)->complex`;
                `b:(A->complex)->bool`; `x:A->complex`]
    IPS_BESSEL_INEQUALITY) THEN
  MP_TAC(SPECL [`s:(A->complex)->bool`;
                `ip:(A->complex)->(A->complex)->complex`;
                `b:(A->complex)->bool`; `x:A->complex`]
    IPS_PARSEVAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[LIFT_DROP; FAMILY_SUMS_FAMILY_SUM] THEN SIMP_TAC[]);;

let IPS_ORTHONORMAL_BASIS_INNER = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (b:(A->complex)->bool) x y.
     ips_semi_space s ip /\ ips_orthonormal_basis s ip b /\ x IN s /\
     y IN s
     ==> ((\e. ip x e * ip e y) family_sums ip x y) b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_orthonormal_basis] THEN STRIP_TAC THEN
  MATCH_MP_TAC IPS_PARSEVAL_INNER THEN
  EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A linear operator maps differences to differences.                        *)
(* ------------------------------------------------------------------------- *)

let IPS_SEMI_LINEAR_SUB = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) t x y.
     ips_semi_space s ip /\ ips_linear s t /\ x IN s /\ y IN s
     ==> t (\a. x a - y a) = (\a. t x a - t y a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_linear] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\a:A. --Cx(&1) * (y:A->complex) a) IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SEMI_CMUL THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\a:A. (x:A->complex) a - y a) = (\a. x a + (\a. --Cx(&1) * y a) a)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The definite model of a semi-definite space (s,ip). The map q sends x to  *)
(* the function y |-> ip y x on s (extended by zero), so that q x = q y iff  *)
(* x - y has norm zero; on the image of q the form ipq is the form of        *)
(* representatives, and an operator t that preserves the vectors of norm     *)
(* zero induces the operator tq on the image. The lemmas CBDHSI_... are      *)
(* stated for any q and ipq with these defining equations.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_hs_inner_saved_interface;;
type_invention_error := cbd_hs_inner_saved_tie;;
