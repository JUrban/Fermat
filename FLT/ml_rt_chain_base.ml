(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE BASE OF THE CHAINS OF       *)
(* LEVELS. A normalized newform f0 of weight 2 and level M0, with a          *)
(* homomorphism e0 of the ring of its coefficients a_l(f0) (l prime outside  *)
(* a set sp, not dividing M0) into a discrete valuation ring ro of           *)
(* characteristic 0 with residue map pl : ro -> k, makes the module of the   *)
(* level M0, localized at the residues of ALL its eigenvalues, nonzero:      *)
(*                                                                           *)
(*   ML_T1_BASE_MODULAR   ia_modular_level ro M0 sp k pl th, for every       *)
(*                        system th : num+int -> k with th(T_l) =            *)
(*                        pl(e0(a_l(f0))) at the primes l outside sp not     *)
(*                        dividing M0; th(U_t) = 1 or -1 as a_t(f0) is 1 or  *)
(*                        -1 at the primes t that divide M0 exactly once;    *)
(*                        th(U_t) = 0 at the primes t with t^2 | M0; and     *)
(*                        th = 1 at the diamonds.                            *)
(*                                                                           *)
(* The set sp is arbitrary (it need not be finite): the values of the        *)
(* system at the operators U_t are rational, so the whole system lies in     *)
(* the ring of the a_l(f0), l outside sp. Statements of their own:           *)
(*                                                                           *)
(*   MLJB_COMPLEX_CLASS   over the complex numbers the cohomology of         *)
(*                        Gamma_0(M0) holds a nonzero parabolic class on     *)
(*                        which every T_l and U_l, l prime, is a_l(f0)       *)
(*   MLJB_SYSTEM_TRANSFER a system of eigenvalues (of the operators at the   *)
(*                        primes outside any set) with values in a field kf  *)
(*                        that occurs in the parabolic cohomology over one   *)
(*                        extension field of characteristic 0 occurs over    *)
(*                        every other                                        *)
(*   MLJB_NEWFORM_CLASS   the system of f0 at ALL the generators occurs in   *)
(*                        the parabolic cohomology of Gamma_0(M0) over every *)
(*                        field of characteristic 0 that receives the ring   *)
(*                        of the a_l(f0), l outside sp                       *)
(*   MLJB_PRIMITIVE_CLASS a nonzero class over a discrete valuation ring is  *)
(*                        a scalar times a class with nonzero reduction      *)
(*   MLJB_EIGEN_PULLBACK  eigenvectors come back along an injective change   *)
(*                        of coefficients                                    *)
(*                                                                           *)
(* HOW THE PROOFS GO.                                                        *)
(*  (1) ML_ES_DILATE_BASIS at L = M0 and the finite set of the primes        *)
(*      dividing M0: its class w 1 T is an eigenvector of T_l with the       *)
(*      value a_l(f0) for all primes l not dividing M0 and of U_l for the    *)
(*      primes l dividing M0, where a_l(f0) is 0, 1 or -1.                   *)
(*  (2) In the coordinates of a basis of the integral parabolic classes      *)
(*      the eigen equations of a class are a homogeneous linear system with  *)
(*      coefficients in kf (MLMU_PART_ROWS, for the primes outside any set); *)
(*      a nonzero solution over one extension field gives a row of the       *)
(*      echelon form over kf (MLMU_ECHELON), hence a nonzero solution over   *)
(*      any other field that receives kf.                                    *)
(*  (3) kf = the field of fractions of the ring of the a_l(f0), l outside    *)
(*      sp (MLMU_DESCENT_DATA; e0 is injective because that ring is          *)
(*      integral over the integers); the values at the U_t are 0, 1, -1 of   *)
(*      kf; (2) is applied at the set {l | l IN sp /\ ~(l divides M0)},      *)
(*      which takes the T_l outside sp and the U_t together.                 *)
(*  (4) Over a field of fractions Fr of ro: a nonzero multiple of the class  *)
(*      comes from a class zeta over ro (MLCRP_CLASS_DENOMINATOR); zeta is   *)
(*      p^n times a class y, p irreducible and n the least exponent in the   *)
(*      values of zeta, so that a value of y is a unit; y is an eigenvector  *)
(*      over ro with the eigenvalues in ro (eigen equations come back along  *)
(*      injective changes of coefficients), and its reduction along pl is a  *)
(*      nonzero eigenvector of every generator with the value th:            *)
(*      MLLIFT_NONZERO_LOCALIZED.                                            *)
(*                                                                           *)
(* The first section holds general lemmas. No new constant; the file assumes *)
(* nothing. It pins the numeral priorities after its needs lines and         *)
(* restores the interface of the parser at its end.                          *)
(* ========================================================================= *)

let ml_rt_chain_base_saved_tie = !type_invention_error;;

(* THE NEEDS LINES, each with a name that the text cites from it. In this    *)
(* order every file of the closure is read, in a fresh load, under the       *)
(* numeral priorities under which a fresh load of the line that brings it    *)
(* reads it; the lines marked "no file" name files that are loaded already   *)
(* and are cited; the line marked "order" is there for the order only.       *)
(* ml_aut_classcoeff.ml: MLCRP_CLASS_DENOMINATOR.                            *)
type_invention_error := false;;
needs "FLT/ml_aut_classcoeff.ml";;
(* ml_aut_lift.ml (no file): MLLIFT_NONZERO_LOCALIZED, MLLIFT_EIGEN_ASCENT,  *)
(* MLLIFT_COEFF_MAP_INJECTIVE and the other lemmas MLLIFT_ on the change of  *)
(* coefficients.                                                             *)
type_invention_error := false;;
needs "FLT/ml_aut_lift.ml";;
(* ml_p_refine_coh.ml (no file): MLRC_PARABOLIC_HOMS_IN_H1.                  *)
type_invention_error := false;;
needs "FLT/ml_p_refine_coh.ml";;
(* coheigenclass.ml (order): read here as a fresh load of the next line      *)
(* reads it. Priorities: real, num, int, complex.                            *)
type_invention_error := false;;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
needs "FLT/coheigenclass.ml";;
(* ml_aut_mult.ml: MLMU_PART_ROWS, MLMU_COORDINATES, MLMU_INT_BASIS,         *)
(* MLMU_DESCENT_DATA, MLMU_ECHELON, MLMU_SOLUTIONS_MONOMORPHIC_IMAGE, the    *)
(* term mlmu_rows and the helpers MLMU_ASM, MLMU_SPLIT_LAST, MLMU_HIDE,      *)
(* MLMU_SHOW, MLMU_POINTWISE, MLMU_TP_TAC. Priorities: real, num, complex,   *)
(* int.                                                                      *)
type_invention_error := false;;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
needs "FLT/ml_aut_mult.ml";;
(* ml_aut_esbasis.ml (no file): ML_ES_DILATE_BASIS.                          *)
type_invention_error := false;;
needs "FLT/ml_aut_esbasis.ml";;
(* ml_aut_point.ml (no file): MLPT_H1_EIGEN_POINTWISE, MLPT_H1_NONZERO,      *)
(* MLPT_H1_SMUL_APPLY, RING_MONOMORPHISM_INTEGRAL_OVER_INTEGERS.             *)
type_invention_error := false;;
needs "FLT/ml_aut_point.ml";;

let ml_rt_chain_base_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The complex numbers 0, 1 and -1 are different.                            *)
(* ------------------------------------------------------------------------- *)

let MLJB_CX_FACTS = prove
 (`~(--Cx(&1) = Cx(&1)) /\ ~(Cx(&0) = Cx(&1)) /\ ~(Cx(&0) = --Cx(&1))`,
  REWRITE_TAC[GSYM CX_NEG; CX_INJ] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Multiplication by an element c of a ring is an endomorphism of its        *)
(* additive group that commutes with the multiplication by any element a.    *)
(* ------------------------------------------------------------------------- *)

let MLJB_MUL_HOM = prove
 (`!(r:R ring) c a.
        c IN ring_carrier r /\ a IN ring_carrier r
        ==> group_homomorphism
             (ring_additive_group r,ring_additive_group r)
             (\v. ring_mul r c v) /\
            (!v. v IN ring_carrier r
                 ==> ring_mul r c (ring_mul r a v) =
                     ring_mul r a (ring_mul r c v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[RING_MUL; RING_ADD_LDISTRIB];
    X_GEN_TAC `v:R` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `r:R ring` RING_MUL_AC) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* In the classes of level (M,H) with values in a ring r, the multiplication *)
(* of a class by a scalar c is the change of coefficients along v |-> c v.   *)
(* ------------------------------------------------------------------------- *)

let MLJB_SMUL_COEFF_MAP = prove
 (`!M (H:int->bool) (r:R ring) c (x:int^2^2->R).
        SND(cohcarrier_h1 M H (ring_module r)) c x =
        cohcarrier_coeff_map M H (\v. ring_mul r c v) x`,
  REWRITE_TAC[MLLIFT_H1_OPS; cohcarrier_coeff_map; RING_MODULE_FST_SND;
              o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* Eigenvectors come back along an injective change of coefficients (the     *)
(* converse of MLLIFT_EIGEN_ASCENT): if rho is injective, rho(a v) = a'      *)
(* rho(v) and T_l (rho o x) = a' (rho o x), then T_l x = a x.                *)
(* ------------------------------------------------------------------------- *)

let MLJB_EIGEN_PULLBACK = prove
 (`!(r:R ring) (r':S ring) M (H:int->bool) l (mo:B group#(R->B->B))
    (mo':C group#(S->C->C)) rho a a' x.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r mo /\ module r' mo' /\
        group_homomorphism (FST mo,FST mo') rho /\
        (!u v. u IN group_carrier(FST mo) /\ v IN group_carrier(FST mo) /\
               rho u = rho v
               ==> u = v) /\
        a IN ring_carrier r /\
        (!v. v IN group_carrier(FST mo)
             ==> rho(SND mo a v) = SND mo' a' (rho v)) /\
        x IN group_carrier(FST(cohcarrier_h1 M H mo)) /\
        cohcarrier_hecke_t M H l mo' (cohcarrier_coeff_map M H rho x) =
        SND(cohcarrier_h1 M H mo') a' (cohcarrier_coeff_map M H rho x)
        ==> cohcarrier_hecke_t M H l mo x = SND(cohcarrier_h1 M H mo) a x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `M:num`; `H:int->bool`; `mo:B group#(R->B->B)`; `rho:B->C`;
    `cohcarrier_hecke_t M H l (mo:B group#(R->B->B)) x`;
    `SND(cohcarrier_h1 M H (mo:B group#(R->B->B))) a x`]
   MLLIFT_COEFF_MAP_INJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:R ring`; `M:num`; `H:int->bool`; `l:num`;
      `FST(mo:B group#(R->B->B))`; `SND(mo:B group#(R->B->B))`]
     COHCARRIER_HECKE_T_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[PAIR] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`r:R ring`; `M:num`; `H:int->bool`; `mo:B group#(R->B->B)`]
     MODULE_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`a:R`; `x:int^2^2->B`] o
      MATCH_MP MODULE_SMUL_GEN) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`r:R ring`; `r':S ring`; `M:num`; `H:int->bool`; `l:num`;
      `mo:B group#(R->B->B)`; `mo':C group#(S->C->C)`; `rho:B->C`;
      `x:int^2^2->B`] MLLIFT_COEFF_MAP_HECKE_T) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MLLIFT_COEFF_MAP_SMUL THEN EXISTS_TAC `r:R ring` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A scalar multiple of an eigenvector of T_l is an eigenvector with the     *)
(* same eigenvalue, and over an integral domain an eigenvector may be        *)
(* divided by a nonzero scalar.                                              *)
(* ------------------------------------------------------------------------- *)

let MLJB_EIGEN_SMUL = prove
 (`!(r:R ring) M (H:int->bool) l a c x.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        a IN ring_carrier r /\ c IN ring_carrier r /\
        x IN group_carrier(FST(cohcarrier_h1 M H (ring_module r))) /\
        cohcarrier_hecke_t M H l (ring_module r) x =
        SND(cohcarrier_h1 M H (ring_module r)) a x
        ==> cohcarrier_hecke_t M H l (ring_module r)
              (SND(cohcarrier_h1 M H (ring_module r)) c x) =
            SND(cohcarrier_h1 M H (ring_module r)) a
              (SND(cohcarrier_h1 M H (ring_module r)) c x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `c:R`; `a:R`] MLJB_MUL_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `r:R ring`; `M:num`; `H:int->bool`; `l:num`;
    `ring_module (r:R ring)`; `ring_module (r:R ring)`;
    `\v:R. ring_mul r c v`; `a:R`; `a:R`; `x:int^2^2->R`]
   MLLIFT_EIGEN_ASCENT) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                  RING_ADDITIVE_GROUP; GSYM MLJB_SMUL_COEFF_MAP]);;

let MLJB_EIGEN_SMUL_CANCEL = prove
 (`!(r:R ring) M (H:int->bool) l a c x.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        integral_domain r /\ a IN ring_carrier r /\
        c IN ring_carrier r /\ ~(c = ring_0 r) /\
        x IN group_carrier(FST(cohcarrier_h1 M H (ring_module r))) /\
        cohcarrier_hecke_t M H l (ring_module r)
          (SND(cohcarrier_h1 M H (ring_module r)) c x) =
        SND(cohcarrier_h1 M H (ring_module r)) a
          (SND(cohcarrier_h1 M H (ring_module r)) c x)
        ==> cohcarrier_hecke_t M H l (ring_module r) x =
            SND(cohcarrier_h1 M H (ring_module r)) a x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `c:R`; `a:R`] MLJB_MUL_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `r:R ring`; `M:num`; `H:int->bool`; `l:num`;
    `ring_module (r:R ring)`; `ring_module (r:R ring)`;
    `\v:R. ring_mul r c v`; `a:R`; `a:R`; `x:int^2^2->R`]
   MLJB_EIGEN_PULLBACK) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                  RING_ADDITIVE_GROUP; GSYM MLJB_SMUL_COEFF_MAP] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`u:R`; `v:R`] THEN STRIP_TAC THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`r:R ring`; `c:R`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A class over a discrete valuation ring that is not zero is a nonzero      *)
(* scalar times a class whose reduction to the residue field is not zero:    *)
(* divide by the least power of an irreducible element that occurs in the    *)
(* values of the class.                                                      *)
(* ------------------------------------------------------------------------- *)

let MLJB_PRIMITIVE_CLASS = prove
 (`!(ro:R ring) (k:K ring) (pl:R->K) M (H:int->bool) zeta.
        DVR ro /\ residue_map (ro,k) pl /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        zeta IN group_carrier(FST(cohcarrier_h1 M H (ring_module ro))) /\
        ~(zeta = group_id(FST(cohcarrier_h1 M H (ring_module ro))))
        ==> ?c y. c IN ring_carrier ro /\ ~(c = ring_0 ro) /\
                  y IN group_carrier
                        (FST(cohcarrier_h1 M H (ring_module ro))) /\
                  zeta = SND(cohcarrier_h1 M H (ring_module ro)) c y /\
                  ~(cohcarrier_coeff_map M H pl y =
                    group_id(FST(cohcarrier_h1 M H (ring_module k))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain (ro:R ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `p:R` o MATCH_MP DVR_EXISTS_IRREDUCIBLE) THEN
  SUBGOAL_THEN `(p:R) IN ring_carrier ro /\ ~(p = ring_0 ro)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_irreducible ro (p:R)` THEN
    SIMP_TAC[ring_irreducible];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm. gm IN cohcarrier_gamma_h M H
         ==> (zeta:int^2^2->R) gm IN ring_carrier ro`
  (LABEL_TAC "zv") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`ro:R ring`; `M:num`; `H:int->bool`; `ring_module (ro:R ring)`;
      `zeta:int^2^2->R`; `gm:int^2^2`] MLLIFT_H1_VALUES) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `M:num`; `H:int->bool`; `ring_module (ro:R ring)`;
    `zeta:int^2^2->R`] MLLIFT_H1_NONZERO_VALUE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                  RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm0:int^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC
   `\n. ?gm u. gm IN cohcarrier_gamma_h M H /\ ring_unit ro u /\
               (zeta:int^2^2->R) gm = ring_mul ro (ring_pow ro p n) u`
   num_WOP) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ro:R ring`; `p:R`; `(zeta:int^2^2->R) gm0`]
      DVR_IRREDUCIBLE_UNIT_POW) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `u:R`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `gm0:int^2^2`; `u:R`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `gm1:int^2^2` (X_CHOOSE_THEN `u1:R` STRIP_ASSUME_TAC))
   (LABEL_TAC "min"))) THEN
  SUBGOAL_THEN
   `ring_pow ro (p:R) n IN ring_carrier ro /\
    ~(ring_pow ro p n = ring_0 ro)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(u1:R) IN ring_carrier ro` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `M:num`; `H:int->bool`; `ring_pow ro (p:R) n`;
    `zeta:int^2^2->R`] COHCARRIER_H1_EXISTS_DIV_OF_DIVISIBLE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `gm:int^2^2` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(zeta:int^2^2->R) gm = ring_0 ro` THENL
     [EXISTS_TAC `ring_0 (ro:R ring)` THEN
      ASM_SIMP_TAC[RING_0; RING_MUL_RZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ro:R ring`; `p:R`; `(zeta:int^2^2->R) gm`]
      DVR_IRREDUCIBLE_UNIT_POW) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `u:R`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(u:R) IN ring_carrier ro` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `n <= m` MP_TAC THENL
     [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
      REMOVE_THEN "min" (MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`gm:int^2^2`; `u:R`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[LE_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
    EXISTS_TAC `ring_mul ro (ring_pow ro (p:R) d) u` THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_POW_ADD; RING_MUL_ASSOC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int^2^2->R` (CONJUNCTS_THEN2 ASSUME_TAC
   (fun zy ->
     MAP_EVERY EXISTS_TAC [`ring_pow ro (p:R) n`; `y:int^2^2->R`] THEN
     ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ACCEPT_TAC zy; ALL_TAC] THEN
     SUBGOAL_THEN `(y:int^2^2->R) gm1 = u1` ASSUME_TAC THENL
      [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
       MAP_EVERY EXISTS_TAC [`ro:R ring`; `ring_pow ro (p:R) n`] THEN
       ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
        [MP_TAC(ISPECL
          [`ro:R ring`; `M:num`; `H:int->bool`; `ring_module (ro:R ring)`;
           `y:int^2^2->R`; `gm1:int^2^2`] MLLIFT_H1_VALUES) THEN
         ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                         RING_ADDITIVE_GROUP];
         MP_TAC(AP_THM zy `gm1:int^2^2`) THEN
         ASM_SIMP_TAC[MLPT_H1_SMUL_APPLY] THEN MESON_TAC[]];
       ALL_TAC] THEN
     DISCH_THEN(MP_TAC o C AP_THM `gm1:int^2^2`) THEN
     ASM_REWRITE_TAC[MLLIFT_H1_OPS; cohcarrier_coeff_map; RESTRICTION;
                     o_THM; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
     MP_TAC(ISPECL [`ro:R ring`; `k:K ring`; `pl:R->K`; `u1:R`]
       RESIDUE_MAP_UNIT) THEN
     ASM_SIMP_TAC[]))));;

(* ------------------------------------------------------------------------- *)
(* A homomorphism of a subring of the complex numbers that is generated by   *)
(* algebraic integers, into a ring of characteristic 0, is injective: the    *)
(* subring is an integral domain that is integral over the integers          *)
(* (RING_MONOMORPHISM_INTEGRAL_OVER_INTEGERS).                               *)
(* ------------------------------------------------------------------------- *)

let MLJB_INTEGRAL_SUBRING_MONOMORPHISM = prove
 (`!(t:complex->bool) (rk:B ring) (e:complex->B).
        (!x. x IN t
             ==> integral_element (integer_ring,complex_ring)
                   (ring_of_int complex_ring) x) /\
        ring_char rk = 0 /\
        ring_homomorphism (subring_generated complex_ring t,rk) e
        ==> ring_monomorphism (subring_generated complex_ring t,rk) e`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_MONOMORPHISM_INTEGRAL_OVER_INTEGERS THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED;
               INTEGRAL_DOMAIN_COMPLEX_RING] THEN
  X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED] THEN
  ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `complex_ring`; `ring_of_int complex_ring`;
    `ring_carrier(subring_generated complex_ring (t:complex->bool))`;
    `y:complex`] INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
              SUBRING_SUBRING_GENERATED] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subring_generated complex_ring (t:complex->bool)`;
                   `m:int`] RING_OF_INT) THEN
    REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `{x:complex | integral_element (integer_ring,complex_ring)
                    (ring_of_int complex_ring) x}`;
    `t:complex->bool`] SUBRING_GENERATED_MINIMAL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM];
      MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A homogeneous linear system with coefficients in a field k, in finitely   *)
(* many unknowns, that has a nonzero solution in an extension field has a    *)
(* solution in k with one coordinate equal to 1: a row of the echelon form   *)
(* of MLMU_ECHELON.                                                          *)
(* ------------------------------------------------------------------------- *)

let MLJB_NONZERO_SOLUTION = prove
 (`!(k:K ring) (fl:C ring) (u:K->C) (ix:N->bool) (rw:(N->K)->bool)
    (y:N->C).
        field k /\ field fl /\ ring_monomorphism(k,fl) u /\ FINITE ix /\
        (!r i. r IN rw /\ i IN ix ==> r i IN ring_carrier k) /\
        (!i. i IN ix ==> y i IN ring_carrier fl) /\
        (!r. r IN rw
             ==> ring_sum fl ix (\i. ring_mul fl (y i) (u(r i))) =
                 ring_0 fl) /\
        (?i. i IN ix /\ ~(y i = ring_0 fl))
        ==> ?v j. j IN ix /\ v j = ring_1 k /\
                  (!i. i IN ix ==> v i IN ring_carrier k) /\
                  (!r. r IN rw
                       ==> ring_sum k ix (\i. ring_mul k (v i) (r i)) =
                           ring_0 k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN
    X_CHOOSE_THEN `i0:N` STRIP_ASSUME_TAC (last cs)) THEN
  MP_TAC(ISPECL [`k:K ring`; `ix:N->bool`; `rw:(N->K)->bool`]
    MLMU_ECHELON) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `pv:N->bool` (X_CHOOSE_THEN `w:N->N->K`
   (MLMU_SPLIT_LAST (fun good ->
  MP_TAC(ISPECL
   [`k:K ring`; `fl:C ring`; `u:K->C`; `ix:N->bool`; `rw:(N->K)->bool`;
    `pv:N->bool`; `w:N->N->K`] MLMU_SOLUTIONS_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ACCEPT_TAC good; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `y:N->C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun yexp ->
  ASM_CASES_TAC `pv:N->bool = {}` THENL
   [UNDISCH_TAC `~((y:N->C) i0 = ring_0 fl)` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MP_TAC(SPEC `i0:N` yexp) THEN
    ASM_REWRITE_TAC[RING_SUM_CLAUSES];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  DISCH_THEN(X_CHOOSE_TAC `p:N`) THEN
  SUBGOAL_THEN `(p:N) IN ix` ASSUME_TAC THENL
   [UNDISCH_TAC `(pv:N->bool) SUBSET ix` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`(w:N->N->K) p`; `p:N`] THEN
  ASM_SIMP_TAC[]))))));;

(* ========================================================================= *)
(* 1. THE COMPLEX CLASS OF A NEWFORM. At the level M0 of a normalized        *)
(* newform f0 the parabolic cohomology of Gamma_0(M0) over the complex       *)
(* numbers holds a nonzero class on which EVERY operator T_l, l prime, is    *)
(* the scalar a_l(f0) (U_l for the primes l dividing M0): the class w 1 T    *)
(* of ML_ES_DILATE_BASIS at L = M0 and the set of the primes dividing M0.    *)
(* The values a_l(f0) at the primes dividing M0 are 0, 1 or -1.              *)
(* ========================================================================= *)

let MLJB_COMPLEX_CLASS = prove
 (`!M0 (f0:complex->complex).
     ~(M0 = 0) /\ newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
     gamma0_normalized_eigenform M0 2 f0
     ==> (!q. prime q /\ q divides M0
              ==> if q EXP 2 divides M0 then qcoefficient (&1) f0 q = Cx(&0)
                  else qcoefficient (&1) f0 q = Cx(&1) \/
                       qcoefficient (&1) f0 q = --Cx(&1)) /\
         ?z. z IN period_parabolic_homs
                   (cohcarrier_gamma_h M0
                     (group_carrier(unit_group(integer_mod_ring M0))))
                   (ring_module complex_ring) /\
             (?h. h IN cohcarrier_gamma_h M0
                        (group_carrier(unit_group(integer_mod_ring M0))) /\
                  ~(z h = Cx(&0))) /\
             !l. prime l
                 ==> cohcarrier_hecke_t M0
                       (group_carrier(unit_group(integer_mod_ring M0))) l
                       (ring_module complex_ring) z =
                     SND(cohcarrier_h1 M0
                          (group_carrier(unit_group(integer_mod_ring M0)))
                          (ring_module complex_ring))
                        (qcoefficient (&1) f0 l) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`M0:num`; `{q:num | prime q /\ q divides M0}`; `M0:num`;
    `f0:complex->complex`] ML_ES_DILATE_BASIS) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{d:num | d divides M0}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS] THEN SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
   (LABEL_TAC "bad") (X_CHOOSE_THEN `w:num->bool->int^2^2->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "wa") (CONJUNCTS_THEN2 (LABEL_TAC "wb")
       (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "wd"))))))) THEN
  CONJ_TAC THENL [USE_THEN "bad" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `1 divides M0 DIV M0` ASSUME_TAC THENL
   [REWRITE_TAC[DIVIDES_1]; ALL_TAC] THEN
  EXISTS_TAC `(w:num->bool->int^2^2->complex) 1 T` THEN
  REMOVE_THEN "wa" (MP_TAC o SPECL [`1`; `T`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "good")) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM NOT_IMP; GSYM NOT_FORALL_THM] THEN
    DISCH_TAC THEN
    REMOVE_THEN "wb" (MP_TAC o SPEC
     `\(d:num) (s:bool). if d = 1 /\ s then Cx(&1) else Cx(&0)`) THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM COMPLEX_VEC_0] THEN
      MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
      X_GEN_TAC `d:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `d = 1` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
      DISCH_THEN(MP_TAC o SPECL [`1`; `T`]) THEN
      ASM_REWRITE_TAC[CX_INJ] THEN REAL_ARITH_TAC];
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `l divides M0` THENL
     [SUBGOAL_THEN `~(l = 1)` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `prime l` THEN
        ASM_REWRITE_TAC[PRIME_1];
        ALL_TAC] THEN
      REWRITE_TAC[MLPT_H1_EIGEN_POINTWISE] THEN
      X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      REMOVE_THEN "wd" (MP_TAC o SPECL
       [`l:num`; `1`; `T`; `x:int^2^2`]) THEN
      ASM_REWRITE_TAC[DIVIDES_ONE; COMPLEX_RING_CLAUSES];
      USE_THEN "good" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* 2. A SYSTEM OF EIGENVALUES BETWEEN TWO FIELDS. Let the eigenvalues al l,  *)
(* l prime outside an ARBITRARY set sp (the operators T_l and U_l alike; sp  *)
(* need not be finite), lie in a field kf that is embedded in two fields     *)
(* fa, fb of characteristic 0. If the system occurs in the parabolic         *)
(* cohomology of Gamma_0(L) over fa, it occurs over fb: in the coordinates   *)
(* of a basis of the integral parabolic classes the eigen equations are a    *)
(* linear system with coefficients in kf (MLMU_PART_ROWS).                   *)
(* ========================================================================= *)

let MLJB_SYSTEM_TRANSFER = prove
 (`!(kf:K ring) (fa:A ring) (fb:B ring) (ua:K->A) (ub:K->B) L tp
    (sp:num->bool) (al:num->K) (z:int^2^2->A).
        ~(L = 0) /\ tp = group_carrier(unit_group(integer_mod_ring L)) /\
        field kf /\ field fa /\ ring_char fa = 0 /\
        field fb /\ ring_char fb = 0 /\
        ring_monomorphism(kf,fa) ua /\ ring_monomorphism(kf,fb) ub /\
        (!l. prime l /\ ~(l IN sp) ==> al l IN ring_carrier kf) /\
        z IN period_parabolic_homs (cohcarrier_gamma_h L tp)
                                   (ring_module fa) /\
        (?h. h IN cohcarrier_gamma_h L tp /\ ~(z h = ring_0 fa)) /\
        (!l. prime l /\ ~(l IN sp)
             ==> cohcarrier_hecke_t L tp l (ring_module fa) z =
                 SND(cohcarrier_h1 L tp (ring_module fa)) (ua(al l)) z)
        ==> ?z'. z' IN period_parabolic_homs (cohcarrier_gamma_h L tp)
                                             (ring_module fb) /\
                 (?h. h IN cohcarrier_gamma_h L tp /\
                      ~(z' h = ring_0 fb)) /\
                 (!l. prime l /\ ~(l IN sp)
                      ==> cohcarrier_hecke_t L tp l (ring_module fb) z' =
                          SND(cohcarrier_h1 L tp (ring_module fb))
                           (ub(al l)) z')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (ASSUME_TAC o SYM) STRIP_ASSUME_TAC)) THEN
  MLMU_TP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(kf,fa) (ua:K->A) /\
    ring_homomorphism(kf,fb) (ub:K->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `tp:int->bool`] MLMU_INT_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `b:num->int^2^2->int`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`L:num`; `tp:int->bool`; `n:num`; `b:num->int^2^2->int`; `fa:A ring`]
   MLMU_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z:int^2^2->A` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `xa:num->A` (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "zexp" o MLMU_POINTWISE))) THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `fa:A ring`; `ua:K->A`; `L:num`; `tp:int->bool`;
    `sp:num->bool`; `n:num`; `b:num->int^2^2->int`; `al:num->K`;
    `xa:num->A`; `z:int^2^2->A`] MLMU_PART_ROWS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "xsol") THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `L:num`; `tp:int->bool`; `sp:num->bool`;
    `b:num->int^2^2->int`; `al:num->K`] MLMU_PART_ROWS_CARRIER) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "rwk") THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `fa:A ring`; `ua:K->A`; `1..n`; mlmu_rows; `xa:num->A`]
   MLJB_NONZERO_SOLUTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM NOT_IMP; GSYM NOT_FORALL_THM] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~((z:int^2^2->A) h = ring_0 fa)` THEN REWRITE_TAC[] THEN
    MLMU_ASM "zexp" [`h:int^2^2`] SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_OF_INT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->K` (X_CHOOSE_THEN `j:num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!i. i IN 1..n ==> (ub:K->B) ((v:num->K) i) IN ring_carrier fb`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `kf:K ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:num`; `tp:int->bool`; `n:num`; `b:num->int^2^2->int`; `fb:B ring`]
   MLMU_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "clB") (CONJUNCTS_THEN2
   (K ALL_TAC) (MLMU_HIDE "inB"))) THEN
  EXISTS_TAC
   `RESTRICTION (cohcarrier_gamma_h L tp)
     (\hh. ring_sum fb (1..n)
            (\i. ring_mul fb ((ub:K->B) ((v:num->K) i))
                  (ring_of_int fb ((b:num->int^2^2->int) i hh))))` THEN
  REPEAT CONJ_TAC THENL
   [REMOVE_THEN "clB" (MP_TAC o SPEC `\i:num. (ub:K->B) ((v:num->K) i)`) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM NOT_IMP; GSYM NOT_FORALL_THM] THEN
    DISCH_THEN(LABEL_TAC "zero") THEN
    MLMU_SHOW "inB" (MP_TAC o SPEC `\i:num. (ub:K->B) ((v:num->K) i)`) THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `gm:int^2^2` THEN DISCH_TAC THEN
      REMOVE_THEN "zero" (MP_TAC o SPEC `gm:int^2^2`) THEN
      ASM_REWRITE_TAC[RESTRICTION];
      DISCH_THEN(MP_TAC o SPEC `j:num`) THEN
      ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism(kf,fb) (ub:K->B)`)] THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL]];
    MP_TAC(ISPECL
     [`kf:K ring`; `fb:B ring`; `ub:K->B`; `L:num`; `tp:int->bool`;
      `sp:num->bool`; `n:num`; `b:num->int^2^2->int`; `al:num->K`;
      `\i:num. (ub:K->B) ((v:num->K) i)`;
      `RESTRICTION (cohcarrier_gamma_h L tp)
        (\hh. ring_sum fb (1..n)
               (\i. ring_mul fb ((ub:K->B) ((v:num->K) i))
                     (ring_of_int fb ((b:num->int^2^2->int) i hh))))`]
     MLMU_PART_ROWS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN ANTS_TAC THENL
     [X_GEN_TAC `r:num->K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`kf:K ring`; `fb:B ring`; `ub:K->B`; `1..n`; `v:num->K`;
        `r:num->K`] RING_HOMOMORPHISM_SUM_MUL) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_NUMSEG]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* 3. THE CLASS OF A NEWFORM FOR ALL THE GENERATORS. Let f0 be a normalized  *)
(* newform of level M0, sp ANY set of primes, rk a field of characteristic   *)
(* 0 and e a homomorphism into rk of the ring generated by the a_l(f0), l    *)
(* prime outside sp not dividing M0. Then the parabolic cohomology of        *)
(* Gamma_0(M0) over rk (tp = the full group of units) holds a nonzero class  *)
(* z with T_l z = e(a_l(f0)) z for these l, and with U_t z = z, -z or 0 at   *)
(* the primes t dividing M0, as a_t(f0) is 1 or -1 (t divides M0 once) or t  *)
(* divides M0 twice. The values at the U_t are rational, so the whole        *)
(* system lies in the field of fractions kf of the ring of the a_l(f0)       *)
(* (MLMU_DESCENT_DATA), and the class of section 1 passes to rk by section   *)
(* 2 at the set {l | l IN sp /\ ~(l divides M0)}.                            *)
(* ========================================================================= *)

let MLJB_NEWFORM_CLASS =
  let huc = ASSUME
   `ring_homomorphism(kf,complex_ring)
      (uc:(complex#complex->bool)->complex)`
  and hur = ASSUME
   `ring_homomorphism(kf,rk) (ur:(complex#complex->bool)->B)` in
  prove
 (`!M0 tp (sp:num->bool) (rk:B ring) (f0:complex->complex) (e:complex->B).
     ~(M0 = 0) /\ tp = group_carrier(unit_group(integer_mod_ring M0)) /\
     field rk /\ ring_char rk = 0 /\
     newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
     gamma0_normalized_eigenform M0 2 f0 /\
     ring_homomorphism
      (subring_generated complex_ring
        {qcoefficient (&1) f0 l | l | prime l /\ ~(l divides M0) /\
         ~(l IN sp)},
       rk) e
     ==> ?z. z IN period_parabolic_homs (cohcarrier_gamma_h M0 tp)
                                        (ring_module rk) /\
             ~(z = group_id(FST(cohcarrier_h1 M0 tp (ring_module rk)))) /\
             (!l. prime l /\ ~(l IN sp) /\ ~(l divides M0)
                  ==> cohcarrier_hecke_t M0 tp l (ring_module rk) z =
                      SND(cohcarrier_h1 M0 tp (ring_module rk))
                         (e(qcoefficient (&1) f0 l)) z) /\
             (!t. prime t /\ t divides M0 /\ ~(t EXP 2 divides M0) /\
                  qcoefficient (&1) f0 t = Cx(&1)
                  ==> cohcarrier_hecke_t M0 tp t (ring_module rk) z =
                      SND(cohcarrier_h1 M0 tp (ring_module rk))
                         (ring_1 rk) z) /\
             (!t. prime t /\ t divides M0 /\ ~(t EXP 2 divides M0) /\
                  qcoefficient (&1) f0 t = --Cx(&1)
                  ==> cohcarrier_hecke_t M0 tp t (ring_module rk) z =
                      SND(cohcarrier_h1 M0 tp (ring_module rk))
                         (ring_neg rk (ring_1 rk)) z) /\
             (!t. prime t /\ t EXP 2 divides M0
                  ==> cohcarrier_hecke_t M0 tp t (ring_module rk) z =
                      SND(cohcarrier_h1 M0 tp (ring_module rk))
                         (ring_0 rk) z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_monomorphism
     (subring_generated complex_ring
       {qcoefficient (&1) f0 l | l | prime l /\ ~(l divides M0) /\ ~(l IN sp)},
      rk) (e:complex->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLJB_INTEGRAL_SUBRING_MONOMORPHISM THEN
    ASM_REWRITE_TAC[FORALL_IN_GSPEC] THEN
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`M0:num`; `f0:complex->complex`]
      PRIME_COEFFS_INTEGRAL_NORMALIZED_EIGENFORM) THEN
    ASM_REWRITE_TAC[prime_coeffs_integral] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M0:num`; `f0:complex->complex`] MLJB_COMPLEX_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bad") (X_CHOOSE_THEN
   `z0:int^2^2->complex` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     ASSUME_TAC (LABEL_TAC "z0eig"))))) THEN
  MP_TAC(ISPECL
   [`sp:num->bool`; `rk:B ring`; `M0:num`; `f0:complex->complex`;
    `e:complex->B`] MLMU_DESCENT_DATA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kf:(complex#complex->bool)ring`
   (X_CHOOSE_THEN `uc:(complex#complex->bool)->complex`
    (X_CHOOSE_THEN `ur:(complex#complex->bool)->B`
     (X_CHOOSE_THEN `hf:complex->complex#complex->bool`
       (fun th ->
          let cs = CONJUNCTS th in
          MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs; el 3 cs] THEN
          LABEL_TAC "hf" (el 4 cs)))))) THEN
  SUBGOAL_THEN
   `ring_homomorphism(kf,complex_ring)
      (uc:(complex#complex->bool)->complex) /\
    ring_homomorphism(kf,rk) (ur:(complex#complex->bool)->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN sp) /\ ~(l divides M0)
        ==> (hf:complex->complex#complex->bool) (qcoefficient (&1) f0 l) IN
            ring_carrier kf /\
            uc(hf(qcoefficient (&1) f0 l)) = qcoefficient (&1) f0 l /\
            (ur:(complex#complex->bool)->B) (hf(qcoefficient (&1) f0 l)) =
            e(qcoefficient (&1) f0 l)`
  (LABEL_TAC "hfl") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN USE_THEN "hf" MATCH_MP_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET_UNIV; IN_ELIM_THM] THEN
    EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?al:num->complex#complex->bool.
      (!l. prime l /\ ~(l IN sp /\ ~(l divides M0))
           ==> al l IN ring_carrier kf /\
               uc(al l) = qcoefficient (&1) f0 l) /\
      (!l. prime l /\ ~(l IN sp) /\ ~(l divides M0)
           ==> (ur:(complex#complex->bool)->B) (al l) =
               e(qcoefficient (&1) f0 l)) /\
      (!t. prime t /\ t divides M0 /\ ~(t EXP 2 divides M0) /\
           qcoefficient (&1) f0 t = Cx(&1)
           ==> ur(al t) = ring_1 rk) /\
      (!t. prime t /\ t divides M0 /\ ~(t EXP 2 divides M0) /\
           qcoefficient (&1) f0 t = --Cx(&1)
           ==> ur(al t) = ring_neg rk (ring_1 rk)) /\
      (!t. prime t /\ t EXP 2 divides M0 ==> ur(al t) = ring_0 rk)`
  (X_CHOOSE_THEN `al:num->complex#complex->bool`
    (CONJUNCTS_THEN2 (LABEL_TAC "al1") (CONJUNCTS_THEN2 (LABEL_TAC "al2")
      (CONJUNCTS_THEN2 (LABEL_TAC "al3") (CONJUNCTS_THEN2
        (LABEL_TAC "al4") (LABEL_TAC "al5")))))) THENL
   [EXISTS_TAC
     `\l. if l divides M0
          then (if qcoefficient (&1) f0 l = Cx(&1) then ring_1 kf
                else if qcoefficient (&1) f0 l = --Cx(&1)
                then ring_neg kf (ring_1 kf)
                else ring_0 (kf:(complex#complex->bool)ring))
          else (hf:complex->complex#complex->bool) (qcoefficient (&1) f0 l)`
          THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `l:num` THEN ASM_CASES_TAC `l divides M0` THEN
      ASM_REWRITE_TAC[] THENL
       [DISCH_TAC THEN CONJ_TAC THENL
         [REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
          SIMP_TAC[RING_0; RING_1; RING_NEG];
          ALL_TAC] THEN
        ASM_CASES_TAC `qcoefficient (&1) f0 l = Cx(&1)` THEN
        ASM_REWRITE_TAC[] THENL
         [REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 huc;
                      COMPLEX_RING_CLAUSES];
          ALL_TAC] THEN
        ASM_CASES_TAC `qcoefficient (&1) f0 l = --Cx(&1)` THEN
        ASM_REWRITE_TAC[] THENL
         [SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG huc; RING_1;
                   MATCH_MP RING_HOMOMORPHISM_1 huc; COMPLEX_RING_CLAUSES];
          ALL_TAC] THEN
        SUBGOAL_THEN `qcoefficient (&1) f0 l = Cx(&0)` SUBST1_TAC THENL
         [MLMU_ASM "bad" [`l:num`] MP_TAC THEN
          ASM_REWRITE_TAC[] THEN MESON_TAC[];
          REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 huc;
                      COMPLEX_RING_CLAUSES]];
        STRIP_TAC THEN MLMU_ASM "hfl" [`l:num`] MP_TAC THEN SIMP_TAC[]];
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MLMU_ASM "hfl" [`l:num`] MP_TAC THEN SIMP_TAC[];
      X_GEN_TAC `t:num` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 hur];
      X_GEN_TAC `t:num` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[MLJB_CX_FACTS] THEN
      SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG hur; RING_1;
               MATCH_MP RING_HOMOMORPHISM_1 hur];
      X_GEN_TAC `t:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `t divides M0` ASSUME_TAC THENL
       [UNDISCH_TAC `t EXP 2 divides M0` THEN REWRITE_TAC[EXP_2] THEN
        CONV_TAC NUMBER_RULE;
        ALL_TAC] THEN
      SUBGOAL_THEN `qcoefficient (&1) f0 t = Cx(&0)` ASSUME_TAC THENL
       [MLMU_ASM "bad" [`t:num`] MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[MLJB_CX_FACTS; MATCH_MP RING_HOMOMORPHISM_0 hur]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:(complex#complex->bool)ring`; `complex_ring`; `rk:B ring`;
    `uc:(complex#complex->bool)->complex`;
    `ur:(complex#complex->bool)->B`; `M0:num`;
    `group_carrier(unit_group(integer_mod_ring M0))`;
    `{l:num | l IN sp /\ ~(l divides M0)}`;
    `al:num->complex#complex->bool`; `z0:int^2^2->complex`]
   MLJB_SYSTEM_TRANSFER) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; RING_CHAR_COMPLEX_RING; IN_ELIM_THM;
                  COMPLEX_RING_CLAUSES] THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MLMU_ASM "al1" [`l:num`] MP_TAC THENL
     [SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      USE_THEN "z0eig" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:int^2^2->B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zeig")))) THEN
  EXISTS_TAC `z:int^2^2->B` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`M0:num`; `group_carrier(unit_group(integer_mod_ring M0))`;
      `rk:B ring`; `z:int^2^2->B`] MLPT_H1_NONZERO) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC MLPT_PARABOLIC_HOMS_EXTENSIONAL THEN
      EXISTS_TAC `rk:B ring` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `t:num` THEN STRIP_TAC THENL
   [MLMU_ASM "al2" [`t:num`] (SUBST1_TAC o SYM);
    MLMU_ASM "al3" [`t:num`] (SUBST1_TAC o SYM);
    MLMU_ASM "al4" [`t:num`] (SUBST1_TAC o SYM);
    SUBGOAL_THEN `t divides M0` ASSUME_TAC THENL
     [UNDISCH_TAC `t EXP 2 divides M0` THEN REWRITE_TAC[EXP_2] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    MLMU_ASM "al5" [`t:num`] (SUBST1_TAC o SYM)] THEN
  USE_THEN "zeig" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 4. FROM THE FIELD OF FRACTIONS TO THE RESIDUE FIELD. Let ro be an         *)
(* integral domain, jf an injective homomorphism of ro into a ring Fr and    *)
(* pl a homomorphism of ro into a ring k. If z is a class over Fr with       *)
(* T_l z = jf(a) z, a in ro, and y is a class over ro of which a nonzero     *)
(* multiple c y is carried by jf to a multiple jf(s) z, then T_l y = a y,    *)
(* and so T_l (pl o y) = pl(a) (pl o y).                                     *)
(* ========================================================================= *)

let MLJB_EIGEN_REDUCTION = prove
 (`!(ro:R ring) (Fr:F ring) (k:K ring) jf pl M (H:int->bool) l a s c z y.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        integral_domain ro /\ ring_monomorphism (ro,Fr) jf /\
        ring_homomorphism (ro,k) pl /\
        a IN ring_carrier ro /\ s IN ring_carrier ro /\
        c IN ring_carrier ro /\ ~(c = ring_0 ro) /\
        z IN group_carrier(FST(cohcarrier_h1 M H (ring_module Fr))) /\
        y IN group_carrier(FST(cohcarrier_h1 M H (ring_module ro))) /\
        cohcarrier_coeff_map M H jf
          (SND(cohcarrier_h1 M H (ring_module ro)) c y) =
        SND(cohcarrier_h1 M H (ring_module Fr)) (jf s) z /\
        cohcarrier_hecke_t M H l (ring_module Fr) z =
        SND(cohcarrier_h1 M H (ring_module Fr)) (jf a) z
        ==> cohcarrier_hecke_t M H l (ring_module k)
              (cohcarrier_coeff_map M H pl y) =
            SND(cohcarrier_h1 M H (ring_module k)) (pl a)
              (cohcarrier_coeff_map M H pl y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `group_homomorphism (ring_additive_group ro,ring_additive_group Fr)
      (jf:R->F) /\
    group_homomorphism (ring_additive_group ro,ring_additive_group k)
      (pl:R->K)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!v. v IN ring_carrier ro
         ==> (jf:R->F)(ring_mul ro a v) = ring_mul Fr (jf a) (jf v)) /\
    (!v. v IN ring_carrier ro
         ==> (pl:R->K)(ring_mul ro a v) = ring_mul k (pl a) (pl v)) /\
    (!u v. u IN ring_carrier ro /\ v IN ring_carrier ro /\
           (jf:R->F) u = jf v
           ==> u = v) /\
    jf a IN ring_carrier Fr /\ jf s IN ring_carrier Fr`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
      ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
      ASM_SMT_TAC[ring_monomorphism];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(cohcarrier_h1 M H (ring_module (ro:R ring))) c (y:int^2^2->R) IN
    group_carrier(FST(cohcarrier_h1 M H (ring_module ro)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ro:R ring`; `M:num`; `H:int->bool`; `ring_module (ro:R ring)`]
     MODULE_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
    DISCH_THEN(MP_TAC o SPECL [`c:R`; `y:int^2^2->R`] o
      MATCH_MP MODULE_SMUL_GEN) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_hecke_t M H l (ring_module (Fr:F ring))
      (SND(cohcarrier_h1 M H (ring_module Fr)) ((jf:R->F) s) z) =
    SND(cohcarrier_h1 M H (ring_module Fr)) (jf a)
      (SND(cohcarrier_h1 M H (ring_module Fr)) (jf s) z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLJB_EIGEN_SMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_hecke_t M H l (ring_module (ro:R ring))
      (SND(cohcarrier_h1 M H (ring_module ro)) c (y:int^2^2->R)) =
    SND(cohcarrier_h1 M H (ring_module ro)) a
      (SND(cohcarrier_h1 M H (ring_module ro)) c y)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ro:R ring`; `Fr:F ring`; `M:num`; `H:int->bool`; `l:num`;
      `ring_module (ro:R ring)`; `ring_module (Fr:F ring)`; `jf:R->F`;
      `a:R`; `(jf:R->F) a`;
      `SND(cohcarrier_h1 M H (ring_module (ro:R ring))) c
         (y:int^2^2->R)`] MLJB_EIGEN_PULLBACK) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_hecke_t M H l (ring_module (ro:R ring)) (y:int^2^2->R) =
    SND(cohcarrier_h1 M H (ring_module ro)) a y`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLJB_EIGEN_SMUL_CANCEL THEN EXISTS_TAC `c:R` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `k:K ring`; `M:num`; `H:int->bool`; `l:num`;
    `ring_module (ro:R ring)`; `ring_module (k:K ring)`; `pl:R->K`;
    `a:R`; `(pl:R->K) a`; `y:int^2^2->R`] MLLIFT_EIGEN_ASCENT) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                  RING_ADDITIVE_GROUP]);;

(* ========================================================================= *)
(* 5. THE BASE OF THE CHAINS. A normalized newform f0 of level M0 with a     *)
(* homomorphism e0 of its coefficients outside sp into a discrete valuation  *)
(* ring ro of characteristic 0 gives ia_modular_level at the level M0 for    *)
(* the residues th of its eigenvalues at ALL the generators. First with a    *)
(* field of fractions (Fr, jf) of ro as a parameter: the class z of section  *)
(* 3 over Fr; a nonzero multiple of z comes from a class zeta over ro        *)
(* (MLCRP_CLASS_DENOMINATOR); zeta = c y with a class y whose reduction is   *)
(* not zero; by section 4 the reduction of y is an eigenvector of every      *)
(* generator with the value th; MLLIFT_NONZERO_LOCALIZED concludes.          *)
(* ========================================================================= *)

let MLJB_BASE_FRACTIONS =
  let hjf = ASSUME `ring_homomorphism (ro,Fr) (jf:R->F)`
  and hpl = ASSUME `ring_homomorphism (ro,k) (pl:R->K)` in
  prove
 (`!M0 (sp:num->bool) (ro:R ring) (Fr:F ring) jf (k:K ring) pl
    (f0:complex->complex) e0 (th:num+int->K).
     field_of_fractions (ro,Fr) jf /\
     ~(M0 = 0) /\ DVR ro /\ ring_char ro = 0 /\ residue_map (ro,k) pl /\
     newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
     gamma0_normalized_eigenform M0 2 f0 /\
     ring_homomorphism
      (subring_generated complex_ring
        {qcoefficient (&1) f0 l1 | l1 | prime l1 /\ ~(l1 divides M0) /\
                                  ~(l1 IN sp)},ro) e0 /\
     (!t. th t IN ring_carrier k) /\
     (!l1. prime l1 /\ ~(l1 IN sp) /\ ~(l1 divides M0)
           ==> th (INL l1) = pl (e0 (qcoefficient (&1) f0 l1))) /\
     (!t. prime t /\ t divides M0 /\ ~(t EXP 2 divides M0) /\
          qcoefficient (&1) f0 t = Cx(&1) ==> th (INL t) = ring_1 k) /\
     (!t. prime t /\ t divides M0 /\ ~(t EXP 2 divides M0) /\
          qcoefficient (&1) f0 t = --Cx(&1)
          ==> th (INL t) = ring_neg k (ring_1 k)) /\
     (!t. prime t /\ t EXP 2 divides M0 ==> th (INL t) = ring_0 k) /\
     (!d. th (INR d) = ring_1 k)
     ==> ia_modular_level ro M0 sp k pl th`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun hth ->
    let cs = CONJUNCTS hth in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i cs) (0--9)) THEN
    LABEL_TAC "thl" (el 10 cs) THEN LABEL_TAC "th1" (el 11 cs) THEN
    LABEL_TAC "thm" (el 12 cs) THEN LABEL_TAC "th0" (el 13 cs) THEN
    LABEL_TAC "thd" (el 14 cs)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `ring_char (Fr:F ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ro:R ring`; `Fr:F ring`; `jf:R->F`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism (ro,k) (pl:R->K)` ASSUME_TAC THENL
   [UNDISCH_TAC `residue_map (ro,k) (pl:R->K)` THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  ABBREV_TAC `tp = group_carrier(unit_group(integer_mod_ring M0))` THEN
  SUBGOAL_THEN `(tp:int->bool) subgroup_of unit_group(integer_mod_ring M0)`
  ASSUME_TAC THENL
   [EXPAND_TAC "tp" THEN REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  MP_TAC(SPECL [`M0:num`; `f0:complex->complex`] MLJB_COMPLEX_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "bad" o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`M0:num`; `tp:int->bool`; `sp:num->bool`; `Fr:F ring`;
    `f0:complex->complex`; `(jf:R->F) o (e0:complex->R)`]
   MLJB_NEWFORM_CLASS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ro:R ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:int^2^2->F` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "zl")
     (CONJUNCTS_THEN2 (LABEL_TAC "z1") (CONJUNCTS_THEN2 (LABEL_TAC "zm")
       (LABEL_TAC "z0"))))))) THEN
  SUBGOAL_THEN
   `(z:int^2^2->F) IN
    group_carrier(FST(cohcarrier_h1 M0 tp (ring_module (Fr:F ring))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`Fr:F ring`; `M0:num`; `tp:int->bool`;
      `ring_additive_group (Fr:F ring)`; `ring_mul (Fr:F ring)`;
      `z:int^2^2->F`] MLRC_PARABOLIC_HOMS_IN_H1) THEN
    ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `Fr:F ring`; `jf:R->F`; `M0:num`; `tp:int->bool`;
    `z:int^2^2->F`] MLCRP_CLASS_DENOMINATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:R` (X_CHOOSE_THEN `zeta:int^2^2->R`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "den")))))) THEN
  SUBGOAL_THEN
   `~(zeta = group_id(FST(cohcarrier_h1 M0 tp (ring_module (ro:R ring)))))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL
     [`M0:num`; `tp:int->bool`; `Fr:F ring`; `z:int^2^2->F`]
     MLPT_H1_NONZERO) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC MLPT_PARABOLIC_HOMS_EXTENSIONAL THEN
      EXISTS_TAC `Fr:F ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `hh:int^2^2` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "den" (MP_TAC o C AP_THM `hh:int^2^2`) THEN
    ASM_REWRITE_TAC[MLLIFT_H1_OPS; cohcarrier_coeff_map; RESTRICTION;
                    o_THM; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
                    MATCH_MP RING_HOMOMORPHISM_0 hjf] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    MP_TAC(ISPECL [`Fr:F ring`; `(jf:R->F) s`; `(z:int^2^2->F) hh`]
      FIELD_MUL_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `ro:R ring` THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`Fr:F ring`; `M0:num`; `tp:int->bool`; `ring_module (Fr:F ring)`;
          `z:int^2^2->F`; `hh:int^2^2`] MLLIFT_H1_VALUES) THEN
        ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                        RING_ADDITIVE_GROUP]];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ro:R ring`; `Fr:F ring`; `jf:R->F`; `s:R`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `k:K ring`; `pl:R->K`; `M0:num`; `tp:int->bool`;
    `zeta:int^2^2->R`] MLJB_PRIMITIVE_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:R` (X_CHOOSE_THEN `y:int^2^2->R`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST_ALL_TAC
       ASSUME_TAC)))))) THEN
  SUBGOAL_THEN
   `!l a. ~(l = 0) /\ a IN ring_carrier ro /\
          cohcarrier_hecke_t M0 tp l (ring_module (Fr:F ring)) z =
          SND(cohcarrier_h1 M0 tp (ring_module Fr)) ((jf:R->F) a) z
          ==> cohcarrier_hecke_t M0 tp l (ring_module (k:K ring))
                (cohcarrier_coeff_map M0 tp (pl:R->K) y) =
              SND(cohcarrier_h1 M0 tp (ring_module k)) (pl a)
                (cohcarrier_coeff_map M0 tp pl y)`
  (LABEL_TAC "step") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`ro:R ring`; `Fr:F ring`; `k:K ring`; `jf:R->F`; `pl:R->K`;
      `M0:num`; `tp:int->bool`; `l:num`; `a:R`; `s:R`; `c:R`;
      `z:int^2^2->F`; `y:int^2^2->R`] MLJB_EIGEN_REDUCTION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_coeff_map M0 tp (pl:R->K) y IN
    group_carrier(FST(cohcarrier_h1 M0 tp (ring_module (k:K ring))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ro:R ring`; `k:K ring`; `M0:num`; `tp:int->bool`;
      `ring_module (ro:R ring)`; `ring_module (k:K ring)`; `pl:R->K`;
      `y:int^2^2->R`] MLLIFT_COEFF_MAP_IN_H1) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN sp) /\ ~(l divides M0)
        ==> (e0:complex->R) (qcoefficient (&1) f0 l) IN ring_carrier ro`
  (LABEL_TAC "e0c") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC
     `subring_generated complex_ring
       {qcoefficient (&1) f0 l1 | l1 | prime l1 /\ ~(l1 divides M0) /\
                                 ~(l1 IN sp)}` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET_UNIV; IN_ELIM_THM] THEN
    EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MLLIFT_NONZERO_LOCALIZED THEN
  EXISTS_TAC `y:int^2^2->R` THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN
  X_GEN_TAC `t:num+int` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[COHCARRIER_OP_FAMILY] THENL
   [MLMU_ASM "thl" [`l:num`] SUBST1_TAC THEN
    USE_THEN "step" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC PRIME_IMP_NZ THEN ASM_REWRITE_TAC[];
      USE_THEN "e0c" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "zl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ASM_CASES_TAC `l EXP 2 divides M0` THENL
     [MLMU_ASM "th0" [`l:num`] SUBST1_TAC THEN
      SUBGOAL_THEN `ring_0 (k:K ring) = (pl:R->K) (ring_0 ro)`
      SUBST1_TAC THENL
       [REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 hpl]; ALL_TAC] THEN
      USE_THEN "step" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC PRIME_IMP_NZ THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[RING_0];
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 hjf] THEN
        USE_THEN "z0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MLMU_ASM "bad" [`l:num`] MP_TAC THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THENL
     [MLMU_ASM "th1" [`l:num`] SUBST1_TAC THEN
      SUBGOAL_THEN `ring_1 (k:K ring) = (pl:R->K) (ring_1 ro)`
      SUBST1_TAC THENL
       [REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 hpl]; ALL_TAC] THEN
      USE_THEN "step" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC PRIME_IMP_NZ THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[RING_1];
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 hjf] THEN
        USE_THEN "z1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MLMU_ASM "thm" [`l:num`] SUBST1_TAC THEN
      SUBGOAL_THEN
       `ring_neg k (ring_1 (k:K ring)) =
        (pl:R->K) (ring_neg ro (ring_1 ro))`
      SUBST1_TAC THENL
       [SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG hpl; RING_1;
                 MATCH_MP RING_HOMOMORPHISM_1 hpl];
        ALL_TAC] THEN
      USE_THEN "step" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC PRIME_IMP_NZ THEN ASM_REWRITE_TAC[];
        SIMP_TAC[RING_NEG; RING_1];
        SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG hjf; RING_1;
                 MATCH_MP RING_HOMOMORPHISM_1 hjf] THEN
        USE_THEN "zm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    MP_TAC(ISPECL
     [`k:K ring`; `M0:num`; `FST(ring_module (k:K ring))`;
      `SND(ring_module (k:K ring))`; `d:int`;
      `cohcarrier_coeff_map M0 tp (pl:R->K) y`]
     COHCARRIER_DIAMOND_TOP) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`k:K ring`; `M0:num`; `tp:int->bool`; `ring_module (k:K ring)`]
     MODULE_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_1_SMUL_GEN) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The theorem: the field of fractions is the fraction ring of ro. (The      *)
(* hypothesis that the primes dividing M0 lie in sp is not used.)            *)
(* ------------------------------------------------------------------------- *)

let ML_T1_BASE_MODULAR = prove
 (`!M0 (sp:num->bool) (ro:B ring) (k:K ring) pl (f0:complex->complex) e0
   (th:num+int->K).
     ~(M0 = 0) /\ (!q. prime q /\ q divides M0 ==> q IN sp) /\
     DVR ro /\ ring_char ro = 0 /\ residue_map (ro,k) pl /\
     newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
     gamma0_normalized_eigenform M0 2 f0 /\
     ring_homomorphism
      (subring_generated complex_ring
        {qcoefficient (&1) f0 l1 | l1 | prime l1 /\ ~(l1 divides M0) /\
                                  ~(l1 IN sp)},ro) e0 /\
     (!t. th t IN ring_carrier k) /\
     (!l1. prime l1 /\ ~(l1 IN sp) /\ ~(l1 divides M0)
           ==> th (INL l1) = pl (e0 (qcoefficient (&1) f0 l1))) /\
     (!t. prime t /\ t divides M0 /\ ~(t EXP 2 divides M0) /\
          qcoefficient (&1) f0 t = Cx(&1) ==> th (INL t) = ring_1 k) /\
     (!t. prime t /\ t divides M0 /\ ~(t EXP 2 divides M0) /\
          qcoefficient (&1) f0 t = --Cx(&1)
          ==> th (INL t) = ring_neg k (ring_1 k)) /\
     (!t. prime t /\ t EXP 2 divides M0 ==> th (INL t) = ring_0 k) /\
     (!d. th (INR d) = ring_1 k)
     ==> ia_modular_level ro M0 sp k pl th`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`M0:num`; `sp:num->bool`; `ro:B ring`; `fraction_ring (ro:B ring)`;
    `ring_fractionate (ro:B ring) {a | ring_regular ro a}`; `k:K ring`;
    `pl:B->K`; `f0:complex->complex`; `e0:complex->B`; `th:num+int->K`]
   MLJB_BASE_FRACTIONS) THEN
  ASM_REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `DVR (ro:B ring)` THEN
  SIMP_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN]);;

the_interface := ml_rt_chain_base_saved_interface;;
type_invention_error := ml_rt_chain_base_saved_tie;;
