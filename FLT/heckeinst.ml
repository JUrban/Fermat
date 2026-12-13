(* ========================================================================= *)
(* Hecke data II: the Hecke data on the carrier H1 M H O. The generators     *)
(* T_l, U_q and the diamonds index the Hecke and diamond operators, and the  *)
(* module ML of FLT/heckedata.ml for these data is cohcarrier_ml_at,         *)
(* with the subfamilies cohcarrier_ml_sub_at. The file needs                 *)
(* FLT/cohlower.ml and FLT/heckedata.ml.                                     *)
(*                                                                           *)
(*   cohcarrier_gens, cohcarrier_op_family and                               *)
(*   COHCARRIER_OP_FAMILY_HOMOMORPHISM: the generators and the operator      *)
(*   family.                                                                 *)
(*                                                                           *)
(*   cohcarrier_ml_at, cohcarrier_ml_sub_at, MODULE_COHCARRIER_ML_AT and     *)
(*   MODULE_COHCARRIER_ML_SUB_AT: the module ML and the subfamilies.         *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

needs "FLT/cohlower.ml";;
needs "FLT/heckedata.ml";;

(* ------------------------------------------------------------------------- *)
(* The generators and the operator family. cohcarrier_gens M S: in num +     *)
(* int, INL l for the primes l outside S that do not divide M (T_l) and for  *)
(* the primes dividing M (U_q; the prime tells the two apart), and INR d for *)
(* the units d of Z/M (the diamonds). cohcarrier_op_family M H A: INL l |->  *)
(* the Hecke operator T_l, INR d |-> the diamond operator of d               *)
(* (COHCARRIER_OP_FAMILY). For M nonzero each member is a module             *)
(* endomorphism of H1 (COHCARRIER_OP_FAMILY_HOMOMORPHISM).                   *)
(* ------------------------------------------------------------------------- *)

let cohcarrier_gens = new_definition
 `cohcarrier_gens M (S:num->bool) =
        {INL l:num+int | prime l /\
                         (~(l IN S) /\ ~((l:num) divides M) \/ l
                           divides M)} UNION
        {INR d:num+int | d IN group_carrier(unit_group(integer_mod_ring M))}`;;

let cohcarrier_op_family = new_definition
 `cohcarrier_op_family M (H:int->bool) (A:B group#(R->B->B)) (g:num+int) =
        if ?l. g = INL l then cohcarrier_hecke_t M H (OUTL g) A
        else cohcarrier_diamond M H (OUTR g)`;;

let COHCARRIER_OP_FAMILY = prove
 (`!M (H:int->bool) (A:B group#(R->B->B)) l d.
        cohcarrier_op_family M H A (INL l) = cohcarrier_hecke_t M H l A /\
        cohcarrier_op_family M H A (INR d) = cohcarrier_diamond M H d`,
  REWRITE_TAC[cohcarrier_op_family; OUTL; OUTR] THEN
  MESON_TAC[distinctness "sum"; injectivity "sum"]);;

let COHCARRIER_OP_FAMILY_HOMOMORPHISM = prove
 (`!r M (H:int->bool) S (V:B group) (e:R->B->B) g.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r (V,e) /\ g IN cohcarrier_gens M S
        ==> module_homomorphism r
             (cohcarrier_h1 M H (V,e),cohcarrier_h1 M H (V,e))
             (cohcarrier_op_family M H (V,e) g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[COHCARRIER_OP_FAMILY] THENL
   [MATCH_MP_TAC COHCARRIER_HECKE_T_HOMOMORPHISM;
    MATCH_MP_TAC COHCARRIER_HECKE_T_HOMOMORPHISM;
    MATCH_MP_TAC COHCARRIER_DIAMOND_HOMOMORPHISM] THEN
  ASM_SMT_TAC[PRIME_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The module ML and the subfamilies. cohcarrier_ml_sub_at r M H k alg gs ix *)
(* thetabar: the module ML of FLT/heckedata.ml for the Hecke data on H1      *)
(* M H O (with A = O as a module over itself) given by the operators         *)
(* cohcarrier_op_family(ix g), g in gs, and the values thetabar g. When ix   *)
(* maps gs into the generators and these operators commute, it is a module   *)
(* over the localized free algebra (MODULE_COHCARRIER_ML_SUB_AT).            *)
(* cohcarrier_ml_at r M H S k alg thetabar is the case of all the            *)
(* generators, the subfamily along the identity (COHCARRIER_ML_SUB_AT_ID),   *)
(* and so a module as well (MODULE_COHCARRIER_ML_AT).                        *)
(* ------------------------------------------------------------------------- *)

let cohcarrier_ml_at = new_definition
 `cohcarrier_ml_at (r:R ring) M (H:int->bool) (S:num->bool) (k:K ring)
                   (alg:R->K) thetabar =
        cohcarrier_heckedata_ml r
         (FST(cohcarrier_h1 M H (ring_module r)),
          SND(cohcarrier_h1 M H (ring_module r)))
         (cohcarrier_gens M S) (cohcarrier_op_family M H (ring_module r))
         k alg thetabar`;;

let cohcarrier_ml_sub_at = new_definition
 `cohcarrier_ml_sub_at (r:R ring) M (H:int->bool) (k:K ring) (alg:R->K)
                       (gs:G->bool) (ix:G->num+int) thetabar =
        cohcarrier_heckedata_ml r
         (FST(cohcarrier_h1 M H (ring_module r)),
          SND(cohcarrier_h1 M H (ring_module r)))
         gs (cohcarrier_op_family M H (ring_module r) o ix)
         k alg thetabar`;;

let MODULE_COHCARRIER_ML_SUB_AT = prove
 (`!r M (H:int->bool) S (k:K ring) (alg:R->K) (gs:G->bool) ix thetabar.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        (!g. g IN gs ==> ix g IN cohcarrier_gens M S) /\
        (!g g' f. g IN gs /\ g' IN gs /\
                  f IN group_carrier(FST(cohcarrier_h1 M H (ring_module r)))
                  ==> cohcarrier_op_family M H (ring_module r) (ix g)
                        (cohcarrier_op_family M H (ring_module r) (ix g') f) =
                      cohcarrier_op_family M H (ring_module r) (ix g')
                        (cohcarrier_op_family M H (ring_module r) (ix g) f)) /\
        field k /\ ring_homomorphism (r,k) alg /\
        (!g. g IN gs ==> thetabar g IN ring_carrier k)
        ==> module (ring_localization (poly_ring r gs)
                     (ring_carrier(poly_ring r gs) DIFF
                      cohcarrier_heckedata_mtheta r gs k alg thetabar))
                   (cohcarrier_ml_sub_at r M H k alg gs ix thetabar)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cohcarrier_ml_sub_at] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `FST(cohcarrier_h1 M (H:int->bool) (ring_module(r:R ring)))`;
    `SND(cohcarrier_h1 M (H:int->bool) (ring_module(r:R ring)))`;
    `gs:G->bool`;
    `cohcarrier_op_family M (H:int->bool) (ring_module(r:R ring)) o
     (ix:G->num+int)`;
    `k:K ring`; `alg:R->K`; `thetabar:G->K`]
   MODULE_COHCARRIER_HECKEDATA_ML) THEN
  REWRITE_TAC[PAIR; o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE];
    X_GEN_TAC `g:G` THEN DISCH_TAC THEN
    REWRITE_TAC[ring_module] THEN
    MATCH_MP_TAC COHCARRIER_OP_FAMILY_HOMOMORPHISM THEN
    EXISTS_TAC `S:num->bool` THEN
    ASM_SIMP_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE]]);;

let COHCARRIER_ML_SUB_AT_ID = prove
 (`!r M (H:int->bool) S (k:K ring) (alg:R->K) thetabar.
        cohcarrier_ml_sub_at r M H k alg (cohcarrier_gens M S) I thetabar =
        cohcarrier_ml_at r M H S k alg thetabar`,
  REWRITE_TAC[cohcarrier_ml_sub_at; cohcarrier_ml_at; I_O_ID]);;

let MODULE_COHCARRIER_ML_AT = prove
 (`!r M (H:int->bool) S (k:K ring) (alg:R->K) thetabar.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        (!g g' f. g IN cohcarrier_gens M S /\ g' IN cohcarrier_gens M S /\
                  f IN group_carrier(FST(cohcarrier_h1 M H (ring_module r)))
                  ==> cohcarrier_op_family M H (ring_module r) g
                        (cohcarrier_op_family M H (ring_module r) g' f) =
                      cohcarrier_op_family M H (ring_module r) g'
                        (cohcarrier_op_family M H (ring_module r) g f)) /\
        field k /\ ring_homomorphism (r,k) alg /\
        (!g. g IN cohcarrier_gens M S ==> thetabar g IN ring_carrier k)
        ==> module (ring_localization (poly_ring r (cohcarrier_gens M S))
                     (ring_carrier(poly_ring r (cohcarrier_gens M S)) DIFF
                      cohcarrier_heckedata_mtheta r (cohcarrier_gens M S)
                        k alg thetabar))
                   (cohcarrier_ml_at r M H S k alg thetabar)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COHCARRIER_ML_SUB_AT_ID] THEN
  MATCH_MP_TAC MODULE_COHCARRIER_ML_SUB_AT THEN
  EXISTS_TAC `S:num->bool` THEN ASM_REWRITE_TAC[I_THM]);;

(* ------------------------------------------------------------------------- *)
(* Taylor-Wiles modules. cohcarrier_ml_at_ring and cohcarrier_ml_at_frac:    *)
(* the localized free algebra over which cohcarrier_ml_at is a module, and   *)
(* its fraction map. cohcarrier_tw_ml r p N Tp Q S k alg thetabar (M'_Q):    *)
(* cohcarrier_ml_at at the level cohcarrier_tw_level N Q with H =            *)
(* cohcarrier_tw_units over Tp UNION Q; a module when the level is nonzero,  *)
(* every v in Tp UNION Q divides it and the operators commute                *)
(* (MODULE_COHCARRIER_TW_ML). cohcarrier_tw_char_span ... D psi: the span of *)
(* the <d>x - psi(d)x, d in D; cohcarrier_tw_char_quotient: M'_Q modulo that *)
(* span (S'_Q and S0_Q). cohcarrier_tw_hecke_ring and                        *)
(* cohcarrier_tw_char_hecke_ring: the Hecke rings TT_Q and TT0 of the        *)
(* operators on M'_Q and on the quotient. cohcarrier_tw_free_basis ... D0 b: *)
(* D0 is a set of coset representatives of H_Q and every x of M'_Q is a      *)
(* unique combination over D0 x b of the <d>e; cohcarrier_tw_free: such D0   *)
(* and b exist.                                                              *)
(* ------------------------------------------------------------------------- *)

let cohcarrier_ml_at_ring = new_definition
 `cohcarrier_ml_at_ring (r:R ring) M (S:num->bool) (k:K ring) (alg:R->K)
                        thetabar =
    ring_localization (poly_ring r (cohcarrier_gens M S))
     (ring_carrier(poly_ring r (cohcarrier_gens M S)) DIFF
      cohcarrier_heckedata_mtheta r (cohcarrier_gens M S) k alg thetabar)`;;

let cohcarrier_ml_at_frac = new_definition
 `cohcarrier_ml_at_frac (r:R ring) M (S:num->bool) (k:K ring) (alg:R->K)
                        thetabar =
    ring_fractionate (poly_ring r (cohcarrier_gens M S))
     (ring_carrier(poly_ring r (cohcarrier_gens M S)) DIFF
      cohcarrier_heckedata_mtheta r (cohcarrier_gens M S) k alg thetabar)`;;

let cohcarrier_tw_ml = new_definition
 `cohcarrier_tw_ml (r:R ring) p N (Tp:num->bool) (Q:num->bool) (S:num->bool)
                   (k:K ring) (alg:R->K) thetabar =
    cohcarrier_ml_at r (cohcarrier_tw_level N Q)
     (cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q))
     S k alg thetabar`;;

let cohcarrier_tw_char_span = new_definition
 `cohcarrier_tw_char_span (r:R ring) p N (Tp:num->bool) (Q:num->bool)
     (S:num->bool) (k:K ring) (alg:R->K) thetabar (D:int->bool) (psi:int->R) =
    module_span (cohcarrier_ml_at_ring r (cohcarrier_tw_level N Q) S k alg
                   thetabar)
     (cohcarrier_tw_ml r p N Tp Q S k alg thetabar)
     {group_mul (FST(cohcarrier_tw_ml r p N Tp Q S k alg thetabar))
        (SND(cohcarrier_tw_ml r p N Tp Q S k alg thetabar)
          (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) S k alg thetabar
            (poly_var r (INR d))) x)
        (group_inv (FST(cohcarrier_tw_ml r p N Tp Q S k alg thetabar))
          (SND(cohcarrier_tw_ml r p N Tp Q S k alg thetabar)
            (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) S k alg
               thetabar (poly_const r (psi d))) x)) |
      d,x | d IN D /\
            x IN group_carrier(FST(cohcarrier_tw_ml r p N Tp Q S k alg
                                     thetabar))}`;;

let cohcarrier_tw_char_quotient = new_definition
 `cohcarrier_tw_char_quotient (r:R ring) p N (Tp:num->bool) (Q:num->bool)
     (S:num->bool) (k:K ring) (alg:R->K) thetabar (D:int->bool) (psi:int->R) =
    quotient_module (cohcarrier_tw_ml r p N Tp Q S k alg thetabar)
     (cohcarrier_tw_char_span r p N Tp Q S k alg thetabar D psi)`;;

let cohcarrier_tw_hecke_ring = new_definition
 `cohcarrier_tw_hecke_ring (r:R ring) p N (Tp:num->bool) (Q:num->bool)
     (S:num->bool) (k:K ring) (alg:R->K) thetabar =
    cohcarrier_heckedata_op_subalgebra
     (cohcarrier_ml_at_ring r (cohcarrier_tw_level N Q) S k alg thetabar)
     (cohcarrier_tw_ml r p N Tp Q S k alg thetabar)
     (cohcarrier_gens (cohcarrier_tw_level N Q) S)
     (\g. SND(cohcarrier_tw_ml r p N Tp Q S k alg thetabar)
           (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) S k alg thetabar
             (poly_var r g)))`;;

let cohcarrier_tw_char_hecke_ring = new_definition
 `cohcarrier_tw_char_hecke_ring (r:R ring) p N (Tp:num->bool) (Q:num->bool)
     (S:num->bool) (k:K ring) (alg:R->K) thetabar (D:int->bool) (psi:int->R) =
    cohcarrier_heckedata_op_subalgebra
     (cohcarrier_ml_at_ring r (cohcarrier_tw_level N Q) S k alg thetabar)
     (cohcarrier_tw_char_quotient r p N Tp Q S k alg thetabar D psi)
     (cohcarrier_gens (cohcarrier_tw_level N Q) S)
     (\g. SND(cohcarrier_tw_char_quotient r p N Tp Q S k alg thetabar D psi)
           (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) S k alg thetabar
             (poly_var r g)))`;;

let cohcarrier_tw_free_basis = new_definition
 `cohcarrier_tw_free_basis (r:R ring) p N (Tp:num->bool) (Q:num->bool)
     (S:num->bool) (k:K ring) (alg:R->K) thetabar (D0:int->bool) b <=>
    let U = unit_group(integer_mod_ring(cohcarrier_tw_level N Q))
    and ML = cohcarrier_tw_ml r p N Tp Q S k alg thetabar in
    FINITE D0 /\ FINITE b /\ D0 SUBSET group_carrier U /\
    (!u. u IN group_carrier U
         ==> ?!d. d IN D0 /\
                  group_mul U u (group_inv U d) IN
                  cohcarrier_tw_units p (cohcarrier_tw_level N Q)
                   (Tp UNION Q)) /\
    b SUBSET group_carrier(FST ML) /\
    (!x. x IN group_carrier(FST ML)
         ==> ?!c. EXTENSIONAL (D0 CROSS b) c /\
                  (!z. z IN D0 CROSS b ==> c z IN ring_carrier r) /\
                  x = group_sum (FST ML) (D0 CROSS b)
                       (\z. SND ML
                             (cohcarrier_ml_at_frac r
                                (cohcarrier_tw_level N Q) S k alg thetabar
                                (poly_mul r (poly_const r (c z))
                                   (poly_var r (INR (FST z)))))
                             (SND z)))`;;

let cohcarrier_tw_free = new_definition
 `cohcarrier_tw_free (r:R ring) p N (Tp:num->bool) (Q:num->bool)
     (S:num->bool) (k:K ring) (alg:R->K) thetabar <=>
    ?D0 b. cohcarrier_tw_free_basis r p N Tp Q S k alg thetabar D0 b`;;
