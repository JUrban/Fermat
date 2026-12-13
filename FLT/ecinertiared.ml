(* ========================================================================= *)
(* Inertia-equivariant reduction of a Weierstrass curve after a change of    *)
(* variables to a good model over a valuation subring                        *)
(*                                                                           *)
(* One statement on the reduction map ec_vreduce of Elliptic/ecgalfrob.ml,   *)
(* the good-reduction group map of Elliptic/ecflatgood.ml, the inertia       *)
(* groups of ANT/decomposition.ml and the integral variable changes of       *)
(* FLT/ecfullkvred.ml. A curve is W = (k,a1,a2,a3,a4,a6)                     *)
(* (Elliptic/ecgroup.ml) and ec_cov W (u,r,s,t) is the curve after the       *)
(* variable change (u,r,s,t) (Elliptic/ecmorph.ml).                          *)
(* ========================================================================= *)

needs "Elliptic/ecflatgood.ml";;
needs "Elliptic/ecgalfrob.ml";;
needs "Elliptic/eczero.ml";;
needs "Elliptic/ecgalq.ml";;
needs "Elliptic/ecjinv.ml";;
needs "Elliptic/ecmorph.ml";;
needs "Elliptic/tatemod.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "FLT/ecvredtors.ml";;
needs "FLT/ecdivdeg.ml";;
needs "FLT/ecmodeleq.ml";;
needs "FLT/velu_reduction.ml";;
needs "FLT/ecpointmap.ml";;

(* ------------------------------------------------------------------------- *)
(* For fields K, M with h : K -> M, a valuation subring v of M with maximal  *)
(* ideal m and residue ring R = quotient_ring (subring_generated M v) m, a   *)
(* curve (a1,..,a6) over K and a variable change kappa = (u,r,s,t) over M    *)
(* taking (M,h a1,..,h a6) to a good model (M,b1,..,b6), all b_i in v with   *)
(* discriminant a unit of v, some theta and g satisfy: theta is a group map  *)
(* from the points over M to the points of the reduced curve (red b1,..,red  *)
(* b6) over R, red = ring_coset (subring_generated M v) m; theta P is the    *)
(* reduction ec_vreduce of ec_cov_point kappa P; theta is injective on       *)
(* n-torsion for n a unit mod m; for rho in the inertia group g rho is an    *)
(* integral variable change whose residue fixes the reduced curve, with red  *)
(* (g rho) o theta = theta o ec_map rho; and the residues of g satisfy the   *)
(* cocycle rule red g (rho o psi) = ec_cov_mul R (red g psi) (red g rho).    *)
(*                                                                           *)
(* FORM: the decomposition and inertia groups are decomposition_group /      *)
(* inertia_group on the valuation subring (subring_generated M v, m) of      *)
(* ANT/decomposition.ml; the reduction map and its cocycle are the           *)
(* existential theta and g; g rho is ec_cov_mul (ec_cov_inv (rho kappa))     *)
(* kappa; the residue maps are ring_coset (subring_generated M v) m. The     *)
(* bound Galois elements are named rho and psi (sigma, tau and phi are       *)
(* constants once the Elliptic closure is loaded).                           *)
(*                                                                           *)
(* Proof: theta is ec_vreduce o ec_cov_point kappa                           *)
(* (EC_COV_GROUP_ISOMORPHISM, EC_VREDUCE_VALUATION_HOM); torsion injectivity *)
(* is QGB_EC_COV_TORS with EC_VREDUCE_VALUATION_TORSION_INJECTIVE; g rho is  *)
(* integral by EC_COV_VREDUCE applied to the curves (M,rho b_i) and (M,b_i)  *)
(* (inr_gs, inr_gsred); equivariance moves P by EC_MAP_COV_POINT and         *)
(* inr_covpt_conj and reduces with inr_vreduce_map (inr_equiv); the cocycle  *)
(* rule is inr_covmul_hom, inr_covmul_cancel and inr_covmul_res.             *)
(* ------------------------------------------------------------------------- *)

let EC_INERTIA_EQUIVARIANT_VREDUCE_OF_COV = prove
(`!(K:A ring) (M:B ring) (h:A->B) v m a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u r s t.
   field K /\ field M /\ ring_homomorphism (K,M) h /\
   valuation_subring M v /\ maximal_ideal (subring_generated M v) m /\
   a1 IN ring_carrier K /\ a2 IN ring_carrier K /\ a3 IN ring_carrier K /\
   a4 IN ring_carrier K /\ a6 IN ring_carrier K /\
   b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
   (u,r,s,t) IN ec_covs M /\
   ec_cov (M,h a1,h a2,h a3,h a4,h a6) (u,r,s,t) = (M,b1,b2,b3,b4,b6) /\
   ring_unit (subring_generated M v) (ec_disc (M,b1,b2,b3,b4,b6))
   ==> ?theta g.
        group_homomorphism
         (ec_group (M,h a1,h a2,h a3,h a4,h a6),
          ec_group (quotient_ring (subring_generated M v) m,
                    ring_coset (subring_generated M v) m b1,
                    ring_coset (subring_generated M v) m b2,
                    ring_coset (subring_generated M v) m b3,
                    ring_coset (subring_generated M v) m b4,
                    ring_coset (subring_generated M v) m b6)) theta /\
        (!P. P IN ec_points (M,h a1,h a2,h a3,h a4,h a6)
             ==> theta P = ec_vreduce M v m (ec_cov_point M (u,r,s,t) P)) /\
        (!n P. ~(ring_of_num M n IN m) /\
               P IN ec_tors (M,h a1,h a2,h a3,h a4,h a6) n /\ theta P = NONE
               ==> P = NONE) /\
        (!rho. rho IN group_carrier
                   (inertia_group (K,M) h (subring_generated M v) m)
           ==> ?u' r' s' t'.
                 g rho = (u',r',s',t') /\
                 u' IN v /\ ring_inv M u' IN v /\ r' IN v /\ s' IN v /\ t' IN
                     v /\
                 g rho = ec_cov_mul M
                             (ec_cov_inv M (rho u,rho r,rho s,rho t)) (u,r,s,
                                 t) /\
                 ec_cov (quotient_ring (subring_generated M v) m,
                         ring_coset (subring_generated M v) m b1,
                         ring_coset (subring_generated M v) m b2,
                         ring_coset (subring_generated M v) m b3,
                         ring_coset (subring_generated M v) m b4,
                         ring_coset (subring_generated M v) m b6)
                  (ring_coset (subring_generated M v) m u',
                   ring_coset (subring_generated M v) m r',
                   ring_coset (subring_generated M v) m s',
                   ring_coset (subring_generated M v) m t') =
                 (quotient_ring (subring_generated M v) m,
                  ring_coset (subring_generated M v) m b1,
                  ring_coset (subring_generated M v) m b2,
                  ring_coset (subring_generated M v) m b3,
                  ring_coset (subring_generated M v) m b4,
                  ring_coset (subring_generated M v) m b6) /\
                 (!P. P IN ec_points (M,h a1,h a2,h a3,h a4,h a6)
                      ==> ec_cov_point (quotient_ring (subring_generated M v)
                          m)
                           (ring_coset (subring_generated M v) m u',
                            ring_coset (subring_generated M v) m r',
                            ring_coset (subring_generated M v) m s',
                            ring_coset (subring_generated M v) m t') (theta P)
                                =
                          theta (ec_map rho P))) /\
        (!rho psi u1 r1 s1 t1 u2 r2 s2 t2 u3 r3 s3 t3.
           rho IN group_carrier
              (inertia_group (K,M) h (subring_generated M v) m) /\
           psi IN group_carrier
              (inertia_group (K,M) h (subring_generated M v) m) /\
           g rho = (u1,r1,s1,t1) /\ g psi = (u2,r2,s2,t2) /\
           g (group_mul (galois_group (K,M) h) rho psi) = (u3,r3,s3,t3)
           ==> ec_cov_mul (quotient_ring (subring_generated M v) m)
                (ring_coset (subring_generated M v) m u2,
                 ring_coset (subring_generated M v) m r2,
                 ring_coset (subring_generated M v) m s2,
                 ring_coset (subring_generated M v) m t2)
                (ring_coset (subring_generated M v) m u1,
                 ring_coset (subring_generated M v) m r1,
                 ring_coset (subring_generated M v) m s1,
                 ring_coset (subring_generated M v) m t1) =
               (ring_coset (subring_generated M v) m u3,
                ring_coset (subring_generated M v) m r3,
                ring_coset (subring_generated M v) m s3,
                ring_coset (subring_generated M v) m t3))`,
  let inr_facts = prove
   (`!(K:A ring) (M:B ring) (h:A->B) v m rho.
       valuation_subring M v /\ maximal_ideal (subring_generated M v) m /\
       rho IN group_carrier (inertia_group (K,M) h (subring_generated M v) m)
       ==> rho IN group_carrier (galois_group (K,M) h) /\ IMAGE rho v = v /\
           (!x. x IN v ==> ring_sub M (rho x) x IN m)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_carrier(subring_generated M v) = (v:B->bool)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
      ASM_MESON_TAC[valuation_subring];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `K:A ring`; `M:B ring`; `v:B->bool`; `m:B->bool`]
      VALUATION_SUBRING_DECOMPOSITION_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `K:A ring`; `M:B ring`;
                   `subring_generated M v:B ring`; `m:B->bool`]
      (CONJUNCT1 INERTIA_GROUP)) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; IN_ELIM_THM; SUBSET_REFL] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `IMAGE (f:B->B) v`)) (concl th))) THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `rho:B->B`) THEN ASM_REWRITE_TAC[]) in
  let inr_vcoset = prove
   (`!(K:A ring) (M:B ring) (h:A->B) v m rho x.
       valuation_subring M v /\ maximal_ideal (subring_generated M v) m /\
       rho IN group_carrier (inertia_group (K,M) h (subring_generated M v) m)
           /\
       x IN ring_carrier M
       ==> (rho x IN v <=> x IN v) /\
           (x IN v ==> ring_coset (subring_generated M v) m (rho x) =
                       ring_coset (subring_generated M v) m x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL inr_facts) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `rho IN group_carrier(galois_group(K,M) (h:A->B))` THEN
      REWRITE_TAC[CONJUNCT1 GALOIS_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_INJECTIVE o CONJUNCT1) THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM
          th]) THEN
      REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`M:B ring`; `v:B->bool`; `m:B->bool`; `x:B`;
                     `(rho:B->B) x`] GFD_VCOSET) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER]; SIMP_TAC[]]]) in
  let inr_vreduce_map = prove
   (`!(K:A ring) (M:B ring) (h:A->B) v m rho P.
       valuation_subring M v /\ maximal_ideal (subring_generated M v) m /\
       rho IN group_carrier (inertia_group (K,M) h (subring_generated M v) m)
           /\
       (!x y. P = SOME(x,y) ==> x IN ring_carrier M /\ y IN ring_carrier M)
       ==> ec_vreduce M v m (ec_map rho P) = ec_vreduce M v m P`,
    REPEAT GEN_TAC THEN SPEC_TAC(`P:(B#B)option`,`P:(B#B)option`) THEN
    MATCH_MP_TAC option_INDUCT THEN
    REWRITE_TAC[ec_map; ec_vreduce; FORALL_PAIR_THM; option_INJ; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:B`; `y:B`]) THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`K:A ring`; `M:B ring`; `h:A->B`; `v:B->bool`; `m:B->bool`;
                   `rho:B->B`; `x:B`] inr_vcoset) THEN
    MP_TAC(ISPECL [`K:A ring`; `M:B ring`; `h:A->B`; `v:B->bool`; `m:B->bool`;
                   `rho:B->B`; `y:B`] inr_vcoset) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[]) in
  let inr_covpt_conj = prove
   (`!(f:A ring) u1 r1 s1 t1 u2 r2 s2 t2 x y.
       field f /\
       u1 IN ring_carrier f /\ ~(u1 = ring_0 f) /\ r1 IN ring_carrier f /\
       s1 IN ring_carrier f /\ t1 IN ring_carrier f /\
       u2 IN ring_carrier f /\ ~(u2 = ring_0 f) /\ r2 IN ring_carrier f /\
       s2 IN ring_carrier f /\ t2 IN ring_carrier f /\
       x IN ring_carrier f /\ y IN ring_carrier f
       ==> ec_cov_point f
            (ec_cov_mul f (ec_cov_inv f (u1,r1,s1,t1)) (u2,r2,s2,t2))
            (ec_cov_point f (u1,r1,s1,t1) (SOME(x,y))) =
           ec_cov_point f (u2,r2,s2,t2) (SOME(x,y))`,
    REWRITE_TAC[ec_cov_inv; ec_cov_mul; ec_cov_point; option_INJ; PAIR_EQ] THEN
    FIELD_TAC) in
  let inr_covmul_cancel = prove
   (`!(f:A ring) u1 r1 s1 t1 u2 r2 s2 t2 u3 r3 s3 t3.
       field f /\
       u1 IN ring_carrier f /\ ~(u1 = ring_0 f) /\ r1 IN ring_carrier f /\
       s1 IN ring_carrier f /\ t1 IN ring_carrier f /\
       u2 IN ring_carrier f /\ ~(u2 = ring_0 f) /\ r2 IN ring_carrier f /\
       s2 IN ring_carrier f /\ t2 IN ring_carrier f /\
       u3 IN ring_carrier f /\ r3 IN ring_carrier f /\
       s3 IN ring_carrier f /\ t3 IN ring_carrier f
       ==> ec_cov_mul f
            (ec_cov_mul f (ec_cov_inv f (u1,r1,s1,t1)) (u2,r2,s2,t2))
            (ec_cov_mul f (ec_cov_inv f (u2,r2,s2,t2)) (u3,r3,s3,t3)) =
           ec_cov_mul f (ec_cov_inv f (u1,r1,s1,t1)) (u3,r3,s3,t3)`,
    REWRITE_TAC[ec_cov_inv; ec_cov_mul; PAIR_EQ] THEN FIELD_TAC) in
  let inr_covmul_hom = prove
   (`!(k:A ring) (l:B ring) (h:A->B) u1 r1 s1 t1 u2 r2 s2 t2 u3 r3 s3 t3.
       field k /\ ring_homomorphism(k,l) h /\
       u1 IN ring_carrier k /\ r1 IN ring_carrier k /\
       s1 IN ring_carrier k /\ t1 IN ring_carrier k /\
       u2 IN ring_carrier k /\ r2 IN ring_carrier k /\
       s2 IN ring_carrier k /\ t2 IN ring_carrier k /\
       ec_cov_mul k (ec_cov_inv k (u1,r1,s1,t1)) (u2,r2,s2,t2) = (u3,r3,s3,t3)
       ==> ec_cov_mul l (ec_cov_inv l (h u1,h r1,h s1,h t1)) (h u2,h r2,h s2,h
           t2) =
           (h u3,h r3,h s3,h t3)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ec_cov_inv; ec_cov_mul; PAIR_EQ] THEN
    STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      let t = concl th in is_eq t && is_var(rand t) &&
      mem (fst(dest_var(rand t))) ["u3";"r3";"s3";"t3"]))) THEN
    FIRST_ASSUM(fun th -> let _ = MATCH_MP RING_HOMOMORPHISM_ADD th in
      CONV_TAC(TOP_DEPTH_CONV(RING_HOMOMORPHISM_PUSH_CONV th)) THEN
      ASM_SIMP_TAC[MATCH_MP FIELD_HOMOMORPHISM_INV
        (CONJ (ASSUME `field(k:A ring)`) th)] THEN
      CONV_TAC(TOP_DEPTH_CONV(RING_HOMOMORPHISM_PUSH_CONV th)) THEN
      REWRITE_TAC[])) in
  let inr_covmul_res = prove
   (`!(M:B ring) v m u1 r1 s1 t1 u2 r2 s2 t2 u3 r3 s3 t3.
       valuation_subring M v /\ maximal_ideal (subring_generated M v) m /\
       u1 IN v /\ r1 IN v /\ s1 IN v /\ t1 IN v /\
       u2 IN v /\ r2 IN v /\ s2 IN v /\ t2 IN v /\
       ec_cov_mul M (u1,r1,s1,t1) (u2,r2,s2,t2) = (u3,r3,s3,t3)
       ==> ec_cov_mul (quotient_ring (subring_generated M v) m)
            (ring_coset (subring_generated M v) m u1,
             ring_coset (subring_generated M v) m r1,
             ring_coset (subring_generated M v) m s1,
             ring_coset (subring_generated M v) m t1)
            (ring_coset (subring_generated M v) m u2,
             ring_coset (subring_generated M v) m r2,
             ring_coset (subring_generated M v) m s2,
             ring_coset (subring_generated M v) m t2) =
           (ring_coset (subring_generated M v) m u3,
            ring_coset (subring_generated M v) m r3,
            ring_coset (subring_generated M v) m s3,
            ring_coset (subring_generated M v) m t3)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ec_cov_mul; PAIR_EQ] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      let t = concl th in is_eq t && is_var(rand t) &&
      mem (fst(dest_var(rand t))) ["u3";"r3";"s3";"t3"]))) THEN
    MP_TAC(ISPECL [`M:B ring`; `v:B->bool`; `m:B->bool`] ZCC_VAL_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`M:B ring`; `v:B->bool`; `m:B->bool`] ZCC_RES_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_add M = ring_add (subring_generated M v) /\
      ring_mul M = ring_mul (subring_generated M v) /\
      ring_pow M = ring_pow (subring_generated M (v:B->bool))`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[FUN_EQ_THM; CONJUNCT2 SUBRING_GENERATED;
                  RING_POW_SUBRING_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(u1:B) IN ring_carrier(subring_generated M v) /\
      r1 IN ring_carrier(subring_generated M v) /\
      s1 IN ring_carrier(subring_generated M v) /\
      t1 IN ring_carrier(subring_generated M v) /\
      u2 IN ring_carrier(subring_generated M v) /\
      r2 IN ring_carrier(subring_generated M v) /\
      s2 IN ring_carrier(subring_generated M v) /\
      t2 IN ring_carrier(subring_generated M v)`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> let _ = MATCH_MP RING_HOMOMORPHISM_ADD th in
      CONV_TAC(TOP_DEPTH_CONV(RING_HOMOMORPHISM_PUSH_CONV th)) THEN
      REWRITE_TAC[])) in
  let inr_ucv_hom = prove
   (`!R S (h:A->B) a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u r s t.
       ring_homomorphism(R,S) h /\
       a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
       a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
       r IN ring_carrier R /\ s IN ring_carrier R /\ t IN ring_carrier R /\
       ring_unit R u /\
       ec_cov(R,a1,a2,a3,a4,a6) (u,r,s,t) = (R,b1,b2,b3,b4,b6)
       ==> ec_cov(S,h a1,h a2,h a3,h a4,h a6) (h u,h r,h s,h t) =
           (S,h b1,h b2,h b3,h b4,h b6)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ec_cov; PAIR_EQ] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      let t = concl th in is_eq t && is_var(rand t) &&
      mem (fst(dest_var(rand t))) ["b1";"b2";"b3";"b4";"b6"]))) THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier R` ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
    REWRITE_TAC[ring_div] THEN
    FIRST_ASSUM(fun th -> let _ = MATCH_MP RING_HOMOMORPHISM_ADD th in
      CONV_TAC(TOP_DEPTH_CONV(RING_HOMOMORPHISM_PUSH_CONV th)) THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_INV th; RING_UNIT_POW] THEN
      CONV_TAC(TOP_DEPTH_CONV(RING_HOMOMORPHISM_PUSH_CONV th)) THEN
      REWRITE_TAC[])) in
  let inr_rho_setup = prove
   (`!(K:A ring) (M:B ring) (h:A->B) v m rho.
       valuation_subring M v /\ maximal_ideal (subring_generated M v) m /\
       rho IN group_carrier (inertia_group (K,M) h (subring_generated M v) m)
       ==> ring_homomorphism(M,M) rho /\ ring_monomorphism(M,M) rho /\
           (!x. x IN ring_carrier K ==> rho(h x) = h x) /\
           (!x. x IN ring_carrier M ==> rho x IN ring_carrier M) /\
           (!x. x IN ring_carrier M ==> (rho x = ring_0 M <=> x = ring_0 M))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL inr_facts) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_isomorphism(M,M) (rho:B->B) /\
      (!x. x IN ring_carrier K ==> rho((h:A->B) x) = h x)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `rho IN group_carrier(galois_group(K,M) (h:A->B))` THEN
      REWRITE_TAC[CONJUNCT1 GALOIS_GROUP; IN_ELIM_THM; ring_automorphism] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER]; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
    DISCH_TAC THEN UNDISCH_TAC `ring_monomorphism(M,M) (rho:B->B)` THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[RING_0]) in
  let inr_gs = prove
   (`!(K:A ring) (M:B ring) (h:A->B) v m a1 a2 a3 a4 a6 b1 b2 b3 b4 b6
      u r s t rho.
       field M /\ ring_homomorphism (K,M) h /\
       valuation_subring M v /\ maximal_ideal (subring_generated M v) m /\
       a1 IN ring_carrier K /\ a2 IN ring_carrier K /\ a3 IN ring_carrier K /\
       a4 IN ring_carrier K /\ a6 IN ring_carrier K /\
       b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
       (u,r,s,t) IN ec_covs M /\
       ec_cov (M,h a1,h a2,h a3,h a4,h a6) (u,r,s,t) = (M,b1,b2,b3,b4,b6) /\
       ring_unit (subring_generated M v) (ec_disc (M,b1,b2,b3,b4,b6)) /\
       rho IN group_carrier (inertia_group (K,M) h (subring_generated M v) m)
       ==> ec_cov (M,rho b1,rho b2,rho b3,rho b4,rho b6)
            (ec_cov_mul M (ec_cov_inv M (rho u,rho r,rho s,rho t)) (u,r,s,t)) =
           (M,b1,b2,b3,b4,b6) /\
           ec_cov_mul M (ec_cov_inv M (rho u,rho r,rho s,rho t)) (u,r,s,t) IN
           ec_covs M /\
           rho b1 IN v /\ rho b2 IN v /\ rho b3 IN v /\ rho b4 IN v /\
           rho b6 IN v /\
           ring_coset (subring_generated M v) m (rho b1) =
           ring_coset (subring_generated M v) m b1 /\
           ring_coset (subring_generated M v) m (rho b2) =
           ring_coset (subring_generated M v) m b2 /\
           ring_coset (subring_generated M v) m (rho b3) =
           ring_coset (subring_generated M v) m b3 /\
           ring_coset (subring_generated M v) m (rho b4) =
           ring_coset (subring_generated M v) m b4 /\
           ring_coset (subring_generated M v) m (rho b6) =
           ring_coset (subring_generated M v) m b6`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL inr_rho_setup) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`M:B ring`; `v:B->bool`; `m:B->bool`; `b1:B`; `b2:B`;
                   `b3:B`; `b4:B`; `b6:B`] RVH_SETUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_EC_COVS]) THEN
    SUBGOAL_THEN
     `(h:A->B) a1 IN ring_carrier M /\ h a2 IN ring_carrier M /\
      h a3 IN ring_carrier M /\ h a4 IN ring_carrier M /\ h a6 IN ring_carrier
          M`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(K,M) (h:A->B)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT1 th]);
      ALL_TAC] THEN
    MAP_EVERY (fun b -> MP_TAC(ISPECL [`K:A ring`; `M:B ring`; `h:A->B`;
       `v:B->bool`; `m:B->bool`; `rho:B->B`; b] inr_vcoset))
     [`b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ec_cov (M,(h:A->B) a1,h a2,h a3,h a4,h a6) ((rho:B->B) u,rho r,rho s,rho
         t) =
      (M,rho b1,rho b2,rho b3,rho b4,rho b6)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`M:B ring`; `M:B ring`; `rho:B->B`; `(h:A->B) a1`;
        `(h:A->B) a2`; `(h:A->B) a3`; `(h:A->B) a4`; `(h:A->B) a6`;
        `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `u:B`; `r:B`; `s:B`; `t:B`]
        inr_ucv_hom) THEN
      ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    SUBGOAL_THEN `(rho (u:B),rho (r:B),rho (s:B),rho (t:B)) IN ec_covs (M:B
        ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[IN_EC_COVS]; ALL_TAC] THEN
    SUBGOAL_THEN `(u,r,s,t) IN ec_covs (M:B ring)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_EC_COVS]; ALL_TAC] THEN
    ASM_SIMP_TAC[EC_COVS_MUL; EC_COVS_INV] THEN
    MP_TAC(ISPECL [`M:B ring`; `(rho:B->B) b1`; `(rho:B->B) b2`;
      `(rho:B->B) b3`; `(rho:B->B) b4`; `(rho:B->B) b6`;
      `ec_cov_inv M (rho u,rho r,rho s,(rho:B->B) t)`; `(u:B,r:B,s:B,t:B)`]
      EC_COV_MUL) THEN
    ASM_SIMP_TAC[EC_COVS_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`M:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
      `(h:A->B) a4`; `(h:A->B) a6`; `(rho u,rho r,rho s,(rho:B->B) t)`]
      EC_COV_INV) THEN
    ASM_SIMP_TAC[]) in
  let inr_gsred = prove
   (`!(K:A ring) (M:B ring) (h:A->B) v m a1 a2 a3 a4 a6 b1 b2 b3 b4 b6
      u r s t rho.
       field M /\ ring_homomorphism (K,M) h /\
       valuation_subring M v /\ maximal_ideal (subring_generated M v) m /\
       a1 IN ring_carrier K /\ a2 IN ring_carrier K /\ a3 IN ring_carrier K /\
       a4 IN ring_carrier K /\ a6 IN ring_carrier K /\
       b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
       (u,r,s,t) IN ec_covs M /\
       ec_cov (M,h a1,h a2,h a3,h a4,h a6) (u,r,s,t) = (M,b1,b2,b3,b4,b6) /\
       ring_unit (subring_generated M v) (ec_disc (M,b1,b2,b3,b4,b6)) /\
       rho IN group_carrier (inertia_group (K,M) h (subring_generated M v) m)
       ==> ?u' r' s' t'.
            ec_cov_mul M (ec_cov_inv M (rho u,rho r,rho s,rho t)) (u,r,s,t) =
            (u',r',s',t') /\
            u' IN v /\ ring_inv M u' IN v /\ r' IN v /\ s' IN v /\ t' IN v /\
            ec_cov (quotient_ring (subring_generated M v) m,ring_coset
                (subring_generated M v) m b1,ring_coset (subring_generated M
                v) m b2,ring_coset (subring_generated M v) m b3,ring_coset
                (subring_generated M v) m b4,ring_coset (subring_generated M
                v) m b6) (ring_coset (subring_generated M v) m u',ring_coset
                (subring_generated M v) m r',ring_coset (subring_generated M
                v) m s',ring_coset (subring_generated M v) m t') =
                (quotient_ring (subring_generated M v) m,ring_coset
                (subring_generated M v) m b1,ring_coset (subring_generated M
                v) m b2,ring_coset (subring_generated M v) m b3,ring_coset
                (subring_generated M v) m b4,ring_coset (subring_generated M
                v) m b6) /\
            (!P. P IN ec_points (M,b1,b2,b3,b4,b6)
                 ==> ec_vreduce M v m (ec_uncov_point M (u',r',s',t') P) =
                     ec_uncov_point (quotient_ring (subring_generated M v) m)
                         (ring_coset (subring_generated M v) m u',ring_coset
                         (subring_generated M v) m r',ring_coset
                         (subring_generated M v) m s',ring_coset
                         (subring_generated M v) m t') (ec_vreduce M v m P))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL inr_gs) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`M:B ring`; `v:B->bool`; `m:B->bool`; `b1:B`; `b2:B`;
                   `b3:B`; `b4:B`; `b6:B`] RVH_SETUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `gs = ec_cov_mul M (ec_cov_inv M (rho u,rho r,rho s,rho t))
                      (u:B,r:B,s:B,t:B)` THEN
    SUBGOAL_THEN `?u' r' s' t'. gs = (u':B,r':B,s':B,t':B)` STRIP_ASSUME_TAC
        THENL
     [MESON_TAC[PAIR]; ALL_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MAP_EVERY EXISTS_TAC [`u':B`; `r':B`; `s':B`; `t':B`] THEN
    ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[IN_EC_COVS]) THEN
    MP_TAC(ISPECL [`M:B ring`; `v:B->bool`; `m:B->bool`; `(rho:B->B) b1`;
      `(rho:B->B) b2`; `(rho:B->B) b3`; `(rho:B->B) b4`; `(rho:B->B) b6`;
      `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `u':B`; `r':B`; `s':B`; `t':B`]
      EC_COV_VREDUCE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  let inr_equiv = prove
   (`!(K:A ring) (M:B ring) (h:A->B) v m a1 a2 a3 a4 a6 b1 b2 b3 b4 b6
      u r s t rho u' r' s' t' P.
       field M /\ ring_homomorphism (K,M) h /\
       valuation_subring M v /\ maximal_ideal (subring_generated M v) m /\
       a1 IN ring_carrier K /\ a2 IN ring_carrier K /\ a3 IN ring_carrier K /\
       a4 IN ring_carrier K /\ a6 IN ring_carrier K /\
       b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
       (u,r,s,t) IN ec_covs M /\
       ec_cov (M,h a1,h a2,h a3,h a4,h a6) (u,r,s,t) = (M,b1,b2,b3,b4,b6) /\
       ring_unit (subring_generated M v) (ec_disc (M,b1,b2,b3,b4,b6)) /\
       rho IN group_carrier (inertia_group (K,M) h (subring_generated M v) m)
           /\
       ec_cov_mul M (ec_cov_inv M (rho u,rho r,rho s,rho t)) (u,r,s,t) =
       (u',r',s',t') /\
       P IN ec_points (M,h a1,h a2,h a3,h a4,h a6)
       ==> ec_cov_point (quotient_ring (subring_generated M v) m)
            (ring_coset (subring_generated M v) m u',
             ring_coset (subring_generated M v) m r',
             ring_coset (subring_generated M v) m s',
             ring_coset (subring_generated M v) m t')
            (ec_vreduce M v m (ec_cov_point M (u,r,s,t) P)) =
           ec_vreduce M v m (ec_cov_point M (u,r,s,t) (ec_map rho P))`,
    let inr_covunc = prove
     (`!(f:B ring) u r s t P.
         field f /\ (u,r,s,t) IN ec_covs f /\
         (!x y. P = SOME(x,y) ==> x IN ring_carrier f /\ y IN ring_carrier f)
         ==> ec_cov_point f (u,r,s,t) (ec_uncov_point f (u,r,s,t) P) = P /\
             ec_uncov_point f (u,r,s,t) (ec_cov_point f (u,r,s,t) P) = P`,
      REPLICATE_TAC 5 GEN_TAC THEN
      REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; IN_EC_COVS] THEN
      REWRITE_TAC[CONJUNCT1 ec_cov_point; CONJUNCT1 ec_uncov_point] THEN
      REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
      SMT_TAC[EC_COV_UNCOV])
    and inr_ptc = prove
     (`!(f:B ring) a1 a2 a3 a4 a6 P x y.
         P IN ec_points(f,a1,a2,a3,a4,a6) /\ P = SOME(x,y)
         ==> x IN ring_carrier f /\ y IN ring_carrier f`,
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
      SIMP_TAC[IN; ec_points; ec_curve]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ASSUME `(u:B,r:B,s:B,t:B) IN ec_covs M`) THEN
    REWRITE_TAC[IN_EC_COVS] THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL inr_gsred) THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(X_CHOOSE_THEN `u0:B` (X_CHOOSE_THEN `r0:B`
      (X_CHOOSE_THEN `s0:B` (X_CHOOSE_THEN `t0:B` STRIP_ASSUME_TAC)))) THEN
    MAP_EVERY (fun w -> FIRST_X_ASSUM(SUBST_ALL_TAC o
       check (fun th -> rhs(concl th) = w)))
     [`u0:B`; `r0:B`; `s0:B`; `t0:B`] THEN
    MP_TAC(SPEC_ALL inr_gs) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_EC_COVS] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`M:B ring`; `v:B->bool`; `m:B->bool`; `b1:B`; `b2:B`;
                   `b3:B`; `b4:B`; `b6:B`] RVH_SETUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL inr_rho_setup) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(h:A->B) a1 IN ring_carrier M /\ h a2 IN ring_carrier M /\
      h a3 IN ring_carrier M /\ h a4 IN ring_carrier M /\ h a6 IN ring_carrier
          M`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(K,M) (h:A->B)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT1 th]);
      ALL_TAC] THEN
    UNDISCH_TAC `P IN ec_points(M,(h:A->B) a1,h a2,h a3,h a4,h a6)` THEN
    SPEC_TAC(`P:(B#B)option`,`P:(B#B)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
    REWRITE_TAC[CONJUNCT1 ec_cov_point; CONJUNCT1 ec_map;
                CONJUNCT1 ec_vreduce] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier M /\ (y:B) IN ring_carrier M`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[inr_ptc]; ALL_TAC] THEN
    SUBGOAL_THEN `ec_cov_point M (u,r,s,t) (SOME(x:B,y:B)) IN
                  ec_points(M,b1,b2,b3,b4,b6)` ASSUME_TAC THENL
     [REWRITE_TAC[IN] THEN
      MP_TAC(ISPECL [`M:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
        `(h:A->B) a4`; `(h:A->B) a6`; `u:B`; `r:B`; `s:B`; `t:B`; `x:B`; `y:B`]
        EC_COV_POINTS_EQ) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `SOME(x:B,y:B) IN ec_points(M,(h:A->B) a1,h a2,h a3,h a4,h
          a6)`
      THEN REWRITE_TAC[IN];
      ALL_TAC] THEN
    SUBGOAL_THEN `SOME((rho:B->B) x,rho y) IN
                  ec_points(M,(h:A->B) a1,h a2,h a3,h a4,h a6)` ASSUME_TAC
                      THENL
     [MP_TAC(ISPECL [`M:B ring`; `M:B ring`; `rho:B->B`; `(h:A->B) a1`;
        `(h:A->B) a2`; `(h:A->B) a3`; `(h:A->B) a4`; `(h:A->B) a6`;
        `SOME(x:B,y:B)`] ZCB_EC_MAP_POINTS) THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `SOME(x:B,y:B) IN ec_points(M,
          (h:A->B) a1,h a2,h a3,h a4,h a6)`
      THEN REWRITE_TAC[IN] THEN DISCH_TAC THEN ASM_SIMP_TAC[ec_map];
      ALL_TAC] THEN
    SUBGOAL_THEN `ec_cov_point M (u,r,s,t) (SOME((rho:B->B) x,rho y)) IN
                  ec_points(M,b1,b2,b3,b4,b6)` ASSUME_TAC THENL
     [REWRITE_TAC[IN] THEN
      MP_TAC(ISPECL [`M:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
        `(h:A->B) a4`; `(h:A->B) a6`; `u:B`; `r:B`; `s:B`; `t:B`;
        `(rho:B->B) x`; `(rho:B->B) y`] EC_COV_POINTS_EQ) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `SOME((rho:B->B) x,rho y) IN
                   ec_points(M,(h:A->B) a1,h a2,h a3,h a4,h a6)`
      THEN REWRITE_TAC[IN];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`M:B ring`; `M:B ring`; `rho:B->B`; `(h:A->B) a1`;
      `(h:A->B) a2`; `(h:A->B) a3`; `(h:A->B) a4`; `(h:A->B) a6`;
      `u:B`; `r:B`; `s:B`; `t:B`; `SOME(x:B,y:B)`] EC_MAP_COV_POINT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[EC_GROUP]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o SYM o REWRITE_RULE[CONJUNCT2 ec_map]) THEN
    MP_TAC(ISPECL [`M:B ring`; `(rho:B->B) u`; `(rho:B->B) r`; `(rho:B->B) s`;
      `(rho:B->B) t`; `u:B`; `r:B`; `s:B`; `t:B`; `(rho:B->B) x`;
      `(rho:B->B) y`] inr_covpt_conj) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `!x' y'. ec_map (rho:B->B)
                    (ec_cov_point M (u,r,s,t) (SOME(x:B,y:B))) = SOME(x',y')
                  ==> x' IN ring_carrier M /\ y' IN ring_carrier M`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME `ec_cov_point M (u,r,s,t) (SOME(x:B,y:B)) IN
                     ec_points(M,b1,b2,b3,b4,b6)`) THEN
      SPEC_TAC(`ec_cov_point M (u,r,s,t) (SOME(x:B,y:B))`,`Q:(B#B)option`) THEN
      REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map;
                  option_DISTINCT; option_INJ; PAIR_EQ] THEN
      ASM_SMT_TAC[inr_ptc];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`M:B ring`; `u0:B`; `r0:B`; `s0:B`; `t0:B`;
      `ec_map (rho:B->B) (ec_cov_point M (u,r,s,t) (SOME(x:B,y:B)))`]
          inr_covunc) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_EC_COVS] THEN ASM_MESON_TAC[]; ALL_TAC]
        THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`K:A ring`; `M:B ring`; `h:A->B`; `v:B->bool`; `m:B->bool`;
      `rho:B->B`; `ec_cov_point M (u,r,s,t) (SOME(x:B,y:B))`] inr_vreduce_map)
          THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[inr_ptc]; ALL_TAC]
        THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `ec_cov_point M (u,r,s,t) (SOME((rho:B->B) x,rho y))`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[CONJUNCT2 ec_map] THEN
    SUBGOAL_THEN `(v:B->bool) subring_of M` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_coset (subring_generated M v) m (u0:B) =
                    ring_0 (quotient_ring (subring_generated M v) m))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_unit (quotient_ring (subring_generated M v) m)
                      (ring_coset (subring_generated M v) m (u0:B))` MP_TAC
                          THENL
       [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `subring_generated M (v:B->bool)` THEN ASM_REWRITE_TAC[]
            THEN
        ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT];
        ASM_SIMP_TAC[FIELD_UNIT]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!Q x' y'. ec_vreduce (M:B ring) v m Q = SOME(x',y')
       ==> x' IN ring_carrier (quotient_ring (subring_generated M v) m) /\
           y' IN ring_carrier (quotient_ring (subring_generated M v) m)`
    ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_vreduce;
                  option_DISTINCT] THEN
      REPEAT GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`quotient_ring (subring_generated M v) (m:B->bool)`;
      `ring_coset (subring_generated M v) m (u0:B)`;
      `ring_coset (subring_generated M v) m (r0:B)`;
      `ring_coset (subring_generated M v) m (s0:B)`;
      `ring_coset (subring_generated M v) m (t0:B)`;
      `ec_vreduce M v m (ec_cov_point M (u,r,s,t) (SOME((rho:B->B) x,rho y)))`]
      inr_covunc) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[IN_EC_COVS] THEN ASM_MESON_TAC[]; ALL_TAC]
        THEN
    SIMP_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `(u:B,r:B,s:B,t:B) IN ec_covs M`) THEN
  REWRITE_TAC[IN_EC_COVS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:B ring`; `v:B->bool`; `m:B->bool`; `b1:B`; `b2:B`;
                 `b3:B`; `b4:B`; `b6:B`] RVH_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z:B. z IN v ==> z IN ring_carrier M` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier M /\ h a2 IN ring_carrier M /\
    h a3 IN ring_carrier M /\ h a4 IN ring_carrier M /\ h a6 IN ring_carrier M`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(K,M) (h:A->B)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT1 th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:B->B a b c d.
      w IN group_carrier (inertia_group (K:A ring,M) (h:A->B)
                          (subring_generated M v) m) /\
      ec_cov_mul M (ec_cov_inv M (w u,w r,w s,w t)) (u,r,s,t) = (a,b,c,d)
      ==> a IN v /\ ring_inv M a IN v /\ b IN v /\ c IN v /\ d IN v /\
          a IN ring_carrier M /\ ~(a = ring_0 M) /\ b IN ring_carrier M /\
          c IN ring_carrier M /\ d IN ring_carrier M`
  (LABEL_TAC "gc") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(INST [`w:B->B`,`rho:B->B`] (SPEC_ALL inr_gsred)) THEN
    MP_TAC(INST [`w:B->B`,`rho:B->B`] (SPEC_ALL inr_gs)) THEN
    ASM_REWRITE_TAC[PAIR_EQ; IN_EC_COVS] THEN SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\P. ec_vreduce M v m (ec_cov_point M (u,r,s,t) (P:(B#B)option))` THEN
  EXISTS_TAC `\rho:B->B. ec_cov_mul M (ec_cov_inv M (rho u,rho r,rho s,rho t))
                                     (u,r,s,t)` THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`ec_group(M:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
      `ec_group(M:B ring,b1,b2,b3,b4,b6)`;
      `ec_group(quotient_ring (subring_generated M v) (m:B->bool),
                ring_coset (subring_generated M v) m (b1:B),
                ring_coset (subring_generated M v) m b2,
                ring_coset (subring_generated M v) m b3,
                ring_coset (subring_generated M v) m b4,
                ring_coset (subring_generated M v) m b6)`;
      `ec_cov_point (M:B ring) (u,r,s,t)`; `ec_vreduce (M:B ring) v m`]
      GROUP_HOMOMORPHISM_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`M:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
        `(h:A->B) a4`; `(h:A->B) a6`; `u:B`; `r:B`; `s:B`; `t:B`]
        EC_COV_GROUP_ISOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM];
      MATCH_MP_TAC EC_VREDUCE_VALUATION_HOM THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`n:num`; `P:(B#B)option`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ec_cov_point M (u,r,s,t) (P:(B#B)option) IN
                  ec_tors(M,b1,b2,b3,b4,b6) n` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`M:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
        `(h:A->B) a4`; `(h:A->B) a6`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
        `u:B`; `r:B`; `s:B`; `t:B`; `n:num`] QGB_EC_COV_TORS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(NONE:(B#B)option) IN ec_tors(M,b1,b2,b3,b4,b6) n`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`M:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
                     `n:num`] EC_TORS_SUBGROUP) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`M:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`]
        EC_GROUP) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[subgroup_of] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`M:B ring`; `v:B->bool`; `m:B->bool`; `b1:B`; `b2:B`;
      `b3:B`; `b4:B`; `b6:B`; `n:num`;
      `ec_cov_point M (u,r,s,t) (P:(B#B)option)`; `NONE:(B#B)option`]
      EC_VREDUCE_VALUATION_TORSION_INJECTIVE) THEN
    ASM_REWRITE_TAC[CONJUNCT1 ec_vreduce] THEN
    SPEC_TAC(`P:(B#B)option`,`P:(B#B)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point;
                option_DISTINCT; GSYM option_DISTINCT];
    X_GEN_TAC `rho:B->B` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL inr_gsred) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u':B` (X_CHOOSE_THEN `r':B`
      (X_CHOOSE_THEN `s':B` (X_CHOOSE_THEN `t':B` STRIP_ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`u':B`; `r':B`; `s':B`; `t':B`] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
    MATCH_MP_TAC(SPEC_ALL inr_equiv) THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`rho:B->B`; `psi:B->B`; `u1:B`; `r1:B`; `s1:B`;
      `t1:B`; `u2:B`; `r2:B`; `s2:B`; `t2:B`; `u3:B`; `r3:B`; `s3:B`; `t3:B`]
    THEN REWRITE_TAC[GALOIS_GROUP; o_THM] THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL inr_rho_setup) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(INST [`psi:B->B`,`rho:B->B`] (SPEC_ALL inr_rho_setup)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "gc" (MP_TAC o SPECL [`rho:B->B`; `u1:B`; `r1:B`; `s1:B`; `t1:B`])
    THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "gc" (MP_TAC o SPECL [`psi:B->B`; `u2:B`; `r2:B`; `s2:B`; `t2:B`])
    THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `!x:B. x IN ring_carrier M
       ==> ((rho:B->B) x IN v <=> x IN v) /\
           (x IN v ==> ring_coset (subring_generated M v) m (rho x) =
                       ring_coset (subring_generated M v) m x)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MP_TAC(SPEC_ALL inr_vcoset) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`M:B ring`; `M:B ring`; `rho:B->B`; `(psi:B->B) u`;
      `(psi:B->B) r`; `(psi:B->B) s`; `(psi:B->B) t`; `u:B`; `r:B`; `s:B`;
      `t:B`; `u2:B`; `r2:B`; `s2:B`; `t2:B`] inr_covmul_hom) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`M:B ring`; `(rho:B->B)((psi:B->B) u)`;
      `(rho:B->B)((psi:B->B) r)`; `(rho:B->B)((psi:B->B) s)`;
      `(rho:B->B)((psi:B->B) t)`; `(rho:B->B) u`; `(rho:B->B) r`;
      `(rho:B->B) s`; `(rho:B->B) t`; `u:B`; `r:B`; `s:B`; `t:B`]
      inr_covmul_cancel) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`M:B ring`; `v:B->bool`; `m:B->bool`; `(rho:B->B) u2`;
      `(rho:B->B) r2`; `(rho:B->B) s2`; `(rho:B->B) t2`; `u1:B`; `r1:B`;
      `s1:B`; `t1:B`; `u3:B`; `r3:B`; `s3:B`; `t3:B`] inr_covmul_res) THEN
    ASM_SIMP_TAC[]]);;
