(* ========================================================================= *)
(* Equivariant torsion reduction of the curve of j-invariant t at every      *)
(* place of the function field over an algebraically closed field: a         *)
(* finite Galois field M over k(t) where the N-torsion of ec_ofj t is        *)
(* defined, and at each place w of M over j0, a good model b over the        *)
(* valuation ring, a residue isomorphism e, an isomorphism gamma to the      *)
(* curve (k,a1,..,a6) of j-invariant j0, the reduction theta of points and   *)
(* the action rho of the decomposition group, with the +/- alternative       *)
(* for every automorphism of (k,a1,..,a6) and faithfulness of rho.           *)
(*                                                                           *)
(* General lemmas: composita of finite Galois subfields, torsion over        *)
(* subfields, the conjugation map of covs, the good model with faithful      *)
(* inertia, 12 divides the order of the discriminant at a place with a       *)
(* unit-discriminant model, the automorphism-count cases by characteristic   *)
(* and j-invariant, the surjectivity-or-sign lemma for an antihomomorphism   *)
(* into ec_aut, and the characteristic-2 3-torsion order lemma (8 divides    *)
(* the order of t). No new definitions, overloads or infixes. Numeral        *)
(* priority: num, pinned after the needs; prioritize_real at the end, then   *)
(* the interface is restored.                                                *)
(* ========================================================================= *)

needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Library/modules.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "Library/vectorspaces.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/representations.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Elliptic/ecfrob.ml";;
needs "Elliptic/supersing.ml";;
needs "Elliptic/ecdivisor.ml";;
needs "Elliptic/velu.ml";;
needs "Elliptic/veluiso.ml";;
needs "Elliptic/kohel.ml";;
needs "Elliptic/ecdual.ml";;
needs "Elliptic/tatemod.ml";;
needs "Elliptic/frobtate.ml";;
needs "Elliptic/ecgalrep.ml";;
needs "Elliptic/diophantine.ml";;
needs "Elliptic/nfdioph.ml";;
needs "Elliptic/nfheight.ml";;
needs "Elliptic/descent2.ml";;
needs "Elliptic/mordellweil.ml";;
needs "Elliptic/nfmw.ml";;
needs "Elliptic/nfcanheight.ml";;
needs "Elliptic/mordell3.ml";;
needs "Elliptic/sylvester.ml";;
needs "Elliptic/kodaira.ml";;
needs "Elliptic/nfreduce.ml";;
needs "Elliptic/nfredgen.ml";;
needs "Elliptic/ecgalfrob.ml";;
needs "Elliptic/ectaterep.ml";;
needs "Elliptic/nftate.ml";;
needs "Elliptic/nftamagawa.ml";;
needs "Elliptic/nfminimal.ml";;
needs "Elliptic/tate.ml";;
needs "Elliptic/ecgalq.ml";;
needs "Elliptic/tategood.ml";;
needs "Elliptic/ecgalq2.ml";;
needs "Elliptic/mazur.ml";;
needs "Elliptic/mazur2.ml";;
needs "Elliptic/ecthreefive.ml";;
needs "Elliptic/eczero.ml";;
needs "Elliptic/freypkg.ml";;
needs "Elliptic/ecmultred.ml";;
needs "Elliptic/veluq.ml";;
needs "Elliptic/ecmultvelu.ml";;
needs "Algebra/powseries.ml";;
needs "Elliptic/formalgroup.ml";;
needs "Elliptic/echeightone.ml";;
needs "Elliptic/ecfrey2.ml";;
needs "Elliptic/ecmultsign.ml";;
needs "Elliptic/ecmultline.ml";;
needs "Elliptic/ecordinary.ml";;
needs "Elliptic/ecfrobdens.ml";;
needs "Elliptic/ecgalq3.ml";;
needs "Elliptic/echeighttwo.ml";;
needs "Elliptic/ecformalw.ml";;
needs "Elliptic/ectorsval.ml";;
needs "Elliptic/ecoddtame.ml";;
needs "Library/agm.ml";;
needs "Elliptic/ecdensity.ml";;
needs "Elliptic/weilisog.ml";;
needs "Elliptic/isogkernel.ml";;
needs "Elliptic/ecveluzero.ml";;
needs "Elliptic/ecgalcond.ml";;
needs "Elliptic/ecaddlaws.ml";;
needs "Elliptic/ecaddring.ml";;
needs "Library/dickson.ml";;
needs "Elliptic/ecindextwo.ml";;
needs "Elliptic/ecaddlocal.ml";;
needs "Elliptic/eclocalglobal.ml";;
needs "Algebra/hopf.ml";;
needs "Elliptic/ecflatgood.ml";;
needs "Elliptic/ecjinv.ml";;
needs "FLT/modcurve_ofj.ml";;
needs "FLT/curvecurve.ml";;
needs "FLT/curveintmodel.ml";;
needs "FLT/curvelinsys.ml";;
needs "FLT/ectorsgal.ml";;
needs "FLT/ecgoodmodel.ml";;
needs "FLT/ecautstab.ml";;
needs "FLT/ectorsred.ml";;
needs "FLT/ecinertiared.ml";;
needs "FLT/curveplacealgclosed.ml";;
needs "FLT/curvegaloiscover.ml";;
needs "Elliptic/veluquot.ml";;

let ecofjplacered_saved_interface = !the_interface;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The compositum of two finite Galois subfields is finite Galois.           *)
(* ------------------------------------------------------------------------- *)

let FINITE_GALOIS_SUBFIELDS_COMPOSITUM = prove
 (`!(h:A->B) k l e1 e2.
        field l /\
        e1 IN finite_galois_subfields(k,l) h /\
        e2 IN finite_galois_subfields(k,l) h
        ==> ring_carrier(subfield_generated l (e1 UNION e2))
            IN finite_galois_subfields(k,l) h`,
  REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                 `e1:B->bool`; `e2:B->bool`]
                GALOIS_EXTENSION_COMPOSITUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED;
               SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  SUBGOAL_THEN
   `(e1 UNION e2:B->bool) SUBSET
    ring_carrier(subfield_generated l (e1 UNION e2))`
  MP_TAC THENL
   [REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_SIMP_TAC[UNION_SUBSET; SUBFIELD_OF_IMP_SUBSET];
    ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Torsion points over a subfield whose coordinates lie in it.               *)
(* ------------------------------------------------------------------------- *)

let EC_TORS_SUBFIELD_GENERATED_SUBSET = prove
 (`!(l:B ring) s b1 b2 b3 b4 b6 (n:num).
    field l /\ s subfield_of l /\
    b1 IN s /\ b2 IN s /\ b3 IN s /\ b4 IN s /\ b6 IN s /\
    ~(ec_disc(l,b1,b2,b3,b4,b6) = ring_0 l)
    ==> ec_tors(subfield_generated l s,b1,b2,b3,b4,b6) n SUBSET
        ec_tors(l,b1,b2,b3,b4,b6) n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `subring_generated l (s:B->bool) = subfield_generated l s`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [GSYM(MATCH_MP CARRIER_SUBFIELD_GENERATED_SUBFIELD th)]) THEN
    REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `s:B->bool`; `b1:B`; `b2:B`; `b3:B`; `b4:B`;
                 `b6:B`] SSA_SUBFIELD_EC) THEN
  ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF; FIELD_SUBFIELD_GENERATED] THEN
  STRIP_TAC THEN
  REWRITE_TAC[ec_tors; SUBSET; IN_ELIM_THM] THEN
  MATCH_MP_TAC option_INDUCT THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[ec_curve]; ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Torsion over a subfield equals torsion over l when the counts agree.      *)
(* ------------------------------------------------------------------------- *)

let EC_TORS_SUBFIELD_GENERATED_EQ_OF_CARD = prove
 (`!(l:B ring) s b1 b2 b3 b4 b6 (n:num).
    algebraically_closed_field l /\ s subfield_of l /\
    b1 IN s /\ b2 IN s /\ b3 IN s /\ b4 IN s /\ b6 IN s /\
    ~(ec_disc(l,b1,b2,b3,b4,b6) = ring_0 l) /\ ~(ring_char l divides n) /\
    CARD(ec_tors(subfield_generated l s,b1,b2,b3,b4,b6) n) = n EXP 2
    ==> ec_tors(subfield_generated l s,b1,b2,b3,b4,b6) n =
        ec_tors(l,b1,b2,b3,b4,b6) n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraically_closed_field]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
                 `n:num`] EC_TORSION_CARD) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[GSYM ec_tors]] THEN
  STRIP_TAC THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
  ASM_SIMP_TAC[EC_TORS_SUBFIELD_GENERATED_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Conjugation of covs along a ring map (M2 promotion of the local let       *)
(* UCI_COV_INV_MUL_HOM of FLT/ecrathom.ml).                                  *)
(* ------------------------------------------------------------------------- *)

let EC_COV_INV_MUL_MAP = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (u:A) (r0:A) (s0:A) (t0:A)
    (u':A) (r0':A) (s0':A) (t0':A).
     field r /\ ring_homomorphism(r,k) h /\
     u IN ring_carrier r /\ r0 IN ring_carrier r /\ s0 IN ring_carrier r /\
     t0 IN ring_carrier r /\ u' IN ring_carrier r /\ r0' IN ring_carrier r /\
     s0' IN ring_carrier r /\ t0' IN ring_carrier r
     ==> (!v r1 s1 t1.
            ec_cov_inv r (u,r0,s0,t0) = (v,r1,s1,t1)
            ==> ec_cov_inv k (h u,h r0,h s0,h t0) = (h v,h r1,h s1,h t1)) /\
         (!m1 m2 m3 m4.
            ec_cov_mul r (u,r0,s0,t0) (u',r0',s0',t0') = (m1,m2,m3,m4)
            ==> ec_cov_mul k (h u,h r0,h s0,h t0) (h u',h r0',h s0',h t0') =
                (h m1,h m2,h m3,h m4))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier r ==> (h:A->B)(ring_inv r x) = ring_inv k (h x)`
  ASSUME_TAC THENL [ASM_MESON_TAC[FIELD_HOMOMORPHISM_INV]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP t th))
     [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
      RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_NEG]) THEN
  SUBGOAL_THEN `ring_inv r (u:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_INV]; ALL_TAC] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ec_cov_inv; ec_cov_mul; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  (fun (asl,w) ->
     let ok t =
       let f,args = strip_comb t in
       is_const f &&
       mem (fst(dest_const f))
           ["ring_add"; "ring_sub"; "ring_mul"; "ring_pow"; "ring_inv";
            "ring_neg"] &&
       args <> [] && hd args = `r:A ring` && type_of t = `:A` in
     let mk t = vsubst [t,`x:A`] `(x:A) IN ring_carrier (r:A ring)` in
     EVERY (map (fun t -> SUBGOAL_THEN (mk t) ASSUME_TAC THENL
                  [ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL; RING_POW;
                                RING_INV; RING_NEG];
                   ALL_TAC]) (find_terms ok w)) (asl,w)) THEN
  ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL; RING_POW; RING_INV; RING_NEG]);;

(* ------------------------------------------------------------------------- *)
(* A finite Galois field of definition of the n- and q0-torsion with a       *)
(* good model at every suitable place and faithful inertia.                  *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_GOOD_MODEL_TORSION_FAITHFUL = prove
 (`!(h:A->B) k l a1 a2 a3 a4 a6 (n:num).
    algebraic_extension(k,l) h /\ algebraically_closed_field l /\
    a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
    a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
    ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ ~(ring_char k divides n)
    ==> ?s q0.
          (q0 = 2 \/ q0 = 3) /\ ~(ring_char k divides q0) /\
          (ring_char k = 2 ==> q0 = 3) /\
          s IN finite_galois_subfields(k,l) h /\
          FINITE(ec_tors(subfield_generated l s,h a1,h a2,h a3,h a4,h a6) n) /\
          CARD(ec_tors(subfield_generated l s,h a1,h a2,h a3,h a4,h a6) n) =
          n EXP 2 /\
          FINITE(ec_tors(subfield_generated l s,h a1,h a2,h a3,h a4,h a6) q0) /\
          CARD(ec_tors(subfield_generated l s,h a1,h a2,h a3,h a4,h a6) q0) =
          q0 EXP 2 /\
          !v q.
                                valuation_subring (subfield_generated l s) v /\
                maximal_ideal (subring_generated (subfield_generated l s) v) q
                    /\
                ring_inv l (ring_of_num l q0) IN v /\
                h(ec_jinv(k,a1,a2,a3,a4,a6)) IN v
                ==> ?u r z t b1 b2 b3 b4 b6.
                      (u,r,z,t) IN ec_covs(subfield_generated l s) /\
                      ec_cov(subfield_generated l s,h a1,h a2,h a3,h a4,h a6)
                            (u,r,z,t) =
                      (subfield_generated l s,b1,b2,b3,b4,b6) /\
                      b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
                      ~(ec_disc(subfield_generated l s,b1,b2,b3,b4,b6) =
                        ring_0 l) /\
                      ring_inv l (ec_disc(subfield_generated l s,b1,b2,b3,b4,
                          b6))
                      IN v /\
                      !g. g IN group_carrier
                                (inertia_group(k,subfield_generated l s) h
                                  (subring_generated (subfield_generated l s) v)
                                  q) /\
                          (!P. P IN ec_tors(subfield_generated l s,h a1,h a2,
                                            h a3,h a4,h a6) q0
                               ==> ec_map g P = P) /\
                          (!P. P IN ec_tors(subfield_generated l s,h a1,h a2,
                                            h a3,h a4,h a6) n
                               ==> ec_map g P = P) /\
                          (?u1 r1 z1 t1.
                             ec_cov_mul (subfield_generated l s)
                               (ec_cov_inv (subfield_generated l s)
                                 (g u,g r,g z,g t)) (u,r,z,t) = (u1,r1,z1,t1) /\
                             u1 IN v /\ ring_inv l u1 IN v /\
                             r1 IN v /\ z1 IN v /\ t1 IN v /\
                             ring_sub l u1 (ring_1 l) IN q /\
                             r1 IN q /\ z1 IN q /\ t1 IN q)
                          ==> !x. x IN s ==> g x = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `ring_char(l:B ring) = ring_char(k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `?q0 e3. (q0 = 2 \/ q0 = 3) /\ ~(ring_char(k:A ring) divides q0)
    /\
       (ring_char k = 2 ==> q0 = 3) /\ e3 IN finite_galois_subfields(k,l)
         (h:A->B) /\
       !m v q.
                  m subfield_of l /\ e3 SUBSET m /\
                  valuation_subring (subfield_generated l m) v /\
                  maximal_ideal (subring_generated (subfield_generated l m) v) q
                      /\
                  ring_inv l (ring_of_num l q0) IN v /\
                  h(ec_jinv(k,a1,a2,a3,a4,a6)) IN v
                  ==> ?u r z t b1 b2 b3 b4 b6.
                        (u,r,z,t) IN ec_covs(subfield_generated l m) /\
                        ec_cov(subfield_generated l m,h a1,h a2,h a3,h a4,h a6)
                              (u,r,z,t) =
                        (subfield_generated l m,b1,b2,b3,b4,b6) /\
                        b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
                        ~(ec_disc(subfield_generated l m,b1,b2,b3,b4,b6) =
                          ring_0 l) /\
                        ring_inv l (ec_disc(subfield_generated l m,b1,b2,b3,b4,
                            b6))
                        IN v /\
                        !g. g IN group_carrier
                                  (inertia_group(k,subfield_generated l m) h
                                    (subring_generated (subfield_generated l m)
                                      v)
                                    q) /\
                            (!P. P IN ec_tors(subfield_generated l m,h a1,h a2,
                                              h a3,h a4,h a6) q0
                                 ==> ec_map g P = P) /\
                            (?u1 r1 z1 t1.
                               ec_cov_mul (subfield_generated l m)
                                 (ec_cov_inv (subfield_generated l m)
                                   (g u,g r,g z,g t)) (u,r,z,t) = (u1,r1,z1,t1)
                                     /\
                               u1 IN v /\ ring_inv l u1 IN v /\
                               r1 IN v /\ z1 IN v /\ t1 IN v /\
                               ring_sub l u1 (ring_1 l) IN q /\
                               r1 IN q /\ z1 IN q /\ t1 IN q)
                            ==> !x. x IN e3 ==> g x = x` (X_CHOOSE_THEN `q0:num`
      (X_CHOOSE_THEN `e3:B->bool` (MAP_EVERY ASSUME_TAC o CONJUNCTS))) THENL
   [ASM_CASES_TAC `ring_char(k:A ring) = 2` THENL
       [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `a1:A`; `a2:A`; `a3:A`;
                       `a4:A`; `a6:A`]
                         EC_GALOIS_GOOD_MODEL_INERTIA_FAITHFUL_THREE) THEN
        ASM_REWRITE_TAC[ARITH_EQ] THEN
        DISCH_THEN(X_CHOOSE_THEN `e3:B->bool` STRIP_ASSUME_TAC) THEN
        MAP_EVERY EXISTS_TAC [`3`; `e3:B->bool`] THEN
        ASM_REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
        MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `a1:A`; `a2:A`; `a3:A`;
                       `a4:A`; `a6:A`]
                         EC_GALOIS_GOOD_MODEL_INERTIA_FAITHFUL_TWO) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `e3:B->bool` STRIP_ASSUME_TAC) THEN
        MAP_EVERY EXISTS_TAC [`2`; `e3:B->bool`] THEN
        ASM_REWRITE_TAC[ARITH_EQ] THEN
        MP_TAC(ISPEC `k:A ring` INTEGRAL_DOMAIN_CHAR) THEN
        ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THENL
         [ASM_REWRITE_TAC[DIVIDES_ZERO] THEN CONV_TAC NUM_REDUCE_CONV;
          ASM_SMT_TAC[DIVIDES_PRIME_PRIME; PRIME_2]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `n:num`] EC_TORSION_FIELD_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e1:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `q0:num`] EC_TORSION_FIELD_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e2:B->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(e1:B->bool) subfield_of l /\ IMAGE (h:A->B) (ring_carrier k) SUBSET e1 /\
      (e2:B->bool) subfield_of l /\ IMAGE h (ring_carrier k) SUBSET e2 /\
      (e3:B->bool) subfield_of l /\ IMAGE h (ring_carrier k) SUBSET e3`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ec_disc(l,(h:A->B) a1,h a2,h a3,h a4,h a6) = ring_0 l)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[EC_DISC_MAP; RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      REWRITE_TAC[ring_homomorphism] THEN STRIP_TAC THEN
      DISCH_TAC THEN UNDISCH_TAC `~(ec_disc(k:A ring,a1,a2,a3,a4,a6) = ring_0
        k)` THEN
      REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[EC_INVARIANTS_IN_CARRIER; RING_0];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `ec_tors(subfield_generated l e1,(h:A->B) a1,h a2,h a3,h a4,h a6) n =
      ec_tors(l,h a1,h a2,h a3,h a4,h a6) n /\
      ec_tors(subfield_generated l e2,h a1,h a2,h a3,h a4,h a6) q0 =
      ec_tors(l,h a1,h a2,h a3,h a4,h a6) q0`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC EC_TORS_SUBFIELD_GENERATED_EQ_OF_CARD THEN
      ASM_REWRITE_TAC[ec_tors] THEN ASM SET_TAC[];
      ALL_TAC] THEN
  ABBREV_TAC
     `s = ring_carrier(subfield_generated l
            (ring_carrier(subfield_generated l ((e1:B->bool) UNION e2)) UNION
             e3))` THEN
    SUBGOAL_THEN `(s:B->bool) IN finite_galois_subfields(k,l) (h:A->B)`
    ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN
      REPEAT(MATCH_MP_TAC FINITE_GALOIS_SUBFIELDS_COMPOSITUM THEN
             ASM_REWRITE_TAC[]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(e1 UNION e2:B->bool) SUBSET
      ring_carrier(subfield_generated l (e1 UNION e2))`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      ASM_SIMP_TAC[UNION_SUBSET; SUBFIELD_OF_IMP_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(ring_carrier(subfield_generated l (e1 UNION e2)) UNION e3:B->bool)
      SUBSET s`
    ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      ASM_SIMP_TAC[UNION_SUBSET; SUBFIELD_OF_IMP_SUBSET;
                   SUBFIELD_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(e1:B->bool) SUBSET s /\ e2 SUBSET s /\ e3 SUBSET s /\ s subfield_of l`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM SET_TAC[]; ASM SET_TAC[]; ASM SET_TAC[];
        ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS]];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `(!x y. SOME(x,y) IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) n
             ==> x IN e1 /\ y IN e1) /\
      (!x y. SOME(x,y) IN ec_tors(l,h a1,h a2,h a3,h a4,h a6) q0
             ==> x IN e2 /\ y IN e2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REPEAT GEN_TAC THENL
       [UNDISCH_TAC
         `ec_tors(subfield_generated l e1,(h:A->B) a1,h a2,h a3,h a4,h a6) n =
          ec_tors(l,h a1,h a2,h a3,h a4,h a6) n`;
        UNDISCH_TAC
         `ec_tors(subfield_generated l e2,(h:A->B) a1,h a2,h a3,h a4,h a6) q0 =
          ec_tors(l,h a1,h a2,h a3,h a4,h a6) q0`] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[ec_tors; IN_ELIM_THM; ec_curve] THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_tors(subfield_generated l s,(h:A->B) a1,h a2,h a3,h a4,h a6) n =
      ec_tors(l,h a1,h a2,h a3,h a4,h a6) n /\
      ec_tors(subfield_generated l s,h a1,h a2,h a3,h a4,h a6) q0 =
      ec_tors(l,h a1,h a2,h a3,h a4,h a6) q0`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC EC_TORS_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET ring_carrier l /\
                  (!x. x IN ring_carrier k ==> (h:A->B) x IN s)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET]; ASM SET_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`s:B->bool`; `q0:num`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                     `(h:A->B) a4`; `(h:A->B) a6`; `n:num`] EC_TORSION_CARD)
                       THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ec_tors] THEN SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                     `(h:A->B) a4`; `(h:A->B) a6`; `n:num`] EC_TORSION_CARD)
                       THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ec_tors] THEN SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                     `(h:A->B) a4`; `(h:A->B) a6`; `q0:num`] EC_TORSION_CARD)
                       THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ec_tors] THEN SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                     `(h:A->B) a4`; `(h:A->B) a6`; `q0:num`] EC_TORSION_CARD)
                       THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ec_tors] THEN SIMP_TAC[];
      ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `q:B->bool`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`s:B->bool`; `v:B->bool`; `q:B->bool`]) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:B->B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x. x IN e3 ==> (g:B->B) x = x` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:B->B) IN group_carrier(galois_group(k:A
      ring,subfield_generated l s) (h:A->B))`
    ASSUME_TAC THENL [ASM_SMT_TAC[QGD_INERTIA_GALOIS]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN e1 ==> (g:B->B) x = x` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (s:B->bool)`;
                     `e1:B->bool`] GALOIS_GROUP_RESTRICTION_FINITE_GALOIS) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS]; ALL_TAC] THEN
        REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN
        ASM_SIMP_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ;
                     SUBFIELD_GENERATED_IDEMPOT_GEN;
                     CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
        UNDISCH_TAC `(e1:B->bool) IN finite_galois_subfields(k,l) (h:A->B)` THEN
        SIMP_TAC[IN_FINITE_GALOIS_SUBFIELDS];
        ALL_TAC] THEN
    SUBGOAL_THEN `subfield_generated (subfield_generated l s) (e1:B->bool) =
                    subfield_generated l e1` SUBST1_TAC THENL
       [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
        ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[group_epimorphism; group_homomorphism; SUBSET;
        FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `g:B->B` o CONJUNCT1 o CONJUNCT1) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN
       `!P. P IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) n
            ==> ec_map (\x. if x IN e1 then (g:B->B) x else x) P = P`
      ASSUME_TAC THENL
       [MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[ec_map; FORALL_PAIR_THM]
         THEN
        MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN DISCH_TAC THEN
        FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `y:B`] o
          check (fun th -> free_in `e1:B->bool` (concl th) &&
                           free_in `n:num` (concl th) && is_forall (concl th)))
                             THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o SPEC `SOME(x:B,y:B)` o
          check (fun th -> free_in `g:B->B` (concl th) &&
                           free_in `n:num` (concl th) && is_forall (concl th)))
                             THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[ec_map]];
        ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(\x. if x IN e1 then (g:B->B) x else x)` o
        check (fun th -> is_forall(concl th) &&
                         free_in `subfield_generated l (e1:B->bool)` (concl th)
                           &&
                         free_in `n:num` (concl th))) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          UNDISCH_TAC
           `ec_tors(subfield_generated l e1,(h:A->B) a1,h a2,h a3,h a4,h a6) n =
            ec_tors(l,h a1,h a2,h a3,h a4,h a6) n` THEN
          DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      DISCH_THEN(fun th -> X_GEN_TAC `x:B` THEN DISCH_TAC THEN
                           MP_TAC(BETA_RULE(SPEC `x:B` th))) THEN
      ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN e2 ==> (g:B->B) x = x` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (s:B->bool)`;
                     `e2:B->bool`] GALOIS_GROUP_RESTRICTION_FINITE_GALOIS) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS]; ALL_TAC] THEN
        REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN
        ASM_SIMP_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ;
                     SUBFIELD_GENERATED_IDEMPOT_GEN;
                     CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
        UNDISCH_TAC `(e2:B->bool) IN finite_galois_subfields(k,l) (h:A->B)` THEN
        SIMP_TAC[IN_FINITE_GALOIS_SUBFIELDS];
        ALL_TAC] THEN
    SUBGOAL_THEN `subfield_generated (subfield_generated l s) (e2:B->bool) =
                    subfield_generated l e2` SUBST1_TAC THENL
       [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
        ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[group_epimorphism; group_homomorphism; SUBSET;
        FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `g:B->B` o CONJUNCT1 o CONJUNCT1) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN
       `!P. P IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) q0
            ==> ec_map (\x. if x IN e2 then (g:B->B) x else x) P = P`
      ASSUME_TAC THENL
       [MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[ec_map; FORALL_PAIR_THM]
         THEN
        MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN DISCH_TAC THEN
        FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `y:B`] o
          check (fun th -> free_in `e2:B->bool` (concl th) &&
                           free_in `q0:num` (concl th) && is_forall (concl
                             th))) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o SPEC `SOME(x:B,y:B)` o
          check (fun th -> free_in `g:B->B` (concl th) &&
                           free_in `q0:num` (concl th) && is_forall (concl
                             th))) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[ec_map]];
        ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(\x. if x IN e2 then (g:B->B) x else x)` o
        check (fun th -> is_forall(concl th) &&
                         free_in `subfield_generated l (e2:B->bool)` (concl th)
                           &&
                         free_in `q0:num` (concl th))) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          UNDISCH_TAC
           `ec_tors(subfield_generated l e2,(h:A->B) a1,h a2,h a3,h a4,h a6) q0
             =
            ec_tors(l,h a1,h a2,h a3,h a4,h a6) q0` THEN
          DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      DISCH_THEN(fun th -> X_GEN_TAC `x:B` THEN DISCH_TAC THEN
                           MP_TAC(BETA_RULE(SPEC `x:B` th))) THEN
      ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `{x | x IN s /\ (g:B->B) x = x} subfield_of l` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated l (s:B->bool)`; `g:B->B`]
        SUBFIELD_OF_FIXPOINTS) THEN
      ANTS_TAC THENL
       [MP_TAC(ISPECL [`l:B ring`; `s:B->bool`] FIELD_SUBFIELD_GENERATED) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_AUTOMORPHISM_IMP_ENDOMORPHISM THEN
        UNDISCH_TAC `(g:B->B) IN group_carrier(galois_group(k:A ring,
                       subfield_generated l s) (h:A->B))` THEN
        SIMP_TAC[IN_GALOIS_GROUP];
        MP_TAC(ISPECL [`l:B ring`; `s:B->bool`]
          CARRIER_SUBFIELD_GENERATED_SUBFIELD) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MP_TAC(ISPECL [`l:B ring`; `{x | x IN s /\ (g:B->B) x = x}`;
                       `s:B->bool`] SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ)
                         THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN MESON_TAC[]];
      ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `{x | x IN s /\ (g:B->B) x = x}`;
                   `e1 UNION e2:B->bool`]
      SUBFIELD_GENERATED_MINIMAL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(e1:B->bool) SUBSET s`; `(e2:B->bool) SUBSET s`;
          `!x. x IN e1 ==> (g:B->B) x = x`; `!x. x IN e2 ==> (g:B->B) x = x`]
        THEN SET_TAC[];
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `{x | x IN s /\ (g:B->B) x = x}`;
                   `ring_carrier(subfield_generated l (e1 UNION e2:B->bool))
                    UNION e3`]
      SUBFIELD_GENERATED_MINIMAL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`ring_carrier(subfield_generated l (e1 UNION e2:B->bool)) SUBSET
           {x | x IN s /\ (g:B->B) x = x}`;
          `(e3:B->bool) SUBSET s`; `!x. x IN e3 ==> (g:B->B) x = x`]
        THEN SET_TAC[];
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A model with unit discriminant at a place: 12 divides the order of        *)
(* the discriminant.                                                         *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_EC_DISC_GOOD_MODEL = prove
 (`!k (L:B ring) (h:A->B) w a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
    curve_place (k,L) h w /\ field L /\
    a1 IN ring_carrier L /\ a2 IN ring_carrier L /\ a3 IN ring_carrier L /\
    a4 IN ring_carrier L /\ a6 IN ring_carrier L /\
    (u,r,s,t) IN ec_covs L /\
    ec_cov(L,a1,a2,a3,a4,a6) (u,r,s,t) = (L,b1,b2,b3,b4,b6) /\
    ~(ec_disc(L,b1,b2,b3,b4,b6) = ring_0 L) /\
    ec_disc(L,b1,b2,b3,b4,b6) IN w /\
    ring_inv L (ec_disc(L,b1,b2,b3,b4,b6)) IN w
    ==> &12 divides curve_ord L w (ec_disc(L,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_EC_COVS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`;
                 `u:B`; `r:B`; `s:B`; `t:B`] EC_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_disc(L,a1,a2,a3,a4,a6) IN ring_carrier L /\
                ec_disc(L,b1,b2,b3,b4,b6) IN ring_carrier L /\
                ring_pow L (u:B) 12 IN ring_carrier L /\
                ~(ring_pow L (u:B) 12 = ring_0 L)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_INVARIANTS_IN_CARRIER; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    ASM_REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; RING_POW; EC_INVARIANTS_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_disc(L,a1,a2,a3,a4,a6) =
                ring_mul L (ec_disc(L,b1,b2,b3,b4,b6)) (ring_pow L (u:B) 12)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; FIELD_MUL_LINV; RING_INV; RING_MUL_RID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    lhs(concl th) = `ec_disc(L:B ring,b1,b2,b3,b4,b6)`)) THEN
  SUBGOAL_THEN `curve_ord (L:B ring) w (ec_disc(L,b1,b2,b3,b4,b6)) = &0`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_UNIT_ORD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `L:B ring`; `h:A->B`; `w:B->bool`;
                 `ec_disc(L:B ring,b1,b2,b3,b4,b6)`; `ring_pow L (u:B) 12`]
    CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `L:B ring`; `h:A->B`; `w:B->bool`; `u:B`;
                 `12`] CURVE_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The automorphism count of a curve over an algebraically closed field      *)
(* against a ramification index e, from 12 | 2x + 9y by cases.               *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_CARD_LE_ORD_CASES = prove
 (`!k a1 a2 a3 a4 a6:A (e:num) (x:int) (y:int).
    algebraically_closed_field k /\ a1 IN ring_carrier k /\
    a2 IN ring_carrier k /\ a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
    a6 IN ring_carrier k /\ ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
    0 < e /\ &12 divides (&2 * x + &9 * y) /\
    (ec_jinv(k,a1,a2,a3,a4,a6) = ring_0 k /\ ~(ring_char k = 2) /\
     ~(ring_char k = 3) ==> x = &e /\ y = &0) /\
    (ec_jinv(k,a1,a2,a3,a4,a6) = ring_of_num k 1728 /\ ~(ring_char k = 2) /\
     ~(ring_char k = 3) ==> x = &0 /\ y = &e) /\
    (ec_jinv(k,a1,a2,a3,a4,a6) = ring_0 k /\
     (ring_char k = 2 \/ ring_char k = 3) ==> x = &e /\ y = &e) /\
    (ec_jinv(k,a1,a2,a3,a4,a6) = ring_0 k /\ ring_char k = 2 ==> 8 divides e)
    ==> FINITE(ec_aut(k,a1,a2,a3,a4,a6)) /\
        (CARD(ec_aut(k,a1,a2,a3,a4,a6)) <= e \/
         CARD(ec_aut(k,a1,a2,a3,a4,a6)) <= 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC `ring_char(k:A ring) = 2 \/ ring_char k = 3` THENL
   [ASM_CASES_TAC `ec_jinv(k:A ring,a1,a2,a3,a4,a6) = ring_0 k` THENL
     [SUBGOAL_THEN `12 divides e` ASSUME_TAC THENL
       [UNDISCH_TAC `&12 divides (&2 * x + &9 * y:int)` THEN
        SUBGOAL_THEN `x:int = &e /\ y:int = &e` (CONJUNCTS_THEN SUBST1_TAC)
        THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[num_divides; int_divides] THEN
        DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
        EXISTS_TAC `&11 * d - &10 * &e:int` THEN ASM_INT_ARITH_TAC;
        ALL_TAC] THEN
      FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
       [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
         EC_AUT_CHAR2_0_CARD) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        DISJ1_TAC THEN
        SUBGOAL_THEN `8 divides e` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `24 divides e` MP_TAC THENL
         [UNDISCH_TAC `12 divides e` THEN UNDISCH_TAC `8 divides e` THEN
          REWRITE_TAC[num_divides; int_divides] THEN
          DISCH_THEN(X_CHOOSE_TAC `a:int`) THEN
          DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
          EXISTS_TAC `a - b:int` THEN ASM_INT_ARITH_TAC;
          ALL_TAC] THEN
        DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
        MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
          EC_AUT_CHAR3_0_CARD) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        DISJ1_TAC THEN UNDISCH_TAC `12 divides e` THEN
        DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC];
      MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_AUT_CHAR23_CARD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC];
    RULE_ASSUM_TAC(REWRITE_RULE[DE_MORGAN_THM]) THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_AUT_CARD_JWIDTH) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `ec_jinv(k:A ring,a1,a2,a3,a4,a6) = ring_0 k` THENL
     [ASM_SIMP_TAC[EC_JWIDTH_ZERO] THEN DISJ1_TAC THEN
      SUBGOAL_THEN `6 divides e` MP_TAC THENL
       [UNDISCH_TAC `&12 divides (&2 * x + &9 * y:int)` THEN
        SUBGOAL_THEN `x:int = &e /\ y:int = &0` (CONJUNCTS_THEN SUBST1_TAC)
        THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[num_divides; int_divides] THEN
        DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
        EXISTS_TAC `d:int` THEN ASM_INT_ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `ec_jinv(k:A ring,a1,a2,a3,a4,a6) = ring_of_num k 1728` THENL
     [ASM_SIMP_TAC[EC_JWIDTH_1728] THEN DISJ1_TAC THEN
      SUBGOAL_THEN `4 divides e` MP_TAC THENL
       [UNDISCH_TAC `&12 divides (&2 * x + &9 * y:int)` THEN
        SUBGOAL_THEN `x:int = &0 /\ y:int = &e` (CONJUNCTS_THEN SUBST1_TAC)
        THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[num_divides; int_divides] THEN
        DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
        EXISTS_TAC `&e - d:int` THEN ASM_INT_ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[EC_JWIDTH_GENERIC] THEN ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* An antihomomorphism with trivial kernel into ec_aut, with                 *)
(* CARD ec_aut <= CARD G or <= 2, reaches every c up to the sign [-1].       *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_ANTIHOM_SURJ_OR_SIGN = prove
 (`!k a1 a2 a3 a4 a6:A (G:G group) (rho:G->A#A#A#A).
    field k /\ a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
    a3 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
    ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
    FINITE(group_carrier G) /\ FINITE(ec_aut(k,a1,a2,a3,a4,a6)) /\
    (!g. g IN group_carrier G ==> rho g IN ec_aut(k,a1,a2,a3,a4,a6)) /\
    (!g g'. g IN group_carrier G /\ g' IN group_carrier G
            ==> rho(group_mul G g g') = ec_cov_mul k (rho g') (rho g)) /\
    (!g. g IN group_carrier G /\ rho g = (ring_1 k,ring_0 k,ring_0 k,ring_0 k)
         ==> g = group_id G) /\
    (CARD(ec_aut(k,a1,a2,a3,a4,a6)) <= CARD(group_carrier G) \/
     CARD(ec_aut(k,a1,a2,a3,a4,a6)) <= 2)
    ==> !c. c IN ec_aut(k,a1,a2,a3,a4,a6)
            ==> (?g. g IN group_carrier G /\ rho g = c) \/
                c = (ring_1 k,ring_0 k,ring_0 k,ring_0 k) \/
                c = (ring_neg k (ring_1 k),ring_0 k,ring_neg k a1,
                     ring_neg k a3)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_AUT_GROUP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!g g'. g IN group_carrier G /\ g' IN group_carrier G /\
                       (rho:G->A#A#A#A) g = rho g' ==> g = g'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ABBREV_TAC `x = group_mul G (g:G) (group_inv G g')` THEN
    SUBGOAL_THEN `(x:G) IN group_carrier G /\ group_mul G x g' = g`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC;
                   GROUP_MUL_LINV; GROUP_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN `x:G = group_id G` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(rho:G->A#A#A#A) x = group_id(ec_aut_group(k,a1,a2,a3,a4,a6))`
      MP_TAC THENL
       [MATCH_MP_TAC GROUP_RID_UNIQUE THEN
        EXISTS_TAC `(rho:G->A#A#A#A) g'` THEN ASM_SIMP_TAC[] THEN
        ASM_SMT_TAC[];
        ASM_REWRITE_TAC[]];
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        concl th = `x:G = group_id G`)) THEN
      MP_TAC(ISPECL [`G:G group`; `g':G`] GROUP_MUL_LID) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `c:A#A#A#A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [DISJ1_TAC THEN
    SUBGOAL_THEN `IMAGE (rho:G->A#A#A#A) (group_carrier G) =
                  ec_aut(k,a1,a2,a3,a4,a6)` MP_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CARD_SUBSET THEN ASM SET_TAC[];
        MP_TAC(ISPECL [`rho:G->A#A#A#A`; `group_carrier(G:G group)`]
          CARD_IMAGE_INJ) THEN
        ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(MP_TAC o SYM) THEN ASM SET_TAC[]];
    DISJ2_TAC THEN
    SUBGOAL_THEN
     `(ring_1 k,ring_0 k,ring_0 k,ring_0 k) IN ec_aut(k:A ring,a1,a2,a3,a4,a6)
       /\
      (ring_neg k (ring_1 k),ring_0 k,ring_neg k a1,ring_neg k a3) IN
        ec_aut(k,a1,a2,a3,a4,a6) /\
      ~((ring_1 k,ring_0 k,ring_0 k,ring_0 k) =
        (ring_neg k (ring_1 k),ring_0 k,ring_neg k a1,ring_neg k a3))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[GROUP_ID];
        REWRITE_TAC[IN_EC_AUT; IN_EC_COVS] THEN
        ASM_SIMP_TAC[EC_COV_NEG_ONE_EQ_SELF; RING_NEG; RING_1; RING_0] THEN
        ASM_SIMP_TAC[RING_NEG_EQ_0; RING_1; FIELD_NONTRIVIAL];
        REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
        UNDISCH_TAC `~(ec_disc(k:A ring,a1,a2,a3,a4,a6) = ring_0 k)` THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC EC_DISC_CHAR2_DEGENERATE THEN
        ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
         [SUBST1_TAC(ARITH_RULE `2 = 1 + 1`) THEN
          REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
          FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
          THEN ASM_SIMP_TAC[RING_ADD_RNEG; RING_1];
          ASM_SMT_TAC[RING_NEG_EQ_0];
          ASM_SMT_TAC[RING_NEG_EQ_0]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_aut(k,a1,a2,a3,a4,a6) =
      {(ring_1 k,ring_0 k,ring_0 k,ring_0 k),
       (ring_neg k (ring_1 k),ring_0 k,ring_neg k a1,ring_neg k (a3:A))}`
    MP_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CARD_SUBSET THEN ASM SET_TAC[];
        ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                     NOT_IN_EMPTY] THEN
        ASM_ARITH_TAC];
      DISCH_THEN(fun th -> UNDISCH_TAC `(c:A#A#A#A) IN ec_aut(k,a1,a2,a3,a4,a6)`
        THEN REWRITE_TAC[th; IN_INSERT; NOT_IN_EMPTY])]]);;

(* ------------------------------------------------------------------------- *)
(* Characteristic 2: a 3-torsion point of the curve of j-invariant t         *)
(* gives 8 | ord t at a place where t is not a unit.                         *)
(* ------------------------------------------------------------------------- *)

let EC_OFJ_CHAR2_TORSION3_ORD_DIVIDES = prove
 (`!k (L:B ring) (h:A->B) w t x0 y0.
    curve_place (k,L) h w /\ ring_char L = 2 /\
    t IN ring_carrier L /\ ~(t = ring_0 L) /\ &0 < curve_ord L w t /\
    SOME(x0,y0) IN ec_tors(ec_ofj_generic L t) 3
    ==> &8 divides curve_ord L w t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `ring_of_num L 1728 = ring_0 (L:B ring) /\
                ring_of_num L 36 = ring_0 L`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN CONJ_TAC THEN CONV_TAC DIVIDES_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_ofj_generic L t =
                (L,t,ring_0 L,ring_0 L,ring_0 L,ring_pow L (t:B) 5)`
  SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[ec_ofj_generic; PAIR_EQ] THEN
    ASM_SIMP_TAC[RING_SUB_RZERO; RING_NEG_0; RING_MUL_LZERO; RING_POW;
                 RING_CHAR2_NEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `w:B->bool`; `t:B`; `x0:B`; `y0:B`]
    EC_CHAR2_TORSION3_UNIT_MUL_POW8) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[CURVE_PLACE_IN_IFF_ORD_NONNEG; INT_LT_IMP_LE];
      DISCH_TAC THEN
      SUBGOAL_THEN `(t:B) IN w` ASSUME_TAC THENL
       [ASM_MESON_TAC[CURVE_PLACE_IN_IFF_ORD_NONNEG; INT_LT_IMP_LE];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `L:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
        CURVE_PLACE_UNIT_ORD) THEN
      ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `mu:B` (X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier L` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(mu:B = ring_0 L)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(t:B = ring_0 L)` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord L w (u:B) = &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_UNIT_ORD]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `t:B`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `L:B ring`; `h:A->B`; `w:B->bool`; `u:B`;
                 `ring_pow L (mu:B) 8`] CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `L:B ring`; `h:A->B`; `w:B->bool`; `mu:B`; `8`]
    CURVE_ORD_POW) THEN
  ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               ARITH_EQ] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[int_divides] THEN EXISTS_TAC `curve_ord L w (mu:B)` THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main statement.                                                       *)
(* ------------------------------------------------------------------------- *)

let EXISTS_EQUIVARIANT_TORSION_REDUCTION_OFJ_FORALL_PLACE_REDUCEHOM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (t:B) (N:num).
  algebraically_closed_field k /\ algebraically_closed_field l /\
  field_extension(k,l) h /\ transcendental_over (k,l) h t /\
  algebraic_extension
   (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
  ~(ring_of_num k N = ring_0 k)
  ==> ?s. s IN finite_galois_subfields
               (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
          FINITE {P | ec_curve(ec_ofj (subfield_generated l s) t) P /\
                      group_pow(ec_group(ec_ofj (subfield_generated l s) t))
                       P N = NONE} /\
          CARD {P | ec_curve(ec_ofj (subfield_generated l s) t) P /\
                    group_pow(ec_group(ec_ofj (subfield_generated l s) t)) P N =
                    NONE} = N EXP 2 /\
          !(j0:A) a1 a2 a3 a4 a6 (w:B->bool) (m:B->bool).
            a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
            a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
            a6 IN ring_carrier k /\ ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
            ec_jinv(k,a1,a2,a3,a4,a6) = j0 /\
            curve_place (k,subfield_generated l s) h w /\
            maximal_ideal (subring_generated (subfield_generated l s) w) m /\
            &0 < curve_ord (subfield_generated l s) w
                   (ring_sub (subfield_generated l s) t (h j0))
            ==> ?b1 b2 b3 b4 b6 (kappa:B#B#B#B) (e:(B->bool)->A)
                 (gma:A#A#A#A) (theta:(B#B)option->(A#A)option)
                 (rho:(B->B)->A#A#A#A).
                  b1 IN w /\ b2 IN w /\ b3 IN w /\ b4 IN w /\ b6 IN w /\
                  kappa IN ec_covs (subfield_generated l s) /\
                  ec_cov(ec_ofj (subfield_generated l s) t) kappa =
                  (subfield_generated l s,b1,b2,b3,b4,b6) /\
                  ring_unit (subring_generated (subfield_generated l s) w)
                   (ec_disc(subfield_generated l s,b1,b2,b3,b4,b6)) /\
                  ring_isomorphism
                   (quotient_ring
                     (subring_generated (subfield_generated l s) w) m,k) e /\
                  (!c. c IN ring_carrier k
                       ==> e(ring_coset
                              (subring_generated (subfield_generated l s) w) m
                              (h c)) = c) /\
                  gma IN ec_covs k /\
                  ec_cov(k,
                   e(ring_coset (subring_generated (subfield_generated l s) w)
                      m b1),
                   e(ring_coset (subring_generated (subfield_generated l s) w)
                      m b2),
                   e(ring_coset (subring_generated (subfield_generated l s) w)
                      m b3),
                   e(ring_coset (subring_generated (subfield_generated l s) w)
                      m b4),
                   e(ring_coset (subring_generated (subfield_generated l s) w)
                      m b6)) gma = (k,a1,a2,a3,a4,a6) /\
                  group_homomorphism
                   (ec_group(ec_ofj (subfield_generated l s) t),
                    ec_group(k,a1,a2,a3,a4,a6)) theta /\
                  (!P. P IN ec_points(ec_ofj (subfield_generated l s) t)
                       ==> theta P =
                           ec_cov_point k gma
                            (ec_map e
                              (ec_vreduce (subfield_generated l s) w m
                                (ec_cov_point (subfield_generated l s) kappa
                                  P)))) /\
                  (!n P. ~(ring_char k divides n) /\
                         P IN ec_tors(ec_ofj (subfield_generated l s) t) n /\
                         theta P = NONE
                         ==> P = NONE) /\
                  (!g. g IN {g | g IN group_carrier
                                   (galois_group
                                    (subfield_generated l
                                      (t INSERT IMAGE h (ring_carrier k)),
                                     subfield_generated l s) I) /\
                                 IMAGE g w = w}
                       ==> rho g IN ec_aut(k,a1,a2,a3,a4,a6)) /\
                  (!g g'.
                     g IN {g | g IN group_carrier
                                 (galois_group
                                  (subfield_generated l
                                    (t INSERT IMAGE h (ring_carrier k)),
                                   subfield_generated l s) I) /\
                               IMAGE g w = w} /\
                     g' IN {g | g IN group_carrier
                                  (galois_group
                                   (subfield_generated l
                                     (t INSERT IMAGE h (ring_carrier k)),
                                    subfield_generated l s) I) /\
                                IMAGE g w = w}
                     ==> rho(group_mul
                              (galois_group
                               (subfield_generated l
                                 (t INSERT IMAGE h (ring_carrier k)),
                                subfield_generated l s) I) g g') =
                         ec_cov_mul k (rho g') (rho g)) /\
                  (!g P. g IN {g | g IN group_carrier
                                     (galois_group
                                      (subfield_generated l
                                        (t INSERT IMAGE h (ring_carrier k)),
                                       subfield_generated l s) I) /\
                                   IMAGE g w = w} /\
                         P IN ec_points(ec_ofj (subfield_generated l s) t)
                         ==> ec_cov_point k (rho g) (theta P) =
                             theta(ec_map g P)) /\
                  (!c. c IN ec_aut(k,a1,a2,a3,a4,a6)
                       ==> ?g. g IN {g | g IN group_carrier
                                           (galois_group
                                            (subfield_generated l
                                              (t INSERT IMAGE h
                                                 (ring_carrier k)),
                                             subfield_generated l s) I) /\
                                         IMAGE g w = w} /\
                               ((!P. P IN ec_points(ec_ofj
                                                   (subfield_generated l s) t)
                                     ==> ec_cov_point k c (theta P) =
                                         theta(ec_map g P)) \/
                                (!P. P IN ec_points(ec_ofj
                                                   (subfield_generated l s) t)
                                     ==> ec_cov_point k c (theta P) =
                                         group_inv(ec_group(k,a1,a2,a3,a4,a6))
                                          (theta(ec_map g P))))) /\
                  (!g. g IN {g | g IN group_carrier
                                   (galois_group
                                    (subfield_generated l
                                      (t INSERT IMAGE h (ring_carrier k)),
                                     subfield_generated l s) I) /\
                                 IMAGE g w = w} /\
                       rho g = (ring_1 k,ring_0 k,ring_0 k,ring_0 k)
                       ==> g = I)`,
  let mmt = `subfield_generated (l:B ring) s` in
  let ofj = [`ring_sub l (t:B) (ring_of_num l 1728)`; `ring_0(l:B ring)`;
     `ring_0(l:B ring)`;
     `ring_mul l (ring_neg l (ring_of_num l 36))
        (ring_pow l (ring_sub l (t:B) (ring_of_num (l:B ring) 1728)) 3)`;
     `ring_neg l (ring_pow l (ring_sub l (t:B) (ring_of_num (l:B ring) 1728))
        5)`] in
  let hd_is s c = is_comb c &&
    (try fst(dest_const(fst(strip_comb c))) = s with Failure _ -> false) in
  let ecurv = mk_comb(`ec_curve:B ring#B#B#B#B#B->(B#B)option->bool`,
    end_itlist (curry mk_pair) (mmt::ofj)) in
  let etors n = mk_comb(mk_comb(`ec_tors:B
    ring#B#B#B#B#B->num->(B#B)option->bool`,
    end_itlist (curry mk_pair) (mmt::ofj)), n) in
  let key2chk th =
    can (find_term ((=)
      `thta2:(B#B)option->((B->bool)#(B->bool))option`)) (concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "ec_aut"
                             with Failure _ -> false)) (concl th) in
  let th101 = REWRITE_RULE[o_THM] (ASSUME
    `!x:B. x IN w ==> ((e:(B->bool)->A) o ring_coset (subring_generated
       (subfield_generated (l:B ring) s) w) m) x IN ring_carrier (k:A ring)`) in
  let ebs = [`(e:(B->bool)->A) (ring_coset (subring_generated
                (subfield_generated (l:B ring) s) w) m (b1:B))`;
             `(e:(B->bool)->A) (ring_coset (subring_generated
                (subfield_generated (l:B ring) s) w) m (b2:B))`;
             `(e:(B->bool)->A) (ring_coset (subring_generated
                (subfield_generated (l:B ring) s) w) m (b3:B))`;
             `(e:(B->bool)->A) (ring_coset (subring_generated
                (subfield_generated (l:B ring) s) w) m (b4:B))`;
             `(e:(B->bool)->A) (ring_coset (subring_generated
                (subfield_generated (l:B ring) s) w) m (b6:B))`] in
  let egt g = subst [g,`g:B->B`]
    `((e:(B->bool)->A) (ring_coset (subring_generated
        (subfield_generated (l:B ring) s) w) m (FST((g2:(B->B)->B#B#B#B) g))),
      e (ring_coset (subring_generated (subfield_generated l s) w) m
          (FST(SND(g2 g)))),
      e (ring_coset (subring_generated (subfield_generated l s) w) m
          (FST(SND(SND(g2 g))))),
      e (ring_coset (subring_generated (subfield_generated l s) w) m
          (SND(SND(SND(g2 g))))))` in
  let decg g = subst [g,`g:B->B`]
    `(g:B->B) IN group_carrier (galois_group (KT,subfield_generated (l:B ring)
      s)
       (I:B->B)) /\ IMAGE g w = w` in
  let c4chk th = is_forall(concl th) &&
     can (find_term (fun t -> t = `g2:(B->B)->B#B#B#B`)) (concl th) &&
     is_imp(snd(strip_forall(concl th))) &&
     is_exists(rand(snd(strip_forall(concl th)))) in
  let c5chk th = is_forall(concl th) &&
     can (find_term (fun t -> t = `g2:(B->B)->B#B#B#B`)) (concl th) &&
     length(fst(strip_forall(concl th))) = 14 in
  let getdat x vs =
     FIRST_ASSUM(MP_TAC o SPEC x o check c4chk) THEN
     ANTS_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
     DISCH_THEN(X_CHOOSE_THEN (el 0 vs) (X_CHOOSE_THEN (el 1 vs)
       (X_CHOOSE_THEN (el 2 vs) (X_CHOOSE_THEN (el 3 vs) STRIP_ASSUME_TAC)))) in
  let gg = `group_mul (galois_group (KT,subfield_generated (l:B ring) s)
               (I:B->B)) g g'` in
  let mmops = `ring_0 (subfield_generated l s) = ring_0 (l:B ring) /\
      ring_1 (subfield_generated l s) = ring_1 l /\
      ring_neg (subfield_generated l s) = ring_neg l /\
      ring_add (subfield_generated l s) = ring_add l /\
      ring_mul (subfield_generated l s) = ring_mul l /\
      ring_sub (subfield_generated l s) = ring_sub l /\
      ring_pow (subfield_generated l s) = ring_pow l /\
      ring_of_num (subfield_generated l (s:B->bool)) = ring_of_num l` in
  (* ESEQ applies the refinements listed below (by tac as e tac,       *)
  (* rotate n as r n) in goal-stack order from the goal.               *)
  let ESEQ (rs:refinement list) : tactic =
    fun gl -> rev_itlist (fun r gs -> r gs) rs (mk_goalstate gl) in
  ESEQ
   [by(REPEAT GEN_TAC THEN STRIP_TAC THEN
         FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension])
           THEN
         FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
           [transcendental_over]) THEN
         FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)
           THEN
         SUBGOAL_THEN `~(t:B = ring_0 l) /\ ~(t = ring_of_num l 1728)`
         STRIP_ASSUME_TAC THENL
          [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THENL
            [ASM_MESON_TAC[ALGEBRAIC_OVER_0];
             UNDISCH_TAC `~algebraic_over (k,l) (h:A->B) (ring_of_num l 1728)`
               THEN
             REWRITE_TAC[] THEN
             FIRST_ASSUM(fun th ->
               REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)])
                 THEN
             MATCH_MP_TAC ALGEBRAIC_OVER_IMAGE THEN
               ASM_REWRITE_TAC[RING_OF_NUM]];
           ALL_TAC] THEN
         SUBGOAL_THEN
          `!X. ec_ofj (subfield_generated l X) (t:B) =
               (subfield_generated l X,SND(ec_ofj l t))`
         ASSUME_TAC THENL
          [GEN_TAC THEN
           REWRITE_TAC[ec_ofj; ec_ofj0; ec_ofj1728; ec_ofj_generic;
             SUBFIELD_GENERATED;
                       RING_SUB_SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
                       RING_OF_NUM_SUBFIELD_GENERATED] THEN
           ASM_REWRITE_TAC[];
           ALL_TAC]);
    by(SUBGOAL_THEN
          `ec_ofj l (t:B) =
           (l,ring_sub l t (ring_of_num l 1728),ring_0 l,ring_0 l,
            ring_mul l (ring_neg l (ring_of_num l 36))
                       (ring_pow l (ring_sub l t (ring_of_num l 1728)) 3),
            ring_neg l (ring_pow l (ring_sub l t (ring_of_num l 1728)) 5))`
         ASSUME_TAC THENL
          [ASM_SIMP_TAC[EC_OFJ_GENERIC] THEN REWRITE_TAC[ec_ofj_generic];
           ALL_TAC] THEN
         POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; SND])) THEN
         SUBGOAL_THEN `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET
           ring_carrier l`
         ASSUME_TAC THENL
          [ASM_REWRITE_TAC[INSERT_SUBSET] THEN
           FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism] o
             check (fun th -> is_comb(concl th) &&
                              fst(dest_const(fst(strip_comb(concl th)))) =
                              "ring_homomorphism")) THEN
           SIMP_TAC[];
           ALL_TAC] THEN
         ABBREV_TAC `KT = subfield_generated l ((t:B) INSERT IMAGE (h:A->B)
           (ring_carrier k))`);
    by(SUBGOAL_THEN `field(KT:B ring)` ASSUME_TAC THENL
          [EXPAND_TAC "KT" THEN ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
            ALL_TAC] THEN
         SUBGOAL_THEN `ring_carrier(KT:B ring) subfield_of l` ASSUME_TAC THENL
          [EXPAND_TAC "KT" THEN ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
            ALL_TAC] THEN
         SUBGOAL_THEN
          `(t:B) IN ring_carrier(KT:B ring) /\
           (!c. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier KT)`
         STRIP_ASSUME_TAC THENL
          [EXPAND_TAC "KT" THEN CONJ_TAC THENL [ALL_TAC; REPEAT STRIP_TAC] THEN
           MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
           ASM_REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN ASM_MESON_TAC[];
           ALL_TAC] THEN
         SUBGOAL_THEN `ring_char(KT:B ring) = ring_char(k:A ring)` ASSUME_TAC
           THENL
          [EXPAND_TAC "KT" THEN REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED] THEN
           ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE];
           ALL_TAC]);
    by(MP_TAC(ISPECL
          [`I:B->B`; `KT:B ring`; `l:B ring`;
           `ring_sub KT (t:B) (ring_of_num KT 1728)`; `ring_0(KT:B ring)`;
           `ring_0(KT:B ring)`;
           `ring_mul KT (ring_neg KT (ring_of_num KT 36))
                        (ring_pow KT (ring_sub KT (t:B) (ring_of_num KT 1728))
                          3)`;
           `ring_neg KT (ring_pow KT (ring_sub KT (t:B) (ring_of_num KT 1728))
             5)`;
           `N:num`] EC_GALOIS_GOOD_MODEL_TORSION_FAITHFUL) THEN
         ANTS_TAC THENL
          [ASM_SIMP_TAC[RING_SUB; RING_OF_NUM; RING_0; RING_MUL; RING_NEG;
            RING_POW] THEN
           CONJ_TAC THENL
            [MP_TAC(ISPECL [`KT:B ring`; `t:B`] EC_OFJ_GENERIC_DISC) THEN
             ASM_REWRITE_TAC[ec_ofj_generic] THEN DISCH_THEN SUBST1_TAC THEN
             EXPAND_TAC "KT" THEN
             REWRITE_TAC[SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED;
                         RING_POW_SUBFIELD_GENERATED;
                           RING_OF_NUM_SUBFIELD_GENERATED] THEN
             ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
                          FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_SUB;
                            RING_OF_NUM;
                          RING_SUB_EQ_0] THEN
             CONV_TAC NUM_REDUCE_CONV;
             ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0]];
           ALL_TAC]);
    by(DISCH_THEN(X_CHOOSE_THEN `s:B->bool` (X_CHOOSE_THEN `q0:num`
           (MAP_EVERY ASSUME_TAC o CONJUNCTS))) THEN
         EXISTS_TAC `s:B->bool` THEN
         SUBGOAL_THEN
          `ring_0 KT = ring_0 (l:B ring) /\ ring_1 KT = ring_1 l /\
           ring_neg KT = ring_neg l /\ ring_add KT = ring_add l /\
           ring_mul KT = ring_mul l /\ ring_sub KT = ring_sub l /\
           ring_pow KT = ring_pow l /\ ring_of_num KT = ring_of_num l`
         STRIP_ASSUME_TAC THENL
          [EXPAND_TAC "KT" THEN
           REWRITE_TAC[SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED;
                       RING_POW_SUBFIELD_GENERATED;
                         RING_OF_NUM_SUBFIELD_GENERATED];
           ALL_TAC] THEN
         RULE_ASSUM_TAC(REWRITE_RULE[I_THM]) THEN
         RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `ring_0 KT = ring_0 (l:B ring)`;
           ASSUME `ring_neg KT = ring_neg (l:B ring)`;
           ASSUME `ring_mul KT = ring_mul (l:B ring)`;
           ASSUME `ring_sub KT = ring_sub (l:B ring)`;
           ASSUME `ring_pow KT = ring_pow (l:B ring)`;
           ASSUME `ring_of_num KT = ring_of_num (l:B ring)`]) THEN
         FIRST_ASSUM(REWRITE_TAC o (fun th -> [th]) o
           check (fun th -> is_forall(concl th) &&
                            can (find_term (fun t -> try fst(dest_const t) =
                              "ec_ofj"
                                                     with Failure _ -> false))
                                (concl th))) THEN
         RULE_ASSUM_TAC(REWRITE_RULE[ec_tors]) THEN
         REPEAT CONJ_TAC THENL
          [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM
            ACCEPT_TAC;
           ALL_TAC]);
    by(MAP_EVERY X_GEN_TAC [`j0:A`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                              `w:B->bool`; `m:B->bool`] THEN
         STRIP_TAC THEN
         UNDISCH_TAC `(s:B->bool) IN finite_galois_subfields (KT,l) I` THEN
         REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS; IMAGE_I] THEN STRIP_TAC THEN
         SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN s` ASSUME_TAC
           THENL
          [ASM SET_TAC[]; ALL_TAC] THEN
         SUBGOAL_THEN `(t:B) IN s` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC]
           THEN
         SUBGOAL_THEN `field_extension(k,subfield_generated l s) (h:A->B)`
         ASSUME_TAC THENL
          [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
           ASM SET_TAC[];
           ALL_TAC] THEN
         SUBGOAL_THEN `ring_carrier(subfield_generated l s) = (s:B->bool) /\
                       field(subfield_generated l s)`
         STRIP_ASSUME_TAC THENL
          [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
            FIELD_SUBFIELD_GENERATED];
           ALL_TAC] THEN
         SUBGOAL_THEN
          `subfield_generated (subfield_generated l s)
             ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)) = KT`
         ASSUME_TAC THENL
          [EXPAND_TAC "KT" THEN MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
           ASM SET_TAC[];
           ALL_TAC] THEN
         SUBGOAL_THEN `~(curve_place_degree (k,subfield_generated l s) (h:A->B)
           w = 0)`
         ASSUME_TAC THENL
          [MATCH_MP_TAC CURVE_PLACE_DEGREE_NONZERO_FUNCTION_FIELD THEN
           EXISTS_TAC `t:B` THEN ASM_REWRITE_TAC[];
           ALL_TAC]);
    by(SUBGOAL_THEN `(j0:A) IN ring_carrier k` ASSUME_TAC THENL
          [EXPAND_TAC "j0" THEN REWRITE_TAC[ec_jinv; ec_c4] THEN
           ASM_SIMP_TAC[RING_DIV; RING_POW; RING_SUB; RING_MUL; RING_OF_NUM;
                        EC_INVARIANTS_IN_CARRIER];
           ALL_TAC]);
    by(MATCH_MP_TAC RING_DIV THEN CONJ_TAC THENL
          [MATCH_MP_TAC RING_POW THEN MATCH_MP_TAC RING_SUB THEN CONJ_TAC THENL
            [MATCH_MP_TAC RING_POW THEN ASM_SIMP_TAC[EC_INVARIANTS_IN_CARRIER];
             MATCH_MP_TAC RING_MUL THEN
             ASM_SIMP_TAC[EC_INVARIANTS_IN_CARRIER; RING_OF_NUM]];
           ASM_SIMP_TAC[EC_INVARIANTS_IN_CARRIER]]);
    by(FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_place]) THEN
         FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring])
           THEN
         FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of] o
           check (fun th -> can (term_match [] `(w:B->bool) subring_of r`)
             (concl th))));
    by(SUBGOAL_THEN
          `ring_sub (subfield_generated l s) t ((h:A->B) j0) IN
           ring_carrier(subfield_generated l s)`
         ASSUME_TAC THENL
          [MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
         SUBGOAL_THEN `ring_sub (subfield_generated l s) t ((h:A->B) j0) IN w`
         ASSUME_TAC THENL
          [MP_TAC(ISPECL [`k:A ring`; `subfield_generated l (s:B->bool)`;
            `h:A->B`;
                          `w:B->bool`; `ring_sub (subfield_generated l s) t
                            ((h:A->B) j0)`]
             CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
           ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
           ASM_SIMP_TAC[INT_LT_IMP_LE];
           ALL_TAC] THEN
         SUBGOAL_THEN `ring_sub (subfield_generated l s) t ((h:A->B) j0) IN m`
         ASSUME_TAC THENL
          [MP_TAC(ISPECL [`k:A ring`; `subfield_generated l (s:B->bool)`;
            `h:A->B`;
                          `w:B->bool`; `m:B->bool`;
                          `ring_sub (subfield_generated l s) t ((h:A->B) j0)`]
             CURVE_PLACE_IDEAL_ORD) THEN
           ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
           ALL_TAC] THEN
         SUBGOAL_THEN `(t:B) IN w` ASSUME_TAC THENL
          [SUBGOAL_THEN
            `(t:B) = ring_add (subfield_generated l s)
                       (ring_sub (subfield_generated l s) t ((h:A->B) j0)) (h
                         j0)`
           SUBST1_TAC THENL
            [CONV_TAC SYM_CONV THEN MATCH_MP_TAC(RING_RULE
              `!r x y:B. x IN ring_carrier r /\ y IN ring_carrier r
                         ==> ring_add r (ring_sub r x y) y = x`) THEN
             ASM_SIMP_TAC[];
             FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
           ALL_TAC]);
    by(MP_TAC(ISPECL [`k:A ring`; `subfield_generated l (s:B->bool)`; `h:A->B`;
                        `w:B->bool`; `m:B->bool`]
           CURVE_PLACE_RESIDUE_FIELD_ISO_ALGCLOSED) THEN
         ASM_REWRITE_TAC[] THEN
         DISCH_THEN(X_CHOOSE_THEN `e:(B->bool)->A` STRIP_ASSUME_TAC) THEN
         SUBGOAL_THEN
          `ec_jinv(KT,ring_sub l t (ring_of_num l 1728),ring_0 l,ring_0 l,
            ring_mul l (ring_neg l (ring_of_num l 36))
                       (ring_pow l (ring_sub l t (ring_of_num l 1728)) 3),
            ring_neg l (ring_pow l (ring_sub l (t:B) (ring_of_num l 1728)) 5))
              = t`
         ASSUME_TAC THENL
          [SUBGOAL_THEN
            `(KT,ring_sub l t (ring_of_num l 1728),ring_0 l,ring_0 l,
              ring_mul l (ring_neg l (ring_of_num l 36))
                         (ring_pow l (ring_sub l t (ring_of_num l 1728)) 3),
              ring_neg l (ring_pow l (ring_sub l (t:B) (ring_of_num l 1728))
                5)) =
             ec_ofj_generic KT t`
           SUBST1_TAC THENL
            [REWRITE_TAC[ec_ofj_generic] THEN EXPAND_TAC "KT" THEN
             REWRITE_TAC[SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED;
                         RING_POW_SUBFIELD_GENERATED;
                           RING_OF_NUM_SUBFIELD_GENERATED];
             ALL_TAC] THEN
           MATCH_MP_TAC EC_OFJ_GENERIC_JINV THEN
           ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_OF_NUM; RING_SUB_EQ_0] THEN
           EXPAND_TAC "KT" THEN
           REWRITE_TAC[SUBFIELD_GENERATED; RING_OF_NUM_SUBFIELD_GENERATED] THEN
           ASM_REWRITE_TAC[];
           ALL_TAC] THEN
         SUBGOAL_THEN `ring_inv l (ring_of_num l q0) IN (w:B->bool)` ASSUME_TAC
           THENL
          [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
            FIELD_HOMOMORPHISM_INV) THEN
           ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `ring_of_num k
             q0:A`) THEN
           REWRITE_TAC[RING_OF_NUM;
             MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
              (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
           DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM MATCH_MP_TAC THEN
           ASM_SIMP_TAC[RING_INV; RING_OF_NUM];
           ALL_TAC]);
    by(FIRST_X_ASSUM(MP_TAC o SPECL [`w:B->bool`; `m:B->bool`] o
           check (fun th -> is_forall(concl th) && free_in `q0:num` (concl
             th))) THEN
         ASM_REWRITE_TAC[] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
         MAP_EVERY X_GEN_TAC [`u:B`; `r:B`; `z:B`; `t':B`; `b1:B`; `b2:B`;
           `b3:B`;
                              `b4:B`; `b6:B`] THEN
         STRIP_TAC THEN
         SUBGOAL_THEN `ec_disc(subfield_generated l s,b1,b2,b3,b4,b6) IN
           (w:B->bool)`
         ASSUME_TAC THENL
          [MP_TAC(ISPECL [`subring_generated (subfield_generated l s)
            (w:B->bool)`;
                          `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`]
             EC_INVARIANTS_IN_CARRIER) THEN
           ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
           REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
           REWRITE_TAC(tl(CONJUNCTS SUBRING_GENERATED) @
             [RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
              RING_OF_NUM_SUBRING_GENERATED]) THEN
           SIMP_TAC[];
           ALL_TAC] THEN
         MAP_EVERY EXISTS_TAC [`b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
                               `(u,r,z,t'):B#B#B#B`; `e:(B->bool)->A`] THEN
         REWRITE_TAC[RIGHT_EXISTS_AND_THM] THEN
         REPEAT(CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]));
    by(SUBGOAL_THEN
          `ec_disc(subfield_generated l s,b1,b2,b3,b4,b6) IN
           ring_carrier(subfield_generated l (s:B->bool))`
         ASSUME_TAC THENL
          [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
             check (fun th -> can (term_match [] `(w:B->bool) SUBSET X`) (concl
               th)))
           THEN ASM_REWRITE_TAC[];
           ALL_TAC] THEN
         MP_TAC(ISPECL [`subfield_generated l (s:B->bool)`; `w:B->bool`;
                        `ec_disc(subfield_generated l
                          (s:B->bool),b1:B,b2,b3,b4,b6)`]
           RING_UNIT_SUBRING_OF_FIELD) THEN
         ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
         MP_TAC(ISPECL [`l:B ring`; `s:B->bool`;
                        `ec_disc(subfield_generated l
                          (s:B->bool),b1:B,b2,b3,b4,b6)`]
           RING_INV_SUBFIELD_GENERATED) THEN
         ASM_REWRITE_TAC[SUBFIELD_GENERATED] THEN DISCH_THEN SUBST1_TAC THEN
         ASM_REWRITE_TAC[]);
    by(SUBGOAL_THEN
          `ring_unit (subring_generated (subfield_generated l s) w)
            (ec_disc(subfield_generated l (s:B->bool),b1:B,b2,b3,b4,b6))`
         ASSUME_TAC THENL
          [SUBGOAL_THEN
              `ec_disc(subfield_generated l s,b1,b2,b3,b4,b6) IN
               ring_carrier(subfield_generated l (s:B->bool))`
             ASSUME_TAC THENL
              [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
                 check (fun th -> can (term_match [] `(w:B->bool) SUBSET X`)
                   (concl th)))
               THEN ASM_REWRITE_TAC[];
               ALL_TAC] THEN
             MP_TAC(ISPECL [`subfield_generated l (s:B->bool)`; `w:B->bool`;
                            `ec_disc(subfield_generated l
                              (s:B->bool),b1:B,b2,b3,b4,b6)`]
               RING_UNIT_SUBRING_OF_FIELD) THEN
             ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
             MP_TAC(ISPECL [`l:B ring`; `s:B->bool`;
                            `ec_disc(subfield_generated l
                              (s:B->bool),b1:B,b2,b3,b4,b6)`]
               RING_INV_SUBFIELD_GENERATED) THEN
             ASM_REWRITE_TAC[SUBFIELD_GENERATED] THEN DISCH_THEN SUBST1_TAC THEN
             ASM_REWRITE_TAC[];
           ALL_TAC] THEN
         SUBGOAL_THEN
          `ring_homomorphism (subring_generated (subfield_generated l s) w,k)
            ((e:(B->bool)->A) o
             ring_coset (subring_generated (subfield_generated l s) w) m)`
         ASSUME_TAC THENL
          [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
           EXISTS_TAC `quotient_ring (subring_generated (subfield_generated l
             s) w)
                         (m:B->bool)` THEN
           CONJ_TAC THENL
            [MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN
             ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL];
             ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM]];
           ALL_TAC]);
    by(SUBGOAL_THEN
          `(t:B) IN ring_carrier(subfield_generated l s) /\
           ~(t = ring_0(subfield_generated l s)) /\
           ~(t = ring_of_num (subfield_generated l s) 1728)`
         STRIP_ASSUME_TAC THENL
          [REWRITE_TAC(tl(CONJUNCTS SUBFIELD_GENERATED) @
             [RING_OF_NUM_SUBFIELD_GENERATED]) THEN
           ASM_REWRITE_TAC[];
           ALL_TAC] THEN
         SUBGOAL_THEN
          `~(ec_disc(subfield_generated l s,ring_sub l t (ring_of_num l 1728),
             ring_0 l,ring_0 l,
             ring_mul l (ring_neg l (ring_of_num l 36))
                        (ring_pow l (ring_sub l t (ring_of_num l 1728)) 3),
             ring_neg l (ring_pow l (ring_sub l (t:B) (ring_of_num l 1728)) 5))
               =
             ring_0 (subfield_generated l s)) /\
           ec_jinv(subfield_generated l s,ring_sub l t (ring_of_num l 1728),
             ring_0 l,ring_0 l,
             ring_mul l (ring_neg l (ring_of_num l 36))
                        (ring_pow l (ring_sub l t (ring_of_num l 1728)) 3),
             ring_neg l (ring_pow l (ring_sub l (t:B) (ring_of_num l 1728)) 5))
               = t`
         STRIP_ASSUME_TAC THENL
          [SUBGOAL_THEN
            `(subfield_generated l s,ring_sub l t (ring_of_num l 1728),
              ring_0 l,ring_0 l,
              ring_mul l (ring_neg l (ring_of_num l 36))
                         (ring_pow l (ring_sub l t (ring_of_num l 1728)) 3),
              ring_neg l (ring_pow l (ring_sub l (t:B) (ring_of_num l 1728))
                5)) =
             ec_ofj_generic (subfield_generated l s) t`
           (fun th -> REWRITE_TAC[th]) THENL
            [REWRITE_TAC[ec_ofj_generic] THEN
             REWRITE_TAC(tl(CONJUNCTS SUBFIELD_GENERATED) @
               [RING_SUB_SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
                RING_OF_NUM_SUBFIELD_GENERATED]);
             ALL_TAC] THEN
           SIMP_TAC[EC_OFJ_GENERIC_DISC; EC_OFJ_GENERIC_JINV; FIELD_UNIT;
                    INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
                    FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_SUB; RING_OF_NUM;
                    RING_SUB_EQ_0;
                    ASSUME `field(subfield_generated l (s:B->bool))`;
                    ASSUME `(t:B) IN ring_carrier(subfield_generated l s)`;
                    ASSUME `~((t:B) = ring_0(subfield_generated l s))`;
                    ASSUME `~((t:B) = ring_of_num (subfield_generated l s)
                      1728)`] THEN
           CONV_TAC NUM_REDUCE_CONV;
           ALL_TAC]);
    by(SUBGOAL_THEN `ec_jinv(subfield_generated l s,b1,b2,b3,b4,b6) = (t:B)`
         ASSUME_TAC THENL
          [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
             (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "ec_cov"
              with Failure _ -> false))) THEN
           MP_TAC(ISPECL
            [`subfield_generated l (s:B->bool)`;
             `ring_sub l (t:B) (ring_of_num l 1728)`; `ring_0 (l:B ring)`;
             `ring_0 (l:B ring)`;
             `ring_mul l (ring_neg l (ring_of_num l 36))
                         (ring_pow l (ring_sub l (t:B) (ring_of_num l 1728))
                           3)`;
             `ring_neg l (ring_pow l (ring_sub l (t:B) (ring_of_num l 1728))
               5)`;
             `u:B`; `r:B`; `z:B`; `t':B`] EC_COV_JINV) THEN
           ANTS_TAC THENL
            [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_EC_COVS] o
               check (fun th -> can (term_match [] `(u:B,r:B,z:B,t':B) IN
                 ec_covs X`)
                                    (concl th))) THEN
             REPEAT CONJ_TAC THEN
             (FIRST_ASSUM ACCEPT_TAC ORELSE
              SIMP_TAC(map (REWRITE_RULE(tl(CONJUNCTS SUBFIELD_GENERATED) @
                              [RING_SUB_SUBFIELD_GENERATED;
                                RING_POW_SUBFIELD_GENERATED;
                               RING_OF_NUM_SUBFIELD_GENERATED]) o
                            ISPEC `subfield_generated l (s:B->bool)`)
                       [RING_SUB; RING_MUL; RING_NEG; RING_POW; RING_OF_NUM;
                         RING_0] @
                       [ASSUME `(t:B) IN ring_carrier(subfield_generated l
                         s)`]));
             DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
           ALL_TAC]);
    by(SUBGOAL_THEN `ring_carrier(subring_generated (subfield_generated l s) w)
      = (w:B->bool)`
         ASSUME_TAC THENL
          [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN FIRST_ASSUM
            ACCEPT_TAC;
           ALL_TAC] THEN
         SUBGOAL_THEN
          `ec_disc(subring_generated (subfield_generated l s) w,b1,b2,b3,b4,b6)
            =
           ec_disc(subfield_generated l s,b1,b2,b3,b4,b6) /\
           ec_c4(subring_generated (subfield_generated l s) w,b1,b2,b3,b4,b6) =
           ec_c4(subfield_generated l (s:B->bool),b1:B,b2,b3,b4,b6)`
         STRIP_ASSUME_TAC THENL
          [REWRITE_TAC[ec_disc; ec_c4; ec_b2; ec_b4; ec_b6; ec_b8] THEN
           REWRITE_TAC(tl(CONJUNCTS SUBRING_GENERATED) @
             [RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
              RING_OF_NUM_SUBRING_GENERATED]);
           ALL_TAC] THEN
         SUBGOAL_THEN `ec_jinv(subring_generated (subfield_generated l s)
           w,b1,b2,b3,b4,b6) = (t:B)` ASSUME_TAC THENL
          [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
             check (fun th -> is_eq(concl th) && rhs(concl th) = `t:B` &&
                      can (term_match [] `ec_jinv(subfield_generated l
                        s,b1:B,b2,b3,b4,b6)`)
                          (lhs(concl th)))) THEN
           REWRITE_TAC[ec_jinv; ring_div] THEN ASM_REWRITE_TAC[] THEN
           REWRITE_TAC(tl(CONJUNCTS SUBRING_GENERATED) @
             [RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
              RING_OF_NUM_SUBRING_GENERATED]) THEN
           AP_TERM_TAC THEN MATCH_MP_TAC RING_INV_SUBRING_GENERATED_GEN THEN
           ASM_REWRITE_TAC[];
           ALL_TAC]);
    by(SUBGOAL_THEN
          `ec_jinv(k,
            e(ring_coset (subring_generated (subfield_generated (l:B ring) s)
              w) m b1),
            e(ring_coset (subring_generated (subfield_generated (l:B ring) s)
              w) m b2),
            e(ring_coset (subring_generated (subfield_generated (l:B ring) s)
              w) m b3),
            e(ring_coset (subring_generated (subfield_generated (l:B ring) s)
              w) m b4),
            e(ring_coset (subring_generated (subfield_generated (l:B ring) s)
              w) m b6)) = (j0:A)`
         ASSUME_TAC THENL
          [MP_TAC(ISPECL [`subring_generated (subfield_generated (l:B ring) s)
            w`; `k:A ring`;
                          `(e:(B->bool)->A) o ring_coset (subring_generated
                            (subfield_generated (l:B ring) s) w) m`;
                          `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] EC_JINV_MAP)
                            THEN
           REWRITE_TAC[o_THM] THEN
           ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
           ASM_REWRITE_TAC[] THEN
           SUBGOAL_THEN `ring_coset (subring_generated (subfield_generated (l:B
             ring) s) w) m (t:B) =
                         ring_coset (subring_generated (subfield_generated (l:B
                           ring) s) w) m ((h:A->B) j0)`
           SUBST1_TAC THENL
            [MP_TAC(ISPECL [`subring_generated (subfield_generated (l:B ring)
              s) w`; `m:B->bool`; `t:B`; `(h:A->B) j0`]
               RING_COSET_EQ) THEN
             ANTS_TAC THENL
              [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
                [DISJ1_TAC THEN MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN
                 ASM_REWRITE_TAC[];
                 FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
               DISCH_THEN SUBST1_TAC THEN
                 REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN
               ASM_REWRITE_TAC[]];
             FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
           ALL_TAC]);
    by(SUBGOAL_THEN `!x:B. x IN w ==> ((e:(B->bool)->A) o ring_coset
      (subring_generated (subfield_generated (l:B ring) s) w) m) x IN
      ring_carrier k` ASSUME_TAC THENL
          [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism] o
             check (fun th -> can (term_match [] `ring_homomorphism
               (subring_generated (subfield_generated (l:B ring) s) w,k)
               ((e:(B->bool)->A) o ring_coset (subring_generated
               (subfield_generated (l:B ring) s) w) m)`)
                                  (concl th))) THEN
           ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
           ALL_TAC]);
    by(SUBGOAL_THEN
          `~(ec_disc(k,
            e(ring_coset (subring_generated (subfield_generated (l:B ring) s)
              w) m b1),
            e(ring_coset (subring_generated (subfield_generated (l:B ring) s)
              w) m b2),
            e(ring_coset (subring_generated (subfield_generated (l:B ring) s)
              w) m b3),
            e(ring_coset (subring_generated (subfield_generated (l:B ring) s)
              w) m b4),
            e(ring_coset (subring_generated (subfield_generated (l:B ring) s)
              w) m b6)) = ring_0 (k:A ring))`
         ASSUME_TAC);
    by(MP_TAC(ISPECL [`subring_generated (subfield_generated (l:B ring) s) w`;
      `k:A ring`; `((e:(B->bool)->A) o ring_coset (subring_generated
      (subfield_generated (l:B ring) s) w) m)`;
                        `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] EC_DISC_MAP)
                          THEN
         REWRITE_TAC[o_THM]);
    by(ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
         ASM_REWRITE_TAC[]);
    by(FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_unit] o
           check (fun th -> can (term_match []
             `ring_unit R (ec_disc(subfield_generated l s,b1:B,b2,b3,b4,b6))`)
             (concl th))) THEN
         DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y:B`
           STRIP_ASSUME_TAC)) THEN
         DISCH_TAC THEN
         MP_TAC(ISPEC `k:A ring` FIELD_NONTRIVIAL) THEN ASM_REWRITE_TAC[] THEN
         FIRST_ASSUM(MP_TAC o REWRITE_RULE[o_THM] o
           GEN_REWRITE_RULE I [ring_homomorphism] o
           check (fun th -> can (term_match []
             `ring_homomorphism (subring_generated (subfield_generated (l:B
               ring) s) w,k)
               ((e:(B->bool)->A) o
                ring_coset (subring_generated (subfield_generated (l:B ring) s)
                  w) m)`)
             (concl th))) THEN
         DISCH_THEN(fun th -> let ths = CONJUNCTS th in
           MP_TAC(SPECL [`ec_disc(subfield_generated l
             (s:B->bool),b1:B,b2,b3,b4,b6)`;
                         `y:B`] (el 5 ths)) THEN
           MP_TAC(el 2 ths)) THEN
         DISCH_THEN(SUBST1_TAC o SYM) THEN
         FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
           can (term_match [] `ring_mul R (ec_disc(subfield_generated l
             s,b1:B,b2,b3,b4,b6)) y =
                               ring_1 R`) (concl th))) THEN
         ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
         MATCH_MP_TAC RING_MUL_LZERO THEN
         FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[o_THM]) THEN
         ASM_REWRITE_TAC[]);
    by(UNDISCH_TAC `(y:B) IN ring_carrier(subring_generated
                      (subfield_generated (l:B ring) s) w)` THEN
         ASM_REWRITE_TAC[]);
    by(SUBGOAL_THEN
         `?gu gr gs gt. ((gu:A),(gr:A),(gs:A),(gt:A)) IN ec_covs (k:A ring) /\
            ec_cov(k,
              (e:(B->bool)->A) (ring_coset (subring_generated
                 (subfield_generated (l:B ring) s) w) m (b1:B)),
              e (ring_coset (subring_generated (subfield_generated l s) w) m
                b2),
              e (ring_coset (subring_generated (subfield_generated l s) w) m
                b3),
              e (ring_coset (subring_generated (subfield_generated l s) w) m
                b4),
              e (ring_coset (subring_generated (subfield_generated l s) w) m
                b6))
             (gu,gr,gs,gt) = (k,a1,a2,a3,a4,a6)`
         STRIP_ASSUME_TAC THENL
        [REWRITE_TAC[GSYM ec_isomorphic] THEN
         (let th = REWRITE_RULE[o_THM] (ASSUME
           `!x:B. x IN w ==> ((e:(B->bool)->A) o ring_coset (subring_generated
               (subfield_generated (l:B ring) s) w) m) x IN ring_carrier (k:A
                 ring)`) in
         MP_TAC(ISPECL
          [`k:A ring`;
           `(e:(B->bool)->A) (ring_coset (subring_generated
                 (subfield_generated (l:B ring) s) w) m (b1:B))`;
           `(e:(B->bool)->A) (ring_coset (subring_generated
                 (subfield_generated (l:B ring) s) w) m (b2:B))`;
           `(e:(B->bool)->A) (ring_coset (subring_generated
                 (subfield_generated (l:B ring) s) w) m (b3:B))`;
           `(e:(B->bool)->A) (ring_coset (subring_generated
                 (subfield_generated (l:B ring) s) w) m (b4:B))`;
           `(e:(B->bool)->A) (ring_coset (subring_generated
                 (subfield_generated (l:B ring) s) w) m (b6:B))`;
           `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] EC_JINV_ISOMORPHIC) THEN
         ANTS_TAC THENL
          [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC th THEN
           FIRST_ASSUM ACCEPT_TAC;
           DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);
         ALL_TAC]);
    by(MP_TAC(ISPECL
          [`KT:B ring`; `subfield_generated (l:B ring) s`; `I:B->B`;
            `w:B->bool`;
           `m:B->bool`;
           `ring_sub l (t:B) (ring_of_num l 1728)`; `ring_0(l:B ring)`;
           `ring_0(l:B ring)`;
           `ring_mul l (ring_neg l (ring_of_num l 36))
             (ring_pow l (ring_sub l (t:B) (ring_of_num (l:B ring) 1728)) 3)`;
           `ring_neg l (ring_pow l (ring_sub l (t:B) (ring_of_num (l:B ring)
             1728)) 5)`;
           `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `u:B`; `r:B`; `z:B`; `t':B`]
          EC_INERTIA_EQUIVARIANT_VREDUCE_OF_COV) THEN
         REWRITE_TAC[I_THM] THEN
         ANTS_TAC THENL
          [ASM_REWRITE_TAC[] THEN
           MP_TAC(MATCH_MP GALOIS_IMP_FIELD_EXTENSION (ASSUME
             `galois_extension (KT,subfield_generated (l:B ring) s) (I:B->B)`))
               THEN
           SIMP_TAC[field_extension] THEN DISCH_THEN(K ALL_TAC) THEN
           SUBGOAL_THEN
            `ring_0 KT = ring_0 (l:B ring) /\ ring_neg KT = ring_neg l /\
             ring_mul KT = ring_mul l /\ ring_sub KT = ring_sub l /\
             ring_pow KT = ring_pow l /\ ring_of_num KT = ring_of_num l`
            (fun th -> REWRITE_TAC[GSYM th]) THENL
            [EXPAND_TAC "KT" THEN
             REWRITE_TAC[SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED;
                         RING_POW_SUBFIELD_GENERATED;
                           RING_OF_NUM_SUBFIELD_GENERATED];
             SIMP_TAC[RING_SUB; RING_OF_NUM; RING_0; RING_MUL; RING_NEG;
               RING_POW;
                      ASSUME `(t:B) IN ring_carrier KT`]];
           ALL_TAC]);
    by(MP_TAC(MATCH_MP GALOIS_IMP_FIELD_EXTENSION (ASSUME
           `galois_extension (KT,subfield_generated (l:B ring) s) (I:B->B)`))
             THEN
         SIMP_TAC[field_extension; ring_monomorphism]);
    by(DISCH_THEN(X_CHOOSE_THEN
      `thta2:(B#B)option->((B->bool)#(B->bool))option`
           (X_CHOOSE_THEN `g2:(B->B)->B#B#B#B` STRIP_ASSUME_TAC)) THEN
         EXISTS_TAC `(gu:A,gr:A,gs:A,gt:A)` THEN
         CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
         CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
         EXISTS_TAC `\P:(B#B)option. ec_cov_point (k:A ring)
           (gu:A,gr:A,gs:A,gt:A)
                       (ec_map (e:(B->bool)->A) (thta2 P))` THEN
         REWRITE_TAC[]);
    by(CONJ_TAC THENL
        [MP_TAC(ISPECL [`subfield_generated (l:B ring) s`; `w:B->bool`;
          `m:B->bool`;
                        `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] RVH_SETUP) THEN
         ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
         MP_TAC(GEN_REWRITE_RULE I [IN_EC_COVS] (ASSUME
           `(gu:A,gr:A,gs:A,gt:A) IN ec_covs (k:A ring)`)) THEN STRIP_TAC THEN
         SUBGOAL_THEN
          `(\P:(B#B)option. ec_cov_point (k:A ring) (gu:A,gr:A,gs:A,gt:A)
               (ec_map (e:(B->bool)->A) (thta2 P))) =
           ec_cov_point k (gu,gr,gs,gt) o ec_map e o thta2`
         SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
         MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
         EXISTS_TAC
          `ec_group(k:A ring,
            (e:(B->bool)->A) (ring_coset (subring_generated
                 (subfield_generated (l:B ring) s) w) m (b1:B)),
            e (ring_coset (subring_generated (subfield_generated l s) w) m b2),
            e (ring_coset (subring_generated (subfield_generated l s) w) m b3),
            e (ring_coset (subring_generated (subfield_generated l s) w) m b4),
            e (ring_coset (subring_generated (subfield_generated l s) w) m
              b6))` THEN
         CONJ_TAC THENL
          [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
           EXISTS_TAC
            `ec_group(quotient_ring (subring_generated
                 (subfield_generated (l:B ring) s) w) m,
              ring_coset (subring_generated (subfield_generated l s) w) m
                (b1:B),
              ring_coset (subring_generated (subfield_generated l s) w) m b2,
              ring_coset (subring_generated (subfield_generated l s) w) m b3,
              ring_coset (subring_generated (subfield_generated l s) w) m b4,
              ring_coset (subring_generated (subfield_generated l s) w) m b6)`
                THEN
           CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
           MATCH_MP_TAC EC_MAP_GROUP_HOMOMORPHISM THEN
           ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM];
           MP_TAC(ISPECL
            [`k:A ring`;
             `(e:(B->bool)->A) (ring_coset (subring_generated
                 (subfield_generated (l:B ring) s) w) m (b1:B))`;
             `(e:(B->bool)->A) (ring_coset (subring_generated
                 (subfield_generated (l:B ring) s) w) m (b2:B))`;
             `(e:(B->bool)->A) (ring_coset (subring_generated
                 (subfield_generated (l:B ring) s) w) m (b3:B))`;
             `(e:(B->bool)->A) (ring_coset (subring_generated
                 (subfield_generated (l:B ring) s) w) m (b4:B))`;
             `(e:(B->bool)->A) (ring_coset (subring_generated
                 (subfield_generated (l:B ring) s) w) m (b6:B))`;
             `gu:A`; `gr:A`; `gs:A`; `gt:A`] EC_COV_GROUP_ISOMORPHISM) THEN
           ASM_REWRITE_TAC[] THEN
           ANTS_TAC THENL
            [REPEAT CONJ_TAC THEN
             FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[o_THM] o
               check (fun th -> is_forall(concl th) &&
                 can (find_term (fun t -> try fst(dest_const t) = "o"
                                          with Failure _ -> false)) (concl th)
                                            &&
                 can (find_term (fun t -> t = `ring_carrier (k:A ring)`))
                   (concl th)))
             THEN FIRST_ASSUM ACCEPT_TAC;
             MATCH_ACCEPT_TAC GROUP_ISOMORPHISM_IMP_HOMOMORPHISM]];
         ALL_TAC]);
    by(CONJ_TAC THENL
        [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
         FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
         ALL_TAC]);
    by(CONJ_TAC THENL
        [MAP_EVERY X_GEN_TAC [`n:num`; `P:(B#B)option`] THEN STRIP_TAC THEN
         FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
            can (find_term (fun t -> try fst(dest_const t) = "ring_of_num"
                                     with Failure _ -> false)) (concl th) &&
            can (find_term (fun t -> t =
              `thta2:(B#B)option->((B->bool)#(B->bool))option`)) (concl th)))
                THEN
         ASM_REWRITE_TAC[];
         ALL_TAC]);
    by(EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [DISCH_TAC THEN
          UNDISCH_TAC `~(ring_char (k:A ring) divides n)` THEN
          REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
          MP_TAC(ISPECL [`subfield_generated (l:B ring) s`; `w:B->bool`;
            `m:B->bool`;
                         `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] RVH_SETUP) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
          MP_TAC(SPEC `n:num` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
            `ring_homomorphism (subring_generated (subfield_generated (l:B
              ring) s) w,
               (k:A ring)) ((e:(B->bool)->A) o
               ring_coset (subring_generated (subfield_generated l s) w) m)`)))
                 THEN
          REWRITE_TAC[o_THM; RING_OF_NUM_SUBRING_GENERATED] THEN
          DISCH_THEN(SUBST1_TAC o SYM) THEN
          MP_TAC(SPEC `ring_of_num (subfield_generated (l:B ring) s) n` (ASSUME
            `!z. z IN w ==>
                 (ring_coset (subring_generated (subfield_generated (l:B ring)
                   s) w)
                   m z =
                  ring_0(quotient_ring (subring_generated (subfield_generated l
                    s) w)
                   m) <=> z IN m)`)) THEN
          ANTS_TAC THENL
           [MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME `(m:B->bool) SUBSET w`))
             THEN
            FIRST_ASSUM ACCEPT_TAC;
            ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
          MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
          MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
          FIRST_ASSUM ACCEPT_TAC;
          UNDISCH_TAC
           `ec_cov_point (k:A ring) (gu:A,gr:A,gs:A,gt:A)
              (ec_map (e:(B->bool)->A) (thta2 (P:(B#B)option))) = NONE` THEN
          SPEC_TAC(`thta2 (P:(B#B)option):((B->bool)#(B->bool))option`,
                   `Q:((B->bool)#(B->bool))option`) THEN
          MATCH_MP_TAC option_INDUCT THEN
          REWRITE_TAC[FORALL_PAIR_THM; ec_map; ec_cov_point; option_DISTINCT]]);
    by(EXISTS_TAC
          `\g:B->B. ec_cov_mul (k:A ring) (ec_cov_inv k (gu:A,gr:A,gs:A,gt:A))
             (ec_cov_mul k
               ((\q:B#B#B#B.
                 ((e:(B->bool)->A) (ring_coset (subring_generated
                     (subfield_generated (l:B ring) s) w) m (FST q)),
                  e (ring_coset (subring_generated (subfield_generated l s) w) m
                      (FST(SND q))),
                  e (ring_coset (subring_generated (subfield_generated l s) w) m
                      (FST(SND(SND q)))),
                  e (ring_coset (subring_generated (subfield_generated l s) w) m
                      (SND(SND(SND q)))))) (g2 g)) (gu,gr,gs,gt))` THEN
         REWRITE_TAC[IN_ELIM_THM] THEN
         SUBGOAL_THEN
          `!g. g IN group_carrier (galois_group (KT,subfield_generated (l:B
            ring) s)
                                     (I:B->B)) /\ IMAGE g w = w
               ==> g IN group_carrier (inertia_group (KT,subfield_generated l
                 s) I
                        (subring_generated (subfield_generated l s) w) m)`
         ASSUME_TAC THENL
          [REPEAT STRIP_TAC THEN
           MATCH_MP_TAC CURVE_PLACE_INERTIA_OF_DECOMPOSITION_ALGCLOSED THEN
           MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
           ASM_REWRITE_TAC[IMAGE_I] THEN
           MATCH_MP_TAC GALOIS_IMP_FIELD_EXTENSION THEN FIRST_ASSUM ACCEPT_TAC;
           ALL_TAC]);
    by(SUBGOAL_THEN
       `!g. g IN group_carrier (galois_group (KT,subfield_generated (l:B ring)
         s)
                                  (I:B->B)) /\ IMAGE g w = w
            ==> ((e:(B->bool)->A) (ring_coset (subring_generated
                     (subfield_generated l s) w) m (FST((g2:(B->B)->B#B#B#B)
                       g))),
                 e (ring_coset (subring_generated (subfield_generated l s) w) m
                     (FST(SND(g2 g)))),
                 e (ring_coset (subring_generated (subfield_generated l s) w) m
                     (FST(SND(SND(g2 g))))),
                 e (ring_coset (subring_generated (subfield_generated l s) w) m
                     (SND(SND(SND(g2 g))))))
                IN ec_aut(k:A ring,
                  e (ring_coset (subring_generated (subfield_generated l s) w) m
                      (b1:B)),
                  e (ring_coset (subring_generated (subfield_generated l s) w)
                    m b2),
                  e (ring_coset (subring_generated (subfield_generated l s) w)
                    m b3),
                  e (ring_coset (subring_generated (subfield_generated l s) w)
                    m b4),
                  e (ring_coset (subring_generated (subfield_generated l s) w)
                    m b6))
                /\
                (!P. P IN ec_points(subfield_generated l s,
                       ring_sub l (t:B) (ring_of_num l 1728), ring_0 l, ring_0
                         l,
                       ring_mul l (ring_neg l (ring_of_num l 36))
                         (ring_pow l (ring_sub l t (ring_of_num l 1728)) 3),
                       ring_neg l (ring_pow l (ring_sub l t (ring_of_num l
                         1728)) 5))
                     ==> ec_cov_point k
                          (e (ring_coset (subring_generated (subfield_generated
                            l s)
                               w) m (FST(g2 g))),
                           e (ring_coset (subring_generated (subfield_generated
                             l s)
                               w) m (FST(SND(g2 g)))),
                           e (ring_coset (subring_generated (subfield_generated
                             l s)
                               w) m (FST(SND(SND(g2 g))))),
                           e (ring_coset (subring_generated (subfield_generated
                             l s)
                               w) m (SND(SND(SND(g2 g))))))
                          (ec_map e (thta2 P)) =
                         ec_map e
                          ((thta2:(B#B)option->((B->bool)#(B->bool))option)
                            (ec_map g P)))`
         ASSUME_TAC THENL
         [X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
          FIRST_ASSUM(MP_TAC o SPEC `g:B->B` o check (fun th ->
            is_forall(concl th) &&
            can (find_term (fun t -> t = `g2:(B->B)->B#B#B#B`)) (concl th) &&
            is_imp(snd(strip_forall(concl th))) &&
            is_exists(rand(snd(strip_forall(concl th)))))) THEN
          ANTS_TAC THENL
           [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          DISCH_THEN(X_CHOOSE_THEN `v1:B` (X_CHOOSE_THEN `v2:B`
            (X_CHOOSE_THEN `v3:B` (X_CHOOSE_THEN `v4:B` STRIP_ASSUME_TAC))))
              THEN
          FIRST_ASSUM(SUBST1_TAC o check (fun th ->
            concl th = `(g2:(B->B)->B#B#B#B) g = (v1,v2,v3,v4)`)) THEN
          REWRITE_TAC[FST; SND];
          ALL_TAC]);
    by(SUBGOAL_THEN
          `((v1:B),(v2:B),(v3:B),(v4:B)) IN ec_covs (subfield_generated (l:B
            ring) s)`
         ASSUME_TAC THENL
         [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
            concl th = `(g2:(B->B)->B#B#B#B) g = (v1,v2,v3,v4)`)) THEN
          FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
            lhs(concl th) = `(g2:(B->B)->B#B#B#B) g` &&
            not(rhs(concl th) = `(v1:B,v2:B,v3:B,v4:B)`))) THEN
          MATCH_MP_TAC EC_COVS_MUL THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC EC_COVS_INV THEN ASM_REWRITE_TAC[] THEN
          MP_TAC(GEN_REWRITE_RULE I [IN_EC_COVS] (ASSUME
            `((u:B),(r:B),(z:B),(t':B)) IN ec_covs (subfield_generated (l:B
              ring) s)`))
          THEN
          MP_TAC(CONJUNCT1(ASSUME
            `(g:B->B) IN group_carrier (galois_group (KT,subfield_generated
              (l:B ring)
               s) (I:B->B)) /\ IMAGE g w = w`)) THEN
          REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism; IN_EC_COVS]
            THEN
          MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_ISOMORPHISM_IMP_MONOMORPHISM;
                    RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                      RING_HOMOMORPHISM_IN_CARRIER];
          ALL_TAC]);
    by(MP_TAC(ISPECL [`subfield_generated (l:B ring) s`; `w:B->bool`;
      `m:B->bool`;
                        `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] RVH_SETUP) THEN
         ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
         MP_TAC(GEN_REWRITE_RULE I [IN_EC_COVS] (ASSUME
           `((v1:B),(v2:B),(v3:B),(v4:B)) IN ec_covs (subfield_generated (l:B
             ring) s)`))
         THEN STRIP_TAC THEN
         SUBGOAL_THEN
          `ring_sub l (t:B) (ring_of_num l 1728) IN
             ring_carrier (subfield_generated (l:B ring) s) /\
           ring_0 l IN ring_carrier (subfield_generated (l:B ring) s) /\
           ring_mul l (ring_neg l (ring_of_num l 36))
             (ring_pow l (ring_sub l t (ring_of_num l 1728)) 3) IN
             ring_carrier (subfield_generated (l:B ring) s) /\
           ring_neg l (ring_pow l (ring_sub l t (ring_of_num l 1728)) 5) IN
             ring_carrier (subfield_generated (l:B ring) s)`
         STRIP_ASSUME_TAC THENL
          [SUBGOAL_THEN
            `ring_0 (subfield_generated l s) = ring_0 (l:B ring) /\
             ring_neg (subfield_generated l s) = ring_neg l /\
             ring_mul (subfield_generated l s) = ring_mul l /\
             ring_sub (subfield_generated l s) = ring_sub l /\
             ring_pow (subfield_generated l s) = ring_pow l /\
             ring_of_num (subfield_generated l s) = ring_of_num l`
            (fun th -> REWRITE_TAC[GSYM th]) THENL
            [REWRITE_TAC[SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED;
                         RING_POW_SUBFIELD_GENERATED;
                           RING_OF_NUM_SUBFIELD_GENERATED];
             SIMP_TAC[RING_SUB; RING_OF_NUM; RING_0; RING_MUL; RING_NEG;
               RING_POW;
                      ASSUME `(t:B) IN ring_carrier (subfield_generated l s)`]];
           ALL_TAC] THEN
         SUBGOAL_THEN
          `~((e:(B->bool)->A) (ring_coset (subring_generated
               (subfield_generated (l:B ring) s) w) m (v1:B)) = ring_0 (k:A
                 ring))`
         ASSUME_TAC THENL
          [MP_TAC(ISPECL
            [`quotient_ring (subring_generated (subfield_generated (l:B ring)
              s) w) m`;
             `k:A ring`; `e:(B->bool)->A`;
             `ring_coset (subring_generated (subfield_generated (l:B ring) s)
               w) m
               (v1:B)`] RING_MONOMORPHISM_EQ_0) THEN
           ANTS_TAC THENL
            [CONJ_TAC THENL
              [MATCH_MP_TAC RING_ISOMORPHISM_IMP_MONOMORPHISM THEN
               FIRST_ASSUM ACCEPT_TAC;
               FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
             DISCH_THEN SUBST1_TAC] THEN
           MP_TAC(SPEC `v1:B` (ASSUME
            `!z. z IN w ==>
                 (ring_coset (subring_generated (subfield_generated (l:B ring)
                   s) w)
                   m z =
                  ring_0(quotient_ring (subring_generated (subfield_generated l
                    s) w)
                   m) <=> z IN m)`)) THEN
           ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
           MP_TAC(ISPECL [`subfield_generated (l:B ring) s`; `w:B->bool`;
             `m:B->bool`;
                          `v1:B`] TWS_VAL_UNIT_EQ) THEN
           ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
           ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
           MP_TAC(ISPECL [`subfield_generated (l:B ring) s`; `w:B->bool`;
             `v1:B`]
             RING_UNIT_SUBRING_OF_FIELD) THEN
           ASM_REWRITE_TAC[];
           ALL_TAC]);
    by(CONJ_TAC THENL
         [REWRITE_TAC[IN_EC_AUT; IN_EC_COVS] THEN
          (let th = REWRITE_RULE[o_THM] (ASSUME
             `!x:B. x IN w ==> ((e:(B->bool)->A) o ring_coset (subring_generated
                (subfield_generated (l:B ring) s) w) m) x IN ring_carrier (k:A
                  ring)`) in
           ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
           FIRST
            [MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC;
             MATCH_MP_TAC WVF_COV_HOM THEN
             EXISTS_TAC `quotient_ring (subring_generated
                (subfield_generated (l:B ring) s) w) m` THEN
             ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
             (FIRST_ASSUM ACCEPT_TAC ORELSE
              (MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
               FIRST_ASSUM ACCEPT_TAC) ORELSE
              (FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC))]);
          ALL_TAC]);
    by(X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
         FIRST_ASSUM(MP_TAC o SPEC `P:(B#B)option` o check (fun th ->
           is_forall(concl th) &&
           can (find_term ((=) `ec_map (g:B->B)`)) (concl th) &&
           can (find_term ((=)
             `thta2:(B#B)option->((B->bool)#(B->bool))option`)) (concl th)))
               THEN
         ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)]
           THEN
         CONV_TAC SYM_CONV THEN MATCH_MP_TAC WVF_COV_POINT_HOM THEN
         MAP_EVERY EXISTS_TAC
          [`ring_coset (subring_generated (subfield_generated (l:B ring) s) w) m
             (b1:B)`;
           `ring_coset (subring_generated (subfield_generated (l:B ring) s) w) m
             (b2:B)`;
           `ring_coset (subring_generated (subfield_generated (l:B ring) s) w) m
             (b3:B)`;
           `ring_coset (subring_generated (subfield_generated (l:B ring) s) w) m
             (b4:B)`;
           `ring_coset (subring_generated (subfield_generated (l:B ring) s) w) m
             (b6:B)`]);
    by(REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN FIRST_ASSUM
            ACCEPT_TAC;
          FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC]);
    by(MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN GEN_REWRITE_TAC I [GSYM IN] THEN
         MP_TAC(ISPECL
          [`quotient_ring (subring_generated (subfield_generated (l:B ring) s)
            w) m`;
           `ring_coset (subring_generated (subfield_generated (l:B ring) s) w) m
             (b1:B)`;
           `ring_coset (subring_generated (subfield_generated (l:B ring) s) w) m
             (b2:B)`;
           `ring_coset (subring_generated (subfield_generated (l:B ring) s) w) m
             (b3:B)`;
           `ring_coset (subring_generated (subfield_generated (l:B ring) s) w) m
             (b4:B)`;
           `ring_coset (subring_generated (subfield_generated (l:B ring) s) w) m
             (b6:B)`] EC_GROUP) THEN
         ANTS_TAC THENL
          [REPEAT CONJ_TAC THEN
           (FIRST_ASSUM ACCEPT_TAC ORELSE
            (FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC));
           DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1)] THEN
         FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
           check (fun th -> let c = concl th in
             is_comb c && rand c =
               `thta2:(B#B)option->((B->bool)#(B->bool))option` &&
             (try fst(dest_const(fst(strip_comb c))) = "group_homomorphism"
              with Failure _ -> false))) THEN
         REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
         DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
         MP_TAC(ISPECL
          [`subfield_generated (l:B ring) s`;
           `ring_sub l (t:B) (ring_of_num l 1728)`; `ring_0(l:B ring)`;
           `ring_0(l:B ring)`;
           `ring_mul l (ring_neg l (ring_of_num l 36))
             (ring_pow l (ring_sub l (t:B) (ring_of_num (l:B ring) 1728)) 3)`;
           `ring_neg l (ring_pow l (ring_sub l (t:B) (ring_of_num (l:B ring)
             1728)) 5)`]
          EC_GROUP) THEN
         ANTS_TAC THENL
          [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
           DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
         FIRST_ASSUM ACCEPT_TAC);
    by(SUBGOAL_THEN
          `ring_sub l (t:B) (ring_of_num l 1728) IN
             ring_carrier (subfield_generated (l:B ring) s) /\
           ring_0 l IN ring_carrier (subfield_generated (l:B ring) s) /\
           ring_mul l (ring_neg l (ring_of_num l 36))
             (ring_pow l (ring_sub l t (ring_of_num l 1728)) 3) IN
             ring_carrier (subfield_generated (l:B ring) s) /\
           ring_neg l (ring_pow l (ring_sub l t (ring_of_num l 1728)) 5) IN
             ring_carrier (subfield_generated (l:B ring) s)`
         STRIP_ASSUME_TAC THENL
          [SUBGOAL_THEN
            `ring_0 (subfield_generated l s) = ring_0 (l:B ring) /\
             ring_neg (subfield_generated l s) = ring_neg l /\
             ring_mul (subfield_generated l s) = ring_mul l /\
             ring_sub (subfield_generated l s) = ring_sub l /\
             ring_pow (subfield_generated l s) = ring_pow l /\
             ring_of_num (subfield_generated l s) = ring_of_num l`
            (fun th -> REWRITE_TAC[GSYM th]) THENL
            [REWRITE_TAC[SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED;
                         RING_POW_SUBFIELD_GENERATED;
                           RING_OF_NUM_SUBFIELD_GENERATED];
             SIMP_TAC[RING_SUB; RING_OF_NUM; RING_0; RING_MUL; RING_NEG;
               RING_POW;
                      ASSUME `(t:B) IN ring_carrier (subfield_generated l s)`]];
           ALL_TAC]);
    by(SUBGOAL_THEN
          `!P. P IN ec_points(subfield_generated (l:B ring) s,
                 ring_sub l (t:B) (ring_of_num l 1728), ring_0 l, ring_0 l,
                 ring_mul l (ring_neg l (ring_of_num l 36))
                   (ring_pow l (ring_sub l t (ring_of_num l 1728)) 3),
                 ring_neg l (ring_pow l (ring_sub l t (ring_of_num l 1728)) 5))
               ==> ec_map (e:(B->bool)->A)
                     ((thta2:(B#B)option->((B->bool)#(B->bool))option) P) IN
                   ec_points(k:A ring,
                    e (ring_coset (subring_generated (subfield_generated l s)
                      w) m
                        (b1:B)),
                    e (ring_coset (subring_generated (subfield_generated l s)
                      w) m b2),
                    e (ring_coset (subring_generated (subfield_generated l s)
                      w) m b3),
                    e (ring_coset (subring_generated (subfield_generated l s)
                      w) m b4),
                    e (ring_coset (subring_generated (subfield_generated l s)
                      w) m b6))`
         ASSUME_TAC THENL
         [MP_TAC(ISPECL [`subfield_generated (l:B ring) s`; `w:B->bool`;
           `m:B->bool`;
                         `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] RVH_SETUP) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
          (let th = REWRITE_RULE[o_THM] (ASSUME
             `!x:B. x IN w ==> ((e:(B->bool)->A) o ring_coset (subring_generated
                (subfield_generated (l:B ring) s) w) m) x IN ring_carrier (k:A
                  ring)`) in
           SUBGOAL_THEN
            `group_homomorphism
              (ec_group(subfield_generated (l:B ring) s,
                 ring_sub l (t:B) (ring_of_num l 1728), ring_0 l, ring_0 l,
                 ring_mul l (ring_neg l (ring_of_num l 36))
                   (ring_pow l (ring_sub l t (ring_of_num l 1728)) 3),
                 ring_neg l (ring_pow l (ring_sub l t (ring_of_num l 1728)) 5)),
               ec_group(k:A ring,
                (e:(B->bool)->A) (ring_coset (subring_generated
                    (subfield_generated l s) w) m (b1:B)),
                e (ring_coset (subring_generated (subfield_generated l s) w) m
                  b2),
                e (ring_coset (subring_generated (subfield_generated l s) w) m
                  b3),
                e (ring_coset (subring_generated (subfield_generated l s) w) m
                  b4),
                e (ring_coset (subring_generated (subfield_generated l s) w) m
                  b6)))
              (ec_map e o
               (thta2:(B#B)option->((B->bool)#(B->bool))option))`
           MP_TAC THENL
            [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
             EXISTS_TAC
              `ec_group(quotient_ring (subring_generated
                   (subfield_generated (l:B ring) s) w) m,
                ring_coset (subring_generated (subfield_generated l s) w) m
                  (b1:B),
                ring_coset (subring_generated (subfield_generated l s) w) m b2,
                ring_coset (subring_generated (subfield_generated l s) w) m b3,
                ring_coset (subring_generated (subfield_generated l s) w) m b4,
                ring_coset (subring_generated (subfield_generated l s) w) m
                  b6)` THEN
             CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
             MATCH_MP_TAC EC_MAP_GROUP_HOMOMORPHISM THEN
             ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM];
             ALL_TAC] THEN
           REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; o_THM] THEN
           DISCH_THEN(MP_TAC o CONJUNCT1) THEN
           MP_TAC(ISPECL
            [`subfield_generated (l:B ring) s`;
             `ring_sub l (t:B) (ring_of_num l 1728)`; `ring_0(l:B ring)`;
             `ring_0(l:B ring)`;
             `ring_mul l (ring_neg l (ring_of_num l 36))
               (ring_pow l (ring_sub l (t:B) (ring_of_num (l:B ring) 1728)) 3)`;
             `ring_neg l (ring_pow l (ring_sub l (t:B) (ring_of_num (l:B ring)
               1728))
                5)`] EC_GROUP) THEN
           ANTS_TAC THENL
            [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
             DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
           MP_TAC(ISPECL
            [`k:A ring`;
             `(e:(B->bool)->A) (ring_coset (subring_generated
                 (subfield_generated (l:B ring) s) w) m (b1:B))`;
             `(e:(B->bool)->A) (ring_coset (subring_generated
                 (subfield_generated (l:B ring) s) w) m (b2:B))`;
             `(e:(B->bool)->A) (ring_coset (subring_generated
                 (subfield_generated (l:B ring) s) w) m (b3:B))`;
             `(e:(B->bool)->A) (ring_coset (subring_generated
                 (subfield_generated (l:B ring) s) w) m (b4:B))`;
             `(e:(B->bool)->A) (ring_coset (subring_generated
                 (subfield_generated (l:B ring) s) w) m (b6:B))`] EC_GROUP) THEN
           ANTS_TAC THENL
            [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
             REPEAT CONJ_TAC THEN MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC;
             DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
           DISCH_THEN ACCEPT_TAC);
          ALL_TAC]);
    by(let key2chk th =
         can (find_term ((=)
           `thta2:(B#B)option->((B->bool)#(B->bool))option`)) (concl th) &&
         can (find_term (fun t -> try fst(dest_const t) = "ec_aut"
                                  with Failure _ -> false)) (concl th) in
       let th101 = REWRITE_RULE[o_THM] (ASSUME
         `!x:B. x IN w ==> ((e:(B->bool)->A) o ring_coset (subring_generated
            (subfield_generated (l:B ring) s) w) m) x IN ring_carrier (k:A
              ring)`) in
       let ebs = [`(e:(B->bool)->A) (ring_coset (subring_generated
                     (subfield_generated (l:B ring) s) w) m (b1:B))`;
                  `(e:(B->bool)->A) (ring_coset (subring_generated
                     (subfield_generated (l:B ring) s) w) m (b2:B))`;
                  `(e:(B->bool)->A) (ring_coset (subring_generated
                     (subfield_generated (l:B ring) s) w) m (b3:B))`;
                  `(e:(B->bool)->A) (ring_coset (subring_generated
                     (subfield_generated (l:B ring) s) w) m (b4:B))`;
                  `(e:(B->bool)->A) (ring_coset (subring_generated
                     (subfield_generated (l:B ring) s) w) m (b6:B))`] in
       let egt g = subst [g,`g:B->B`]
         `((e:(B->bool)->A) (ring_coset (subring_generated
             (subfield_generated (l:B ring) s) w) m (FST((g2:(B->B)->B#B#B#B)
               g))),
           e (ring_coset (subring_generated (subfield_generated l s) w) m
               (FST(SND(g2 g)))),
           e (ring_coset (subring_generated (subfield_generated l s) w) m
               (FST(SND(SND(g2 g))))),
           e (ring_coset (subring_generated (subfield_generated l s) w) m
               (SND(SND(SND(g2 g))))))` in
       let decg g = subst [g,`g:B->B`]
         `(g:B->B) IN group_carrier (galois_group (KT,subfield_generated (l:B
           ring) s)
            (I:B->B)) /\ IMAGE g w = w` in
        MATCH_MP_TAC(TAUT `!p q. p /\ (p ==> q) ==> p /\ q`) THEN
        CONJ_TAC THENL
        [X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
         FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME (decg `g:B->B`)) o check
           key2chk) THEN
         DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
         MP_TAC(ISPECL ([`k:A ring`] @ ebs @ [`(gu:A,gr:A,gs:A,gt:A)`; egt
           `g:B->B`])
           EC_AUT_CONJ_COV_POINT) THEN
         ANTS_TAC THENL
          [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC th101 THEN
           FIRST_ASSUM ACCEPT_TAC;
           ALL_TAC] THEN
         DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
         DISCH_TAC]);
    by(SUBGOAL_THEN
         (mk_forall(`g:B->B`, mk_forall(`g':B->B`, mk_imp(
            mk_conj(decg `g:B->B`, decg `g':B->B`),
            mk_eq(egt gg, list_mk_comb(`ec_cov_mul (k:A ring)`,
              [egt `g':B->B`; egt `g:B->B`]))))))
         ASSUME_TAC THENL
        [X_GEN_TAC `g:B->B` THEN X_GEN_TAC `g':B->B` THEN STRIP_TAC THEN
         SUBGOAL_THEN (decg gg) STRIP_ASSUME_TAC THENL
          [CONJ_TAC THENL
            [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
             REWRITE_TAC[GALOIS_GROUP; IMAGE_o] THEN ASM_REWRITE_TAC[]];
           ALL_TAC];
         ALL_TAC]);
    by(getdat `g:B->B` [`p1:B`; `p2:B`; `p3:B`; `p4:B`] THEN
         getdat `g':B->B` [`q1:B`; `q2:B`; `q3:B`; `q4:B`] THEN
         getdat gg [`o1:B`; `o2:B`; `o3:B`; `o4:B`]);
    by(FIRST_ASSUM(MP_TAC o SPECL [`g:B->B`; `g':B->B`;
            `p1:B`; `p2:B`; `p3:B`; `p4:B`; `q1:B`; `q2:B`; `q3:B`; `q4:B`;
            `o1:B`; `o2:B`; `o3:B`; `o4:B`] o check c5chk) THEN
         ANTS_TAC THENL
          [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
           FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
           ALL_TAC]);
    by(DISCH_TAC THEN MP_TAC(ISPECL [`subfield_generated (l:B ring) s`;
      `w:B->bool`; `m:B->bool`;
                        `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] RVH_SETUP) THEN
         ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
         (let rd x = mk_comb(`ring_coset (subring_generated
               (subfield_generated (l:B ring) s) w) m`, x) in
          MP_TAC(ISPECL ([`quotient_ring (subring_generated
               (subfield_generated (l:B ring) s) w) m`; `k:A ring`;
               `e:(B->bool)->A`] @
             map rd [`q1:B`; `q2:B`; `q3:B`; `q4:B`;
                     `p1:B`; `p2:B`; `p3:B`; `p4:B`]) EC_COV_INV_MUL_MAP) THEN
          ANTS_TAC THENL
           [REPEAT CONJ_TAC THEN
            (FIRST_ASSUM ACCEPT_TAC ORELSE
             (MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
              FIRST_ASSUM ACCEPT_TAC) ORELSE
             (FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC));
            DISCH_THEN(MP_TAC o SPECL (map rd [`o1:B`; `o2:B`; `o3:B`; `o4:B`])
              o
              CONJUNCT2)] THEN
          DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th o
            check (fun th' -> is_eq(concl th') &&
              can (find_term (fun t -> try fst(dest_const t) = "ec_cov_mul"
                                       with Failure _ -> false)) (lhs(concl
                                         th')) &&
              can (find_term ((=) `o1:B`)) (concl th')))) THEN
          DISCH_THEN(SUBST1_TAC o SYM) THEN
          FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
            concl th = `(g2:(B->B)->B#B#B#B) g = (p1,p2,p3,p4)`)) THEN
          FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
            concl th = `(g2:(B->B)->B#B#B#B) g' = (q1,q2,q3,q4)`)) THEN
          FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
            is_eq(concl th) && rhs(concl th) = `(o1:B,o2:B,o3:B,o4:B)` &&
            is_comb(lhs(concl th)) && rator(lhs(concl th)) =
              `g2:(B->B)->B#B#B#B`))
          THEN REWRITE_TAC[FST; SND]));
    by((let rd x = mk_comb(`ring_coset (subring_generated
               (subfield_generated (l:B ring) s) w) m`, x) in
          MP_TAC(ISPECL ([`quotient_ring (subring_generated
               (subfield_generated (l:B ring) s) w) m`; `k:A ring`;
               `e:(B->bool)->A`] @
             map rd [`q1:B`; `q2:B`; `q3:B`; `q4:B`;
                     `p1:B`; `p2:B`; `p3:B`; `p4:B`]) EC_COV_INV_MUL_MAP) THEN
          ANTS_TAC THENL
           [REPEAT CONJ_TAC THEN
            (FIRST_ASSUM ACCEPT_TAC ORELSE
             (MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
              FIRST_ASSUM ACCEPT_TAC) ORELSE
             (FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC));
            DISCH_THEN(MP_TAC o SPECL (map rd [`o1:B`; `o2:B`; `o3:B`; `o4:B`])
              o
              CONJUNCT2)] THEN
          DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th o
            check (fun th' -> is_eq(concl th') &&
              can (find_term (fun t -> try fst(dest_const t) = "ec_cov_mul"
                                       with Failure _ -> false)) (lhs(concl
                                         th')) &&
              can (find_term ((=) `o1:B`)) (concl th')))) THEN
          DISCH_THEN(ACCEPT_TAC o SYM)));
    by(MATCH_MP_TAC(TAUT `!p q. p /\ (p ==> q) ==> p /\ q`) THEN
         CONJ_TAC THENL
        [X_GEN_TAC `g:B->B` THEN X_GEN_TAC `g':B->B` THEN DISCH_TAC THEN
         (fun (asl,w as gl) ->
           let cj = ASSUME (mk_conj(decg `g:B->B`, decg `g':B->B`)) in
           let key2 = snd(find (key2chk o snd) asl) in
           let mem th = CONJUNCT1(GEN_REWRITE_RULE I [IN_EC_AUT_GEN]
                          (CONJUNCT1(MATCH_MP key2 th))) in
           let G = `ec_cov_group (k:A ring)` in
           let inG v = mk_comb(mk_comb(`(IN):(A#A#A#A)->(A#A#A#A->bool)->bool`,
             v),
                          mk_comb(`group_carrier:(A#A#A#A)group->A#A#A#A->bool`,
                                       G)) in
           (FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th cj]) THEN
            MP_TAC(CONJ (mem (CONJUNCT2 cj)) (CONJ (mem (CONJUNCT1 cj))
              (ASSUME `(gu:A,gr:A,gs:A,gt:A) IN ec_covs (k:A ring)`))) THEN
            SPEC_TAC(egt `g':B->B`, `x:A#A#A#A`) THEN
            SPEC_TAC(egt `g:B->B`, `y:A#A#A#A`) THEN
            SPEC_TAC(`(gu:A,gr:A,gs:A,gt:A)`, `c:A#A#A#A`) THEN
            MP_TAC(MATCH_MP EC_COV_GROUP (ASSUME `field (k:A ring)`)) THEN
            DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
            REPEAT GEN_TAC THEN STRIP_TAC THEN
            SUBGOAL_THEN
             (mk_forall(`z:A#A#A#A`, mk_imp(inG `z:A#A#A#A`,
               mk_eq(list_mk_comb(`group_mul (ec_cov_group (k:A ring))`,
                      [`c:A#A#A#A`; list_mk_comb(`group_mul (ec_cov_group (k:A
                        ring))`,
                        [`group_inv (ec_cov_group (k:A ring)) c`;
                          `z:A#A#A#A`])]),
                     `z:A#A#A#A`))))
             ASSUME_TAC THENL
             [SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID;
               GROUP_INV;
                       ASSUME (inG `c:A#A#A#A`)];
              ALL_TAC] THEN
            SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV;
                     ASSUME (inG `c:A#A#A#A`); ASSUME (inG `x:A#A#A#A`);
                     ASSUME (inG `y:A#A#A#A`)] THEN
            FIRST_ASSUM((fun th -> SIMP_TAC[th; GROUP_MUL; GROUP_INV;
                     ASSUME (inG `c:A#A#A#A`); ASSUME (inG `x:A#A#A#A`);
                     ASSUME (inG `y:A#A#A#A`)]) o check (fun th ->
                       is_forall(concl th) &&
                       fst(dest_var(fst(dest_forall(concl th)))) = "z"))) gl);
         DISCH_TAC]);
    by(MATCH_MP_TAC(TAUT `!p q. p /\ (p ==> q) ==> p /\ q`) THEN
         CONJ_TAC THENL
        [X_GEN_TAC `g:B->B` THEN X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
         (fun (asl,w as gl) ->
           let cj = snd(hd asl) in
           let dg = CONJUNCT1 cj and pp = CONJUNCT2 cj in
           let key2 = snd(find (key2chk o snd) asl) in
           let k2 = MATCH_MP key2 dg in
           let k2c = MP (SPEC `P:(B#B)option` (CONJUNCT2 k2)) pp in
           let fpts = snd(find (fun (_,th) ->
             let c = snd(strip_forall(concl th)) in
             is_imp c && is_comb(rand c) &&
             (try fst(dest_const(fst(strip_comb(rand(rand c))))) = "ec_points"
               &&
                  can (find_term ((=)
                    `thta2:(B#B)option->((B->bool)#(B->bool))option`)) c
              with Failure _ -> false)) asl) in
           let fp = MP (SPEC `P:(B#B)option` fpts) pp in
           (MP_TAC(ISPECL ([`k:A ring`] @ ebs @
               [`(gu:A,gr:A,gs:A,gt:A)`; egt `g:B->B`]) EC_AUT_CONJ_COV_POINT)
                 THEN
            ANTS_TAC THENL
             [ASM_REWRITE_TAC[CONJUNCT1 k2] THEN REPEAT CONJ_TAC THEN
              MATCH_MP_TAC th101 THEN FIRST_ASSUM ACCEPT_TAC;
              ALL_TAC] THEN
            DISCH_THEN(MP_TAC o C MP fp o
              SPEC `ec_map (e:(B->bool)->A) (thta2 (P:(B#B)option))` o
                CONJUNCT2)
            THEN REWRITE_TAC[k2c] THEN DISCH_THEN ACCEPT_TAC) gl);
         DISCH_TAC]);
    by(MATCH_MP_TAC(TAUT `!p q. q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC);
    by(X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
         (fun (asl,w as gl) ->
           let cj = snd(hd asl) in
           let dg = CONJUNCT1 cj in
           let key2 = snd(find (key2chk o snd) asl) in
           let k2 = MATCH_MP key2 dg in
           let mem = CONJUNCT1(GEN_REWRITE_RULE I [IN_EC_AUT_GEN] (CONJUNCT1
             k2)) in
           let G = `ec_cov_group (k:A ring)` in
           let inG v = mk_comb(mk_comb(`(IN):(A#A#A#A)->(A#A#A#A->bool)->bool`,
             v),
                          mk_comb(`group_carrier:(A#A#A#A)group->A#A#A#A->bool`,
                                       G)) in
           let gs = [GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LINV;
             GROUP_MUL_LID;
                     GROUP_MUL_RID; GROUP_INV; GROUP_MUL; GROUP_ID] in
           (SUBGOAL_THEN (mk_eq(egt `g:B->B`,
              `(ring_1 (k:A ring), ring_0 k, ring_0 k, ring_0 k)`)) ASSUME_TAC
                THENL
             [MP_TAC (CONJ mem (CONJ (ASSUME
                `(gu:A,gr:A,gs:A,gt:A) IN ec_covs (k:A ring)`) (CONJUNCT2 cj)))
                  THEN
              SPEC_TAC(egt `g:B->B`, `x:A#A#A#A`) THEN
              SPEC_TAC(`(gu:A,gr:A,gs:A,gt:A)`, `c:A#A#A#A`) THEN
              MP_TAC(MATCH_MP EC_COV_GROUP (ASSUME `field (k:A ring)`)) THEN
              DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
              REPEAT GEN_TAC THEN STRIP_TAC THEN
              FIRST_X_ASSUM(MP_TAC o AP_TERM
                (mk_comb(`group_mul (ec_cov_group (k:A ring))`, `c:A#A#A#A`)) o
                check (is_eq o concl)) THEN
              SIMP_TAC(gs @ [ASSUME (inG `c:A#A#A#A`); ASSUME (inG
                `x:A#A#A#A`)]) THEN
              DISCH_THEN(MP_TAC o C AP_THM
                (mk_comb(`group_inv (ec_cov_group (k:A ring))`, `c:A#A#A#A`)) o
                AP_TERM `group_mul (ec_cov_group (k:A ring))`) THEN
              SIMP_TAC([GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_RID;
                GROUP_INV;
                        GROUP_MUL; GROUP_ID] @
                       [ASSUME (inG `c:A#A#A#A`); ASSUME (inG `x:A#A#A#A`)]);
              ALL_TAC]) gl));
    by(getdat `g:B->B` [`v1:B`; `v2:B`; `v3:B`; `v4:B`] THEN
         MP_TAC(ISPECL [`subfield_generated (l:B ring) s`; `w:B->bool`;
           `m:B->bool`;
                        `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] RVH_SETUP) THEN
         ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
         (let Q = `quotient_ring (subring_generated
                     (subfield_generated (l:B ring) s) w) m` in
          let rd x = mk_comb(`ring_coset (subring_generated
               (subfield_generated (l:B ring) s) w) m`, x) in
          let ehom = MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM (ASSUME
            (list_mk_comb(`ring_isomorphism:((B->bool)ring#A
              ring)->((B->bool)->A)->bool`,
               [mk_pair(Q,`k:A ring`); `e:(B->bool)->A`]))) in
          let einj = CONJUNCT2(GEN_REWRITE_RULE I [ring_monomorphism]
            (MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM (ASSUME
            (list_mk_comb(`ring_isomorphism:((B->bool)ring#A
              ring)->((B->bool)->A)->bool`,
               [mk_pair(Q,`k:A ring`); `e:(B->bool)->A`]))))) in
          SUBGOAL_THEN
           (list_mk_conj
             [mk_eq(rd `v1:B`, mk_comb(`ring_1:(B->bool)ring->(B->bool)`, Q));
              mk_eq(rd `v2:B`, mk_comb(`ring_0:(B->bool)ring->(B->bool)`, Q));
              mk_eq(rd `v3:B`, mk_comb(`ring_0:(B->bool)ring->(B->bool)`, Q));
              mk_eq(rd `v4:B`, mk_comb(`ring_0:(B->bool)ring->(B->bool)`, Q))])
           STRIP_ASSUME_TAC THENL
           [FIRST_ASSUM(MP_TAC o check (fun th -> concl th = mk_eq(egt `g:B->B`,
              `(ring_1 (k:A ring), ring_0 k, ring_0 k, ring_0 k)`))) THEN
            FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
              concl th = `(g2:(B->B)->B#B#B#B) g = (v1,v2,v3,v4)`)) THEN
            REWRITE_TAC[FST; SND; PAIR_EQ] THEN STRIP_TAC THEN
            REPEAT CONJ_TAC THEN MATCH_MP_TAC einj THEN
            ASM_REWRITE_TAC[RING_0; RING_1; MATCH_MP RING_HOMOMORPHISM_1 ehom;
                            MATCH_MP RING_HOMOMORPHISM_0 ehom] THEN
            FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            ALL_TAC]));
    by((fun (asl,w as gl) ->
          let dgc = snd(find (fun (_,th) -> is_conj(concl th) &&
                      fst(dest_conj(concl th)) = decg `g:B->B`) asl) in
          let gal = REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM]
                      (CONJUNCT1(CONJUNCT1 dgc)) in
          let fixk = REWRITE_RULE[I_THM] (CONJUNCT2(CONJUNCT2 gal)) in
          let mono = MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM
                      (REWRITE_RULE[ring_automorphism] (CONJUNCT1(CONJUNCT2
                        gal))) in
          (SUBGOAL_THEN
            `(g:B->B) (ring_sub l (t:B) (ring_of_num l 1728)) =
               ring_sub l t (ring_of_num l 1728) /\
             g (ring_0 l) = ring_0 (l:B ring) /\
             g (ring_mul l (ring_neg l (ring_of_num l 36))
                 (ring_pow l (ring_sub l t (ring_of_num l 1728)) 3)) =
               ring_mul l (ring_neg l (ring_of_num l 36))
                 (ring_pow l (ring_sub l t (ring_of_num l 1728)) 3) /\
             g (ring_neg l (ring_pow l (ring_sub l t (ring_of_num l 1728)) 5)) =
               ring_neg l (ring_pow l (ring_sub l t (ring_of_num l 1728)) 5)`
            STRIP_ASSUME_TAC THENL
            [REPEAT CONJ_TAC THEN MATCH_MP_TAC fixk THEN
             (SUBGOAL_THEN
              `ring_0 KT = ring_0 (l:B ring) /\ ring_neg KT = ring_neg l /\
               ring_mul KT = ring_mul l /\ ring_sub KT = ring_sub l /\
               ring_pow KT = ring_pow l /\ ring_of_num KT = ring_of_num l`
              (fun th -> REWRITE_TAC[GSYM th]) THENL
              [EXPAND_TAC "KT" THEN
               REWRITE_TAC[SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED;
                           RING_POW_SUBFIELD_GENERATED;
                             RING_OF_NUM_SUBFIELD_GENERATED];
               SIMP_TAC[RING_SUB; RING_OF_NUM; RING_0; RING_MUL; RING_NEG;
                 RING_POW;
                        ASSUME `(t:B) IN ring_carrier KT`]]);
             ALL_TAC] THEN
           MP_TAC(ISPECL
            [`subfield_generated (l:B ring) s`; `subfield_generated (l:B ring)
              s`;
             `g:B->B`;
             `ring_sub l (t:B) (ring_of_num l 1728)`; `ring_0(l:B ring)`;
             `ring_0(l:B ring)`;
             `ring_mul l (ring_neg l (ring_of_num l 36))
               (ring_pow l (ring_sub l (t:B) (ring_of_num (l:B ring) 1728)) 3)`;
             `ring_neg l (ring_pow l (ring_sub l (t:B) (ring_of_num (l:B ring)
               1728))
                5)`] EC_MAP_GROUP_HOMOMORPHISM) THEN
           ASM_REWRITE_TAC[mono] THEN DISCH_TAC) gl));
    by(MP_TAC(GEN_REWRITE_RULE I [IN_EC_COVS] (ASSUME
           `((u:B),(r:B),(z:B),(t':B)) IN ec_covs (subfield_generated (l:B
             ring) s)`))
         THEN STRIP_TAC THEN
         MP_TAC(ISPECL
          [`subfield_generated (l:B ring) s`;
           `ring_sub l (t:B) (ring_of_num l 1728)`; `ring_0(l:B ring)`;
           `ring_0(l:B ring)`;
           `ring_mul l (ring_neg l (ring_of_num l 36))
             (ring_pow l (ring_sub l (t:B) (ring_of_num (l:B ring) 1728)) 3)`;
           `ring_neg l (ring_pow l (ring_sub l (t:B) (ring_of_num (l:B ring)
             1728))
              5)`; `u:B`; `r:B`; `z:B`; `t':B`] EC_COV_GROUP_ISOMORPHISM) THEN
         ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
         FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th -> is_eq(concl
           th) &&
           (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "ec_cov" &&
                rand(lhs(concl th)) = `(u:B,r:B,z:B,t':B)`
            with Failure _ -> false))) THEN
         DISCH_TAC THEN
         SUBGOAL_THEN
          `!X. X IN ec_points(subfield_generated (l:B ring) s,
                 ring_sub l (t:B) (ring_of_num l 1728), ring_0 l, ring_0 l,
                 ring_mul l (ring_neg l (ring_of_num l 36))
                   (ring_pow l (ring_sub l t (ring_of_num l 1728)) 3),
                 ring_neg l (ring_pow l (ring_sub l t (ring_of_num l 1728)) 5))
               ==> (thta2:(B#B)option->((B->bool)#(B->bool))option) X IN
                   ec_points(quotient_ring (subring_generated
                      (subfield_generated l s) w) m,
                    ring_coset (subring_generated (subfield_generated l s) w) m
                      b1,
                    ring_coset (subring_generated (subfield_generated l s) w) m
                      b2,
                    ring_coset (subring_generated (subfield_generated l s) w) m
                      b3,
                    ring_coset (subring_generated (subfield_generated l s) w) m
                      b4,
                    ring_coset (subring_generated (subfield_generated l s) w) m
                      b6)`
         ASSUME_TAC THENL
          [X_GEN_TAC `X:(B#B)option` THEN DISCH_TAC THEN
           MP_TAC((ISPECL
            [`quotient_ring (subring_generated (subfield_generated (l:B ring)
              s) w) m`;
             `ring_coset (subring_generated (subfield_generated (l:B ring) s)
               w) m
               (b1:B)`;
             `ring_coset (subring_generated (subfield_generated (l:B ring) s)
               w) m
               (b2:B)`;
             `ring_coset (subring_generated (subfield_generated (l:B ring) s)
               w) m
               (b3:B)`;
             `ring_coset (subring_generated (subfield_generated (l:B ring) s)
               w) m
               (b4:B)`;
             `ring_coset (subring_generated (subfield_generated (l:B ring) s)
               w) m
               (b6:B)`] EC_GROUP)) THEN
           ANTS_TAC THENL
            [REPEAT CONJ_TAC THEN
             (FIRST_ASSUM ACCEPT_TAC ORELSE
              (FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC));
             DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1)] THEN
           FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
             check (fun th -> let c = concl th in
               is_comb c && rand c =
                 `thta2:(B#B)option->((B->bool)#(B->bool))option` &&
               (try fst(dest_const(fst(strip_comb c))) = "group_homomorphism"
                with Failure _ -> false))) THEN
           REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
           DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
           MP_TAC(ISPECL
            [`subfield_generated (l:B ring) s`;
             `ring_sub l (t:B) (ring_of_num l 1728)`; `ring_0(l:B ring)`;
             `ring_0(l:B ring)`;
             `ring_mul l (ring_neg l (ring_of_num l 36))
               (ring_pow l (ring_sub l (t:B) (ring_of_num (l:B ring) 1728)) 3)`;
             `ring_neg l (ring_pow l (ring_sub l (t:B) (ring_of_num (l:B ring)
               1728))
                5)`] EC_GROUP) THEN
           ANTS_TAC THENL
            [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
             DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
           FIRST_ASSUM ACCEPT_TAC;
           ALL_TAC]);
    by(let mmt = `subfield_generated (l:B ring) s` in
       let ofj = [`ring_sub l (t:B) (ring_of_num l 1728)`; `ring_0(l:B ring)`;
          `ring_0(l:B ring)`;
          `ring_mul l (ring_neg l (ring_of_num l 36))
             (ring_pow l (ring_sub l (t:B) (ring_of_num (l:B ring) 1728)) 3)`;
          `ring_neg l (ring_pow l (ring_sub l (t:B) (ring_of_num (l:B ring)
            1728))
             5)`] in
       let hd_is s c = is_comb c &&
         (try fst(dest_const(fst(strip_comb c))) = s with Failure _ -> false) in
       let ecurv = mk_comb(`ec_curve:B ring#B#B#B#B#B->(B#B)option->bool`,
         end_itlist (curry mk_pair) (mmt::ofj)) in
       let etors n = mk_comb(mk_comb(`ec_tors:B
         ring#B#B#B#B#B->num->(B#B)option->bool`,
         end_itlist (curry mk_pair) (mmt::ofj)), n) in
        SUBGOAL_THEN
         (mk_forall(`n:num`, mk_forall(`P:(B#B)option`, mk_imp(
            mk_conj(`~(ring_char (k:A ring) divides n)`,
                  mk_comb(mk_comb(`(IN):(B#B)option->((B#B)option->bool)->bool`,
                      `P:(B#B)option`), etors `n:num`)),
            `ec_map (g:B->B) P = P`))))
         ASSUME_TAC THENL
         [MAP_EVERY X_GEN_TAC [`n:num`; `P:(B#B)option`] THEN STRIP_TAC THEN
          MP_TAC(ISPECL (mmt::ofj) EC_GROUP) THEN
          ANTS_TAC THENL
           [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
          SUBGOAL_THEN
           (mk_comb(mk_comb(`(IN):(B#B)option->((B#B)option->bool)->bool`,
              `P:(B#B)option`), mk_comb(`ec_points:B
                ring#B#B#B#B#B->(B#B)option->bool`,
              end_itlist (curry mk_pair) (mmt::ofj))))
           ASSUME_TAC THENL
           [MATCH_MP_TAC RVL_TORS_POINTS THEN EXISTS_TAC `n:num` THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          (fun (asl,w as gl) ->
            let fnd p = snd(find (fun (_,th) -> p (concl th)) asl) in
            let kiso = fnd (hd_is "group_isomorphism") in
            let ghom = fnd (fun c -> hd_is "group_homomorphism" c &&
                                     rand c = `ec_map (g:B->B)`) in
            let carr = fnd (fun c -> is_eq c && hd_is "group_carrier" (lhs c) &&
                can (find_term ((=) (hd ofj))) (lhs c)) in
            let pp = fnd (fun c -> hd_is "IN" c && rand c = rand(concl carr) &&
                                   rand(rator c) = `P:(B#B)option`) in
            let ppg = REWRITE_RULE[GSYM carr] pp in
            let kinj = CONJUNCT2(GEN_REWRITE_RULE I [group_monomorphism]
                         (MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM kiso)) in
            let gpts = MP (SPEC `P:(B#B)option` (CONJUNCT1(REWRITE_RULE
               [group_homomorphism; SUBSET; FORALL_IN_IMAGE] ghom))) ppg in
            (MATCH_MP_TAC kinj THEN REWRITE_TAC[ppg; gpts]) gl);
          ALL_TAC]);
    by(MATCH_MP_TAC EC_VREDUCE_VALUATION_TORSION_INJECTIVE THEN
         MAP_EVERY EXISTS_TAC [`subfield_generated (l:B ring) s`; `w:B->bool`;
           `m:B->bool`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `n:num`] THEN
         ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC);
    by(DISCH_TAC THEN
          UNDISCH_TAC `~(ring_char (k:A ring) divides n)` THEN
          REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
          MP_TAC(ISPECL [`subfield_generated (l:B ring) s`; `w:B->bool`;
            `m:B->bool`;
                         `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] RVH_SETUP) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
          MP_TAC(SPEC `n:num` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
            `ring_homomorphism (subring_generated (subfield_generated (l:B
              ring) s) w,
               (k:A ring)) ((e:(B->bool)->A) o
               ring_coset (subring_generated (subfield_generated l s) w) m)`)))
                 THEN
          REWRITE_TAC[o_THM; RING_OF_NUM_SUBRING_GENERATED] THEN
          DISCH_THEN(SUBST1_TAC o SYM) THEN
          MP_TAC(SPEC `ring_of_num (subfield_generated (l:B ring) s) n` (ASSUME
            `!z. z IN w ==>
                 (ring_coset (subring_generated (subfield_generated (l:B ring)
                   s) w)
                   m z =
                  ring_0(quotient_ring (subring_generated (subfield_generated l
                    s) w)
                   m) <=> z IN m)`)) THEN
          ANTS_TAC THENL
           [MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME `(m:B->bool) SUBSET w`))
             THEN
            FIRST_ASSUM ACCEPT_TAC;
            ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
          MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
          MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
          FIRST_ASSUM ACCEPT_TAC);
    by(let mmt = `subfield_generated (l:B ring) s` in
       let ofj = [`ring_sub l (t:B) (ring_of_num l 1728)`; `ring_0(l:B ring)`;
          `ring_0(l:B ring)`;
          `ring_mul l (ring_neg l (ring_of_num l 36))
             (ring_pow l (ring_sub l (t:B) (ring_of_num (l:B ring) 1728)) 3)`;
          `ring_neg l (ring_pow l (ring_sub l (t:B) (ring_of_num (l:B ring)
            1728))
             5)`] in
       let hd_is s c = is_comb c &&
         (try fst(dest_const(fst(strip_comb c))) = s with Failure _ -> false) in
       let ecurv = mk_comb(`ec_curve:B ring#B#B#B#B#B->(B#B)option->bool`,
         end_itlist (curry mk_pair) (mmt::ofj)) in
       let etors n = mk_comb(mk_comb(`ec_tors:B
         ring#B#B#B#B#B->num->(B#B)option->bool`,
         end_itlist (curry mk_pair) (mmt::ofj)), n) in
        (fun (asl,w as gl) ->
          let fnd p = snd(find (fun (_,th) -> p (concl th)) asl) in
          let kiso = fnd (hd_is "group_isomorphism") in
          let khom = MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM kiso in
          let ghom = fnd (fun c -> hd_is "group_homomorphism" c &&
                                   rand c = `ec_map (g:B->B)`) in
          let carr = fnd (fun c -> is_eq c && hd_is "group_carrier" (lhs c) &&
              can (find_term ((=) (hd ofj))) (lhs c)) in
          let pp = fnd (fun c -> hd_is "IN" c && rand c = rand(concl carr) &&
                                 rand(rator c) = `P:(B#B)option`) in
          let ppg = REWRITE_RULE[GSYM carr] pp in
          let tors = fnd (fun c -> hd_is "IN" c &&
              can (find_term (fun x -> try fst(dest_const x) = "ec_tors"
                                       with Failure _ -> false)) c) in
          let ptor = CONJUNCT2(REWRITE_RULE[ec_tors; IN_ELIM_THM] tors) in
          let gpts = MP (SPEC `P:(B#B)option` (CONJUNCT1(REWRITE_RULE
               [group_homomorphism; SUBSET; FORALL_IN_IMAGE] ghom))) ppg in
          let gpow = SYM(REWRITE_RULE[ptor; ec_map] (MP (SPECL
               [`P:(B#B)option`; `n:num`] (MATCH_MP GROUP_HOMOMORPHISM_POW
                 ghom))
               ppg)) in
          let x = rand(rand(rator w)) in
          let xg = if x = `P:(B#B)option` then ppg else gpts in
          let xpow = if x = `P:(B#B)option` then ptor else gpow in
          let wsub = REWRITE_RULE[SUBSET] (ASSUME
            `w SUBSET ring_carrier (subfield_generated (l:B ring) s)`) in
          (REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN
           MP_TAC(ISPECL [mmt; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] EC_GROUP)
           THEN ANTS_TAC THENL
            [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
             REPEAT CONJ_TAC THEN MATCH_MP_TAC wsub THEN FIRST_ASSUM ACCEPT_TAC;
             DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
           CONJ_TAC THENL
            [MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN GEN_REWRITE_TAC I [GSYM IN]
              THEN
             FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
               is_eq(concl th) && hd_is "group_carrier" (lhs(concl th)) &&
               can (find_term ((=) `b1:B`)) (lhs(concl th)))) THEN
             MATCH_MP_TAC (CONJUNCT1(REWRITE_RULE
               [group_homomorphism; SUBSET; FORALL_IN_IMAGE] khom)) THEN
             ACCEPT_TAC xg;
             REWRITE_TAC[GSYM(MP (SPECL [x; `n:num`]
               (MATCH_MP GROUP_HOMOMORPHISM_POW khom)) xg)] THEN
             REWRITE_TAC[xpow; ec_cov_point]]) gl));
    by(let mmt = `subfield_generated (l:B ring) s` in
       let ofj = [`ring_sub l (t:B) (ring_of_num l 1728)`; `ring_0(l:B ring)`;
          `ring_0(l:B ring)`;
          `ring_mul l (ring_neg l (ring_of_num l 36))
             (ring_pow l (ring_sub l (t:B) (ring_of_num (l:B ring) 1728)) 3)`;
          `ring_neg l (ring_pow l (ring_sub l (t:B) (ring_of_num (l:B ring)
            1728))
             5)`] in
       let hd_is s c = is_comb c &&
         (try fst(dest_const(fst(strip_comb c))) = s with Failure _ -> false) in
       let ecurv = mk_comb(`ec_curve:B ring#B#B#B#B#B->(B#B)option->bool`,
         end_itlist (curry mk_pair) (mmt::ofj)) in
       let etors n = mk_comb(mk_comb(`ec_tors:B
         ring#B#B#B#B#B->num->(B#B)option->bool`,
         end_itlist (curry mk_pair) (mmt::ofj)), n) in
        (fun (asl,w as gl) ->
          let fnd p = snd(find (fun (_,th) -> p (concl th)) asl) in
          let kiso = fnd (hd_is "group_isomorphism") in
          let khom = MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM kiso in
          let ghom = fnd (fun c -> hd_is "group_homomorphism" c &&
                                   rand c = `ec_map (g:B->B)`) in
          let carr = fnd (fun c -> is_eq c && hd_is "group_carrier" (lhs c) &&
              can (find_term ((=) (hd ofj))) (lhs c)) in
          let pp = fnd (fun c -> hd_is "IN" c && rand c = rand(concl carr) &&
                                 rand(rator c) = `P:(B#B)option`) in
          let ppg = REWRITE_RULE[GSYM carr] pp in
          let tors = fnd (fun c -> hd_is "IN" c &&
              can (find_term (fun x -> try fst(dest_const x) = "ec_tors"
                                       with Failure _ -> false)) c) in
          let ptor = CONJUNCT2(REWRITE_RULE[ec_tors; IN_ELIM_THM] tors) in
          let gpts = MP (SPEC `P:(B#B)option` (CONJUNCT1(REWRITE_RULE
               [group_homomorphism; SUBSET; FORALL_IN_IMAGE] ghom))) ppg in
          let gpow = SYM(REWRITE_RULE[ptor; ec_map] (MP (SPECL
               [`P:(B#B)option`; `n:num`] (MATCH_MP GROUP_HOMOMORPHISM_POW
                 ghom))
               ppg)) in
          let x = rand(rand(rator w)) in
          let xg = if x = `P:(B#B)option` then ppg else gpts in
          let xpow = if x = `P:(B#B)option` then ptor else gpow in
          let wsub = REWRITE_RULE[SUBSET] (ASSUME
            `w SUBSET ring_carrier (subfield_generated (l:B ring) s)`) in
          (REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN
           MP_TAC(ISPECL [mmt; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] EC_GROUP)
           THEN ANTS_TAC THENL
            [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
             REPEAT CONJ_TAC THEN MATCH_MP_TAC wsub THEN FIRST_ASSUM ACCEPT_TAC;
             DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
           CONJ_TAC THENL
            [MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN GEN_REWRITE_TAC I [GSYM IN]
              THEN
             FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
               is_eq(concl th) && hd_is "group_carrier" (lhs(concl th)) &&
               can (find_term ((=) `b1:B`)) (lhs(concl th)))) THEN
             MATCH_MP_TAC (CONJUNCT1(REWRITE_RULE
               [group_homomorphism; SUBSET; FORALL_IN_IMAGE] khom)) THEN
             ACCEPT_TAC xg;
             REWRITE_TAC[GSYM(MP (SPECL [x; `n:num`]
               (MATCH_MP GROUP_HOMOMORPHISM_POW khom)) xg)] THEN
             REWRITE_TAC[xpow; ec_cov_point]]) gl));
    by(let mmt = `subfield_generated (l:B ring) s` in
       let ofj = [`ring_sub l (t:B) (ring_of_num l 1728)`; `ring_0(l:B ring)`;
          `ring_0(l:B ring)`;
          `ring_mul l (ring_neg l (ring_of_num l 36))
             (ring_pow l (ring_sub l (t:B) (ring_of_num (l:B ring) 1728)) 3)`;
          `ring_neg l (ring_pow l (ring_sub l (t:B) (ring_of_num (l:B ring)
            1728))
             5)`] in
       let hd_is s c = is_comb c &&
         (try fst(dest_const(fst(strip_comb c))) = s with Failure _ -> false) in
       let ecurv = mk_comb(`ec_curve:B ring#B#B#B#B#B->(B#B)option->bool`,
         end_itlist (curry mk_pair) (mmt::ofj)) in
       let etors n = mk_comb(mk_comb(`ec_tors:B
         ring#B#B#B#B#B->num->(B#B)option->bool`,
         end_itlist (curry mk_pair) (mmt::ofj)), n) in
        let th2 = `thta2:(B#B)option->((B->bool)#(B->bool))option` in
        (fun (asl,w as gl) ->
          let fnd p = snd(find (fun (_,th) -> p (concl th)) asl) in
          let has t c = can (find_term ((=) t)) c in
          let ghom = fnd (fun c -> hd_is "group_homomorphism" c &&
                                   rand c = `ec_map (g:B->B)`) in
          let carr = fnd (fun c -> is_eq c && hd_is "group_carrier" (lhs c) &&
              can (find_term ((=) (hd ofj))) (lhs c)) in
          let pp = fnd (fun c -> hd_is "IN" c && rand c = rand(concl carr) &&
                                 rand(rator c) = `P:(B#B)option`) in
          let ppg = REWRITE_RULE[GSYM carr] pp in
          let gpts = REWRITE_RULE[carr] (MP (SPEC `P:(B#B)option`
               (CONJUNCT1(REWRITE_RULE [group_homomorphism; SUBSET;
                 FORALL_IN_IMAGE]
                 ghom))) ppg) in
          let tform = fnd (fun c -> is_forall c && has th2 c &&
              has `ec_vreduce (subfield_generated (l:B ring) s) w m` c) in
          let eqv = fnd (fun c -> is_forall c && has th2 c &&
              has `ec_map (g:B->B)` c && has `v1:B` c) in
          let t2pts = fnd (fun c -> is_forall c && has th2 c &&
              (try hd_is "ec_points" (rand(rand(snd(strip_forall c))))
               with Failure _ -> false) &&
              has `b1:B` c) in
          (REWRITE_TAC[GSYM(MP (SPEC `P:(B#B)option` tform) pp);
                       GSYM(MP (SPEC `ec_map (g:B->B) P` tform) gpts)] THEN
           REWRITE_TAC[GSYM(MP (SPEC `P:(B#B)option` eqv) pp)] THEN
           ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EC_COV_POINT_ONE THEN
           MAP_EVERY EXISTS_TAC
            (map (fun b -> mk_comb(`ring_coset (subring_generated
               (subfield_generated (l:B ring) s) w) m`, b))
             [`b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`]) THEN
           REWRITE_TAC[MP (SPEC `P:(B#B)option` t2pts) pp] THEN
           REPEAT CONJ_TAC THEN
           (FIRST_ASSUM ACCEPT_TAC ORELSE
            (FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC))) gl));
    by((fun (asl,w as gl) ->
          let has t c = can (find_term ((=) t)) c in
          let a86 = snd(find (fun (_,th) -> let c = concl th in
            is_forall c && has `q0:num` c &&
            can (find_term (fun x -> try fst(dest_const x) = "ec_cov_inv"
                                     with Failure _ -> false)) c) asl) in
          (MP_TAC(SPEC `g:B->B` a86) THEN ANTS_TAC THENL
            [REPEAT CONJ_TAC; DISCH_TAC]) gl));
    by(FIRST_ASSUM MATCH_MP_TAC THEN
         FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o check (fun th -> is_conj(concl
           th) &&
           fst(dest_conj(concl th)) = decg `g:B->B`)));
    by(X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
         FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[ec_tors] o check (fun th ->
           let c = concl th in is_forall c &&
           can (find_term (fun x -> try fst(dest_const x) = "ec_tors"
                                    with Failure _ -> false)) c &&
           can (find_term (fun x -> try fst(dest_const x) = "ring_char"
                                    with Failure _ -> false)) c)) THEN
         EXISTS_TAC `q0:num` THEN CONJ_TAC THENL
          [REWRITE_TAC[GSYM(ASSUME `ring_char (KT:B ring) = ring_char (k:A
            ring)`)] THEN
           FIRST_ASSUM ACCEPT_TAC;
           FIRST_ASSUM ACCEPT_TAC]);
    by(X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
         FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[ec_tors] o check (fun th ->
           let c = concl th in is_forall c &&
           can (find_term (fun x -> try fst(dest_const x) = "ec_tors"
                                    with Failure _ -> false)) c &&
           can (find_term (fun x -> try fst(dest_const x) = "ring_char"
                                    with Failure _ -> false)) c)) THEN
         EXISTS_TAC `N:num` THEN CONJ_TAC THENL
          [REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN FIRST_ASSUM ACCEPT_TAC;
           FIRST_ASSUM ACCEPT_TAC]);
    by(MAP_EVERY EXISTS_TAC [`v1:B`; `v2:B`; `v3:B`; `v4:B`] THEN
         (fun (asl,w as gl) ->
           let fnd p = snd(find (fun (_,th) -> p (concl th)) asl) in
           let e1 = fnd (fun c -> c = `(g2:(B->B)->B#B#B#B) g = (v1,v2,v3,v4)`)
             in
           let e2 = fnd (fun c -> is_eq c && lhs c = `(g2:(B->B)->B#B#B#B) g` &&
                                  not(rhs c = `(v1:B,v2:B,v3:B,v4:B)`)) in
           let iff = ASSUME
            `!z. z IN w ==>
                 (ring_coset (subring_generated (subfield_generated (l:B ring)
                   s) w)
                   m z =
                  ring_0(quotient_ring (subring_generated (subfield_generated l
                    s) w)
                   m) <=> z IN m)` in
           let wsub = REWRITE_RULE[SUBSET] (ASSUME
            `w SUBSET ring_carrier (subfield_generated (l:B ring) s)`) in
           let rid = MATCH_MP MAXIMAL_IMP_RING_IDEAL (ASSUME
            `maximal_ideal (subring_generated (subfield_generated (l:B ring) s)
              w)
               m`) in
           (REWRITE_TAC[GSYM e2; e1] THEN ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `~((v1:B) = ring_0 (l:B ring))` ASSUME_TAC THENL
             [DISCH_THEN(fun th0 ->
                MP_TAC(MP (SPEC `v1:B` iff) (ASSUME `(v1:B) IN w`)) THEN
                SUBGOAL_THEN `(v1:B) IN m` (fun th -> REWRITE_TAC[th]) THENL
                 [REWRITE_TAC[th0] THEN
                  SUBGOAL_THEN `ring_0 (subfield_generated (l:B ring) s) =
                    ring_0 l`
                    (fun th -> REWRITE_TAC[GSYM th]) THENL
                   [REWRITE_TAC[SUBFIELD_GENERATED]; FIRST_ASSUM ACCEPT_TAC];
                  ALL_TAC] THEN
                ASM_REWRITE_TAC[] THEN
                MATCH_MP_TAC FIELD_NONTRIVIAL THEN FIRST_ASSUM ACCEPT_TAC);
              ALL_TAC] THEN
            REPEAT CONJ_TAC) gl));
    by(let wsub = REWRITE_RULE[SUBSET] (ASSUME
            `w SUBSET ring_carrier (subfield_generated (l:B ring) s)`) in
         MP_TAC(ISPECL [`l:B ring`; `s:B->bool`; `v1:B`]
           RING_INV_SUBFIELD_GENERATED) THEN
         ANTS_TAC THENL
          [REPEAT CONJ_TAC THEN
           (FIRST_ASSUM ACCEPT_TAC ORELSE
            (MATCH_MP_TAC wsub THEN FIRST_ASSUM ACCEPT_TAC));
           DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC]);
    by(let rid = MATCH_MP MAXIMAL_IMP_RING_IDEAL (ASSUME
            `maximal_ideal (subring_generated (subfield_generated (l:B ring) s)
              w)
               m`) in
         MP_TAC(ISPECL [`subring_generated (subfield_generated (l:B ring) s) w`;
           `m:B->bool`; `v1:B`;
           `ring_1(subring_generated (subfield_generated (l:B ring) s) w)`]
           RING_COSET_EQ) THEN
         ASM_REWRITE_TAC[rid; RING_1] THEN
         REWRITE_TAC[GSYM(MATCH_MP QUOTIENT_RING_1 rid)] THEN
         ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED; SUBRING_GENERATED;
           RING_SUB_SUBFIELD_GENERATED; SUBFIELD_GENERATED] THEN
         DISCH_THEN ACCEPT_TAC);
    by(MP_TAC(MP (SPEC `v2:B` (ASSUME
          `!z. z IN w ==>
               (ring_coset (subring_generated (subfield_generated (l:B ring) s)
                 w)
                 m z =
                ring_0(quotient_ring (subring_generated (subfield_generated l
                  s) w)
                 m) <=> z IN m)`)) (ASSUME `(v2:B) IN w`)) THEN
         ASM_REWRITE_TAC[]);
    by(MP_TAC(MP (SPEC `v3:B` (ASSUME
          `!z. z IN w ==>
               (ring_coset (subring_generated (subfield_generated (l:B ring) s)
                 w)
                 m z =
                ring_0(quotient_ring (subring_generated (subfield_generated l
                  s) w)
                 m) <=> z IN m)`)) (ASSUME `(v3:B) IN w`)) THEN
         ASM_REWRITE_TAC[]);
    by(MP_TAC(MP (SPEC `v4:B` (ASSUME
          `!z. z IN w ==>
               (ring_coset (subring_generated (subfield_generated (l:B ring) s)
                 w)
                 m z =
                ring_0(quotient_ring (subring_generated (subfield_generated l
                  s) w)
                 m) <=> z IN m)`)) (ASSUME `(v4:B) IN w`)) THEN
         ASM_REWRITE_TAC[]);
    by(REWRITE_TAC[FUN_EQ_THM; I_THM] THEN X_GEN_TAC `x:B` THEN
         (fun (asl,w as gl) ->
           let dgc = snd(find (fun (_,th) -> is_conj(concl th) &&
                       fst(dest_conj(concl th)) = decg `g:B->B`) asl) in
           let gal = REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM]
                       (CONJUNCT1(CONJUNCT1 dgc)) in
           let perm = REWRITE_RULE[permutes; ASSUME
             `ring_carrier (subfield_generated (l:B ring) s) = s`] (CONJUNCT1
               gal) in
           (ASM_CASES_TAC `(x:B) IN s` THENL
             [MATCH_MP_TAC(ASSUME `!x:B. x IN s ==> (g:B->B) x = x`) THEN
              FIRST_ASSUM ACCEPT_TAC;
              MATCH_MP_TAC(CONJUNCT1 perm) THEN FIRST_ASSUM ACCEPT_TAC]) gl));
    by(DISCH_TAC);
    by(X_GEN_TAC `c:A#A#A#A` THEN DISCH_TAC THEN
         MP_TAC(ISPECL [`k:A ring`; `subfield_generated l (s:B->bool)`;
           `h:A->B`;
                        `t:B`; `j0:A`; `w:B->bool`]
           CURVE_GALOIS_COVER_STABILIZER_CARD) THEN
         ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
         SUBGOAL_THEN
          `FINITE {g | g IN group_carrier(galois_group(KT,subfield_generated l
            s) I) /\
                       IMAGE g w = (w:B->bool)}`
         ASSUME_TAC THENL
          [MATCH_MP_TAC FINITE_RESTRICT THEN MATCH_MP_TAC FINITE_GALOIS_GROUP
            THEN
           FIRST_ASSUM ACCEPT_TAC;
           ALL_TAC]);
    by(SUBGOAL_THEN
          `&12 divides (&2 * curve_ord (subfield_generated l s) w (t:B) +
                        &9 * curve_ord (subfield_generated l s) w
                              (ring_sub (subfield_generated l s) t
                                 (ring_of_num (subfield_generated l (s:B->bool))
                                    1728)))`
          ASSUME_TAC THENL
         [MP_TAC(ISPECL ([`k:A ring`; mmt; `h:A->B`; `w:B->bool`] @ ofj @
            [`u:B`; `r:B`; `z:B`; `t':B`; `b1:B`; `b2:B`; `b3:B`; `b4:B`;
              `b6:B`])
            CURVE_ORD_EC_DISC_GOOD_MODEL) THEN
          ANTS_TAC THENL
           [SUBGOAL_THEN mmops STRIP_ASSUME_TAC THENL
             [REWRITE_TAC[SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED;
                          RING_POW_SUBFIELD_GENERATED;
                            RING_OF_NUM_SUBFIELD_GENERATED];
              ALL_TAC] THEN
            SUBGOAL_THEN
             `ec_disc(subfield_generated l s,b1,b2,b3,b4,b6) IN
                ring_carrier(subfield_generated (l:B ring) s)`
            ASSUME_TAC THENL
             [MP_TAC(ISPECL [mmt; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`]
                EC_INVARIANTS_IN_CARRIER) THEN
              ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]];
              ALL_TAC] THEN
            ASM_REWRITE_TAC[] THEN
            MP_TAC(ISPECL [`l:B ring`; `s:B->bool`;
                           `ec_disc(subfield_generated (l:B ring)
                             s,b1,b2,b3,b4,b6)`]
              RING_INV_SUBFIELD_GENERATED) THEN
            ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN
           (mk_eq(mk_comb(`ec_disc:B ring#B#B#B#B#B->B`,
                          end_itlist (curry mk_pair) (mmt::ofj)),
                  `ec_disc(ec_ofj_generic (subfield_generated l s) (t:B))`))
          SUBST1_TAC THENL
           [REWRITE_TAC[ec_ofj_generic] THEN
            REWRITE_TAC[SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED;
                        RING_POW_SUBFIELD_GENERATED;
                          RING_OF_NUM_SUBFIELD_GENERATED];
            ALL_TAC] THEN
          SIMP_TAC[EC_OFJ_GENERIC_DISC; ASSUME `(t:B) IN ring_carrier
              (subfield_generated l s)`] THEN
          SUBGOAL_THEN
           `ring_sub (subfield_generated l s) (t:B)
              (ring_of_num (subfield_generated l s) 1728) IN ring_carrier
              (subfield_generated l s) /\
            ~(ring_sub (subfield_generated l s) t
                (ring_of_num (subfield_generated l (s:B->bool)) 1728) =
              ring_0 (subfield_generated l s))`
          STRIP_ASSUME_TAC THENL
           [SIMP_TAC[RING_SUB_EQ_0; RING_SUB; RING_OF_NUM;
                     ASSUME `(t:B) IN ring_carrier (subfield_generated l s)`]
                       THEN
            FIRST_ASSUM ACCEPT_TAC;
            ALL_TAC] THEN
          MP_TAC(ISPECL [`k:A ring`; mmt; `h:A->B`; `w:B->bool`;
            `ring_pow (subfield_generated l s) (t:B) 2`;
            `ring_pow (subfield_generated l s)
               (ring_sub (subfield_generated l s) (t:B)
                 (ring_of_num (subfield_generated l s) 1728)) 9`]
                   CURVE_ORD_MUL) THEN
          MP_TAC(ISPECL [`k:A ring`; mmt; `h:A->B`; `w:B->bool`; `t:B`; `2`]
            CURVE_ORD_POW) THEN
          MP_TAC(ISPECL [`k:A ring`; mmt; `h:A->B`; `w:B->bool`;
            `ring_sub (subfield_generated l s) (t:B)
               (ring_of_num (subfield_generated l s) 1728)`; `9`]
                 CURVE_ORD_POW) THEN
          SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
            FIELD_IMP_INTEGRAL_DOMAIN;
            ASSUME `field(subfield_generated (l:B ring) s)`;
            ASSUME `curve_place (k,subfield_generated l s) (h:A->B) w`;
            ASSUME `(t:B) IN ring_carrier (subfield_generated l s)`;
            ASSUME `~((t:B) = ring_0 (subfield_generated l s))`;
            ASSUME `ring_sub (subfield_generated l s) (t:B)
              (ring_of_num (subfield_generated l s) 1728) IN ring_carrier
              (subfield_generated l s)`;
            ASSUME `~(ring_sub (subfield_generated l s) t
                (ring_of_num (subfield_generated l (s:B->bool)) 1728) =
              ring_0 (subfield_generated l s))`; ARITH_EQ] THEN
          REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
          REWRITE_TAC[INT_OF_NUM_CLAUSES];
          ALL_TAC]);
    by(SUBGOAL_THEN
          `ring_char(subfield_generated l (s:B->bool)) = ring_char(k:A ring) /\
           (h:A->B)(ring_0 k) = ring_0 (subfield_generated l s) /\
           h(ring_of_num k 1728) = ring_of_num (subfield_generated l s) 1728 /\
           curve_ord (subfield_generated l s) w
             (ring_of_num (subfield_generated l s) 1728) = &0 /\
           (h:A->B) j0 IN ring_carrier (subfield_generated l s)`
         STRIP_ASSUME_TAC THENL
          [SUBGOAL_THEN `ring_homomorphism(k,subfield_generated l (s:B->bool))
                           (h:A->B)` ASSUME_TAC THENL
            [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
             ALL_TAC] THEN
           REPEAT CONJ_TAC THENL
            [REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED] THEN
             ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE];
             ASM_SMT_TAC[RING_HOMOMORPHISM_0];
             ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM];
             ASM_SMT_TAC[CURVE_ORD_NUM];
             ASM_SMT_TAC[]];
           ALL_TAC]);
    by(SUBGOAL_THEN
          `~(ring_char(k:A ring) = 2) /\ ~(ring_char k = 3)
           ==> ~(ring_of_num (subfield_generated l (s:B->bool)) 1728 =
                 ring_0 (subfield_generated l s))`
         ASSUME_TAC THENL
          [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
           MP_TAC(ISPEC `k:A ring` INTEGRAL_DOMAIN_CHAR) THEN
           ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THENL
            [ASM_REWRITE_TAC[DIVIDES_ZERO] THEN CONV_TAC NUM_REDUCE_CONV;
             SUBST1_TAC(ARITH_RULE `1728 = 2 EXP 6 * 3 EXP 3`) THEN
             ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ; ARITH_EQ] THEN
             ASM_SMT_TAC[DIVIDES_PRIME_PRIME; PRIME_2; PRIME_3]];
           ALL_TAC]);
    by(SUBGOAL_THEN
          `ec_jinv(k:A ring,a1,a2,a3,a4,a6) = ring_0 k ==>
           curve_ord (subfield_generated l s) w (t:B) =
           &(CARD {g | g IN group_carrier(galois_group(KT,subfield_generated l
             s) I) /\
                       IMAGE g w = (w:B->bool)})`
         ASSUME_TAC THENL
          [DISCH_TAC THEN
           SUBGOAL_THEN `(h:A->B) j0 = ring_0 (subfield_generated l
             (s:B->bool))`
           ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
           TRANS_TAC EQ_TRANS
            `curve_ord (subfield_generated l s) w
               (ring_sub (subfield_generated l s) (t:B) ((h:A->B) j0))` THEN
           CONJ_TAC THENL
            [AP_TERM_TAC THEN ASM_REWRITE_TAC[] THEN
              ASM_SIMP_TAC[RING_SUB_RZERO];
             FIRST_ASSUM ACCEPT_TAC];
           ALL_TAC]);
    by(SUBGOAL_THEN
          `ec_jinv(k:A ring,a1,a2,a3,a4,a6) = ring_0 k /\ ~(ring_char k = 2) /\
           ~(ring_char k = 3)
           ==> curve_ord (subfield_generated l s) w (t:B) =
               &(CARD {g | g IN
                 group_carrier(galois_group(KT,subfield_generated l s)
                                               I) /\ IMAGE g w = (w:B->bool)})
                                                 /\
               curve_ord (subfield_generated l s) w
                 (ring_sub (subfield_generated l s) t
                    (ring_of_num (subfield_generated l s) 1728)) = &0`
         ASSUME_TAC THENL
          [STRIP_TAC THEN
           SUBGOAL_THEN `curve_ord (subfield_generated l s) w (t:B) =
               &(CARD {g | g IN
                 group_carrier(galois_group(KT,subfield_generated l s)
                                               I) /\ IMAGE g w = (w:B->bool)})`
           ASSUME_TAC THENL
            [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
           CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
           SUBGOAL_THEN `~(ring_of_num (subfield_generated l (s:B->bool)) 1728 =
                           ring_0 (subfield_generated l s))` ASSUME_TAC THENL
            [ASM_SMT_TAC[]; ALL_TAC] THEN
           SUBGOAL_THEN
            `ring_sub (subfield_generated l s) (t:B)
               (ring_of_num (subfield_generated l (s:B->bool)) 1728) =
             ring_add (subfield_generated l s)
               (ring_neg (subfield_generated l s)
                 (ring_of_num (subfield_generated l s) 1728)) t`
           SUBST1_TAC THENL
            [REWRITE_TAC[ring_sub] THEN MATCH_MP_TAC RING_ADD_SYM THEN
             SIMP_TAC[RING_NEG; RING_OF_NUM;
                      ASSUME `(t:B) IN ring_carrier (subfield_generated l s)`];
             ALL_TAC] THEN
           MP_TAC(ISPECL [`k:A ring`; mmt; `h:A->B`; `w:B->bool`;
             `ring_neg (subfield_generated l s)
                (ring_of_num (subfield_generated l (s:B->bool)) 1728)`; `t:B`]
             CURVE_ORD_ADD_STRICT) THEN
           MP_TAC(ISPECL [`k:A ring`; mmt; `h:A->B`; `w:B->bool`;
             `ring_of_num (subfield_generated l (s:B->bool)) 1728`]
               CURVE_ORD_NEG) THEN
           SIMP_TAC[RING_NEG; RING_OF_NUM; RING_NEG_EQ_0;
             ASSUME `curve_place (k,subfield_generated l s) (h:A->B) w`;
             ASSUME `(t:B) IN ring_carrier (subfield_generated l s)`;
             ASSUME `~((t:B) = ring_0 (subfield_generated l s))`;
             ASSUME `~(ring_of_num (subfield_generated l (s:B->bool)) 1728 =
                       ring_0 (subfield_generated l s))`;
             ASSUME `curve_ord (subfield_generated l s) w
                       (ring_of_num (subfield_generated l (s:B->bool)) 1728) =
                         &0`]
           THEN DISCH_THEN(K ALL_TAC) THEN DISCH_THEN MATCH_MP_TAC THEN
           UNDISCH_TAC `&0 < curve_ord (subfield_generated l s) w
              (ring_sub (subfield_generated l s) (t:B) ((h:A->B) j0))` THEN
           ASM_REWRITE_TAC[];
           ALL_TAC]);
    by(SUBGOAL_THEN
          `ec_jinv(k:A ring,a1,a2,a3,a4,a6) = ring_of_num k 1728 /\
           ~(ring_char k = 2) /\ ~(ring_char k = 3)
           ==> curve_ord (subfield_generated l s) w (t:B) = &0 /\
               curve_ord (subfield_generated l s) w
                 (ring_sub (subfield_generated l s) t
                    (ring_of_num (subfield_generated l s) 1728)) =
               &(CARD {g | g IN
                 group_carrier(galois_group(KT,subfield_generated l s)
                                               I) /\ IMAGE g w = (w:B->bool)})`
         ASSUME_TAC THENL
          [STRIP_TAC THEN
           SUBGOAL_THEN `(h:A->B) j0 =
                         ring_of_num (subfield_generated l (s:B->bool)) 1728`
           ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
           SUBGOAL_THEN
            `curve_ord (subfield_generated l s) w
               (ring_sub (subfield_generated l s) t
                  (ring_of_num (subfield_generated l s) 1728)) =
             &(CARD {g | g IN group_carrier(galois_group(KT,subfield_generated
               l s)
                                             I) /\ IMAGE g w = (w:B->bool)})`
           ASSUME_TAC THENL
            [UNDISCH_TAC
              `curve_ord (subfield_generated l s) w
                 (ring_sub (subfield_generated l s) (t:B) ((h:A->B) j0)) =
               &(CARD {g | g IN
                 group_carrier(galois_group(KT,subfield_generated l s)
                                               I) /\ IMAGE g w = (w:B->bool)})`
                                                 THEN
             ASM_REWRITE_TAC[];
             ALL_TAC] THEN
           CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
           SUBGOAL_THEN `~(ring_of_num (subfield_generated l (s:B->bool)) 1728 =
                           ring_0 (subfield_generated l s))` ASSUME_TAC THENL
            [ASM_SMT_TAC[]; ALL_TAC] THEN
           SUBGOAL_THEN
            `(t:B) = ring_add (subfield_generated l s)
               (ring_of_num (subfield_generated l (s:B->bool)) 1728)
               (ring_sub (subfield_generated l s) t
                  (ring_of_num (subfield_generated l s) 1728))`
           (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
            [MATCH_MP_TAC(prove
              (`!MM (t:B). t IN ring_carrier MM
                           ==> t = ring_add MM (ring_of_num MM 1728)
                                     (ring_sub MM t (ring_of_num MM 1728))`,
               REPEAT STRIP_TAC THEN RING_TAC)) THEN
             FIRST_ASSUM ACCEPT_TAC;
             ALL_TAC] THEN
           MP_TAC(ISPECL [`k:A ring`; mmt; `h:A->B`; `w:B->bool`;
             `ring_of_num (subfield_generated l (s:B->bool)) 1728`;
             `ring_sub (subfield_generated l s) (t:B)
                (ring_of_num (subfield_generated l s) 1728)`]
             CURVE_ORD_ADD_STRICT) THEN
           SIMP_TAC[RING_SUB; RING_OF_NUM; RING_SUB_EQ_0;
             ASSUME `curve_place (k,subfield_generated l s) (h:A->B) w`;
             ASSUME `(t:B) IN ring_carrier (subfield_generated l s)`;
             ASSUME `~((t:B) = ring_of_num (subfield_generated l s) 1728)`;
             ASSUME `~(ring_of_num (subfield_generated l (s:B->bool)) 1728 =
                       ring_0 (subfield_generated l s))`;
             ASSUME `curve_ord (subfield_generated l s) w
                       (ring_of_num (subfield_generated l (s:B->bool)) 1728) =
                         &0`]
           THEN DISCH_THEN MATCH_MP_TAC THEN
           UNDISCH_TAC `&0 < curve_ord (subfield_generated l s) w
              (ring_sub (subfield_generated l s) (t:B) ((h:A->B) j0))` THEN
           ASM_REWRITE_TAC[];
           ALL_TAC]);
    by(SUBGOAL_THEN
          `ec_jinv(k:A ring,a1,a2,a3,a4,a6) = ring_0 k /\
           (ring_char k = 2 \/ ring_char k = 3)
           ==> curve_ord (subfield_generated l s) w (t:B) =
               &(CARD {g | g IN
                 group_carrier(galois_group(KT,subfield_generated l s)
                                               I) /\ IMAGE g w = (w:B->bool)})
                                                 /\
               curve_ord (subfield_generated l s) w
                 (ring_sub (subfield_generated l s) t
                    (ring_of_num (subfield_generated l s) 1728)) =
               &(CARD {g | g IN
                 group_carrier(galois_group(KT,subfield_generated l s)
                                               I) /\ IMAGE g w = (w:B->bool)})`
         ASSUME_TAC THENL
          [STRIP_TAC THEN
           (SUBGOAL_THEN `ring_of_num (subfield_generated l (s:B->bool)) 1728 =
                          ring_0 (subfield_generated l s)` SUBST1_TAC THENL
             [MATCH_MP_TAC EC_CHAR23_1728 THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
           ASM_SIMP_TAC[RING_SUB_RZERO] THEN
           FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
           ALL_TAC]);
    by(SUBGOAL_THEN
          `ec_jinv(k:A ring,a1,a2,a3,a4,a6) = ring_0 k /\ ring_char k = 2
           ==> 8 divides
               CARD {g | g IN group_carrier(galois_group(KT,subfield_generated
                 l s)
                                             I) /\ IMAGE g w = (w:B->bool)}`
          ASSUME_TAC THENL
         [(fun (asl,w as gl) ->
            let t3set0 = rand(lhs(concl(snd(find (fun (_,th) ->
              is_eq(concl th) && rhs(concl th) = `q0 EXP 2`) asl)))) in
            let t3set = subst [`3`,`q0:num`] t3set0 in
            (STRIP_TAC THEN
         SUBGOAL_THEN `q0 = 3` SUBST_ALL_TAC THENL
          [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
             is_imp(concl th) && rand(concl th) = `q0 = 3`)) THEN
           ASM_REWRITE_TAC[];
           ALL_TAC] THEN
         SUBGOAL_THEN `curve_ord (subfield_generated l s) w (t:B) =
               &(CARD {g | g IN
                 group_carrier(galois_group(KT,subfield_generated l s)
                                               I) /\ IMAGE g w = (w:B->bool)})`
         ASSUME_TAC THENL
          [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
         SUBGOAL_THEN (subst [`3`,`q0:num`]
            (mk_exists(`x0:B`, mk_exists(`y0:B`,
              mk_comb(mk_comb(`(IN):(B#B)option->((B#B)option->bool)->bool`,
                `SOME(x0:B,y0:B)`), t3set)))))
         STRIP_ASSUME_TAC THENL
          [ASM_CASES_TAC (mk_comb(mk_comb(`(SUBSET):((B#B)option->bool)->
              ((B#B)option->bool)->bool`, t3set),
              `{NONE:(B#B)option}`)) THENL
            [FIRST_ASSUM(MP_TAC o MATCH_MP CARD_SUBSET o C CONJ
               (ISPEC `NONE:(B#B)option` FINITE_SING)) THEN
             ASM_REWRITE_TAC[CARD_SING] THEN CONV_TAC NUM_REDUCE_CONV;
             FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [SUBSET] o
               check (is_neg o concl)) THEN
             REWRITE_TAC[IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
             DISCH_THEN(X_CHOOSE_THEN `p:(B#B)option` MP_TAC) THEN
             STRUCT_CASES_TAC(ISPEC `p:(B#B)option` (cases "option")) THEN
             REWRITE_TAC[distinctness "option"] THEN
             REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM] THEN
             SPEC_TAC(`a:B#B`, `a:B#B`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
             MESON_TAC[]];
           ALL_TAC] THEN
         MP_TAC(ISPECL [`k:A ring`; mmt; `h:A->B`; `w:B->bool`; `t:B`;
                        `x0:B`; `y0:B`] EC_OFJ_CHAR2_TORSION3_ORD_DIVIDES) THEN
         ANTS_TAC THENL
          [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
            [UNDISCH_TAC `&0 < curve_ord (subfield_generated l s) w
                (ring_sub (subfield_generated l s) (t:B) ((h:A->B) j0))` THEN
             ASM_REWRITE_TAC[];
             REWRITE_TAC[ec_ofj_generic] THEN
             REWRITE_TAC[SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED;
                         RING_POW_SUBFIELD_GENERATED;
                           RING_OF_NUM_SUBFIELD_GENERATED;
                         ec_tors] THEN
             FIRST_ASSUM ACCEPT_TAC];
           ALL_TAC] THEN
         ASM_REWRITE_TAC[num_divides]) gl);
          ALL_TAC]);
    by(MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
          `CARD {g | g IN group_carrier(galois_group(KT,subfield_generated l s)
                                         I) /\ IMAGE g w = (w:B->bool)}`;
          `curve_ord (subfield_generated l s) w (t:B)`;
          `curve_ord (subfield_generated l s) w
             (ring_sub (subfield_generated l s) (t:B)
                (ring_of_num (subfield_generated l (s:B->bool)) 1728))`]
          EC_AUT_CARD_LE_ORD_CASES) THEN
         ANTS_TAC THENL
          [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
           REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
           UNDISCH_TAC `&0 < curve_ord (subfield_generated l s) w
              (ring_sub (subfield_generated l s) (t:B) ((h:A->B) j0))` THEN
           ASM_REWRITE_TAC[];
           DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)]);
    by(fun (asl,w as gl) ->
         let gth = snd(find (fun (_,th) -> let c = concl th in is_forall c &&
           let b = snd(dest_forall c) in is_imp b &&
           (try rand(rand b) = `ec_aut(k:A ring,a1,a2,a3,a4,a6)` with Failure _
             -> false))
           asl) in
         let rhot = let (g,b) = dest_forall(concl gth) in mk_abs(g, lhand(rand
           b)) in
         (SUBGOAL_THEN
          `{g | g IN group_carrier(galois_group(KT,subfield_generated l s) I) /\
                IMAGE g w = (w:B->bool)}
           subgroup_of galois_group(KT,subfield_generated l (s:B->bool)) I`
         ASSUME_TAC THENL
          [MP_TAC(ISPECL [`galois_group(KT,subfield_generated l (s:B->bool))
                             (I:B->B)`; `(:B->bool)`;
                          `IMAGE:(B->B)->(B->bool)->(B->bool)`; `w:B->bool`]
             SUBGROUP_OF_GROUP_STABILIZER) THEN
           REWRITE_TAC[GALOIS_GROUP_ACTION; IN_UNIV; group_stabilizer];
           ALL_TAC] THEN
         MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
           `subgroup_generated (galois_group(KT,subfield_generated l s) I)
              {g | g IN group_carrier(galois_group(KT,subfield_generated l s)
                I) /\
                   IMAGE g w = (w:B->bool)}`; rhot]
           EC_AUT_ANTIHOM_SURJ_OR_SIGN) THEN
         ANTS_TAC THENL
          [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
             CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
           REWRITE_TAC[SUBGROUP_GENERATED; CONJUNCT1(CONJUNCT2 GALOIS_GROUP);
                       IN_ELIM_THM; BETA_THM] THEN
           REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
           DISCH_THEN(MP_TAC o SPEC `c:A#A#A#A`) THEN ASM_REWRITE_TAC[]]) gl);
    by(SUBGOAL_THEN
          (let p = `P:(B#B)option` in
           mk_forall(p, mk_imp(mk_comb(mk_comb(
             `(IN):(B#B)option->((B#B)option->bool)->bool`, p),
             mk_comb(`ec_points:B ring#B#B#B#B#B->(B#B)option->bool`,
                     end_itlist (curry mk_pair) (mmt::ofj))),
             `ec_cov_point k (gu,gr,gs,gt) (ec_map (e:(B->bool)->A)
                ((thta2:(B#B)option->((B->bool)#(B->bool))option) P)) IN
              ec_points(k:A ring,a1,a2,a3,a4,a6)`)))
         ASSUME_TAC THENL
          [X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
           FIRST_ASSUM(MP_TAC o SPEC `P:(B#B)option` o check (fun th ->
             let c = concl th in is_forall c &&
             (let b = snd(dest_forall c) in is_imp b &&
              (try fst(dest_const(fst(strip_comb(rand(rand b))))) = "ec_points"
                &&
                   can (find_term ((=)
                     `thta2:(B#B)option->((B->bool)#(B->bool))option`))
                     (lhand(rand b))
               with Failure _ -> false)))) THEN
           ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
           MP_TAC(ISPECL ([`k:A ring`] @ ebs @ [`gu:A`; `gr:A`; `gs:A`; `gt:A`])
             EC_COV_GROUP_ISOMORPHISM) THEN
           ANTS_TAC THENL
            [MP_TAC(ASSUME `(gu:A,gr:A,gs:A,gt:A) IN ec_covs (k:A ring)`) THEN
             REWRITE_TAC[IN_EC_COVS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
             REPEAT CONJ_TAC THEN MATCH_MP_TAC th101 THEN FIRST_ASSUM
               ACCEPT_TAC;
             ALL_TAC] THEN
           ASM_REWRITE_TAC[] THEN
           DISCH_THEN(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
           REWRITE_TAC[group_homomorphism] THEN
           DISCH_THEN(MP_TAC o CONJUNCT1) THEN
           MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
             EC_GROUP) THEN
           MP_TAC(ISPECL ([`k:A ring`] @ ebs) EC_GROUP) THEN
           ANTS_TAC THENL
            [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC th101 THEN
             FIRST_ASSUM ACCEPT_TAC;
             ALL_TAC] THEN
           DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
           ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1
             th]) THEN
           REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
           DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
           ALL_TAC]);
    by(FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
           CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
         REWRITE_TAC[IN_ELIM_THM; BETA_THM] THEN
         DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `g:B->B` STRIP_ASSUME_TAC)
           (DISJ_CASES_THEN SUBST1_TAC)) THENL
          [EXISTS_TAC `g:B->B` THEN
           CONJ_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
           DISJ1_TAC THEN X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
           FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
             is_eq(concl th) && rhs(concl th) = `c:A#A#A#A`)) THEN
           FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> let c = concl th in
             is_forall c && (let (vs,b) = strip_forall c in length vs = 2 &&
             is_imp b && is_eq(rand b) &&
             (try fst(dest_const(fst(strip_comb(lhs(rand b))))) = "ec_cov_point"
              with Failure _ -> false)))) THEN
           CONJ_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                           FIRST_ASSUM ACCEPT_TAC];
           EXISTS_TAC `I:B->B` THEN CONJ_TAC THENL
            [REWRITE_TAC[IMAGE_I] THEN
             MP_TAC(ISPEC `galois_group(KT,subfield_generated l (s:B->bool))
                             (I:B->B)` GROUP_ID) THEN
             REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)];
             ALL_TAC] THEN
           DISJ1_TAC THEN X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
           REWRITE_TAC[GRA_EC_MAP_I] THEN
           MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
             `ec_cov_point k (gu,gr,gs,gt) (ec_map (e:(B->bool)->A)
                ((thta2:(B#B)option->((B->bool)#(B->bool))option)
                  (P:(B#B)option)))`]
             EC_COV_POINT_ONE) THEN
           ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
           EXISTS_TAC `I:B->B` THEN CONJ_TAC THENL
            [REWRITE_TAC[IMAGE_I] THEN
             MP_TAC(ISPEC `galois_group(KT,subfield_generated l (s:B->bool))
                             (I:B->B)` GROUP_ID) THEN
             REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)];
             ALL_TAC] THEN
           DISJ2_TAC THEN X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
           REWRITE_TAC[GRA_EC_MAP_I] THEN
           MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
             `ec_cov_point k (gu,gr,gs,gt) (ec_map (e:(B->bool)->A)
                ((thta2:(B#B)option->((B->bool)#(B->bool))option)
                  (P:(B#B)option)))`]
             EC_COV_POINT_NEG_ONE) THEN
           ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]]])]);;

prioritize_real();;

the_interface := ecofjplacered_saved_interface;;
