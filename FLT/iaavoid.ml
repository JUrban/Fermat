(* ========================================================================= *)
(* Ihara avoidance level lowering: the Taylor-Wiles patching argument over *)
(* the scalar slices ring lowers the level of a modular residual           *)
(* eigensystem from N to N DIV v0 (helpers are local lets).                *)
(* ========================================================================= *)
(* Pruned for this repository: the one theorem of this file is not kept;     *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/patching.ml";;
needs "FLT/universalrep.ml";;
needs "FLT/deformationdet.ml";;
needs "FLT/detlocal.ml";;
needs "FLT/twtangent.ml";;
needs "FLT/twpresentationflat.ml";;
needs "FLT/twprimesq.ml";;
needs "FLT/complexconj.ml";;
needs "FLT/qbarunram_reps.ml";;
needs "FLT/cohlevel.ml";;
needs "FLT/heckeinst.ml";;
needs "FLT/heckeopcomm.ml";;
needs "FLT/patchlimit.ml";;
needs "FLT/slicedomain.ml";;
needs "FLT/slicefinite.ml";;
needs "FLT/slicedisc.ml";;
needs "FLT/powserfaithful.ml";;
needs "FLT/powsubst.ml";;
needs "FLT/qbarclosure.ml";;

let ia_tw_theta = new_definition
 `ia_tw_theta (thetabar:num+int->K) (Q:num->bool) (al:num->K) =
  \g:num+int. if ?q. q IN Q /\ g = INL q then al (OUTL g) else thetabar g`;;

let ia_tw_alpha = new_definition
 `ia_tw_alpha (k:K ring) (thetabar:num+int->K) (Q:num->bool) (al:num->K) <=>
  !q. q IN Q
      ==> al q IN ring_carrier k /\
          ring_add k (ring_pow k (al q) 2)
            (ring_mul k (ring_of_num k q) (thetabar (INR (&q:int)))) =
          ring_mul k (thetabar (INL q)) (al q)`;;

let ia_theta_frob = new_definition
 `ia_theta_frob (qb:A ring) (rb:(A->A)->K^2^2) (k:K ring) (S:num->bool)
   (thetabar:num+int->K) <=>
  !l (v:A->bool) (m:A->bool) (f:A->A).
     prime l /\ ~(l IN S) /\ valuation_lies_over qb (v,m) l /\
     is_frobenius_at (subfield_generated qb {},qb) I (v,m) l f
     ==> ring_matrix_trace k (rb f) = thetabar (INL l) /\
         ring_matrix_det k (rb f) =
         ring_mul k (ring_of_num k l) (thetabar (INR (&l:int)))`;;

let ia_modular_level = new_definition
 `ia_modular_level (r:R ring) M (S:num->bool) (k:K ring) (alg:R->K)
   (thetabar:num+int->K) <=>
  ~(group_carrier(FST(cohcarrier_ml_at r M
       (group_carrier(unit_group(integer_mod_ring M))) S k alg thetabar)) =
    {group_id(FST(cohcarrier_ml_at r M
       (group_carrier(unit_group(integer_mod_ring M))) S k alg thetabar))})`;;

let ia_tw_free_hyp = new_definition
 `ia_tw_free_hyp (qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring)
   p N
   (Tp:num->bool) (S:num->bool) (k:K ring) (alg:R->K) (thetabar:num+int->K) <=>
  !(n:num) (Q:num->bool) (al:num->K).
     1 <= n /\ tw_set qb k rb Sg p n Q /\ ia_tw_alpha k thetabar Q al
           ==> cohcarrier_tw_free r p N Tp Q S k alg (ia_tw_theta thetabar Q
             al)`;;

let ia_tw_coinv_hyp = new_definition
 `ia_tw_coinv_hyp (qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R
   ring) p N
   (Tp:num->bool) (S:num->bool) (k:K ring) (alg:R->K) (thetabar:num+int->K) <=>
  !(n:num) (Q:num->bool) (al:num->K) (V:num->bool).
     1 <= n /\
     tw_set qb k rb Sg p n Q /\ ia_tw_alpha k thetabar Q al /\
     V SUBSET Tp UNION Q
     ==> let L = cohcarrier_tw_level N Q
         and th = ia_tw_theta thetabar Q al in
         isomorphic_module (cohcarrier_ml_at_ring r L S k alg th)
          (cohcarrier_tw_char_quotient r p N Tp Q S k alg th
             (cohcarrier_tw_diamonds_at L V) (\d. ring_1 r),
           cohcarrier_ml_at r L
             (cohcarrier_tw_units p L ((Tp UNION Q) DIFF V)) S k alg th)`;;

let ia_tw_qold_hyp = new_definition
 `ia_tw_qold_hyp (qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring)
   p N
   (Tp:num->bool) (S:num->bool) (k:K ring) (alg:R->K) (thetabar:num+int->K) <=>
  !(n:num) (Q:num->bool) (al:num->K).
     1 <= n /\
     tw_set qb k rb Sg p n Q /\ ia_tw_alpha k thetabar Q al
     ==> let L = cohcarrier_tw_level N Q
         and th = ia_tw_theta thetabar Q al in
         let M0 = cohcarrier_ml_at r N (cohcarrier_tw_units p N Tp) S k alg
                    thetabar
         and M1 = cohcarrier_ml_at r L (cohcarrier_tw_units p L Tp) S k alg th
           in
         ?f. module_isomorphism r
              ((FST M0,(\a. SND M0 (cohcarrier_ml_at_frac r N S k alg thetabar
                                     (poly_const r a)))),
               (FST M1,(\a. SND M1 (cohcarrier_ml_at_frac r L S k alg th
                                     (poly_const r a))))) f /\
             (!l x. prime l /\ ~(l IN S) /\ ~(l divides L) /\
                    x IN group_carrier(FST M0)
                    ==> f (SND M0 (cohcarrier_ml_at_frac r N S k alg thetabar
                                    (poly_var r (INL l))) x) =
                        SND M1 (cohcarrier_ml_at_frac r L S k alg th
                                 (poly_var r (INL l))) (f x)) /\
             (!d x. d IN group_carrier(unit_group(integer_mod_ring L)) /\
                    x IN group_carrier(FST M0)
                    ==> f (SND M0 (cohcarrier_ml_at_frac r N S k alg thetabar
                                    (poly_var r (INR (d rem &N)))) x) =
                        SND M1 (cohcarrier_ml_at_frac r L S k alg th
                                 (poly_var r (INR d))) (f x))`;;

let ia2_ca_hyp = new_definition
 `ia2_ca_hyp (r:R ring) <=>
  local_ring r /\ noetherian_ring r /\ integral_domain r /\
  ring_unit r (ring_of_num r 2) /\
  adically_complete r {a | a IN ring_carrier r /\ ~ring_unit r a} /\
  FINITE(ring_carrier(quotient_ring r {a | a IN ring_carrier r /\ ~ring_unit r
    a}))`;;
