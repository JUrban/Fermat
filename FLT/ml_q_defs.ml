(* ========================================================================= *)
(* Modularity lifting, the primes q other than p: definitions. Two new       *)
(* constants, ml_ia_psi_rep_hyp and ml_ia_steinberg_hyp: two hypotheses of   *)
(* the corrected head of the Ihara-avoidance route (ML_IA_HEAD,              *)
(* FLT/ml_q_iahead.ml).                                                      *)
(*                                                                           *)
(* ml_ia_psi_rep_hyp: the hypothesis on the representation over the Hecke    *)
(* ring of the corrected Ihara-avoidance head. It replaces ia4_tw_exists_hyp *)
(* of FLT/iaavoid.ml, which contradicts its other hypotheses. For            *)
(* every n there is a Taylor-Wiles set Q of level n with rr primes, disjoint *)
(* from S, such that for every choice al of roots there are                  *)
(*   h    a ring homomorphism from Rinf (the slices ring) into the Hecke     *)
(*        ring TP of the quotient MP of M'_Q on which the diamonds at Tp     *)
(*        act by the character psi (cohcarrier_tw_char_hecke_ring), with     *)
(*        h (iota c) = the scalar c, and with a preimage of every diamond    *)
(*        at Q (NO surjectivity is asked);                                   *)
(*   j, rho  a maximal ideal of the Hecke ring TT of the FULL module M'_Q    *)
(*        and a j-adic representation over TT with trace T_l and             *)
(*        determinant l <l> at the Frobenius elements at the primes l        *)
(*        outside S not dividing L p, L the level of M'_Q (the text of       *)
(*        ia4_tw_exists_hyp but for the index of the diamond <l>, see        *)
(*        below);                                                            *)
(*   and a Frobenius element f at v0, a Hecke polynomial P that acts on      *)
(*        M'_Q as tr rho(f)^2 - 4 det rho(f), and an element u of TP with    *)
(*        h D = u times the operator of P on MP (u comes from the twist      *)
(*        that fixes the determinant and is a unit there; the head uses      *)
(*        only that u lies in TP).                                           *)
(*                                                                           *)
(* ml_ia_steinberg_hyp: the Steinberg hypothesis of the head. For every      *)
(* Taylor-Wiles set Q of level n >= 1, every choice al of roots and every    *)
(* j-adic representation rho over TT with trace T_l and determinant l <l>    *)
(* as above: if the trivial-character quotient M1 for the level N DIV v0     *)
(* and the set Tp DELETE v0 is zero, then every Hecke polynomial P that      *)
(* acts on M'_Q as tr rho(f)^2 - 4 det rho(f), f a Frobenius element at v0,  *)
(* maps the trivial-character quotient M0 for (N, Tp) into lam M0. It is     *)
(* ia_tw_steinberg_hyp of FLT/iaavoid.ml, with the same arguments, but       *)
(* for the index of the diamond <l> in its premise.                          *)
(*                                                                           *)
(* BOTH differ from the texts of FLT/iaavoid.ml (ia4_tw_exists_hyp,          *)
(* ia_tw_steinberg_hyp) in the determinant clause: the diamond at l is       *)
(* hop (INR (&l rem &L)), L the level, where those have hop (INR (&l)). The  *)
(* generators are the INR d with d a unit of Z/L, 0 <= d < L: for l >= L     *)
(* the index &l is none and hop (INR (&l)) is one unspecified operator, the  *)
(* same for all such l, so that clause fails for a representation with       *)
(* determinant l <l> as soon as two such primes have different diamonds.     *)
(* (ia_tw_qold_hyp of FLT/iaavoid.ml reduces its index in the same           *)
(* way: INR (d rem &N).)                                                     *)
(* ========================================================================= *)

needs "FLT/iaavoid.ml";;
needs "FLT/qbarunram_reps.ml";;

let ml_q_defs_saved_interface = !the_interface;;
let ml_q_defs_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

let ml_ia_psi_rep_hyp = new_definition
 `ml_ia_psi_rep_hyp (qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool)
   (r:R ring) p N (Tp:num->bool) (Sp:num->bool) (k:K ring) (alg:R->K)
   (thetabar:num+int->K) (psi:int->R) (Rinf:C ring) (Dc:C) (iota:R->C)
   (rr:num) (v0:num) <=>
  !(n:num). ?(Q:num->bool). tw_set qb k rb Sg p n Q /\ CARD Q = rr /\
     DISJOINT Q Sp /\
     !(al:num->K). ia_tw_alpha k thetabar Q al
        ==> let L = cohcarrier_tw_level N Q
            and th = ia_tw_theta thetabar Q al in
            let TQ = cohcarrier_tw_hecke_ring r p N Tp Q Sp k alg th
            and ML = cohcarrier_tw_ml r p N Tp Q Sp k alg th
            and MP = cohcarrier_tw_char_quotient r p N Tp Q Sp k alg th
                       (cohcarrier_tw_diamonds_at L Tp) psi
            and TP = cohcarrier_tw_char_hecke_ring r p N Tp Q Sp k alg th
                       (cohcarrier_tw_diamonds_at L Tp) psi in
            let hop = \x. RESTRICTION (group_carrier(FST ML))
                          (SND ML (cohcarrier_ml_at_frac r L Sp k alg th
                            (poly_var r x)))
            and pop = \P. RESTRICTION (group_carrier(FST MP)) (SND MP P) in
            ?h j (rho:(A->A)->(((int^2^2->R)#((num+int->num)->R)->bool)->
              ((int^2^2->R)#((num+int->num)->R)->bool))^2^2).
               ring_homomorphism (Rinf,TP) h /\
               (!c. c IN ring_carrier r
                    ==> h (iota c) =
                        pop (cohcarrier_ml_at_frac r L Sp k alg th
                              (poly_const r c))) /\
               (!d. d IN cohcarrier_tw_diamonds_at L Q
                    ==> ?t. t IN ring_carrier Rinf /\
                            h t =
                            pop (cohcarrier_ml_at_frac r L Sp k alg th
                                  (poly_var r (INR d)))) /\
               maximal_ideal TQ j /\
               galois_rep_adic (subfield_generated qb {},qb) I TQ j rho /\
               (!l (v:A->bool) (m:A->bool) (f:A->A).
                   prime l /\ ~(l IN Sp) /\ ~(l divides L * p) /\
                   valuation_lies_over qb (v,m) l /\
                   is_frobenius_at (subfield_generated qb {},qb) I (v,m) l f
                   ==> ring_matrix_trace TQ (rho f) = hop (INL l) /\
                       ring_matrix_det TQ (rho f) =
                       ring_mul TQ (ring_of_num TQ l)
                         (hop (INR ((&l:int) rem &L)))) /\
               (?(v:A->bool) (m:A->bool) (f:A->A) P u.
                   valuation_lies_over qb (v,m) v0 /\
                   is_frobenius_at (subfield_generated qb {},qb) I (v,m)
                     v0 f /\
                   P IN ring_carrier(cohcarrier_ml_at_ring r L Sp k alg th) /\
                   RESTRICTION (group_carrier(FST ML)) (SND ML P) =
                   ring_sub TQ (ring_pow TQ (ring_matrix_trace TQ (rho f)) 2)
                     (ring_mul TQ (ring_of_num TQ 4)
                       (ring_matrix_det TQ (rho f))) /\
                   u IN ring_carrier TP /\
                   h Dc = ring_mul TP u (pop P))`;;

(* The text of ia_tw_steinberg_hyp (FLT/iaavoid.ml) with the index of        *)
(* the diamond reduced; the bound variables S, TT, g of that text are Sp,    *)
(* TQ, x here.                                                               *)

let ml_ia_steinberg_hyp = new_definition
 `ml_ia_steinberg_hyp (qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool)
   (r:R ring) p N (Tp:num->bool) (Sp:num->bool) (k:K ring) (alg:R->K)
   (thetabar:num+int->K) (v0:num) (lam:R) <=>
  !(n:num) (Q:num->bool) (al:num->K) j
   (rho:(A->A)->(((int^2^2->R)#((num+int->num)->R)->bool)->
     ((int^2^2->R)#((num+int->num)->R)->bool))^2^2).
     1 <= n /\
     tw_set qb k rb Sg p n Q /\ ia_tw_alpha k thetabar Q al
     ==> let L = cohcarrier_tw_level N Q
         and th = ia_tw_theta thetabar Q al in
         let TQ = cohcarrier_tw_hecke_ring r p N Tp Q Sp k alg th
         and ML = cohcarrier_tw_ml r p N Tp Q Sp k alg th
         and M0 = cohcarrier_tw_char_quotient r p N Tp Q Sp k alg th
                    (cohcarrier_tw_diamonds_at L Tp) (\d. ring_1 r)
         and M1 = cohcarrier_tw_char_quotient r p (N DIV v0) (Tp DELETE v0)
                    Q Sp k alg th
                    (cohcarrier_tw_diamonds_at
                       (cohcarrier_tw_level (N DIV v0) Q) (Tp DELETE v0))
                    (\d. ring_1 r) in
         let hop = \x. RESTRICTION (group_carrier(FST ML))
                       (SND ML (cohcarrier_ml_at_frac r L Sp k alg th
                                 (poly_var r x))) in
         maximal_ideal TQ j /\
         galois_rep_adic (subfield_generated qb {},qb) I TQ j rho /\
         (!l (v:A->bool) (m:A->bool) (f:A->A).
             prime l /\ ~(l IN Sp) /\ ~(l divides L * p) /\
             valuation_lies_over qb (v,m) l /\
             is_frobenius_at (subfield_generated qb {},qb) I (v,m) l f
             ==> ring_matrix_trace TQ (rho f) = hop (INL l) /\
                 ring_matrix_det TQ (rho f) =
                 ring_mul TQ (ring_of_num TQ l)
                   (hop (INR ((&l:int) rem &L)))) /\
         group_carrier(FST M1) = {group_id(FST M1)}
         ==> !(v:A->bool) (m:A->bool) (f:A->A) P x.
                valuation_lies_over qb (v,m) v0 /\
                is_frobenius_at (subfield_generated qb {},qb) I (v,m)
                  v0 f /\
                P IN ring_carrier(cohcarrier_ml_at_ring r L Sp k alg th) /\
                RESTRICTION (group_carrier(FST ML)) (SND ML P) =
                ring_sub TQ (ring_pow TQ (ring_matrix_trace TQ (rho f)) 2)
                  (ring_mul TQ (ring_of_num TQ 4)
                    (ring_matrix_det TQ (rho f))) /\
                x IN group_carrier(FST M0)
                ==> ?y. y IN group_carrier(FST M0) /\
                        SND M0 P x =
                        SND M0 (cohcarrier_ml_at_frac r L Sp k alg th
                                 (poly_const r lam)) y`;;

type_invention_error := ml_q_defs_saved_tie;;
the_interface := ml_q_defs_saved_interface;;
