(* ========================================================================= *)
(* MODULARITY LIFTING ON RINGS OF TRACES: THE DEFINITIONS.                   *)
(*                                                                           *)
(* Representations are those of the Galois group of an algebraically closed  *)
(* field qb of characteristic 0 over its prime field, in the predicates of   *)
(* FLT/galrep.ml, galrepcond.ml, flatrep.ml and ml_rt_type2.ml.              *)
(*                                                                           *)
(*   ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (a,pa) rho                 *)
(*       rho is a lift of r over a of the type (Smin,ins,lin,zl,cp).         *)
(*   ml_ci_over l (Th,hT)                                                    *)
(*       Th is a complete intersection over l.                               *)
(*   ml_hecke_datum qb (k,r) p ty (l,pl) (Th,hT,pT) rhoT Fr (Mo,eT)          *)
(*       a Hecke ring with its representation and its module.                *)
(*   ml_hecke_point k (l,pl) (Th,hT,pT) (Mo,eT) Bp piT                       *)
(*       a point of a Hecke ring with a pairing on the module.               *)
(*   ml_rung_link l (Th1,hT1,piT1) (Mo1,eT1) B1 (Th0,hT0,piT0) (Mo0,eT0) B0  *)
(*                im jm dl cst                                               *)
(*       the maps between the modules of two levels.                         *)
(*   ml_rt_universal qb (k,r) p ty (l,pl) (Th,hT) rhoT (:B)                  *)
(*       every lift of the type over a finite local l-algebra on the type B  *)
(*       has the traces of a point of the Hecke ring.                        *)
(*   ml_tw_datum qb (k,r) p (Smin,zl,cp) (l,pl) (Th,hT) rhoT (Mo,eT) n Q     *)
(*               (TQ,hQ,pQ) rhoQ MQ (dq,kq) lam0                             *)
(*       a Taylor-Wiles datum over a Hecke datum, at the level n and the set *)
(*       Q: a ring TQ of operators on a module MQ with a lift rhoQ, diamonds *)
(*       dq j, a map lam0 of MQ onto Mo, and the freeness of MQ modulo the   *)
(*       n-th power of the maximal ideal of l.                               *)
(*                                                                           *)
(* The first lemmas on the type of a lift:                                   *)
(*   ML_LIFT_TYPE_MONO   more primes without a condition weaken the type.    *)
(*   ML_LIFT_TYPE_PAIR   two lifts of one type over finite local l-algebras  *)
(*       with residue field k give a lift of that type over their trace      *)
(*       algebra (FLT/tracelifts.ml) whose traces are the pairs of           *)
(*       their traces and whose projections are conjugate to the two lifts;  *)
(*       for the types without a line, with each of the three conditions at  *)
(*       p (FLT/tracelifts_ord.ml).                                          *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the overloading interface at its end.                                     *)
(* ========================================================================= *)

let ml_rt_defs_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* trace_pair_algebra, TRACE_PAIR_ALGEBRA_LIFT, TRACE_PAIR_ALGEBRA_CLAUSES;
   qbar_setting (FLT/qbarclosure.ml) *)
needs "FLT/tracelifts.ml";;
type_invention_error := false;;
(* TRACE_PAIR_ALGEBRA_STRICT_ORDINARY, TRACE_PAIR_ALGEBRA_ORDINARY *)
needs "FLT/tracelifts_ord.ml";;
type_invention_error := false;;
(* ml_galois_rep_line_at *)
needs "FLT/ml_rt_type2.ml";;
type_invention_error := false;;
(* QBAR_COMPLEX_CONJUGATION *)
needs "FLT/complexconj.ml";;
type_invention_error := true;;

let ml_rt_defs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* THE DEFINITIONS.                                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The type of a lift of r over a ring a with residue map pa onto k. A type  *)
(* is (Smin,ins,lin,zl,cp): Smin the primes of the minimal level, p among    *)
(* them; ins the primes at which nothing is asked; lin the primes with a     *)
(* line, zl t the reduction of the scalar of the Frobenius elements at t;    *)
(* cp the condition at p: 0 flat, 1 strictly ordinary, 2 ordinary. The lift  *)
(* rho is adic, reduces to r, is unramified outside the three sets, has      *)
(* cyclotomic determinant, is unipotent on inertia at the primes of Smin     *)
(* other than p, has the line at the primes of lin, and the condition at p.  *)
(* ------------------------------------------------------------------------- *)

let ml_lift_type = new_definition
 `ml_lift_type (qb:A ring) (k:K ring,r:(A->A)->K^2^2) (p:num)
               (Smin:num->bool,ins:num->bool,lin:num->bool,zl:num->K,cp:num)
               (a:B ring,pa:B->K) (rho:(A->A)->B^2^2) <=>
        galois_rep_adic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rho /\
        (!f. f IN group_carrier
                   (galois_group (subfield_generated qb {},qb) I)
             ==> ring_matrix_map pa (rho f) = r f) /\
        (!q. prime q /\ ~(q IN Smin) /\ ~(q IN ins) /\ ~(q IN lin)
             ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
                   (general_linear_group a) rho q) /\
        galois_rep_det_cyclotomic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rho p /\
        (!q. q IN Smin /\ ~(q = p)
             ==> galois_rep_unipotent_on_inertia_at
                   (subfield_generated qb {},qb) I a rho q) /\
        (!t. t IN lin
             ==> ?z. z IN ring_carrier a /\ pa z = zl t /\
                     ml_galois_rep_line_at (subfield_generated qb {},qb) I
                       a rho t z) /\
        (cp = 0 ==> galois_rep_flat_at (subfield_generated qb {},qb) I a
                      (ring_kernel (a,k) pa) rho p) /\
        (cp = 1 ==> galois_rep_strict_ordinary_at
                      (subfield_generated qb {},qb) I a
                      (ring_kernel (a,k) pa) rho p) /\
        (cp = 2 ==> galois_rep_ordinary_at (subfield_generated qb {},qb) I
                      a rho p)`;;

(* ------------------------------------------------------------------------- *)
(* A complete intersection over l: Th is the quotient of a ring of power     *)
(* series over l in rr variables by rr elements, compatibly with the         *)
(* structure map hT.                                                         *)
(* ------------------------------------------------------------------------- *)

let ml_ci_over = new_definition
 `ml_ci_over (l:L ring) (Th:T ring,hT:L->T) <=>
        ?(rr:num) f gq.
           (!i. i < rr ==> f i IN ring_carrier(powser_ring l {i | i < rr})) /\
           ring_isomorphism
             (quotient_ring (powser_ring l {i | i < rr})
                (ideal_generated (powser_ring l {i | i < rr})
                   {f i | i | i < rr}),Th) gq /\
           !c. c IN ring_carrier l
               ==> gq(ring_coset (powser_ring l {i | i < rr})
                       (ideal_generated (powser_ring l {i | i < rr})
                          {f i | i | i < rr})
                       (poly_const l c)) = hT c`;;

(* ------------------------------------------------------------------------- *)
(* A Hecke datum of a type: a local l-algebra Th with residue map pT onto k, *)
(* finite free over l, a lift rhoT of the type over it, generated by the     *)
(* image of l and the traces of rhoT at a set Fr of elements of the Galois   *)
(* group, and a nonzero Th-module Mo that is finite free over l.             *)
(* ------------------------------------------------------------------------- *)

let ml_hecke_datum = new_definition
 `ml_hecke_datum (qb:A ring) (k:K ring,r:(A->A)->K^2^2) (p:num)
                 (ty:(num->bool)#(num->bool)#(num->bool)#(num->K)#num)
                 (l:L ring,pl:L->K) (Th:T ring,hT:L->T,pT:T->K)
                 (rhoT:(A->A)->T^2^2) (Fr:(A->A)->bool)
                 (Mo:X group,eT:T->X->X) <=>
        residue_map (Th,k) pT /\ ring_homomorphism (l,Th) hT /\
        (!c. c IN ring_carrier l ==> pT(hT c) = pl c) /\
        (?b. FINITE b /\
             module_basis l
               (ring_additive_group Th,\c t. ring_mul Th (hT c) t) b) /\
        ml_lift_type qb (k,r) p ty (Th,pT) rhoT /\
        Fr SUBSET group_carrier
                    (galois_group (subfield_generated qb {},qb) I) /\
        ring_carrier(subring_generated Th
          (IMAGE hT (ring_carrier l) UNION
           {ring_add Th ((rhoT gg)$1$1) ((rhoT gg)$2$2) | gg IN Fr})) =
        ring_carrier Th /\
        module Th (Mo,eT) /\ ~(group_carrier Mo = {group_id Mo}) /\
        (?b. FINITE b /\ module_basis l (Mo,\c x. eT (hT c) x) b)`;;

(* ------------------------------------------------------------------------- *)
(* A point of a Hecke datum with its pairing: a homomorphism piT of Th onto  *)
(* l over l and over k with nonzero congruence ideal, a perfect pairing Bp   *)
(* of Mo over l for which Th is self-adjoint, a nonzero eigenspace of piT in *)
(* Mo, and the rank of Mo at most the rank of the eigenspace times the rank  *)
(* of Th.                                                                    *)
(* ------------------------------------------------------------------------- *)

let ml_hecke_point = new_definition
 `ml_hecke_point (k:K ring) (l:L ring,pl:L->K) (Th:T ring,hT:L->T,pT:T->K)
                 (Mo:X group,eT:T->X->X) (Bp:X->X->L) (piT:T->L) <=>
        ring_homomorphism(Th,l) piT /\
        (!c. c IN ring_carrier l ==> piT(hT c) = c) /\
        (!t. t IN ring_carrier Th ==> pl(piT t) = pT t) /\
        ~(IMAGE piT
            {a | a IN ring_carrier Th /\
                 !b. b IN ring_kernel(Th,l) piT
                     ==> ring_mul Th a b = ring_0 Th} = {ring_0 l}) /\
        (!x. x IN group_carrier Mo
             ==> module_homomorphism l
                   ((Mo,\c x. eT (hT c) x),ring_module l) (Bp x)) /\
        (!y. y IN group_carrier Mo
             ==> module_homomorphism l
                   ((Mo,\c x. eT (hT c) x),ring_module l) (\x. Bp x y)) /\
        (!a x y. a IN ring_carrier Th /\ x IN group_carrier Mo /\
                 y IN group_carrier Mo
                 ==> Bp (eT a x) y = Bp x (eT a y)) /\
        (!x. x IN group_carrier Mo /\
             (!y. y IN group_carrier Mo ==> Bp x y = ring_0 l)
             ==> x = group_id Mo) /\
        (!h. module_homomorphism l
               ((Mo,\c x. eT (hT c) x),ring_module l) h
             ==> ?x. x IN group_carrier Mo /\
                     !y. y IN group_carrier Mo ==> Bp x y = h y) /\
        ~({x | x IN group_carrier Mo /\
               !a. a IN ring_kernel(Th,l) piT ==> eT a x = group_id Mo} =
          {group_id Mo}) /\
        module_dimension l (Mo,\c x. eT (hT c) x) <=
        module_dimension l
          (subgroup_generated Mo
             {x | x IN group_carrier Mo /\
                  !a. a IN ring_kernel(Th,l) piT ==> eT a x = group_id Mo},
           \c x. eT (hT c) x) *
        module_dimension l
          (ring_additive_group Th,\c t. ring_mul Th (hT c) t)`;;

(* ------------------------------------------------------------------------- *)
(* The link of two levels (a lower level 1 and an upper level 0): maps im    *)
(* and jm between the modules, adjoint for the pairings, whose composite on  *)
(* the lower module is an element dl of Th1 with (piT1 dl) = (cst), cst not  *)
(* zero, and im maps the eigenspace of piT1 onto that of piT0.               *)
(* ------------------------------------------------------------------------- *)

let ml_rung_link = new_definition
 `ml_rung_link (l:L ring)
               (Th1:C ring,hT1:L->C,piT1:C->L) (Mo1:Y group,eT1:C->Y->Y)
               (B1:Y->Y->L)
               (Th0:T ring,hT0:L->T,piT0:T->L) (Mo0:X group,eT0:T->X->X)
               (B0:X->X->L) (im:Y->X) (jm:X->Y) (dl:C) (cst:L) <=>
        module_homomorphism l
          ((Mo1,\c x. eT1 (hT1 c) x),(Mo0,\c x. eT0 (hT0 c) x)) im /\
        module_homomorphism l
          ((Mo0,\c x. eT0 (hT0 c) x),(Mo1,\c x. eT1 (hT1 c) x)) jm /\
        (!y x. y IN group_carrier Mo0 /\ x IN group_carrier Mo1
               ==> B1 (jm y) x = B0 y (im x)) /\
        dl IN ring_carrier Th1 /\
        (!x. x IN group_carrier Mo1 ==> jm (im x) = eT1 dl x) /\
        ideal_generated l {piT1 dl} = ideal_generated l {cst} /\
        ~(cst = ring_0 l) /\
        IMAGE im
          {x | x IN group_carrier Mo1 /\
               !a. a IN ring_kernel(Th1,l) piT1 ==> eT1 a x = group_id Mo1} =
        {x | x IN group_carrier Mo0 /\
             !a. a IN ring_kernel(Th0,l) piT0 ==> eT0 a x = group_id Mo0}`;;

(* ------------------------------------------------------------------------- *)
(* Every lift of the type over a finite local l-algebra with residue field   *)
(* k, on the type B, has the traces of a homomorphism of the Hecke ring to   *)
(* that algebra over l. The last argument only carries the type B.           *)
(* ------------------------------------------------------------------------- *)

let ml_rt_universal = new_definition
 `ml_rt_universal (qb:A ring) (k:K ring,r:(A->A)->K^2^2) (p:num)
                  (ty:(num->bool)#(num->bool)#(num->bool)#(num->K)#num)
                  (l:L ring,pl:L->K) (Th:T ring,hT:L->T)
                  (rhoT:(A->A)->T^2^2) (s:B->bool) <=>
        !(a:B ring) ha pa rho.
            residue_map (a,k) pa /\ finite_algebra (l,a) ha /\
            (!c. c IN ring_carrier l ==> pa(ha c) = pl c) /\
            ml_lift_type qb (k,r) p ty (a,pa) rho
            ==> ?x. ring_homomorphism (Th,a) x /\
                    (!c. c IN ring_carrier l ==> x(hT c) = ha c) /\
                    !f. f IN group_carrier
                               (galois_group (subfield_generated qb {},qb) I)
                        ==> ring_matrix_trace a (ring_matrix_map x (rhoT f)) =
                            ring_matrix_trace a (rho f)`;;

(* ------------------------------------------------------------------------- *)
(* A Taylor-Wiles datum over a Hecke datum, at the level n and the set Q of  *)
(* primes: a finite local l-algebra TQ of operators on a module MQ, a lift   *)
(* rhoQ over TQ of the type with nothing asked at Q, operators dq j of TQ    *)
(* (the diamonds), j < CARD Q, and a map lam0 of MQ onto the module Mo of    *)
(* the Hecke datum.                                                          *)
(*   The diamonds are congruent to 1 and of order dividing p^(kq j), kq j at *)
(* least n. The diamond dq j is the value at an inertia element s at a prime *)
(* of Q of the character of inertia on an eigenline of a Frobenius element   *)
(* f there: for the roots al, be in TQ of the characteristic polynomial of   *)
(* rhoQ f over the two residual eigenvalues x, y,                            *)
(*       tr rhoQ (f s) - al tr rhoQ s = (be - al) dq j.                      *)
(*   lam0 is linear over l, its kernel lies in the subgroup generated by the *)
(* dq j z - z, and it carries the trace of rhoQ at a Frobenius element at a  *)
(* prime outside a finite set to the trace of rhoT there.                    *)
(*   MQ modulo the n-th power of the maximal ideal of l is free over the     *)
(* ring of power series over l in the variables y_j, j < CARD Q, acting      *)
(* through y_j |-> dq j - 1, modulo the (1 + y_j)^(p^(kq j)) - 1 and the     *)
(* n-th power of the maximal ideal of l.                                     *)
(* ------------------------------------------------------------------------- *)

let ml_tw_datum = new_definition
 `ml_tw_datum (qb:A ring) (k:K ring,r:(A->A)->K^2^2) (p:num)
              (Smin:num->bool,zl:num->K,cp:num)
              (l:L ring,pl:L->K) (Th:T ring,hT:L->T)
              (rhoT:(A->A)->T^2^2) (Mo:X group,eT:T->X->X)
              (n:num) (Q:num->bool)
              (TQ:(Y->Y) ring,hQ:L->Y->Y,pQ:(Y->Y)->K)
              (rhoQ:(A->A)->(Y->Y)^2^2) (MQ:Y group)
              (dq:num->Y->Y,kq:num->num) (lam0:Y->X) <=>
        finite_algebra (l,TQ) hQ /\ residue_map (TQ,k) pQ /\
        (!c. c IN ring_carrier l ==> pQ (hQ c) = pl c) /\
        module TQ (MQ,(\t y. t y)) /\
        finitely_generated_module l (MQ,(\c y. hQ c y)) /\
        ml_lift_type qb (k,r) p (Smin,Q,{},zl,cp) (TQ,pQ) rhoQ /\
        (!j. j < CARD Q
             ==> dq j IN ring_carrier TQ /\ pQ (dq j) = ring_1 k /\
                 n <= kq j /\
                 ring_pow TQ (dq j) (p EXP kq j) = ring_1 TQ) /\
        (!j. j < CARD Q
             ==> ?q v m f s x y.
                   q IN Q /\ valuation_lies_over qb (v,m) q /\
                   is_frobenius_at (subfield_generated qb {},qb) I
                     (v,m) q f /\
                   s IN group_carrier
                         (inertia_group (subfield_generated qb {},qb) I
                            (subring_generated qb v) m) /\
                   x IN ring_carrier k /\ y IN ring_carrier k /\
                   ~(x = y) /\
                   ring_matrix_trace k (r f) = ring_add k x y /\
                   ring_matrix_det k (r f) = ring_mul k x y /\
                   !al be.
                      al IN ring_carrier TQ /\ be IN ring_carrier TQ /\
                      ring_add TQ al be = ring_matrix_trace TQ (rhoQ f) /\
                      ring_mul TQ al be = ring_matrix_det TQ (rhoQ f) /\
                      pQ al = x /\ pQ be = y
                      ==> ring_sub TQ
                            (ring_matrix_trace TQ
                              (rhoQ (group_mul
                                 (galois_group
                                    (subfield_generated qb {},qb) I) f s)))
                            (ring_mul TQ al
                              (ring_matrix_trace TQ (rhoQ s))) =
                          ring_mul TQ (ring_sub TQ be al) (dq j)) /\
        group_homomorphism (MQ,Mo) lam0 /\
        IMAGE lam0 (group_carrier MQ) = group_carrier Mo /\
        (!c y. c IN ring_carrier l /\ y IN group_carrier MQ
               ==> lam0 (hQ c y) = eT (hT c) (lam0 y)) /\
        (!y. y IN group_carrier MQ /\ lam0 y = group_id Mo
             ==> y IN group_carrier
                       (subgroup_generated MQ
                         {group_mul MQ (dq j z) (group_inv MQ z) | j,z |
                          j < CARD Q /\ z IN group_carrier MQ})) /\
        (?sQ. FINITE sQ /\
              !q v m f y.
                 prime q /\ ~(q IN sQ) /\ valuation_lies_over qb (v,m) q /\
                 is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f /\
                 y IN group_carrier MQ
                 ==> lam0 (ring_matrix_trace TQ (rhoQ f) y) =
                     eT (ring_matrix_trace Th (rhoT f)) (lam0 y)) /\
        (?dm (bm:num->Y->bool).
           (!i. i < dm
                ==> bm i IN group_carrier
                     (FST(quotient_module (MQ,(\t y. t y))
                           (module_ideal_pow l (MQ,(\c y. hQ c y))
                              (ring_kernel (l,k) pl) n)))) /\
           (!x. x IN group_carrier
                      (FST(quotient_module (MQ,(\t y. t y))
                            (module_ideal_pow l (MQ,(\c y. hQ c y))
                               (ring_kernel (l,k) pl) n)))
                ==> ?c. (!i. i < dm
                             ==> c i IN ring_carrier
                                   (powser_ring l {i:num | i < CARD Q})) /\
                        x = group_sum
                             (FST(quotient_module (MQ,(\t y. t y))
                                   (module_ideal_pow l (MQ,(\c y. hQ c y))
                                      (ring_kernel (l,k) pl) n)))
                             {i | i < dm}
                             (\i. SND(quotient_module (MQ,(\t y. t y))
                                       (module_ideal_pow l
                                          (MQ,(\c y. hQ c y))
                                          (ring_kernel (l,k) pl) n))
                                    (powser_extend (l,TQ)
                                       (ring_kernel (TQ,k) pQ) hQ
                                       (\j. ring_sub TQ (dq j) (ring_1 TQ))
                                       (c i))
                                    (bm i))) /\
           (!c. (!i. i < dm
                     ==> c i IN ring_carrier
                           (powser_ring l {i:num | i < CARD Q}))
                ==> (group_sum
                       (FST(quotient_module (MQ,(\t y. t y))
                             (module_ideal_pow l (MQ,(\c y. hQ c y))
                                (ring_kernel (l,k) pl) n)))
                       {i | i < dm}
                       (\i. SND(quotient_module (MQ,(\t y. t y))
                                 (module_ideal_pow l (MQ,(\c y. hQ c y))
                                    (ring_kernel (l,k) pl) n))
                              (powser_extend (l,TQ)
                                 (ring_kernel (TQ,k) pQ) hQ
                                 (\j. ring_sub TQ (dq j) (ring_1 TQ))
                                 (c i))
                              (bm i)) =
                     group_id
                      (FST(quotient_module (MQ,(\t y. t y))
                            (module_ideal_pow l (MQ,(\c y. hQ c y))
                               (ring_kernel (l,k) pl) n))) <=>
                     !i. i < dm
                         ==> c i IN
                             ideal_generated
                              (powser_ring l {i:num | i < CARD Q})
                              ({ring_sub (powser_ring l {i:num | i < CARD Q})
                                 (ring_pow (powser_ring l {i:num | i < CARD Q})
                                   (ring_add
                                     (powser_ring l {i:num | i < CARD Q})
                                     (ring_1
                                       (powser_ring l {i:num | i < CARD Q}))
                                     (poly_var l j))
                                   (p EXP kq j))
                                 (ring_1
                                   (powser_ring l {i:num | i < CARD Q})) |
                                j | j < CARD Q} UNION
                               {poly_const l a | a |
                                a IN ideal_pow l (ring_kernel (l,k) pl)
                                       n}))))`;;

(* ========================================================================= *)
(* THE TYPE OF A LIFT: FIRST LEMMAS.                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* More primes without a condition: the type becomes weaker.                 *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_TYPE_MONO = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins ins' lin zl cp
    (a:B ring) pa rho.
        ins SUBSET ins' /\
        ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (a,pa) rho
        ==> ml_lift_type qb (k,r) p (Smin,ins',lin,zl,cp) (a,pa) rho`,
  REWRITE_TAC[ml_lift_type; SUBSET] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE TYPE PASSES TO THE TRACE ALGEBRA OF TWO LIFTS. For r odd and          *)
(* absolutely irreducible over the finite field k of odd characteristic p,   *)
(* and two lifts of r of one type over finite local l-algebras with residue  *)
(* field k: the trace algebra carries a lift of the same type whose traces   *)
(* are the pairs of the traces and whose two projections are conjugate to    *)
(* the two lifts (TRACE_PAIR_ALGEBRA_LIFT at a complex conjugation,          *)
(* TRACE_PAIR_ALGEBRA_CLAUSES, TRACE_PAIR_ALGEBRA_STRICT_ORDINARY,           *)
(* TRACE_PAIR_ALGEBRA_ORDINARY). Here for the types without a line, with     *)
(* each of the three conditions at p.                                        *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_TYPE_PAIR = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl cp
    (l:L ring) pl
    (b1:S ring) (h1:L->S) (p1:S->K) (rho1:(A->A)->S^2^2)
    (b2:U ring) (h2:L->U) (p2:U->K) (rho2:(A->A)->U^2^2).
        qbar_setting qb /\ prime p /\ ~(p = 2) /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        residual_galois_rep (subfield_generated qb {},qb) I k r /\
        galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k
          r /\
        galois_rep_odd (subfield_generated qb {},qb) I k r /\
        residue_map (l,k) pl /\ noetherian_ring l /\
        adically_complete l (ring_kernel (l,k) pl) /\
        residue_map (b1,k) p1 /\ finite_algebra (l,b1) h1 /\
        (!c. c IN ring_carrier l ==> p1(h1 c) = pl c) /\
        ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (b1,p1) rho1 /\
        residue_map (b2,k) p2 /\ finite_algebra (l,b2) h2 /\
        (!c. c IN ring_carrier l ==> p2(h2 c) = pl c) /\
        ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (b2,p2) rho2 /\
        lin = {} /\ (cp = 0 \/ cp = 1 \/ cp = 2)
        ==> ?rho. ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp)
                    (trace_pair_algebra l
                      (galois_group (subfield_generated qb {},qb) I)
                      (b1,h1,rho1) (b2,h2,rho2),p1 o FST) rho /\
                  galois_rep_equiv (subfield_generated qb {},qb) I b1 rho1
                    (\s. ring_matrix_map FST (rho s)) /\
                  galois_rep_equiv (subfield_generated qb {},qb) I b2 rho2
                    (\s. ring_matrix_map SND (rho s)) /\
                  !f. f IN group_carrier
                             (galois_group (subfield_generated qb {},qb) I)
                      ==> ring_matrix_trace
                           (trace_pair_algebra l
                             (galois_group (subfield_generated qb {},qb) I)
                             (b1,h1,rho1) (b2,h2,rho2)) (rho f) =
                          (ring_matrix_trace b1 (rho1 f),
                           ring_matrix_trace b2 (rho2 f))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["qs"; "pp"; "p2"; "fk"; "fink"; "chk"; "res"; "irr"; "odd"; "resl";
         "noe"; "cpl"; "res1"; "f1"; "v1"; "t1"; "res2"; "f2"; "v2"; "t2";
         "lin0"; "cp0"] (CONJUNCTS th))) THEN
  REMOVE_THEN "lin0" SUBST_ALL_TAC THEN
  REMOVE_THEN "cp0" (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
 (REMOVE_THEN "t1" (mlxb_label_conjuncts
    ["a1"; "l1"; "u1"; "d1"; "n1"; "c01"] o
    REWRITE_RULE[NOT_IN_EMPTY; ARITH_EQ] o
    GEN_REWRITE_RULE I [ml_lift_type]) THEN
  REMOVE_THEN "t2" (mlxb_label_conjuncts
    ["a2"; "l2"; "u2"; "d2"; "n2"; "c02"] o
    REWRITE_RULE[NOT_IN_EMPTY; ARITH_EQ] o
    GEN_REWRITE_RULE I [ml_lift_type]) THEN
  USE_THEN "a1" (LABEL_TAC "hr1" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  USE_THEN "a2" (LABEL_TAC "hr2" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  USE_THEN "res" (LABEL_TAC "hrb" o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  USE_THEN "qs" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [QBAR_SETTING_ALGEBRAIC]) THEN
  MP_TAC(ISPEC `qb:A ring` QBAR_COMPLEX_CONJUGATION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`cj:A->A`; `emb:A->complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_det (k:K ring) ((r:(A->A)->K^2^2) cj) =
    ring_neg k (ring_1 k)`
  (LABEL_TAC "dcj") THENL
   [USE_THEN "odd" (MATCH_MP_TAC o GEN_REWRITE_RULE I [galois_rep_odd]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `l:L ring`; `k:K ring`; `pl:L->K`; `b1:S ring`; `h1:L->S`;
    `p1:S->K`; `b2:U ring`; `h2:L->U`; `p2:U->K`; `r:(A->A)->K^2^2`;
    `rho1:(A->A)->S^2^2`; `rho2:(A->A)->U^2^2`; `cj:A->A`]
   TRACE_PAIR_ALGEBRA_LIFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:(A->A)->(S#U)^2^2`
   (mlxb_label_conjuncts ["hr"; "lr"; "eq1"; "eq2"; "trr"])) THEN
  EXISTS_TAC `rho:(A->A)->(S#U)^2^2` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `ring_homomorphism (b1:S ring,k:K ring) p1 /\
    ring_homomorphism (b2:U ring,k) p2`
  (CONJUNCTS_THEN2 (LABEL_TAC "hp1") (LABEL_TAC "hp2")) THENL
   [USE_THEN "res1" MP_TAC THEN USE_THEN "res2" MP_TAC THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier
              (galois_group (subfield_generated (qb:A ring) {},qb) I)
        ==> (p1:S->K) (ring_matrix_trace b1 ((rho1:(A->A)->S^2^2) s)) =
            (p2:U->K) (ring_matrix_trace b2 ((rho2:(A->A)->U^2^2) s))`
  (LABEL_TAC "trq") THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`b1:S ring`; `k:K ring`; `p1:S->K`;
                   `(rho1:(A->A)->S^2^2) s`] RING_MATRIX_TRACE_MAP) THEN
    MP_TAC(ISPECL [`b2:U ring`; `k:K ring`; `p2:U->K`;
                   `(rho2:(A->A)->U^2^2) s`] RING_MATRIX_TRACE_MAP) THEN
    SUBGOAL_THEN
     `ring_matrix b1 ((rho1:(A->A)->S^2^2) s) /\
      ring_matrix b2 ((rho2:(A->A)->U^2^2) s)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC
       `galois_group (subfield_generated (qb:A ring) {},qb) I` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN REFL_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `l:L ring`; `k:K ring`; `pl:L->K`; `b1:S ring`; `h1:L->S`;
    `p1:S->K`; `b2:U ring`; `h2:L->U`; `p2:U->K`; `rho1:(A->A)->S^2^2`;
    `rho2:(A->A)->U^2^2`; `rho:(A->A)->(S#U)^2^2`; `p:num`]
   TRACE_PAIR_ALGEBRA_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(mlxb_label_conjuncts ["ca"; "cu"; "cd"; "cn"; "cf"]) THEN
  USE_THEN "cd" (fun th -> USE_THEN "d1" (fun th1 -> USE_THEN "d2" (fun th2 ->
    LABEL_TAC "dcP" (MATCH_MP th (CONJ th1 th2))))) THEN
  REWRITE_TAC[ml_lift_type; NOT_IN_EMPTY; ARITH_EQ] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "ca" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "lr" ACCEPT_TAC;
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN USE_THEN "cu" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    USE_THEN "cd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN USE_THEN "cn" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    FIRST
     [USE_THEN "cf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
      MATCH_MP_TAC TRACE_PAIR_ALGEBRA_STRICT_ORDINARY THEN
      MAP_EVERY EXISTS_TAC [`pl:L->K`; `p2:U->K`] THEN
      ASM_REWRITE_TAC[] THEN NO_TAC;
      MATCH_MP_TAC TRACE_PAIR_ALGEBRA_ORDINARY THEN
      MAP_EVERY EXISTS_TAC
       [`k:K ring`; `pl:L->K`; `p1:S->K`; `p2:U->K`] THEN
      ASM_REWRITE_TAC[]]]));;

the_interface := ml_rt_defs_saved_interface;;
type_invention_error := ml_rt_defs_saved_tie;;
