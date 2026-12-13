(* ========================================================================= *)
(* Annuli of a curve over a valued field. For a function field l over k (via *)
(* h) and a valuation subring v of k, an annulus (dom,t,q) is a set dom of   *)
(* degree-1 places of l with a parameter t and a modulus q in the maximal    *)
(* ideal of v: t evaluates on dom exactly onto the c in the maximal ideal    *)
(* with c dividing q, t - c is a uniformizer at the place of c, and every    *)
(* function of order 0 on dom is, up to a constant, a power of t times a     *)
(* unit of v at every place of dom.                                          *)
(*                                                                           *)
(* Properties: the valuation of t - a at a place of dom; every function is a *)
(* function of order 0 on dom times a finite product of integer powers of    *)
(* the t - c; for q, t nonzero the inverted parameter h q / t gives an       *)
(* annulus on the same dom (the other end).                                  *)
(* Last section: an Abel summation of slope drops in an abelian group.       *)
(*                                                                           *)
(* Definition and theorems:                                                  *)
(*   curve_annulus                                                           *)
(*   CURVE_ANNULUS_EVAL_PARAM_SUB_CONST                                      *)
(*   CURVE_ANNULUS_PRODUCT_PARAM_SUB_ZPOW                                    *)
(*   CURVE_ANNULUS_TWO_END                                                   *)
(*   CURVE_ANNULUS_PRODUCT_POW_EXPONENT_EQ                                   *)
(*   ANNULUS_SLOPE_DROP_SUM_ZPOW_EQ_ID                                       *)
(* ========================================================================= *)
(* Pruned for this repository: none of the 5 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/curveresidue.ml";;
needs "FLT/curvedivisor.ml";;

(* ------------------------------------------------------------------------- *)
(* The annulus structure                                                     *)
(* ------------------------------------------------------------------------- *)

(* Properties of v stay hypotheses of the theorems.                          *)
let curve_annulus = new_definition
 `curve_annulus (k:A ring,l:B ring) (h:A->B) (v:A->bool)
                (dom:(B->bool)->bool,t:B,q:A) <=>
  (!P. P IN dom ==> curve_place (k,l) h P) /\
  t IN ring_carrier l /\
  q IN v /\ (q = ring_0 k \/ ~(ring_inv k q IN v)) /\
  (!P. P IN dom
       ==> curve_place_degree (k,l) h P = 1 /\ t IN P /\
           curve_eval (k,l) h P t IN v /\
           ~(ring_inv k (curve_eval (k,l) h P t) IN v) /\
           ~(curve_eval (k,l) h P t = ring_0 k) /\
           ?m. m IN v /\ (m = ring_0 k \/ ~(ring_inv k m IN v)) /\
               q = ring_mul k (curve_eval (k,l) h P t) m) /\
  (!c. c IN v /\ ~(ring_inv k c IN v) /\ ~(c = ring_0 k) /\
       (?m. m IN v /\ (m = ring_0 k \/ ~(ring_inv k m IN v)) /\
            q = ring_mul k c m)
       ==> ?!P. P IN dom /\ curve_eval (k,l) h P t = c) /\
  (!P. P IN dom
       ==> curve_ord l P (ring_sub l t (h (curve_eval (k,l) h P t))) = &1) /\
  (!f. f IN ring_carrier l /\ ~(f = ring_0 l) /\
       (!P. P IN dom ==> curve_ord l P f = &0)
       ==> ?m c. c IN ring_carrier k /\ ~(c = ring_0 k) /\
                 !P. P IN dom
                     ==> let u = ring_mul k
                                  (ring_mul k (curve_eval (k,l) h P f)
                                              (ring_inv k c))
                                  (group_zpow (unit_group k)
                                    (curve_eval (k,l) h P t) (--m)) in
                         u IN v /\ ~(u = ring_0 k) /\ ring_inv k u IN v)`;;
