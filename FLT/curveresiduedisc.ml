(* ========================================================================= *)
(* Residue discs of a regular prolongation and component charts. For a       *)
(* regular prolongation (w,r) of v along h: k -> l with residue field fb     *)
(* (the constant regular_prolongation of curveprolong.ml), the residue field *)
(* of v inside fb being subfield_generated fb (IMAGE s v):                   *)
(*                                                                           *)
(* - residue_disc_coord, residue_disc_pointwise, residue_disc_degree and     *)
(*   residue_disc:                                                           *)
(*   a set d of places of l is                                               *)
(*   the residue disc over the place q of fb with coordinate z;              *)
(* - residue_disc_family:                                                    *)
(*   residue discs disc q with coordinates coord q for the                   *)
(*   places q of fb outside a set n of nodes, pairwise disjoint;             *)
(* - component_chart (a structure): a                                        *)
(*   domain dom of places of l, a finite set of node places of fb and a      *)
(*   place map pm with the pointwise and degree conditions.                  *)
(*                                                                           *)
(* Result: a disc family gives a component chart whose domain is the union   *)
(* of the discs and whose place map sends the disc of q to q                 *)
(* (RESIDUE_DISC_FAMILY_COMPONENT_CHART_EXISTS).                             *)
(*                                                                           *)
(* Result 3: residue discs are preserved by a ring isomorphism iota of the   *)
(* residue fields of two regular prolongations of v with the same integers   *)
(* w that commutes with the residue maps on w and matches the places q1 and  *)
(* q2 (RESIDUE_DISC_ISOMORPHIC_RESIDUE_FIELD).                               *)
(* The compatibility of iota with s1 and s2 follows from r (h a) = s a of    *)
(* regular_prolongation.                                                     *)
(*                                                                           *)
(* Result 4: let S be a subring of l with h(V1) SUBSET S and S a UFD, every  *)
(* f of F1 a fraction g / u of S (u nonzero), and S / (p) integral over V1   *)
(* for each prime p of S not associated to h(varpi). Then for a rational     *)
(* place P (degree 1) containing S, with l integral over F1, some prime p    *)
(* of S not associated to h(varpi) gives curve_eval f = 0 iff p divides f    *)
(* (f IN S), and f IN P iff f = g / u with g, u IN S and p not dividing u    *)
(* (f IN F1) (RATIONAL_PLACE_EXISTS_PRIME_EVAL_ZERO_IFF_DIVIDES).            *)
(*                                                                           *)
(* Result 5: let k be algebraically closed, v a valuation subring of k       *)
(* with a ring homomorphism s: v -> fb (s a = 0 iff a = 0 or                 *)
(* ~(inv a IN v)) onto fb already on V1 SUBSET v, every valuation subring    *)
(* of l over h(k) other than l a DVR, k integral over V1[1/varpi], and       *)
(* S, F1 as in Result 4 with chi1: S -> fb a ring homomorphism, chi1(h a)    *)
(* = s a on V1, the units of S the f with chi1 f nonzero. Then every         *)
(* prime p of S not associated to h(varpi) gives a rational place P          *)
(* (degree 1) with f IN P, curve_eval f IN v, (curve_eval f = 0 or           *)
(* ~(inv(curve_eval f) IN v)) iff chi1 f = 0, and curve_eval f = 0 iff       *)
(* p divides f, for all f IN S                                               *)
(* (PRIME_EXISTS_RATIONAL_PLACE_EVAL_ZERO_IFF_DIVIDES).                      *)
(*                                                                           *)
(* Result 6: for a regular prolongation, a place q of fb over the residue    *)
(* field of v, a set S in w with chi0: S -> IMAGE s v,                       *)
(* r f IN q with residue chi0 f at q, a set D of rational places of l        *)
(* on which S is integral with curve_eval in v and (curve_eval f = 0 or      *)
(* ~(inv(curve_eval f) IN v)) iff chi0 f = 0, and every f of w in all        *)
(* P of D in S: for P IN D and f IN S, f IN P, curve_eval f IN v, and        *)
(* curve_eval f is a unit of v iff f has an inverse in S                     *)
(* (PACKAGE_DISC_EVAL_UNIT_IFF).                                             *)
(*                                                                           *)
(* Result 7 (after Result 5): for a regular prolongation (w,r) of v to l,    *)
(* a local subring N of l inside w with h(v) in N, each f of N equal to      *)
(* some h a modulo the nonunits, a nonunit y of N with r y nonzero such      *)
(* that each nonunit of N is y g + e with r e = 0, IMAGE r N noetherian,     *)
(* and each element of fb a quotient r f / r g: q = IMAGE r N is a           *)
(* rational place of fb over the residue field of v, nonunits f of N have    *)
(* r f = 0 or ~(inv(r f) IN q) and positive order when r f is nonzero,       *)
(* r y has order 1, f - h a nonunit gives r f = s a or ~(inv(r f - s a)      *)
(* IN q), and q is the only such place containing IMAGE r N                  *)
(* (REGULAR_PROLONGATION_NOETHERIAN_IMAGE_PLACE).                            *)
(* ========================================================================= *)
(* Pruned for this repository: none of the 9 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/curveprolong.ml";;
needs "FLT/curvetransport.ml";;
needs "FLT/curvealgcompositum.ml";;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

let residue_disc_coord = new_definition
 `residue_disc_coord (k:A ring,l:B ring) (h:A->B) (v:A->bool)
               (fb:C ring,s:A->C) (w:B->bool,r:B->C) (q:C->bool)
               (d:(B->bool)->bool) (z:B) <=>
  (!P. P IN d
       ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1 /\
           z IN P /\ curve_eval (k,l) h P z IN v /\
           (curve_eval (k,l) h P z = ring_0 k \/
            ~(ring_inv k (curve_eval (k,l) h P z) IN v))) /\
  z IN w /\ curve_ord fb q (r z) = &1 /\
  (!c. c IN v /\ (c = ring_0 k \/ ~(ring_inv k c IN v))
       ==> ?!P. P IN d /\ curve_eval (k,l) h P z = c) /\
  (!P. P IN d
       ==> curve_ord l P (ring_sub l z (h(curve_eval (k,l) h P z))) = &1) /\
  (!f. f IN ring_carrier l /\ ~(f = ring_0 l) /\
       (!P. P IN d ==> curve_ord l P f = &0)
       ==> ?c. c IN ring_carrier k /\ ~(c = ring_0 k) /\
               !P. P IN d
                   ==> ~(curve_eval (k,l) h P f = ring_0 k) /\
                       ring_div k (curve_eval (k,l) h P f) c IN v /\
                       ring_div k c (curve_eval (k,l) h P f) IN v)`;;

let residue_disc_pointwise = new_definition
 `residue_disc_pointwise (k:A ring,l:B ring) (h:A->B) (v:A->bool)
               (fb:C ring,s:A->C) (w:B->bool,r:B->C) (q:C->bool)
               (d:(B->bool)->bool) <=>
  !P. P IN d /\ curve_place_degree (k,l) h P = 1
      ==> !f. f IN w /\ (!P'. P' IN d ==> f IN P')
              ==> r f IN q /\ curve_eval (k,l) h P f IN v /\
                  (r f = s(curve_eval (k,l) h P f) \/
                   ~(ring_inv fb (ring_sub fb (s(curve_eval (k,l) h P f)) (r f))
                     IN q))`;;

let residue_disc_degree = new_definition
 `residue_disc_degree (k:A ring,l:B ring) (h:A->B) (v:A->bool)
               (fb:C ring,s:A->C) (w:B->bool,r:B->C) (q:C->bool)
               (d:(B->bool)->bool) <=>
  !g. g IN w /\ ~(r g = ring_0 fb)
      ==> !e:(B->bool)frag.
            (!P. P IN d ==> dest_frag e P = curve_ord l P g) /\
            (!P. ~(P IN d) ==> dest_frag e P = &0)
            ==> isum (frag_support e) (dest_frag e) = curve_ord fb q (r g)`;;

let residue_disc = new_definition
 `residue_disc (k:A ring,l:B ring) (h:A->B) (v:A->bool)
               (fb:C ring,s:A->C) (w:B->bool,r:B->C) (q:C->bool)
               (d:(B->bool)->bool) (z:B) <=>
  residue_disc_coord (k,l) h v (fb,s) (w,r) q d z /\
  residue_disc_pointwise (k,l) h v (fb,s) (w,r) q d /\
  residue_disc_degree (k,l) h v (fb,s) (w,r) q d`;;

let component_chart = new_definition
 `component_chart (k:A ring,l:B ring) (h:A->B) (v:A->bool)
               (fb:C ring,s:A->C) (w:B->bool,r:B->C)
               (dom:(B->bool)->bool,nodes:(C->bool)->bool,
                pm:(B->bool)->(C->bool)) <=>
  regular_prolongation (k,l) h v (fb,s) (w,r) /\
  (!P. P IN dom ==> curve_place (k,l) h P) /\
  FINITE nodes /\
  (!q. q IN nodes ==> curve_place (subfield_generated fb (IMAGE s v),fb) I q) /\
  (!P. curve_place (k,l) h P
       ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (pm P)) /\
  (!P. P IN dom ==> ~(pm P IN nodes)) /\
  (!P. P IN dom /\ curve_place_degree (k,l) h P = 1
       ==> !f. f IN w /\ (!P'. P' IN dom /\ pm P' = pm P ==> f IN P')
               ==> r f IN pm P /\ curve_eval (k,l) h P f IN v /\
                   (r f = s(curve_eval (k,l) h P f) \/
                    ~(ring_inv fb
                       (ring_sub fb (s(curve_eval (k,l) h P f)) (r f))
                      IN pm P))) /\
  (!g. g IN w /\ ~(r g = ring_0 fb)
       ==> !e:(B->bool)frag.
             (!P. P IN dom ==> dest_frag e P = curve_ord l P g) /\
             (!P. ~(P IN dom) ==> dest_frag e P = &0)
             ==> !q. curve_place (subfield_generated fb (IMAGE s v),fb) I q /\
                     ~(q IN nodes)
                     ==> isum {P | P IN frag_support e /\ pm P = q}
                              (dest_frag e) =
                         curve_ord fb q (r g))`;;
