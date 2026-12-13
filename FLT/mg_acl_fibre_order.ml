(* ========================================================================= *)
(* The order of a finite group over the Jacobian J_0(N) at a good place,     *)
(* from coordinates on the kernel of the reduction map (a step towards the   *)
(* flatness of the torsion of J_0(N) without the relative Jacobian).         *)
(*                                                                           *)
(* The setting: k an algebraic closure of the rationals                      *)
(* through h, J = jzero k h N, a place (v,m) of k over a prime p, and red,   *)
(* s, x, La with eight clauses on them as ANTECEDENTS: red a                 *)
(* reduction map (jzero_reduction_modl), its kernel stable under the         *)
(* decomposition group, s finite, the coordinates x i with values in m on    *)
(* the kernel and separating it, semilinear for inertia and permuted by the  *)
(* decomposition group, the sum given by power series La i over the ring of  *)
(* inertia dI = v INTER fixed_field k (inertia) (powser_expansion), and      *)
(* every residue class the reduction of a class fixed by inertia.            *)
(*                                                                           *)
(* ACL_FIBRE_ORDER: for a finite abelian group G of any type with an action  *)
(* mm of the decomposition group by homomorphisms, a map ph of G into J and  *)
(* a label q on G, both equivariant, (ph,q) one-to-one, the label of a       *)
(* product and the carry ph (z w) - (ph z + ph w) depending on the labels    *)
(* only: there is Od with hopf_order (dI,k) (\a. a) G mm Od which the        *)
(* decomposition group keeps (sg * f = (z |-> sg (f (mm (inverse sg) z))))   *)
(* and with f z - f z' in m for z, z' in one fibre (red (ph z) = red (ph z') *)
(* and q z = q z').                                                          *)
(*                                                                           *)
(* Od is generated over dI by the indicators of the fibres and the functions *)
(* z |-> x i (ph z - lf (red (ph z))), lf a lift fixed by inertia; it is a   *)
(* Hopf order by the criterion with congruences in the place of identities   *)
(* and without the inverse (HOPF_ORDER_GENERATORS_ADIC_MUL): the product of  *)
(* the generators is approximated by finite sums of products through the     *)
(* approximation of the coordinates of a sum (JZERO_KERNEL_SUM_APPROXIMABLE, *)
(* used twice on G x G: ph (z w) - lf(..) = (P + Q) + carry) and             *)
(* FUNCTION_ALGEBRA_PAIRS_SEPARATED; the decomposition group keeps it by the *)
(* same approximation on G (sg applied to the point of mm (inverse sg) z is  *)
(* the point of z plus a shift) and the closure lemma FUNCTION_ORDER_CLOSED. *)
(* Instances: G = J[p^n] with ph the identity and q constant (the order of   *)
(* the torsion), G = J[l^m] x Z/l^m with ph (x,c) = x + c z0 and q (x,c) = c *)
(* (the Kummer fibres of a rational class: ph alone is not one-to-one when   *)
(* z0 is a torsion class, the label is needed).                              *)
(*                                                                           *)
(* The lemmas, in the order of the file: ACL_PLACE_FACTS (the place),        *)
(* ACL_FIBRE_BASIC, ACL_FIBRE_POINT, ACL_FIBRE_GENS (the generators),        *)
(* ACL_FIBRE_CARRY, ACL_FIBRE_PAIRS (the ring on G x G),                     *)
(* ACL_FIBRE_PROD_IND, ACL_FIBRE_PROD_COORD, ACL_FIBRE_PROD (the product     *)
(* clause), ACL_FIBRE_HOPF (the order and the fibre clause),                 *)
(* ACL_FIBRE_LOCAL, ACL_FIBRE_SHIFT, ACL_FIBRE_TWIST_IND,                    *)
(* ACL_FIBRE_TWIST_COORD, ACL_FIBRE_DSTABLE (the decomposition group),       *)
(* ACL_FIBRE_ORDER.                                                          *)
(*                                                                           *)
(* General lemmas:                                                           *)
(*   PRODUCT_RING_SUM_APPLY, PRODUCT_RING_LOCALLY_CONSTANT (a function that  *)
(*   is constant on the fibres of an index map lies in a ring of functions   *)
(*   that holds the indicators of the fibres and the constants),             *)
(*   FUNCTION_TWIST_SUBRING_GENERATED; ABELIAN_GROUP_DIV_DIV_SHUFFLE,        *)
(*   GROUP_DIV_MUL_CANCEL, GROUP_DIV_MUL_DIV.                                *)
(* ========================================================================= *)

(* The order of the needs lines and the calls of prioritize between them are *)
(* chosen so that in a fresh load every file is read under an order of the   *)
(* numeral priorities under which the tree reads it.                         *)

let mg_acl_fibre_order_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_pa_defs.ml";;
type_invention_error := false;;
needs "FLT/hopforders.ml";;
type_invention_error := false;;
needs "FLT/mg_powser_expansion.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_hopf_order_adic.ml";;
type_invention_error := false;;
needs "FLT/mg_hopf_order_mul.ml";;
type_invention_error := false;;
needs "FLT/mg_acl_kernel_sum.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/jzeromtorsionlevel.ml";;
type_invention_error := false;;
needs "FLT/eisquotient.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_loc_groups.ml";;
type_invention_error := false;;
needs "FLT/raynaud.ml";;
type_invention_error := false;;
needs "FLT/mg_abv_exists.ml";;
type_invention_error := false;;
needs "FLT/mg_inertia_ring.ml";;
type_invention_error := mg_acl_fibre_order_saved_tie;;

let mg_acl_fibre_order_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* The types of the classes of J_0(N) over k and over the residue field of   *)
(* the place, as abbreviations of the parser for this file (removed at its   *)
(* end).                                                                     *)

new_type_abbrev("acl_jt",
 `:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`);;
new_type_abbrev("acl_yt",
 `:((((1->num)->B->bool)#((1->num)->B->bool)->bool)->bool)frag->bool`);;

(* ------------------------------------------------------------------------- *)
(* The setting as one predicate: the antecedent of the theorem (six on k,   *)
(* h, N, p, v, m; eight on red, s, x, La; eight on G, mm, ph, q).           *)
(* ------------------------------------------------------------------------- *)

let acl_fibre_data = new_definition
 `acl_fibre_data (k:B ring) (h:real->B) N p v m red (s:num->bool) x La
                 (G:W group) (mm:(B->B)->W->W) ph (q:W->L) <=>
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(N = 0) /\ prime p /\ ~(p divides N) /\
     valuation_lies_over k (v,m) p /\
      (jzero_reduction_modl k h N p (v,m) red) /\
      (!sg P.
          sg IN group_carrier(decomposition_group(rational_field,k) h m) /\
          P IN group_carrier(jzero k h N) /\
          red P =
          group_id(jzero_c (quotient_ring (subring_generated k v) m) N)
          ==> red (IMAGE (frag_extend
                    (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) P) =
              group_id(jzero_c (quotient_ring (subring_generated k v) m) N)) /\
      (FINITE s) /\
      (!i P. i IN s /\
             P IN group_carrier(jzero k h N) /\
             red P =
             group_id(jzero_c (quotient_ring (subring_generated k v) m) N)
             ==> x i P IN m) /\
      (!P Q.
          P IN group_carrier(jzero k h N) /\
          red P =
          group_id(jzero_c (quotient_ring (subring_generated k v) m) N) /\
          Q IN group_carrier(jzero k h N) /\
          red Q =
          group_id(jzero_c (quotient_ring (subring_generated k v) m) N) /\
          (!i. i IN s ==> (x i P:B) = x i Q)
          ==> P = Q) /\
      ((!sg i P.
           sg IN group_carrier
                  (inertia_group(rational_field,k) h
                     (subring_generated k v) m) /\
           i IN s /\
           P IN group_carrier(jzero k h N) /\
           red P =
           group_id(jzero_c (quotient_ring (subring_generated k v) m) N)
           ==> x i (IMAGE (frag_extend
                     (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) P) =
               sg (x i P)) /\
       (!sg i.
          sg IN group_carrier(decomposition_group(rational_field,k) h m) /\
          i IN s
          ==> ?j. j IN s /\
                  !P. P IN group_carrier(jzero k h N) /\
                      red P =
                      group_id
                       (jzero_c (quotient_ring (subring_generated k v) m) N)
                      ==> x j (IMAGE (frag_extend
                                (frag_of o
                                 IMAGE (laurent_coeffmap (k,k) sg))) P) =
                          sg (x i P))) /\
      ((!i. i IN s
            ==> La i IN
                ring_carrier
                 (powser_ring
                   (subring_generated k
                     (v INTER
                      fixed_field k
                       (group_carrier
                         (inertia_group(rational_field,k) h
                            (subring_generated k v) m))))
                   {w:num#num | FST w < 2 /\ SND w IN s}) /\
                La i monomial_1 = ring_0 k) /\
       (!i P Q.
           i IN s /\
           P IN group_carrier(jzero k h N) /\
           red P =
           group_id(jzero_c (quotient_ring (subring_generated k v) m) N) /\
           Q IN group_carrier(jzero k h N) /\
           red Q =
           group_id(jzero_c (quotient_ring (subring_generated k v) m) N)
           ==> powser_expansion (subring_generated k v)
                {w:num#num | FST w < 2 /\ SND w IN s}
                {(\w. if FST w = 0 then x (SND w) P else x (SND w) Q)}
                (\t. x i (group_mul (jzero k h N) P Q))
                (La i))) /\
      (!y. y IN group_carrier
                 (jzero_c (quotient_ring (subring_generated k v) m) N)
           ==> ?c. c IN group_carrier(jzero k h N) /\
                   red c = y /\
                   !sg. sg IN group_carrier
                               (inertia_group(rational_field,k) h
                                  (subring_generated k v) m)
                        ==> IMAGE (frag_extend
                              (frag_of o
                               IMAGE (laurent_coeffmap (k,k) sg))) c =
                            c) /\
     abelian_group G /\ FINITE(group_carrier G) /\
     group_action (decomposition_group(rational_field,k) h m)
                  (group_carrier G) mm /\
     (!sg. sg IN group_carrier(decomposition_group(rational_field,k) h m)
           ==> group_homomorphism (G,G) (mm sg)) /\
     (!z. z IN group_carrier G ==> ph z IN group_carrier(jzero k h N)) /\
     (!sg z.
         sg IN group_carrier(decomposition_group(rational_field,k) h m) /\
         z IN group_carrier G
         ==> ph (mm sg z) =
             IMAGE (frag_extend
               (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) (ph z) /\
             q (mm sg z) = q z) /\
     (!z z'. z IN group_carrier G /\ z' IN group_carrier G /\
             ph z = ph z' /\ q z = q z'
             ==> z = z') /\
     (!z1 z2 w1 w2.
         z1 IN group_carrier G /\ z2 IN group_carrier G /\
         w1 IN group_carrier G /\ w2 IN group_carrier G /\
         q z1 = q z2 /\ q w1 = q w2
         ==> q (group_mul G z1 w1) = q (group_mul G z2 w2) /\
             group_div (jzero k h N) (ph (group_mul G z1 w1))
                       (group_mul (jzero k h N) (ph z1) (ph w1)) =
             group_div (jzero k h N) (ph (group_mul G z2 w2))
                       (group_mul (jzero k h N) (ph z2) (ph w2)))`;;

(* ------------------------------------------------------------------------- *)
(* Lifts fixed by inertia (the eighth clause, with a choice made), the two   *)
(* families of generators, and the generated ring of functions on G.         *)
(* ------------------------------------------------------------------------- *)

let acl_fibre_lift = new_definition
 `acl_fibre_lift (k:B ring) (h:real->B) N v m red lf <=>
    !y. y IN group_carrier
              (jzero_c (quotient_ring (subring_generated k v) m) N)
        ==> lf y IN group_carrier(jzero k h N) /\
            red (lf y) = y /\
            !sg. sg IN group_carrier
                        (inertia_group(rational_field,k) h
                           (subring_generated k v) m)
                 ==> IMAGE (frag_extend
                       (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                       (lf y) = lf y`;;

let acl_fibre_ind = new_definition
 `acl_fibre_ind (k:B ring) (G:W group) (red:Q->R) (ph:W->Q) (q:W->L) a =
    RESTRICTION (group_carrier G)
      (\z. if (red (ph z),q z) = a then ring_1 k else ring_0 k)`;;

let acl_fibre_coord = new_definition
 `acl_fibre_coord (k:B ring) (h:real->B) N (G:W group) red x ph
    (lf:R->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) (i:num) =
    RESTRICTION (group_carrier G)
      (\z. x i (group_div (jzero k h N) (ph z) (lf (red (ph z)))):B)`;;

let acl_fibre_gens = new_definition
 `acl_fibre_gens (k:B ring) (h:real->B) N (G:W group) red (s:num->bool) x
                 ph (q:W->L)
    (lf:R->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) =
    IMAGE (acl_fibre_ind k G red ph q)
          (IMAGE (\z. red (ph z),q z) (group_carrier G)) UNION
    IMAGE (acl_fibre_coord k h N G red x ph lf) s`;;

let acl_fibre_gensc = new_definition
 `acl_fibre_gensc (k:B ring) (h:real->B) N v m (G:W group) red
                  (s:num->bool) x ph (q:W->L)
    (lf:R->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) =
    acl_fibre_gens k h N G red s x ph q lf UNION
    IMAGE (\a. RESTRICTION (group_carrier G) (\z. a))
          (ring_carrier
            (subring_generated k
              (v INTER
               fixed_field k
                (group_carrier
                  (inertia_group(rational_field,k) h
                     (subring_generated k v) m)))))`;;

let acl_fibre_ring = new_definition
 `acl_fibre_ring (k:B ring) (h:real->B) N v m (G:W group) red
                 (s:num->bool) x ph (q:W->L)
    (lf:R->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) =
    ring_carrier
     (subring_generated (product_ring (group_carrier G) (\z. k))
        (acl_fibre_gensc k h N v m G red s x ph q lf))`;;

(* The ring of functions on G x G generated by the pullbacks of the          *)
(* generators along the two projections (the set of the lemma                *)
(* FUNCTION_ALGEBRA_PAIRS_SEPARATED). The set abstractions bind f alone      *)
(* (written out: G occurs on both sides of the bar).                         *)

let acl_fibre_ring_sq = new_definition
 `acl_fibre_ring_sq (k:B ring) (h:real->B) N v m (G:W group) red
                  (s:num->bool) x ph (q:W->L)
    (lf:R->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) =
    ring_carrier
     (subring_generated
       (product_ring (group_carrier G CROSS group_carrier G) (\t. k))
       ({RESTRICTION (group_carrier G CROSS group_carrier G)
                     (\t. f (FST t)) | f |
         f IN acl_fibre_gensc k h N v m G red s x ph q lf} UNION
        {RESTRICTION (group_carrier G CROSS group_carrier G)
                     (\t. f (SND t)) | f |
         f IN acl_fibre_gensc k h N v m G red s x ph q lf}))`;;

(* ------------------------------------------------------------------------- *)
(* A finite sum in a ring of functions is computed pointwise; a function     *)
(* that is constant on the fibres of an index map lies in every ring of      *)
(* functions on a finite set that holds the indicators of the fibres and     *)
(* the constants concerned.                                                  *)
(* ------------------------------------------------------------------------- *)

let PRODUCT_RING_SUM_APPLY = prove
 (`!(w:D ring) (ts:U->bool) (ix:X->bool) (f:X->U->D) t.
        FINITE ix /\ t IN ts /\
        (!i. i IN ix ==> f i IN ring_carrier(product_ring ts (\u. w)))
        ==> ring_sum (product_ring ts (\u. w)) ix f t =
            ring_sum w ix (\i. f i t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (product_ring ts (\u. w),w) (\x:U->D. x (t:U))`
   (fun th -> MP_TAC(ISPECL [`f:X->U->D`; `ix:X->bool`]
                (MATCH_MP RING_HOMOMORPHISM_SUM th)))
  THENL
   [MP_TAC(ISPECL [`\u:U. (w:D ring)`; `ts:U->bool`; `t:U`]
      RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[o_DEF]]);;

let PRODUCT_RING_LOCALLY_CONSTANT = prove
 (`!(w:D ring) (ts:U->bool) (ot:(U->D)->bool) (ix:U->X) (c:X->D).
        FINITE ts /\ ot subring_of product_ring ts (\u. w) /\
        (!t. t IN ts
             ==> c (ix t) IN ring_carrier w /\
                 RESTRICTION ts
                   (\u. if ix u = ix t then ring_1 w else ring_0 w) IN ot /\
                 RESTRICTION ts (\u. c (ix t)) IN ot)
        ==> RESTRICTION ts (\t. c (ix t)) IN ot`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `P = product_ring (ts:U->bool) (\u. (w:D ring))` THEN
  ABBREV_TAC
   `tm = \a:X. ring_mul P (RESTRICTION ts (\u:U. (c:X->D) a))
            (RESTRICTION ts
               (\u. if (ix:U->X) u = a then ring_1 w else ring_0 w))` THEN
  SUBGOAL_THEN `!t:U. t IN ts ==> (tm:X->U->D) (ix t) IN ot`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:U` THEN DISCH_TAC THEN EXPAND_TAC "tm" THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f:U->D. f IN ot ==> f IN ring_carrier P` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION ts (\t:U. (c:X->D) (ix t)) =
    ring_sum P (IMAGE (ix:U->X) ts) tm`
  SUBST1_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[FORALL_IN_IMAGE]] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `ts:U->bool` THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`P:(U->D)ring`; `IMAGE (ix:U->X) ts`; `tm:X->U->D`]
      RING_SUM) THEN
    EXPAND_TAC "P" THEN REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[IN];
    ALL_TAC] THEN
  X_GEN_TAC `t:U` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  MP_TAC(ISPECL [`w:D ring`; `ts:U->bool`; `IMAGE (ix:U->X) ts`;
                 `tm:X->U->D`; `t:U`] PRODUCT_RING_SUM_APPLY) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w (IMAGE (ix:U->X) ts)
      (\a. if a = ix (t:U) then (c:X->D) (ix t) else ring_0 w)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_SUM_DELTA] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC `u:U` THEN DISCH_TAC THEN EXPAND_TAC "tm" THEN
  EXPAND_TAC "P" THEN REWRITE_TAC[PRODUCT_RING] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [EQ_SYM_EQ] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The twist f |-> sg o f o tw of functions on ts by a ring homomorphism sg  *)
(* of w and a map tw of ts into itself carries a generated ring of           *)
(* functions into a subring ot as soon as it carries the generators into     *)
(* ot.                                                                       *)
(* ------------------------------------------------------------------------- *)

let FUNCTION_TWIST_SUBRING_GENERATED = prove
 (`!(w:D ring) (ts:U->bool) sg (tw:U->U) (sgen:(U->D)->bool) ot.
        ring_homomorphism (w,w) sg /\ (!t. t IN ts ==> tw t IN ts) /\
        ot subring_of product_ring ts (\u. w) /\
        (!f. f IN ring_carrier(product_ring ts (\u. w)) /\ f IN sgen
             ==> RESTRICTION ts (\t. sg (f (tw t))) IN ot)
        ==> !f. f IN ring_carrier
                      (subring_generated (product_ring ts (\u. w)) sgen)
                ==> RESTRICTION ts (\t. sg (f (tw t))) IN ot`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `P = product_ring (ts:U->bool) (\u. (w:D ring))` THEN
  SUBGOAL_THEN
   `!f t. f IN ring_carrier P /\ t IN ts
          ==> (f:U->D) ((tw:U->U) t) IN ring_carrier w`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 P = RESTRICTION ts (\t:U. ring_0 (w:D ring)) /\
    ring_1 P = RESTRICTION ts (\t:U. ring_1 (w:D ring)) /\
    (!f. ring_neg P f = RESTRICTION ts (\t:U. ring_neg (w:D ring) (f t))) /\
    (!f f'. ring_add P f f' =
            RESTRICTION ts (\t:U. ring_add (w:D ring) (f t) (f' t))) /\
    (!f f'. ring_mul P f f' =
            RESTRICTION ts (\t:U. ring_mul (w:D ring) (f t) (f' t)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[PRODUCT_RING]; ALL_TAC] THEN
  MATCH_MP_TAC SUBRING_GENERATED_INDUCT_STRONG THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `RESTRICTION ts (\t:U. (sg:D->D) (ring_0 P ((tw:U->U) t))) = ring_0 P`
     (fun th -> ASM_SMT_TAC[th; IN_SUBRING_0]) THEN
    ASM_REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    SUBGOAL_THEN
     `RESTRICTION ts (\t:U. (sg:D->D) (ring_1 P ((tw:U->U) t))) = ring_1 P`
     (fun th -> ASM_SMT_TAC[th; IN_SUBRING_1]) THEN
    ASM_REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_1];
    X_GEN_TAC `f:U->D` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION ts (\t:U. (sg:D->D) (ring_neg P f ((tw:U->U) t))) =
      ring_neg P (RESTRICTION ts (\t. sg (f (tw t))))`
     (fun th -> ASM_SMT_TAC[th; IN_SUBRING_NEG]) THEN
    ASM_REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_NEG];
    MAP_EVERY X_GEN_TAC [`f:U->D`; `f':U->D`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION ts (\t:U. (sg:D->D) (ring_add P f f' ((tw:U->U) t))) =
      ring_add P (RESTRICTION ts (\t. sg (f (tw t))))
                 (RESTRICTION ts (\t. sg (f' (tw t))))`
     (fun th -> ASM_SMT_TAC[th; IN_SUBRING_ADD]) THEN
    ASM_REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_ADD];
    MAP_EVERY X_GEN_TAC [`f:U->D`; `f':U->D`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION ts (\t:U. (sg:D->D) (ring_mul P f f' ((tw:U->U) t))) =
      ring_mul P (RESTRICTION ts (\t. sg (f (tw t))))
                 (RESTRICTION ts (\t. sg (f' (tw t))))`
     (fun th -> ASM_SMT_TAC[th; IN_SUBRING_MUL]) THEN
    ASM_REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The place: what the construction takes from the main                      *)
(* line (QBAR_INERTIA_DVR_DATUM_FIXED, QBAR_DECOMPOSITION_GROUP_FORMS and    *)
(* _STABLE, INERTIA_GROUP_NORMAL_SUBGROUP) and from the file of the ring of  *)
(* inertia (VALUATION_SUBRING_INERTIA_RING_INTEGRAL), said for the groups    *)
(* ip, dp of the form (rational_field,k) h and the ring of inertia di.       *)
(* ------------------------------------------------------------------------- *)

let ACL_PLACE_FACTS = prove
 (`!(k:B ring) (h:real->B) p v m ip dp di.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        prime p /\ valuation_lies_over k (v,m) p /\
        ip = group_carrier
              (inertia_group(rational_field,k) h (subring_generated k v) m) /\
        dp = group_carrier(decomposition_group(rational_field,k) h m) /\
        di = v INTER fixed_field k ip
        ==> field k /\ v subring_of k /\ m SUBSET v /\
            ring_ideal (subring_generated k v) m /\
            di subring_of k /\ di SUBSET v /\
            PID(subring_generated k di) /\
            group_carrier(galois_group(subring_generated k di,k) (\a. a)) =
            ip /\
            (!y. y IN ring_carrier k /\ (!sg. sg IN ip ==> sg y = y)
                 ==> ?a b. a IN di /\ b IN di /\ ~(b = ring_0 k) /\
                           ring_mul k b y = a) /\
            (!sg. sg IN ip ==> sg IN dp) /\
            (!sg. sg IN dp
                  ==> sg IN group_carrier(galois_group(rational_field,k) h) /\
                      ring_homomorphism (k,k) sg /\ inverse sg IN dp /\
                      (!a. sg (inverse sg a) = a) /\
                      (!a. inverse sg (sg a) = a)) /\
            (!sg ta. sg IN dp /\ ta IN dp ==> sg o ta IN dp) /\
            (!sg ta. sg IN dp /\ ta IN ip ==> inverse sg o ta o sg IN ip) /\
            (!sg a. sg IN dp /\ a IN di ==> sg a IN di) /\
            (!z. z IN v
                 ==> integral_element (subring_generated k di,k) (\a. a) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[algebraic_extension; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`]
    RATIONAL_ALGEBRAIC_EXTENSION_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `qbar_setting (k:B ring)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[QBAR_SETTING_ALGEBRAIC]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`; `p:num`]
    LOCAL_PLACE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN v
        ==> integral_element
             (subring_generated k
               (v INTER
                fixed_field k
                 (group_carrier
                   (inertia_group(rational_field,k) (h:real->B)
                      (subring_generated k v) m))),k)
             (\a. a) z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC VALUATION_SUBRING_INERTIA_RING_INTEGRAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(rational_field,k) (h:real->B) =
    galois_group(subfield_generated k {},k) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_RATIONAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `decomposition_group(rational_field,k) (h:real->B) m =
    decomposition_group(subfield_generated k {},k) I m /\
    inertia_group(rational_field,k) h (subring_generated k v) m =
    inertia_group(subfield_generated k {},k) I (subring_generated k v) m`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th])
  THENL [ASM_REWRITE_TAC[decomposition_group; inertia_group]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `p:num`; `v:B->bool`; `m:B->bool`]
    QBAR_INERTIA_DVR_DATUM_FIXED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`; `p:num`]
    QBAR_DECOMPOSITION_GROUP_FORMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THEN
  ABBREV_TAC
   `dgr = decomposition_group(subfield_generated k {},k) (I:B->B)
            (m INTER ring_carrier(ring_of_integers k))` THEN
  ABBREV_TAC `dg = group_carrier(dgr:(B->B)group)` THEN
  ABBREV_TAC
   `ig = group_carrier
          (inertia_group(subfield_generated k {},k) (I:B->B)
             (ring_of_integers k)
             (m INTER ring_carrier(ring_of_integers k)))` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(m:B->bool) SUBSET v` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_id (dgr:(B->B)group) = I /\ group_inv dgr = inverse /\
    group_mul dgr = (o) /\
    (!sg. sg IN dg
          ==> sg IN group_carrier
                     (galois_group(subfield_generated (k:B ring) {},k) I))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["dg"; "dgr"] THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ig:(B->B)->bool) normal_subgroup_of dgr` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ig"; "dgr"] THEN
    MATCH_MP_TAC INERTIA_GROUP_NORMAL_SUBGROUP THEN
    REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS] THEN
    MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
    MATCH_MP_TAC VALUATION_SUBRING_CONTRACTION_RING_OF_INTEGERS THEN
    EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!sg:B->B. sg IN ig ==> sg IN dg` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg:B->B. sg IN dg
        ==> sg IN group_carrier(galois_group(subfield_generated k {},k) I) /\
            ring_homomorphism (k,k) sg /\ inverse sg IN dg /\
            (!a. sg (inverse sg a) = a) /\ (!a. inverse sg (sg a) = a)`
  (LABEL_TAC "dgf") THENL
   [X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`dgr:(B->B)group`; `sg:B->B`] GROUP_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(sg:B->B) IN group_carrier(galois_group(subfield_generated k {},k) I)`
    MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN SIMP_TAC[] THEN
    REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
    MESON_TAC[PERMUTES_INVERSES; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!sg ta:B->B. sg IN dg /\ ta IN dg ==> sg o ta IN dg`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`dgr:(B->B)group`; `sg:B->B`; `ta:B->B`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg ta:B->B. sg IN dg /\ ta IN ig ==> inverse sg o ta o sg IN ig`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `sg:B->B` o CONJUNCT2 o
      GEN_REWRITE_RULE I [NORMAL_SUBGROUP_CONJUGATE_INV]) THEN
    ASM_REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM; IN_SING] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier k /\ (!sg:B->B. sg IN ig ==> sg y = y)
        ==> ?a b. a IN v INTER fixed_field k ig /\
                  b IN v INTER fixed_field k ig /\
                  ~(b = ring_0 k) /\ ring_mul k b y = a`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(sg:B->B) a. sg IN dg /\ a IN v INTER fixed_field k ig
                  ==> sg a IN v INTER fixed_field k ig`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_INTER; IN_FIXED_FIELD] THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`; `p:num`; `sg:B->B`]
      QBAR_DECOMPOSITION_GROUP_STABLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "dgf" (MP_TAC o SPEC `sg:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `(sg:B->B) a IN v` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(inverse (sg:B->B) o f o sg) (a:B) = a` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN(MP_TAC o AP_TERM `sg:B->B`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The setting unfolded: the place facts for the groups of the data, and the *)
(* first consequences of the clauses (J abelian, red a homomorphism, the     *)
(* Galois action by homomorphisms, the fibres of red permuted by the         *)
(* decomposition group).                                                     *)
(* ------------------------------------------------------------------------- *)

let ACL_FIBRE_PLACE0_TAC =
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `p:num`; `v:B->bool`; `m:B->bool`;
    `group_carrier
      (inertia_group(rational_field,k) (h:real->B)
         (subring_generated k v) m)`;
    `group_carrier(decomposition_group(rational_field,k) (h:real->B) m)`;
    `v INTER
     fixed_field (k:B ring)
      (group_carrier
        (inertia_group(rational_field,k) (h:real->B)
           (subring_generated k v) m))`]
   ACL_PLACE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC];;

let ACL_FIBRE_PLACE_TAC =
  ACL_FIBRE_PLACE0_TAC THEN
  ABBREV_TAC
   `ip = group_carrier
          (inertia_group(rational_field,k) (h:real->B)
             (subring_generated k v) m)` THEN
  ABBREV_TAC
   `dp = group_carrier(decomposition_group(rational_field,k) (h:real->B) m)`
  THEN
  ABBREV_TAC `di = v INTER fixed_field (k:B ring) ip`;;

(* The clauses .. ==> P = Q (the coordinates separate; (ph,q) one-to-one)    *)
(* are conditional rewrites with a variable on the left: they are taken out  *)
(* of the assumptions where the simplifier is used.                          *)

let ACL_DROP_VAREQ_TAC =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    let c = snd(strip_forall(concl th)) in
    is_imp c &&
    (let e = snd(dest_imp c) in
     is_eq e && is_var(lhs e) && is_var(rhs e)))));;

let ACL_FIBRE_BASIC = prove
 (`!(k:B ring) (h:real->B) N p v m red (s:num->bool) x La
   (G:W group) (mm:(B->B)->W->W) ph (q:W->L).
     acl_fibre_data k h N p v m red s x La G mm ph q
     ==> abelian_group (jzero k h N) /\
         group_homomorphism
          (jzero k h N,
           jzero_c (quotient_ring (subring_generated k v) m) N) red /\
         (!P. P IN group_carrier(jzero k h N)
              ==> red P IN
                  group_carrier
                   (jzero_c (quotient_ring (subring_generated k v) m) N)) /\
         (!sg P. sg IN group_carrier
                        (decomposition_group(rational_field,k) h m) /\
                 P IN group_carrier(jzero k h N)
                 ==> IMAGE (frag_extend
                       (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) P
                     IN group_carrier(jzero k h N)) /\
         (!sg. sg IN group_carrier
                      (decomposition_group(rational_field,k) h m)
               ==> group_homomorphism (jzero k h N,jzero k h N)
                    (IMAGE (frag_extend
                       (frag_of o IMAGE (laurent_coeffmap (k,k) sg))))) /\
         (!sg ta P.
             sg IN group_carrier
                    (decomposition_group(rational_field,k) h m) /\
             ta IN group_carrier
                    (decomposition_group(rational_field,k) h m) /\
             P IN group_carrier(jzero k h N)
             ==> IMAGE (frag_extend
                   (frag_of o IMAGE (laurent_coeffmap (k,k) (sg o ta)))) P =
                 IMAGE (frag_extend
                   (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                  (IMAGE (frag_extend
                    (frag_of o IMAGE (laurent_coeffmap (k,k) ta))) P)) /\
         (!sg P. sg IN group_carrier
                        (decomposition_group(rational_field,k) h m) /\
                 P IN group_carrier(jzero k h N)
                 ==> IMAGE (frag_extend
                       (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                      (IMAGE (frag_extend
                        (frag_of o IMAGE
                          (laurent_coeffmap (k,k) (inverse sg)))) P) = P) /\
         (!sg P Q.
             sg IN group_carrier
                    (decomposition_group(rational_field,k) h m) /\
             P IN group_carrier(jzero k h N) /\
             Q IN group_carrier(jzero k h N) /\ red P = red Q
             ==> red (IMAGE (frag_extend
                       (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) P) =
                 red (IMAGE (frag_extend
                       (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) Q))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [acl_fibre_data]) THEN
  ACL_DROP_VAREQ_TAC THEN ACL_FIBRE_PLACE_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [jzero_reduction_modl]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  FIRST_ASSUM(LABEL_TAC "rdiv" o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  SUBGOAL_THEN
   `!P. P IN group_carrier(jzero (k:B ring) h N)
        ==> (red P) IN
            group_carrier
             (jzero_c (quotient_ring (subring_generated k v) m) N)`
  (LABEL_TAC "rin") THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (jzero (k:B ring) (h:real->B) N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[jzero] THEN MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`]
      MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
    ASM_SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`] JZERO_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[group_action; CONJUNCT2 GALOIS_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "act1")
    (CONJUNCTS_THEN2 (LABEL_TAC "act2") (LABEL_TAC "act3"))) THEN
  SUBGOAL_THEN
   `!sg. sg IN dp
         ==> group_homomorphism (jzero (k:B ring) (h:real->B) N,jzero k h N)
              (IMAGE (frag_extend
                 (frag_of o IMAGE (laurent_coeffmap (k,k) sg))))`
  (LABEL_TAC "ahom") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GALOIS_GROUP_JZERO_HOMOMORPHISM THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg P. sg IN dp /\ P IN group_carrier(jzero (k:B ring) (h:real->B) N)
           ==> IMAGE (frag_extend
                 (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) P
               IN group_carrier(jzero k h N)`
  (LABEL_TAC "ain") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "act1" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "act3" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(sg:B->B) o inverse sg = I` ASSUME_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(sg:B->B) IN group_carrier(galois_group(rational_field,k) h) /\
      inverse sg IN group_carrier(galois_group(rational_field,k) h)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "act3" (MP_TAC o SPECL [`sg:B->B`; `inverse (sg:B->B)`]) THEN
    REMOVE_THEN "act2" MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `red (group_div (jzero (k:B ring) h N) P Q) =
      group_id (jzero_c (quotient_ring (subring_generated k v) m) N)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN MATCH_MP_TAC GROUP_DIV_REFL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `red (IMAGE (frag_extend
             (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) sg)))
           (group_div (jzero k h N) P Q)) =
      group_id (jzero_c (quotient_ring (subring_generated k v) m) N)`
    MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
    USE_THEN "ahom" (MP_TAC o SPEC `sg:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC GROUP_DIV_EQ_ID THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The common opening of the proofs below: the basic facts, the clauses of   *)
(* the setting (without the three that are unfit as rewrites: the two        *)
(* .. ==> P = Q and the clause on the carry, taken from the folded           *)
(* setting where they are used), the third law of red, the lifts, the place. *)
(* ------------------------------------------------------------------------- *)

let ACL_FIBRE_SETUP_TAC =
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ACL_FIBRE_BASIC) THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [acl_fibre_data] th) in
    MAP_EVERY (fun i -> STRIP_ASSUME_TAC(el i cs))
     [0;1;2;3;4;5;7;8;9;11;12;13;14;15;16;17;19;20;21] THEN
    (let a = REWRITE_RULE[group_action; CONJUNCT2 DECOMPOSITION_GROUP]
               (el 18 cs) in
     LABEL_TAC "mm1" (CONJUNCT1 a) THEN
     LABEL_TAC "mm2" (CONJUNCT1(CONJUNCT2 a)) THEN
     LABEL_TAC "mm3" (CONJUNCT2(CONJUNCT2 a))) THEN
    LABEL_TAC "law3"
     (el 2 (CONJUNCTS(GEN_REWRITE_RULE I [jzero_reduction_modl]
                        (el 6 cs))))) THEN
  TRY(FIRST_X_ASSUM(LABEL_TAC "lift" o
        GEN_REWRITE_RULE I [acl_fibre_lift])) THEN
  ACL_FIBRE_PLACE_TAC;;

(* The point of the kernel of red that belongs to z: ph z minus the lift of  *)
(* its residue class.                                                        *)

let ACL_FIBRE_POINT = prove
 (`!(k:B ring) (h:real->B) N p v m red (s:num->bool) x La
   (G:W group) (mm:(B->B)->W->W) ph (q:W->L) lf.
     acl_fibre_data k h N p v m red s x La G mm ph q /\
     acl_fibre_lift k h N v m red lf
     ==> !z. z IN group_carrier G
             ==> ph z IN group_carrier(jzero k h N) /\
                 lf (red (ph z)) IN group_carrier(jzero k h N) /\
                 red (lf (red (ph z))) = red (ph z) /\
                 group_div (jzero k h N) (ph z) (lf (red (ph z))) IN
                 group_carrier(jzero k h N) /\
                 red (group_div (jzero k h N) (ph z) (lf (red (ph z)))) =
                 group_id
                  (jzero_c (quotient_ring (subring_generated k v) m) N) /\
                 (!sg. sg IN group_carrier
                              (inertia_group(rational_field,k) h
                                 (subring_generated k v) m)
                       ==> IMAGE (frag_extend
                             (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                             (lf (red (ph z))) = lf (red (ph z)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ACL_FIBRE_SETUP_TAC THEN
  X_GEN_TAC `z:W` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ph (z:W) IN group_carrier(jzero (k:B ring) h N) /\
    red (ph z) IN
    group_carrier(jzero_c (quotient_ring (subring_generated k v) m) N)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> r) ==> p /\ r`) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th1 ->
    USE_THEN "lift" (fun lt -> STRIP_ASSUME_TAC(MATCH_MP lt th1))) THEN
  ASM_SIMP_TAC[GROUP_DIV] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  MATCH_MP_TAC GROUP_DIV_REFL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The generators: finitely many functions on G with values in v (the        *)
(* coordinates even in m), semilinear for inertia, separating the points of  *)
(* G, and congruent modulo m on every fibre.                                 *)
(* ------------------------------------------------------------------------- *)

let ACL_GENS_EQV_TAC =
  SUBGOAL_THEN
   `(sg:B->B) IN dp /\ ring_homomorphism (k,k) sg /\
    (mm:(B->B)->W->W) sg z IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  USE_THEN "pt" (MP_TAC o SPEC `z:W`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(ph:W->acl_jt) (mm (sg:B->B) z) =
    IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
          (ph z) /\
    (q:W->L) (mm sg z) = q z /\
    (red:acl_jt->acl_yt) (ph (mm sg z)) = red (ph z)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(p /\ q) /\ (p ==> r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "law3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let ACL_FIBRE_GENS = prove
 (`!(k:B ring) (h:real->B) N p v m red (s:num->bool) x La
   (G:W group) (mm:(B->B)->W->W) ph (q:W->L) lf.
     acl_fibre_data k h N p v m red s x La G mm ph q /\
     acl_fibre_lift k h N v m red lf
     ==> FINITE (acl_fibre_gens k h N G red s x ph q lf) /\
         acl_fibre_gens k h N G red s x ph q lf SUBSET
         ring_carrier(product_ring (group_carrier G) (\z. k)) /\
         (!f z. f IN acl_fibre_gens k h N G red s x ph q lf /\
                z IN group_carrier G
                ==> f z IN v) /\
         (!f sg z.
             f IN acl_fibre_gens k h N G red s x ph q lf /\
             sg IN group_carrier
                    (inertia_group(rational_field,k) h
                       (subring_generated k v) m) /\
             z IN group_carrier G
             ==> f (mm sg z) = sg (f z)) /\
         (!f z z'.
             f IN acl_fibre_gens k h N G red s x ph q lf /\
             z IN group_carrier G /\ z' IN group_carrier G /\
             red (ph z) = red (ph z') /\ q z = q z'
             ==> ring_sub k (f z) (f z') IN m) /\
         (!z z'. z IN group_carrier G /\ z' IN group_carrier G /\
                 (!f. f IN acl_fibre_gens k h N G red s x ph q lf
                      ==> f z = f z')
                 ==> z = z')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ACL_FIBRE_POINT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "pt") THEN ACL_FIBRE_SETUP_TAC THEN
  SUBGOAL_THEN
   `!i z. i IN s /\ z IN group_carrier G
          ==> (x:num->acl_jt->B) i
               (group_div (jzero k h N) (ph (z:W))
                          (lf ((red:acl_jt->acl_yt) (ph z)))) IN m`
  (LABEL_TAC "xm") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "pt" (MP_TAC o SPEC `z:W`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:B. a IN m /\ b IN m ==> ring_sub k a b IN m`
  (LABEL_TAC "msub") THENL
   [MP_TAC(ISPECL [`subring_generated (k:B ring) v`; `m:B->bool`]
      IN_RING_IDEAL_SUB) THEN
    ASM_REWRITE_TAC[ring_sub; CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 (k:B ring) IN m /\ ring_0 k IN v /\ ring_1 k IN v`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated (k:B ring) v`; `m:B->bool`]
        IN_RING_IDEAL_0) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      ASM_SMT_TAC[IN_SUBRING_0];
      ASM_SMT_TAC[IN_SUBRING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a:B. a IN v ==> a IN ring_carrier k` (LABEL_TAC "vk") THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!a:B. a IN m ==> a IN v` (LABEL_TAC "mv") THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[acl_fibre_gens] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNION] THEN
    (CONJ_TAC THEN MATCH_MP_TAC FINITE_IMAGE THEN
     ASM_SIMP_TAC[FINITE_IMAGE]);
    REWRITE_TAC[SUBSET; FORALL_IN_UNION; FORALL_IN_IMAGE; PRODUCT_RING;
                acl_fibre_ind; acl_fibre_coord;
                RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      (COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);
      REPEAT STRIP_TAC THEN ASM_SMT_TAC[]];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_UNION;
                FORALL_IN_IMAGE; acl_fibre_ind; acl_fibre_coord] THEN
    SIMP_TAC[RESTRICTION] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN (COND_CASES_TAC THEN ASM_REWRITE_TAC[]);
      REPEAT STRIP_TAC THEN ASM_SMT_TAC[]];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_UNION;
                FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `z0:W` THEN DISCH_TAC THEN X_GEN_TAC `sg:B->B` THEN
      DISCH_TAC THEN X_GEN_TAC `z:W` THEN DISCH_TAC THEN
      ACL_GENS_EQV_TAC THEN
      ASM_REWRITE_TAC[acl_fibre_ind; RESTRICTION] THEN
      (COND_CASES_TAC THEN
       ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]);
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN X_GEN_TAC `sg:B->B` THEN
      DISCH_TAC THEN X_GEN_TAC `z:W` THEN DISCH_TAC THEN
      ACL_GENS_EQV_TAC THEN
      ASM_REWRITE_TAC[acl_fibre_coord; RESTRICTION] THEN
      SUBGOAL_THEN
       `group_homomorphism (jzero (k:B ring) h N,jzero k h N)
         (IMAGE (frag_extend
            (frag_of o IMAGE (laurent_coeffmap (k,k) (sg:B->B)))))`
      (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`(ph:W->acl_jt) z`;
        `(lf:acl_yt->acl_jt) (red ((ph:W->acl_jt) z))`]) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_UNION;
                FORALL_IN_IMAGE; acl_fibre_ind; acl_fibre_coord] THEN
    REWRITE_TAC[RESTRICTION] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      (COND_CASES_TAC THEN ASM_SIMP_TAC[RING_SUB_REFL; RING_0; RING_1]);
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN X_GEN_TAC `z:W` THEN
      DISCH_TAC THEN X_GEN_TAC `z':W` THEN DISCH_TAC THEN
      REPEAT(DISCH_THEN(K ALL_TAC)) THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "msub" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`z:W`; `z':W`] THEN
    REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "sep1") (LABEL_TAC "sep2")))) THEN
    REMOVE_THEN "sep1" (MP_TAC o SPEC `z:W`) THEN
    ASM_SIMP_TAC[acl_fibre_ind; RESTRICTION] THEN
    COND_CASES_TAC THENL [ALL_TAC; ASM_SMT_TAC[field]] THEN
    DISCH_THEN(K ALL_TAC) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [PAIR_EQ]) THEN
    USE_THEN "pt" (MP_TAC o SPEC `z:W`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "pt" (MP_TAC o SPEC `z':W`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`z:W`; `z':W`] o el 22 o CONJUNCTS o
      GEN_REWRITE_RULE I [acl_fibre_data]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`group_div (jzero (k:B ring) h N) (ph (z:W))
         ((lf:acl_yt->acl_jt) (red (ph z)))`;
      `group_div (jzero (k:B ring) h N) (ph (z':W))
         ((lf:acl_yt->acl_jt) (red (ph (z:W))))`] o el 10 o CONJUNCTS o
      GEN_REWRITE_RULE I [acl_fibre_data]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REMOVE_THEN "sep2" (MP_TAC o SPEC `i:num`) THEN
      ASM_SIMP_TAC[acl_fibre_coord; RESTRICTION];
      ALL_TAC] THEN
    REWRITE_TAC[group_div] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_MUL_RCANCEL o lhand o snd) THEN
    ASM_SIMP_TAC[GROUP_INV]]);;

(* ------------------------------------------------------------------------- *)
(* The rearrangement                                                         *)
(* (x / c3) / ((a / c1) * (b / c2)) = (x / (a * b)) * ((c1 * c2) / c3)       *)
(* in an abelian group.                                                      *)
(* ------------------------------------------------------------------------- *)

(* The simplifier with a deeper search for side conditions (memberships of   *)
(* nested products).                                                         *)

let ACL_DEEP_SIMP_TAC =
  ASM(fun ths ->
    CONV_TAC(GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 9 ths));;

let ABELIAN_GROUP_DIV_DIV_SHUFFLE = prove
 (`!G (x:A) a b c1 c2 c3.
        abelian_group G /\ x IN group_carrier G /\
        a IN group_carrier G /\ b IN group_carrier G /\
        c1 IN group_carrier G /\ c2 IN group_carrier G /\
        c3 IN group_carrier G
        ==> group_div G (group_div G x c3)
              (group_mul G (group_div G a c1) (group_div G b c2)) =
            group_mul G (group_div G x (group_mul G a b))
                        (group_div G (group_mul G c1 c2) c3)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[group_div; GROUP_INV_MUL; GROUP_INV_INV; GROUP_MUL;
               GROUP_INV] THEN
  FIRST_ASSUM(fun th ->
    ACL_DEEP_SIMP_TAC[GROUP_MUL; GROUP_INV;
                      GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC] th]));;

(* ------------------------------------------------------------------------- *)
(* The carry of a product: ph (z w) - lf(..) = (P + Q) + carry, P and Q the  *)
(* points of z and w. It lies in the kernel of red, is fixed by inertia and  *)
(* depends only on the fibres of z and w.                                    *)
(* ------------------------------------------------------------------------- *)

let acl_fibre_carry = new_definition
 `acl_fibre_carry (k:B ring) (h:real->B) N (G:W group) red ph
                  (lf:R->acl_jt) z w =
    group_mul (jzero k h N)
     (group_div (jzero k h N) (ph (group_mul G z w))
                (group_mul (jzero k h N) (ph z) (ph w)))
     (group_div (jzero k h N)
        (group_mul (jzero k h N) (lf (red (ph z))) (lf (red (ph w))))
        (lf (red (ph (group_mul G z w)))))`;;

let GROUP_DIV_MUL_CANCEL = prove
 (`!G (x:A) u.
        x IN group_carrier G /\ u IN group_carrier G
        ==> group_mul G (group_div G x u) u = x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_div] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
               GROUP_MUL_RID]);;

let ACL_FIBRE_CARRY = prove
 (`!(k:B ring) (h:real->B) N p v m red (s:num->bool) x La
   (G:W group) (mm:(B->B)->W->W) ph (q:W->L) lf.
     acl_fibre_data k h N p v m red s x La G mm ph q /\
     acl_fibre_lift k h N v m red lf
     ==> !z w.
           z IN group_carrier G /\ w IN group_carrier G
           ==> group_div (jzero k h N) (ph (group_mul G z w))
                 (lf (red (ph (group_mul G z w)))) =
               group_mul (jzero k h N)
                (group_mul (jzero k h N)
                  (group_div (jzero k h N) (ph z) (lf (red (ph z))))
                  (group_div (jzero k h N) (ph w) (lf (red (ph w)))))
                (acl_fibre_carry k h N G red ph lf z w) /\
               acl_fibre_carry k h N G red ph lf z w IN
               group_carrier(jzero k h N) /\
               red (acl_fibre_carry k h N G red ph lf z w) =
               group_id
                (jzero_c (quotient_ring (subring_generated k v) m) N) /\
               (!sg. sg IN group_carrier
                            (inertia_group(rational_field,k) h
                               (subring_generated k v) m)
                     ==> IMAGE (frag_extend
                           (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                           (acl_fibre_carry k h N G red ph lf z w) =
                         acl_fibre_carry k h N G red ph lf z w) /\
               (!z' w'.
                   z' IN group_carrier G /\ w' IN group_carrier G /\
                   red (ph z) = red (ph z') /\ q z = q z' /\
                   red (ph w) = red (ph w') /\ q w = q w'
                   ==> red (ph (group_mul G z w)) =
                       red (ph (group_mul G z' w')) /\
                       q (group_mul G z w) = q (group_mul G z' w') /\
                       acl_fibre_carry k h N G red ph lf z w =
                       acl_fibre_carry k h N G red ph lf z' w')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ACL_FIBRE_POINT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "pt") THEN ACL_FIBRE_SETUP_TAC THEN
  MAP_EVERY X_GEN_TAC [`z:W`; `w:W`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_mul G (z:W) w IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  USE_THEN "pt" (MP_TAC o SPEC `z:W`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "pt" (MP_TAC o SPEC `w:W`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "pt" (MP_TAC o SPEC `group_mul G (z:W) w`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`jzero (k:B ring) h N`; `(ph:W->acl_jt) (group_mul G z w)`;
    `(ph:W->acl_jt) z`; `(ph:W->acl_jt) w`;
    `(lf:acl_yt->acl_jt) (red ((ph:W->acl_jt) z))`;
    `(lf:acl_yt->acl_jt) (red ((ph:W->acl_jt) w))`;
    `(lf:acl_yt->acl_jt) (red ((ph:W->acl_jt) (group_mul G z w)))`]
   ABELIAN_GROUP_DIV_DIV_SHUFFLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM acl_fibre_carry] THEN DISCH_THEN(LABEL_TAC "shuf") THEN
  SUBGOAL_THEN
   `acl_fibre_carry (k:B ring) h N (G:W group) (red:acl_jt->acl_yt) ph lf
                    z w IN group_carrier(jzero k h N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[acl_fibre_carry] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div (jzero (k:B ring) h N) (ph (group_mul G (z:W) w))
      (lf (red (ph (group_mul G z w)))) =
    group_mul (jzero k h N)
     (group_mul (jzero k h N)
       (group_div (jzero k h N) (ph z) (lf (red (ph z))))
       (group_div (jzero k h N) (ph w) (lf (red (ph w)))))
     (acl_fibre_carry k h N G (red:acl_jt->acl_yt) ph lf z w)`
  (LABEL_TAC "dec") THENL
   [USE_THEN "shuf" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC ABELIAN_GROUP_MUL_DIV_CANCEL THEN ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(red:acl_jt->acl_yt) (acl_fibre_carry (k:B ring) h N (G:W group) red
                             ph lf z w) =
    group_id (jzero_c (quotient_ring (subring_generated k v) m) N)`
  ASSUME_TAC THENL
   [USE_THEN "dec" (MP_TAC o AP_TERM `red:acl_jt->acl_yt`) THEN
    (FIRST_ASSUM(fun th ->
       ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th; GROUP_MUL;
                    GROUP_MUL_LID; GROUP_ID]) THEN
     TRY(DISCH_THEN(ACCEPT_TAC o SYM)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg. sg IN ip
         ==> IMAGE (frag_extend
               (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) sg)))
              (acl_fibre_carry k h N (G:W group) (red:acl_jt->acl_yt)
                               ph lf z w) =
             acl_fibre_carry k h N G red ph lf z w`
  ASSUME_TAC THENL
   [X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(sg:B->B) IN dp` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_homomorphism (jzero (k:B ring) h N,jzero k h N)
       (IMAGE (frag_extend
          (frag_of o IMAGE (laurent_coeffmap (k,k) (sg:B->B)))))`
     (fun th -> ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL th) THEN
                ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_DIV th))
    THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_homomorphism (G,G) ((mm:(B->B)->W->W) sg)`
     (ASSUME_TAC o GSYM o MATCH_MP GROUP_HOMOMORPHISM_MUL)
    THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_div (jzero (k:B ring) h N)
       (IMAGE (frag_extend
          (frag_of o IMAGE (laurent_coeffmap (k,k) (sg:B->B))))
         (ph (group_mul G (z:W) w)))
       (group_mul (jzero k h N)
         (IMAGE (frag_extend
            (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) (ph z))
         (IMAGE (frag_extend
            (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) (ph w))) =
      group_div (jzero k h N) (ph (group_mul G z w))
                (group_mul (jzero k h N) (ph z) (ph w))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL
       [`(mm:(B->B)->W->W) sg z`; `z:W`; `(mm:(B->B)->W->W) sg w`; `w:W`] o
       el 23 o CONJUNCTS o GEN_REWRITE_RULE I [acl_fibre_data]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[acl_fibre_carry] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_DIV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`z':W`; `w':W`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`z:W`; `z':W`; `w:W`; `w':W`] o
    el 23 o CONJUNCTS o GEN_REWRITE_RULE I [acl_fibre_data]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN group_carrier G /\ b IN group_carrier G
          ==> (red:acl_jt->acl_yt) (ph (group_mul G (a:W) b)) =
              group_mul
               (jzero_c (quotient_ring (subring_generated (k:B ring) v) m)
                        N)
               (red (group_div (jzero k h N) (ph (group_mul G a b))
                       (group_mul (jzero k h N) (ph a) (ph b))))
               (group_mul
                 (jzero_c (quotient_ring (subring_generated k v) m) N)
                 (red (ph a)) (red (ph b)))`
  (LABEL_TAC "rk") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      ACL_DEEP_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_MUL th); GROUP_MUL;
                        GROUP_DIV; GROUP_DIV_MUL_CANCEL]);
    ALL_TAC] THEN
  ASM_SIMP_TAC[acl_fibre_carry]);;

(* ------------------------------------------------------------------------- *)
(* The ring on G x G: it holds the constants of the ring of inertia, the     *)
(* pullbacks of the generators and every function with values in the ring   *)
(* of inertia that is constant on the products of two fibres; its elements   *)
(* have their values in v.                                                   *)
(* ------------------------------------------------------------------------- *)

let ACL_FIBRE_PAIRS = prove
 (`!(k:B ring) (h:real->B) N p v m red (s:num->bool) x La
   (G:W group) (mm:(B->B)->W->W) ph (q:W->L) lf.
     acl_fibre_data k h N p v m red s x La G mm ph q /\
     acl_fibre_lift k h N v m red lf
     ==> acl_fibre_ring_sq k h N v m G red s x ph q lf subring_of
         product_ring (group_carrier G CROSS group_carrier G) (\t. k) /\
         (!e. e IN v INTER
                   fixed_field k
                    (group_carrier
                      (inertia_group(rational_field,k) h
                         (subring_generated k v) m))
              ==> RESTRICTION (group_carrier G CROSS group_carrier G)
                    (\t. e) IN
                  acl_fibre_ring_sq k h N v m G red s x ph q lf) /\
         (!f t. f IN acl_fibre_ring_sq k h N v m G red s x ph q lf /\
                t IN group_carrier G CROSS group_carrier G
                ==> f t IN v) /\
         (!f. f IN acl_fibre_gens k h N G red s x ph q lf
              ==> RESTRICTION (group_carrier G CROSS group_carrier G)
                    (\t. f (FST t)) IN
                  acl_fibre_ring_sq k h N v m G red s x ph q lf /\
                  RESTRICTION (group_carrier G CROSS group_carrier G)
                    (\t. f (SND t)) IN
                  acl_fibre_ring_sq k h N v m G red s x ph q lf) /\
         (!c. (!z w. z IN group_carrier G /\ w IN group_carrier G
                     ==> c (red (ph z),q z) (red (ph w),q w) IN
                         v INTER
                         fixed_field k
                          (group_carrier
                            (inertia_group(rational_field,k) h
                               (subring_generated k v) m)))
              ==> RESTRICTION (group_carrier G CROSS group_carrier G)
                    (\t. c (red (ph (FST t)),q (FST t))
                           (red (ph (SND t)),q (SND t))) IN
                  acl_fibre_ring_sq k h N v m G red s x ph q lf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ACL_FIBRE_GENS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "gv" o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  ACL_FIBRE_SETUP_TAC THEN
  SUBGOAL_THEN
   `(!a:B. a IN v ==> a IN ring_carrier k) /\
    (!a:B. a IN di ==> a IN v) /\
    ring_carrier(subring_generated k di) = (di:B->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 (k:B ring) IN m` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated (k:B ring) v`; `m:B->bool`]
      IN_RING_IDEAL_0) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC `XX = group_carrier (G:W group) CROSS group_carrier G` THEN
  ABBREV_TAC
   `gc = acl_fibre_gensc (k:B ring) h N v m (G:W group)
           (red:acl_jt->acl_yt) s x ph (q:W->L) lf` THEN
  ABBREV_TAC
   `LL = acl_fibre_ring_sq (k:B ring) h N v m (G:W group)
           (red:acl_jt->acl_yt) s x ph (q:W->L) lf` THEN
  SUBGOAL_THEN
   `!t:W#W. t IN XX ==> FST t IN group_carrier G /\ SND t IN group_carrier G`
  (LABEL_TAC "xx") THENL
   [EXPAND_TAC "XX" THEN REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g t. g IN gc /\ t IN XX ==> (g:W->B) (FST t) IN v /\ g (SND t) IN v`
  (LABEL_TAC "gcv") THENL
   [EXPAND_TAC "gc" THEN
    REWRITE_TAC[acl_fibre_gensc; IN_UNION; IN_IMAGE] THEN
    ASM_REWRITE_TAC[] THEN
    (REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
     ASM_SMT_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN gc
        ==> RESTRICTION XX (\t:W#W. (g:W->B) (FST t)) IN LL /\
            RESTRICTION XX (\t:W#W. g (SND t)) IN LL`
  (LABEL_TAC "inc") THENL
   [X_GEN_TAC `g:W->B` THEN DISCH_TAC THEN EXPAND_TAC "LL" THEN
    REWRITE_TAC[acl_fibre_ring_sq] THEN ASM_REWRITE_TAC[] THEN
    (CONJ_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN
     (CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_UNION; FORALL_IN_GSPEC; PRODUCT_RING;
                    RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
        ASM_SMT_TAC[];
        REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN ASM_SMT_TAC[]]));
    ALL_TAC] THEN
  SUBGOAL_THEN `(LL:(W#W->B)->bool) subring_of product_ring XX (\t. k)`
  (LABEL_TAC "sub") THENL
   [EXPAND_TAC "LL" THEN REWRITE_TAC[acl_fibre_ring_sq] THEN
    ASM_REWRITE_TAC[SUBRING_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `!e:B. e IN di ==> RESTRICTION XX (\t:W#W. e) IN LL`
  (LABEL_TAC "cst") THENL
   [X_GEN_TAC `e:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION XX (\t:W#W. (e:B)) =
      RESTRICTION XX
       (\t. RESTRICTION (group_carrier G) (\z:W. e) (FST t))`
    SUBST1_TAC THENL
     [REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    USE_THEN "inc" (MP_TAC o SPEC
      `RESTRICTION (group_carrier G) (\z:W. (e:B))`) THEN
    ANTS_TAC THENL
     [EXPAND_TAC "gc" THEN
      REWRITE_TAC[acl_fibre_gensc; IN_UNION; IN_IMAGE] THEN
      ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN EXISTS_TAC `e:B` THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN acl_fibre_gens (k:B ring) h N (G:W group)
               (red:acl_jt->acl_yt) s x ph (q:W->L) lf
        ==> RESTRICTION XX (\t:W#W. (f:W->B) (FST t)) IN LL /\
            RESTRICTION XX (\t:W#W. f (SND t)) IN LL`
  (LABEL_TAC "pb") THENL
   [X_GEN_TAC `f:W->B` THEN DISCH_TAC THEN
    USE_THEN "inc" MATCH_MP_TAC THEN EXPAND_TAC "gc" THEN
    REWRITE_TAC[acl_fibre_gensc; IN_UNION] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:W#W->B`; `t:W#W`] THEN STRIP_TAC THEN
    UNDISCH_TAC `(f:W#W->B) IN LL` THEN EXPAND_TAC "LL" THEN
    REWRITE_TAC[acl_fibre_ring_sq] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      let tm = rand(rand(concl th)) in
      if fst(dest_const(rator(rator tm))) <> "subring_generated"
      then failwith "" else
      MP_TAC(ISPECL
       [`k:B ring`; `v:B->bool`; `m:B->bool`; `XX:W#W->bool`; `{t:W#W}`;
        rand tm] FUNCTION_ALGEBRA_GENERATORS_CONGRUENT)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SING_SUBSET; IN_SING; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                      FORALL_UNWIND_THM2; FORALL_IN_UNION;
                      FORALL_IN_GSPEC] THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      (REPEAT STRIP_TAC THEN
       ASM_SMT_TAC[RING_SUB_REFL]);
      DISCH_THEN(MP_TAC o SPECL [`f:W#W->B`; `t:W#W`; `t:W#W`]) THEN
      ASM_REWRITE_TAC[IN_SING] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `c:acl_yt#L->acl_yt#L->B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `XX:W#W->bool`; `LL:(W#W->B)->bool`;
    `\t:W#W. ((red:acl_jt->acl_yt) (ph (FST t)),(q:W->L) (FST t)),
             (red (ph (SND t)),q (SND t))`;
    `\ab:(acl_yt#L)#(acl_yt#L).
        (c:acl_yt#L->acl_yt#L->B) (FST ab) (SND ab)`]
   PRODUCT_RING_LOCALLY_CONSTANT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "XX" THEN ASM_SIMP_TAC[FINITE_CROSS]; ALL_TAC] THEN
  X_GEN_TAC `t:W#W` THEN DISCH_TAC THEN
  USE_THEN "xx" (MP_TAC o SPEC `t:W#W`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(c:acl_yt#L->acl_yt#L->B)
      ((red:acl_jt->acl_yt) (ph (FST (t:W#W))),(q:W->L) (FST t))
      (red (ph (SND t)),q (SND t)) IN di`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ALL_TAC;
    USE_THEN "cst" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `RESTRICTION XX
     (\u:W#W.
        if ((red:acl_jt->acl_yt) (ph (FST u)),(q:W->L) (FST u)),
           (red (ph (SND u)),q (SND u)) =
           (red (ph (FST (t:W#W))),q (FST t)),(red (ph (SND t)),q (SND t))
        then ring_1 k else ring_0 (k:B ring)) =
    ring_mul (product_ring XX (\t. k))
     (RESTRICTION XX
       (\u. acl_fibre_ind k (G:W group) red ph q
              (red (ph (FST t)),q (FST t)) (FST u)))
     (RESTRICTION XX
       (\u. acl_fibre_ind k G red ph q
              (red (ph (SND t)),q (SND t)) (SND u)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[PRODUCT_RING; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `u:W#W` THEN DISCH_TAC THEN
    USE_THEN "xx" (MP_TAC o SPEC `u:W#W`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION; acl_fibre_ind; PAIR_EQ] THEN
    (MAP_EVERY ASM_CASES_TAC
      [`(red:acl_jt->acl_yt) (ph (FST (u:W#W))) = red (ph (FST (t:W#W)))`;
       `(q:W->L) (FST (u:W#W)) = q (FST (t:W#W))`;
       `(red:acl_jt->acl_yt) (ph (SND (u:W#W))) = red (ph (SND (t:W#W)))`;
       `(q:W->L) (SND (u:W#W)) = q (SND (t:W#W))`] THEN
     ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_MUL_RZERO; RING_0;
                  RING_1]);
    ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "pb" (MP_TAC o SPEC
     `acl_fibre_ind (k:B ring) (G:W group) (red:acl_jt->acl_yt) ph (q:W->L)
        (red (ph (FST (t:W#W))),q (FST t))`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[acl_fibre_gens; IN_UNION] THEN DISJ1_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `FST (t:W#W)` THEN ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    USE_THEN "pb" (MP_TAC o SPEC
     `acl_fibre_ind (k:B ring) (G:W group) (red:acl_jt->acl_yt) ph (q:W->L)
        (red (ph (SND (t:W#W))),q (SND t))`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[acl_fibre_gens; IN_UNION] THEN DISJ1_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `SND (t:W#W)` THEN ASM_REWRITE_TAC[];
      SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A representative of every fibre: the index of a product and the carry     *)
(* can be computed at representatives; the coordinates of the carry lie in   *)
(* the ring of inertia.                                                      *)
(* ------------------------------------------------------------------------- *)

let acl_fibre_rep = new_definition
 `acl_fibre_rep (G:W group) (red:Q->R) (ph:W->Q) (q:W->L) a =
    @z. z IN group_carrier G /\ (red (ph z),q z) = a`;;

let ACL_FIBRE_REP = prove
 (`!(G:W group) (red:Q->R) (ph:W->Q) (q:W->L) z.
        z IN group_carrier G
        ==> acl_fibre_rep G red ph q (red (ph z),q z) IN group_carrier G /\
            red (ph (acl_fibre_rep G red ph q (red (ph z),q z))) =
            red (ph z) /\
            q (acl_fibre_rep G red ph q (red (ph z),q z)) = q z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[acl_fibre_rep] THEN
  MP_TAC(ISPECL
   [`\z':W. z' IN group_carrier G /\
            ((red:Q->R) ((ph:W->Q) z'),(q:W->L) z') = (red (ph z),q z)`;
    `z:W`] SELECT_AX) THEN
  ASM_REWRITE_TAC[PAIR_EQ]);;

let ACL_FIBRE_CARRY_REP = prove
 (`!(k:B ring) (h:real->B) N p v m red (s:num->bool) x La
   (G:W group) (mm:(B->B)->W->W) ph (q:W->L) lf.
     acl_fibre_data k h N p v m red s x La G mm ph q /\
     acl_fibre_lift k h N v m red lf
     ==> !z w.
           z IN group_carrier G /\ w IN group_carrier G
           ==> red (ph (group_mul G
                      (acl_fibre_rep G red ph q (red (ph z),q z))
                      (acl_fibre_rep G red ph q (red (ph w),q w)))) =
               red (ph (group_mul G z w)) /\
               q (group_mul G
                    (acl_fibre_rep G red ph q (red (ph z),q z))
                    (acl_fibre_rep G red ph q (red (ph w),q w))) =
               q (group_mul G z w) /\
               acl_fibre_carry k h N G red ph lf
                 (acl_fibre_rep G red ph q (red (ph z),q z))
                 (acl_fibre_rep G red ph q (red (ph w),q w)) =
               acl_fibre_carry k h N G red ph lf z w`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "car" o MATCH_MP ACL_FIBRE_CARRY) THEN
  MAP_EVERY X_GEN_TAC [`z:W`; `w:W`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:W group`; `red:acl_jt->acl_yt`; `ph:W->acl_jt`;
                 `q:W->L`; `z:W`] ACL_FIBRE_REP) THEN
  MP_TAC(ISPECL [`G:W group`; `red:acl_jt->acl_yt`; `ph:W->acl_jt`;
                 `q:W->L`; `w:W`] ACL_FIBRE_REP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  REMOVE_THEN "car" (MP_TAC o SPECL
   [`acl_fibre_rep (G:W group) (red:acl_jt->acl_yt) (ph:W->acl_jt)
       (q:W->L) (red (ph (z:W)),q z)`;
    `acl_fibre_rep (G:W group) (red:acl_jt->acl_yt) (ph:W->acl_jt)
       (q:W->L) (red (ph (w:W)),q w)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`z:W`; `w:W`] o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[]);;

let ACL_FIBRE_CARRY_COORD = prove
 (`!(k:B ring) (h:real->B) N p v m red (s:num->bool) x La
   (G:W group) (mm:(B->B)->W->W) ph (q:W->L) lf.
     acl_fibre_data k h N p v m red s x La G mm ph q /\
     acl_fibre_lift k h N v m red lf
     ==> !i z w.
           i IN s /\ z IN group_carrier G /\ w IN group_carrier G
           ==> x i (acl_fibre_carry k h N G red ph lf z w) IN
               v INTER
               fixed_field k
                (group_carrier
                  (inertia_group(rational_field,k) h
                     (subring_generated k v) m))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "car" o MATCH_MP ACL_FIBRE_CARRY) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ACL_FIBRE_SETUP_TAC THEN
  REPEAT STRIP_TAC THEN
  REMOVE_THEN "car" (MP_TAC o SPECL [`z:W`; `w:W`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 1 cs; el 2 cs; el 3 cs]) THEN
  SUBGOAL_THEN
   `(x:num->acl_jt->B) i
      (acl_fibre_carry k h N (G:W group) (red:acl_jt->acl_yt) ph lf z w)
    IN m`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "di" THEN REWRITE_TAC[IN_INTER; IN_FIXED_FIELD] THEN
  SUBGOAL_THEN
   `(x:num->acl_jt->B) i
      (acl_fibre_carry k h N (G:W group) (red:acl_jt->acl_yt) ph lf z w)
    IN v`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:num->acl_jt->B) i
     (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
       (acl_fibre_carry k h N (G:W group) (red:acl_jt->acl_yt) ph lf z w)) =
    sg (x i (acl_fibre_carry k h N G red ph lf z w))`
  MP_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `sg:B->B` o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
    is_eq(snd(dest_imp(snd(dest_forall(concl th))))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let ACL_FIBRE_PROD_IND = prove
 (`!(k:B ring) (h:real->B) N p v m red (s:num->bool) x La
   (G:W group) (mm:(B->B)->W->W) ph (q:W->L) lf.
     acl_fibre_data k h N p v m red s x La G mm ph q /\
     acl_fibre_lift k h N v m red lf
     ==> !z0. z0 IN group_carrier G
              ==> ?fa. fa IN acl_fibre_ring_sq k h N v m G red s x ph q lf /\
                      !z w. z IN group_carrier G /\ w IN group_carrier G
                            ==> acl_fibre_ind k G red ph q
                                  (red (ph z0),q z0) (group_mul G z w) =
                                fa (z,w)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "loc" o last o CONJUNCTS o
    MATCH_MP ACL_FIBRE_PAIRS) THEN
  FIRST_ASSUM(LABEL_TAC "crep" o MATCH_MP ACL_FIBRE_CARRY_REP) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ACL_FIBRE_SETUP_TAC THEN
  X_GEN_TAC `z0:W` THEN DISCH_TAC THEN
  REMOVE_THEN "loc" (MP_TAC o SPEC
   `\a b. if ((red:acl_jt->acl_yt)
               (ph (group_mul G
                     (acl_fibre_rep (G:W group) red ph (q:W->L) a)
                     (acl_fibre_rep G red ph q b))),
              q (group_mul G (acl_fibre_rep G red ph q a)
                             (acl_fibre_rep G red ph q b))) =
             (red (ph (z0:W)),q z0)
          then ring_1 (k:B ring) else ring_0 k`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    (COND_CASES_TAC THEN ASM_SMT_TAC[IN_SUBRING_0; IN_SUBRING_1]);
    DISCH_TAC] THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC(rand(rator(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`z:W`; `w:W`] THEN
  STRIP_TAC THEN
  USE_THEN "crep" (MP_TAC o SPECL [`z:W`; `w:W`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_SIMP_TAC[RESTRICTION; IN_CROSS; acl_fibre_ind; GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The product of a coordinate function: modulo every c != 0 of the ring of  *)
(* inertia, z,w |-> x i (ph (z w) - lf(..)) is congruent on G x G to an      *)
(* element of the ring on G x G: ph (z w) - lf(..) = (P + Q) + carry, and    *)
(* the coordinates of a sum are approximated twice                           *)
(* (JZERO_KERNEL_SUM_APPROXIMABLE).                                          *)
(* ------------------------------------------------------------------------- *)

let ACL_FIBRE_PROD_COORD = prove
 (`!(k:B ring) (h:real->B) N p v m red (s:num->bool) x La
   (G:W group) (mm:(B->B)->W->W) ph (q:W->L) lf.
     acl_fibre_data k h N p v m red s x La G mm ph q /\
     acl_fibre_lift k h N v m red lf
     ==> !i c.
           i IN s /\
           c IN v INTER
                fixed_field k
                 (group_carrier
                   (inertia_group(rational_field,k) h
                      (subring_generated k v) m)) /\
           ~(c = ring_0 k)
           ==> ?fa. fa IN acl_fibre_ring_sq k h N v m G red s x ph q lf /\
                   !z w. z IN group_carrier G /\ w IN group_carrier G
                         ==> ?e. e IN v /\
                                 ring_sub k
                                  (acl_fibre_coord k h N G red x ph lf i
                                     (group_mul G z w))
                                  (fa (z,w)) =
                                 ring_mul k c e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(MATCH_MP ACL_FIBRE_PAIRS th) in
    LABEL_TAC "sub" (el 0 cs) THEN LABEL_TAC "cst" (el 1 cs) THEN
    LABEL_TAC "val" (el 2 cs) THEN LABEL_TAC "pb" (el 3 cs) THEN
    LABEL_TAC "loc" (el 4 cs)) THEN
  FIRST_ASSUM(LABEL_TAC "car" o MATCH_MP ACL_FIBRE_CARRY) THEN
  FIRST_ASSUM(LABEL_TAC "crep" o MATCH_MP ACL_FIBRE_CARRY_REP) THEN
  FIRST_ASSUM(LABEL_TAC "ccd" o MATCH_MP ACL_FIBRE_CARRY_COORD) THEN
  FIRST_ASSUM(LABEL_TAC "pt" o MATCH_MP ACL_FIBRE_POINT) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ACL_FIBRE_SETUP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i0:num`; `c:B`] THEN STRIP_TAC THEN
  ABBREV_TAC `XX = group_carrier (G:W group) CROSS group_carrier G` THEN
  ABBREV_TAC
   `LL = acl_fibre_ring_sq (k:B ring) h N v m (G:W group)
           (red:acl_jt->acl_yt) s x ph (q:W->L) lf` THEN
  SUBGOAL_THEN
   `(!a:B. a IN v ==> a IN ring_carrier k) /\
    (!a:B. a IN di ==> a IN v) /\ (!a:B. a IN m ==> a IN v) /\
    ring_0 (k:B ring) IN v`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET; IN_SUBRING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:B) IN v /\ c IN ring_carrier k` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:W#W. t IN XX ==> FST t IN group_carrier G /\ SND t IN group_carrier G`
  (LABEL_TAC "xx") THENL
   [EXPAND_TAC "XX" THEN REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (XX:W#W->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "XX" THEN ASM_SIMP_TAC[FINITE_CROSS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i z. i IN s /\ z IN group_carrier G
          ==> (x:num->acl_jt->B) i
               (group_div (jzero k h N) (ph (z:W))
                          (lf ((red:acl_jt->acl_yt) (ph z)))) IN
              ring_carrier k`
  (LABEL_TAC "xk") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "pt" (MP_TAC o SPEC `z:W`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(x:num->acl_jt->B) i
        (group_div (jzero k h N) (ph (z:W))
                   (lf ((red:acl_jt->acl_yt) (ph z)))) IN m`
    MP_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:W#W. t IN XX
        ==> group_div (jzero (k:B ring) h N) (ph (FST t))
              ((lf:acl_yt->acl_jt) (red (ph (FST t)))) IN
            group_carrier(jzero k h N) /\
            red (group_div (jzero k h N) (ph (FST t))
                   (lf (red (ph (FST t))))) =
            group_id (jzero_c (quotient_ring (subring_generated k v) m) N) /\
            group_div (jzero k h N) (ph (SND t)) (lf (red (ph (SND t)))) IN
            group_carrier(jzero k h N) /\
            red (group_div (jzero k h N) (ph (SND t))
                   (lf (red (ph (SND t))))) =
            group_id (jzero_c (quotient_ring (subring_generated k v) m) N)`
  (LABEL_TAC "h2") THENL
   [X_GEN_TAC `t:W#W` THEN DISCH_TAC THEN
    USE_THEN "xx" (MP_TAC o SPEC `t:W#W`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "pt" (MP_TAC o SPEC `FST (t:W#W)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "pt" (MP_TAC o SPEC `SND (t:W#W)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> ?f. f IN LL /\
                !t:W#W. t IN XX
                    ==> ?z. z IN v /\
                            ring_sub k
                             ((x:num->acl_jt->B) i
                               (group_div (jzero k h N) (ph (FST t))
                                 ((lf:acl_yt->acl_jt) (red (ph (FST t))))))
                             (f t) =
                            ring_mul k c z`
  (LABEL_TAC "h3") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    EXISTS_TAC
     `RESTRICTION XX
       (\t:W#W. acl_fibre_coord (k:B ring) h N (G:W group)
                  (red:acl_jt->acl_yt) x ph lf i (FST t))` THEN
    CONJ_TAC THENL
     [USE_THEN "pb" (MP_TAC o SPEC
       `acl_fibre_coord (k:B ring) h N (G:W group) (red:acl_jt->acl_yt)
          x ph lf i`) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[acl_fibre_gens; IN_UNION] THEN DISJ2_TAC THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
        SIMP_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `t:W#W` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_0 (k:B ring)` THEN
    USE_THEN "xx" (MP_TAC o SPEC `t:W#W`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; acl_fibre_coord; RING_MUL_RZERO] THEN
    MATCH_MP_TAC RING_SUB_REFL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> ?f. f IN LL /\
                !t:W#W. t IN XX
                    ==> ?z. z IN v /\
                            ring_sub k
                             ((x:num->acl_jt->B) i
                               (group_div (jzero k h N) (ph (SND t))
                                 ((lf:acl_yt->acl_jt) (red (ph (SND t))))))
                             (f t) =
                            ring_mul k c z`
  (LABEL_TAC "h4") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    EXISTS_TAC
     `RESTRICTION XX
       (\t:W#W. acl_fibre_coord (k:B ring) h N (G:W group)
                  (red:acl_jt->acl_yt) x ph lf i (SND t))` THEN
    CONJ_TAC THENL
     [USE_THEN "pb" (MP_TAC o SPEC
       `acl_fibre_coord (k:B ring) h N (G:W group) (red:acl_jt->acl_yt)
          x ph lf i`) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[acl_fibre_gens; IN_UNION] THEN DISJ2_TAC THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
        SIMP_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `t:W#W` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_0 (k:B ring)` THEN
    USE_THEN "xx" (MP_TAC o SPEC `t:W#W`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; acl_fibre_coord; RING_MUL_RZERO] THEN
    MATCH_MP_TAC RING_SUB_REFL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `N:num`; `p:num`; `v:B->bool`; `m:B->bool`;
    `red:acl_jt->acl_yt`; `s:num->bool`; `x:num->acl_jt->B`;
    `La:num->(num#num->num)->B`; `XX:W#W->bool`; `LL:(W#W->B)->bool`;
    `c:B`;
    `\t:W#W. group_div (jzero (k:B ring) h N) (ph (FST t))
               ((lf:acl_yt->acl_jt) (red ((ph:W->acl_jt) (FST t))))`;
    `\t:W#W. group_div (jzero (k:B ring) h N) (ph (SND t))
               ((lf:acl_yt->acl_jt) (red ((ph:W->acl_jt) (SND t))))`]
   JZERO_KERNEL_SUM_APPROXIMABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "s1") THEN
  SUBGOAL_THEN
   `!t:W#W. t IN XX
        ==> group_mul (jzero (k:B ring) h N)
             (group_div (jzero k h N) (ph (FST t))
                ((lf:acl_yt->acl_jt) (red (ph (FST t)))))
             (group_div (jzero k h N) (ph (SND t)) (lf (red (ph (SND t)))))
            IN group_carrier(jzero k h N) /\
            red (group_mul (jzero k h N)
                  (group_div (jzero k h N) (ph (FST t))
                     (lf (red (ph (FST t)))))
                  (group_div (jzero k h N) (ph (SND t))
                     (lf (red (ph (SND t)))))) =
            group_id (jzero_c (quotient_ring (subring_generated k v) m) N) /\
            acl_fibre_carry k h N (G:W group) red ph lf (FST t) (SND t) IN
            group_carrier(jzero k h N) /\
            red (acl_fibre_carry k h N G red ph lf (FST t) (SND t)) =
            group_id (jzero_c (quotient_ring (subring_generated k v) m) N)`
  (LABEL_TAC "h5") THENL
   [X_GEN_TAC `t:W#W` THEN DISCH_TAC THEN
    USE_THEN "xx" (MP_TAC o SPEC `t:W#W`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "h2" (MP_TAC o SPEC `t:W#W`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "car" (MP_TAC o SPECL [`FST (t:W#W)`; `SND (t:W#W)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC [el 1 cs; el 2 cs]) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th; GROUP_MUL;
                   GROUP_MUL_LID; GROUP_ID]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> ?f. f IN LL /\
                !t:W#W. t IN XX
                    ==> ?z. z IN v /\
                            ring_sub k
                             ((x:num->acl_jt->B) i
                               (acl_fibre_carry k h N (G:W group)
                                  (red:acl_jt->acl_yt) ph lf
                                  (FST t) (SND t)))
                             (f t) =
                            ring_mul k c z`
  (LABEL_TAC "h7") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC
     `\a b. (x:num->acl_jt->B) i
              (acl_fibre_carry (k:B ring) h N (G:W group)
                 (red:acl_jt->acl_yt) ph lf
                 (acl_fibre_rep G red ph (q:W->L) a)
                 (acl_fibre_rep G red ph q b))`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`z:W`; `w:W`] THEN STRIP_TAC THEN
      USE_THEN "crep" (MP_TAC o SPECL [`z:W`; `w:W`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o last o CONJUNCTS)] THEN
      USE_THEN "ccd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    FIRST_ASSUM(fun th -> EXISTS_TAC(rand(rator(concl th)))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:W#W` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_0 (k:B ring)` THEN
    USE_THEN "xx" (MP_TAC o SPEC `t:W#W`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "crep" (MP_TAC o SPECL [`FST (t:W#W)`; `SND (t:W#W)`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o last o CONJUNCTS)] THEN
    ASM_SIMP_TAC[RESTRICTION; RING_MUL_RZERO] THEN
    MATCH_MP_TAC RING_SUB_REFL THEN
    USE_THEN "ccd" (MP_TAC o SPECL
      [`i:num`; `FST (t:W#W)`; `SND (t:W#W)`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `N:num`; `p:num`; `v:B->bool`; `m:B->bool`;
    `red:acl_jt->acl_yt`; `s:num->bool`; `x:num->acl_jt->B`;
    `La:num->(num#num->num)->B`; `XX:W#W->bool`; `LL:(W#W->B)->bool`;
    `c:B`;
    `\t:W#W. group_mul (jzero (k:B ring) h N)
              (group_div (jzero k h N) (ph (FST t))
                ((lf:acl_yt->acl_jt) (red ((ph:W->acl_jt) (FST t)))))
              (group_div (jzero k h N) (ph (SND t))
                (lf (red (ph (SND t)))))`;
    `\t:W#W. acl_fibre_carry (k:B ring) h N (G:W group)
               (red:acl_jt->acl_yt) ph (lf:acl_yt->acl_jt)
               (FST t) (SND t)`]
   JZERO_KERNEL_SUM_APPROXIMABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `i0:num`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fa:W#W->B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Fapp"))) THEN
  EXISTS_TAC `fa:W#W->B` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`z:W`; `w:W`] THEN STRIP_TAC THEN
  REMOVE_THEN "Fapp" (MP_TAC o SPEC `(z:W),(w:W)`) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "XX" THEN ASM_REWRITE_TAC[IN_CROSS]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  USE_THEN "car" (MP_TAC o SPECL [`z:W`; `w:W`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1)] THEN
  ASM_SIMP_TAC[acl_fibre_coord; RESTRICTION; GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The product of the generators: congruent modulo every c != 0 of the ring  *)
(* of inertia to an element of the ring on G x G, hence to a finite sum of   *)
(* products g1 t z * g2 t w of elements of the generated ring                *)
(* (FUNCTION_ALGEBRA_PAIRS_SEPARATED): the antecedent of the criterion.      *)
(* ------------------------------------------------------------------------- *)

let ACL_FIBRE_PROD_APPROX = prove
 (`!(k:B ring) (h:real->B) N p v m red (s:num->bool) x La
   (G:W group) (mm:(B->B)->W->W) ph (q:W->L) lf.
     acl_fibre_data k h N p v m red s x La G mm ph q /\
     acl_fibre_lift k h N v m red lf
     ==> !f c.
           f IN acl_fibre_gens k h N G red s x ph q lf /\
           c IN v INTER
                fixed_field k
                 (group_carrier
                   (inertia_group(rational_field,k) h
                      (subring_generated k v) m)) /\
           ~(c = ring_0 k)
           ==> ?fa. fa IN acl_fibre_ring_sq k h N v m G red s x ph q lf /\
                   !z w. z IN group_carrier G /\ w IN group_carrier G
                         ==> ?e. e IN v /\
                                 ring_sub k (f (group_mul G z w)) (fa (z,w)) =
                                 ring_mul k c e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "pi" o MATCH_MP ACL_FIBRE_PROD_IND) THEN
  FIRST_ASSUM(LABEL_TAC "pc" o MATCH_MP ACL_FIBRE_PROD_COORD) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ACL_FIBRE_SETUP_TAC THEN
  SUBGOAL_THEN
   `ring_0 (k:B ring) IN v /\ (!a:B. a IN di ==> a IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET; IN_SUBRING_0]; ALL_TAC] THEN
  REWRITE_TAC[acl_fibre_gens; IN_UNION; IN_IMAGE] THEN
  MAP_EVERY X_GEN_TAC [`f:W->B`; `c:B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `a:acl_yt#L` (CONJUNCTS_THEN2 SUBST1_TAC
     (X_CHOOSE_THEN `z0:W` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))))
   (X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))
  THENL
   [USE_THEN "pi" (MP_TAC o SPEC `z0:W`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `fa:W#W->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Feq")) THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`z:W`; `w:W`] THEN
    STRIP_TAC THEN EXISTS_TAC `ring_0 (k:B ring)` THEN
    REMOVE_THEN "Feq" (MP_TAC o SPECL [`z:W`; `w:W`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN MATCH_MP_TAC RING_SUB_REFL THEN
    ASM_SIMP_TAC[acl_fibre_ind; RESTRICTION; GROUP_MUL] THEN
    (COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);
    REMOVE_THEN "pc" (MP_TAC o SPECL [`i:num`; `c:B`]) THEN
    ASM_REWRITE_TAC[]]);;

let ACL_FIBRE_PROD = prove
 (`!(k:B ring) (h:real->B) N p v m red (s:num->bool) x La
   (G:W group) (mm:(B->B)->W->W) ph (q:W->L) lf.
     acl_fibre_data k h N p v m red s x La G mm ph q /\
     acl_fibre_lift k h N v m red lf
     ==> !f c.
           f IN acl_fibre_gens k h N G red s x ph q lf /\
           c IN v INTER
                fixed_field k
                 (group_carrier
                   (inertia_group(rational_field,k) h
                      (subring_generated k v) m)) /\
           ~(c = ring_0 k)
           ==> ?(ix:num->bool) g1 g2.
                 FINITE ix /\
                 (!t. t IN ix
                      ==> g1 t IN
                          acl_fibre_ring k h N v m G red s x ph q lf /\
                          g2 t IN
                          acl_fibre_ring k h N v m G red s x ph q lf) /\
                 !z w. z IN group_carrier G /\ w IN group_carrier G
                       ==> ?e. e IN v /\
                               ring_sub k (f (group_mul G z w))
                                 (ring_sum k ix
                                   (\t. ring_mul k (g1 t z) (g2 t w))) =
                               ring_mul k c e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "pa" o MATCH_MP ACL_FIBRE_PROD_APPROX) THEN
  FIRST_ASSUM(LABEL_TAC "gs" o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP ACL_FIBRE_GENS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ACL_FIBRE_SETUP_TAC THEN
  MAP_EVERY X_GEN_TAC [`f:W->B`; `c:B`] THEN STRIP_TAC THEN
  USE_THEN "pa" (MP_TAC o SPECL [`f:W->B`; `c:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fa:W#W->B`
    (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "Fapp"))) THEN
  REWRITE_TAC[acl_fibre_ring_sq] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `group_carrier (G:W group)`;
    `acl_fibre_gensc (k:B ring) h N v m (G:W group) (red:acl_jt->acl_yt)
       s x ph (q:W->L) lf`;
    `fa:W#W->B`] FUNCTION_ALGEBRA_PAIRS_SEPARATED) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[acl_fibre_gensc; UNION_SUBSET] THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PRODUCT_RING;
                    RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
        ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM acl_fibre_ring] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `g1:num->W->B`
    (X_CHOOSE_THEN `g2:num->W->B`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sep"))))) THEN
  MAP_EVERY EXISTS_TAC
   [`{i:num | i < n}`; `g1:num->W->B`; `g2:num->W->B`] THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`z:W`; `w:W`] THEN STRIP_TAC THEN
  REMOVE_THEN "sep" (MP_TAC o SPECL [`z:W`; `w:W`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])] THEN
  REMOVE_THEN "Fapp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The generated ring is a Hopf order over the ring of inertia, for the      *)
(* inertia group (HOPF_ORDER_GENERATORS_ADIC_MUL), and its elements are      *)
(* congruent modulo m on every fibre (HOPF_ORDER_GENERATORS_CONGRUENT).      *)
(* ------------------------------------------------------------------------- *)

let ACL_FIBRE_HOPF = prove
 (`!(k:B ring) (h:real->B) N p v m red (s:num->bool) x La
   (G:W group) (mm:(B->B)->W->W) ph (q:W->L) lf.
     acl_fibre_data k h N p v m red s x La G mm ph q /\
     acl_fibre_lift k h N v m red lf
     ==> hopf_order
          (subring_generated k
            (v INTER
             fixed_field k
              (group_carrier
                (inertia_group(rational_field,k) h
                   (subring_generated k v) m))),k)
          (\a. a) G mm
          (acl_fibre_ring k h N v m G red s x ph q lf) /\
         (!f z z'.
             f IN acl_fibre_ring k h N v m G red s x ph q lf /\
             z IN group_carrier G /\ z' IN group_carrier G /\
             red (ph z) = red (ph z') /\ q z = q z'
             ==> ring_sub k (f z) (f z') IN m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "prod" o MATCH_MP ACL_FIBRE_PROD) THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(MATCH_MP ACL_FIBRE_GENS th) in
    LABEL_TAC "g1" (el 0 cs) THEN LABEL_TAC "g2" (el 1 cs) THEN
    LABEL_TAC "g3" (el 2 cs) THEN LABEL_TAC "g4" (el 3 cs) THEN
    LABEL_TAC "g5" (el 4 cs)) THEN
  FIRST_ASSUM(LABEL_TAC "g6" o last o CONJUNCTS o
    MATCH_MP ACL_FIBRE_GENS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [acl_fibre_data] th) in
    MAP_EVERY (fun i -> ASSUME_TAC(el i cs)) [0;1;3;5;17;19]) THEN
  ACL_FIBRE_PLACE0_TAC THEN
  REWRITE_TAC[acl_fibre_ring; acl_fibre_gensc] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated (k:B ring)
        (v INTER
         fixed_field k
          (group_carrier
            (inertia_group(rational_field,k) (h:real->B)
               (subring_generated k v) m)))`;
      `k:B ring`; `\a:B. a`; `G:W group`; `mm:(B->B)->W->W`;
      `acl_fibre_gens (k:B ring) h N (G:W group) (red:acl_jt->acl_yt)
         s x ph (q:W->L) lf`]
     (INST_TYPE [`:num`,`:J`] HOPF_ORDER_GENERATORS_ADIC_MUL)) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[RING_MONOMORPHISM_INCLUSION];
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                   CONJUNCT2 SUBRING_GENERATED];
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      USE_THEN "g1" ACCEPT_TAC;
      USE_THEN "g2" ACCEPT_TAC;
      ASM_SMT_TAC[];
      ASM_REWRITE_TAC[];
      USE_THEN "g6" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`f:W->B`; `c:B`] THEN STRIP_TAC THEN
      USE_THEN "prod" (MP_TAC o SPECL [`f:W->B`; `c:B`]) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                      CONJUNCT2 SUBRING_GENERATED];
        ALL_TAC] THEN
      REWRITE_TAC[acl_fibre_ring; acl_fibre_gensc] THEN
      REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "app"))) THEN
      ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`z:W`; `w:W`] THEN
      STRIP_TAC THEN REMOVE_THEN "app" (MP_TAC o SPECL [`z:W`; `w:W`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:B` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:W->B`; `z:W`; `z':W`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated (k:B ring)
      (v INTER
       fixed_field k
        (group_carrier
          (inertia_group(rational_field,k) (h:real->B)
             (subring_generated k v) m)))`;
    `k:B ring`; `\a:B. a`; `G:W group`;
    `acl_fibre_gens (k:B ring) h N (G:W group) (red:acl_jt->acl_yt)
       s x ph (q:W->L) lf`;
    `v:B->bool`; `m:B->bool`;
    `{u:W | u IN group_carrier G /\
            (red:acl_jt->acl_yt) (ph u) = red (ph (z:W)) /\
            (q:W->L) u = q z}`]
   HOPF_ORDER_GENERATORS_CONGRUENT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
      ASM_SMT_TAC[SUBSET];
      SIMP_TAC[SUBSET; IN_ELIM_THM];
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      USE_THEN "g5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPECL [`f:W->B`; `z:W`; `z':W`]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The generated ring on G: a subring that holds the constants of the ring   *)
(* of inertia, the generators, and every function with values in the ring    *)
(* of inertia that is constant on the fibres.                                *)
(* ------------------------------------------------------------------------- *)

let ACL_FIBRE_LOCAL = prove
 (`!(k:B ring) (h:real->B) N p v m red (s:num->bool) x La
   (G:W group) (mm:(B->B)->W->W) ph (q:W->L) lf.
     acl_fibre_data k h N p v m red s x La G mm ph q /\
     acl_fibre_lift k h N v m red lf
     ==> acl_fibre_ring k h N v m G red s x ph q lf subring_of
         product_ring (group_carrier G) (\z. k) /\
         (!e. e IN v INTER
                   fixed_field k
                    (group_carrier
                      (inertia_group(rational_field,k) h
                         (subring_generated k v) m))
              ==> RESTRICTION (group_carrier G) (\z. e) IN
                  acl_fibre_ring k h N v m G red s x ph q lf) /\
         (!f. f IN acl_fibre_gens k h N G red s x ph q lf
              ==> f IN acl_fibre_ring k h N v m G red s x ph q lf) /\
         (!f z. f IN acl_fibre_ring k h N v m G red s x ph q lf /\
                z IN group_carrier G
                ==> f z IN v) /\
         (!c. (!z. z IN group_carrier G
                   ==> c (red (ph z),q z) IN
                       v INTER
                       fixed_field k
                        (group_carrier
                          (inertia_group(rational_field,k) h
                             (subring_generated k v) m)))
              ==> RESTRICTION (group_carrier G) (\z. c (red (ph z),q z)) IN
                  acl_fibre_ring k h N v m G red s x ph q lf)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "g2" o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP ACL_FIBRE_GENS) THEN
  FIRST_ASSUM(LABEL_TAC "g3" o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
    MATCH_MP ACL_FIBRE_GENS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ACL_FIBRE_SETUP_TAC THEN
  SUBGOAL_THEN
   `(!a:B. a IN di ==> a IN ring_carrier k) /\
    (!a:B. a IN di ==> a IN v) /\
    (!a:B. a IN v ==> a IN ring_carrier k) /\
    ring_carrier(subring_generated k di) = (di:B->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 (k:B ring) IN m` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated (k:B ring) v`; `m:B->bool`]
      IN_RING_IDEAL_0) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC
   `gc = acl_fibre_gensc (k:B ring) h N v m (G:W group)
           (red:acl_jt->acl_yt) s x ph (q:W->L) lf` THEN
  ABBREV_TAC
   `Lr = acl_fibre_ring (k:B ring) h N v m (G:W group)
           (red:acl_jt->acl_yt) s x ph (q:W->L) lf` THEN
  SUBGOAL_THEN
   `(gc:(W->B)->bool) SUBSET
    ring_carrier(product_ring (group_carrier G) (\z. k))`
  (LABEL_TAC "gcsub") THENL
   [EXPAND_TAC "gc" THEN REWRITE_TAC[acl_fibre_gensc; UNION_SUBSET] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PRODUCT_RING;
                RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f:W->B. f IN gc ==> f IN Lr` (LABEL_TAC "inc") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "Lr" THEN
    REWRITE_TAC[acl_fibre_ring] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Lr:(W->B)->bool) subring_of product_ring (group_carrier G) (\z. k)`
  (LABEL_TAC "sub") THENL
   [EXPAND_TAC "Lr" THEN
    REWRITE_TAC[acl_fibre_ring; SUBRING_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e:B. e IN di ==> RESTRICTION (group_carrier (G:W group)) (\z. e) IN Lr`
  (LABEL_TAC "cst") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "inc" MATCH_MP_TAC THEN
    EXPAND_TAC "gc" THEN
    REWRITE_TAC[acl_fibre_gensc; IN_UNION; IN_IMAGE] THEN
    ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN EXISTS_TAC `e:B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN acl_fibre_gens (k:B ring) h N (G:W group)
               (red:acl_jt->acl_yt) s x ph (q:W->L) lf
        ==> f IN Lr`
  (LABEL_TAC "gin") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "inc" MATCH_MP_TAC THEN
    EXPAND_TAC "gc" THEN REWRITE_TAC[acl_fibre_gensc; IN_UNION] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g z. g IN gc /\ z IN group_carrier G ==> (g:W->B) z IN v`
  (LABEL_TAC "gcv") THENL
   [EXPAND_TAC "gc" THEN
    REWRITE_TAC[acl_fibre_gensc; IN_UNION; IN_IMAGE] THEN
    ASM_REWRITE_TAC[] THEN
    (REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
     ASM_SMT_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f z. f IN Lr /\ z IN group_carrier G ==> (f:W->B) z IN v`
  (LABEL_TAC "val") THENL
   [MAP_EVERY X_GEN_TAC [`f:W->B`; `z:W`] THEN STRIP_TAC THEN
    UNDISCH_TAC `(f:W->B) IN Lr` THEN EXPAND_TAC "Lr" THEN
    REWRITE_TAC[acl_fibre_ring] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:B ring`; `v:B->bool`; `m:B->bool`; `group_carrier (G:W group)`;
      `{z:W}`; `gc:(W->B)->bool`]
     FUNCTION_ALGEBRA_GENERATORS_CONGRUENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SING_SUBSET; IN_SING; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                      FORALL_UNWIND_THM2] THEN
      (REPEAT STRIP_TAC THEN ASM_SMT_TAC[RING_SUB_REFL]);
      DISCH_THEN(MP_TAC o SPECL [`f:W->B`; `z:W`; `z:W`]) THEN
      ASM_REWRITE_TAC[IN_SING] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:acl_yt#L->B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `group_carrier (G:W group)`; `Lr:(W->B)->bool`;
    `\z:W. (red:acl_jt->acl_yt) (ph z),(q:W->L) z`;
    `c:acl_yt#L->B`] PRODUCT_RING_LOCALLY_CONSTANT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:W` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[GSYM acl_fibre_ind] THEN USE_THEN "gin" MATCH_MP_TAC THEN
    REWRITE_TAC[acl_fibre_gens; IN_UNION] THEN DISJ1_TAC THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `t:W` THEN ASM_REWRITE_TAC[];
    USE_THEN "cst" MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

let GROUP_DIV_MUL_DIV = prove
 (`!G (a:A) c c'.
        a IN group_carrier G /\ c IN group_carrier G /\
        c' IN group_carrier G
        ==> group_mul G (group_div G a c) (group_div G c c') =
            group_div G a c'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_div] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL] THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The decomposition group moves the lifts: for sg in it, sg applied to the  *)
(* point of mm (inverse sg) z is the point of z plus a shift that lies in    *)
(* the kernel of red, is fixed by inertia (inertia is normal) and depends    *)
(* only on the residue class of z.                                           *)
(* ------------------------------------------------------------------------- *)

let acl_fibre_shift = new_definition
 `acl_fibre_shift (k:B ring) (h:real->B) N red (ph:W->acl_jt)
                  (lf:R->acl_jt) sg z =
    group_div (jzero k h N) (lf (red (ph z)))
     (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
       (lf (red (IMAGE (frag_extend
                   (frag_of o IMAGE (laurent_coeffmap (k,k) (inverse sg))))
                 (ph z)))))`;;

let ACL_FIBRE_SHIFT = prove
 (`!(k:B ring) (h:real->B) N p v m red (s:num->bool) x La
   (G:W group) (mm:(B->B)->W->W) ph (q:W->L) lf.
     acl_fibre_data k h N p v m red s x La G mm ph q /\
     acl_fibre_lift k h N v m red lf
     ==> !sg z.
           sg IN group_carrier(decomposition_group(rational_field,k) h m) /\
           z IN group_carrier G
           ==> IMAGE (frag_extend
                 (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                (group_div (jzero k h N) (ph (mm (inverse sg) z))
                   (lf (red (ph (mm (inverse sg) z))))) =
               group_mul (jzero k h N)
                (group_div (jzero k h N) (ph z) (lf (red (ph z))))
                (acl_fibre_shift k h N red ph lf sg z) /\
               acl_fibre_shift k h N red ph lf sg z IN
               group_carrier(jzero k h N) /\
               red (acl_fibre_shift k h N red ph lf sg z) =
               group_id
                (jzero_c (quotient_ring (subring_generated k v) m) N) /\
               (!ta. ta IN group_carrier
                            (inertia_group(rational_field,k) h
                               (subring_generated k v) m)
                     ==> IMAGE (frag_extend
                           (frag_of o IMAGE (laurent_coeffmap (k,k) ta)))
                           (acl_fibre_shift k h N red ph lf sg z) =
                         acl_fibre_shift k h N red ph lf sg z) /\
               (!z'. z' IN group_carrier G /\ red (ph z) = red (ph z')
                     ==> acl_fibre_shift k h N red ph lf sg z =
                         acl_fibre_shift k h N red ph lf sg z')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "pt" o MATCH_MP ACL_FIBRE_POINT) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ACL_FIBRE_SETUP_TAC THEN
  MAP_EVERY X_GEN_TAC [`sg:B->B`; `z:W`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `inverse (sg:B->B) IN dp /\ (!a:B. sg (inverse sg a) = a) /\
    (mm:(B->B)->W->W) (inverse sg) z IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ph:W->acl_jt) (mm (inverse (sg:B->B)) z) =
    IMAGE (frag_extend
      (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) (inverse sg))))
     (ph z)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "pt" (MP_TAC o SPEC `z:W`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "pt" (MP_TAC o SPEC `(mm:(B->B)->W->W) (inverse sg) z`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `!z'. z' IN group_carrier G /\
         (red:acl_jt->acl_yt) (ph (z:W)) = red (ph z')
         ==> acl_fibre_shift (k:B ring) h N red ph lf (sg:B->B) z =
             acl_fibre_shift k h N red ph lf sg z'`
  ASSUME_TAC THENL
   [X_GEN_TAC `z':W` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(red:acl_jt->acl_yt)
        (IMAGE (frag_extend
           (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) (inverse sg))))
          (ph (z:W))) =
      red (IMAGE (frag_extend
             (frag_of o IMAGE (laurent_coeffmap (k,k) (inverse sg))))
            (ph (z':W)))`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[acl_fibre_shift];
    ALL_TAC] THEN
  ABBREV_TAC `c0 = (lf:acl_yt->acl_jt) (red ((ph:W->acl_jt) z))` THEN
  ABBREV_TAC
   `c1 = (lf:acl_yt->acl_jt)
           (red (IMAGE (frag_extend
              (frag_of o IMAGE (laurent_coeffmap (k:B ring,k)
                 (inverse (sg:B->B))))) ((ph:W->acl_jt) z)))` THEN
  SUBGOAL_THEN
   `!a b. a IN group_carrier (jzero (k:B ring) h N) /\
          b IN group_carrier (jzero k h N)
          ==> IMAGE (frag_extend
                (frag_of o IMAGE (laurent_coeffmap (k,k) (sg:B->B))))
               (group_div (jzero k h N) a b) =
              group_div (jzero k h N)
               (IMAGE (frag_extend
                  (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) a)
               (IMAGE (frag_extend
                  (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) b)`
  (LABEL_TAC "hd") THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_DIV THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) sg)))
     (IMAGE (frag_extend
        (frag_of o IMAGE (laurent_coeffmap (k,k) (inverse sg))))
       ((ph:W->acl_jt) z)) = ph z`
  (LABEL_TAC "b5") THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) sg)))
     (c1:acl_jt) IN group_carrier (jzero k h N)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(red:acl_jt->acl_yt)
      (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) sg)))
        (c1:acl_jt)) = red ((ph:W->acl_jt) z)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(red:acl_jt->acl_yt)
       (IMAGE (frag_extend
          (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) sg)))
         (IMAGE (frag_extend
            (frag_of o IMAGE (laurent_coeffmap (k,k) (inverse sg))))
           ((ph:W->acl_jt) z)))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ta. ta IN ip
         ==> IMAGE (frag_extend
               (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) ta)))
              (IMAGE (frag_extend
                 (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) (c1:acl_jt)) =
             IMAGE (frag_extend
               (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) c1`
  (LABEL_TAC "fx") THENL
   [X_GEN_TAC `ta:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(ta:B->B) IN dp /\ inverse sg o ta o sg IN ip /\
      inverse sg o ta o sg IN dp`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (frag_extend
        (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) ta)))
       (IMAGE (frag_extend
          (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) (c1:acl_jt)) =
      IMAGE (frag_extend
        (frag_of o IMAGE (laurent_coeffmap (k,k) (ta o sg)))) c1`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(ta:B->B) o (sg:B->B) = sg o (inverse sg o ta o sg)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (frag_extend
        (frag_of o IMAGE (laurent_coeffmap (k:B ring,k)
           (sg o (inverse sg o ta o sg))))) (c1:acl_jt) =
      IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
       (IMAGE (frag_extend
          (frag_of o IMAGE (laurent_coeffmap (k,k)
             (inverse sg o ta o sg)))) c1)`
    SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[acl_fibre_shift] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_DIV_MUL_DIV];
    ASM_SIMP_TAC[GROUP_DIV];
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th]) THEN
    MATCH_MP_TAC GROUP_DIV_REFL THEN ASM_SIMP_TAC[];
    X_GEN_TAC `ta:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_homomorphism (jzero (k:B ring) h N,jzero k h N)
       (IMAGE (frag_extend
          (frag_of o IMAGE (laurent_coeffmap (k,k) (ta:B->B)))))`
     (ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV)
    THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The coordinates of the shift lie in the ring of inertia; the coordinates  *)
(* of (the point of z) + shift are semilinear for inertia and congruent      *)
(* modulo every c != 0 to elements of the generated ring.                    *)
(* ------------------------------------------------------------------------- *)

let ACL_FIBRE_SHIFT_COORD = prove
 (`!(k:B ring) (h:real->B) N p v m red (s:num->bool) x La
   (G:W group) (mm:(B->B)->W->W) ph (q:W->L) lf.
     acl_fibre_data k h N p v m red s x La G mm ph q /\
     acl_fibre_lift k h N v m red lf
     ==> !rho i z.
           rho IN group_carrier(decomposition_group(rational_field,k) h m) /\
           i IN s /\ z IN group_carrier G
           ==> x i (acl_fibre_shift k h N red ph lf rho z) IN
               v INTER
               fixed_field k
                (group_carrier
                  (inertia_group(rational_field,k) h
                     (subring_generated k v) m))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "sh" o MATCH_MP ACL_FIBRE_SHIFT) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ACL_FIBRE_SETUP_TAC THEN REPEAT STRIP_TAC THEN
  REMOVE_THEN "sh" (MP_TAC o SPECL [`rho:B->B`; `z:W`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 1 cs; el 2 cs; el 3 cs]) THEN
  SUBGOAL_THEN
   `(x:num->acl_jt->B) i
      (acl_fibre_shift k h N (red:acl_jt->acl_yt) (ph:W->acl_jt) lf rho z)
    IN m`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "di" THEN REWRITE_TAC[IN_INTER; IN_FIXED_FIELD] THEN
  SUBGOAL_THEN
   `(x:num->acl_jt->B) i
      (acl_fibre_shift k h N (red:acl_jt->acl_yt) (ph:W->acl_jt) lf rho z)
    IN v`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:num->acl_jt->B) i
     (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
       (acl_fibre_shift k h N (red:acl_jt->acl_yt) (ph:W->acl_jt) lf
          rho z)) =
    sg (x i (acl_fibre_shift k h N red ph lf rho z))`
  MP_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `sg:B->B` o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
    is_eq(snd(dest_imp(snd(dest_forall(concl th))))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let ACL_FIBRE_SHIFT_APPROX = prove
 (`!(k:B ring) (h:real->B) N p v m red (s:num->bool) x La
   (G:W group) (mm:(B->B)->W->W) ph (q:W->L) lf.
     acl_fibre_data k h N p v m red s x La G mm ph q /\
     acl_fibre_lift k h N v m red lf
     ==> !rho c.
           rho IN group_carrier(decomposition_group(rational_field,k) h m) /\
           c IN v INTER
                fixed_field k
                 (group_carrier
                   (inertia_group(rational_field,k) h
                      (subring_generated k v) m)) /\
           ~(c = ring_0 k)
           ==> !i. i IN s
                   ==> ?f. f IN acl_fibre_ring k h N v m G red s x ph q lf /\
                           !z. z IN group_carrier G
                               ==> ?e. e IN v /\
                                       ring_sub k
                                        (x i (group_mul (jzero k h N)
                                           (group_div (jzero k h N) (ph z)
                                              (lf (red (ph z))))
                                           (acl_fibre_shift k h N red ph lf
                                              rho z)))
                                        (f z) =
                                       ring_mul k c e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(MATCH_MP ACL_FIBRE_LOCAL th) in
    LABEL_TAC "sub" (el 0 cs) THEN LABEL_TAC "cst" (el 1 cs) THEN
    LABEL_TAC "gin" (el 2 cs) THEN LABEL_TAC "val" (el 3 cs) THEN
    LABEL_TAC "loc" (el 4 cs)) THEN
  FIRST_ASSUM(LABEL_TAC "sh" o MATCH_MP ACL_FIBRE_SHIFT) THEN
  FIRST_ASSUM(LABEL_TAC "shc" o MATCH_MP ACL_FIBRE_SHIFT_COORD) THEN
  FIRST_ASSUM(LABEL_TAC "pt" o MATCH_MP ACL_FIBRE_POINT) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ACL_FIBRE_SETUP_TAC THEN
  MAP_EVERY X_GEN_TAC [`rho:B->B`; `c:B`] THEN STRIP_TAC THEN
  ABBREV_TAC
   `Lr = acl_fibre_ring (k:B ring) h N v m (G:W group)
           (red:acl_jt->acl_yt) s x ph (q:W->L) lf` THEN
  SUBGOAL_THEN
   `(!a:B. a IN v ==> a IN ring_carrier k) /\
    (!a:B. a IN di ==> a IN v) /\ (!a:B. a IN m ==> a IN v) /\
    ring_0 (k:B ring) IN v`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET; IN_SUBRING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:B) IN v /\ c IN ring_carrier k` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:W. t IN group_carrier G
        ==> group_div (jzero (k:B ring) h N) (ph t)
              ((lf:acl_yt->acl_jt) (red (ph t))) IN
            group_carrier(jzero k h N) /\
            red (group_div (jzero k h N) (ph t) (lf (red (ph t)))) =
            group_id (jzero_c (quotient_ring (subring_generated k v) m) N) /\
            acl_fibre_shift k h N red ph lf (rho:B->B) t IN
            group_carrier(jzero k h N) /\
            red (acl_fibre_shift k h N red ph lf rho t) =
            group_id (jzero_c (quotient_ring (subring_generated k v) m) N)`
  (LABEL_TAC "h2") THENL
   [X_GEN_TAC `t:W` THEN DISCH_TAC THEN
    USE_THEN "pt" (MP_TAC o SPEC `t:W`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "sh" (MP_TAC o SPECL [`rho:B->B`; `t:W`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> ?f. f IN Lr /\
                !t:W. t IN group_carrier G
                    ==> ?z. z IN v /\
                            ring_sub k
                             ((x:num->acl_jt->B) i
                               (group_div (jzero k h N) (ph t)
                                 ((lf:acl_yt->acl_jt) (red (ph t)))))
                             (f t) =
                            ring_mul k c z`
  (LABEL_TAC "h3") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    EXISTS_TAC
     `acl_fibre_coord (k:B ring) h N (G:W group) (red:acl_jt->acl_yt)
        x ph lf i` THEN
    CONJ_TAC THENL
     [USE_THEN "gin" MATCH_MP_TAC THEN
      REWRITE_TAC[acl_fibre_gens; IN_UNION] THEN DISJ2_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `t:W` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_0 (k:B ring)` THEN
    USE_THEN "h2" (MP_TAC o SPEC `t:W`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; acl_fibre_coord; RING_MUL_RZERO] THEN
    MATCH_MP_TAC RING_SUB_REFL THEN
    SUBGOAL_THEN
     `(x:num->acl_jt->B) i
        (group_div (jzero k h N) (ph (t:W))
           ((lf:acl_yt->acl_jt) (red (ph t)))) IN m`
    MP_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> ?f. f IN Lr /\
                !t:W. t IN group_carrier G
                    ==> ?z. z IN v /\
                            ring_sub k
                             ((x:num->acl_jt->B) i
                               (acl_fibre_shift k h N
                                  (red:acl_jt->acl_yt) ph lf (rho:B->B) t))
                             (f t) =
                            ring_mul k c z`
  (LABEL_TAC "h4") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC
     `\a. (x:num->acl_jt->B) i
            (acl_fibre_shift (k:B ring) h N (red:acl_jt->acl_yt) ph lf
               (rho:B->B) (acl_fibre_rep (G:W group) red ph (q:W->L) a))`)
    THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!z. z IN group_carrier G
          ==> acl_fibre_shift (k:B ring) h N (red:acl_jt->acl_yt) ph lf
                (rho:B->B)
                (acl_fibre_rep (G:W group) red ph (q:W->L)
                   (red (ph z),q z)) =
              acl_fibre_shift k h N red ph lf rho z`
    (LABEL_TAC "srep") THENL
     [X_GEN_TAC `z:W` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:W group`; `red:acl_jt->acl_yt`; `ph:W->acl_jt`;
                     `q:W->L`; `z:W`] ACL_FIBRE_REP) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "sh" (MP_TAC o SPECL [`rho:B->B`; `z:W`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[];
        DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS)] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `z:W` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      USE_THEN "shc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    FIRST_ASSUM(fun th -> EXISTS_TAC(rand(rator(concl th)))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:W` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_0 (k:B ring)` THEN
    ASM_SIMP_TAC[RESTRICTION; RING_MUL_RZERO] THEN
    MATCH_MP_TAC RING_SUB_REFL THEN
    USE_THEN "shc" (MP_TAC o SPECL [`rho:B->B`; `i:num`; `t:W`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `N:num`; `p:num`; `v:B->bool`; `m:B->bool`;
    `red:acl_jt->acl_yt`; `s:num->bool`; `x:num->acl_jt->B`;
    `La:num->(num#num->num)->B`; `group_carrier (G:W group)`;
    `Lr:(W->B)->bool`; `c:B`;
    `\t:W. group_div (jzero (k:B ring) h N) (ph t)
             ((lf:acl_yt->acl_jt) (red ((ph:W->acl_jt) t)))`;
    `\t:W. acl_fibre_shift (k:B ring) h N (red:acl_jt->acl_yt)
             (ph:W->acl_jt) (lf:acl_yt->acl_jt) (rho:B->B) t`]
   JZERO_KERNEL_SUM_APPROXIMABLE) THEN
  ASM_REWRITE_TAC[]);;

(* Semilinearity for inertia.                                                *)

let ACL_FIBRE_SHIFT_EQV = prove
 (`!(k:B ring) (h:real->B) N p v m red (s:num->bool) x La
   (G:W group) (mm:(B->B)->W->W) ph (q:W->L) lf.
     acl_fibre_data k h N p v m red s x La G mm ph q /\
     acl_fibre_lift k h N v m red lf
     ==> !rho sg i z.
           rho IN group_carrier(decomposition_group(rational_field,k) h m) /\
           sg IN group_carrier
                  (inertia_group(rational_field,k) h
                     (subring_generated k v) m) /\
           i IN s /\ z IN group_carrier G
           ==> x i (group_mul (jzero k h N)
                     (group_div (jzero k h N) (ph (mm sg z))
                        (lf (red (ph (mm sg z)))))
                     (acl_fibre_shift k h N red ph lf rho (mm sg z))) =
               sg (x i (group_mul (jzero k h N)
                          (group_div (jzero k h N) (ph z) (lf (red (ph z))))
                          (acl_fibre_shift k h N red ph lf rho z)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "sh" o MATCH_MP ACL_FIBRE_SHIFT) THEN
  FIRST_ASSUM(LABEL_TAC "pt" o MATCH_MP ACL_FIBRE_POINT) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ACL_FIBRE_SETUP_TAC THEN
  MAP_EVERY X_GEN_TAC [`rho:B->B`; `sg:B->B`; `i:num`; `z:W`] THEN
  STRIP_TAC THEN ACL_GENS_EQV_TAC THEN
  REMOVE_THEN "sh" (MP_TAC o SPECL [`rho:B->B`; `z:W`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 1 cs; el 2 cs; el 3 cs] THEN
    MP_TAC(SPEC `(mm:(B->B)->W->W) sg z` (el 4 cs))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!a b. a IN group_carrier (jzero (k:B ring) h N) /\
          b IN group_carrier (jzero k h N)
          ==> IMAGE (frag_extend
                (frag_of o IMAGE (laurent_coeffmap (k,k) (sg:B->B))))
               (group_div (jzero k h N) a b) =
              group_div (jzero k h N)
               (IMAGE (frag_extend
                  (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) a)
               (IMAGE (frag_extend
                  (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) b)`
  (LABEL_TAC "hd") THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_DIV THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN group_carrier (jzero (k:B ring) h N) /\
          b IN group_carrier (jzero k h N)
          ==> IMAGE (frag_extend
                (frag_of o IMAGE (laurent_coeffmap (k,k) (sg:B->B))))
               (group_mul (jzero k h N) a b) =
              group_mul (jzero k h N)
               (IMAGE (frag_extend
                  (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) a)
               (IMAGE (frag_extend
                  (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) b)`
  (LABEL_TAC "hm") THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MUL THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (jzero (k:B ring) h N)
     (group_div (jzero k h N)
       (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
          ((ph:W->acl_jt) z))
       ((lf:acl_yt->acl_jt) (red (ph z))))
     (acl_fibre_shift k h N red ph lf (rho:B->B) z) =
    IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
     (group_mul (jzero k h N)
       (group_div (jzero k h N) (ph z) (lf (red (ph z))))
       (acl_fibre_shift k h N red ph lf rho z))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th; GROUP_MUL_LID;
                 GROUP_ID]));;

(* ------------------------------------------------------------------------- *)
(* The decomposition group keeps the generated ring: the twist               *)
(* sg * f = (z |-> sg (f (mm (inverse sg) z))) of an indicator is constant   *)
(* on the fibres; the twist of a coordinate function is a coordinate of      *)
(* (the point of z) + shift, semilinear for inertia and congruent to the     *)
(* ring modulo every c != 0 (FUNCTION_ORDER_CLOSED); the twist is a ring     *)
(* homomorphism (FUNCTION_TWIST_SUBRING_GENERATED).                          *)
(* ------------------------------------------------------------------------- *)

let ACL_FIBRE_TWIST_IND = prove
 (`!(k:B ring) (h:real->B) N p v m red (s:num->bool) x La
   (G:W group) (mm:(B->B)->W->W) ph (q:W->L) lf.
     acl_fibre_data k h N p v m red s x La G mm ph q /\
     acl_fibre_lift k h N v m red lf
     ==> !rho z0.
           rho IN group_carrier(decomposition_group(rational_field,k) h m) /\
           z0 IN group_carrier G
           ==> RESTRICTION (group_carrier G)
                (\z. rho (acl_fibre_ind k G red ph q (red (ph z0),q z0)
                            (mm (inverse rho) z))) IN
               acl_fibre_ring k h N v m G red s x ph q lf`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "loc" o last o CONJUNCTS o
    MATCH_MP ACL_FIBRE_LOCAL) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ACL_FIBRE_SETUP_TAC THEN
  MAP_EVERY X_GEN_TAC [`rho:B->B`; `z0:W`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `inverse (rho:B->B) IN dp /\ ring_homomorphism (k,k) rho`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier G)
     (\z:W. (rho:B->B)
            (acl_fibre_ind (k:B ring) G (red:acl_jt->acl_yt) ph (q:W->L)
               (red (ph z0),q z0) (mm (inverse rho) z))) =
    RESTRICTION (group_carrier G)
     (\z. if (red (ph (mm (inverse rho)
                        (acl_fibre_rep G red ph q (red (ph z),q z)))),
              q (mm (inverse rho)
                    (acl_fibre_rep G red ph q (red (ph z),q z)))) =
             (red (ph z0),q z0)
          then ring_1 k else ring_0 k)`
  SUBST1_TAC THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `z:W` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`G:W group`; `red:acl_jt->acl_yt`; `ph:W->acl_jt`;
                   `q:W->L`; `z:W`] ACL_FIBRE_REP) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `r = acl_fibre_rep (G:W group) (red:acl_jt->acl_yt) (ph:W->acl_jt)
            (q:W->L) (red (ph (z:W)),q z)` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(mm:(B->B)->W->W) (inverse rho) z IN group_carrier G /\
      mm (inverse rho) r IN group_carrier G /\
      (ph:W->acl_jt) (mm (inverse rho) z) =
      IMAGE (frag_extend
        (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) (inverse rho))))
       (ph z) /\
      (q:W->L) (mm (inverse rho) z) = q z /\
      ph (mm (inverse rho) r) =
      IMAGE (frag_extend
        (frag_of o IMAGE (laurent_coeffmap (k,k) (inverse rho)))) (ph r) /\
      q (mm (inverse rho) r) = q r`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(red:acl_jt->acl_yt)
       (IMAGE (frag_extend
          (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) (inverse rho))))
         ((ph:W->acl_jt) r)) =
      red (IMAGE (frag_extend
             (frag_of o IMAGE (laurent_coeffmap (k,k) (inverse rho))))
            (ph (z:W)))`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[acl_fibre_ind; RESTRICTION] THEN
    (COND_CASES_TAC THEN
     ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]);
    ALL_TAC] THEN
  USE_THEN "loc" (MP_TAC o SPEC
   `\a. if ((red:acl_jt->acl_yt)
             (ph (mm (inverse (rho:B->B))
                     (acl_fibre_rep (G:W group) red ph (q:W->L) a))),
            q (mm (inverse rho) (acl_fibre_rep G red ph q a))) =
           (red (ph (z0:W)),q z0)
        then ring_1 (k:B ring) else ring_0 k`) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
  (COND_CASES_TAC THEN ASM_SMT_TAC[IN_SUBRING_0; IN_SUBRING_1]));;

let ACL_FIBRE_TWIST_COORD = prove
 (`!(k:B ring) (h:real->B) N p v m red (s:num->bool) x La
   (G:W group) (mm:(B->B)->W->W) ph (q:W->L) lf.
     acl_fibre_data k h N p v m red s x La G mm ph q /\
     acl_fibre_lift k h N v m red lf
     ==> !rho i.
           rho IN group_carrier(decomposition_group(rational_field,k) h m) /\
           i IN s
           ==> RESTRICTION (group_carrier G)
                (\z. rho (acl_fibre_coord k h N G red x ph lf i
                            (mm (inverse rho) z))) IN
               acl_fibre_ring k h N v m G red s x ph q lf`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "hopf" o CONJUNCT1 o MATCH_MP ACL_FIBRE_HOPF) THEN
  FIRST_ASSUM(LABEL_TAC "sh" o MATCH_MP ACL_FIBRE_SHIFT) THEN
  FIRST_ASSUM(LABEL_TAC "sap" o MATCH_MP ACL_FIBRE_SHIFT_APPROX) THEN
  FIRST_ASSUM(LABEL_TAC "seq" o MATCH_MP ACL_FIBRE_SHIFT_EQV) THEN
  FIRST_ASSUM(LABEL_TAC "pt" o MATCH_MP ACL_FIBRE_POINT) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ACL_FIBRE_SETUP_TAC THEN
  MAP_EVERY X_GEN_TAC [`rho:B->B`; `i:num`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`rho:B->B`; `i:num`] o check (fun th ->
    is_exists(snd(dest_imp(snd(strip_forall(concl th))))))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "a5b"))) THEN
  SUBGOAL_THEN
   `inverse (rho:B->B) IN dp /\
    (!a:B. a IN ring_carrier k ==> rho a IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism (k,k) (rho:B->B)` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `Lr = acl_fibre_ring (k:B ring) h N v m (G:W group)
           (red:acl_jt->acl_yt) s x ph (q:W->L) lf` THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier G
        ==> (mm:(B->B)->W->W) (inverse rho) z IN group_carrier G /\
            IMAGE (frag_extend
              (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) rho)))
             (group_div (jzero k h N) (ph (mm (inverse rho) z))
                ((lf:acl_yt->acl_jt) (red (ph (mm (inverse rho) z))))) =
            group_mul (jzero k h N)
             (group_div (jzero k h N) (ph z) (lf (red (ph z))))
             (acl_fibre_shift k h N red ph lf rho z) /\
            (x:num->acl_jt->B) j
             (group_mul (jzero k h N)
               (group_div (jzero k h N) (ph z) (lf (red (ph z))))
               (acl_fibre_shift k h N red ph lf rho z)) =
            rho (x i (group_div (jzero k h N) (ph (mm (inverse rho) z))
                        (lf (red (ph (mm (inverse rho) z))))))`
  (LABEL_TAC "tw") THENL
   [X_GEN_TAC `z:W` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(mm:(B->B)->W->W) (inverse rho) z IN group_carrier G`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "pt" (MP_TAC o SPEC `(mm:(B->B)->W->W) (inverse rho) z`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "sh" (MP_TAC o SPECL [`rho:B->B`; `z:W`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t ->
        is_const t && fst(dest_const t) = "acl_fibre_shift"))
        (rhs(concl th)))) THEN
    USE_THEN "a5b" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier G)
     (\z:W. (rho:B->B)
            (acl_fibre_coord (k:B ring) h N G (red:acl_jt->acl_yt) x ph lf i
               (mm (inverse rho) z))) =
    RESTRICTION (group_carrier G)
     (\z. x j (group_mul (jzero k h N)
                (group_div (jzero k h N) (ph z) (lf (red (ph z))))
                (acl_fibre_shift k h N red ph lf rho z)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `z:W` THEN
    DISCH_TAC THEN USE_THEN "tw" (MP_TAC o SPEC `z:W`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[acl_fibre_coord; RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated (k:B ring) di`; `k:B ring`; `\a:B. a`;
    `mm:(B->B)->W->W`; `group_carrier (G:W group)`; `Lr:(W->B)->bool`;
    `\z:W. (x:num->acl_jt->B) j
            (group_mul (jzero k h N)
              (group_div (jzero k h N) (ph z)
                 ((lf:acl_yt->acl_jt) (red ((ph:W->acl_jt) z))))
              (acl_fibre_shift k h N red ph lf (rho:B->B) z))`]
   FUNCTION_ORDER_CLOSED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[RING_MONOMORPHISM_INCLUSION];
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED];
    FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `ta:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(ta:B->B) IN dp /\ inverse ta IN dp /\ (!a:B. ta (inverse ta a) = a)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(ta:B->B) o inverse ta = I` ASSUME_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `z:W` THEN DISCH_TAC THEN
      EXISTS_TAC `(mm:(B->B)->W->W) (inverse ta) z` THEN
      REMOVE_THEN "mm3" (fun th -> ASM_SIMP_TAC[GSYM th])];
    USE_THEN "hopf" (fun th ->
      ACCEPT_TAC(el 0 (CONJUNCTS(REWRITE_RULE[hopf_order] th))));
    USE_THEN "hopf" (fun th ->
      ACCEPT_TAC(el 1 (CONJUNCTS(REWRITE_RULE[hopf_order] th))));
    USE_THEN "hopf" (fun th ->
      ACCEPT_TAC(el 2 (CONJUNCTS(REWRITE_RULE[hopf_order] th))));
    USE_THEN "hopf" (fun th ->
      ACCEPT_TAC(el 3 (CONJUNCTS(REWRITE_RULE[hopf_order] th))));
    USE_THEN "hopf" (fun th ->
      ACCEPT_TAC(el 6 (CONJUNCTS(REWRITE_RULE[hopf_order] th))));
    X_GEN_TAC `z:W` THEN DISCH_TAC THEN
    USE_THEN "tw" (MP_TAC o SPEC `z:W`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "pt" (MP_TAC o SPEC `(mm:(B->B)->W->W) (inverse rho) z`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(x:num->acl_jt->B) i
       (group_div (jzero k h N) (ph ((mm:(B->B)->W->W) (inverse rho) z))
          ((lf:acl_yt->acl_jt) (red (ph (mm (inverse rho) z))))) IN m`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[SUBSET; SUBRING_OF_IMP_SUBSET];
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "seq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `c:B` THEN STRIP_TAC THEN
    USE_THEN "sap" (MP_TAC o SPECL [`rho:B->B`; `c:B`]) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                    CONJUNCT2 SUBRING_GENERATED];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `hh:W->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "app")) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:W` THEN DISCH_TAC THEN
    REMOVE_THEN "app" (MP_TAC o SPEC `z:W`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:B` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[]]);;

let ACL_FIBRE_DSTABLE = prove
 (`!(k:B ring) (h:real->B) N p v m red (s:num->bool) x La
   (G:W group) (mm:(B->B)->W->W) ph (q:W->L) lf.
     acl_fibre_data k h N p v m red s x La G mm ph q /\
     acl_fibre_lift k h N v m red lf
     ==> !sg f.
           sg IN group_carrier(decomposition_group(rational_field,k) h m) /\
           f IN acl_fibre_ring k h N v m G red s x ph q lf
           ==> RESTRICTION (group_carrier G)
                (\z. sg (f (mm (inverse sg) z))) IN
               acl_fibre_ring k h N v m G red s x ph q lf`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "ti" o MATCH_MP ACL_FIBRE_TWIST_IND) THEN
  FIRST_ASSUM(LABEL_TAC "tc" o MATCH_MP ACL_FIBRE_TWIST_COORD) THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(MATCH_MP ACL_FIBRE_LOCAL th) in
    LABEL_TAC "sub" (el 0 cs) THEN LABEL_TAC "cst" (el 1 cs)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ACL_FIBRE_SETUP_TAC THEN
  X_GEN_TAC `rho:B->B` THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `inverse (rho:B->B) IN dp /\ ring_homomorphism (k,k) rho /\
    (!a:B. a IN di ==> rho a IN di) /\
    ring_carrier(subring_generated k di) = (di:B->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `group_carrier (G:W group)`; `rho:B->B`;
    `(mm:(B->B)->W->W) (inverse rho)`;
    `acl_fibre_gensc (k:B ring) h N v m (G:W group) (red:acl_jt->acl_yt)
       s x ph (q:W->L) lf`;
    `acl_fibre_ring (k:B ring) h N v m (G:W group) (red:acl_jt->acl_yt)
       s x ph (q:W->L) lf`]
   FUNCTION_TWIST_SUBRING_GENERATED) THEN
  REWRITE_TAC[GSYM acl_fibre_ring] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN
  ASM_REWRITE_TAC[acl_fibre_gensc; acl_fibre_gens; IN_UNION; IN_IMAGE] THEN
  X_GEN_TAC `f:W->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC) THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (DISJ_CASES_THEN2
     (X_CHOOSE_THEN `a:acl_yt#L` (CONJUNCTS_THEN2 SUBST1_TAC
       (X_CHOOSE_THEN `z0:W` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))))
     (X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))
   (X_CHOOSE_THEN `e:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))
  THENL
   [USE_THEN "ti" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "tc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `RESTRICTION (group_carrier G)
       (\t:W. (rho:B->B)
              (RESTRICTION (group_carrier G) (\z:W. (e:B))
                 (mm (inverse rho) t))) =
      RESTRICTION (group_carrier G) (\t. rho e)`
    SUBST1_TAC THENL
     [REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[RESTRICTION];
      USE_THEN "cst" MATCH_MP_TAC THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The theorem: the lifts are chosen, the generated ring is the order.       *)
(* ------------------------------------------------------------------------- *)

let ACL_FIBRE_ORDER = prove
 (`!(k:B ring) (h:real->B) N p v m red (s:num->bool) x La
   (G:W group) (mm:(B->B)->W->W) ph (q:W->L).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(N = 0) /\ prime p /\ ~(p divides N) /\
     valuation_lies_over k (v,m) p /\
      (jzero_reduction_modl k h N p (v,m) red) /\
      (!sg P.
          sg IN group_carrier(decomposition_group(rational_field,k) h m) /\
          P IN group_carrier(jzero k h N) /\
          red P =
          group_id(jzero_c (quotient_ring (subring_generated k v) m) N)
          ==> red (IMAGE (frag_extend
                    (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) P) =
              group_id(jzero_c (quotient_ring (subring_generated k v) m) N)) /\
      (FINITE s) /\
      (!i P. i IN s /\
             P IN group_carrier(jzero k h N) /\
             red P =
             group_id(jzero_c (quotient_ring (subring_generated k v) m) N)
             ==> x i P IN m) /\
      (!P Q.
          P IN group_carrier(jzero k h N) /\
          red P =
          group_id(jzero_c (quotient_ring (subring_generated k v) m) N) /\
          Q IN group_carrier(jzero k h N) /\
          red Q =
          group_id(jzero_c (quotient_ring (subring_generated k v) m) N) /\
          (!i. i IN s ==> (x i P:B) = x i Q)
          ==> P = Q) /\
      ((!sg i P.
           sg IN group_carrier
                  (inertia_group(rational_field,k) h
                     (subring_generated k v) m) /\
           i IN s /\
           P IN group_carrier(jzero k h N) /\
           red P =
           group_id(jzero_c (quotient_ring (subring_generated k v) m) N)
           ==> x i (IMAGE (frag_extend
                     (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) P) =
               sg (x i P)) /\
       (!sg i.
          sg IN group_carrier(decomposition_group(rational_field,k) h m) /\
          i IN s
          ==> ?j. j IN s /\
                  !P. P IN group_carrier(jzero k h N) /\
                      red P =
                      group_id
                       (jzero_c (quotient_ring (subring_generated k v) m) N)
                      ==> x j (IMAGE (frag_extend
                                (frag_of o
                                 IMAGE (laurent_coeffmap (k,k) sg))) P) =
                          sg (x i P))) /\
      ((!i. i IN s
            ==> La i IN
                ring_carrier
                 (powser_ring
                   (subring_generated k
                     (v INTER
                      fixed_field k
                       (group_carrier
                         (inertia_group(rational_field,k) h
                            (subring_generated k v) m))))
                   {w:num#num | FST w < 2 /\ SND w IN s}) /\
                La i monomial_1 = ring_0 k) /\
       (!i P Q.
           i IN s /\
           P IN group_carrier(jzero k h N) /\
           red P =
           group_id(jzero_c (quotient_ring (subring_generated k v) m) N) /\
           Q IN group_carrier(jzero k h N) /\
           red Q =
           group_id(jzero_c (quotient_ring (subring_generated k v) m) N)
           ==> powser_expansion (subring_generated k v)
                {w:num#num | FST w < 2 /\ SND w IN s}
                {(\w. if FST w = 0 then x (SND w) P else x (SND w) Q)}
                (\t. x i (group_mul (jzero k h N) P Q))
                (La i))) /\
      (!y. y IN group_carrier
                 (jzero_c (quotient_ring (subring_generated k v) m) N)
           ==> ?c. c IN group_carrier(jzero k h N) /\
                   red c = y /\
                   !sg. sg IN group_carrier
                               (inertia_group(rational_field,k) h
                                  (subring_generated k v) m)
                        ==> IMAGE (frag_extend
                              (frag_of o
                               IMAGE (laurent_coeffmap (k,k) sg))) c =
                            c) /\
     abelian_group G /\ FINITE(group_carrier G) /\
     group_action (decomposition_group(rational_field,k) h m)
                  (group_carrier G) mm /\
     (!sg. sg IN group_carrier(decomposition_group(rational_field,k) h m)
           ==> group_homomorphism (G,G) (mm sg)) /\
     (!z. z IN group_carrier G ==> ph z IN group_carrier(jzero k h N)) /\
     (!sg z.
         sg IN group_carrier(decomposition_group(rational_field,k) h m) /\
         z IN group_carrier G
         ==> ph (mm sg z) =
             IMAGE (frag_extend
               (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) (ph z) /\
             q (mm sg z) = q z) /\
     (!z z'. z IN group_carrier G /\ z' IN group_carrier G /\
             ph z = ph z' /\ q z = q z'
             ==> z = z') /\
     (!z1 z2 w1 w2.
         z1 IN group_carrier G /\ z2 IN group_carrier G /\
         w1 IN group_carrier G /\ w2 IN group_carrier G /\
         q z1 = q z2 /\ q w1 = q w2
         ==> q (group_mul G z1 w1) = q (group_mul G z2 w2) /\
             group_div (jzero k h N) (ph (group_mul G z1 w1))
                       (group_mul (jzero k h N) (ph z1) (ph w1)) =
             group_div (jzero k h N) (ph (group_mul G z2 w2))
                       (group_mul (jzero k h N) (ph z2) (ph w2)))
     ==> ?Od.
           hopf_order
            (subring_generated k
              (v INTER
               fixed_field k
                (group_carrier
                  (inertia_group(rational_field,k) h
                     (subring_generated k v) m))),k)
            (\a. a) G mm Od /\
           (!sg f.
               sg IN group_carrier
                      (decomposition_group(rational_field,k) h m) /\
               f IN Od
               ==> RESTRICTION (group_carrier G)
                    (\z. sg (f (mm (inverse sg) z))) IN Od) /\
           (!f z z'.
               f IN Od /\ z IN group_carrier G /\ z' IN group_carrier G /\
               red (ph z) = red (ph z') /\ q z = q z'
               ==> ring_sub k (f z) (f z') IN m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o EQ_MP (SYM(SPEC_ALL acl_fibre_data))) THEN
  SUBGOAL_THEN
   `?lf. acl_fibre_lift (k:B ring) h N v m (red:acl_jt->acl_yt) lf`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[acl_fibre_lift; GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    FIRST_ASSUM(ACCEPT_TAC o el 15 o CONJUNCTS o
      GEN_REWRITE_RULE I [acl_fibre_data]);
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ACL_FIBRE_HOPF) THEN
  MP_TAC(SPEC_ALL ACL_FIBRE_DSTABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
  EXISTS_TAC
   `acl_fibre_ring (k:B ring) h N v m (G:W group) (red:acl_jt->acl_yt)
      s x ph (q:W->L) lf` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the parser's abbreviations, the interface and the flag.           *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "acl_jt";;
remove_type_abbrev "acl_yt";;
the_interface := mg_acl_fibre_order_saved_interface;;
type_invention_error := mg_acl_fibre_order_saved_tie;;
