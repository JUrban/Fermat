(* ========================================================================= *)
(* From a Hopf order over the ring of inertia of a place to the flat Galois  *)
(* module over Z_(p).                                                        *)
(*                                                                           *)
(* k an algebraic closure of the rationals through h, (v,m) a place of k     *)
(* over a prime p, G a finite abelian group on which the Galois group of k   *)
(* over the rationals acts by homomorphisms at finite level. If Od is a Hopf *)
(* order of G over the ring of inertia v INTER fixed_field k (the inertia    *)
(* group of the place), for the action of the inertia group, which the       *)
(* decomposition group keeps (z |-> sg (f (sg^-1 z)) is in Od for f in Od),  *)
(* then G is a flat Galois module over Z_(p)                                 *)
(* (FLAT_GALOIS_MODULE_OF_INERTIA_ORDER).                                    *)
(*                                                                           *)
(* It is the case "no congruence asked" (pm = \x. F) of                      *)
(* HOPF_ORDER_INERTIA_PLACE_MODEL of FLT/mg_hopf_order_inertia.ml: the       *)
(* model over Z_(p) made there is, without its last clause, the statement    *)
(* flat_galois_module. No second descent is made here.                       *)
(* ========================================================================= *)

let mg_flat_inertia_order_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_hopf_order_inertia.ml";;
type_invention_error := mg_flat_inertia_order_saved_tie;;

let mg_flat_inertia_order_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

let FLAT_GALOIS_MODULE_OF_INERTIA_ORDER = prove
 (`!(k:B ring) (h:real->B) p v m (G:W group) (act:(B->B)->W->W) Od.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     prime p /\ valuation_lies_over k (v,m) p /\
     abelian_group G /\ FINITE(group_carrier G) /\
     group_action (galois_group(rational_field,k) h) (group_carrier G) act /\
     (!sg. sg IN group_carrier(galois_group(rational_field,k) h)
           ==> group_homomorphism (G,G) (act sg)) /\
     (?e. FINITE e /\ e SUBSET ring_carrier k /\
          !sg. sg IN group_carrier(galois_group(rational_field,k) h) /\
               (!a. a IN e ==> sg a = a)
               ==> !z. z IN group_carrier G ==> act sg z = z) /\
     hopf_order
      (subring_generated k
        (v INTER
         fixed_field k
          (group_carrier
            (inertia_group(rational_field,k) h
               (subring_generated k v) m))),k)
      (\a. a) G act Od /\
     (!sg f.
         sg IN group_carrier(decomposition_group(rational_field,k) h m) /\
         f IN Od
         ==> RESTRICTION (group_carrier G)
              (\z. sg (f (act (inverse sg) z))) IN Od)
     ==> flat_galois_module
          (subring_generated k (rat_localized_at k p),k) (\a. a) G act`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `p:num`; `v:B->bool`; `m:B->bool`;
    `G:W group`; `act:(B->B)->W->W`; `Od:(W->B)->bool`; `\z:W. F`]
   HOPF_ORDER_INERTIA_PLACE_MODEL) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[flat_galois_module] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_flat_inertia_order_saved_interface;;
type_invention_error := mg_flat_inertia_order_saved_tie;;
