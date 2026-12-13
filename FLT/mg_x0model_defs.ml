(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the vocabulary of the  *)
(* statements on the model and on the coordinates at its nodes. Definitions  *)
(* only: the sides at the cusps and the laws of a prolongation tuple, node   *)
(* integers, node coordinates, smooth local rings, charts, local             *)
(* semicontinuity, widths in characteristic q.                               *)
(*                                                                           *)
(* As in FLT/modcurve_prolongtuple.ml, FLT/modcurve_gluedata.ml,             *)
(* FLT/modcurve_placespecdef.ml and FLT/modcurve_chartfst.ml: Qbar is a      *)
(* field k0:B ring with hq:real->B from rational_field; the valuation        *)
(* subring is v:B->bool; red:B->A maps v to the field k:A ring of            *)
(* characteristic q; a place specialization is its place map sp; a           *)
(* prolongation tuple is (redbar,iota,(w1,r1),(w2,r2)) over a residue field  *)
(* (kr:C ring,res) of v, as prolongation_tuple takes it; the first and the   *)
(* second residue of f are iota(r1 f), iota(r2 f). The field of level N * q  *)
(* is modular_function_field_bar k0 hq (N * q); j and j(q^q) are             *)
(* modular_jbar k0 hq and modular_jnbar k0 hq q                              *)
(* (FLT/modcurve_placespecord.ml). A value c of g at a place W is g IN W /\  *)
(* (g = h c \/ &0 < curve_ord (g - h c)). A divisor is a frag over the       *)
(* places; D filtered to the places with p is frag_extend (\W. if p W then   *)
(* frag_of W else frag_0) D and the push forward by r is frag_extend         *)
(* (frag_of o r) (FLT/curvedivisorfilter.ml). The image of a place w under   *)
(* the arithmetic Frobenius is IMAGE (FST(arith_frob_c k q N)) w and the     *)
(* node pairs of a set W of places are the pairs (w, that image), w in W     *)
(* (FLT/modcurve_nodepairs.ml). An intermediate field K of Qbar over Q is a  *)
(* set K:B->bool (FLT/nodelocalized.ml); its coefficient subring is          *)
(* coeff_subring v K, and the constant c is laurent_const k0 c. The typing   *)
(* of the parameters (fields, the valuation subring, the homomorphisms) is   *)
(* not part of the definitions: the statements assume it.                    *)
(* ========================================================================= *)

(* The needs block. It holds the files of the definitions below AND of the   *)
(* other constants that the statements on the model use: the generic charts  *)
(* and annuli (curveattached.ml), the uv-crossing model, the Kronecker       *)
(* congruence, the specialization map of a fibre model, the swap symmetry.   *)
(* ORDER AND PINS: the curve files do not pin the numeral priorities; this   *)
(* block reads every file under the priorities of the file's own fresh load  *)
(* (simulated in a fresh process, and in a process that has loaded all but   *)
(* the four node and swap files): modcurve_prolongtuple.ml FIRST, the calls  *)
(* as written; the last four give num, real, int, complex to the text below. *)
type_invention_error := false;;
needs "FLT/modcurve_prolongtuple.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curveattached.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_gluedata.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_placespecdef.ml";;
type_invention_error := false;;
needs "FLT/mf_fldefs.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/nodecoeffdvr.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/nodelocalized.ml";;
type_invention_error := false;;
needs "FLT/modcurve_nodeordgen.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_placewidth.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "Algebra/powseries.ml";;
type_invention_error := false;;
type_invention_error := true;;

let mg_x0model_defs_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The sides at the cusps                                                    *)
(* ------------------------------------------------------------------------- *)

(* The parameter at infinity j(q^q) / j^q of the field of level N * q.       *)
let PROLONG_TUPLE_T_INFTY = new_definition
 `prolong_tuple_t_infty (k0:B ring) (hq:real->B) (N:num) (q:num) =
    ring_div (modular_function_field_bar k0 hq (N * q))
      (modular_jnbar k0 hq q)
      (ring_pow (modular_function_field_bar k0 hq (N * q))
         (modular_jbar k0 hq) q)`;;

(* The parameter at zero j / j(q^q)^q.                                       *)
let PROLONG_TUPLE_T_ZERO = new_definition
 `prolong_tuple_t_zero (k0:B ring) (hq:real->B) (N:num) (q:num) =
    ring_div (modular_function_field_bar k0 hq (N * q))
      (modular_jbar k0 hq)
      (ring_pow (modular_function_field_bar k0 hq (N * q))
         (modular_jnbar k0 hq q) q)`;;

(* A cuspidal place: j - a has order <= 0 for every a in v.                  *)
let PROLONG_TUPLE_IS_CUSPIDAL = new_definition
 `prolong_tuple_is_cuspidal (k0:B ring) (hq:real->B) (N:num) (q:num)
    (v:B->bool) (W:(((1->num)->B)#((1->num)->B)->bool)->bool) <=>
    !a. a IN v
        ==> curve_ord (modular_function_field_bar k0 hq (N * q)) W
              (ring_sub (modular_function_field_bar k0 hq (N * q))
                 (modular_jbar k0 hq) (laurent_const k0 a)) <= &0`;;

(* The same for j(q^q).                                                      *)
let PROLONG_TUPLE_IS_CUSPIDAL_SND = new_definition
 `prolong_tuple_is_cuspidal_snd (k0:B ring) (hq:real->B) (N:num) (q:num)
    (v:B->bool) (W:(((1->num)->B)#((1->num)->B)->bool)->bool) <=>
    !a. a IN v
        ==> curve_ord (modular_function_field_bar k0 hq (N * q)) W
              (ring_sub (modular_function_field_bar k0 hq (N * q))
                 (modular_jnbar k0 hq q) (laurent_const k0 a)) <= &0`;;

(* A place on the infinity side: cuspidal, and the parameter at infinity    *)
(* has at W a value t0 in v with red t0 = 1.                                *)
let PROLONG_TUPLE_IS_INFTY_SIDE = new_definition
 `prolong_tuple_is_infty_side (k:A ring) (k0:B ring) (hq:real->B) (N:num)
    (q:num) (v:B->bool) (red:B->A)
    (W:(((1->num)->B)#((1->num)->B)->bool)->bool) <=>
    prolong_tuple_is_cuspidal k0 hq N q v W /\
    ?t0. t0 IN v /\ red t0 = ring_1 k /\
          prolong_tuple_t_infty k0 hq N q IN W /\
          (prolong_tuple_t_infty k0 hq N q = laurent_const k0 t0 \/
           &0 < curve_ord (modular_function_field_bar k0 hq (N * q)) W
                  (ring_sub (modular_function_field_bar k0 hq (N * q))
                     (prolong_tuple_t_infty k0 hq N q)
                     (laurent_const k0 t0)))`;;

(* A place on the zero side: the same with j(q^q) and the parameter at zero. *)
let PROLONG_TUPLE_IS_ZERO_SIDE = new_definition
 `prolong_tuple_is_zero_side (k:A ring) (k0:B ring) (hq:real->B) (N:num)
    (q:num) (v:B->bool) (red:B->A)
    (W:(((1->num)->B)#((1->num)->B)->bool)->bool) <=>
    prolong_tuple_is_cuspidal_snd k0 hq N q v W /\
    ?t0. t0 IN v /\ red t0 = ring_1 k /\
          prolong_tuple_t_zero k0 hq N q IN W /\
          (prolong_tuple_t_zero k0 hq N q = laurent_const k0 t0 \/
           &0 < curve_ord (modular_function_field_bar k0 hq (N * q)) W
                  (ring_sub (modular_function_field_bar k0 hq (N * q))
                     (prolong_tuple_t_zero k0 hq N q)
                     (laurent_const k0 t0)))`;;

(* ------------------------------------------------------------------------- *)
(* The laws of a prolongation tuple. The tuple is                            *)
(* (redbar,iota,(w1,r1),(w2,r2)) over kr, as prolongation_tuple takes it; sp *)
(* is the place map of the specialization.                                   *)
(* ------------------------------------------------------------------------- *)

(* The divisor of a common unit f of the two prolongations, filtered to the  *)
(* places of strict first type and pushed forward by the first reduction,    *)
(* has at every place u not fixed by the square of Frobenius the order of    *)
(* the first residue of f.                                                   *)
let PROLONG_TUPLE_DIVISOR_LAW_FST = new_definition
 `prolong_tuple_divisor_law_fst (k:A ring) (k0:B ring) (hq:real->B) (q:num)
    (N:num)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (kr:C ring)
    (redbar:C->A,
     iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool),
     (w1:(((1->num)->B)#((1->num)->B)->bool)->bool,
      r1:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->C)#((1->num)->C)->bool)),
     (w2:(((1->num)->B)#((1->num)->B)->bool)->bool,
      r2:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->C)#((1->num)->C)->bool))) <=>
  !f D u.
     f IN w1 /\ f IN w2 /\
     ~(r1 f = ring_0(x0_function_field_full kr N)) /\
     ~(r2 f = ring_0(x0_function_field_full kr N)) /\
     D IN group_carrier(free_abelian_group
           {W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                            (laurent_const k0) W}) /\
     (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) W
          ==> dest_frag D W =
              curve_ord (modular_function_field_bar k0 hq (N * q)) W f) /\
     curve_place (k,x0_function_field k N) (laurent_const k) u /\
     ~(frob_on_places_geom_level k q N
         (frob_on_places_geom_level k q N u) = u)
     ==> dest_frag
          (frag_extend (frag_of o place_spec_reduce_fst k0 hq N q sp)
            (frag_extend
              (\W. if place_spec_strict_fst k k0 hq N q sp W
                   then frag_of W else frag_0) D)) u =
         curve_ord (x0_function_field k N) u (iota(r1 f))`;;

(* The same on the second side.                                              *)
let PROLONG_TUPLE_DIVISOR_LAW_SND = new_definition
 `prolong_tuple_divisor_law_snd (k:A ring) (k0:B ring) (hq:real->B) (q:num)
    (N:num)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (kr:C ring)
    (redbar:C->A,
     iota:(((1->num)->C)#((1->num)->C)->bool)->
          (((1->num)->A)#((1->num)->A)->bool),
     (w1:(((1->num)->B)#((1->num)->B)->bool)->bool,
      r1:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->C)#((1->num)->C)->bool)),
     (w2:(((1->num)->B)#((1->num)->B)->bool)->bool,
      r2:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->C)#((1->num)->C)->bool))) <=>
  !f D u.
     f IN w1 /\ f IN w2 /\
     ~(r1 f = ring_0(x0_function_field_full kr N)) /\
     ~(r2 f = ring_0(x0_function_field_full kr N)) /\
     D IN group_carrier(free_abelian_group
           {W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                            (laurent_const k0) W}) /\
     (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) W
          ==> dest_frag D W =
              curve_ord (modular_function_field_bar k0 hq (N * q)) W f) /\
     curve_place (k,x0_function_field k N) (laurent_const k) u /\
     ~(frob_on_places_geom_level k q N
         (frob_on_places_geom_level k q N u) = u)
     ==> dest_frag
          (frag_extend (frag_of o place_spec_reduce_snd k0 hq N q sp)
            (frag_extend
              (\W. if place_spec_strict_snd k k0 hq N q sp W
                   then frag_of W else frag_0) D)) u =
         curve_ord (x0_function_field k N) u (iota(r2 f))`;;

(* At an affine place u fixed by the square of Frobenius the whole divisor   *)
(* of f, pushed forward by the first reduction, has the order of the first   *)
(* residue at u plus the order of the second residue at Frobenius u.         *)
let PROLONG_TUPLE_ORDER_LAW_FIXED = new_definition
 `prolong_tuple_order_law_fixed (k:A ring) (k0:B ring) (hq:real->B) (q:num)
    (N:num) (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) (kr:C ring) (redbar:C->A,
        iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool),
        (w1:(((1->num)->B)#((1->num)->B)->bool)->bool,
        r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)),
        (w2:(((1->num)->B)#((1->num)->B)->bool)->bool,
        r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))) <=>
  !f D u.
     f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0(x0_function_field_full kr N)) /\
         ~(r2 f = ring_0(x0_function_field_full kr N)) /\
     D IN group_carrier(free_abelian_group {W | curve_place
         (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W})
         /\ (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
         (laurent_const k0) W ==> dest_frag D W = curve_ord
         (modular_function_field_bar k0 hq (N * q)) W f) /\
     curve_place (k,x0_function_field k N) (laurent_const k) u /\
     frob_on_places_geom_level k q N (frob_on_places_geom_level k q N u) = u /\
     is_affine_geom_place k N u
     ==> dest_frag (frag_extend (frag_of o place_spec_reduce_fst k0 hq N q sp)
                      D) u =
         curve_ord (x0_function_field k N) u (iota(r1 f)) +
         curve_ord (x0_function_field k N) (frob_on_places_geom_level k q N u)
             (iota(r2 f))`;;

(* On the infinity side: the divisor of f filtered to the places of the      *)
(* infinity side and pushed forward by the first reduction has at the first  *)
(* reduction of such a place the order of the first residue.                 *)
let PROLONG_TUPLE_CUSP_LAW_INFTY = new_definition
 `prolong_tuple_cusp_law_infty (k:A ring) (k0:B ring) (hq:real->B) (q:num)
    (N:num) (v:B->bool) (red:B->A)
        (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) (kr:C ring) (redbar:C->A,
        iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool),
        (w1:(((1->num)->B)#((1->num)->B)->bool)->bool,
        r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)),
        (w2:(((1->num)->B)#((1->num)->B)->bool)->bool,
        r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))) <=>
  !f D c.
     f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0(x0_function_field_full kr N)) /\
         ~(r2 f = ring_0(x0_function_field_full kr N)) /\
     D IN group_carrier(free_abelian_group {W | curve_place
         (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W})
         /\ (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
         (laurent_const k0) W ==> dest_frag D W = curve_ord
         (modular_function_field_bar k0 hq (N * q)) W f) /\
     curve_place (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const
         k0) c /\
     prolong_tuple_is_infty_side k k0 hq N q v red c
     ==> dest_frag
          (frag_extend (frag_of o place_spec_reduce_fst k0 hq N q sp)
            (frag_extend
              (\W. if prolong_tuple_is_infty_side k k0 hq N q v red W
                   then frag_of W else frag_0) D))
          (place_spec_reduce_fst k0 hq N q sp c) =
         curve_ord (x0_function_field k N) (place_spec_reduce_fst k0 hq N q sp
             c) (iota(r1 f))`;;

(* On the zero side: the same with the second reduction and residue.         *)
let PROLONG_TUPLE_CUSP_LAW_ZERO = new_definition
 `prolong_tuple_cusp_law_zero (k:A ring) (k0:B ring) (hq:real->B) (q:num)
    (N:num) (v:B->bool) (red:B->A)
        (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) (kr:C ring) (redbar:C->A,
        iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool),
        (w1:(((1->num)->B)#((1->num)->B)->bool)->bool,
        r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)),
        (w2:(((1->num)->B)#((1->num)->B)->bool)->bool,
        r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))) <=>
  !f D c.
     f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0(x0_function_field_full kr N)) /\
         ~(r2 f = ring_0(x0_function_field_full kr N)) /\
     D IN group_carrier(free_abelian_group {W | curve_place
         (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W})
         /\ (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
         (laurent_const k0) W ==> dest_frag D W = curve_ord
         (modular_function_field_bar k0 hq (N * q)) W f) /\
     curve_place (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const
         k0) c /\
     prolong_tuple_is_zero_side k k0 hq N q v red c
     ==> dest_frag
          (frag_extend (frag_of o place_spec_reduce_snd k0 hq N q sp)
            (frag_extend
              (\W. if prolong_tuple_is_zero_side k k0 hq N q v red W
                   then frag_of W else frag_0) D))
          (place_spec_reduce_snd k0 hq N q sp c) =
         curve_ord (x0_function_field k N) (place_spec_reduce_snd k0 hq N q sp
             c) (iota(r2 f))`;;

(* A model: the two divisor laws and the two cusp laws.                      *)
let PROLONG_TUPLE_IS_MODEL = new_definition
 `prolong_tuple_is_model (k:A ring) (k0:B ring) (hq:real->B) (q:num)
    (N:num) (v:B->bool) (red:B->A)
        (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) (kr:C ring) (redbar:C->A,
        iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool),
        (w1:(((1->num)->B)#((1->num)->B)->bool)->bool,
        r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)),
        (w2:(((1->num)->B)#((1->num)->B)->bool)->bool,
        r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))) <=>
  prolong_tuple_divisor_law_fst k k0 hq q N sp kr (redbar,iota,(w1,r1),(w2,r2))
      /\
  prolong_tuple_divisor_law_snd k k0 hq q N sp kr (redbar,iota,(w1,r1),(w2,r2))
      /\
  prolong_tuple_cusp_law_infty k k0 hq q N v red sp kr
      (redbar,iota,(w1,r1),(w2,r2)) /\
  prolong_tuple_cusp_law_zero k k0 hq q N v red sp kr
      (redbar,iota,(w1,r1),(w2,r2))`;;

(* The node value law for a set Ws of places of X_0(N) over k (the node      *)
(* pairs are (w, Frobenius w), w in Ws): if no place in the divisor of f     *)
(* reduces to the pair, the two residues of f have a common nonzero value at *)
(* w and at Frobenius w.                                                     *)
let PROLONG_TUPLE_NODE_VALUE_LAW = new_definition
 `prolong_tuple_node_value_law (k:A ring) (k0:B ring) (hq:real->B) (q:num)
    (N:num) (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) (kr:C ring) (redbar:C->A,
        iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool),
        (w1:(((1->num)->B)#((1->num)->B)->bool)->bool,
        r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)),
        (w2:(((1->num)->B)#((1->num)->B)->bool)->bool,
        r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)))
    (Ws:((((1->num)->A)#((1->num)->A)->bool)->bool)->bool) <=>
  !f w. f IN w1 /\ f IN w2 /\
        ~(iota(r1 f) = ring_0(x0_function_field k N)) /\ ~(iota(r2 f) =
            ring_0(x0_function_field k N)) /\
        w IN Ws /\
        (!U. curve_place (k0,modular_function_field_bar k0 hq (N * q))
            (laurent_const k0) U /\ ~(curve_ord (modular_function_field_bar k0
            hq (N * q)) U f = &0)
             ==> ~(place_spec_reduce_fst k0 hq N q sp U = w /\
                   place_spec_reduce_snd k0 hq N q sp U = IMAGE
                       (FST(arith_frob_c k q N)) w))
        ==> ?c. c IN ring_carrier k /\ ~(c = ring_0 k) /\
                ((iota(r1 f)) IN w /\ ((iota(r1 f)) = laurent_const k c \/ &0 <
                    curve_ord (x0_function_field k N) w (ring_sub
                    (x0_function_field k N) (iota(r1 f)) (laurent_const k c))))
                    /\
                ((iota(r2 f)) IN (IMAGE (FST(arith_frob_c k q N)) w) /\
                    ((iota(r2 f)) = laurent_const k c \/ &0 < curve_ord
                    (x0_function_field k N) (IMAGE (FST(arith_frob_c k q N)) w)
                    (ring_sub (x0_function_field k N) (iota(r2 f))
                    (laurent_const k c))))`;;

(* The regularity law: at an affine place u fixed by the square of Frobenius *)
(* a function regular at all places over u has regular residues at u and at  *)
(* Frobenius u; at a node pair of Ws its two residues have a common value.   *)
let PROLONG_TUPLE_REGULARITY_LAW = new_definition
 `prolong_tuple_regularity_law (k:A ring) (k0:B ring) (hq:real->B) (q:num)
    (N:num) (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) (kr:C ring) (redbar:C->A,
        iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool),
        (w1:(((1->num)->B)#((1->num)->B)->bool)->bool,
        r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)),
        (w2:(((1->num)->B)#((1->num)->B)->bool)->bool,
        r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)))
    (Ws:((((1->num)->A)#((1->num)->A)->bool)->bool)->bool) <=>
  (!f u. f IN w1 /\ f IN w2 /\
         curve_place (k,x0_function_field k N) (laurent_const k) u /\
         frob_on_places_geom_level k q N (frob_on_places_geom_level k q N u) =
             u /\
         is_affine_geom_place k N u /\
         (!U. curve_place (k0,modular_function_field_bar k0 hq (N * q))
             (laurent_const k0) U /\ place_spec_reduce_fst k0 hq N q sp U = u
              ==> &0 <= curve_ord (modular_function_field_bar k0 hq (N * q)) U
                  f)
         ==> (~(iota(r1 f) = ring_0(x0_function_field k N))
              ==> &0 <= curve_ord (x0_function_field k N) u (iota(r1 f))) /\
             (~(iota(r2 f) = ring_0(x0_function_field k N))
              ==> &0 <= curve_ord (x0_function_field k N)
                  (frob_on_places_geom_level k q N u) (iota(r2 f)))) /\
  (!f w. f IN w1 /\ f IN w2 /\ w IN Ws /\
         (!U. curve_place (k0,modular_function_field_bar k0 hq (N * q))
             (laurent_const k0) U /\ place_spec_reduce_fst k0 hq N q sp U = w
              ==> &0 <= curve_ord (modular_function_field_bar k0 hq (N * q)) U
                  f)
         ==> ?c. c IN ring_carrier k /\
                 ((iota(r1 f)) IN w /\ ((iota(r1 f)) = laurent_const k c \/ &0
                     < curve_ord (x0_function_field k N) w (ring_sub
                     (x0_function_field k N) (iota(r1 f)) (laurent_const k
                     c)))) /\
                 ((iota(r2 f)) IN (IMAGE (FST(arith_frob_c k q N)) w) /\
                     ((iota(r2 f)) = laurent_const k c \/ &0 < curve_ord
                     (x0_function_field k N) (IMAGE (FST(arith_frob_c k q N))
                     w) (ring_sub (x0_function_field k N) (iota(r2 f))
                     (laurent_const k c)))))`;;

(* ------------------------------------------------------------------------- *)
(* Node integers and node coordinates, and the smooth local rings            *)
(* ------------------------------------------------------------------------- *)

(* The functions integral for both prolongations and regular at every place  *)
(* whose first reduction is w.                                               *)
let PROLONG_TUPLE_NODE_INTEGERS = new_definition
 `prolong_tuple_node_integers (k0:B ring) (hq:real->B) (q:num) (N:num)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
        (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)
        (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)
    (w:(((1->num)->A)#((1->num)->A)->bool)->bool) =
  {f | f IN w1 /\ f IN w2 /\
       !U. curve_place (k0,modular_function_field_bar k0 hq (N * q))
           (laurent_const k0) U /\ place_spec_reduce_fst k0 hq N q sp U = w ==>
           f IN U}`;;

(* Those of them that lie in the function field over the intermediate field  *)
(* Kf (FLT/nodelocalized.ml: node_field_over).                               *)
let PROLONG_TUPLE_NODE_INTEGERS_OVER = new_definition
 `prolong_tuple_node_integers_over (k0:B ring) (hq:real->B) (q:num) (N:num)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
        (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)
        (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)
    (Kf:B->bool) (w:(((1->num)->A)#((1->num)->A)->bool)->bool) =
  {f | f IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\
       f IN node_field_over k0 (N * q) Kf}`;;

(* Node coordinates over Kf at w: a pair (x,y) of node integers over Kf, the *)
(* first residue of x and the second residue of y are 0, the second residue  *)
(* of x has order 1 at Frobenius w and the first residue of y order 1 at w.  *)
let PROLONG_TUPLE_NODE_COORDINATES = new_definition
 `prolong_tuple_node_coordinates (k:A ring) (k0:B ring) (hq:real->B) (q:num)
    (N:num) (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) (kr:C ring) (redbar:C->A,
        iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool),
        (w1:(((1->num)->B)#((1->num)->B)->bool)->bool,
        r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)),
        (w2:(((1->num)->B)#((1->num)->B)->bool)->bool,
        r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool)))
    (Kf:B->bool) (w:(((1->num)->A)#((1->num)->A)->bool)->bool)
        (x:((1->num)->B)#((1->num)->B)->bool,
        y:((1->num)->B)#((1->num)->B)->bool) <=>
  x IN prolong_tuple_node_integers_over k0 hq q N sp w1 w2 Kf w /\
  y IN prolong_tuple_node_integers_over k0 hq q N sp w1 w2 Kf w /\
  iota(r1 x) = ring_0(x0_function_field k N) /\
  curve_ord (x0_function_field k N) (IMAGE (FST(arith_frob_c k q N)) w)
      (iota(r2 x)) = &1 /\
  iota(r2 y) = ring_0(x0_function_field k N) /\
  curve_ord (x0_function_field k N) w (iota(r1 y)) = &1`;;

(* The values of node integers at the places over w are integral.            *)
let PROLONG_TUPLE_VALUE_INTEGRALITY_LAW = new_definition
 `prolong_tuple_value_integrality_law (k0:B ring) (hq:real->B) (q:num)
    (N:num) (v:B->bool) (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
        (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)
        (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)
    (w:(((1->num)->A)#((1->num)->A)->bool)->bool) <=>
  !f U. f IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\ curve_place
      (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) U /\
      place_spec_reduce_fst k0 hq N q sp U = w
        ==> curve_eval (k0,modular_function_field_bar k0 hq (N * q))
            (laurent_const k0) U f IN v`;;

(* The first smooth local ring at u: the first integers regular at every     *)
(* place of strict first type with first reduction u.                        *)
let PROLONG_TUPLE_SMOOTH_LOCAL_RING_FST = new_definition
 `prolong_tuple_smooth_local_ring_fst (k:A ring) (k0:B ring) (hq:real->B)
    (q:num) (N:num) (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
        (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)
        (u:(((1->num)->A)#((1->num)->A)->bool)->bool) =
  {r | r IN w1 /\
       !W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
           (laurent_const k0) W /\ place_spec_strict_fst k k0 hq N q sp W /\
           place_spec_reduce_fst k0 hq N q sp W = u ==> r IN W}`;;

(* The second smooth local ring at u.                                        *)
let PROLONG_TUPLE_SMOOTH_LOCAL_RING_SND = new_definition
 `prolong_tuple_smooth_local_ring_snd (k:A ring) (k0:B ring) (hq:real->B)
    (q:num) (N:num) (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
        (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)
        (u:(((1->num)->A)#((1->num)->A)->bool)->bool) =
  {r | r IN w2 /\
       !W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
           (laurent_const k0) W /\ place_spec_strict_snd k k0 hq N q sp W /\
           place_spec_reduce_snd k0 hq N q sp W = u ==> r IN W}`;;

(* ------------------------------------------------------------------------- *)
(* Charts and local semicontinuity. j and j(q^N) are modular_jbar k0 hq and  *)
(* modular_jnbar k0 hq N in the field of level N; the subring generated by S *)
(* is the carrier of subring_generated; a polynomial over the field of level *)
(* N is an element p of poly_ring (...) (:1), its map along hecke_alpha_bar  *)
(* evaluated at z is poly_extend (..) (hecke_alpha_bar k0 N q) (\i. z) p.    *)
(* ------------------------------------------------------------------------- *)

(* The place map sp at level N carries the divisor of a function f of the    *)
(* localized modular ring with nonzero reduction to the divisor of its       *)
(* reduction.                                                                *)
let PLACE_SPEC_REDUCES_DIVISORS = new_definition
 `place_spec_reduces_divisors (k:A ring) (k0:B ring) (hq:real->B) (N:num)
    (v:B->bool) (red:B->A) (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) <=>
  !f D u.
     f IN ring_carrier(modular_function_field_bar k0 hq N) /\
     f IN modular_localized (k0,k) v red N /\
     modular_red_loc_hom (k0,k) v red N f IN ring_carrier(x0_function_field k
         N) /\
     ~(modular_red_loc_hom (k0,k) v red N f = ring_0(x0_function_field k N)) /\
     D IN group_carrier(free_abelian_group {U | curve_place
         (k0,modular_function_field_bar k0 hq N) (laurent_const k0) U}) /\
     (!U. curve_place (k0,modular_function_field_bar k0 hq N) (laurent_const
         k0) U ==> dest_frag D U = curve_ord (modular_function_field_bar k0 hq
         N) U f) /\
     curve_place (k,x0_function_field k N) (laurent_const k) u
     ==> dest_frag (frag_extend (frag_of o sp) D) u =
         curve_ord (x0_function_field k N) u (modular_red_loc_hom (k0,k) v red
             N f)`;;

(* Every place u of X_0(N) over k has a coordinate: a function t of the      *)
(* localized modular ring of level N whose reduction minus a constant has    *)
(* order 1 at u, and such that at every place U over u both t - a and its    *)
(* reduction minus red a vanish for some a in v.                             *)
let PLACE_SPEC_HAS_COORDINATES = new_definition
 `place_spec_has_coordinates (k:A ring) (k0:B ring) (hq:real->B) (N:num)
    (v:B->bool) (red:B->A) (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) <=>
  !u. curve_place (k,x0_function_field k N) (laurent_const k) u
      ==> ?t. t IN ring_carrier(modular_function_field_bar k0 hq N) /\
              t IN modular_localized (k0,k) v red N /\
              modular_red_loc_hom (k0,k) v red N t IN
                  ring_carrier(x0_function_field k N) /\
              (?c. c IN ring_carrier k /\
                   curve_ord (x0_function_field k N) u
                     (ring_sub (x0_function_field k N) (modular_red_loc_hom
                         (k0,k) v red N t)
                        (laurent_const k c)) = &1) /\
              !U. curve_place (k0,modular_function_field_bar k0 hq N)
                  (laurent_const k0) U /\ sp U = u
                  ==> ?a. a IN v /\
                          &0 < curve_ord (modular_function_field_bar k0 hq N) U
                                 (ring_sub (modular_function_field_bar k0 hq N)
                              t (laurent_const k0 a)) /\
                          &0 < curve_ord (x0_function_field k N) u
                                 (ring_sub (x0_function_field k N)
                                    (modular_red_loc_hom (k0,k) v red N t)
                                    (laurent_const k (red a)))`;;

(* ------------------------------------------------------------------------- *)
(* Widths in characteristic q                                                *)
(* ------------------------------------------------------------------------- *)

(* The width of a j-invariant in characteristic q: 12 at j = 0 for q = 2, 6  *)
(* at j = 0 for q = 3 (and 1 at the other j), else ec_jwidth.                *)
let EC_JWIDTH_CHAR = new_definition
 `ec_jwidth_char (k:A ring) (q:num) (j:A) =
    if q = 2 then (if j = ring_0 k then 12 else 1)
    else if q = 3 then (if j = ring_0 k then 6 else 1)
    else ec_jwidth k j`;;

(* The width of a place w of X_0(N) over k in characteristic q.              *)
let PLACE_WIDTH_CHAR = new_definition
 `place_width_char (k:A ring) (q:num) (N:num)
     (w:(((1->num)->A)#((1->num)->A)->bool)->bool) =
    ec_jwidth_char k q
      (curve_eval (k,x0_function_field k N) (laurent_const k) w (modular_jq k))
          DIV
    place_ramification_j k N w`;;

prioritize_real();;

the_interface := mg_x0model_defs_saved_interface;;
