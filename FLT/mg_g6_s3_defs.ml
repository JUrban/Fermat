(* ========================================================================= *)
(* The definition for the bundle statement of ML_G6 on the two-chart model   *)
(* of X_1(M) over a base (k,w) at q: the model elements ea, eb. They stand   *)
(* for the other components of the special fibre: ea lies in the chart       *)
(* algebra at j and eb = ea (1/j)^m in the chart algebra at 1/j, the residue *)
(* of ea at the Gauss valuation is not 0, ea carries the kernel of the       *)
(* residue map on its chart algebra into the multiples of q, both are        *)
(* nonunits of every other vertical valuation, and the residue of ea (of eb) *)
(* carries the functions of the residue curve that are regular where j       *)
(* (where 1/j) is regular into the residues of the chart algebra. No         *)
(* theorems.                                                                 *)
(*                                                                           *)
(* The file needs FLT/mg_g6_defs.ml (the Gauss ring, its residue map,        *)
(* vertical valuations) and FLT/twochart.ml (the chart algebras). The        *)
(* text is read under prioritize_num with type_invention_error on; the       *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

let mg_g6_s3_defs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_defs.ml";;
type_invention_error := false;;
needs "FLT/twochart.ml";;

let mg_g6_s3_defs_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* The model elements of a base (k,w) at q with residue map pr onto kf, for  *)
(* the two-chart model of X_1(M): ea in the first chart algebra, eb = ea     *)
(* times the m-th power of 1/j in the second; ea is a multiple of j and eb   *)
(* of 1/j there; the residue of ea is not 0; (A) ea (and eb) carries the     *)
(* kernel of the residue map on its chart algebra into the multiples of q;   *)
(* (B) both are nonunits of every vertical valuation other than the Gauss    *)
(* ring; (C) the residue of ea (of eb) carries every function of the residue *)
(* field that lies in all places that hold j (hold 1/j) into the residues of *)
(* the chart algebra.                                                        *)
let g6_model_elements = new_definition
 `g6_model_elements (q:num) (k:A ring,w:A->bool) (kf:C ring,pr:A->C)
                    (h:real->A) (M:num) (ea,eb,m:num) <=>
        let fk = x1_function_field_bar k h M
        and rr = subring_generated k w and jf = modular_jq k
        and ig = x1_function_field_c kf M and jb = modular_jq kf
        and res = laurent_gauss_residue (k,w) (kf,pr)
        and pq = laurent_const k (ring_of_num k q) in
        let a1 = ring_carrier
                  (two_chart_chart_alg (rr,fk) (laurent_const k) {jf})
        and a2 = ring_carrier
                  (two_chart_chart_alg (rr,fk) (laurent_const k)
                    {ring_inv fk jf})
        and w0 = laurent_gauss_ring (k,w) fk in
        ea IN a1 /\ eb IN a2 /\
        eb = ring_mul fk (ring_pow fk (ring_inv fk jf) m) ea /\
        ~(res ea = ring_0 (laurent_field kf)) /\
        (?b. b IN a1 /\ ea = ring_mul fk jf b) /\
        (?b. b IN a2 /\ eb = ring_mul fk (ring_inv fk jf) b) /\
        (!t. t IN a1 /\ res t = ring_0 (laurent_field kf)
             ==> ?s. s IN a1 /\ ring_mul fk ea t = ring_mul fk pq s) /\
        (!t. t IN a2 /\ res t = ring_0 (laurent_field kf)
             ==> ?s. s IN a2 /\ ring_mul fk eb t = ring_mul fk pq s) /\
        (!vw. vertical_valuation (k,w) fk jf vw /\ ~(vw = w0)
              ==> ea IN valuation_nonunits fk vw /\
                  eb IN valuation_nonunits fk vw) /\
        (!ph. ph IN ring_carrier ig /\
              (!yp. curve_place (kf,ig) (laurent_const kf) yp /\ jb IN yp
                    ==> ph IN yp)
              ==> ?a. a IN a1 /\ res a = ring_mul ig (res ea) ph) /\
        (!ph. ph IN ring_carrier ig /\
              (!yp. curve_place (kf,ig) (laurent_const kf) yp /\
                    ring_inv ig jb IN yp
                    ==> ph IN yp)
              ==> ?a. a IN a2 /\ res a = ring_mul ig (res eb) ph)`;;

the_interface := mg_g6_s3_defs_saved_interface;;
type_invention_error := mg_g6_s3_defs_saved_tie;;
