(* ========================================================================= *)
(* The definitions for the geometry of the theorem ML_G6 of                  *)
(* FLT/mg_g6.ml by one component. No theorems.                               *)
(*                                                                           *)
(* Section 1: valuation rings of a field k given as subsets w (the manner of *)
(* ANT/valuation_ring.ml): the nonunits, residue maps, bases.                *)
(* Section 2: the Gauss ring of a subfield of k((t)) for a valuation ring w  *)
(* of k, and its residue map into kk((t)).                                   *)
(* Section 3: the notions of the Igusa statements (integral weight one       *)
(* forms, the Hasse root, the Igusa function field, Kummer generators, the   *)
(* supersingular places).                                                    *)
(* Section 4: curves: divisors that lift along an extension of function      *)
(* fields, Kummer functions of torsion classes, the norm-free endomorphism   *)
(* of a Galois extension of function fields.                                 *)
(* Section 5: the local setting at q (an embedding of k into an algebraic    *)
(* closure c of Q_q, the unramified subfields K_r of c), data (D,f) of a     *)
(* torsion class of J_1(M) over K_r, vertical valuations, and the Kummer     *)
(* residue rho as a relation.                                                *)
(*                                                                           *)
(* The file needs FLT/jonehyp.ml (the Jacobian J_1(M), its Hecke and         *)
(* diamond operators, the norm-free part), FLT/curveresidue.ml,              *)
(* FLT/ecsupersingj.ml, FLT/localfield.ml and ANT/integral.ml.               *)
(* The texts are read under prioritize_num with type_invention_error on;     *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)

let mg_g6_defs_saved_tie0 = !type_invention_error;;
type_invention_error := false;;
needs "FLT/jonehyp.ml";;
needs "FLT/curveresidue.ml";;
needs "FLT/ecsupersingj.ml";;
needs "FLT/localfield.ml";;
needs "ANT/integral.ml";;

let mg_g6_defs_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Section 1. Valuation rings as subsets.                                    *)
(* ------------------------------------------------------------------------- *)

(* The nonunits (the maximal ideal) of a valuation subring w of a field k,   *)
(* as the tree writes it in place                                            *)
(* (GAUSS_VALUATION_SUBRING_LAURENT_BASE_CHANGE_X1 of                        *)
(* FLT/modcurve_gaussx1.ml).                                                 *)
let valuation_nonunits = new_definition
 `valuation_nonunits (k:A ring) (w:A->bool) =
        {z | z IN w /\ (z = ring_0 k \/ ~(ring_inv k z IN w))}`;;

(* A residue map of (k,w): a ring homomorphism pr of w into a field kf with  *)
(* kernel the nonunits. It need not be onto: kf may be larger than the       *)
(* residue field (the residue field of an algebraic closure, say).           *)
let valuation_residue_map = new_definition
 `valuation_residue_map (k:A ring,w:A->bool) (kf:C ring,pr:A->C) <=>
        field kf /\
        ring_homomorphism (subring_generated k w,kf) pr /\
        (!a. a IN w ==> (pr a = ring_0 kf <=> a IN valuation_nonunits k w))`;;

(* A base with uniformizer u: a field of characteristic 0 with a discrete    *)
(* valuation ring w whose maximal ideal is u w (a BASE has u = q and a       *)
(* perfect residue field; a ZETA-BASE has u = 1 - zeta_q).                   *)
let gauss_base = new_definition
 `gauss_base (k:A ring,w:A->bool) (u:A) <=>
        field k /\ ring_char k = 0 /\ valuation_subring k w /\
        DVR(subring_generated k w) /\ u IN w /\
        valuation_nonunits k w = {ring_mul k u x | x IN w}`;;

(* A base at q with a residue map (a BASE): uniformizer q, a                 *)
(* residue map (kf,pr) into a perfect field, the residue field itself        *)
(* perfect (the q-th power map is onto on it).                               *)
let gauss_q_base = new_definition
 `gauss_q_base (q:num) (k:A ring,w:A->bool) (kf:C ring,pr:A->C) <=>
        gauss_base (k,w) (ring_of_num k q) /\
        valuation_residue_map (k,w) (kf,pr) /\ perfect_field kf /\
        (!a. a IN w ==> ?b. b IN w /\ pr (ring_pow k b q) = pr a)`;;

(* ------------------------------------------------------------------------- *)
(* Section 2. The Gauss ring and its residue map.                            *)
(* ------------------------------------------------------------------------- *)

(* The Gauss ring of a subfield fn of k((t)) for the valuation ring w of k:  *)
(* the z in fn with z y = x for power series x, y over w, y with a           *)
(* coefficient that is a unit of w. This is the W0 of                        *)
(* GAUSS_VALUATION_SUBRING_LAURENT_BASE_CHANGE_X1 and of                     *)
(* EXISTS_GAUSS_VALUATION_SUBRING_QEXP_FUNCTION_FIELD_C (their second        *)
(* clause).                                                                  *)
let laurent_gauss_ring = new_definition
 `laurent_gauss_ring (k:A ring,w:A->bool)
                     (fn:(((1->num)->A)#((1->num)->A)->bool)ring) =
        {z | z IN ring_carrier fn /\
             ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                   (!n. coeff n x IN w) /\
                   y IN ring_carrier(powser_ring k (:1)) /\
                   (!n. coeff n y IN w) /\
                   (?n. ~(coeff n y IN valuation_nonunits k w)) /\
                   ring_mul (laurent_field k) z (laurent_embed k y) =
                   laurent_embed k x}`;;

(* The residue of an element z of the Gauss ring along a residue map         *)
(* (kf,pr) of (k,w): the quotient of the coefficientwise images of x and y   *)
(* in kf((t)), for any such x, y (that the choice does not matter is a       *)
(* statement of its own, not proved in this file).                           *)
let laurent_gauss_residue = new_definition
 `laurent_gauss_residue (k:A ring,w:A->bool) (kf:C ring,pr:A->C)
                        (z:((1->num)->A)#((1->num)->A)->bool) =
        @zb. ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                   (!n. coeff n x IN w) /\
                   y IN ring_carrier(powser_ring k (:1)) /\
                   (!n. coeff n y IN w) /\
                   (?n. ~(coeff n y IN valuation_nonunits k w)) /\
                   ring_mul (laurent_field k) z (laurent_embed k y) =
                   laurent_embed k x /\
                   zb = ring_div (laurent_field kf)
                         (laurent_embed kf (pr o x))
                         (laurent_embed kf (pr o y))`;;

(* ------------------------------------------------------------------------- *)
(* Section 3. The notions of the Igusa statements.                           *)
(* ------------------------------------------------------------------------- *)

(* A form f of weight one on Gamma_1(M) with an integral q-expansion pf      *)
(* whose image over kf is not 0 (the pair (f,pf)).                           *)
let integral_weight_one_form = new_definition
 `integral_weight_one_form (kf:C ring) (M:num)
                           (f:complex->complex,pf:(1->num)->int) <=>
        modular_form 1 (congruence_subgroup_1 M) f /\ is_integral_qexp f pf /\
        ~(int_series_c kf pf = ring_0 (laurent_field kf))`;;

(* The inverse of the image of the q-expansion in kf((t)).                   *)
let hasse_root_fn = new_definition
 `hasse_root_fn (kf:C ring) (pf:(1->num)->int) =
        ring_inv (laurent_field kf) (int_series_c kf pf)`;;

(* The subfield of kf((t)) generated by x1_function_field_c kf M and         *)
(* the Hasse root.                                                           *)
let igusa_function_field_x1c = new_definition
 `igusa_function_field_x1c (kf:C ring) (M:num) (pf:(1->num)->int) =
        subfield_generated (laurent_field kf)
         (ring_carrier(x1_function_field_c kf M) UNION
          {hasse_root_fn kf pf})`;;

(* is_kummer_generator om n k0 a (a in a field om that contains the field    *)
(* k0).                                                                      *)
let is_kummer_generator = new_definition
 `is_kummer_generator (om:B ring) (n:num) (k0:B ring) (a:B) <=>
        0 < n /\ a IN ring_carrier om /\ ~(a = ring_0 om) /\
        ring_pow om a n IN ring_carrier k0`;;

(* The setting at p: lz = Q(zt) for a primitive p-th root of unity zt (as    *)
(* FLT/modcurve_cycdvr.ml writes it), wa a discrete valuation ring of        *)
(* lz with p among its nonunits that contains zt.                            *)
let cyclotomic_dvr_setting = new_definition
 `cyclotomic_dvr_setting (p:num) (lz:B ring,h:real->B) (zt:B)
                         (wa:B->bool) <=>
        prime p /\ field lz /\ ring_char lz = 0 /\
        ring_homomorphism (rational_field,lz) h /\
        zt IN ring_carrier lz /\ ring_order lz zt = p /\
        subfield_generated lz {zt} = lz /\
        valuation_subring lz wa /\ DVR(subring_generated lz wa) /\
        ring_of_num lz p IN valuation_nonunits lz wa /\ zt IN wa`;;

(* The supersingular places of the level N field over kf: the places where j *)
(* is finite with a supersingular value.                                     *)
let igusa_ss_places = new_definition
 `igusa_ss_places (q:num) (kf:C ring) (N:num) =
        {w | curve_place (kf,x1_function_field_c kf N) (laurent_const kf) w /\
             modular_jq kf IN w /\
             curve_eval (kf,x1_function_field_c kf N) (laurent_const kf) w
                        (modular_jq kf) IN ec_ssjset q kf}`;;

(* The subfield with q^r elements of a field of characteristic q.            *)
let finite_subfield = new_definition
 `finite_subfield (kf:C ring) (q:num) (r:num) =
        subring_generated kf
         {a | a IN ring_carrier kf /\ ring_pow kf a (q EXP r) = a}`;;

(* ------------------------------------------------------------------------- *)
(* Section 4. Curves: lifts of divisors, Kummer functions, the norm-free     *)
(* endomorphism of a Galois extension.                                       *)
(* ------------------------------------------------------------------------- *)

(* d' is the lift (conorm) of the divisor d of l along j : l -> l', for an   *)
(* extension in which no place ramifies (constant field extensions over a    *)
(* perfect field): the multiplicity of d' at a place w of l' is that of d at *)
(* the place of l below w. In the manner of                                  *)
(* CURVE_BASE_CHANGE_TORSION_DESCENT_GEN (FLT/curvebctorsiongen.ml).         *)
let curve_divisor_lifts = new_definition
 `curve_divisor_lifts (k':C ring,l':D ring) (h':C->D) (l:B ring,j:B->D)
                      (d:(B->bool)frag) (d':(D->bool)frag) <=>
        d' IN group_carrier
               (free_abelian_group {w | curve_place (k',l') h' w}) /\
        !w. curve_place (k',l') h' w
            ==> dest_frag d' w =
                dest_frag d {y | y IN ring_carrier l /\ j y IN w}`;;

(* gk is a Kummer function of the class x of Pic0 at the level n: n d is the *)
(* divisor of gk for a divisor d in the class x.                             *)
let pic0_kummer_rep = new_definition
 `pic0_kummer_rep (n:num) (k:A ring,l:B ring) (h:A->B)
                  (x:(B->bool)frag->bool) (gk:B) <=>
        gk IN ring_carrier l /\ ~(gk = ring_0 l) /\
        ?d. d IN x /\
            !w. curve_place (k,l) h w
                ==> &n * dest_frag d w = curve_ord l w gk`;;

(* Two nonzero elements of a subfield fn of kf((t)) differ by a constant and *)
(* an n-th power (the same class in fn* / (kf* fn*^n)).                      *)
let kummer_equiv = new_definition
 `kummer_equiv (n:num)
               (kf:C ring,fn:(((1->num)->C)#((1->num)->C)->bool)ring)
               za zb <=>
        ?a b. a IN ring_carrier kf /\ ~(a = ring_0 kf) /\
              b IN ring_carrier fn /\ ~(b = ring_0 fn) /\
              za = ring_mul fn (laurent_const kf a)
                               (ring_mul fn (ring_pow fn b n) zb)`;;

(* The norm-free endomorphism of Pic0 of l for the subfield f0 of l: the     *)
(* number of the automorphisms of l over f0 minus their sum (an automorphism *)
(* acts on places by IMAGE, on divisors by frag_extend, on classes by        *)
(* IMAGE, as diamond_one_bar does).                                          *)
let galois_norm_free_end = new_definition
 `galois_norm_free_end (k:A ring,l:B ring) (h:A->B) (f0:B ring) =
        \x. group_mul (curve_pic0 (k,l) h)
              (group_pow (curve_pic0 (k,l) h) x
                 (CARD(group_carrier(galois_group (f0,l) I))))
              (group_inv (curve_pic0 (k,l) h)
                 (group_sum (curve_pic0 (k,l) h)
                    (group_carrier(galois_group (f0,l) I))
                    (\sg. IMAGE (frag_extend (frag_of o IMAGE sg)) x)))`;;

(* ------------------------------------------------------------------------- *)
(* Section 5. The local setting at q, data of torsion classes, rho.          *)
(* ------------------------------------------------------------------------- *)

(* The integral closure of Z_q in an algebraic extension c of Q_q through hq *)
(* (a valuation subring: PADIC_ALGEBRAIC_EXTENSION_VALUATION_SUBRING,        *)
(* FLT/localfield_l2g.ml).                                                   *)
let padic_integral_closure = new_definition
 `padic_integral_closure (q:num) (c:C ring) hq =
        {y | integral_element (padic_integer_ring q,c)
               (hq o padic_integer_inclusion q) y}`;;

(* K_r: the subfield of c generated by Q_q and the roots of unity of order   *)
(* q^r - 1 (the unramified extension of degree r).                           *)
let padic_unramified_subfield = new_definition
 `padic_unramified_subfield (q:num) (c:C ring) hq (r:num) =
        subfield_generated c
         (IMAGE hq (ring_carrier(padic_number_field q)) UNION
          {z | z IN ring_carrier c /\
               ring_pow c z (q EXP r - 1) = ring_1 c})`;;

(* The setting of the geometry at q: k algebraically closed and algebraic    *)
(* over Q through h; q exactly once in M and 5 <= M DIV q; c an              *)
(* algebraically closed algebraic extension of Q_q through hq; em an         *)
(* embedding of k into c; (v,m) the place of em (PADIC_EMBEDDING_PLACE);     *)
(* (kf,pr) the residue field of c with its residue map (onto).               *)
let g6_setting = new_definition
 `g6_setting (k:B ring,h:real->B) (M:num,q:num) (v:B->bool,m:B->bool)
             (c:C ring,hq) (em:B->C) (kf:D ring,pr:C->D) <=>
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
        5 <= M DIV q /\
        algebraically_closed_field c /\
        algebraic_extension (padic_number_field q,c) hq /\
        ring_monomorphism (k,c) em /\
        v = {x | x IN ring_carrier k /\
                 em x IN padic_integral_closure q c hq} /\
        maximal_ideal (subring_generated k v) m /\
        valuation_residue_map (c,padic_integral_closure q c hq) (kf,pr) /\
        IMAGE pr (padic_integral_closure q c hq) = ring_carrier kf`;;

(* The class y of jone k h M has the data (d,f) over the subfield kr of c at *)
(* the level n: d is a divisor of degree 0 of the function field of X_1(M)   *)
(* over kr with n d = div f, and the lift of d to the field over c is        *)
(* linearly equivalent to the lift along em of a divisor e of the class y.   *)
let jone_level_data = new_definition
 `jone_level_data (k:B ring,h:real->B) (c:C ring,em:B->C) (M:num) (n:num)
                  (kr:C ring) (y,d,f) <=>
        let f0 = x1_function_field_bar k h M
        and fc = x1_function_field_bar c (em o h) M
        and fk = x1_function_field_bar kr (em o h) M in
        y IN group_carrier(jone k h M) /\
        d IN group_carrier
              (free_abelian_group
                {w | curve_place (kr,fk) (laurent_const kr) w}) /\
        curve_divisor_degree (kr,fk) (laurent_const kr) d = &0 /\
        f IN ring_carrier fk /\ ~(f = ring_0 fk) /\
        (!w. curve_place (kr,fk) (laurent_const kr) w
             ==> &n * dest_frag d w = curve_ord fk w f) /\
        ?e dc ec u.
           e IN y /\
           curve_divisor_lifts (c,fc) (laurent_const c)
             (fk,laurent_coeffmap (kr,c) I) d dc /\
           curve_divisor_lifts (c,fc) (laurent_const c)
             (f0,laurent_coeffmap (k,c) em) e ec /\
           u IN ring_carrier fc /\ ~(u = ring_0 fc) /\
           !w. curve_place (c,fc) (laurent_const c) w
               ==> dest_frag dc w = dest_frag ec w + curve_ord fc w u`;;

(* A vertical valuation of the subfield fn of k((t)) for the valuation ring  *)
(* w of k and the element jf: a valuation ring vw of fn over w in which      *)
(* every polynomial in jf over w with a unit coefficient is a unit (the      *)
(* valuation rings of fn over the Gauss valuation of k(jf): discrete when fn *)
(* is finite over k(jf); for the two-chart model at jf these are the         *)
(* localizations of the chart algebras at the minimal primes of the special  *)
(* fibre). The Gauss ring is one of them                                     *)
(* (EXISTS_GAUSS_VALUATION_SUBRING_QEXP_FUNCTION_FIELD_C).                   *)
let vertical_valuation = new_definition
 `vertical_valuation (k:A ring,w:A->bool)
                     (fn:(((1->num)->A)#((1->num)->A)->bool)ring) jf vw <=>
        valuation_subring fn vw /\
        (!a. a IN w ==> laurent_const k a IN vw) /\
        (!a. a IN valuation_nonunits k w
             ==> laurent_const k a IN valuation_nonunits fn vw) /\
        (!p. p IN ring_carrier(poly_ring k (:1)) /\
             (!n. coeff n p IN w) /\
             (?n. ~(coeff n p IN valuation_nonunits k w))
             ==> poly_extend (k,laurent_field k) (laurent_const k)
                   (\i:1. jf) p IN vw /\
                 ring_inv fn
                  (poly_extend (k,laurent_field k) (laurent_const k)
                    (\i:1. jf) p) IN vw)`;;

(* f is a unit at every vertical valuation, and at every vertical valuation  *)
(* other than the Gauss ring its residue is a constant times an n-th power:  *)
(* f = ct ps^n modulo the nonunits, ps a unit, ct with a residue algebraic   *)
(* over the residue field of w (a polynomial p over w with a unit            *)
(* coefficient has p(ct) among the nonunits).                                *)
let vertical_kummer_trivial = new_definition
 `vertical_kummer_trivial (n:num) (k:A ring,w:A->bool)
                          (fn:(((1->num)->A)#((1->num)->A)->bool)ring)
                          jf f <=>
        (!vw. vertical_valuation (k,w) fn jf vw
              ==> f IN vw /\ ring_inv fn f IN vw) /\
        (!vw. vertical_valuation (k,w) fn jf vw /\
              ~(vw = laurent_gauss_ring (k,w) fn)
              ==> ?ps ct p.
                    ps IN vw /\ ring_inv fn ps IN vw /\ ct IN vw /\
                    p IN ring_carrier(poly_ring k (:1)) /\
                    (!i. coeff i p IN w) /\
                    (?i. ~(coeff i p IN valuation_nonunits k w)) /\
                    poly_extend (k,fn) (laurent_const k) (\i:1. ct) p IN
                    valuation_nonunits fn vw /\
                    ring_sub fn f (ring_mul fn ct (ring_pow fn ps n)) IN
                    valuation_nonunits fn vw)`;;

(* rho as a relation: gr is a Kummer residue of the class y at the level n:  *)
(* y has data (d,f) over some K_r with f a unit of the Gauss ring of the     *)
(* function field over K_r, and gr is the residue of f in kf((t)).           *)
let g6_rho = new_definition
 `g6_rho (k:B ring,h:real->B) (M:num,q:num) (c:C ring,hq) (em:B->C)
         (kf:D ring,pr:C->D) (n:num) y gr <=>
        ?r d f.
          0 < r /\
          let kr = padic_unramified_subfield q c hq r in
          let wr = padic_integral_closure q c hq INTER ring_carrier kr
          and fk = x1_function_field_bar kr (em o h) M in
          jone_level_data (k,h) (c,em) M n kr (y,d,f) /\
          f IN laurent_gauss_ring (kr,wr) fk /\
          ring_inv fk f IN laurent_gauss_ring (kr,wr) fk /\
          gr = laurent_gauss_residue (kr,wr) (kf,pr) f`;;

(* The same with f trivial at the other vertical valuations (the classes on  *)
(* which T_q is computed).                                                   *)
let g6_rho_good = new_definition
 `g6_rho_good (k:B ring,h:real->B) (M:num,q:num) (c:C ring,hq) (em:B->C)
              (kf:D ring,pr:C->D) (n:num) y gr <=>
        ?r d f.
          0 < r /\
          let kr = padic_unramified_subfield q c hq r in
          let wr = padic_integral_closure q c hq INTER ring_carrier kr
          and fk = x1_function_field_bar kr (em o h) M in
          jone_level_data (k,h) (c,em) M n kr (y,d,f) /\
          f IN laurent_gauss_ring (kr,wr) fk /\
          ring_inv fk f IN laurent_gauss_ring (kr,wr) fk /\
          vertical_kummer_trivial n (kr,wr) fk (modular_jq kr) f /\
          gr = laurent_gauss_residue (kr,wr) (kf,pr) f`;;

the_interface := mg_g6_defs_saved_interface;;
type_invention_error := mg_g6_defs_saved_tie0;;
