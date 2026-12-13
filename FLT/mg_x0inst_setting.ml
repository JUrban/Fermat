(* ========================================================================= *)
(* THE SETTING OF THE TORSION OF J_0(N q) AT A PRIME q NOT DIVIDING N.       *)
(*                                                                           *)
(* k0 is an algebraic closure of the rationals (through hq), (v,m) a         *)
(* valuation ring of k0 with its maximal ideal over the prime q, N a level   *)
(* prime to q. The statements on the torsion of J_0(N q) at q are proved     *)
(* for ONE set of data of the reduction, collected in a predicate:           *)
(*                                                                           *)
(*  - x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1   *)
(*    w2 r2 mm adom t1 t2 qe wd xs: (k,red) is a residue field of v and abv  *)
(*    an absolute value with unit ball v; sp is a place specialization that  *)
(*    reduces divisors and has coordinates; the function field of X_0(N q)   *)
(*    over k0 is a covering by two charts (w1,iota o r1), (w2,iota o r2)     *)
(*    with the annuli adom e over the supersingular places xs e, e < mm, of  *)
(*    widths wd e, moduli qe e = q^(wd e) and parameters t1 e, t2 e, the     *)
(*    first fixed by the inertia group (the conclusion of                    *)
(*    X0NQ_COVERING_PARAMETERS for these witnesses); and the function field  *)
(*    of X_0(N) is a covering by one chart, the localized modular ring, AT   *)
(*    THE SAME PLACE MAP sp.                                                 *)
(*  - X0NQ_COVERING_PARAMETERS_ONE_SP: the covering by two charts with its   *)
(*    parameters at a place map with the two laws (the proof of              *)
(*    X0NQ_COVERING_PARAMETERS at the model whose place map has them).       *)
(*  - X0NQ_COVERING_ONE_AT: the covering of X_0(N) by one chart at a place   *)
(*    specialization with the two laws (X0N_COVERING_ONE_OF_LAWS with the    *)
(*    degree over k(j) and the genus of the level N).                        *)
(*  - X0NQ_JOIN_SETTING_EXISTS: such data exist, with the residue field on   *)
(*    the cosets of m; X0NQ_JOIN_SETTING_EXISTS_UNFOLDED: the same with the  *)
(*    predicate unfolded.                                                    *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0inst_setting_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_group_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_cover.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_attach.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_tf.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_torsion.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0inst_descent.ml";;
type_invention_error := false;;
needs "FLT/mg_abv_exists.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_comp.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_lift.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_auto_toric.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/jzerofixfield.ml";;
type_invention_error := false;;
needs "FLT/jzeromtorsionlevel.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/jzerocuspdiv.ml";;
type_invention_error := false;;
needs "FLT/eiskernelkills.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mg_x0model_assembly.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_cover_one.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_one_count.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_onesp.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_cusps.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_crossing_cover.ml";;
type_invention_error := false;;
needs "FLT/mg_x0ss_cards.ml";;
type_invention_error := false;;
needs "FLT/mg_genus_ssplaces.ml";;
type_invention_error := false;;
needs "FLT/mg_genus_level.ml";;
type_invention_error := false;;
needs "FLT/mg_genus_equation.ml";;
type_invention_error := false;;
needs "FLT/modcurve_relfinrankpsi.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fullcpsi.ml";;
type_invention_error := true;;

let mg_x0inst_setting_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* THE SETTING.                                                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The data of the reduction of X_0(N q) and of X_0(N) at q: the antecedent  *)
(* and the conclusion of X0NQ_COVERING_PARAMETERS for given witnesses, the   *)
(* two laws of the place map (it reduces divisors and has coordinates) and   *)
(* the covering of X_0(N) by one chart at that place map.                    *)
(* ------------------------------------------------------------------------- *)

let x0nq_join_setting = new_definition
 `x0nq_join_setting (k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
        (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
        (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) redbar iota
        w1 r1 w2 r2
         mm adom t1 t2 qe wd xs <=>
    field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        ~(q divides N) /\
    valuation_lies_over k0 (v,m) q /\
    field k /\ ring_homomorphism(subring_generated k0 v,k) red /\
    IMAGE red v = ring_carrier k /\
    (!a. a IN v ==> (red a = ring_0 k <=>
                     a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
    absolute_value k0 abv /\ (!a. a IN ring_carrier k0 ==> (a IN v <=> abv a
        <= &1)) /\
          place_spec_reduces_divisors k k0 hq N v red sp /\
          place_spec_has_coordinates k k0 hq N v red sp /\
          place_specialization k k0 hq N q v m red sp sppic /\
          prolongation_tuple k k0 hq q N v red (k,red)
              (redbar,iota,(w1,r1),(w2,r2)) /\
          curve_two_component_covering (k0,modular_function_field_bar k0 hq
              (N * q)) (laurent_const k0)
            (v,abv,ring_of_num k0 q) (x0_function_field k N,laurent_const k
                o red)
            (w1,iota o r1) (({U | curve_place (k0,modular_function_field_bar
                k0 hq (N * q)) (laurent_const k0) U /\ place_spec_strict_fst
                k k0 hq N q sp U} UNION x0nq_fixed_dom_fst k k0 hq N q v red
                sp (ss_places q N k)),ss_places q N k,(place_spec_reduce_fst
                k0 hq N q sp))
            (w2,iota o r2) (({U | curve_place (k0,modular_function_field_bar
                k0 hq (N * q)) (laurent_const k0) U /\ place_spec_strict_snd
                k k0 hq N q sp U} UNION x0nq_fixed_dom_snd k k0 hq N q v red
                sp (ss_places q N k)),ss_places q N k,(place_spec_reduce_snd
                k0 hq N q sp))
            mm (adom,t1,t2,qe,wd)
            (xs,(\e. IMAGE (FST(arith_frob_c k q N)) (xs e))) /\
          (!e. e < mm
               ==> adom e = {W | curve_place (k0,modular_function_field_bar
                   k0 hq (N * q)) (laurent_const k0) W /\
                   place_spec_reduce_fst k0 hq N q sp W = xs e} /\
                   wd e = place_width_char k q N (xs e)) /\
          (!e. e < mm
               ==> qe e = ring_pow k0 (ring_of_num k0 q) (wd e)) /\
          (!e. e < mm
               ==> ?Kf x un.
                    Kf subfield_of k0 /\
                    (!s z. s IN group_carrier
                                 (inertia_group(rational_field,k0) hq
                                    (subring_generated k0 v) m) /\
                           z IN Kf
                           ==> s z = z) /\
                    prolong_tuple_node_coordinates k k0 hq q N sp k
                      (redbar,iota,(w1,r1),(w2,r2)) Kf (xs e) (x,t1 e) /\
                    ring_unit
                     (subring_generated
                       (modular_function_field_bar k0 hq (N * q))
                       (prolong_tuple_node_integers_over k0 hq q N sp
                          w1 w2 Kf (xs e))) un /\
                    ring_mul (modular_function_field_bar k0 hq (N * q))
                      x (t1 e) =
                    ring_mul (modular_function_field_bar k0 hq (N * q))
                     (ring_pow
                       (modular_function_field_bar k0 hq (N * q))
                       (laurent_const k0 (ring_of_num k0 q)) (wd e)) un /\
                    t2 e =
                    ring_mul (modular_function_field_bar k0 hq (N * q))
                     x (ring_inv
                         (modular_function_field_bar k0 hq (N * q))
                         un)) /\
          (!e sg. e < mm /\
                  sg IN group_carrier
                         (inertia_group(rational_field,k0) hq
                            (subring_generated k0 v) m)
                  ==> laurent_coeffmap (k0,k0) sg (t1 e) = t1 e) /\
          curve_one_component_covering
            (k0,modular_function_field_bar k0 hq N) (laurent_const k0)
            (v,abv) (x0_function_field k N,laurent_const k o red)
            (modular_localized (k0,k) v red N,
             modular_red_loc_hom (k0,k) v red N)
            ({W | curve_place (k0,modular_function_field_bar k0 hq N)
                              (laurent_const k0) W},sp)`;;

(* ------------------------------------------------------------------------- *)
(* The good classes of J_0(N q) (the classes with an admissible divisor) and *)
(* the pair of classes of the residue curve of the specialization of a good  *)
(* class, for the covering of the setting.                                   *)
(* ------------------------------------------------------------------------- *)

let x0nq_cover_good = new_definition
 `x0nq_cover_good (k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) =
   curve_cover_good_class
     (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) v
     (x0_function_field k N,laurent_const k o red)
     ({U | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                       (laurent_const k0) U /\
           place_spec_strict_fst k k0 hq N q sp U} UNION
      x0nq_fixed_dom_fst k k0 hq N q v red sp (ss_places q N k),
      place_spec_reduce_fst k0 hq N q sp)
     ({U | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                       (laurent_const k0) U /\
           place_spec_strict_snd k k0 hq N q sp U} UNION
      x0nq_fixed_dom_snd k k0 hq N q v red sp (ss_places q N k),
      place_spec_reduce_snd k0 hq N q sp)`;;

let x0nq_cover_pair = new_definition
 `x0nq_cover_pair (k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) mm xs x =
   curve_glued_to_pic0_pair
     (subfield_generated (x0_function_field k N)
        (IMAGE (laurent_const k o red) v),x0_function_field k N) I
     (curve_cover_nodes mm (xs,(\e. IMAGE (FST(arith_frob_c k q N)) (xs e))))
     (curve_cover_sp
        (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) v
        (x0_function_field k N,laurent_const k o red)
        ({U | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                          (laurent_const k0) U /\
              place_spec_strict_fst k k0 hq N q sp U} UNION
         x0nq_fixed_dom_fst k k0 hq N q v red sp (ss_places q N k),
         place_spec_reduce_fst k0 hq N q sp)
        ({U | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                          (laurent_const k0) U /\
              place_spec_strict_snd k k0 hq N q sp U} UNION
         x0nq_fixed_dom_snd k k0 hq N q v red sp (ss_places q N k),
         place_spec_reduce_snd k0 hq N q sp)
        (curve_cover_nodes mm
           (xs,(\e. IMAGE (FST(arith_frob_c k q N)) (xs e)))) x)`;;

(* ------------------------------------------------------------------------- *)
(* The finite part fin n: for n prime to q the classes x of J_0(N q) such    *)
(* that t x is good and killed by n for every t of the Hecke algebra (the    *)
(* largest part of the good classes killed by n that the Hecke algebra       *)
(* keeps); the trivial group otherwise. The toric part toric n: the classes  *)
(* of fin n whose specialization has the trivial pair of classes of the      *)
(* residue curve.                                                            *)
(* ------------------------------------------------------------------------- *)

let x0nq_fin = new_definition
 `x0nq_fin (k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) n =
   if coprime(n,q)
   then {x | x IN group_carrier(jzero k0 hq (N * q)) /\
             !t. t IN ring_carrier hecke_alg
                 ==> x0nq_cover_good k k0 hq N q v red sp
                       (hecke_module_bar k0 hq (N * q) t x) /\
                     group_pow (jzero k0 hq (N * q))
                       (hecke_module_bar k0 hq (N * q) t x) n =
                     group_id (jzero k0 hq (N * q))}
   else {group_id (jzero k0 hq (N * q))}`;;

let x0nq_toric = new_definition
 `x0nq_toric (k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) mm xs n =
   if coprime(n,q)
   then {x | x IN x0nq_fin k k0 hq N q v red sp n /\
             x0nq_cover_pair k k0 hq N q v red sp mm xs x =
             (group_id
               (curve_pic0
                 (subfield_generated (x0_function_field k N)
                    (IMAGE (laurent_const k o red) v),x0_function_field k N)
                 I),
              group_id
               (curve_pic0
                 (subfield_generated (x0_function_field k N)
                    (IMAGE (laurent_const k o red) v),x0_function_field k N)
                 I))}
   else {group_id (jzero k0 hq (N * q))}`;;

(* ------------------------------------------------------------------------- *)
(* The map abq n from fin n into J_0(N) x J_0(N): the two classes of the     *)
(* pair of the specialization, each lifted to the class of J_0(N) killed by  *)
(* n with that specialization (the specialization of the covering of X_0(N)  *)
(* by one chart is one to one and onto on the classes killed by n, n prime   *)
(* to q).                                                                    *)
(* ------------------------------------------------------------------------- *)

let x0nq_lift = new_definition
 `x0nq_lift (k0:B ring) (hq:real->B) N
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) n a =
   @y. y IN group_carrier(jzero k0 hq N) /\
       group_pow (jzero k0 hq N) y n = group_id (jzero k0 hq N) /\
       curve_chart_sp
        ({W | curve_place (k0,modular_function_field_bar k0 hq N)
                          (laurent_const k0) W},sp) y = a`;;

let x0nq_abq = new_definition
 `x0nq_abq (k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) mm xs n x =
   (x0nq_lift k0 hq N sp n
      (FST(x0nq_cover_pair k k0 hq N q v red sp mm xs x)),
    x0nq_lift k0 hq N sp n
      (SND(x0nq_cover_pair k k0 hq N q v red sp mm xs x)))`;;

(* ------------------------------------------------------------------------- *)
(* Two abbreviations for the statements on abq: Pic0 of the residue curve    *)
(* of X_0(N) (over its constants, the residue field of v) and the            *)
(* specialization map of the covering of X_0(N) by one chart.                *)
(* ------------------------------------------------------------------------- *)

let x0nq_res_pic0 = new_definition
 `x0nq_res_pic0 (k:A ring) N (v:B->bool) (red:B->A) =
   curve_pic0
    (subfield_generated (x0_function_field k N)
       (IMAGE (laurent_const k o red) v),x0_function_field k N) I`;;

let x0nq_chart_sp = new_definition
 `x0nq_chart_sp (k0:B ring) (hq:real->B) N
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) =
   curve_chart_sp
    ({W | curve_place (k0,modular_function_field_bar k0 hq N)
                      (laurent_const k0) W},sp)`;;

(* ------------------------------------------------------------------------- *)
(* A goal "setting ==> p" becomes p with the clauses of the setting as       *)
(* labelled assumptions: the base (fk0 ac alg pq nz nd vl fk hr im ker), the *)
(* absolute value (av ub), the two laws of the place map (rdv hco), the      *)
(* place specialization and the tuple (ps pt), the covering by two charts    *)
(* (cov), its annuli and widths (adm), moduli (qem), node coordinates (nco)  *)
(* and the clause on inertia (inf), and the covering by one chart (one).     *)
(* ------------------------------------------------------------------------- *)

let (X0NQ_JOIN_SETTING_TAC:tactic) =
  GEN_REWRITE_TAC LAND_CONV [x0nq_join_setting] THEN
  INTRO_TAC "fk0 ac alg pq nz nd vl fk hr im ker av ub rdv hco ps pt cov \
             adm qem nco inf one";;

(* The same clauses removed from the assumptions again (after a step that    *)
(* needed them).                                                             *)

let (X0NQ_JOIN_SETTING_CLOSE_TAC:tactic) =
  MAP_EVERY (fun l -> REMOVE_THEN l (K ALL_TAC))
   ["fk0"; "ac"; "alg"; "pq"; "nz"; "nd"; "vl"; "fk"; "hr"; "im"; "ker";
    "av"; "ub"; "rdv"; "hco"; "ps"; "pt"; "cov"; "adm"; "qem"; "nco"; "inf";
    "one"];;

(* A theorem "!x1 .. xn. a /\ b ==> c" in the form "!x1 .. xn. a ==> b ==>   *)
(* c": MATCH_MP with a theorem for a then instantiates the variables of a    *)
(* and leaves the others quantified in their order.                          *)

let mg_x8c_curry (th:thm) : thm =
  let avs = fst(strip_forall(concl th)) in
  GENL avs (MATCH_MP (TAUT `(a /\ b ==> c) ==> a ==> b ==> c`)
                     (SPECL avs th));;

(* ========================================================================= *)
(* THE TWO COVERINGS AT ONE PLACE MAP.                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* X_0(N q) at a prime q not dividing N is a covering by two charts with its *)
(* parameters, as in X0NQ_COVERING_PARAMETERS, at a place map that reduces   *)
(* divisors and has coordinates: the same proof at the model whose place map *)
(* has the two laws.                                                         *)
(* ------------------------------------------------------------------------- *)

let X0NQ_COVERING_PARAMETERS_ONE_SP = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv.
    field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        ~(q divides N) /\
    valuation_lies_over k0 (v,m) q /\
    field k /\ ring_homomorphism(subring_generated k0 v,k) red /\
    IMAGE red v = ring_carrier k /\
    (!a. a IN v ==> (red a = ring_0 k <=>
                     a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
    absolute_value k0 abv /\ (!a. a IN ring_carrier k0 ==> (a IN v <=> abv a
        <= &1))
    ==> ?(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
        (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
        (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) redbar iota
        w1 r1 w2 r2
         mm adom t1 t2 qe wd xs.
          place_spec_reduces_divisors k k0 hq N v red sp /\
          place_spec_has_coordinates k k0 hq N v red sp /\
          place_specialization k k0 hq N q v m red sp sppic /\
          prolongation_tuple k k0 hq q N v red (k,red)
              (redbar,iota,(w1,r1),(w2,r2)) /\
          curve_two_component_covering (k0,modular_function_field_bar k0 hq
              (N * q)) (laurent_const k0)
            (v,abv,ring_of_num k0 q) (x0_function_field k N,laurent_const k
                o red)
            (w1,iota o r1) (({U | curve_place (k0,modular_function_field_bar
                k0 hq (N * q)) (laurent_const k0) U /\ place_spec_strict_fst
                k k0 hq N q sp U} UNION x0nq_fixed_dom_fst k k0 hq N q v red
                sp (ss_places q N k)),ss_places q N k,(place_spec_reduce_fst
                k0 hq N q sp))
            (w2,iota o r2) (({U | curve_place (k0,modular_function_field_bar
                k0 hq (N * q)) (laurent_const k0) U /\ place_spec_strict_snd
                k k0 hq N q sp U} UNION x0nq_fixed_dom_snd k k0 hq N q v red
                sp (ss_places q N k)),ss_places q N k,(place_spec_reduce_snd
                k0 hq N q sp))
            mm (adom,t1,t2,qe,wd)
            (xs,(\e. IMAGE (FST(arith_frob_c k q N)) (xs e))) /\
          (!e. e < mm
               ==> adom e = {W | curve_place (k0,modular_function_field_bar
                   k0 hq (N * q)) (laurent_const k0) W /\
                   place_spec_reduce_fst k0 hq N q sp W = xs e} /\
                   wd e = place_width_char k q N (xs e)) /\
          (!e. e < mm
               ==> qe e = ring_pow k0 (ring_of_num k0 q) (wd e)) /\
          (!e. e < mm
               ==> ?Kf x un.
                    Kf subfield_of k0 /\
                    (!s z. s IN group_carrier
                                 (inertia_group(rational_field,k0) hq
                                    (subring_generated k0 v) m) /\
                           z IN Kf
                           ==> s z = z) /\
                    prolong_tuple_node_coordinates k k0 hq q N sp k
                      (redbar,iota,(w1,r1),(w2,r2)) Kf (xs e) (x,t1 e) /\
                    ring_unit
                     (subring_generated
                       (modular_function_field_bar k0 hq (N * q))
                       (prolong_tuple_node_integers_over k0 hq q N sp
                          w1 w2 Kf (xs e))) un /\
                    ring_mul (modular_function_field_bar k0 hq (N * q))
                      x (t1 e) =
                    ring_mul (modular_function_field_bar k0 hq (N * q))
                     (ring_pow
                       (modular_function_field_bar k0 hq (N * q))
                       (laurent_const k0 (ring_of_num k0 q)) (wd e)) un /\
                    t2 e =
                    ring_mul (modular_function_field_bar k0 hq (N * q))
                     x (ring_inv
                         (modular_function_field_bar k0 hq (N * q))
                         un)) /\
          (!e sg. e < mm /\
                  sg IN group_carrier
                         (inertia_group(rational_field,k0) hq
                            (subring_generated k0 v) m)
                  ==> laurent_coeffmap (k0,k0) sg (t1 e) = t1 e)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ac alg pq nz nd vl fk hr im ker av ub" THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `v:B->bool`;
                 `m:B->bool`; `red:B->A`] X0NQ_COVER_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "vs qv qnz qni ch ack pf un" THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  (LABEL_TAC "hh") THENL
   [ASM_SMT_TAC[algebraic_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    HECKE_INPUTS_ALL_TRANSPOSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ha")
   (CONJUNCTS_THEN2 (LABEL_TAC "hb") (K ALL_TAC))) THEN
  SUBGOAL_THEN `FINITE(ss_places q N (k:A ring))` (LABEL_TAC "fin") THENL
   [MATCH_MP_TAC SS_PLACES_FINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ss_places q N (k:A ring) = {})` (LABEL_TAC "ne") THENL
   [MATCH_MP_TAC SS_PLACES_NONEMPTY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN ss_places q N (k:A ring)
        ==> IMAGE (FST(arith_frob_c k q N)) w IN ss_places q N k`
  (LABEL_TAC "fr1") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ARITH_FROB_C_SMUL_MEM_SS_PLACES THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN ss_places q N (k:A ring)
        ==> IMAGE (FST(arith_frob_c k q N))
                  (IMAGE (FST(arith_frob_c k q N)) w) = w`
  (LABEL_TAC "fr2") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC X0_SS_PLACES_FROB_SQ_FIXED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the model and its charts *)
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xf("ss_places",[Xv "q"; Xv "N"; Xv "k"])] X0NQ_EXISTS_MODEL_ONE_SP THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN
   (CONJUNCTS_THEN2 (LABEL_TAC "ps") (CONJUNCTS_THEN2 (LABEL_TAC "pt")
    (CONJUNCTS_THEN2 (LABEL_TAC "mo") (CONJUNCTS_THEN2 (LABEL_TAC "rl")
     (CONJUNCTS_THEN2 (LABEL_TAC "nv") (CONJUNCTS_THEN2 (LABEL_TAC "ol")
      (fun th -> LABEL_TAC "two"
         (EQ_MP (SYM(ISPEC (concl th) I_THM)) th))))))))) THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "sp"; Xv "sppic"; Xv "k"; Xv "red"; Xv "redbar"; Xv "iota"; Xv "w1";
    Xv "r1"; Xv "w2"; Xv "r2"; Xf("ss_places",[Xv "q"; Xv "N"; Xv "k"])]
   X0NQ_FULL_CHARTS_EXPLICIT THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN
   (CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2 (LABEL_TAC "c2")
    (CONJUNCTS_THEN2 (LABEL_TAC "dd1") (CONJUNCTS_THEN2 (LABEL_TAC "dd2")
     (CONJUNCTS_THEN2 (LABEL_TAC "part") (K ALL_TAC)))))) THEN
  (* the residue curve *)
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "red"; Xv "w1";
    Xf("o",[Xv "iota"; Xv "r1"])] X0NQ_COVER_RESIDUE_CURVE THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [USE_THEN "c1" (MP_TAC o GEN_REWRITE_RULE I [component_chart]) THEN
    SIMP_TAC[];
    INTRO_TAC "rc1 rc2 rc3"] THEN
  (* the supersingular places in a row *)
  MG_X8_SPECL_TAC
   [Xf("ss_places",[Xv "q"; Xv "N"; Xv "k"]);
    Xf("CARD",[Xf("ss_places",[Xv "q"; Xv "N"; Xv "k"])])] HAS_SIZE_INDEX THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `xs:num->(((1->num)->A)#((1->num)->A)->bool)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "xin") (LABEL_TAC "xun"))) THEN
  (* the annuli, one for every e *)
  USE_THEN "xin" (fun xin -> W(fun gl ->
    let args = map (mg_x8_term gl)
     [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
      Xv "sp"; Xv "sppic"; Xv "redbar"; Xv "iota"; Xv "w1"; Xv "r1";
      Xv "w2"; Xv "r2"; Xv "abv"] in
    let xe = mk_comb(mg_x8_term gl (Xv "xs"),`e:num`) in
    let th = ISPECL (args @ [xe]) X0NQ_COVER_ANNULUS_NAMED_OF_CROSSING in
    let lt = `e < CARD(ss_places q N (k:A ring))` in
    MP_TAC(GEN `e:num` (DISCH lt
      (CONV_RULE(LAND_CONV(REWRITE_CONV[UNDISCH(SPEC `e:num` xin)]))
        th))))) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV(REWRITE_CONV[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `adom:num->((((1->num)->B)#((1->num)->B)->bool)->bool)->bool`
   (X_CHOOSE_THEN `t1:num->((1->num)->B)#((1->num)->B)->bool`
    (X_CHOOSE_THEN `t2:num->((1->num)->B)#((1->num)->B)->bool`
     (X_CHOOSE_THEN `qe:num->B` (LABEL_TAC "ann"))))) THEN
  W(fun gl -> MAP_EVERY EXISTS_TAC (map (mg_x8_term gl)
     [Xv "sp"; Xv "sppic"; Xv "redbar"; Xv "iota"; Xv "w1"; Xv "r1";
      Xv "w2"; Xv "r2";
      Xf("CARD",[Xf("ss_places",[Xv "q"; Xv "N"; Xv "k"])]);
      Xv "adom"; Xv "t1"; Xv "t2"; Xv "qe";
      Xt `\e:num. place_width_char (k:A ring) q N (xs e)`; Xv "xs"])) THEN
  ASM_REWRITE_TAC[] THEN
  (* the covering and the clause on adom, wd; then the three new clauses *)
  USE_THEN "two" (fun th -> REWRITE_TAC[REWRITE_RULE[I_THM] th]) THEN
  GEN_REWRITE_TAC I [CONJ_ASSOC] THEN CONJ_TAC THENL
   [
  (* the base, the genus equation, the enumeration *)
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (k0:B ring,modular_function_field_bar k0 hq (N * q))
      (laurent_const k0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_over (k0:B ring,modular_function_field_bar k0 hq (N * q))
      (laurent_const k0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_OVER_MODULAR_FUNCTION_FIELD_BAR THEN
    ASM_REWRITE_TAC[MULT_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_extension
      (k0:B ring,modular_function_field_bar k0 hq (N * q)) (laurent_const k0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
      MODULAR_FUNCTION_FIELD_BAR_TRANSCENDENTAL_FINITE) THEN
    ASM_REWRITE_TAC[MULT_EQ_0; transcendental_over] THEN STRIP_TAC THEN
    MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
    EXISTS_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_genus (k0:B ring,modular_function_field_bar k0 hq (N * q))
                (laurent_const k0) + 1 =
    2 * curve_genus (k:A ring,x0_function_field k N) (laurent_const k) +
    CARD(ss_places q N k)`
  (LABEL_TAC "ge") THENL
   [MATCH_MP_TAC GENUS_MODULAR_FUNCTION_FIELD_BAR_MUL_ADD_ONE_EQ_OF_SS_PLACES
     THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `0 < CARD(ss_places q N (k:A ring))` (LABEL_TAC "mpos") THENL
   [ASM_SIMP_TAC[CARD_EQ_0; ARITH_RULE `0 < n <=> ~(n = 0)`]; ALL_TAC] THEN
  USE_THEN "xun" (LABEL_TAC "xu2" o REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
  SUBGOAL_THEN
   `(!x. x IN ss_places q N (k:A ring)
         ==> ?e. e < CARD(ss_places q N k) /\ xs e = x) /\
    (!e e'. e < CARD(ss_places q N (k:A ring)) /\
            e' < CARD(ss_places q N k) /\ xs e = xs e'
            ==> e = e')`
  (CONJUNCTS_THEN2 (LABEL_TAC "xsur") (LABEL_TAC "xinj")) THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  (* the annulus e is the set of the places over xs e *)
  SUBGOAL_THEN
   `!e W. e < CARD(ss_places q N (k:A ring))
          ==> (W IN adom e <=>
               curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                           (laurent_const k0) W /\
               place_spec_reduce_fst k0 hq N q sp W =
               (xs:num->(((1->num)->A)#((1->num)->A)->bool)->bool) e)`
  (LABEL_TAC "adm") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun lt -> USE_THEN "ann" (fun th ->
      REWRITE_TAC[last(CONJUNCTS(MATCH_MP th lt))])) THEN
    EQ_TAC THENL [SIMP_TAC[]; STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
    USE_THEN "part" (fun th -> W(fun gl ->
      MP_TAC(REWRITE_RULE[IN_UNION; IN_ELIM_THM]
        (SPEC (mg_x8_term gl (Xv "W")) th)))) THEN
    ASM_SIMP_TAC[] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    FIRST_ASSUM(fun lt -> USE_THEN "adm" (fun th ->
      REWRITE_TAC[MATCH_MP th lt]))] THEN
  (* the clauses of the covering *)
  REWRITE_TAC[curve_two_component_covering] THEN
  ASM_REWRITE_TAC[component_chart_discs] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["fr1"; "fr2"; "xsur"] THEN
    MESON_TAC[];
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["fr2"; "xin"; "xinj"] THEN
    MESON_TAC[];
    (* every place lies in exactly one of the two domains and the annuli *)
    X_GEN_TAC `P:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    DISCH_TAC THEN
    FIRST_ASSUM(fun cp -> USE_THEN "part" (fun th ->
      MP_TAC(MATCH_MP th cp))) THEN
    MATCH_MP_TAC(TAUT
     `(a ==> a') /\ (b ==> b') /\ (c ==> c')
      ==> a \/ b \/ c ==> a' \/ b' \/ c'`) THEN
    REPEAT CONJ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [X_GEN_TAC `e:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[];
      X_GEN_TAC `e:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[];
      FIRST_ASSUM(fun m -> USE_THEN "xsur" (fun th ->
        MP_TAC(MATCH_MP th m))) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:num` THEN
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_neg o concl))) THEN
        ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN CONV_TAC TAUT;
        REPEAT STRIP_TAC THEN USE_THEN "xinj" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]]];
    (* the annuli *)
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun lt -> USE_THEN "ann" (fun th ->
      MP_TAC(MATCH_MP th lt))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "uu") (CONJUNCTS_THEN2 (LABEL_TAC "at1")
       (CONJUNCTS_THEN2 (LABEL_TAC "at2") (K ALL_TAC)))))))) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "at1" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      USE_THEN "at2" MATCH_MP_TAC THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* the modulus *)
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun lt -> USE_THEN "ann" (fun th ->
      ACCEPT_TAC(el 7 (CONJUNCTS(MATCH_MP th lt)))));
    (* the node coordinates *)
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun lt -> USE_THEN "ann" (fun th ->
      ACCEPT_TAC(el 8 (CONJUNCTS(MATCH_MP th lt)))));
    (* inertia fixes the first parameter *)
    MAP_EVERY X_GEN_TAC [`e:num`; `sg:B->B`] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun lt -> USE_THEN "ann" (fun th ->
      MP_TAC(el 8 (CONJUNCTS(MATCH_MP th lt))))) THEN
    DISCH_THEN(X_CHOOSE_THEN `Kf:B->bool` (X_CHOOSE_THEN
      `x:((1->num)->B)#((1->num)->B)->bool` (X_CHOOSE_THEN
      `un:((1->num)->B)#((1->num)->B)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fixk")
        (CONJUNCTS_THEN2 (LABEL_TAC "nco") (K ALL_TAC))))))) THEN
    SUBGOAL_THEN
     `sg IN group_carrier(galois_group (rational_field,k0) (hq:real->B))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `sg IN group_carrier
               (inertia_group(rational_field,k0) (hq:real->B)
                  (subring_generated k0 v) m)` THEN
      REWRITE_TAC[inertia_group] THEN
      MATCH_ACCEPT_TAC(REWRITE_RULE[SUBSET]
        GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET);
      ALL_TAC] THEN
    USE_THEN "nco" (MP_TAC o
      GEN_REWRITE_RULE I [PROLONG_TUPLE_NODE_COORDINATES]) THEN
    REWRITE_TAC[PROLONG_TUPLE_NODE_INTEGERS_OVER; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC X0NQ_ORBIT_FUNCTION THEN
    MAP_EVERY EXISTS_TAC [`hq:real->B`; `N:num`; `q:num`; `Kf:B->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN USE_THEN "fixk" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* X_0(N) at a prime q not dividing N is a covering by one chart, the        *)
(* localized modular ring with the reduction of coefficients, at every place *)
(* specialization that reduces divisors and has coordinates. The proof reads *)
(* the degree of the function field of the level N over k(j) in              *)
(* characteristic q                                                          *)
(* (RELFINRANK_ADJOIN_JQMODC_MODULAR_FUNCTION_FIELDC_EQ_DEDEKIND_PSI of      *)
(* FLT/modcurve_relfinrankpsi.ml) and the equality of its genus with         *)
(* the genus of the function field of the level N over the algebraic closure *)
(* of the rationals (X0_FUNCTION_FIELD_EQ_FULL_RING_CHAR of                  *)
(* FLT/modcurve_fullcpsi.ml and                                              *)
(* GENUS_X0_FUNCTION_FIELD_FULL_EQ_GENUS_BAR of FLT/mg_genus_level.ml).      *)
(* ------------------------------------------------------------------------- *)

let X0NQ_COVERING_ONE_AT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) sppic.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        absolute_value k0 abv /\
        (!a. a IN ring_carrier k0 ==> (a IN v <=> abv a <= &1)) /\
        place_specialization k k0 hq N q v m red sp sppic /\
        place_spec_reduces_divisors k k0 hq N v red sp /\
        place_spec_has_coordinates k k0 hq N v red sp
        ==> curve_one_component_covering
              (k0,modular_function_field_bar k0 hq N) (laurent_const k0)
              (v,abv) (x0_function_field k N,laurent_const k o red)
              (modular_localized (k0,k) v red N,
               modular_red_loc_hom (k0,k) v red N)
              ({W | curve_place (k0,modular_function_field_bar k0 hq N)
                                (laurent_const k0) W},sp)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red"]
   X0N_BASE_FACTS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MG_X8_SPECL_TAC [Xv "k"; Xv "N"; Xv "q"]
    RELFINRANK_ADJOIN_JQMODC_MODULAR_FUNCTION_FIELDC_EQ_DEDEKIND_PSI THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `curve_genus (k:A ring,x0_function_field k N) (laurent_const k) =
    curve_genus (k0:B ring,modular_function_field_bar k0 hq N)
                (laurent_const k0)`
  ASSUME_TAC THENL
   [MG_X8_SPECL_TAC [Xv "k"; Xv "q"; Xv "N"]
      X0_FUNCTION_FIELD_EQ_FULL_RING_CHAR THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MG_X8_SPECL_TAC [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"]
      GENUS_X0_FUNCTION_FIELD_FULL_EQ_GENUS_BAR THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [place_specialization]) THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "v"; Xv "red"; Xv "abv"; Xv "sp"]
   X0N_COVERING_ONE_OF_LAWS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* THE SETTING EXISTS.                                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For a valuation ring (v,m) over q of an algebraic closure of the          *)
(* rationals and a level N prime to q there are data of the reduction of     *)
(* X_0(N q) and X_0(N) at q, with the residue field on the cosets of m (the  *)
(* base by X0NQ_SETTING_EXISTS, with its absolute value from                 *)
(* QBAR_VALUATION_LIES_OVER_ABSOLUTE_VALUE).                                 *)
(* ------------------------------------------------------------------------- *)

let X0NQ_JOIN_SETTING_EXISTS = prove
 (`!(k0:B ring) (hq:real->B) N q v m.
        algebraically_closed_field k0 /\
        algebraic_extension (rational_field,k0) hq /\
        ~(N = 0) /\ prime q /\ ~(q divides N) /\
        valuation_lies_over k0 (v,m) q
        ==> ?(k:(B->bool) ring) red abv sp sppic redbar iota w1 r1 w2 r2
             mm adom t1 t2 qe wd xs.
              x0nq_join_setting k k0 hq N q v m red abv sp sppic
                redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
                 `m:B->bool`]
    (PROVE_HYP QBAR_VALUATION_LIES_OVER_ABSOLUTE_VALUE
               X0NQ_SETTING_EXISTS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `kk:(B->bool) ring` (X_CHOOSE_THEN
    `red:B->(B->bool)` (X_CHOOSE_THEN `abv:B->real` (LABEL_TAC "set")))) THEN
  (* the covering by two charts at a place map with the two laws *)
  MG_X8_SPECL_TAC
   [Xv "kk"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "abv"] X0NQ_COVERING_PARAMETERS_ONE_SP THEN
  ANTS_TAC THENL [USE_THEN "set" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (LABEL_TAC "cov")) THEN
  (* the covering by one chart at the same place map *)
  MG_X8_SPECL_TAC
   [Xv "kk"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "abv"; Xv "sp"; Xv "sppic"] X0NQ_COVERING_ONE_AT THEN
  ANTS_TAC THENL
   [USE_THEN "set" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "cov" (fun th -> REWRITE_TAC[th]);
    DISCH_THEN(LABEL_TAC "one")] THEN
  W(fun gl -> MAP_EVERY EXISTS_TAC (map (mg_x8_term gl)
     [Xv "kk"; Xv "red"; Xv "abv"; Xv "sp"; Xv "sppic"; Xv "redbar";
      Xv "iota"; Xv "w1"; Xv "r1"; Xv "w2"; Xv "r2"; Xv "mm"; Xv "adom";
      Xv "t1"; Xv "t2"; Xv "qe"; Xv "wd"; Xv "xs"])) THEN
  REWRITE_TAC[x0nq_join_setting] THEN
  REPEAT CONJ_TAC THEN
  FIRST [USE_THEN "one" ACCEPT_TAC;
         USE_THEN "set" (fun th -> FIRST (map ACCEPT_TAC (CONJUNCTS th)));
         USE_THEN "cov" (fun th -> FIRST (map ACCEPT_TAC (CONJUNCTS th)))]);;

(* ------------------------------------------------------------------------- *)
(* The same with the predicate x0nq_join_setting unfolded and the base field *)
(* of the type A: the form in which the data of a setting are taken apart.   *)
(* ------------------------------------------------------------------------- *)

let X0NQ_JOIN_SETTING_EXISTS_UNFOLDED =
  INST_TYPE [`:A`,`:B`]
   (PURE_REWRITE_RULE[x0nq_join_setting] X0NQ_JOIN_SETTING_EXISTS);;

the_interface := mg_x0inst_setting_saved_interface;;
type_invention_error := mg_x0inst_setting_saved_tie;;
