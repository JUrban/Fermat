(* ========================================================================= *)
(* THE PRIME p THAT DIVIDES THE LEVEL ONCE: THE PARTS OF THE TORSION OF      *)
(* J_0(N p) AT A PLACE OVER p. Definitions, with the lemmas that unfold      *)
(* them.                                                                     *)
(*                                                                           *)
(* Setting: k an algebraically closed field with a ring homomorphism h of    *)
(* the rational field into it, N <> 0, p a prime that does not divide N, and *)
(* (v,m) a place of k over p (valuation_lies_over k (v,m) p). The function   *)
(* field of X_0(N p) over k is modular_function_field_bar k h (N * p) and    *)
(* its Jacobian is jzero k h (N * p) (FLT/jzerohecke.ml). The residue        *)
(* field of the place is quotient_ring (subring_generated k v) m with the    *)
(* map ring_coset (subring_generated k v) m.                                 *)
(*                                                                           *)
(* At (v,m) the curve X_0(N p) has a reduction with two components, two      *)
(* copies of X_0(N) over the residue field that cross at the supersingular   *)
(* points. In the vocabulary of FLT/mg_cover_defs.ml:                        *)
(*  mg_ip_instance k h N p (v,m) ((dom1,pm1),(dom2,pm2))                     *)
(*                 (abv,(w1,r1),(w2,r2),mm,(adom,t1,t2,qe,wd),xs)            *)
(*     the two charts and the mm annuli are a covering with two components   *)
(*     of the function field of X_0(N p), with pv = p, the residue curve     *)
(*     x0_function_field of level N over the residue field, the nodes the    *)
(*     supersingular places, the node pairs (xs e, Frobenius of xs e); the   *)
(*     charts are the two valuations of a prolongation tuple                 *)
(*     (FLT/modcurve_prolongtuple.ml: the second is the first after the      *)
(*     Atkin-Lehner involution), their domains hold the places of strict     *)
(*     first and second type of a place specialization of level N            *)
(*     (FLT/modcurve_placespecdef.ml, modcurve_gluedata.ml) with its         *)
(*     two reductions as place maps, the annulus e is the set of the places  *)
(*     over xs e; every element of the inertia group at (v,m) is inertial    *)
(*     for the covering in the form with the depth                           *)
(*     (curve_cover_inertial_depth, FLT/mg_cover_parts.ml: it keeps          *)
(*     every annulus and the depth of its places; no condition on the        *)
(*     annulus parameters themselves); and at the level 2 p (N = 2) there    *)
(*     are t = mm - 1 pairwise distinct places ys j of the residue curve off *)
(*     the nodes with coordinates ts j of their fibres in the first chart    *)
(*     (the clause of component_chart_discs with z = ts j) such that every   *)
(*     element of the decomposition group at (v,m), acting through the       *)
(*     coefficients, fixes each ts j and maps the fibre of each ys j into    *)
(*     itself, and every element of the inertia group maps w1 into itself    *)
(*     and keeps r1. (A Frobenius element is not the identity on the residue *)
(*     field and permutes the crossings in general: the clause asks nothing  *)
(*     of that kind.)                                                        *)
(*     THE DOMAINS AND THE PLACE MAPS ARE NAMED: dom1 is the set of the      *)
(*     places of strict first type together with x0nq_fixed_dom_fst          *)
(*     (FLT/mg_x0model_doms.ml: over the places of the residue curve         *)
(*     that the square of Frobenius fixes, by the values of the modular unit *)
(*     and the sides at the cusps), pm1 is the first reduction of the place  *)
(*     specialization, and likewise dom2, pm2; the width wd e is             *)
(*     place_width_char at the node xs e, the modulus qe e is p to the power *)
(*     wd e, and every element of the inertia group fixes the parameters     *)
(*     t1 e. So what is proved of the covering on these domains for any      *)
(*     place specialization and prolongation tuple holds of the chosen       *)
(*     instance (MG_IP_COVER_EXPLICIT).                                      *)
(*  mg_ip_cover k h N p (v,m)   a chosen instance (the pair of its two       *)
(*     arguments); MG_IP_COVER, MG_IP_COVER_EXPAND: it is one if there is    *)
(*     one.                                                                  *)
(*  mg_ip_fin k h N p (v,m) n, mg_ip_toric k h N p (v,m) n,                  *)
(*  mg_ip_finpart k h N p (v,m) n                                            *)
(*     THE FINITE PART, THE TORIC PART AND THE EXTENDING PART of the classes *)
(*     of jzero k h (N * p) killed by n: the sets curve_cover_fin,           *)
(*     curve_cover_toric, curve_cover_finpart of FLT/mg_cover_parts.ml       *)
(*     for the charts of the chosen instance; the extending part for the     *)
(*     inertia group at (v,m), acting through the coefficients. In words:    *)
(*     the good classes killed by n; those of them orthogonal to all of      *)
(*     them for the Weil pairing of level n; the classes x killed by n with  *)
(*     x - y good for a class y fixed by inertia. (MG_IP_PARTS unfolds       *)
(*     them.)                                                                *)
(*                                                                           *)
(* The needs lines, with a constant that needs each:                         *)
(*   FLT/mg_cover_parts.ml         curve_cover_fin, curve_cover_toric,       *)
(*                                      curve_cover_finpart                  *)
(*   FLT/jzerohecke.ml             jzero, modular_function_field_bar         *)
(*   FLT/modcurve_prolongtuple.ml  prolongation_tuple                        *)
(*   FLT/modcurve_gluedata.ml      place_spec_strict_fst,                    *)
(*                                      place_spec_reduce_fst                *)
(*   FLT/modcurve_placespecdef.ml  place_specialization                      *)
(*   FLT/mf_fldefs.ml              ss_places                                 *)
(*   FLT/modcurve_frobplaces.ml    arith_frob_c                              *)
(*   FLT/qbarclosure.ml            nothing: it stays for the                 *)
(*                                      files that load this one             *)
(*   FLT/mg_x0model_doms.ml        x0nq_fixed_dom_fst, _snd; it brings       *)
(*                                      place_width_char                     *)
(* The first line is read as in a fresh load of that file. Two lines stand   *)
(* for the order only (FLT/modcurve_charpred.ml, 100/perfect.ml), and        *)
(* the numeral priorities are set before three lines, so that every file is  *)
(* read under the priorities of a fresh load of the line that brings it      *)
(* (with the complex numbers last where that load has none). The file pins   *)
(* the numeral priorities after its needs lines and restores the interface   *)
(* and the type invention flag at its end.                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 10 theorems of this file are kept.   *)

let mg_ip_defs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_parts.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
(* for the order: the next two lines are read under the priorities of a  *)
(* fresh load of the third line after them                               *)
type_invention_error := false;;
needs "FLT/modcurve_charpred.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "100/perfect.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_prolongtuple.ml";;
type_invention_error := false;;
needs "FLT/modcurve_gluedata.ml";;
type_invention_error := false;;
needs "FLT/modcurve_placespecdef.ml";;
type_invention_error := false;;
needs "FLT/mf_fldefs.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frobplaces.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/qbarclosure.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_doms.ml";;
type_invention_error := mg_ip_defs_saved_tie;;

let mg_ip_defs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* An instance of the covering of X_0(N p) at the place (v,m): the first     *)
(* argument holds the two chart domains with their place maps, the second    *)
(* the absolute value, the two valuation rings with their residue maps, the  *)
(* number of nodes, the annuli, and the first nodes.                         *)
(* ------------------------------------------------------------------------- *)

let mg_ip_instance = new_definition
 `mg_ip_instance (k:A ring) (h:real->A) (N:num) (p:num)
        (v:A->bool,m:A->bool)
        ((dom1,pm1),(dom2,pm2))
        (abv,(w1,r1),(w2,r2),mm,(adom,t1,t2,qe,wd),xs) <=>
    ?sp sppic redbar iota r1' r2'.
      absolute_value k abv /\
      (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
      place_specialization (quotient_ring (subring_generated k v) m) k h N p
        v m (ring_coset (subring_generated k v) m) sp sppic /\
      prolongation_tuple (quotient_ring (subring_generated k v) m) k h p N v
        (ring_coset (subring_generated k v) m)
        (quotient_ring (subring_generated k v) m,
         ring_coset (subring_generated k v) m)
        (redbar,iota,(w1,r1'),(w2,r2')) /\
      r1 = iota o r1' /\ r2 = iota o r2' /\
      curve_two_component_covering
        (k,modular_function_field_bar k h (N * p)) (laurent_const k)
        (v,abv,ring_of_num k p)
        (x0_function_field (quotient_ring (subring_generated k v) m) N,
         laurent_const (quotient_ring (subring_generated k v) m) o
         ring_coset (subring_generated k v) m)
        (w1,r1)
        (dom1,ss_places p N (quotient_ring (subring_generated k v) m),pm1)
        (w2,r2)
        (dom2,ss_places p N (quotient_ring (subring_generated k v) m),pm2)
        mm (adom,t1,t2,qe,wd)
        (xs,
         (\e. IMAGE
               (FST(arith_frob_c (quotient_ring (subring_generated k v) m)
                      p N))
               (xs e))) /\
      (!W. curve_place (k,modular_function_field_bar k h (N * p))
                       (laurent_const k) W /\
           place_spec_strict_fst (quotient_ring (subring_generated k v) m)
             k h N p sp W
           ==> W IN dom1 /\ pm1 W = place_spec_reduce_fst k h N p sp W) /\
      (!W. curve_place (k,modular_function_field_bar k h (N * p))
                       (laurent_const k) W /\
           place_spec_strict_snd (quotient_ring (subring_generated k v) m)
             k h N p sp W
           ==> W IN dom2 /\ pm2 W = place_spec_reduce_snd k h N p sp W) /\
      (!e. e < mm
           ==> adom e =
               {W | curve_place (k,modular_function_field_bar k h (N * p))
                                (laurent_const k) W /\
                    place_spec_reduce_fst k h N p sp W = xs e}) /\
      (!sg. sg IN group_carrier
                   (inertia_group (rational_field,k) h
                      (subring_generated k v) m)
            ==> curve_cover_inertial_depth
                  (k,modular_function_field_bar k h (N * p)) (laurent_const k)
                  (v,abv)
                  (x0_function_field
                     (quotient_ring (subring_generated k v) m) N,
                   laurent_const (quotient_ring (subring_generated k v) m) o
                   ring_coset (subring_generated k v) m)
                  (w1,r1) (dom1,pm1) (w2,r2) (dom2,pm2) mm (adom,t1)
                  (laurent_coeffmap (k,k) sg,sg)) /\
      (N = 2
       ==> ?t ys ts.
             t + 1 = mm /\
             (!i j. i < t /\ j < t /\ ys i = ys j ==> i = j) /\
             (!j. j < t
                  ==> curve_place
                        (subfield_generated
                           (x0_function_field
                              (quotient_ring (subring_generated k v) m) N)
                           (IMAGE
                              (laurent_const
                                 (quotient_ring (subring_generated k v) m) o
                               ring_coset (subring_generated k v) m) v),
                         x0_function_field
                           (quotient_ring (subring_generated k v) m) N)
                        I (ys j) /\
                      ~(ys j IN
                        ss_places p N
                          (quotient_ring (subring_generated k v) m)) /\
                      ts j IN w1 /\
                      ~(r1 (ts j) =
                        ring_0 (x0_function_field
                                 (quotient_ring (subring_generated k v) m)
                                 N)) /\
                      curve_ord
                        (x0_function_field
                           (quotient_ring (subring_generated k v) m) N)
                        (ys j) (r1 (ts j)) = &1 /\
                      (!P. P IN dom1 /\ pm1 P = ys j
                           ==> ts j IN P /\
                               curve_eval
                                 (k,modular_function_field_bar k h (N * p))
                                 (laurent_const k) P (ts j) IN v /\
                               (curve_eval
                                  (k,modular_function_field_bar k h (N * p))
                                  (laurent_const k) P (ts j) = ring_0 k \/
                                ~(ring_inv k
                                    (curve_eval
                                      (k,modular_function_field_bar k h
                                           (N * p))
                                      (laurent_const k) P (ts j)) IN v))) /\
                      (!c. c IN v /\ (c = ring_0 k \/ ~(ring_inv k c IN v))
                           ==> ?!P. P IN dom1 /\ pm1 P = ys j /\
                                    curve_eval
                                      (k,modular_function_field_bar k h
                                           (N * p))
                                      (laurent_const k) P (ts j) = c)) /\
             (!sg j. sg IN group_carrier
                             (decomposition_group (rational_field,k) h m) /\
                     j < t
                     ==> laurent_coeffmap (k,k) sg (ts j) = ts j /\
                         (!P. P IN dom1 /\ pm1 P = ys j
                              ==> IMAGE (laurent_coeffmap (k,k) sg) P IN
                                  dom1 /\
                                  pm1 (IMAGE (laurent_coeffmap (k,k) sg) P) =
                                  ys j)) /\
             (!sg f. sg IN group_carrier
                             (inertia_group (rational_field,k) h
                                (subring_generated k v) m) /\
                     f IN w1
                     ==> laurent_coeffmap (k,k) sg f IN w1 /\
                         r1 (laurent_coeffmap (k,k) sg f) = r1 f)) /\
      dom1 =
      {U | curve_place (k,modular_function_field_bar k h (N * p))
                       (laurent_const k) U /\
           place_spec_strict_fst (quotient_ring (subring_generated k v) m)
             k h N p sp U} UNION
      x0nq_fixed_dom_fst (quotient_ring (subring_generated k v) m) k h N p v
        (ring_coset (subring_generated k v) m) sp
        (ss_places p N (quotient_ring (subring_generated k v) m)) /\
      pm1 = place_spec_reduce_fst k h N p sp /\
      dom2 =
      {U | curve_place (k,modular_function_field_bar k h (N * p))
                       (laurent_const k) U /\
           place_spec_strict_snd (quotient_ring (subring_generated k v) m)
             k h N p sp U} UNION
      x0nq_fixed_dom_snd (quotient_ring (subring_generated k v) m) k h N p v
        (ring_coset (subring_generated k v) m) sp
        (ss_places p N (quotient_ring (subring_generated k v) m)) /\
      pm2 = place_spec_reduce_snd k h N p sp /\
      (!e. e < mm
           ==> wd e =
               place_width_char (quotient_ring (subring_generated k v) m)
                 p N (xs e)) /\
      (!e. e < mm ==> qe e = ring_pow k (ring_of_num k p) (wd e)) /\
      (!e sg. e < mm /\
              sg IN group_carrier
                     (inertia_group (rational_field,k) h
                        (subring_generated k v) m)
              ==> laurent_coeffmap (k,k) sg (t1 e) = t1 e)`;;

(* ------------------------------------------------------------------------- *)
(* A chosen instance, and the three parts of the torsion for its charts.     *)
(* ------------------------------------------------------------------------- *)

let mg_ip_cover = new_definition
 `mg_ip_cover (k:A ring) (h:real->A) (N:num) (p:num)
              (v:A->bool,m:A->bool) =
    @cd. mg_ip_instance k h N p (v,m) (FST cd) (SND cd)`;;

let mg_ip_fin = new_definition
 `mg_ip_fin (k:A ring) (h:real->A) (N:num) (p:num) (v:A->bool,m:A->bool)
            (n:num) =
    curve_cover_fin
      (k,modular_function_field_bar k h (N * p)) (laurent_const k) v
      (x0_function_field (quotient_ring (subring_generated k v) m) N,
       laurent_const (quotient_ring (subring_generated k v) m) o
       ring_coset (subring_generated k v) m)
      (FST(FST(mg_ip_cover k h N p (v,m))))
      (SND(FST(mg_ip_cover k h N p (v,m)))) n`;;

let mg_ip_toric = new_definition
 `mg_ip_toric (k:A ring) (h:real->A) (N:num) (p:num) (v:A->bool,m:A->bool)
              (n:num) =
    curve_cover_toric
      (k,modular_function_field_bar k h (N * p)) (laurent_const k) v
      (x0_function_field (quotient_ring (subring_generated k v) m) N,
       laurent_const (quotient_ring (subring_generated k v) m) o
       ring_coset (subring_generated k v) m)
      (FST(FST(mg_ip_cover k h N p (v,m))))
      (SND(FST(mg_ip_cover k h N p (v,m)))) n`;;

let mg_ip_finpart = new_definition
 `mg_ip_finpart (k:A ring) (h:real->A) (N:num) (p:num)
                (v:A->bool,m:A->bool) (n:num) =
    curve_cover_finpart
      (k,modular_function_field_bar k h (N * p)) (laurent_const k) v
      (x0_function_field (quotient_ring (subring_generated k v) m) N,
       laurent_const (quotient_ring (subring_generated k v) m) o
       ring_coset (subring_generated k v) m)
      (FST(FST(mg_ip_cover k h N p (v,m))))
      (SND(FST(mg_ip_cover k h N p (v,m))))
      (IMAGE (laurent_coeffmap (k,k))
             (group_carrier
               (inertia_group (rational_field,k) h
                  (subring_generated k v) m))) n`;;

(* ------------------------------------------------------------------------- *)
(* Unfolding. If there is an instance, the chosen one is an instance; its    *)
(* components by name; the three parts for given charts.                     *)
(* ------------------------------------------------------------------------- *)

let MG_IP_COVER = prove
 (`!(k:A ring) h N p v m.
        (?c d. mg_ip_instance k h N p (v,m) c d)
        ==> mg_ip_instance k h N p (v,m)
              (FST(mg_ip_cover k h N p (v,m)))
              (SND(mg_ip_cover k h N p (v,m)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[mg_ip_cover] THEN
  CONV_TAC SELECT_CONV THEN GEN_REWRITE_TAC I [EXISTS_PAIR_THM] THEN
  REWRITE_TAC[FST; SND] THEN FIRST_ASSUM ACCEPT_TAC);;

(* The chosen instance in the goal becomes a tuple of variables.             *)
let MG_IP_COVER_GEN_TAC : tactic =
  W(fun (asl,w) ->
      let tm = find_term
        (fun t -> let c,args = strip_comb t in
                  is_const c && fst(dest_const c) = "mg_ip_cover" &&
                  length args = 5) w in
      SPEC_TAC(tm,genvar(type_of tm))) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND];;

let MG_IP_COVER_EXPAND = prove
 (`!(k:A ring) h N p v m.
        (?c d. mg_ip_instance k h N p (v,m) c d)
        ==> ?dom1 pm1 dom2 pm2 abv w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
              mg_ip_cover k h N p (v,m) =
              (((dom1,pm1),(dom2,pm2)),
               (abv,(w1,r1),(w2,r2),mm,(adom,t1,t2,qe,wd),xs)) /\
              mg_ip_instance k h N p (v,m) ((dom1,pm1),(dom2,pm2))
                (abv,(w1,r1),(w2,r2),mm,(adom,t1,t2,qe,wd),xs)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP MG_IP_COVER) THEN
  MG_IP_COVER_GEN_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[PAIR_EQ; GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM;
                  UNWIND_THM1; EXISTS_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The chosen instance in the explicit form: a place specialization, a       *)
(* prolongation tuple, the covering on the named domains with the two        *)
(* reductions as place maps, the annuli with their widths, the moduli and    *)
(* the parameters fixed by inertia. The four clauses after the two on the    *)
(* absolute value are those of the covering of X_0(N q) with explicit        *)
(* domains at q = p and the residue field of the place, so a statement       *)
(* proved from them for any such data applies to the chosen instance.        *)
(* ------------------------------------------------------------------------- *)

let MG_IP_COVER_EXPLICIT = prove
 (`!(k:A ring) (h:real->A) N p v m.
        (?c d. mg_ip_instance k h N p (v,m) c d)
        ==> ?sp sppic redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs abv.
              mg_ip_cover k h N p (v,m) =
              ((({U | curve_place
                        (k,modular_function_field_bar k h (N * p))
                        (laurent_const k) U /\
                      place_spec_strict_fst
                        (quotient_ring (subring_generated k v) m)
                        k h N p sp U} UNION
                 x0nq_fixed_dom_fst
                   (quotient_ring (subring_generated k v) m) k h N p v
                   (ring_coset (subring_generated k v) m) sp
                   (ss_places p N
                      (quotient_ring (subring_generated k v) m)),
                 place_spec_reduce_fst k h N p sp),
                ({U | curve_place
                        (k,modular_function_field_bar k h (N * p))
                        (laurent_const k) U /\
                      place_spec_strict_snd
                        (quotient_ring (subring_generated k v) m)
                        k h N p sp U} UNION
                 x0nq_fixed_dom_snd
                   (quotient_ring (subring_generated k v) m) k h N p v
                   (ring_coset (subring_generated k v) m) sp
                   (ss_places p N
                      (quotient_ring (subring_generated k v) m)),
                 place_spec_reduce_snd k h N p sp)),
               (abv,(w1,iota o r1),(w2,iota o r2),mm,
                (adom,t1,t2,qe,wd),xs)) /\
              absolute_value k abv /\
              (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
              place_specialization
                (quotient_ring (subring_generated k v) m) k h N p v m
                (ring_coset (subring_generated k v) m) sp sppic /\
              prolongation_tuple
                (quotient_ring (subring_generated k v) m) k h p N v
                (ring_coset (subring_generated k v) m)
                (quotient_ring (subring_generated k v) m,
                 ring_coset (subring_generated k v) m)
                (redbar,iota,(w1,r1),(w2,r2)) /\
              curve_two_component_covering
                (k,modular_function_field_bar k h (N * p)) (laurent_const k)
                (v,abv,ring_of_num k p)
                (x0_function_field
                   (quotient_ring (subring_generated k v) m) N,
                 laurent_const (quotient_ring (subring_generated k v) m) o
                 ring_coset (subring_generated k v) m)
                (w1,iota o r1)
                ({U | curve_place
                        (k,modular_function_field_bar k h (N * p))
                        (laurent_const k) U /\
                      place_spec_strict_fst
                        (quotient_ring (subring_generated k v) m)
                        k h N p sp U} UNION
                 x0nq_fixed_dom_fst
                   (quotient_ring (subring_generated k v) m) k h N p v
                   (ring_coset (subring_generated k v) m) sp
                   (ss_places p N
                      (quotient_ring (subring_generated k v) m)),
                 ss_places p N (quotient_ring (subring_generated k v) m),
                 place_spec_reduce_fst k h N p sp)
                (w2,iota o r2)
                ({U | curve_place
                        (k,modular_function_field_bar k h (N * p))
                        (laurent_const k) U /\
                      place_spec_strict_snd
                        (quotient_ring (subring_generated k v) m)
                        k h N p sp U} UNION
                 x0nq_fixed_dom_snd
                   (quotient_ring (subring_generated k v) m) k h N p v
                   (ring_coset (subring_generated k v) m) sp
                   (ss_places p N
                      (quotient_ring (subring_generated k v) m)),
                 ss_places p N (quotient_ring (subring_generated k v) m),
                 place_spec_reduce_snd k h N p sp)
                mm (adom,t1,t2,qe,wd)
                (xs,
                 (\e. IMAGE
                       (FST(arith_frob_c
                              (quotient_ring (subring_generated k v) m)
                              p N))
                       (xs e))) /\
              (!e. e < mm
                   ==> adom e =
                       {W | curve_place
                              (k,modular_function_field_bar k h (N * p))
                              (laurent_const k) W /\
                            place_spec_reduce_fst k h N p sp W = xs e} /\
                       wd e =
                       place_width_char
                         (quotient_ring (subring_generated k v) m)
                         p N (xs e)) /\
              (!e. e < mm ==> qe e = ring_pow k (ring_of_num k p) (wd e)) /\
              (!e sg. e < mm /\
                      sg IN group_carrier
                             (inertia_group (rational_field,k) h
                                (subring_generated k v) m)
                      ==> laurent_coeffmap (k,k) sg (t1 e) = t1 e)`,
  let named (s:string) : tactic = fun (asl,w) ->
    let fvs = itlist (union o frees o concl o snd) asl (frees w) in
    EXISTS_TAC (find (fun x -> fst(dest_var x) = s) fvs) (asl,w) in
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP MG_IP_COVER_EXPAND) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
  REWRITE_TAC[mg_ip_instance; LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_var(lhand(concl th))
    then SUBST_ALL_TAC th else failwith "not a pin")) THEN
  MAP_EVERY named
   ["sp"; "sppic"; "redbar"; "iota"; "w1"; "r1'"; "w2"; "r2'"; "mm";
    "adom"; "t1"; "t2"; "qe"; "wd"; "xs"; "abv"] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN CONJ_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let MG_IP_PARTS = prove
 (`!(k:A ring) h N p v m dom1 pm1 dom2 pm2 rest.
        mg_ip_cover k h N p (v,m) = (((dom1,pm1),(dom2,pm2)),rest)
        ==> (!n. mg_ip_fin k h N p (v,m) n =
                 curve_cover_fin
                  (k,modular_function_field_bar k h (N * p)) (laurent_const k)
                  v
                  (x0_function_field
                     (quotient_ring (subring_generated k v) m) N,
                   laurent_const (quotient_ring (subring_generated k v) m) o
                   ring_coset (subring_generated k v) m)
                  (dom1,pm1) (dom2,pm2) n) /\
            (!n. mg_ip_toric k h N p (v,m) n =
                 curve_cover_toric
                  (k,modular_function_field_bar k h (N * p)) (laurent_const k)
                  v
                  (x0_function_field
                     (quotient_ring (subring_generated k v) m) N,
                   laurent_const (quotient_ring (subring_generated k v) m) o
                   ring_coset (subring_generated k v) m)
                  (dom1,pm1) (dom2,pm2) n) /\
            (!n. mg_ip_finpart k h N p (v,m) n =
                 curve_cover_finpart
                  (k,modular_function_field_bar k h (N * p)) (laurent_const k)
                  v
                  (x0_function_field
                     (quotient_ring (subring_generated k v) m) N,
                   laurent_const (quotient_ring (subring_generated k v) m) o
                   ring_coset (subring_generated k v) m)
                  (dom1,pm1) (dom2,pm2)
                  (IMAGE (laurent_coeffmap (k,k))
                         (group_carrier
                           (inertia_group (rational_field,k) h
                              (subring_generated k v) m))) n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[mg_ip_fin; mg_ip_toric; mg_ip_finpart; FST; SND]);;

(* ------------------------------------------------------------------------- *)
(* The inclusions that hold by definition.                                   *)
(* ------------------------------------------------------------------------- *)

let MG_IP_TORIC_SUBSET_FIN = prove
 (`!(k:A ring) h N p v m n.
        mg_ip_toric k h N p (v,m) n SUBSET mg_ip_fin k h N p (v,m) n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mg_ip_toric; mg_ip_fin] THEN
  MG_IP_COVER_GEN_TAC THEN REWRITE_TAC[CURVE_COVER_TORIC_SUBSET_FIN]);;

let MG_IP_FIN_SUBSET_TORSION = prove
 (`!(k:A ring) h N p v m n x.
        x IN mg_ip_fin k h N p (v,m) n
        ==> x IN group_carrier(jzero k h (N * p)) /\
            group_pow (jzero k h (N * p)) x n = group_id(jzero k h (N * p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mg_ip_fin; jzero] THEN
  MG_IP_COVER_GEN_TAC THEN REWRITE_TAC[IN_CURVE_COVER_FIN] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The finite part lies in the extending part: an automorphism sg of k over  *)
(* the rational field acts on the classes of J_0(n) through the coefficients *)
(* by a group homomorphism (CURVE_PIC0_IMAGE_HOMOMORPHISM, FLT/              *)
(* curvegalois.ml), so it fixes the class 0.                                 *)
(* ------------------------------------------------------------------------- *)

let MG_IP_GALOIS_ID = prove
 (`!(k:A ring) (h:real->A) n sg.
        field k /\ ring_homomorphism(rational_field,k) h /\
        sg IN group_carrier(galois_group (rational_field,k) h)
        ==> IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                  (group_id(jzero k h n)) =
            group_id(jzero k h n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_automorphism (k:A ring) sg` ASSUME_TAC THENL
   [UNDISCH_TAC
     `sg IN group_carrier(galois_group (rational_field,k) (h:real->A))` THEN
    SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k:A ring,k) sg` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (jzero (k:A ring) (h:real->A) n,jzero k h n)
     (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg))))`
  MP_TAC THENL
   [REWRITE_TAC[jzero] THEN MATCH_MP_TAC CURVE_PIC0_IMAGE_HOMOMORPHISM THEN
    EXISTS_TAC `sg:A->A` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[modular_function_field_bar] THEN
      ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD;
                   X0_FULL_FIELD_EXTENSION];
      REWRITE_TAC[modular_function_field_bar] THEN
      MATCH_MP_TAC LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST]];
    SIMP_TAC[group_homomorphism]]);;

let MG_IP_FIN_SUBSET_FINPART = prove
 (`!(k:A ring) (h:real->A) N p v m n.
        field k /\ ring_homomorphism(rational_field,k) h
        ==> mg_ip_fin k h N p (v,m) n SUBSET mg_ip_finpart k h N p (v,m) n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mg_ip_fin; mg_ip_finpart] THEN
  MG_IP_COVER_GEN_TAC THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC CURVE_COVER_FIN_SUBSET_FINPART THEN
  REWRITE_TAC[FORALL_IN_IMAGE; GSYM jzero] THEN
  X_GEN_TAC `sg:A->A` THEN DISCH_TAC THEN
  MATCH_MP_TAC MG_IP_GALOIS_ID THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_binary "IN" o concl)) THEN
  REWRITE_TAC[inertia_group] THEN
  SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ip_defs_saved_interface;;
type_invention_error := mg_ip_defs_saved_tie;;
