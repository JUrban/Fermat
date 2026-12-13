(* ========================================================================= *)
(* THE SEMISTABLE SPECIALIZATION OF J_0(N q) AT A PRIME q NOT DIVIDING N:    *)
(* THE ROWS OF THE STRUCTURE.                                                *)
(*                                                                           *)
(* In the setting x0nq_join_setting (FLT/mg_x0inst_setting.ml) the           *)
(* residue curve of X_0(N) is the function field x0_function_field k N over  *)
(* its constants, the covering of X_0(N q) by two charts has its nodes       *)
(* x0nq_res_nodes (the pairs of a supersingular place and its Frobenius      *)
(* image), its component map x0nq_cover_comp, its good classes, its          *)
(* specialization into the glued Pic0 and the pair map, and the covering of  *)
(* X_0(N) by one chart has its specialization x0nq_chart_sp.                 *)
(*                                                                           *)
(*  - x0nq_ss_rows k k0 hq N q v m red abv sp mm adom t1 wd xs ep gm io spx: *)
(*    the rows of the structure in this vocabulary, for a Hecke module ep on *)
(*    Pic0 of the residue curve, a map gm of the glued Pic0 (the Frobenius   *)
(*    transport), an isomorphism io of the component group onto the          *)
(*    component group over the nodes, and an extension spx of the            *)
(*    specialization to all classes.                                         *)
(*  - The rows give the structure for every k, with its two rings on the     *)
(*    type of the function field of the residue curve over the cosets of     *)
(*    the maximal ideal (the last part of the proof of X0NQ_SS_INST,         *)
(*    FLT/mg_x0inst_ssfrob.ml): the                                          *)
(*    constants of the residue curve for kr, its function field for lf, the  *)
(*    identity for hr, the exchange of the two places of a node for np, the  *)
(*    width of the first place for wd, io after the component map for comp.  *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0inst_ss_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0inst_atq.ml";;
type_invention_error := false;;
needs "FLT/mg_ribet_jzero.ml";;
type_invention_error := true;;

let mg_x0inst_ss_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A field with qbar_setting is algebraic over the rationals through any     *)
(* homomorphism of the rational field.                                       *)
(* ------------------------------------------------------------------------- *)

let QBAR_SETTING_RATIONAL_ALGEBRAIC = prove
 (`!(k:A ring) (h:real->A).
        qbar_setting k /\ ring_homomorphism (rational_field,k) h
        ==> algebraically_closed_field k /\
            algebraic_extension (rational_field,k) h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[QBAR_SETTING_ALGEBRAIC] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [algebraic_extension]) THEN
  ASM_REWRITE_TAC[algebraic_extension; field_extension;
                  FIELD_RATIONAL_FIELD] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real->A`; `rational_field`; `k:A ring`; `x:A`]
    ALGEBRAIC_OVER_RANGE) THEN
  ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES;
                  SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius elements at a place over the rationals are those over the   *)
(* prime subfield.                                                           *)
(* ------------------------------------------------------------------------- *)

let QBAR_RATIONAL_IS_FROBENIUS_AT = prove
 (`!(k0:B ring) (hq:real->B) v m q.
        algebraically_closed_field k0 /\
        algebraic_extension (rational_field,k0) hq
        ==> is_frobenius_at (subfield_generated k0 {},k0) I (v,m) q =
            is_frobenius_at (rational_field,k0) hq (v,m) q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`] QBAR_RATIONAL_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; is_frobenius_at]);;

(* ========================================================================= *)
(* THE VOCABULARY OF THE ROWS.                                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The constants of the residue curve of X_0(N), the nodes of the covering   *)
(* of X_0(N q) (a supersingular place with its Frobenius image), and the     *)
(* component map of the covering of the setting, into the component group    *)
(* on the index set {e | e < mm} with the widths wd.                         *)
(* ------------------------------------------------------------------------- *)

let x0nq_res_consts = new_definition
 `x0nq_res_consts (k:A ring) N (v:B->bool) (red:B->A) =
   subfield_generated (x0_function_field k N)
     (IMAGE (laurent_const k o red) v)`;;

let x0nq_res_nodes = new_definition
 `x0nq_res_nodes (k:A ring) q N mm xs =
   curve_cover_nodes mm (xs,(\e. IMAGE (FST(arith_frob_c k q N)) (xs e)))`;;

let x0nq_cover_comp = new_definition
 `x0nq_cover_comp (k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) abv
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) mm adom t1 wd =
   curve_cover_component
     (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0)
     (v,abv,ring_of_num k0 q)
     (x0_function_field k N,laurent_const k o red)
     ({U | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                       (laurent_const k0) U /\
           place_spec_strict_snd k k0 hq N q sp U} UNION
      x0nq_fixed_dom_snd k k0 hq N q v red sp (ss_places q N k),
      place_spec_reduce_snd k0 hq N q sp)
     mm (adom,t1,wd)`;;

(* ------------------------------------------------------------------------- *)
(* The classes of J_0(N q) fixed by the inertia group of (v,m).              *)
(* ------------------------------------------------------------------------- *)

let x0nq_inertia_fixed = new_definition
 `x0nq_inertia_fixed (k0:B ring) (hq:real->B) N q v m =
   {x | x IN group_carrier (jzero k0 hq (N * q)) /\
        !sg. sg IN group_carrier
                    (inertia_group (rational_field,k0) hq
                       (subring_generated k0 v) m)
             ==> IMAGE (frag_extend
                   (frag_of o IMAGE (laurent_coeffmap (k0,k0) sg))) x = x}`;;

(* ------------------------------------------------------------------------- *)
(* THE ROWS. In the order of the definition: the residue curve (two          *)
(* clauses); ep is a module; the nodes (four clauses); gm on the glued Pic0  *)
(* and on the node units; the component map on the classes fixed by inertia  *)
(* (a homomorphism, its values, its kernel = the good classes) and io; the   *)
(* component map under hecke_gen l; the good classes under the Hecke algebra *)
(* and under a Frobenius element; spx; the pair map under hecke_gen l and    *)
(* the trivial pair under the Hecke algebra; the specialization under a      *)
(* Frobenius element and under hecke_gen q on the node units; the torsion    *)
(* prime to q; the torsion at a maximal ideal; the specialization of the     *)
(* covering of X_0(N) by one chart (four clauses).                           *)
(* ------------------------------------------------------------------------- *)

let x0nq_ss_rows = new_definition
 `x0nq_ss_rows (k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) mm adom t1 wd xs
    ep gm io spx <=>
   field_extension (x0nq_res_consts k N v red,x0_function_field k N) I /\
   curve_has_principal_divisors
     (x0nq_res_consts k N v red,x0_function_field k N) I /\
   module hecke_alg (x0nq_res_pic0 k N v red,ep) /\
   FINITE (x0nq_res_nodes k q N mm xs) /\
   (!s. s IN x0nq_res_nodes k q N mm xs
        ==> curve_place
              (x0nq_res_consts k N v red,x0_function_field k N) I (FST s) /\
            curve_place
              (x0nq_res_consts k N v red,x0_function_field k N) I (SND s)) /\
   (!s. s IN x0nq_res_nodes k q N mm xs
        ==> curve_place_degree
              (x0nq_res_consts k N v red,x0_function_field k N) I (FST s) =
            1 /\
            curve_place_degree
              (x0nq_res_consts k N v red,x0_function_field k N) I (SND s) =
            1) /\
   (!s. s IN x0nq_res_nodes k q N mm xs
        ==> (SND s,FST s) IN x0nq_res_nodes k q N mm xs) /\
   group_homomorphism
     (x0nq_res_glued k N q v red mm xs,x0nq_res_glued k N q v red mm xs)
     gm /\
   (!u. u IN group_carrier
              (product_group (x0nq_res_nodes k q N mm xs)
                 (\s. unit_group (x0nq_res_consts k N v red)))
        ==> gm (curve_glued_node_unit
                 (x0nq_res_consts k N v red,x0_function_field k N) I
                 (x0nq_res_nodes k q N mm xs) u) =
            curve_glued_node_unit
              (x0nq_res_consts k N v red,x0_function_field k N) I
              (x0nq_res_nodes k q N mm xs)
              (RESTRICTION (x0nq_res_nodes k q N mm xs)
                 (\s. ring_pow (x0nq_res_consts k N v red)
                        (u (SND s,FST s)) q))) /\
   group_homomorphism
     (subgroup_generated (jzero k0 hq (N * q))
        (x0nq_inertia_fixed k0 hq N q v m),
      FST (character_component_group {e | e < mm} wd))
     (x0nq_cover_comp k k0 hq N q v red abv sp mm adom t1 wd) /\
   (!x. x IN x0nq_inertia_fixed k0 hq N q v m
        ==> x0nq_cover_comp k k0 hq N q v red abv sp mm adom t1 wd x IN
            group_carrier (FST (character_component_group {e | e < mm} wd))) /\
   (!x. x IN x0nq_inertia_fixed k0 hq N q v m
        ==> (x0nq_cover_comp k k0 hq N q v red abv sp mm adom t1 wd x =
             group_id (FST (character_component_group {e | e < mm} wd)) <=>
             x0nq_cover_good k k0 hq N q v red sp x)) /\
   group_isomorphism
     (FST (character_component_group {e | e < mm} wd),
      FST (character_component_group (x0nq_res_nodes k q N mm xs)
             (\s. place_width_char k q N (FST s)))) io /\
   (!l x. prime l /\ ~(l divides N * q) /\
          x IN x0nq_inertia_fixed k0 hq N q v m
          ==> x0nq_cover_comp k k0 hq N q v red abv sp mm adom t1 wd
                (hecke_module_bar k0 hq (N * q) (hecke_gen l) x) =
              group_pow (FST (character_component_group {e | e < mm} wd))
                (x0nq_cover_comp k k0 hq N q v red abv sp mm adom t1 wd x)
                (l + 1)) /\
   (!t x. t IN ring_carrier hecke_alg /\
          x0nq_cover_good k k0 hq N q v red sp x
          ==> x0nq_cover_good k k0 hq N q v red sp
                (hecke_module_bar k0 hq (N * q) t x)) /\
   (!frb x. is_frobenius_at (rational_field,k0) hq (v,m) q frb /\
           x0nq_cover_good k k0 hq N q v red sp x
           ==> x0nq_cover_good k k0 hq N q v red sp
                 (IMAGE (frag_extend
                    (frag_of o IMAGE (laurent_coeffmap (k0,k0) frb))) x)) /\
   group_homomorphism
     (jzero k0 hq (N * q),x0nq_res_glued k N q v red mm xs) spx /\
   (!x. x0nq_cover_good k k0 hq N q v red sp x
        ==> spx x = x0nq_cover_sp k k0 hq N q v red sp mm xs x) /\
   (!l x. prime l /\ ~(l divides N * q) /\
          x0nq_cover_good k k0 hq N q v red sp x
          ==> x0nq_cover_pair k k0 hq N q v red sp mm xs
                (hecke_module_bar k0 hq (N * q) (hecke_gen l) x) =
              (ep (hecke_gen l)
                 (FST (x0nq_cover_pair k k0 hq N q v red sp mm xs x)),
               ep (hecke_gen l)
                 (SND (x0nq_cover_pair k k0 hq N q v red sp mm xs x)))) /\
   (!t x. t IN ring_carrier hecke_alg /\
          x0nq_cover_good k k0 hq N q v red sp x /\
          x0nq_cover_pair k k0 hq N q v red sp mm xs x =
          (group_id (x0nq_res_pic0 k N v red),
           group_id (x0nq_res_pic0 k N v red))
          ==> x0nq_cover_pair k k0 hq N q v red sp mm xs
                (hecke_module_bar k0 hq (N * q) t x) =
              (group_id (x0nq_res_pic0 k N v red),
               group_id (x0nq_res_pic0 k N v red))) /\
   (!frb x. is_frobenius_at (rational_field,k0) hq (v,m) q frb /\
           x0nq_cover_good k k0 hq N q v red sp x
           ==> x0nq_cover_sp k k0 hq N q v red sp mm xs
                 (IMAGE (frag_extend
                    (frag_of o IMAGE (laurent_coeffmap (k0,k0) frb))) x) =
               gm (x0nq_cover_sp k k0 hq N q v red sp mm xs x)) /\
   (!x u. x0nq_cover_good k k0 hq N q v red sp x /\
          u IN group_carrier
                (product_group (x0nq_res_nodes k q N mm xs)
                   (\s. unit_group (x0nq_res_consts k N v red))) /\
          x0nq_cover_sp k k0 hq N q v red sp mm xs x =
          curve_glued_node_unit
            (x0nq_res_consts k N v red,x0_function_field k N) I
            (x0nq_res_nodes k q N mm xs) u
          ==> x0nq_cover_sp k k0 hq N q v red sp mm xs
                (hecke_module_bar k0 hq (N * q) (hecke_gen q) x) =
              curve_glued_node_unit
                (x0nq_res_consts k N v red,x0_function_field k N) I
                (x0nq_res_nodes k q N mm xs)
                (RESTRICTION (x0nq_res_nodes k q N mm xs)
                   (\s. u (SND s,FST s)))) /\
   (!x. x IN group_carrier (jzero k0 hq (N * q)) /\
        prime_to_torsion q (jzero k0 hq (N * q)) x /\
        x0nq_cover_good k k0 hq N q v red sp x /\
        x0nq_cover_sp k k0 hq N q v red sp mm xs x =
        group_id (x0nq_res_glued k N q v red mm xs)
        ==> x = group_id (jzero k0 hq (N * q))) /\
   (!mi x. maximal_ideal hecke_alg mi /\
           ring_unit (quotient_ring hecke_alg mi)
             (ring_of_num (quotient_ring hecke_alg mi) q) /\
           x IN hecke_torsion
                  (jzero k0 hq (N * q),hecke_module_bar k0 hq (N * q)) mi
           ==> ?p. prime p /\ ~(p = q) /\
                   group_pow (jzero k0 hq (N * q)) x p =
                   group_id (jzero k0 hq (N * q))) /\
   group_homomorphism (jzero k0 hq N,x0nq_res_pic0 k N v red)
     (x0nq_chart_sp k0 hq N sp) /\
   (!t y. t IN ring_carrier hecke_alg /\ y IN group_carrier (jzero k0 hq N)
          ==> x0nq_chart_sp k0 hq N sp (hecke_module_bar k0 hq N t y) =
              ep t (x0nq_chart_sp k0 hq N sp y)) /\
   (!y. y IN group_carrier (jzero k0 hq N) /\
        prime_to_torsion q (jzero k0 hq N) y /\
        x0nq_chart_sp k0 hq N sp y = group_id (x0nq_res_pic0 k N v red)
        ==> y = group_id (jzero k0 hq N)) /\
   (!c. c IN group_carrier (x0nq_res_pic0 k N v red) /\
        prime_to_torsion q (x0nq_res_pic0 k N v red) c
        ==> ?y. y IN group_carrier (jzero k0 hq N) /\
                prime_to_torsion q (jzero k0 hq N) y /\
                x0nq_chart_sp k0 hq N sp y = c)`;;

(* ------------------------------------------------------------------------- *)
(* Terms given as texts are read with the types of the variables of the      *)
(* goal (the type variables of the text are matched against the types of     *)
(* the variables of the goal with the same names): a subgoal, a witness, an  *)
(* abbreviation and the instances of a theorem by their texts.               *)
(* ------------------------------------------------------------------------- *)

let mg_x8d_term ((asl,w):goal) (s:string) : term =
  let fvs = freesl (w::map (concl o snd) asl) in
  let saved = !the_implicit_types in
  let tie = !type_invention_error and tiw = !type_invention_warning in
  let restore() =
    the_implicit_types := saved; type_invention_error := tie;
    type_invention_warning := tiw in
  the_implicit_types := map dest_var fvs @ saved;
  type_invention_error := false; type_invention_warning := false;
  let tm = try parse_term s with e -> (restore(); raise e) in
  restore();
  let tyin = itlist (fun x acc ->
      try let x' = find (fun y -> fst(dest_var y) = fst(dest_var x)) fvs in
          type_match (type_of x) (type_of x') acc
      with Failure _ -> acc) (frees tm) [] in
  inst tyin tm;;

let (MG_X8D_SUBGOAL_THEN:string->thm_tactic->tactic) =
  fun s ttac gl -> SUBGOAL_THEN (mg_x8d_term gl s) ttac gl;;

let (MG_X8D_EXISTS_TAC:string->tactic) =
  fun s (asl,w as gl) ->
    let v = fst(dest_exists w) in
    let tm = mg_x8d_term gl s in
    let tm' = inst (type_match (type_of tm) (type_of v) []) tm in
    EXISTS_TAC tm' gl;;

let (MG_X8D_ABBREV_TAC:string->tactic) =
  fun s gl -> ABBREV_TAC (mg_x8d_term gl s) gl;;

let (MG_X8D_SPECL_TAC:string list->thm->tactic) =
  fun l th gl -> MP_TAC(ISPECL (map (mg_x8d_term gl) l) th) gl;;

(* ------------------------------------------------------------------------- *)
(* The pair map of the setting is the pair map of the glued Pic0 after the   *)
(* specialization.                                                           *)
(* ------------------------------------------------------------------------- *)

let X0NQ_COVER_PAIR_SP = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) sp mm xs x.
        x0nq_cover_pair k k0 hq N q v red sp mm xs x =
        curve_glued_to_pic0_pair
          (x0nq_res_consts k N v red,x0_function_field k N) I
          (x0nq_res_nodes k q N mm xs)
          (x0nq_cover_sp k k0 hq N q v red sp mm xs x)`,
  REWRITE_TAC[x0nq_cover_pair; x0nq_cover_sp; x0nq_res_consts;
              x0nq_res_nodes]);;

the_interface := mg_x0inst_ss_saved_interface;;
type_invention_error := mg_x0inst_ss_saved_tie;;
