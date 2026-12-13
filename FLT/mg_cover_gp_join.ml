(* ========================================================================= *)
(* THE PRIME p THAT DIVIDES THE LEVEL ONCE, AT THE LEVEL 2 p: A CLASS OF     *)
(* J_0(2 p) KILLED BY p WHOSE FIELD IS LITTLE RAMIFIED AT p LIES IN THE      *)
(* EXTENDING PART.                                                           *)
(*                                                                           *)
(* Setting: k an algebraic closure of Q (qbar_setting) with h : Q -> k, p an *)
(* odd prime, (v,m) a place of k over p. The function field of X_0(2 p) over *)
(* k is modular_function_field_bar k h (2 * p), its Jacobian jzero k h       *)
(* (2 * p), and an automorphism sg of k acts on both through the             *)
(* coefficients of the Laurent series (laurent_coeffmap (k,k) sg).           *)
(*                                                                           *)
(* MG_GP_COVERING_FINPART: for a covering with two components of X_0(2 p)    *)
(* at v whose residue curve has genus 0, with a coordinate datum that the    *)
(* decomposition group keeps and with the first chart kept by the inertia    *)
(* group (the five antecedents I1 to I5 at the theorem), a class x killed    *)
(* by p that is fixed by every element of the inertia group which fixes the  *)
(* p-th roots of 1 and p-th roots of finitely many units of v that the       *)
(* inertia group fixes lies in the extending part for these charts: x - y    *)
(* is a good class for a class y that the inertia group fixes                *)
(* (CURVE_COVER_GP_PLUS_CARRIER of FLT/mg_cover_gp_plus.ml).                 *)
(*                                                                           *)
(* MG_GP_FINPART_OF_INSTANCE, MG_GP_HYP_OF_INSTANCE: the same for the chosen *)
(* instance of FLT/mg_ip_defs.ml, at one place and at every place of k,      *)
(* from: at every such place there is an instance of the                     *)
(* covering at N = 2 (it holds the covering, the datum and the two clauses   *)
(* on the groups), and X_0(2) over the residue field has genus 0.            *)
(*                                                                           *)
(* The decomposition and inertia groups occur in three forms (over the       *)
(* rational field by h; over the prime subfield by I, for the valuation ring *)
(* and for the ring of integers of k): QBAR_RATIONAL_PLACE_GROUPS.           *)
(*                                                                           *)
(* The needs lines are read as in fresh loads of six of them (the comment at *)
(* the lines). The text is priority-robust (num on top, then real, then      *)
(* int); the interface and type_invention_error are restored at the end.     *)
(* ========================================================================= *)

let mg_cover_gp_join_saved_tie = !type_invention_error;;
(* The needs lines. The first is read as in a fresh load of that file. Then  *)
(* come FLT/mg_loc_field.ml, FLT/mg_cover_div.ml, Elliptic/                  *)
(* ecgalq.ml (GALOIS_GROUP_RATIONAL), FLT/mf_ssdiamond.ml                    *)
(* (LAURENT_COEFFMAP_COMPOSE) and FLT/mg_cover_gp_plus.ml: the calls         *)
(* before each put the files that it still reads into the numeral priorities *)
(* of a fresh load of that line. Four lines stand for the order only         *)
(* (FLT/localfield_topology.ml, localfield_qbarp.ml, localfield_             *)
(* cyclo.ml before the second line; FLT/curvedissect.ml before the           *)
(* third): they name the first files that a fresh load of the line after     *)
(* them reads beyond the lines above.                                        *)
type_invention_error := false;;
needs "FLT/mg_ip_defs.ml";;
prioritize_real();;
type_invention_error := false;;
needs "FLT/localfield_topology.ml";;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/localfield_qbarp.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/localfield_cyclo.ml";;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_loc_field.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_cover_div.ml";;
prioritize_complex();;
type_invention_error := false;;
needs "Elliptic/ecgalq.ml";;
type_invention_error := false;;
needs "FLT/mf_ssdiamond.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_gp_plus.ml";;
type_invention_error := true;;

let mg_cover_gp_join_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* 1. THE THEOREM AT THE CURVE OF LEVEL 2 p, FOR GIVEN CHARTS.               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A coordinate datum, written out.                                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_COORDINATES_EXPLICIT = prove
 (`!k l (h:A->B) v (fb:C ring) s w1 r1 dom1 nodes1 pm1 m t ys ts.
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) <=>
     t + 1 = m /\
     (!i j. i < t /\ j < t /\ ys i = ys j ==> i = j) /\
     (!j. j < t
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (ys j) /\
              ~(ys j IN nodes1) /\
              ts j IN w1 /\ ~(r1 (ts j) = ring_0 fb) /\
              curve_ord fb (ys j) (r1 (ts j)) = &1 /\
              (!P. P IN dom1 /\ pm1 P = ys j
                   ==> ts j IN P /\ curve_eval (k,l) h P (ts j) IN v /\
                       (curve_eval (k,l) h P (ts j) = ring_0 k \/
                        ~(ring_inv k (curve_eval (k,l) h P (ts j)) IN v))) /\
              (!c. c IN v /\ (c = ring_0 k \/ ~(ring_inv k c IN v))
                   ==> ?!P. P IN dom1 /\ pm1 P = ys j /\
                            curve_eval (k,l) h P (ts j) = c))`,
  REWRITE_TAC[curve_cover_coordinates; component_chart_coordinate]);;

(* ------------------------------------------------------------------------- *)
(* The groups of a place over p in their three forms: over the rational      *)
(* field by h and over the prime subfield by I the decomposition groups and  *)
(* the inertia groups are the same groups; the inertia group for the         *)
(* valuation ring v with its maximal ideal m and the one for the ring of     *)
(* integers of k with the trace of m have the same elements.                 *)
(* ------------------------------------------------------------------------- *)

let QBAR_RATIONAL_PLACE_GROUPS = prove
 (`!(k:A ring) (h:real->A) v m p.
     qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
     prime p /\ valuation_lies_over k (v,m) p
     ==> decomposition_group (rational_field,k) h m =
         decomposition_group (subfield_generated k {},k) I m /\
         inertia_group (rational_field,k) h (subring_generated k v) m =
         inertia_group (subfield_generated k {},k) I
           (subring_generated k v) m /\
         group_carrier
          (inertia_group (subfield_generated k {},k) I (ring_of_integers k)
             (m INTER ring_carrier (ring_of_integers k))) =
         group_carrier
          (inertia_group (subfield_generated k {},k) I
             (subring_generated k v) m)`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb hq pp vlo" THEN
  MG_GP_USE_TAC ["qb"; "hq"; "pp"; "vlo"] (function
    [qb; hq; pp; vlo] ->
      let c3 = CONJ qb (CONJ pp vlo) in
      let fk = MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD
                (CONJUNCT1(MATCH_MP LOCAL_PLACE_SETTING c3)) in
      let gq = MATCH_MP GALOIS_GROUP_RATIONAL (CONJ fk hq) in
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[decomposition_group; gq];
        REWRITE_TAC[inertia_group; gq];
        ACCEPT_TAC(SYM(CONJUNCT2(MATCH_MP QBAR_DECOMPOSITION_GROUP_FORMS
          c3)))]
  | _ -> NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* The theorem for charts of the curve of level 2 p. Let k be an algebraic   *)
(* closure of Q with h : Q -> k, (v,m) a place of k over a prime p <> 2,     *)
(* and suppose that                                                          *)
(*  (I1) the function field of X_0(2 p) over k has a covering with two       *)
(*       components at v,                                                    *)
(*  (I2) whose residue curve has genus 0,                                    *)
(*  (I3) with a coordinate datum (t,ys,ts),                                  *)
(*  (I4) such that every element of the decomposition group at m, acting     *)
(*       through the coefficients, fixes each ts j and maps the fibre of     *)
(*       each ys j into itself,                                              *)
(*  (I5) and every element of the inertia group maps w1 into itself and      *)
(*       keeps r1.                                                           *)
(* Then a class x of J_0(2 p) killed by p that is fixed by every element of  *)
(* the inertia group which fixes the p-th roots of 1 and p-th roots b i of   *)
(* units u i of v that the inertia group fixes lies in the extending part    *)
(* for these charts. (CURVE_COVER_GP_PLUS_CARRIER for the maps of the        *)
(* Laurent series on their coefficients.)                                    *)
(* ------------------------------------------------------------------------- *)

let MG_GP_COVERING_FINPART = mg_cover_gp_prove
 (`!(k:A ring) (h:real->A) p v m abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 mm adom t1 t2 qe wd xs xt t ys ts n u b x.
     qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
     prime p /\ ~(p = 2) /\ valuation_lies_over k (v,m) p /\
     curve_two_component_covering
       (k,modular_function_field_bar k h (2 * p)) (laurent_const k)
       (v,abv,pv) (fb,s) (w1,r1) (dom1,nodes1,pm1) (w2,r2)
       (dom2,nodes2,pm2) mm (adom,t1,t2,qe,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates
       (k,modular_function_field_bar k h (2 * p)) (laurent_const k) v
       (fb,s) (w1,r1) (dom1,nodes1,pm1) mm (t,ys,ts) /\
     (!sg j. sg IN group_carrier
                    (decomposition_group (rational_field,k) h m) /\
             j < t
             ==> laurent_coeffmap (k,k) sg (ts j) = ts j /\
                 (!P. P IN dom1 /\ pm1 P = ys j
                      ==> IMAGE (laurent_coeffmap (k,k) sg) P IN dom1 /\
                          pm1 (IMAGE (laurent_coeffmap (k,k) sg) P) =
                          ys j)) /\
     (!sg f. sg IN group_carrier
                    (inertia_group (rational_field,k) h
                       (subring_generated k v) m) /\
             f IN w1
             ==> laurent_coeffmap (k,k) sg f IN w1 /\
                 r1 (laurent_coeffmap (k,k) sg f) = r1 f) /\
     (!i. i < n ==> ring_unit (subring_generated k v) (u i)) /\
     (!i sg. i < n /\
             sg IN group_carrier
                    (inertia_group (subfield_generated k {},k) I
                       (ring_of_integers k)
                       (m INTER ring_carrier (ring_of_integers k)))
             ==> sg (u i) = u i) /\
     (!i. i < n ==> b i IN ring_carrier k /\ ring_pow k (b i) p = u i) /\
     x IN group_carrier (jzero k h (2 * p)) /\
     group_pow (jzero k h (2 * p)) x p = group_id (jzero k h (2 * p)) /\
     (!sg. sg IN group_carrier
                  (inertia_group (subfield_generated k {},k) I
                     (ring_of_integers k)
                     (m INTER ring_carrier (ring_of_integers k))) /\
           (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k
                ==> sg z = z) /\
           (!i. i < n ==> sg (b i) = b i)
           ==> IMAGE (frag_extend
                       (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) x = x)
     ==> x IN curve_cover_finpart
               (k,modular_function_field_bar k h (2 * p)) (laurent_const k)
               v (fb,s) (dom1,pm1) (dom2,pm2)
               (IMAGE (laurent_coeffmap (k,k))
                      (group_carrier
                        (inertia_group (rational_field,k) h
                           (subring_generated k v) m))) p`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "qb hq pp p2 vlo cov g0 dat cb cc un ufix bp xJ xp fix" THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "fk" (el 0 (CONJUNCTS(MATCH_MP
      CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  MG_GP_USE_TAC ["qb"; "hq"; "pp"; "vlo"] (function
    [qb; hq; pp; vlo] ->
      let c3 = CONJ qb (CONJ pp vlo) in
      let fs = CONJUNCTS(MATCH_MP QBAR_RATIONAL_PLACE_GROUPS
                (CONJ qb (CONJ hq (CONJ pp vlo)))) in
      let gs = CONJUNCTS(MATCH_MP LOCAL_PLACE_GROUPS c3) in
      LABEL_TAC "dq" (el 0 fs) THEN LABEL_TAC "iq" (el 1 fs) THEN
      LABEL_TAC "ic" (el 2 fs) THEN
      LABEL_TAC "dgal" (el 0 gs) THEN LABEL_TAC "i1c" (el 2 gs)
  | _ -> NO_TAC) THEN
  REMOVE_THEN "cb" (fun th -> USE_THEN "dq" (fun dq ->
    LABEL_TAC "cb" (REWRITE_RULE[dq] th))) THEN
  REMOVE_THEN "cc" (fun th -> USE_THEN "iq" (fun iq ->
    LABEL_TAC "cc" (REWRITE_RULE[iq] th))) THEN
  REMOVE_THEN "ufix" (fun th -> USE_THEN "ic" (fun ic ->
    LABEL_TAC "ufix" (REWRITE_RULE[ic] th))) THEN
  REMOVE_THEN "fix" (fun th -> USE_THEN "ic" (fun ic ->
    LABEL_TAC "fix" (REWRITE_RULE[ic] th))) THEN
  REMOVE_THEN "xJ" (LABEL_TAC "xJ" o REWRITE_RULE[jzero]) THEN
  REMOVE_THEN "xp" (LABEL_TAC "xp" o REWRITE_RULE[jzero]) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (decomposition_group (subfield_generated k {},k) I m)
        ==> curve_cover_coordinate_automorphism
              (k,modular_function_field_bar k (h:real->A) (2 * p))
              (laurent_const k) (dom1,pm1) (t,ys:num->C->bool,ts)
              (laurent_coeffmap (k,k) g,g)`
  (LABEL_TAC "aut") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_THEN(LABEL_TAC "gD") THEN
    REWRITE_TAC[curve_cover_coordinate_automorphism] THEN
    MG_GP_USE_TAC ["gD"; "dgal"; "fk"; "hq"; "cb"] (function
      [gD; dgal; fk; hq; cb] ->
        let gG = CONJUNCT1(MATCH_MP dgal gD) in
        let ga = MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM gG in
        let gh = MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM gG in
        let la = REWRITE_RULE[GSYM modular_function_field_bar]
                  (SPEC `2 * p` (MATCH_MP
                    LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM
                    (CONJ fk (CONJ hq ga)))) in
        REWRITE_TAC[la; ga] THEN CONJ_TAC THENL
         [X_GEN_TAC `c:A` THEN DISCH_THEN(fun cK ->
            ACCEPT_TAC(MATCH_MP LAURENT_COEFFMAP_CONST
              (CONJ fk (CONJ fk (CONJ gh cK)))));
          X_GEN_TAC `j:num` THEN DISCH_THEN(fun jt ->
            ACCEPT_TAC(MATCH_MP cb (CONJ gD jt)))]
    | _ -> NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g g' z.
        g IN group_carrier
              (decomposition_group (subfield_generated k {},k) I m) /\
        g' IN group_carrier
               (decomposition_group (subfield_generated k {},k) I m) /\
        z IN ring_carrier (modular_function_field_bar k (h:real->A) (2 * p))
        ==> laurent_coeffmap (k,k) (g o g') z =
            laurent_coeffmap (k,k) g (laurent_coeffmap (k,k) g' z)`
  (LABEL_TAC "gmul") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      MG_GP_USE_TAC ["dgal"; "fk"] (function
        [dgal; fk] ->
          let gD = CONJUNCT1 th and gD' = CONJUNCT1(CONJUNCT2 th)
          and zl = CONJUNCT2(CONJUNCT2 th) in
          let gh = MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM
                    (CONJUNCT1(MATCH_MP dgal gD))
          and gh' = MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM
                     (CONJUNCT1(MATCH_MP dgal gD')) in
          let zL = MATCH_MP
                    (REWRITE_RULE[SUBSET]
                      RING_CARRIER_SUBFIELD_GENERATED_SUBSET)
                    (REWRITE_RULE[modular_function_field_bar;
                                  laurent_base_change] zl) in
          ACCEPT_TAC(SYM(MATCH_MP LAURENT_COEFFMAP_COMPOSE
            (CONJ fk (CONJ fk (CONJ fk (CONJ gh' (CONJ gh zL)))))))
      | _ -> NO_TAC));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_unit (subring_generated k v) ((u:num->A) i) /\
            ring_pow k (b i) p = u i /\ b i IN ring_carrier k /\
            !g. g IN group_carrier (local_layer_inertia k v m p)
                ==> g (u i) = u i`
  (LABEL_TAC "un'") THENL
   [X_GEN_TAC `i:num` THEN DISCH_THEN(fun il ->
      MG_GP_USE_TAC ["un"; "ufix"; "bp"; "i1c"] (function
        [un; ufix; bp; i1c] ->
          REWRITE_TAC[MATCH_MP un il; MATCH_MP bp il] THEN
          X_GEN_TAC `g:A->A` THEN DISCH_THEN(fun g1 ->
            ACCEPT_TAC(MATCH_MP ufix
              (CONJ il (CONJUNCT1(EQ_MP (SPEC `g:A->A` i1c) g1)))))
      | _ -> NO_TAC));
    ALL_TAC] THEN
  MG_GP_USE_TAC
   ["qb"; "pp"; "p2"; "vlo"; "cov"; "g0"; "dat"; "aut"; "gmul"; "cc"; "xJ";
    "xp"; "un'"; "fix"; "iq"]
   (function
    [qb; pp; p2; vlo; cov; g0; dat; aut; gmul; cc; xJ; xp; un'; fix; iq] ->
      let lty = `:((1->num)->A)#((1->num)->A)->bool` in
      let lem = INST
       [`laurent_coeffmap (k:A ring,k)`,
        mk_var("gal",mk_fun_ty `:A->A` (mk_fun_ty lty lty))]
       (INST_TYPE [lty,`:B`] (SPEC_ALL CURVE_COVER_GP_PLUS_CARRIER)) in
      let th = MATCH_MP lem
                (end_itlist CONJ
                  [qb; pp; p2; vlo; cov; g0; dat; aut; gmul; cc; xJ; xp;
                   un'; fix]) in
      REWRITE_TAC[IN_CURVE_COVER_FINPART; FORALL_IN_IMAGE; iq; xJ; xp] THEN
      ACCEPT_TAC th
  | _ -> NO_TAC));;

(* ========================================================================= *)
(* 2. THE EXTENDING PART AT THE LEVEL 2 p.                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* If the curve X_0(2 p) has an instance of its covering at the place (v,m)  *)
(* (mg_ip_instance at N = 2, with its clause on the coordinate datum and on  *)
(* the decomposition and inertia groups) and the curve X_0(2) over the       *)
(* residue field has genus 0, then the classes of the head of the file at    *)
(* the level 2 p lie in the extending part of the chosen instance.           *)
(* ------------------------------------------------------------------------- *)

let MG_GP_FINPART_OF_INSTANCE = mg_cover_gp_prove
 (`!(k:A ring) (h:real->A) p v m n u b x.
     qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
     prime p /\ ~(p = 2) /\ valuation_lies_over k (v,m) p /\
     (?c d. mg_ip_instance k h 2 p (v,m) c d) /\
     curve_genus
      (subfield_generated
        (x0_function_field (quotient_ring (subring_generated k v) m) 2)
        (IMAGE (laurent_const (quotient_ring (subring_generated k v) m) o
                ring_coset (subring_generated k v) m) v),
       x0_function_field (quotient_ring (subring_generated k v) m) 2) I =
     0 /\
     (!i. i < n ==> ring_unit (subring_generated k v) (u i)) /\
     (!i sg. i < n /\
             sg IN group_carrier
                    (inertia_group (subfield_generated k {},k) I
                       (ring_of_integers k)
                       (m INTER ring_carrier (ring_of_integers k)))
             ==> sg (u i) = u i) /\
     (!i. i < n ==> b i IN ring_carrier k /\ ring_pow k (b i) p = u i) /\
     x IN group_carrier (jzero k h (2 * p)) /\
     group_pow (jzero k h (2 * p)) x p = group_id (jzero k h (2 * p)) /\
     (!sg. sg IN group_carrier
                  (inertia_group (subfield_generated k {},k) I
                     (ring_of_integers k)
                     (m INTER ring_carrier (ring_of_integers k))) /\
           (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k
                ==> sg z = z) /\
           (!i. i < n ==> sg (b i) = b i)
           ==> IMAGE (frag_extend
                       (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) x = x)
     ==> x IN mg_ip_finpart k h 2 p (v,m) p`,
  let pick nm cs =
    find (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = nm
                    with Failure _ -> false) cs in
  let fold = snd(EQ_IMP_RULE(SPEC_ALL CURVE_COVER_COORDINATES_EXPLICIT)) in
  let lem = INST_TYPE
   [`:((1->num)->(A->bool))#((1->num)->(A->bool))->bool`,`:C`]
   MG_GP_COVERING_FINPART in
  REPEAT GEN_TAC THEN
  INTRO_TAC "qb hq pp p2 vlo inst g0 un ufix bp xJ xp fix" THEN
  USE_THEN "inst" (MP_TAC o MATCH_MP MG_IP_COVER_EXPAND) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ceq") MP_TAC) THEN
  REWRITE_TAC[mg_ip_instance; LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun bd ->
    let cs = CONJUNCTS bd in
    LABEL_TAC "cov" (pick "curve_two_component_covering" cs) THEN
    CHOOSE_THEN (CHOOSE_THEN (CHOOSE_THEN (fun th ->
      let ds = CONJUNCTS th in
      LABEL_TAC "dat" (MATCH_MP fold
        (CONJ (el 0 ds) (CONJ (el 1 ds) (el 2 ds)))) THEN
      LABEL_TAC "cb" (el 3 ds) THEN LABEL_TAC "cc" (el 4 ds))))
     (find (is_exists o concl) cs)) THEN
  MG_GP_USE_TAC
   ["qb"; "hq"; "pp"; "p2"; "vlo"; "cov"; "g0"; "dat"; "cb"; "cc"; "un";
    "ufix"; "bp"; "xJ"; "xp"; "fix"; "ceq"]
   (fun l ->
      let ceq = last l and l16 = butlast l in
      REWRITE_TAC[el 2 (CONJUNCTS(MATCH_MP MG_IP_PARTS ceq))] THEN
      ACCEPT_TAC(MATCH_MP lem (end_itlist CONJ l16))));;

(* ------------------------------------------------------------------------- *)
(* The statement at the level 2 p at every place, from the instances and the *)
(* genus 0 of X_0(2) over the residue fields.                                *)
(* ------------------------------------------------------------------------- *)

let MG_GP_HYP_OF_INSTANCE = mg_cover_gp_prove
 (`!k:A ring.
     (!(h:real->A) p v m.
          qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
          prime p /\ ~(p = 2) /\ valuation_lies_over k (v,m) p
          ==> (?c d. mg_ip_instance k h 2 p (v,m) c d) /\
              curve_genus
               (subfield_generated
                 (x0_function_field
                    (quotient_ring (subring_generated k v) m) 2)
                 (IMAGE
                   (laurent_const
                      (quotient_ring (subring_generated k v) m) o
                    ring_coset (subring_generated k v) m) v),
                x0_function_field
                  (quotient_ring (subring_generated k v) m) 2) I = 0)
     ==> !(h:real->A) (p:num) v m (n:num) (u:num->A) (b:num->A) x.
       qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
       prime p /\ ~(p = 2) /\ valuation_lies_over k (v,m) p /\
       (!i. i < n ==> ring_unit (subring_generated k v) (u i)) /\
       (!i s. i < n /\
              s IN group_carrier
                    (inertia_group (subfield_generated k {},k) I
                       (ring_of_integers k)
                       (m INTER ring_carrier(ring_of_integers k)))
              ==> s(u i) = u i) /\
       (!i. i < n ==> b i IN ring_carrier k /\ ring_pow k (b i) p = u i) /\
       x IN group_carrier(jzero k h (2 * p)) /\
       group_pow (jzero k h (2 * p)) x p = group_id(jzero k h (2 * p)) /\
       (!s. s IN group_carrier
                  (inertia_group (subfield_generated k {},k) I
                     (ring_of_integers k)
                     (m INTER ring_carrier(ring_of_integers k))) /\
            (!z. z IN ring_carrier k /\ ring_pow k z p = ring_1 k
                 ==> s z = z) /\
            (!i. i < n ==> s(b i) = b i)
            ==> IMAGE (frag_extend
                        (frag_of o IMAGE (laurent_coeffmap (k,k) s))) x = x)
       ==> x IN mg_ip_finpart k h 2 p (v,m) p`,
  GEN_TAC THEN DISCH_THEN(LABEL_TAC "inst") THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let c5,c6 = chop_list 5 cs in
    USE_THEN "inst" (fun inst ->
      let ig = MATCH_MP inst (end_itlist CONJ c5) in
      ACCEPT_TAC(MATCH_MP MG_GP_FINPART_OF_INSTANCE
        (end_itlist CONJ (c5 @ [CONJUNCT1 ig; CONJUNCT2 ig] @ c6))))));;

(* ------------------------------------------------------------------------- *)
(* The interface and type_invention_error as they were.                      *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_gp_join_saved_interface;;
type_invention_error := mg_cover_gp_join_saved_tie;;
