(* ========================================================================= *)
(* THE INERTIA GROUP OF A PLACE OVER q ON THE COVERING OF X_0(N q) BY TWO    *)
(* CHARTS: THE CLAUSES ON THE DIVISORS.                                      *)
(*                                                                           *)
(* The covering of the function field of X_0(N q) over an algebraic closure  *)
(* k0 of the rationals with a valuation ring (v,m) over q has the annuli     *)
(* adom e with the parameters t1 e, t2 e (X0NQ_COVERING_EXPLICIT). Let ig be *)
(* the set of the pairs (coefficient map of sg, sg), sg in the inertia group *)
(* of (v,m). If every such coefficient map fixes the parameters t1 e, then   *)
(* ig satisfies the clauses of a group of automorphisms of the covering with *)
(* its inertia subgroup (curve_cover_group) that speak of ig alone:          *)
(*                                                                           *)
(*  - X0NQ_INERTIA_PAIRS_INERT: every pair is an inertial map of the         *)
(*    covering (X0NQ_INERTIA_AUTOMORPHISM for the set of the pairs; here the *)
(*    parameters play no role).                                              *)
(*  - X0NQ_INERTIA_ORBITS: for a divisor d fixed by ig the sum over the      *)
(*    places P of d in the annulus e of the multiplicity of P times          *)
(*    log |t1 e at P| is an integer multiple of log |q|                      *)
(*    (CURVE_COVER_ORBITS_OF_PARAMETERS: the product of the values of t1 e   *)
(*    at the places of d in the annulus is fixed by ig, so it is a unit of v *)
(*    times a power of q).                                                   *)
(*                                                                           *)
(* The base clauses for ig are X0NQ_INERTIA_BASE; the descent clause (a      *)
(* class fixed by ig is the class of a divisor fixed by ig) is               *)
(* X0NQ_INERTIA_DESCENT of FLT/mg_x0inst_descent.ml.                         *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0inst_orbits_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0inst_auto_base.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_base.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mg_cover_comp.ml";;
type_invention_error := true;;

let mg_x0inst_orbits_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Every pair (coefficient map of sg, sg), sg in the inertia group of (v,m), *)
(* is an inertial map of the covering: X0NQ_INERTIA_AUTOMORPHISM for the set *)
(* of the pairs.                                                             *)
(* ------------------------------------------------------------------------- *)

let X0NQ_INERTIA_PAIRS_INERT = prove
 (`
    !(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv
        (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) sppic (kr:C ring)
        (res:B->C) redbar iota w1 r1 w2 r2 mm adom xs xt.
       field k0 /\ algebraically_closed_field k0 /\
           algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
           ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\ field k /\
           ring_homomorphism(subring_generated k0 v,k) red /\ IMAGE red v =
           ring_carrier k /\ (!a. a IN v ==> (red a = ring_0 k <=> a = ring_0
           k0 \/ ~(ring_inv k0 a IN v))) /\ absolute_value k0 abv /\ (!a. a IN
           ring_carrier k0 ==> (a IN v <=> abv a <= &1)) /\
       place_specialization k k0 hq N q v m red sp sppic /\
       prolongation_tuple k k0 hq q N v red (kr,res)
           (redbar,iota,(w1,r1),(w2,r2)) /\
       (!e. e < mm ==> adom e = {W | curve_place
           (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W
           /\ place_spec_reduce_fst k0 hq N q sp W = xs e})
       ==> (!f tg. (f,tg) IN {(laurent_coeffmap (k0,k0) sg,sg) | sg | sg
           IN group_carrier(inertia_group (rational_field,k0) hq
           (subring_generated k0 v) m)}
                ==> curve_cover_automorphism
                    (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) (v,abv)
                (x0_function_field k N,laurent_const k o red)
                (w1,iota o r1) (({W | curve_place
                    (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W /\ place_spec_strict_fst k k0 hq N q
                    sp W} UNION x0nq_fixed_dom_fst k k0 hq N q v red sp
                    (ss_places q N k)),place_spec_reduce_fst k0 hq N q sp)
                (w2,iota o r2) (({W | curve_place
                    (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W /\ place_spec_strict_snd k k0 hq N q
                    sp W} UNION x0nq_fixed_dom_snd k k0 hq N q v red sp
                    (ss_places q N k)),place_spec_reduce_snd k0 hq N q sp)
                mm adom (xs,xt) F (I,I,I) (f,tg))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[X0NQ_INERTIA_PAIRS_FORALL] THEN
  X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL X0NQ_INERTIA_AUTOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* For a divisor d fixed by the pairs, the sum over the places P of d in the *)
(* annulus e of the multiplicity of P times log |t1 e at P| is an integer    *)
(* multiple of log |q|.                                                      *)
(* ------------------------------------------------------------------------- *)

let X0NQ_INERTIA_ORBITS = prove
 (`
    !(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv
        (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) sppic (kr:C ring)
        (res:B->C) redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
       field k0 /\ algebraically_closed_field k0 /\
           algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
           ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\ field k /\
           ring_homomorphism(subring_generated k0 v,k) red /\ IMAGE red v =
           ring_carrier k /\ (!a. a IN v ==> (red a = ring_0 k <=> a = ring_0
           k0 \/ ~(ring_inv k0 a IN v))) /\ absolute_value k0 abv /\ (!a. a IN
           ring_carrier k0 ==> (a IN v <=> abv a <= &1)) /\
       place_specialization k k0 hq N q v m red sp sppic /\
       prolongation_tuple k k0 hq q N v red (kr,res)
           (redbar,iota,(w1,r1),(w2,r2)) /\
       curve_two_component_covering (k0,modular_function_field_bar k0 hq
           (N * q)) (laurent_const k0)
         (v,abv,ring_of_num k0 q) (x0_function_field k N,laurent_const k o
             red)
         (w1,iota o r1) (({W | curve_place (k0,modular_function_field_bar
             k0 hq (N * q)) (laurent_const k0) W /\ place_spec_strict_fst k k0
             hq N q sp W} UNION x0nq_fixed_dom_fst k k0 hq N q v red sp
             (ss_places q N k)),ss_places q N k,place_spec_reduce_fst k0 hq N
             q sp)
         (w2,iota o r2) (({W | curve_place (k0,modular_function_field_bar
             k0 hq (N * q)) (laurent_const k0) W /\ place_spec_strict_snd k k0
             hq N q sp W} UNION x0nq_fixed_dom_snd k k0 hq N q v red sp
             (ss_places q N k)),ss_places q N k,place_spec_reduce_snd k0 hq N
             q sp)
         mm (adom,t1,t2,qe,wd) (xs,(\e. IMAGE (FST(arith_frob_c k q N))
             (xs e))) /\
       (!e. e < mm ==> adom e = {W | curve_place
           (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W
           /\ place_spec_reduce_fst k0 hq N q sp W = xs e}) /\
       (!e sg. e < mm /\ sg IN group_carrier(inertia_group
           (rational_field,k0) hq (subring_generated k0 v) m) ==>
           laurent_coeffmap (k0,k0) sg (t1 e) = t1 e)
       ==> (!e d. e < mm /\
                d IN group_carrier(free_abelian_group
                {P | curve_place (k0,modular_function_field_bar k0 hq (N *
                    q)) (laurent_const k0) P}) /\
                (!f tg. (f,tg) IN {(laurent_coeffmap (k0,k0) sg,sg) | sg |
                    sg IN group_carrier(inertia_group (rational_field,k0) hq
                    (subring_generated k0 v) m)} ==> frag_extend (frag_of o
                    IMAGE f) d = d)
                ==> ?j. sum {P | P IN frag_support d /\ P IN adom e}
                (\P. real_of_int(dest_frag d P) *
                log(abv(curve_eval (k0,modular_function_field_bar k0 hq (N
                    * q)) (laurent_const k0) P (t1 e)))) =
                real_of_int j * log(abv(ring_of_num k0 q)))`,
  let op = GEN_ALL(MATCH_MP
    (TAUT `(a /\ b ==> d) ==> a ==> b ==> d`)
    (SPEC_ALL CURVE_COVER_ORBITS_OF_PARAMETERS))
  and igt =
   `{(laurent_coeffmap (k0:B ring,k0) sg,sg) | sg |
     sg IN group_carrier(inertia_group (rational_field,k0) (hq:real->B)
                           (subring_generated k0 v) m)}` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o ISPEC igt o MATCH_MP op) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [W(fun (asl,w) -> MP_TAC(PART_MATCH (snd o dest_imp)
        X0NQ_INERTIA_PAIRS_INERT w)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
    MP_TAC(SPEC_ALL X0NQ_INERTIA_BASE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)];
    REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

the_interface := mg_x0inst_orbits_saved_interface;;
type_invention_error := mg_x0inst_orbits_saved_tie;;
