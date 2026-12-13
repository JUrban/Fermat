(* ========================================================================= *)
(* THE INERTIA GROUP AT q ON THE TORSION OF J_0(N q) PRIME TO q.             *)
(*                                                                           *)
(* For a covering of X_0(N q) by two charts with given witnesses (the        *)
(* setting of X0NQ_FROBENIUS_AUTOMORPHISM), the inertia group at a place     *)
(* (v,m) over q and n prime to q:                                            *)
(*  - X0_FUNCTION_FIELD_OF_NUM_NONZERO: n is not 0 in the function field of  *)
(*    X_0(N) over a field of characteristic q.                               *)
(*  - X0NQ_INERTIA_TORSION_FIXED: a good class killed by n is fixed by the   *)
(*    inertia group (CURVE_COVER_INERT_TORSION_FIXED at the instance).       *)
(*  - X0NQ_INERTIA_TORSION_MONODROMY: for a class x killed by n and sg in    *)
(*    the inertia group the class sg x / x is good, killed by n, has a       *)
(*    specialization with the trivial pair of classes of the residue curve,  *)
(*    and is fixed by the inertia group (CURVE_COVER_KERNEL_INERT_MONODROMY  *)
(*    at the instance).                                                      *)
(*  - X0NQ_INERTIA_MONODROMY_FIXED: for x of order prime to q the class      *)
(*    sg x / x is fixed by the inertia group.                                *)
(* Every element of the inertia group is an inertial map of the covering:    *)
(* X0NQ_INERTIA_AUTOMORPHISM.                                                *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0inst_torsion_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_group_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_cover_base.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_group.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_inertia.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "Elliptic/diophantine.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_auto_base.ml";;
type_invention_error := false;;
needs "FLT/modcurve_placespeccentre.ml";;
type_invention_error := false;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
needs "FLT/ribbon.ml";;
type_invention_error := false;;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
needs "FLT/toricdichotomy.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
type_invention_error := true;;

let mg_x0inst_torsion_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A number prime to q is not 0 in the function field of X_0(N) over a field *)
(* of characteristic q.                                                      *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_OF_NUM_NONZERO = prove
 (`!(k:A ring) N q n.
        field k /\ ring_char k = q /\ prime q /\ ~(N = 0) /\ coprime(n,q)
        ==> ~(ring_of_num (x0_function_field k N) n =
              ring_0 (x0_function_field k N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`]
    X0_FUNCTION_FIELD_LAURENT_CONST_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE o
             MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
  UNDISCH_TAC `coprime(n:num,q)` THEN
  ASM_SIMP_TAC[GSYM PRIME_COPRIME_EQ] THEN MESON_TAC[COPRIME_SYM]);;

(* ------------------------------------------------------------------------- *)
(* A good class killed by n, n prime to q, is fixed by the inertia group.    *)
(* ------------------------------------------------------------------------- *)

let X0NQ_INERTIA_TORSION_FIXED = prove
 (`
    !(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv
        (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) sppic (kr:C ring)
        (res:B->C) redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs sg n x.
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
           /\ place_spec_reduce_fst k0 hq N q sp W = xs e}) /\ sg IN
           group_carrier(inertia_group (rational_field,k0) hq
           (subring_generated k0 v) m) /\ coprime(n,q) /\
       curve_cover_good_class (k0,modular_function_field_bar k0 hq (N *
           q)) (laurent_const k0) v (x0_function_field k N,laurent_const k o
           red) (({W | curve_place (k0,modular_function_field_bar k0 hq (N *
           q)) (laurent_const k0) W /\ place_spec_strict_fst k k0 hq N q sp W}
           UNION x0nq_fixed_dom_fst k k0 hq N q v red sp (ss_places q N
           k)),place_spec_reduce_fst k0 hq N q sp) (({W | curve_place
           (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W
           /\ place_spec_strict_snd k k0 hq N q sp W} UNION x0nq_fixed_dom_snd
           k k0 hq N q v red sp (ss_places q N k)),place_spec_reduce_snd k0 hq
           N q sp) x /\
       group_pow (curve_pic0 (k0,modular_function_field_bar k0 hq (N * q))
           (laurent_const k0)) x n = group_id (curve_pic0
           (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0))
       ==> IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k0,k0)
           sg))) x = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `v:B->bool`;
                 `m:B->bool`; `red:B->A`] X0NQ_COVER_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `q:num`; `n:num`]
    X0_FUNCTION_FIELD_OF_NUM_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(INST
   [`(\e. IMAGE (FST(arith_frob_c (k:A ring) q N)) (xs e)):
     num->(((1->num)->A)#((1->num)->A)->bool)->bool`,
    `xt:num->(((1->num)->A)#((1->num)->A)->bool)->bool`]
   (SPEC_ALL X0NQ_INERTIA_AUTOMORPHISM)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_COVER_INERT_TORSION_FIXED)) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`laurent_coeffmap (k0:B ring,k0) sg`; `sg:B->B`; `n:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The monodromy on the torsion prime to q: for x killed by n and sg in the  *)
(* inertia group the class sg x / x is good, killed by n, has the trivial    *)
(* pair, and is fixed by the inertia group.                                  *)
(* ------------------------------------------------------------------------- *)

let X0NQ_INERTIA_TORSION_MONODROMY = prove
 (`
    !(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv
        (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) sppic (kr:C ring)
        (res:B->C) redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs sg n x.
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
           /\ place_spec_reduce_fst k0 hq N q sp W = xs e}) /\ sg IN
           group_carrier(inertia_group (rational_field,k0) hq
           (subring_generated k0 v) m) /\ coprime(n,q) /\
       x IN group_carrier (curve_pic0 (k0,modular_function_field_bar k0 hq
           (N * q)) (laurent_const k0)) /\
       group_pow (curve_pic0 (k0,modular_function_field_bar k0 hq (N * q))
           (laurent_const k0)) x n = group_id (curve_pic0
           (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0))
       ==> curve_cover_good_class (k0,modular_function_field_bar k0 hq (N
           * q)) (laurent_const k0) v (x0_function_field k N,laurent_const k o
           red) (({W | curve_place (k0,modular_function_field_bar k0 hq (N *
           q)) (laurent_const k0) W /\ place_spec_strict_fst k k0 hq N q sp W}
           UNION x0nq_fixed_dom_fst k k0 hq N q v red sp (ss_places q N
           k)),place_spec_reduce_fst k0 hq N q sp) (({W | curve_place
           (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W
           /\ place_spec_strict_snd k k0 hq N q sp W} UNION x0nq_fixed_dom_snd
           k k0 hq N q v red sp (ss_places q N k)),place_spec_reduce_snd k0 hq
           N q sp) (group_div (curve_pic0 (k0,modular_function_field_bar k0 hq
           (N * q)) (laurent_const k0)) (IMAGE (frag_extend (frag_of o IMAGE
           (laurent_coeffmap (k0,k0) sg))) x) x) /\
           group_pow (curve_pic0 (k0,modular_function_field_bar k0 hq (N *
               q)) (laurent_const k0)) (group_div (curve_pic0
               (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const
               k0)) (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap
               (k0,k0) sg))) x) x) n = group_id (curve_pic0
               (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const
               k0)) /\
           curve_glued_to_pic0_pair (subfield_generated (x0_function_field
               k N) (IMAGE (laurent_const k o red) v),x0_function_field k N) I
               (curve_cover_nodes mm (xs,(\e. IMAGE (FST(arith_frob_c k q N))
               (xs e)))) (curve_cover_sp (k0,modular_function_field_bar k0 hq
               (N * q)) (laurent_const k0) v (x0_function_field k
               N,laurent_const k o red) (({W | curve_place
               (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const
               k0) W /\ place_spec_strict_fst k k0 hq N q sp W} UNION
               x0nq_fixed_dom_fst k k0 hq N q v red sp (ss_places q N
               k)),place_spec_reduce_fst k0 hq N q sp) (({W | curve_place
               (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const
               k0) W /\ place_spec_strict_snd k k0 hq N q sp W} UNION
               x0nq_fixed_dom_snd k k0 hq N q v red sp (ss_places q N
               k)),place_spec_reduce_snd k0 hq N q sp) (curve_cover_nodes mm
               (xs,(\e. IMAGE (FST(arith_frob_c k q N)) (xs e)))) (group_div
               (curve_pic0 (k0,modular_function_field_bar k0 hq (N * q))
               (laurent_const k0)) (IMAGE (frag_extend (frag_of o IMAGE
               (laurent_coeffmap (k0,k0) sg))) x) x)) = (group_id (curve_pic0
               (subfield_generated (x0_function_field k N) (IMAGE
               (laurent_const k o red) v),x0_function_field k N) I),group_id
               (curve_pic0 (subfield_generated (x0_function_field k N) (IMAGE
               (laurent_const k o red) v),x0_function_field k N) I)) /\
           (!s. s IN group_carrier(inertia_group (rational_field,k0) hq
               (subring_generated k0 v) m) ==> IMAGE (frag_extend (frag_of o
               IMAGE (laurent_coeffmap (k0,k0) s))) (group_div (curve_pic0
               (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const
               k0)) (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap
               (k0,k0) sg))) x) x) = group_div (curve_pic0
               (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const
               k0)) (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap
               (k0,k0) sg))) x) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `v:B->bool`;
                 `m:B->bool`; `red:B->A`] X0NQ_COVER_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `q:num`; `n:num`]
    X0_FUNCTION_FIELD_OF_NUM_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(INST
   [`(\e. IMAGE (FST(arith_frob_c (k:A ring) q N)) (xs e)):
     num->(((1->num)->A)#((1->num)->A)->bool)->bool`,
    `xt:num->(((1->num)->A)#((1->num)->A)->bool)->bool`]
   (SPEC_ALL X0NQ_INERTIA_AUTOMORPHISM)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_COVER_KERNEL_INERT_MONODROMY)) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`laurent_coeffmap (k0:B ring,k0) sg`; `sg:B->B`; `n:num`;
    `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th);
                CONJUNCT1(CONJUNCT2(CONJUNCT2 th))] THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
  X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `s:B->B` THEN
  MP_TAC(INST
   [`(\e. IMAGE (FST(arith_frob_c (k:A ring) q N)) (xs e)):
     num->(((1->num)->A)#((1->num)->A)->bool)->bool`,
    `xt:num->(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `s:B->B`,`sg:B->B`]
   (SPEC_ALL X0NQ_INERTIA_AUTOMORPHISM)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For x of order prime to q and sg in the inertia group the class sg x / x  *)
(* is fixed by the inertia group.                                            *)
(* ------------------------------------------------------------------------- *)

let X0NQ_INERTIA_MONODROMY_FIXED = prove
 (`
    !(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv
        (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) sppic (kr:C ring)
        (res:B->C) redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs sg x.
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
           /\ place_spec_reduce_fst k0 hq N q sp W = xs e}) /\ sg IN
           group_carrier(inertia_group (rational_field,k0) hq
           (subring_generated k0 v) m) /\
       x IN group_carrier (jzero k0 hq (N * q)) /\ prime_to_torsion q
           (jzero k0 hq (N * q)) x
       ==> !s. s IN group_carrier(inertia_group (rational_field,k0) hq
           (subring_generated k0 v) m) ==> IMAGE (frag_extend (frag_of o IMAGE
           (laurent_coeffmap (k0,k0) s))) (group_mul (jzero k0 hq (N * q))
           (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k0,k0)
           sg))) x) (group_inv (jzero k0 hq (N * q)) x)) = group_mul (jzero k0
           hq (N * q)) (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap
           (k0,k0) sg))) x) (group_inv (jzero k0 hq (N * q)) x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[jzero] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [prime_to_torsion]) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `coprime(n:num,q)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_COPRIME_EQ; COPRIME_SYM]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL X0NQ_INERTIA_TORSION_MONODROMY) THEN
  ASM_REWRITE_TAC[group_div] THEN
  DISCH_THEN(ACCEPT_TAC o last o CONJUNCTS));;

the_interface := mg_x0inst_torsion_saved_interface;;
type_invention_error := mg_x0inst_torsion_saved_tie;;
