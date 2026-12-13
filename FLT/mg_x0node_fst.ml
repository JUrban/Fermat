(* ========================================================================= *)
(* The first chart of a model of X_0(N q) on the places of strict first      *)
(* kind: the one-sided first divisor law and the value of the first smooth   *)
(* local ring.                                                               *)
(*                                                                           *)
(* A prolongation tuple that is a model over a place specialization, q a     *)
(* prime not dividing N. X0NQ_DIVISOR_LAW_FST_ONE_SIDED: the divisor of a    *)
(* unit f of w1, filtered to the places of strict first kind and pushed      *)
(* forward by the first reduction, has at every place u not fixed by the     *)
(* square of Frobenius the order of the first residue of f.                  *)
(* X0NQ_SMOOTH_LOCAL_RING_FST_VALUE: a function of w1 that is regular at the *)
(* places of strict first kind over the first reduction of W has a value a   *)
(* in v at W, and its first residue the value red a there.                   *)
(*                                                                           *)
(* The proofs. The Atkin-Lehner involution exchanges the two maps of the     *)
(* level N (X0NQ_ATKIN_LEHNER_BAR_LEGS, from the existence of an             *)
(* Atkin-Lehner automorphism), hence the two prolongations of the tuple and  *)
(* the two kinds of strict places: the first law is the second law at the    *)
(* image of f (FLT/mg_x0model_atkinlehner.ml). The value follows from the    *)
(* first law, which is the degree law of the first chart on a fibre          *)
(* (FLT/mg_x0node_fst_base.ml). The same on the second side:                 *)
(* X0NQ_SMOOTH_LOCAL_RING_SND_VALUE.                                         *)
(* ========================================================================= *)

let mg_x0node_fst_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_onesided.ml";;
type_invention_error := false;;
needs "FLT/modcurve_atkinlehnerexists.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_atkinlehner.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_fst_base.ml";;
type_invention_error := true;;

let mg_x0node_fst_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The involution exchanges the two maps of the level N                      *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ATKIN_LEHNER_BAR_LEGS = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\
        prime q /\ ~(q divides N)
        ==> (!x. x IN ring_carrier(modular_function_field_bar k0 hq N) ==>
            atkin_lehner_bar k0 hq N q (hecke_alpha_bar k0 N q x) =
            hecke_beta_bar k0 N q x) /\ (!x. x IN
            ring_carrier(modular_function_field_bar k0 hq N) ==>
            atkin_lehner_bar k0 hq N q (hecke_beta_bar k0 N q x) =
            hecke_alpha_bar k0 N q x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `q:num`]
    EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o
    MATCH_MP IS_ATKIN_LEHNER_AUT_FULL_ATKIN_LEHNER_INVOLUTION_FULL) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
    `atkin_lehner_involution_full N q`] GEOM_AUT_ATKIN_LEHNER_COMP_LEGS) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; ATKIN_LEHNER_INVOLUTION_FULL_GALOIS] THEN
  REWRITE_TAC[GSYM modular_function_field_bar; GSYM ATKIN_LEHNER_BAR]);;
(* ------------------------------------------------------------------------- *)
(* The one-sided first divisor law                                           *)
(* ------------------------------------------------------------------------- *)

let X0NQ_DIVISOR_LAW_FST_ONE_SIDED = prove
 (`
!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2. field k0 /\
    algebraically_closed_field k0 /\ algebraic_extension(rational_field,k0)
    hq /\ prime q /\ ~(N = 0) /\ valuation_lies_over k0 (v,m) q /\ field k /\
    ring_char k = q /\ ring_homomorphism(subring_generated k0 v,k) red /\
    hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq N q
    /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
    ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
    ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0 k0
    \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v red
    (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\ ~(q divides N) /\
    prolong_tuple_is_model k k0 hq q N v red sp kr
    (redbar,iota,(w1,r1),(w2,r2)) ==> !f D u. f IN w1 /\ ~(r1 f =
    ring_0(x0_function_field_full kr N)) /\ D IN
    group_carrier(free_abelian_group {W | curve_place
    (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W}) /\
    (!W. curve_place (k0,modular_function_field_bar k0 hq (N * q))
    (laurent_const k0) W ==> dest_frag D W = curve_ord
    (modular_function_field_bar k0 hq (N * q)) W f) /\ curve_place
    (k,x0_function_field k N) (laurent_const k) u /\
    ~(frob_on_places_geom_level k q N (frob_on_places_geom_level k q N u) =
    u) ==> dest_frag (frag_extend (frag_of o place_spec_reduce_fst k0 hq N q
    sp) (frag_extend (\W. if place_spec_strict_fst k k0 hq N q sp W then
    frag_of W else frag_0) D)) u = curve_ord (x0_function_field k N) u
    (iota(r1 f))
  `,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,k0) (hq:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_LEGS) THEN
  mg_x0node_ants [] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `red:B->A`; `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)`; `kr:C ring`; `res:B->C`;
        `redbar:C->A`;
    `(iota:(((1->num)->C)#((1->num)->C)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))`;
        `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
        `(r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))`;
        `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
        `(r2:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->C)#((1->num)->C)->bool))`]
   X0NQ_DIVISOR_LAW_FST_ONE_SIDED_OF_SND) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `v:B->bool`; `m:B->bool`; `red:B->A`;
      `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
      `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
      (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`; `kr:C ring`;
      `res:B->C`; `redbar:C->A`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))`;
      `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`] X0NQ_DIVISOR_LAW_SND_ONE_SIDED)
      THEN
  mg_x0node_ants [] THEN DISCH_THEN ACCEPT_TAC);;
(* ------------------------------------------------------------------------- *)
(* The value of the first smooth local ring                                  *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SMOOTH_LOCAL_RING_FST_VALUE = prove
 (`
!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 W r. field k0 /\
    algebraically_closed_field k0 /\ algebraic_extension(rational_field,k0)
    hq /\ prime q /\ ~(N = 0) /\ valuation_lies_over k0 (v,m) q /\ field k /\
    ring_char k = q /\ ring_homomorphism(subring_generated k0 v,k) red /\
    hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq N q
    /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
    ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
    ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0 k0
    \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v red
    (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\ algebraically_closed_field k /\
    ~(q divides N) /\ prolong_tuple_is_model k k0 hq q N v red sp kr
    (redbar,iota,(w1,r1),(w2,r2)) /\ curve_place
    (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) W /\
    place_spec_strict_fst k k0 hq N q sp W /\ r IN
    ring_carrier(modular_function_field_bar k0 hq (N * q)) /\ r IN w1 /\ r IN
    prolong_tuple_smooth_local_ring_fst k k0 hq q N sp w1
    (place_spec_reduce_fst k0 hq N q sp W) ==> ?a. a IN v /\ (r IN W /\ (r =
    laurent_const k0 a \/ &0 < curve_ord (modular_function_field_bar k0 hq (N
    * q)) W (ring_sub (modular_function_field_bar k0 hq (N * q)) r
    (laurent_const k0 a)))) /\ ((iota(r1 r)) IN (place_spec_reduce_fst k0 hq
    N q sp W) /\ ((iota(r1 r)) = laurent_const k (red a) \/ &0 < curve_ord
    (x0_function_field k N) (place_spec_reduce_fst k0 hq N q sp W) (ring_sub
    (x0_function_field k N) (iota(r1 r)) (laurent_const k (red a)))))
  `,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `v:B->bool`; `m:B->bool`; `red:B->A`;
      `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
      `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
      (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`; `kr:C ring`;
      `res:B->C`; `redbar:C->A`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))`;
      `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `W:((((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `r:((1->num)->B)#((1->num)->B)->bool`]
    X0NQ_SMOOTH_LOCAL_RING_FST_VALUE_OF_DIVISOR_LAW) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `v:B->bool`; `m:B->bool`; `red:B->A`;
      `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
      `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
      (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`; `kr:C ring`;
      `res:B->C`; `redbar:C->A`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))`;
      `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`] X0NQ_DIVISOR_LAW_FST_ONE_SIDED)
      THEN
  mg_x0node_ants [] THEN DISCH_THEN ACCEPT_TAC);;
(* ------------------------------------------------------------------------- *)
(* The value of the second smooth local ring                                 *)
(* ------------------------------------------------------------------------- *)

(* The same on the second side, from the one-sided second divisor law: a     *)
(* function of w2 that is regular at the places of strict second kind over   *)
(* the second reduction of W has a value a in v at W, and its second residue *)
(* the value red a there.                                                    *)
let X0NQ_SMOOTH_LOCAL_RING_SND_VALUE = prove
 (`
!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 W r.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq N
       q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
       ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
       ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
       k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v red
       (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\ algebraically_closed_field
       k /\ ~(q divides N) /\ prolong_tuple_is_model k k0 hq q N v red sp kr
       (redbar,iota,(w1,r1),(w2,r2)) /\
   curve_place (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const
       k0) W /\ place_spec_strict_snd k k0 hq N q sp W /\ r IN
       ring_carrier(modular_function_field_bar k0 hq (N * q)) /\ r IN w2 /\
   r IN prolong_tuple_smooth_local_ring_snd k k0 hq q N sp w2
       (place_spec_reduce_snd k0 hq N q sp W)
   ==> ?a. a IN v /\ (r IN W /\ (r = laurent_const k0 a \/ &0 < curve_ord
       (modular_function_field_bar k0 hq (N * q)) W (ring_sub
       (modular_function_field_bar k0 hq (N * q)) r (laurent_const k0 a))))
       /\
           ((iota(r2 r)) IN (place_spec_reduce_snd k0 hq N q sp W) /\
               ((iota(r2 r)) = laurent_const k (red a) \/ &0 < curve_ord
               (x0_function_field k N) (place_spec_reduce_snd k0 hq N q sp
               W) (ring_sub (x0_function_field k N) (iota(r2 r))
               (laurent_const k (red a)))))
  `,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `v:B->bool`; `m:B->bool`; `red:B->A`;
      `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
      `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
      (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`; `kr:C ring`;
      `res:B->C`; `redbar:C->A`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))`;
      `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `W:((((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `r:((1->num)->B)#((1->num)->B)->bool`]
    X0NQ_SMOOTH_LOCAL_RING_SND_VALUE_OF_DIVISOR_LAW) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `v:B->bool`; `m:B->bool`; `red:B->A`;
      `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
      ((((1->num)->A)#((1->num)->A)->bool)->bool)`;
      `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
      (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`; `kr:C ring`;
      `res:B->C`; `redbar:C->A`;
      `(iota:(((1->num)->C)#((1->num)->C)->bool)->
      (((1->num)->A)#((1->num)->A)->bool))`;
      `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r1:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`;
      `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
      `(r2:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->C)#((1->num)->C)->bool))`] X0NQ_DIVISOR_LAW_SND_ONE_SIDED)
      THEN
  mg_x0node_ants [] THEN DISCH_THEN ACCEPT_TAC);;
type_invention_error := mg_x0node_fst_saved_tie;;
the_interface := mg_x0node_fst_saved_interface;;
