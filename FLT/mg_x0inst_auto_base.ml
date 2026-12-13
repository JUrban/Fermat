(* ========================================================================= *)
(* THE INERTIA GROUP AND THE FROBENIUS ELEMENTS OF A PLACE OVER q ON THE     *)
(* COVERING OF X_0(N q) BY TWO CHARTS: THE STATEMENTS WITHOUT PREMISE.       *)
(*                                                                           *)
(* For an automorphism sg of an algebraic closure k0 of the rationals with a *)
(* valuation ring v over q, the pair (coefficient map of sg, sg) is a        *)
(* candidate for an automorphism of a covering by two charts                 *)
(* (curve_cover_automorphism). For a covering of the function field of       *)
(* X_0(N q) over k0 given with its charts, domains, place maps and annuli:   *)
(*  - X0NQ_REDUCE_INERTIA, X0NQ_REDUCE_FROBENIUS: the two reductions of a    *)
(*    place of level N q under an element of the inertia group (kept) and    *)
(*    under a Frobenius element (moved by the Frobenius map on the places of *)
(*    the residue curve);                                                    *)
(*  - X0_COEFFMAP_FROBENIUS_FACTS: the coefficient map of the q-th power map *)
(*    on the function field of X_0(N) over an algebraically closed field of  *)
(*    characteristic q;                                                      *)
(*  - X0NQ_INERTIA_AUTOMORPHISM: every element of the inertia group is an    *)
(*    inertial map of the covering;                                          *)
(*  - X0NQ_FROBENIUS_AUTOMORPHISM: a Frobenius element is an automorphism of *)
(*    the covering that keeps the charts, with the coefficient map of the    *)
(*    q-th power map as residue maps and the Frobenius permutation of the    *)
(*    crossings.                                                             *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0inst_auto_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0inst_galois.ml";;
type_invention_error := true;;

let mg_x0inst_auto_base_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The two reductions of a place of level N q under an element of the        *)
(* inertia group (kept) and under a Frobenius element (moved by the          *)
(* Frobenius map on the places of the residue curve).                        *)
(* ------------------------------------------------------------------------- *)

let X0NQ_REDUCE_INERTIA = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) sppic sg W.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ valuation_lies_over k0 (v,m) q /\
        place_specialization k k0 hq N q v m red sp sppic /\
        sg IN group_carrier(inertia_group (rational_field,k0) hq
                              (subring_generated k0 v) m) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W
        ==> place_spec_reduce_fst k0 hq N q sp
              (IMAGE (laurent_coeffmap (k0,k0) sg) W) =
            place_spec_reduce_fst k0 hq N q sp W /\
            place_spec_reduce_snd k0 hq N q sp
              (IMAGE (laurent_coeffmap (k0,k0) sg) W) =
            place_spec_reduce_snd k0 hq N q sp W`,
  REPEAT GEN_TAC THEN REWRITE_TAC[valuation_lies_over] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   MODULAR_FUNCTION_FIELD_BAR_RESTRICT_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [place_specialization]) THEN
  REWRITE_TAC[place_spec_d6_inertia] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PLACE_SPEC_REDUCE_FST_ARITHMETIC_GALOIS_SMUL THEN
    MAP_EVERY EXISTS_TAC [`v:B->bool`; `m:B->bool`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC PLACE_SPEC_REDUCE_SND_ARITHMETIC_GALOIS_SMUL THEN
    MAP_EVERY EXISTS_TAC [`v:B->bool`; `m:B->bool`] THEN ASM_REWRITE_TAC[]]);;

let X0NQ_REDUCE_FROBENIUS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) sppic sg W.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\
        place_specialization k k0 hq N q v m red sp sppic /\
        is_frobenius_at (rational_field,k0) hq (v,m) q sg /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W
        ==> place_spec_reduce_fst k0 hq N q sp
              (IMAGE (laurent_coeffmap (k0,k0) sg) W) =
            frob_on_places_geom_level k q N
              (place_spec_reduce_fst k0 hq N q sp W) /\
            place_spec_reduce_snd k0 hq N q sp
              (IMAGE (laurent_coeffmap (k0,k0) sg) W) =
            frob_on_places_geom_level k q N
              (place_spec_reduce_snd k0 hq N q sp W)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   MODULAR_FUNCTION_FIELD_BAR_RESTRICT_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_automorphism k0 (sg:B->B) /\ ~(q = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IS_FROBENIUS_AT_IMP_RING_AUTOMORPHISM; PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(W:(((1->num)->B)#((1->num)->B)->bool)->bool) SUBSET
    ring_carrier(laurent_field k0)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                  (laurent_const k0) W` THEN
    REWRITE_TAC[curve_place; valuation_subring; subring_of] THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
      MODULAR_FUNCTION_FIELD_BAR_SUBSET_LAURENT) THEN
    SET_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [place_specialization]) THEN
  REWRITE_TAC[place_spec_d6_frobenius] THEN STRIP_TAC THEN
  REWRITE_TAC[place_spec_reduce_fst; place_spec_reduce_snd] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `sg:B->B`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   HECKE_ALPHA_BAR_RESTRICT_COEFFMAP) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `sg:B->B`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   HECKE_BETA_BAR_RESTRICT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient map of the q-th power map on the function field of X_0(N) *)
(* over an algebraically closed field k of characteristic q: a ring          *)
(* automorphism that acts on the constants by the q-th power, and on the     *)
(* places as the Frobenius map on places.                                    *)
(* ------------------------------------------------------------------------- *)

let X0_COEFFMAP_FROBENIUS_FACTS = prove
 (`!(k:A ring) q N.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0)
        ==> ring_automorphism (x0_function_field k N)
              (laurent_coeffmap (k,k) (\a. ring_pow k a q)) /\
            (!c. c IN ring_carrier k
                 ==> laurent_coeffmap (k,k) (\a. ring_pow k a q)
                       (laurent_const k c) =
                     laurent_const k (ring_pow k c q)) /\
            (!y. curve_place (k,x0_function_field k N) (laurent_const k) y
                 ==> IMAGE (laurent_coeffmap (k,k) (\a. ring_pow k a q)) y =
                     frob_on_places_geom_level k q N y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `perfect_field (k:A ring) /\ field k` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT;
                  algebraically_closed_field];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (\a:A. ring_pow k a q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
    ASM_REWRITE_TAC[ring_endomorphism] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(x0_function_field k N)
        ==> FST(arith_frob_c (k:A ring) q N) x =
            laurent_coeffmap (k,k) (\a. ring_pow k a q) x`
  ASSUME_TAC THENL [SIMP_TAC[arith_frob_c]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_AUTOMORPHISM_EQ THEN
    EXISTS_TAC `FST(arith_frob_c (k:A ring) q N)` THEN
    ASM_SIMP_TAC[ARITH_FROB_C_RING_AUTOMORPHISM];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `\a:A. ring_pow k a q`; `c:A`]
      LAURENT_COEFFMAP_CONST) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `y:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
    DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `IMAGE (FST(arith_frob_c (k:A ring) q N))
            (y:(((1->num)->A)#((1->num)->A)->bool)->bool)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `(!x:A. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
      UNDISCH_TAC
       `curve_place (k:A ring,x0_function_field k N) (laurent_const k) y` THEN
      REWRITE_TAC[curve_place; valuation_subring; subring_of; SUBSET] THEN
      STRIP_TAC THEN ASM_MESON_TAC[];
      MATCH_MP_TAC ARITH_FROB_C_SMUL_EQ_FROB_ON_PLACES THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Every element of the inertia group is an inertial map of the covering.    *)
(* ------------------------------------------------------------------------- *)

let X0NQ_INERTIA_AUTOMORPHISM = prove
 (`
    !(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv
        (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) sppic (kr:C ring)
        (res:B->C) redbar iota w1 r1 w2 r2 mm adom xs xt sg.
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
           /\ place_spec_reduce_fst k0 hq N q sp W = xs e}) /\ sg IN
           group_carrier(inertia_group (rational_field,k0) hq
           (subring_generated k0 v) m)
       ==> curve_cover_automorphism (k0,modular_function_field_bar k0 hq
           (N * q)) (laurent_const k0) (v,abv)
             (x0_function_field k N,laurent_const k o red)
             (w1,iota o r1) (({W | curve_place
                 (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const
                 k0) W /\ place_spec_strict_fst k k0 hq N q sp W} UNION
                 x0nq_fixed_dom_fst k k0 hq N q v red sp (ss_places q N
                 k)),place_spec_reduce_fst k0 hq N q sp)
             (w2,iota o r2) (({W | curve_place
                 (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const
                 k0) W /\ place_spec_strict_snd k k0 hq N q sp W} UNION
                 x0nq_fixed_dom_snd k k0 hq N q v red sp (ss_places q N
                 k)),place_spec_reduce_snd k0 hq N q sp)
             mm adom (xs,xt) F (I,I,I) (laurent_coeffmap (k0,k0) sg,sg)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[field_extension; ring_monomorphism] o
    CONJUNCT1 o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  MP_TAC(ISPECL [`hq:real->B`; `rational_field`; `k0:B ring`; `k:A ring`;
                 `v:B->bool`; `m:B->bool`; `red:B->A`; `sg:B->B`]
    INERTIA_GROUP_RESIDUE_MAP_FIXED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`hq:real->B`; `rational_field`; `k0:B ring`; `v:B->bool`;
                 `m:B->bool`; `sg:B->B`]
    DECOMPOSITION_GROUP_VALUATION_SUBRING_STABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N * q = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ; MULT_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_PLACE_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(!P. P IN
         ({W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                           (laurent_const k0) W /\
               place_spec_strict_fst (k:A ring) (k0:B ring) hq N q sp W} UNION
          x0nq_fixed_dom_fst k k0 hq N q v red sp (ss_places q N k))
         ==> curve_place (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) P) /\
    (!P. P IN
         ({W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                           (laurent_const k0) W /\
               place_spec_strict_snd (k:A ring) (k0:B ring) hq N q sp W} UNION
          x0nq_fixed_dom_snd k k0 hq N q v red sp (ss_places q N k))
         ==> curve_place (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) P)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_UNION; IN_ELIM_THM; x0nq_fixed_dom_fst;
                x0nq_fixed_dom_snd] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[CURVE_COVER_AUTOMORPHISM_INERTIAL] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`; `sg:B->B`]
      LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM) THEN
    ASM_REWRITE_TAC[GSYM modular_function_field_bar];
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFFMAP_CONST THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`; `v:B->bool`;
                   `m:B->bool`; `abv:B->real`; `sg:B->B`; `c:B`]
      X0NQ_ABV_DECOMPOSITION) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[o_THM];
    X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN MP_TAC(SPEC_ALL X0NQ_CHART_INERTIA) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN MP_TAC(SPEC_ALL X0NQ_CHART_INERTIA) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `P:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(INST [`P:(((1->num)->B)#((1->num)->B)->bool)->bool`,
                   `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
        (SPEC_ALL X0NQ_DOM_GALOIS)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MP_TAC(INST [`P:(((1->num)->B)#((1->num)->B)->bool)->bool`,
                   `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
        (SPEC_ALL X0NQ_REDUCE_INERTIA)) THEN
      ASM_SIMP_TAC[]];
    X_GEN_TAC `P:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(INST [`P:(((1->num)->B)#((1->num)->B)->bool)->bool`,
                   `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
        (SPEC_ALL X0NQ_DOM_GALOIS)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MP_TAC(INST [`P:(((1->num)->B)#((1->num)->B)->bool)->bool`,
                   `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
        (SPEC_ALL X0NQ_REDUCE_INERTIA)) THEN
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC
     [`e:num`; `P:(((1->num)->B)#((1->num)->B)->bool)->bool`] THEN
    STRIP_TAC THEN
    UNDISCH_TAC
     `(P:(((1->num)->B)#((1->num)->B)->bool)->bool) IN adom (e:num)` THEN
    ASM_SIMP_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(INST [`P:(((1->num)->B)#((1->num)->B)->bool)->bool`,
                 `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
      (SPEC_ALL X0NQ_REDUCE_INERTIA)) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A Frobenius element is an automorphism of the covering that keeps the     *)
(* charts: its residue maps are the coefficient map of the q-th power map,   *)
(* and it permutes the crossings as the Frobenius map permutes the           *)
(* supersingular places.                                                     *)
(* ------------------------------------------------------------------------- *)

let X0NQ_FROBENIUS_AUTOMORPHISM = prove
 (`
    !(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv
        (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) sppic (kr:C ring)
        (res:B->C) redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs sg.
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
           /\ place_spec_reduce_fst k0 hq N q sp W = xs e}) /\ is_frobenius_at
           (rational_field,k0) hq (v,m) q sg
       ==> ?pe. curve_cover_automorphism (k0,modular_function_field_bar k0
           hq (N * q)) (laurent_const k0) (v,abv)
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
                mm adom (xs,(\e. IMAGE (FST(arith_frob_c k q N)) (xs e)))
                F (laurent_coeffmap (k,k) (\a. ring_pow k a
                    q),laurent_coeffmap (k,k) (\a. ring_pow k a q),pe)
                    (laurent_coeffmap (k0,k0) sg,sg) /\
                (!e. e < mm ==> xs (pe e) = IMAGE (FST(arith_frob_c k q
                    N)) (xs e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[field_extension; ring_monomorphism] o
    CONJUNCT1 o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  MP_TAC(ISPECL [`hq:real->B`; `rational_field`; `k0:B ring`; `k:A ring`;
                 `v:B->bool`; `m:B->bool`; `red:B->A`; `q:num`; `sg:B->B`]
    FROBENIUS_ELEMENT_RESIDUE_MAP_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`hq:real->B`; `rational_field`; `k0:B ring`; `v:B->bool`;
                 `m:B->bool`; `sg:B->B`]
    DECOMPOSITION_GROUP_VALUATION_SUBRING_STABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `v:B->bool`;
                 `m:B->bool`; `red:B->A`] X0NQ_COVER_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
    X0_COEFFMAP_FROBENIUS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`] X0_FROB_ON_PLACES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `!y. curve_place (k,x0_function_field k N) (laurent_const k) y
          ==> curve_place (k,x0_function_field k N) (laurent_const k)
                (IMAGE (FST(arith_frob_c (k:A ring) q N)) y) /\
              frob_on_places_geom_level k q N y =
              IMAGE (FST(arith_frob_c k q N)) y`
    (LABEL_TAC "fr1") THENL [MESON_TAC[th]; ALL_TAC]) THEN
  SUBGOAL_THEN `~(N * q = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ; MULT_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_PLACE_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  (* The crossings: xs enumerates the supersingular places.                *)
  SUBGOAL_THEN
   `(!x. x IN ss_places q N (k:A ring) ==> ?e. e < mm /\ xs e = x) /\
    (!e e'. e < mm /\ e' < mm /\
            IMAGE (FST(arith_frob_c (k:A ring) q N)) (xs e) =
            IMAGE (FST(arith_frob_c k q N)) (xs e')
            ==> e = e') /\
    (!e. e < mm ==> xs e IN ss_places q N (k:A ring))`
  (CONJUNCTS_THEN2 (LABEL_TAC "nodesA")
    (CONJUNCTS_THEN2 (LABEL_TAC "nodesB") (LABEL_TAC "nodesC"))) THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
     [curve_two_component_covering]) THEN
    REWRITE_TAC[curve_annulus_attached] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e < mm
        ==> curve_place (k,x0_function_field k N) (laurent_const k) (xs e) /\
            curve_place (k,x0_function_field k N) (laurent_const k)
              (IMAGE (FST(arith_frob_c (k:A ring) q N)) (xs e)) /\
            IMAGE (FST(arith_frob_c k q N)) (xs e) IN ss_places q N k`
  (LABEL_TAC "plc") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_place (k,x0_function_field k N) (laurent_const k)
        ((xs:num->(((1->num)->A)#((1->num)->A)->bool)->bool) e)`
    ASSUME_TAC THENL
     [USE_THEN "nodesC" (fun th ->
        MP_TAC(MATCH_MP th (ASSUME `(e:num) < mm`))) THEN
      REWRITE_TAC[SS_PLACES; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC ARITH_FROB_C_SMUL_MEM_SS_PLACES THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?pe. !e. e < mm
             ==> pe e < mm /\
                 xs (pe e) = IMAGE (FST(arith_frob_c (k:A ring) q N)) (xs e)`
  (X_CHOOSE_THEN `pe:num->num` (LABEL_TAC "pe")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "nodesA" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `pe:num->num` THEN
  SUBGOAL_THEN
   `(!P. P IN
         ({W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                           (laurent_const k0) W /\
               place_spec_strict_fst (k:A ring) (k0:B ring) hq N q sp W} UNION
          x0nq_fixed_dom_fst k k0 hq N q v red sp (ss_places q N k))
         ==> curve_place (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) P) /\
    (!P. P IN
         ({W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                           (laurent_const k0) W /\
               place_spec_strict_snd (k:A ring) (k0:B ring) hq N q sp W} UNION
          x0nq_fixed_dom_snd k k0 hq N q v red sp (ss_places q N k))
         ==> curve_place (k0,modular_function_field_bar k0 hq (N * q))
                         (laurent_const k0) P)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_UNION; IN_ELIM_THM; x0nq_fixed_dom_fst;
                x0nq_fixed_dom_snd] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[CURVE_COVER_AUTOMORPHISM_KEEP] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`; `sg:B->B`]
      LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM) THEN
    ASM_REWRITE_TAC[GSYM modular_function_field_bar];
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFFMAP_CONST THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`; `v:B->bool`;
                   `m:B->bool`; `abv:B->real`; `sg:B->B`; `c:B`]
      X0NQ_ABV_DECOMPOSITION) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(red:B->A) a IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (red:B->A) v = ring_carrier k` THEN
      UNDISCH_TAC `(a:B) IN v` THEN SET_TAC[];
      ASM_SIMP_TAC[]];
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(red:B->A) a IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (red:B->A) v = ring_carrier k` THEN
      UNDISCH_TAC `(a:B) IN v` THEN SET_TAC[];
      ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[];
    USE_THEN "nodesB" MP_TAC THEN USE_THEN "pe" MP_TAC THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC
     [`e:num`; `P:(((1->num)->B)#((1->num)->B)->bool)->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "pe" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(e:num) < mm`))) THEN
    USE_THEN "plc" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(e:num) < mm`))) THEN
    UNDISCH_TAC
     `(P:(((1->num)->B)#((1->num)->B)->bool)->bool) IN adom (e:num)` THEN
    ASM_SIMP_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(INST [`P:(((1->num)->B)#((1->num)->B)->bool)->bool`,
                 `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
      (SPEC_ALL X0NQ_REDUCE_FROBENIUS)) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN MP_TAC(SPEC_ALL X0NQ_CHART_FROBENIUS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN MP_TAC(SPEC_ALL X0NQ_CHART_FROBENIUS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `P:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                  (laurent_const k0) P`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(INST [`P:(((1->num)->B)#((1->num)->B)->bool)->bool`,
                 `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
      (SPEC_ALL X0NQ_DOM_GALOIS_LEMMA)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
    CONJ_TAC THENL
     [MP_TAC(INST [`P:(((1->num)->B)#((1->num)->B)->bool)->bool`,
                   `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
        (SPEC_ALL X0NQ_DOM_GALOIS)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MP_TAC(INST [`P:(((1->num)->B)#((1->num)->B)->bool)->bool`,
                   `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
        (SPEC_ALL X0NQ_REDUCE_FROBENIUS)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `P:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                  (laurent_const k0) P`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(INST [`P:(((1->num)->B)#((1->num)->B)->bool)->bool`,
                 `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
      (SPEC_ALL X0NQ_DOM_GALOIS_LEMMA)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    CONJ_TAC THENL
     [MP_TAC(INST [`P:(((1->num)->B)#((1->num)->B)->bool)->bool`,
                   `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
        (SPEC_ALL X0NQ_DOM_GALOIS)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MP_TAC(INST [`P:(((1->num)->B)#((1->num)->B)->bool)->bool`,
                   `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
        (SPEC_ALL X0NQ_REDUCE_FROBENIUS)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "pe" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(e:num) < mm`))) THEN
    USE_THEN "plc" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(e:num) < mm`))) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

the_interface := mg_x0inst_auto_base_saved_interface;;
type_invention_error := mg_x0inst_auto_base_saved_tie;;
