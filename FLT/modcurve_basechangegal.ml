(* ========================================================================= *)
(* Galois action on the base change of a subfield of Laurent series over Q:  *)
(* every Q-automorphism s0 of a subfield F0 of Q((q)) extends to an          *)
(* automorphism of the base change                                           *)
(* laurent_base_change (rational_field,l) h F0                               *)
(* (an element of its Galois group over l, base_change_aut of                *)
(* FLT/jonehecke.ml), compatibly with the coefficient map, and a group       *)
(* homomorphism G -> Aut(F0/Q) lifts to a group homomorphism into the        *)
(* Galois group of the base change over l.                                   *)
(*                                                                           *)
(* The homomorphism G -> Aut(F0/Q) is a group_homomorphism into              *)
(* galois_group(rational_field, subring_generated (laurent_field             *)
(* rational_field) (ring_carrier f0)) (laurent_const rational_field); the    *)
(* lift is a group_homomorphism into galois_group(l, laurent_base_change     *)
(* (rational_field,l) h f0) (laurent_const l); the coefficient map is        *)
(* laurent_coeffmap (rational_field,l) h.                                    *)
(* The other theorems are general lemmas; BASE_CHANGE_AUT_COMPOSE is a copy  *)
(* of a local lemma of FLT/jonediamondcomm.ml.                               *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

needs "Multivariate/transcendentals.ml";;
needs "FLT/modcurve_basechangeauto.ml";;
needs "FLT/jonediamondcomm.ml";;
needs "FLT/curveconstaut.ml";;

let modcurve_basechangegal_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* BASE_CHANGE_AUT_EXISTS: a ring automorphism s0 of F0 has a lift to        *)
(* the Galois group of the base change over l compatible with the            *)
(* coefficient map.                                                          *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_AUT_EXISTS = prove
 (`!(l:B ring) (h:real->B)
     (f0:(((1->num)->real)#((1->num)->real)->bool) ring) s0.
     field l /\ ring_homomorphism(rational_field,l) h /\
     ring_carrier f0 subfield_of laurent_field rational_field /\
     ring_automorphism (subring_generated (laurent_field rational_field)
                          (ring_carrier f0)) s0
     ==> ?s. s IN group_carrier (galois_group
               (l,laurent_base_change (rational_field,l) h f0)
               (laurent_const l)) /\
             is_base_change_aut_of l h f0 s0 s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`;
    `f0:(((1->num)->real)#((1->num)->real)->bool) ring`;
    `s0:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`]
    LAURENT_BASE_CHANGE_AUTOMORPHISM_COVER) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_automorphism]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `taub:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool)` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_TAC
    `tinv:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool)` o
    GEN_REWRITE_RULE I [ring_isomorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ISOMORPHISMS_PERMUTES_CARRIER)
      THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier (f0:(((1->num)->real)#((1->num)->real)->bool) ring)
        ==> laurent_coeffmap (rational_field,l) (h:real->B) z IN
            ring_carrier (laurent_field l)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`]
      RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; ring_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier l ==> laurent_const (l:B ring) c IN
         ring_carrier(laurent_base_change (rational_field,l) (h:real->B)
           (f0:(((1->num)->real)#((1->num)->real)->bool) ring))) /\
    (!y. y IN ring_carrier f0 ==>
         laurent_coeffmap (rational_field,l) h y IN
         ring_carrier(laurent_base_change (rational_field,l) h f0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[laurent_base_change] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_SIMP_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; LAURENT_CONST;
                 IN_UNION] THEN
    REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\x. if x IN ring_carrier (laurent_base_change (rational_field,l)
                 (h:real->B)
                 (f0:(((1->num)->real)#((1->num)->real)->bool) ring))
        then (taub:(((1->num)->B)#((1->num)->B)->bool)->
                   (((1->num)->B)#((1->num)->B)->bool)) x else x` THEN
  ASM_SIMP_TAC[IN_GALOIS_GROUP; is_base_change_aut_of]);;

(* ------------------------------------------------------------------------- *)
(* BASE_CHANGE_AUT_IN_GALOIS_GROUP: base_change_aut l h f0 s0 is such a      *)
(* lift.                                                                     *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_AUT_IN_GALOIS_GROUP = prove
 (`!(l:B ring) (h:real->B)
     (f0:(((1->num)->real)#((1->num)->real)->bool) ring) s0.
     field l /\ ring_homomorphism(rational_field,l) h /\
     ring_carrier f0 subfield_of laurent_field rational_field /\
     ring_automorphism (subring_generated (laurent_field rational_field)
                          (ring_carrier f0)) s0
     ==> base_change_aut l h f0 s0 IN group_carrier (galois_group
               (l,laurent_base_change (rational_field,l) h f0)
               (laurent_const l)) /\
         is_base_change_aut_of l h f0 s0 (base_change_aut l h f0 s0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    let th1 = MATCH_MP BASE_CHANGE_AUT_EXISTS th in
    REWRITE_TAC[base_change_aut; th1; SELECT_RULE th1]));;

(* ------------------------------------------------------------------------- *)
(* BASE_CHANGE_AUT_COMPOSE: base_change_aut respects composition (copy       *)
(* of a local lemma of FLT/jonediamondcomm.ml).                              *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_AUT_COMPOSE = prove
 (`!(l:B ring) (h:real->B) f0
     (s0:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
         num)->real)->bool)) t0.
     field l /\
     (?s. s IN group_carrier (galois_group (l:B ring,
        laurent_base_change (rational_field,l) (h:real->B)
            (f0:(((1->num)->real)#((1->num)->real)->bool) ring))
        (laurent_const l)) /\ is_base_change_aut_of l h f0 s0 s) /\
     (?t. t IN group_carrier (galois_group (l:B ring,
        laurent_base_change (rational_field,l) (h:real->B)
            (f0:(((1->num)->real)#((1->num)->real)->bool) ring))
        (laurent_const l)) /\ is_base_change_aut_of l h f0 t0 t) /\
     (!y. y IN ring_carrier f0 ==> t0 y IN ring_carrier f0)
     ==> base_change_aut l h f0 (s0 o t0) =
         base_change_aut l h f0 s0 o base_change_aut l h f0 t0`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!u0. (?s. s IN group_carrier (galois_group (l:B ring,
        laurent_base_change (rational_field,l) (h:real->B)
            (f0:(((1->num)->real)#((1->num)->real)->bool) ring))
        (laurent_const l)) /\ is_base_change_aut_of l h f0 u0 s)
         ==> base_change_aut l h f0 u0 IN group_carrier (galois_group (l:B
             ring,
        laurent_base_change (rational_field,l) (h:real->B)
            (f0:(((1->num)->real)#((1->num)->real)->bool) ring))
        (laurent_const l)) /\
             is_base_change_aut_of l h f0 u0 (base_change_aut l h f0 u0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    DISCH_THEN(fun th -> REWRITE_TAC[base_change_aut; th] THEN
                         MP_TAC(SELECT_RULE th)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `base_change_aut l h f0 s0 IN group_carrier (galois_group (l:B ring,
        laurent_base_change (rational_field,l) (h:real->B)
            (f0:(((1->num)->real)#((1->num)->real)->bool) ring))
        (laurent_const l)) /\
    is_base_change_aut_of l h f0 s0 (base_change_aut l h f0 s0) /\
    base_change_aut l h f0 t0 IN group_carrier (galois_group (l:B ring,
        laurent_base_change (rational_field,l) (h:real->B)
            (f0:(((1->num)->real)#((1->num)->real)->bool) ring))
        (laurent_const l)) /\
    is_base_change_aut_of l h f0 t0 (base_change_aut l h f0 t0)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `base_change_aut l h f0 s0 o base_change_aut l h f0 t0 IN group_carrier
       (galois_group (l:B ring,
        laurent_base_change (rational_field,l) (h:real->B)
            (f0:(((1->num)->real)#((1->num)->real)->bool) ring))
        (laurent_const l)) /\
    is_base_change_aut_of l h f0 (s0 o t0)
     (base_change_aut l h f0 s0 o base_change_aut l h f0 t0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[el 3 (CONJUNCTS GALOIS_GROUP)]
       (ISPEC `galois_group (l:B ring,laurent_base_change (rational_field,l)
                 (h:real->B) (f0:(((1->num)->real)#((1->num)->real)->bool)
                     ring)) (laurent_const l)` GROUP_MUL)) THEN
      ASM_REWRITE_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[is_base_change_aut_of]) THEN
      REWRITE_TAC[is_base_change_aut_of; o_THM] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC BASE_CHANGE_AUT_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`l:B ring`; `h:real->B`;
      `f0:(((1->num)->real)#((1->num)->real)->bool) ring`;
                        `(s0:(((1->num)->real)#((1->num)->real)->bool)->
                            (((1->num)->real)#((1->num)->real)->bool)) o
                                (t0:(((1->num)->real)#((1->num)->real)->
                                    bool)->(((1->num)->real)#((1->num)->
                                        real)->bool))`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o SPEC
      `(s0:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#(
          (1->num)->real)->bool)) o
              (t0:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
                  real)#((1->num)->real)->bool))`) THEN
  EXISTS_TAC `base_change_aut (l:B ring) (h:real->B)
      (f0:(((1->num)->real)#((1->num)->real)->bool) ring) s0 o
              base_change_aut l h f0 t0` THEN
  ASM_REWRITE_TAC[]);;

the_interface := modcurve_basechangegal_saved_interface;;
