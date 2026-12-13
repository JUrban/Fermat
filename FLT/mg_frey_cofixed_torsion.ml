(* ========================================================================= *)
(* Points of order 2 and a quotient by a subgroup of odd prime order.        *)
(*                                                                           *)
(* For integral Weierstrass models over a field k of characteristic 0:       *)
(*   EC_TORS_COPRIME_TRIVIAL    a point of E[2] and of E[p], p odd, is O.    *)
(*   EC_HOMOMORPHISM_TORS    a group homomorphism of curves maps E[n] into   *)
(*        E'[n]; EC_HOMOMORPHISM_INJECTIVE_TWO_TORSION: it is injective on   *)
(*        E[2] when its kernel lies in E[p], p odd.                          *)
(*   EC_TORS_TWO_SAME_X    two points of order 2 with the same abscissa are  *)
(*        equal.                                                             *)
(*   EC_ZERO_COMPONENT_TWO_TORSION_TRANSFER    for R of order 2 and a        *)
(*        subgroup N of E[p]: some R - R0, R0 in N, lies in the zero         *)
(*        component at a place iff R does (MRE_ZERO_COMPONENT_POW).          *)
(*   FREY_TWO_TORSION_POINTS    the three points of order 2 of the Frey      *)
(*        model, (-b^p/4, b^p/8), (a^p/4, -a^p/8) and (0,0)                  *)
(*        (FPC_FREY_TORS2_POINTS): four times their abscissas are -b^p,      *)
(*        a^p, 0; the abscissas are distinct; the points are fixed by the    *)
(*        ring homomorphisms of k.                                           *)
(*   EC_QUOTIENT_STABLE_LINE_ZERO_COMPONENT    for a Galois-equivariant      *)
(*        homomorphism ph with kernel N of order p, N with trivial Galois    *)
(*        action on E[p]/N, and a place over a multiplicative prime l not p  *)
(*        at which ph(R) lies in the zero component iff some R - R0 does:    *)
(*        if every Galois-fixed point of order p of the target is outside    *)
(*        the zero component, N lies in the zero component (the p points of  *)
(*        E[p] in the zero component, EC_ZERO_COMPONENT_TORSION_CARD_EVERY,  *)
(*        are the points of N).                                              *)
(* General lemma: GROUP_POW_ODD_OF_SQUARE_ID.                                *)
(*                                                                           *)
(* No new constant.                                                          *)
(* ========================================================================= *)

let mg_frey_cofixed_torsion_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/tatecuspvelu.ml";;

let mg_frey_cofixed_torsion_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* An element of order dividing 2 and odd powers.                            *)
(* ------------------------------------------------------------------------- *)

let GROUP_POW_ODD_OF_SQUARE_ID = prove
 (`!G (x:A) p.
        x IN group_carrier G /\ ODD p /\ group_pow G x 2 = group_id G
        ==> group_pow G x p = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ODD_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `m:num` SUBST1_TAC) ASSUME_TAC)) THEN
  ASM_SIMP_TAC[group_pow; GROUP_POW_MUL; GROUP_POW_ID; GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Points of order 2 of an integral model over a field of characteristic 0.  *)
(* ------------------------------------------------------------------------- *)

(* A point of E[2] and of E[p], p odd, is O. *)
let EC_TORS_COPRIME_TRIVIAL = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p R.
        field k /\ ring_char k = 0 /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ ODD p /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
          A3,ring_of_int k A4,ring_of_int k A6) 2 /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
          A3,ring_of_int k A4,ring_of_int k A6) p
        ==> R = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ec_disc (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
     A3,ring_of_int k A4,ring_of_int k A6) = ring_0 k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GXA_EC_DISC_INT]; ALL_TAC] THEN
  UNDISCH_TAC
   `R IN ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
     A3,ring_of_int k A4,ring_of_int k A6) p` THEN
  UNDISCH_TAC
   `R IN ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
     A3,ring_of_int k A4,ring_of_int k A6) 2` THEN
  ASM_SIMP_TAC[EC_TORS_GROUP_POW; RING_OF_INT; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group (k:A ring,ring_of_int k A1,ring_of_int k
    A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)`; `R:(A#A)option`;
    `p:num`]
    GROUP_POW_ODD_OF_SQUARE_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[EC_GROUP; RING_OF_INT]);;

(* A group homomorphism between two curves maps E[n] into E'[n]. *)
let EC_HOMOMORPHISM_TORS = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 B1 B2 B3 B4 B6 ph n R.
        field k /\ ring_char k = 0 /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
          ~(ec_disc(integer_ring,B1,B2,B3,B4,B6) = &0) /\
        group_homomorphism (ec_group (k,ring_of_int k A1,ring_of_int k
          A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6),ec_group
          (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,ring_of_int k
          B4,ring_of_int k B6)) ph /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
          A3,ring_of_int k A4,ring_of_int k A6) n
        ==> ph R IN ec_tors (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k
          B3,ring_of_int k B4,ring_of_int k B6) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ec_disc (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
     A3,ring_of_int k A4,ring_of_int k A6) = ring_0 k) /\
    ~(ec_disc (k:A ring,ring_of_int k B1,ring_of_int k B2,ring_of_int k
      B3,ring_of_int k B4,ring_of_int k B6) = ring_0 k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GXA_EC_DISC_INT]; ALL_TAC] THEN
  UNDISCH_TAC
   `R IN ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
     A3,ring_of_int k A4,ring_of_int k A6) n` THEN
  ASM_SIMP_TAC[EC_TORS_GROUP_POW; RING_OF_INT; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`R:(A#A)option`; `n:num`] o
    MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE]);;

(* Two points of order 2 with the same abscissa are equal. *)
let EC_TORS_TWO_SAME_X = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 x y1 y2.
        field f /\ ring_char f = 0 /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
        a6 IN ring_carrier f /\
        SOME(x,y1) IN ec_tors(f,a1,a2,a3,a4,a6) 2 /\
        SOME(x,y2) IN ec_tors(f,a1,a2,a3,a4,a6) 2
        ==> y1 = y2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y:A. SOME(x,y) IN ec_tors(f,a1,a2,a3,a4,a6) 2
          ==> x IN ring_carrier f /\ y IN ring_carrier f /\
              ring_add f y (ring_add f y (ring_add f (ring_mul f a1 x) a3)) =
              ring_0 f`
  (fun th -> MP_TAC(SPEC `y1:A` th) THEN MP_TAC(SPEC `y2:A` th)) THENL
   [GEN_TAC THEN REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FPC_EC_GROUP_POW_2; EC_ADD_EQ_NONE] THEN
    SIMP_TAC[ec_curve];
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `ring_mul f (ring_of_num f 2) (ring_sub f y1 y2) = ring_0 (f:A ring)`
  MP_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && free_in `a3:A` (concl th)))) THEN
    RING_TAC;
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM; RING_SUB;
                 RING_OF_NUM_EQ_0; RING_SUB_EQ_0] THEN
    REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ]]);;

(* A group homomorphism whose kernel lies in E[p], p odd, is injective on    *)
(* the points of order 2.                                                    *)
let EC_HOMOMORPHISM_INJECTIVE_TWO_TORSION = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 B1 B2 B3 B4 B6 ph N p R1 R2.
        field k /\ ring_char k = 0 /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
          ~(ec_disc(integer_ring,B1,B2,B3,B4,B6) = &0) /\
        group_homomorphism (ec_group (k,ring_of_int k A1,ring_of_int k
          A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6),ec_group
          (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,ring_of_int k
          B4,ring_of_int k B6)) ph /\
        (!R. ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
          A3,ring_of_int k A4,ring_of_int k A6) R ==> (ph R = NONE <=> R IN N))
          /\
        N SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
          A3,ring_of_int k A4,ring_of_int k A6) p /\ ODD p /\
        R1 IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
          A3,ring_of_int k A4,ring_of_int k A6) 2 /\ R2 IN ec_tors
          (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k
          A4,ring_of_int k A6) 2 /\ ph R1 = ph R2
        ==> R1 = R2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ec_disc (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
     A3,ring_of_int k A4,ring_of_int k A6) = ring_0 k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GXA_EC_DISC_INT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `2`] EC_TORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!R. R IN ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
     A3,ring_of_int k A4,ring_of_int k A6) 2
        ==> R IN group_carrier(ec_group (k,ring_of_int k A1,ring_of_int k
          A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)) /\ ec_curve
          (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k
          A4,ring_of_int k A6) R`
  (LABEL_TAC "t2") THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      ASM_SIMP_TAC[SUBSET];
      POP_ASSUM MP_TAC THEN SIMP_TAC[ec_tors; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int
     k A3,ring_of_int k A4,ring_of_int k A6)) R1 R2 IN ec_tors (k,ring_of_int k
     A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) 2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ph:(A#A)option->(A#A)option)
      (group_div (ec_group (k:A ring,ring_of_int k A1,ring_of_int k
        A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)) R1 R2) = NONE`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`R1:(A#A)option`; `R2:(A#A)option`] o
      MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_DIV_REFL o lhand o snd) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[EC_GROUP; RING_OF_INT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int
     k A3,ring_of_int k A4,ring_of_int k A6)) R1 R2 = NONE`
  MP_TAC THENL
   [MATCH_MP_TAC EC_TORS_COPRIME_TRIVIAL THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`]
       THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    FIRST_X_ASSUM(fun th ->
      W(MP_TAC o PART_MATCH (rand o rand) th o snd)) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`ec_group (k:A ring,ring_of_int k A1,ring_of_int k
      A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)`;
      `R1:(A#A)option`; `R2:(A#A)option`]
      GROUP_DIV_EQ_ID) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[EC_GROUP; RING_OF_INT]]);;

(* For a point R of order 2 and a subgroup N of E[p], p odd: some R - R0     *)
(* with R0 in N lies in the zero component iff R does (p (R - R0) = R, and   *)
(* the zero component is closed under multiples: MRE_ZERO_COMPONENT_POW).    *)
let EC_ZERO_COMPONENT_TWO_TORSION_TRANSFER = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 l v m p N R.
        algebraically_closed_field k /\ ring_char k = 0 /\
          galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime l /\
        valuation_lies_over k (v,m) l /\ prime p /\ ~(p = 2) /\
        N subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int
          k A3,ring_of_int k A4,ring_of_int k A6) /\
        N SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
          A3,ring_of_int k A4,ring_of_int k A6) p /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
          A3,ring_of_int k A4,ring_of_int k A6) 2
        ==> ((?R0. R0 IN N /\
                   ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                    (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
                      A3,ring_of_int k A4,ring_of_int k A6) R (ec_neg
                      (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
                      A3,ring_of_int k A4,ring_of_int k A6) R0))) <=>
             ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `~(ec_disc (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
     A3,ring_of_int k A4,ring_of_int k A6) = ring_0 k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GXA_EC_DISC_INT]; ALL_TAC] THEN
  SUBGOAL_THEN `ODD p` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_ODD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `abelian_group(ec_group (k:A ring,ring_of_int k A1,ring_of_int k
     A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABELIAN_EC_GROUP THEN ASM_REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!R0. R0 IN N
         ==> R0 IN group_carrier(ec_group (k:A ring,ring_of_int k
           A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k
           A6)) /\
             group_pow (ec_group (k,ring_of_int k A1,ring_of_int k
               A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)) R0 p =
               group_id(ec_group (k,ring_of_int k A1,ring_of_int k
               A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))`
  (LABEL_TAC "np") THENL
   [X_GEN_TAC `R0:(A#A)option` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `R0 IN ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
       A3,ring_of_int k A4,ring_of_int k A6) p`
    MP_TAC THENL
     [ASM_SMT_TAC[SUBSET];
      ASM_SIMP_TAC[EC_TORS_GROUP_POW; RING_OF_INT; IN_ELIM_THM]];
    ALL_TAC] THEN
  UNDISCH_TAC
   `R IN ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
     A3,ring_of_int k A4,ring_of_int k A6) 2` THEN
  ASM_SIMP_TAC[EC_TORS_GROUP_POW; RING_OF_INT; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`]
    MRE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    REWRITE_TAC[GSYM(el 8 cs); GSYM(el 9 cs)] THEN
    LABEL_TAC "car" (el 6 cs)) THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `R0:(A#A)option` STRIP_ASSUME_TAC) THEN
    USE_THEN "np" (MP_TAC o SPEC `R0:(A#A)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `l:num`;
       `v:A->bool`; `m:A->bool`;
      `group_mul (ec_group (k:A ring,ring_of_int k A1,ring_of_int k
        A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)) R (group_inv
        (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
        A3,ring_of_int k A4,ring_of_int k A6)) R0)`;
      `p:num`] MRE_ZERO_COMPONENT_POW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `group_mul (ec_group (k:A ring,ring_of_int k A1,ring_of_int k
         A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)) R (group_inv
         (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
         A3,ring_of_int k A4,ring_of_int k A6)) R0) IN
        group_carrier(ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int
          k A3,ring_of_int k A4,ring_of_int k A6))`
      MP_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
        USE_THEN "car" (fun th -> REWRITE_TAC[th; IN])];
      ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_INV; GSYM GROUP_INV_POW;
                   GROUP_INV_ID; GROUP_POW_ODD_OF_SQUARE_ID;
                   GROUP_MUL_RID]];
    DISCH_TAC THEN
    EXISTS_TAC `group_id(ec_group (k:A ring,ring_of_int k A1,ring_of_int k
      A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))` THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_INV_ID; GROUP_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* The three points of order 2 of the Frey model: (-b^p/4, b^p/8),           *)
(* (a^p/4, -a^p/8) and (0,0) (FPC_FREY_TORS2_POINTS); four times their       *)
(* abscissas are the integers -b^p, a^p, 0; the abscissas are distinct; the  *)
(* points are fixed by every ring homomorphism of the field.                 *)
(* ------------------------------------------------------------------------- *)

let FREY_TWO_TORSION_HALF = prove
 (`!(f:A ring) h.
        field f /\ h IN ring_carrier f /\
        ring_mul f (ring_of_num f 2) h = ring_1 f
        ==> !z. z IN ring_carrier f
                ==> ring_div f z (ring_of_num f 4) =
                    ring_mul f z (ring_pow f h 2) /\
                    ring_div f z (ring_of_num f 8) =
                    ring_mul f z (ring_pow f h 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ring_div] THEN
  SUBGOAL_THEN
   `ring_inv f (ring_of_num f 4) = ring_pow f h 2 /\
    ring_inv f (ring_of_num f 8) = ring_pow f (h:A) 3`
  (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
  ASM_SIMP_TAC[RING_OF_NUM; RING_POW] THEN
  UNDISCH_TAC `ring_mul f (ring_of_num f 2) h = ring_1 (f:A ring)` THEN
  UNDISCH_TAC `(h:A) IN ring_carrier f` THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC);;

let FREY_TWO_TORSION_POINTS = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6.
        field k /\ ring_char k = 0 /\
        frey_package (a,b,c,p) /\ frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6)
        ==> SOME(ring_neg k (ring_div k (ring_of_int k (b pow p)) (ring_of_num
          k 4)),ring_div k (ring_of_int k (b pow p)) (ring_of_num k 8)) IN
          ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
          A3,ring_of_int k A4,ring_of_int k A6) 2 /\
            SOME(ring_div k (ring_of_int k (a pow p)) (ring_of_num k
              4),ring_neg k (ring_div k (ring_of_int k (a pow p)) (ring_of_num
              k 8))) IN ec_tors (k,ring_of_int k A1,ring_of_int k
              A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) 2 /\
            SOME(ring_0 k,ring_0 k) IN ec_tors (k,ring_of_int k A1,ring_of_int
              k A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) 2 /\
            ring_mul k (ring_of_num k 4) (ring_neg k (ring_div k (ring_of_int k
              (b pow p)) (ring_of_num k 4))) =
            ring_of_int k (--(b pow p)) /\
            ring_mul k (ring_of_num k 4) (ring_div k (ring_of_int k (a pow p))
              (ring_of_num k 4)) = ring_of_int k (a pow p) /\
            ring_mul k (ring_of_num k 4) (ring_0 k) = ring_of_int k (&0) /\
            ~(ring_neg k (ring_div k (ring_of_int k (b pow p)) (ring_of_num k
              4)) = ring_div k (ring_of_int k (a pow p)) (ring_of_num k 4)) /\
            ~(ring_neg k (ring_div k (ring_of_int k (b pow p)) (ring_of_num k
              4)) = ring_0 k) /\
            ~(ring_div k (ring_of_int k (a pow p)) (ring_of_num k 4) = ring_0
              k) /\
            (!f. ring_homomorphism(k,k) f
                 ==> ec_map f (SOME(ring_neg k (ring_div k (ring_of_int k (b
                   pow p)) (ring_of_num k 4)),ring_div k (ring_of_int k (b pow
                   p)) (ring_of_num k 8))) = SOME(ring_neg k (ring_div k
                   (ring_of_int k (b pow p)) (ring_of_num k 4)),ring_div k
                   (ring_of_int k (b pow p)) (ring_of_num k 8)) /\
                     ec_map f (SOME(ring_div k (ring_of_int k (a pow p))
                       (ring_of_num k 4),ring_neg k (ring_div k (ring_of_int k
                       (a pow p)) (ring_of_num k 8)))) = SOME(ring_div k
                       (ring_of_int k (a pow p)) (ring_of_num k 4),ring_neg k
                       (ring_div k (ring_of_int k (a pow p)) (ring_of_num k
                       8))) /\
                     ec_map f (SOME(ring_0 k,ring_0 k)) = SOME(ring_0 k,ring_0
                       k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [frey_package]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
    `A3:int`; `A4:int`; `A6:int`] FREY_CURVE_INT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
    `A3:int`; `A4:int`; `A6:int`] FPA_FREY_INT_COEFFS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `h = ring_inv k (ring_of_num k 2):A` THEN
  ABBREV_TAC `u = ring_of_int k (a pow p):A` THEN
  ABBREV_TAC `w = ring_of_int k (b pow p):A` THEN
  SUBGOAL_THEN
   `(h:A) IN ring_carrier k /\ u IN ring_carrier k /\
    w IN ring_carrier k /\ ring_mul k (ring_of_num k 2) h = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["h"; "u"; "w"] THEN
    REWRITE_TAC[RING_OF_INT] THEN SIMP_TAC[RING_INV; RING_OF_NUM] THEN
    MATCH_MP_TAC FIELD_MUL_RINV THEN
    ASM_REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{NONE, SOME(ring_0 k,ring_0 k),
     SOME(ring_mul k u (ring_pow k h 2),
          ring_neg k (ring_mul k u (ring_pow k h 3))),
     SOME(ring_neg k (ring_mul k w (ring_pow k h 2)),
          ring_mul k w (ring_pow k h 3))} SUBSET
    ec_tors (k:A ring,ring_1 k,ring_of_int k A2,ring_0 k,ring_of_int k A4,
             ring_0 k) 2`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `h:A`; `u:A`; `w:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A4:A`] FPC_FREY_TORS2_POINTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:A`; `ring_of_int k A2:A`]
      FPC_HALF_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `h:A`; `ring_of_int k A4:A`]
      FPC_HALF_POW) THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_of_num k 4) (ring_of_int k A2) =
      ring_sub k (ring_sub k w (ring_1 k)) u:A /\
      ring_mul k (ring_of_num k 16) (ring_of_int k A4) =
      ring_neg k (ring_mul k u w)`
    (fun th -> REWRITE_TAC[th]) THENL
     [MAP_EVERY EXPAND_TAC ["u"; "w"] THEN
      REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; GSYM RING_OF_INT_1;
                  GSYM RING_OF_INT_MUL; GSYM RING_OF_INT_SUB;
                  GSYM RING_OF_INT_NEG] THEN
      ASM_REWRITE_TAC[];
      MESON_TAC[]];
    REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:A`] FREY_TWO_TORSION_HALF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(u:A) IN ring_carrier k`)) THEN
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(w:A) IN ring_carrier k`))) THEN
  SUBGOAL_THEN
   `~(ring_neg k (ring_mul k w (ring_pow k h 2)) =
      ring_mul k u (ring_pow k h 2):A) /\
    ~(ring_neg k (ring_mul k w (ring_pow k h 2)) = ring_0 (k:A ring)) /\
    ~(ring_mul k u (ring_pow k h 2) = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN `ring_add k u w = ring_0 (k:A ring)` MP_TAC THENL
       [POP_ASSUM MP_TAC THEN
        MAP_EVERY UNDISCH_TAC
         [`ring_mul k (ring_of_num k 2) h = ring_1 (k:A ring)`;
          `(h:A) IN ring_carrier k`; `(u:A) IN ring_carrier k`;
          `(w:A) IN ring_carrier k`] THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
        MAP_EVERY EXPAND_TAC ["u"; "w"] THEN
        REWRITE_TAC[GSYM RING_OF_INT_ADD; RING_OF_INT_EQ_0] THEN
        ASM_REWRITE_TAC[INT_DIVIDES_ZERO; INT_POW_EQ_0]];
      SUBGOAL_THEN `w = ring_0 (k:A ring)` MP_TAC THENL
       [POP_ASSUM MP_TAC THEN
        MAP_EVERY UNDISCH_TAC
         [`ring_mul k (ring_of_num k 2) h = ring_1 (k:A ring)`;
          `(h:A) IN ring_carrier k`; `(u:A) IN ring_carrier k`;
          `(w:A) IN ring_carrier k`] THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
        EXPAND_TAC "w" THEN REWRITE_TAC[RING_OF_INT_EQ_0] THEN
        ASM_REWRITE_TAC[INT_DIVIDES_ZERO; INT_POW_EQ_0]];
      SUBGOAL_THEN `u = ring_0 (k:A ring)` MP_TAC THENL
       [POP_ASSUM MP_TAC THEN
        MAP_EVERY UNDISCH_TAC
         [`ring_mul k (ring_of_num k 2) h = ring_1 (k:A ring)`;
          `(h:A) IN ring_carrier k`; `(u:A) IN ring_carrier k`;
          `(w:A) IN ring_carrier k`] THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
        EXPAND_TAC "u" THEN REWRITE_TAC[RING_OF_INT_EQ_0] THEN
        ASM_REWRITE_TAC[INT_DIVIDES_ZERO; INT_POW_EQ_0]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. ring_homomorphism(k,k) (f:A->A) ==> f u = u /\ f w = w /\ f h = h`
  (LABEL_TAC "fix") THENL
   [GEN_TAC THEN DISCH_TAC THEN MAP_EVERY EXPAND_TAC ["u"; "w"; "h"] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
    FIRST_ASSUM(MP_TAC o SPEC `ring_of_num k 2:A` o
      MATCH_MP RING_HOMOMORPHISM_INV) THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO;
                 ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_of_num k 4)
              (ring_neg k (ring_mul k w (ring_pow k h 2))) =
    ring_neg k w:A /\
    ring_mul k (ring_of_num k 4) (ring_mul k u (ring_pow k h 2)) = u`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ring_mul k (ring_of_num k 2) h = ring_1 (k:A ring)`;
      `(h:A) IN ring_carrier k`; `(u:A) IN ring_carrier k`;
      `(w:A) IN ring_carrier k`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_OF_INT_1; RING_OF_INT_0; RING_OF_INT_NEG] THEN
  SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM] THEN
  X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
  USE_THEN "fix" (MP_TAC o SPEC `f:A->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[ec_map; option_INJ; PAIR_EQ] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_POW th;
                 MATCH_MP RING_HOMOMORPHISM_0 th;
                 RING_MUL; RING_POW]));;

(* ------------------------------------------------------------------------- *)
(* If every Galois-fixed point of order p of the quotient lies outside the   *)
(* zero component at a place over l, the kernel N lies in the zero           *)
(* component there: a point R of E[p] in the zero component and outside N    *)
(* has a Galois-fixed image of order p in the zero component; so the p       *)
(* points of E[p] in the zero component (EC_ZERO_COMPONENT_TORSION_CARD_     *)
(* EVERY) are the p points of N.                                             *)
(* ------------------------------------------------------------------------- *)

let EC_QUOTIENT_STABLE_LINE_ZERO_COMPONENT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 B1 B2 B3 B4 B6 p N ph l v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
          galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
          ~(ec_disc(integer_ring,B1,B2,B3,B4,B6) = &0) /\ prime p /\ ~(p = 2)
          /\
        N subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int
          k A3,ring_of_int k A4,ring_of_int k A6) /\
        N SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
          A3,ring_of_int k A4,ring_of_int k A6) p /\ FINITE N /\ CARD N = p /\
        (!f R. f IN group_carrier(galois_group(subfield_generated k {},k) I) /\
          R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
          A3,ring_of_int k A4,ring_of_int k A6) p
               ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
                 A3,ring_of_int k A4,ring_of_int k A6) (ec_map f R) (ec_neg
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
                 A3,ring_of_int k A4,ring_of_int k A6) R) IN N) /\
        group_homomorphism (ec_group (k,ring_of_int k A1,ring_of_int k
          A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6),ec_group
          (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,ring_of_int k
          B4,ring_of_int k B6)) ph /\
        (!R. ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
          A3,ring_of_int k A4,ring_of_int k A6) R ==> (ph R = NONE <=> R IN N))
          /\
        (!f R. f IN group_carrier(galois_group(subfield_generated k {},k) I) /\
          ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
          A3,ring_of_int k A4,ring_of_int k A6) R
               ==> ph(ec_map f R) = ec_map f (ph R)) /\
        prime l /\ ~(l = p) /\ (&l:int) divides
          ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&l:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) l /\
        (!R. ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
          A3,ring_of_int k A4,ring_of_int k A6) R
             ==> (ec_zero_component k (v,m) (B1,B2,B3,B4,B6) (ph R) <=>
                  ?R0. R0 IN N /\
                       ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                        (ec_add (k,ring_of_int k A1,ring_of_int k
                          A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k
                          A6) R (ec_neg (k,ring_of_int k A1,ring_of_int k
                          A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k
                          A6) R0)))) /\
        (!P. P IN group_carrier(ec_group (k,ring_of_int k B1,ring_of_int k
          B2,ring_of_int k B3,ring_of_int k B4,ring_of_int k B6)) /\
             (!f. f IN group_carrier(galois_group(subfield_generated k {},k) I)
               ==> ec_map f P = P) /\
             group_element_order (ec_group (k,ring_of_int k B1,ring_of_int k
               B2,ring_of_int k B3,ring_of_int k B4,ring_of_int k B6)) P = p
             ==> ~ec_zero_component k (v,m) (B1,B2,B3,B4,B6) P)
        ==> !R. R IN N ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     (map (fun i -> el i cs) [0;1;2;3;4;5;6;7;8;9;10;12;15;16;17;18;19]) THEN
    LABEL_TAC "cof" (el 11 cs) THEN LABEL_TAC "ker" (el 13 cs) THEN
    LABEL_TAC "equi" (el 14 cs) THEN LABEL_TAC "tr" (el 20 cs) THEN
    LABEL_TAC "off" (el 21 cs)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`]
    MRE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`]
    MRE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `l:num`; `p:num`; `v:A->bool`;
                 `m:A->bool`] EC_ZERO_COMPONENT_TORSION_CARD_EVERY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `zs = {R | R IN ec_tors (k:A ring,ring_of_int k A1,ring_of_int k
     A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) p /\
              ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(zs:(A#A)option->bool) SUBSET N` ASSUME_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `(zs:(A#A)option->bool) = N` MP_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "zs" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      MESON_TAC[]]] THEN
  EXPAND_TAC "zs" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `R:(A#A)option` THEN STRIP_TAC THEN
  ASM_CASES_TAC `(R:(A#A)option) IN N` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ec_curve (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
     A3,ring_of_int k A4,ring_of_int k A6) R /\
    group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
      A3,ring_of_int k A4,ring_of_int k A6)) R p = NONE`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `R IN ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
       A3,ring_of_int k A4,ring_of_int k A6) p` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `R IN group_carrier(ec_group (k:A ring,ring_of_int k A1,ring_of_int k
     A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!X. X IN N ==> X IN group_carrier(ec_group (k:A ring,ring_of_int k
     A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))`
  (LABEL_TAC "nc") THENL
   [MP_TAC(ISPECL [`ec_group (k:A ring,ring_of_int k A1,ring_of_int k
     A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)`;
     `N:(A#A)option->bool`]
      SUBGROUP_OF_IMP_SUBSET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[SUBSET]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [group_homomorphism] th) in
    LABEL_TAC "him" (REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] (el 0 cs)) THEN
    LABEL_TAC "hid" (el 1 cs) THEN LABEL_TAC "hmul" (el 3 cs)) THEN
  SUBGOAL_THEN `(ph:(A#A)option->(A#A)option) NONE = NONE` ASSUME_TAC THENL
   [REMOVE_THEN "hid" MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ph:(A#A)option->(A#A)option) R IN
    group_carrier(ec_group (k:A ring,ring_of_int k B1,ring_of_int k
      B2,ring_of_int k B3,ring_of_int k B4,ring_of_int k B6))`
  ASSUME_TAC THENL
   [USE_THEN "him" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> ec_map f ((ph:(A#A)option->(A#A)option) R) = ph R`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    USE_THEN "equi" (MP_TAC o SPECL [`f:A->A`; `R:(A#A)option`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "cof" (MP_TAC o SPECL [`f:A->A`; `R:(A#A)option`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `ec_map (f:A->A) R IN group_carrier(ec_group (k:A ring,ring_of_int k
       A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k
       A6))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                     `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                     `ring_of_int k A6:A`; `f:A->A`]
        TMC_EC_MAP_AUTOMORPHISM) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM);
          MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `f:A->A`]
            RING_HOMOMORPHISM_RING_OF_INT) THEN
          ANTS_TAC THENL
           [FIRST_ASSUM(ACCEPT_TAC o
              MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
            SIMP_TAC[]]];
        DISCH_THEN(MP_TAC o MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM) THEN
        REWRITE_TAC[group_endomorphism; group_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_add (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
       A3,ring_of_int k A4,ring_of_int k A6) (ec_map (f:A->A) R) (ec_neg
       (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k
       A4,ring_of_int k A6) R) IN
      group_carrier(ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k
        A3,ring_of_int k A4,ring_of_int k A6))`
    ASSUME_TAC THENL
     [USE_THEN "nc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(ph:(A#A)option->(A#A)option)
       (ec_add (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
         A3,ring_of_int k A4,ring_of_int k A6) (ec_map (f:A->A) R) (ec_neg
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k
         A4,ring_of_int k A6) R)) = NONE`
    ASSUME_TAC THENL
     [USE_THEN "ker" (MP_TAC o SPEC
       `ec_add (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
         A3,ring_of_int k A4,ring_of_int k A6) (ec_map (f:A->A) R) (ec_neg
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k
         A4,ring_of_int k A6) R)`) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC
         `ec_add (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
           A3,ring_of_int k A4,ring_of_int k A6) (ec_map (f:A->A) R) (ec_neg
           (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k
           A4,ring_of_int k A6) R) IN
          group_carrier(ec_group (k,ring_of_int k A1,ring_of_int k
            A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))` THEN
        ASM_REWRITE_TAC[IN];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "hmul" (MP_TAC o SPECL
     [`ec_add (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
       A3,ring_of_int k A4,ring_of_int k A6) (ec_map (f:A->A) R) (ec_neg
       (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k
       A4,ring_of_int k A6) R)`;
      `R:(A#A)option`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k
       A3,ring_of_int k A4,ring_of_int k A6)`; `ec_map (f:A->A) R`;
       `R:(A#A)option`]
     (prove
       (`!G (x:A) y.
            x IN group_carrier G /\ y IN group_carrier G
            ==> group_mul G (group_mul G x (group_inv G y)) y = x`,
        SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID]))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ec_add];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_element_order (ec_group (k:A ring,ring_of_int k B1,ring_of_int k
     B2,ring_of_int k B3,ring_of_int k B4,ring_of_int k B6))
     ((ph:(A#A)option->(A#A)option) R) = p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ec_group (k:A ring,ring_of_int k B1,ring_of_int k B2,ring_of_int k
       B3,ring_of_int k B4,ring_of_int k B6)`; `(ph:(A#A)option->(A#A)option)
       R`; `p:num`]
     GROUP_ELEMENT_ORDER_UNIQUE_PRIME) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "ker" (MP_TAC o SPEC `R:(A#A)option`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
      FIRST_ASSUM(MP_TAC o SPECL [`R:(A#A)option`; `p:num`] o
        MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "off" (MP_TAC o SPEC `(ph:(A#A)option->(A#A)option) R`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "tr" (MP_TAC o SPEC `R:(A#A)option`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN EXISTS_TAC `NONE:(A#A)option` THEN
  ASM_REWRITE_TAC[ec_add; ec_neg] THEN
  MP_TAC(ISPECL [`ec_group (k:A ring,ring_of_int k A1,ring_of_int k
    A2,ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)`;
    `N:(A#A)option->bool`]
    IN_SUBGROUP_ID) THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_frey_cofixed_torsion_saved_interface;;
type_invention_error := mg_frey_cofixed_torsion_saved_tie;;
