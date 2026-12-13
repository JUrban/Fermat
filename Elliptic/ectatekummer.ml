(* ========================================================================= *)
(* E_q[p] flat at p for p | v(q) (the Kummer step; the hypothesis of         *)
(* ecflatsemi.ml), for Tate series with the identities (I1)-(I3):            *)
(*                                                                           *)
(*   for q = p^(p e) w (w a unit, e >= 1) a finite Galois subextension of    *)
(*   c/Q_p gives O, its integers, complete for J, its maximal ideal, and     *)
(*   stable under Gal(c/Q_p), with a primitive p-th root of unity zeta and   *)
(*   a p-th root theta of w (TATE_KUMMER_SETTING)                            *)
(*   one-variable evaluation commutes with homomorphisms of complete rings   *)
(*   (TATE_EVAL_ONE_IMAGE)                                                   *)
(*   with Q = p^e theta and q0 = Q^p, E_q0[p](c) is a flat Galois module     *)
(*   over Z_p: FLAT_GALOIS_MODULE_KUMMER with                                *)
(*   kap(TP(zeta^i Q^j)) = zeta^i theta^j and jj = j                         *)
(*   (TATE_KUMMER_FLAT_MODULE)                                               *)
(*   for q in pZ_p, q <> 0, q = p^(p e) times a unit, E_q[p](c) is           *)
(*   a flat Galois module over Z_p (TATE_KUMMER_FLAT)                        *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ectatetors.ml";;
needs "Elliptic/ecflattwist.ml";;
needs "Elliptic/denef.ml";;
needs "Elliptic/rsdescent.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ectatekummer_iface = !the_interface;;
let ellport_ectatekummer_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The local setting.                                                        *)
(* ------------------------------------------------------------------------- *)

let TATE_KUMMER_SETTING = prove
 (`!p (c:C ring) h w.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        w IN ring_carrier(padic_integer_ring p) /\
        ring_unit (padic_integer_ring p) w
        ==> ?Vs O J zeta theta.
              O = subring_generated c Vs /\
              ring_ideal O J /\ adically_complete O J /\ ~(ring_1 O IN J) /\
              (!x. x IN ring_carrier(padic_integer_ring p)
                   ==> (h o padic_integer_inclusion p) x IN ring_carrier O) /\
              (!x. x IN ideal_generated (padic_integer_ring p)
                          {padic_integer_map p (&p)}
                   ==> (h o padic_integer_inclusion p) x IN J) /\
              (!g. g IN group_carrier(galois_group(padic_integer_ring p,c)
                                        (h o padic_integer_inclusion p))
                   ==> (!x. x IN ring_carrier O ==> g x IN ring_carrier O) /\
                       (!x. x IN J ==> g x IN J)) /\
              zeta IN ring_carrier O /\ ring_pow O zeta p = ring_1 O /\
              ~(zeta = ring_1 O) /\
              theta IN ring_carrier O /\ ring_unit O theta /\
              ring_pow O theta p = (h o padic_integer_inclusion p) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PADIC_NUMBER_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    ring_homomorphism(padic_integer_ring p,padic_number_field p)
      (padic_integer_inclusion p) /\
    ring_homomorphism(padic_integer_ring p,c)
      (h o padic_integer_inclusion p) /\
    galois_extension(padic_number_field p,c) h /\
    finite_extension(padic_number_field p,padic_number_field p) I /\
    ring_char(c:C ring) = 0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `padic_number_field p` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      REWRITE_TAC[galois_extension] THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                   SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
      MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
      ASM_REWRITE_TAC[RING_ISOMORPHISM_I];
      FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE o
        check (fun th -> rator(concl th) =
          `ring_monomorphism(padic_number_field p,c:C ring)`)) THEN
      ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR]];
    ALL_TAC] THEN
  (* zeta and theta in c *)
  MP_TAC(ISPECL [`c:C ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ASM_MESON_TAC[PRIME_0];
    DISCH_THEN(X_CHOOSE_THEN `zeta:C` STRIP_ASSUME_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN `ring_pow c (zeta:C) p = ring_1 c /\ ~(zeta = ring_1 c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POW_RING_ORDER; RING_ORDER_1; PRIME_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`;
    `((h:((num->int->bool)#(num->int->bool)->bool)->C) o
      padic_integer_inclusion p) w`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `padic_integer_ring p` THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[PRIME_0]];
    DISCH_THEN(X_CHOOSE_THEN `theta:C` STRIP_ASSUME_TAC)] THEN
  (* a finite Galois subfield e containing both *)
  MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `padic_number_field p`; `c:C ring`; `{zeta:C,theta}`]
    FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; INSERT_SUBSET;
                  EMPTY_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:C->bool` MP_TAC) THEN
  REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS; INSERT_SUBSET; EMPTY_SUBSET] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `subfield_generated c e = subring_generated (c:C ring) e`
  SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `e:C->bool`]
      SUBRING_GENERATED_BY_SUBFIELD_GENERATED) THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated c e) = (e:C->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBFIELD_IMP_SUBRING_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
           padic_integer_inclusion p)
          (ring_carrier(padic_integer_ring p)) SUBSET e`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[IMAGE_o] THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
                      (ring_carrier(padic_number_field p))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_SUBSET THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,subring_generated c e)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the integers O of e *)
  ABBREV_TAC
   `Vs = {x | integral_element
               (padic_integer_ring p,subring_generated c e)
               ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                padic_integer_inclusion p) x}` THEN
  ABBREV_TAC `O = subring_generated (subring_generated c e) (Vs:C->bool)` THEN
  SUBGOAL_THEN
   `!x. x IN Vs <=>
        integral_element (padic_integer_ring p,c)
         ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
          padic_integer_inclusion p) x /\ x IN e`
  ASSUME_TAC THENL
   [EXPAND_TAC "Vs" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x:C` THEN MATCH_MP_TAC INTEGRAL_ELEMENT_SUBRING_GENERATED THEN
    ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Vs:C->bool) subring_of subring_generated c e` ASSUME_TAC THENL
   [EXPAND_TAC "Vs" THEN MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier O = (Vs:C->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Vs:C->bool) SUBSET e` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `subring_generated (c:C ring) Vs = O` ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC SUBRING_GENERATED_IDEMPOT_GEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* its maximal ideal J, completeness and the Galois action on e *)
  MP_TAC(REWRITE_RULE[I_O_ID] (ISPECL
   [`p:num`; `padic_number_field p`; `subring_generated (c:C ring) e`;
    `I:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `O:C ring`] PADIC_FINITE_GALOIS_INTEGERS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
        (X_CHOOSE_TAC `J:C->bool`) (MP_TAC o SPEC `J:C->bool`))))))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[I_O_ID] (ISPECL
   [`p:num`; `padic_number_field p`; `subring_generated (c:C ring) e`;
    `I:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `O:C ring`; `J:C->bool`] PADIC_FINITE_GALOIS_INTEGERS_COMPLETE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "gal"))) THEN
  (* Z_p maps into O, and pZ_p into J *)
  SUBGOAL_THEN
   `!x. x IN ring_carrier(padic_integer_ring p)
        ==> ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
             padic_integer_inclusion p) x IN ring_carrier O`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:num->int->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[ASSUME `ring_carrier O = (Vs:C->bool)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `IMAGE ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
               padic_integer_inclusion p)
              (ring_carrier(padic_integer_ring p)) SUBSET e` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,O)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [SUBST1_TAC(SYM(ASSUME `subring_generated (c:C ring) Vs = O`)) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
    REWRITE_TAC[ASSUME `subring_generated (c:C ring) Vs = O`;
                SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `padic_integer_map p (&p) = ring_of_int (padic_integer_ring p) (&p)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
    MP_TAC(ISPECL [`integer_ring`; `padic_integer_ring p`;
                   `padic_integer_map p`] RING_HOMOMORPHISM_RING_OF_INT) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; INTEGER_RING_OF_INT;
                 I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num O p IN (J:C->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`O:C ring`; `J:C->bool`; `ring_of_num O p:C`]
      RING_COSET_EQ_IDEAL) THEN
    REWRITE_TAC[RING_OF_NUM; ASSUME `ring_ideal O (J:C->bool)`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`O:C ring`; `J:C->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
    REWRITE_TAC[ASSUME `ring_ideal O (J:C->bool)`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
                                       th]) THEN
    TRANS_TAC EQ_TRANS `ring_0(quotient_ring O J):C->bool` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN ASM_REWRITE_TAC[DIVIDES_REFL];
      MATCH_MP_TAC QUOTIENT_RING_0 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ideal_generated (padic_integer_ring p)
               {padic_integer_map p (&p)}
        ==> ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
             padic_integer_inclusion p) x IN J`
  ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `padic_integer_map p (&p) =
                        ring_of_int (padic_integer_ring p) (&p)`] THEN
    SIMP_TAC[IDEAL_GENERATED_SING; RING_OF_INT; IN_ELIM_THM;
             ring_divides] THEN
    X_GEN_TAC `x:num->int->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `y:num->int->bool` (CONJUNCTS_THEN2
      ASSUME_TAC SUBST1_TAC) o CONJUNCT2) THEN
    SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
     `ring_homomorphism(padic_integer_ring p,O)
       ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p)`);
      RING_OF_INT; ASSUME `(y:num->int->bool) IN
                            ring_carrier(padic_integer_ring p)`] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT (ASSUME
     `ring_homomorphism(padic_integer_ring p,O)
       ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p)`); RING_OF_INT_OF_NUM] THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    REWRITE_TAC[ASSUME `ring_ideal O (J:C->bool)`;
                ASSUME `ring_of_num O p IN (J:C->bool)`] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> concl th =
     `!x. x IN ring_carrier(padic_integer_ring p)
          ==> ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
               padic_integer_inclusion p) x IN ring_carrier O`)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* Gal(c/Z_p) restricts to Gal(e/Q_p), which keeps O and J *)
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(padic_integer_ring p,c)
              ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
               padic_integer_inclusion p))
        ==> (!x. x IN ring_carrier O ==> g x IN ring_carrier O) /\
            (!x. x IN J ==> g x IN J)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(!x:C. x IN ring_carrier O ==> x IN e) /\
                  (!x:C. x IN J ==> x IN ring_carrier O)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ASSUME `ring_carrier O = (Vs:C->bool)`] THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC RING_IDEAL_IMP_SUBSET THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `padic_number_field p`; `c:C ring`;
                   `padic_integer_inclusion p`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->C`]
      TWM_GALOIS_FRACTIONS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `subfield_generated c e = subring_generated (c:C ring) e`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `e:C->bool`]
        SUBRING_GENERATED_BY_SUBFIELD_GENERATED) THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `c:C ring`; `e:C->bool`]
      GALOIS_GROUP_RESTRICTION_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `g:C->C` o
      REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism] o CONJUNCT1 o
      REWRITE_RULE[ASSUME
        `subfield_generated c e = subring_generated (c:C ring) e`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    USE_THEN "gal" (MP_TAC o SPEC `\x. if x IN e then (g:C->C) x else x`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (LABEL_TAC "c1" o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o CONJUNCT1 o
       GEN_REWRITE_RULE I [ring_homomorphism])
      (LABEL_TAC "c2" o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE])) THEN
    CONJ_TAC THEN X_GEN_TAC `x:C` THEN DISCH_TAC THENL
     [USE_THEN "c1" (MP_TAC o SPEC `x:C`) THEN
      SUBGOAL_THEN `(x:C) IN e` (fun th -> REWRITE_TAC[th]) THENL
       [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          concl th = `!x:C. x IN ring_carrier O ==> x IN e`)) THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "c2" (MP_TAC o SPEC `x:C`) THEN
      SUBGOAL_THEN `(x:C) IN e` (fun th -> REWRITE_TAC[th]) THENL
       [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          concl th = `!x:C. x IN ring_carrier O ==> x IN e`)) THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          concl th = `!x:C. x IN J ==> x IN ring_carrier O`)) THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  (* zeta and theta in O; theta is a unit *)
  SUBGOAL_THEN `(zeta:C) IN ring_carrier O /\ (theta:C) IN ring_carrier O`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `ring_carrier O = (Vs:C->bool)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_ELEMENT_ROOT_OF_UNITY THEN EXISTS_TAC `p:num` THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ];
      MATCH_MP_TAC INTEGRAL_ELEMENT_ROOT_OF_IMAGE THEN
      MAP_EVERY EXISTS_TAC [`p:num`; `w:num->int->bool`] THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow O (zeta:C) p = ring_1 O /\ ~(zeta = ring_1 O) /\
    ring_pow O (theta:C) p =
    ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p) w`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `subring_generated (c:C ring) Vs = O`);
                SUBRING_GENERATED; RING_POW_SUBRING_GENERATED] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit O (theta:C)` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_unit O (ring_pow O (theta:C) p)` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `padic_integer_ring p` THEN ASM_REWRITE_TAC[];
      SIMP_TAC[RING_UNIT_POW_EQ; ASSUME `(theta:C) IN ring_carrier O`;
               PRIME_IMP_NZ; ASSUME `prime p`]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`Vs:C->bool`; `O:C ring`; `J:C->bool`; `zeta:C`; `theta:C`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [FIRST_ASSUM(ACCEPT_TAC o SYM o check (fun th ->
      concl th = `subring_generated (c:C ring) Vs = O`));
    MP_TAC(ISPECL [`O:C ring`; `J:C->bool`] MAXIMAL_IMP_PROPER_IDEAL) THEN
    ASM_SIMP_TAC[PROPER_IDEAL]]);;

(* ------------------------------------------------------------------------- *)
(* Evaluation along homomorphisms.                                           *)
(* ------------------------------------------------------------------------- *)

let TATE_EVAL_ONE_IMAGE = prove
 (`!(R1:A ring) J1 (R2:B ring) J2 hh f x.
        ring_ideal R1 J1 /\ adically_complete R1 J1 /\
        ring_ideal R2 J2 /\ adically_complete R2 J2 /\
        ring_homomorphism(R1,R2) hh /\
        (!y. y IN J1 ==> hh y IN J2) /\
        f IN ring_carrier(powser_ring integer_ring {0}) /\ x IN J1
        ==> hh(powser_extend (integer_ring,R1) J1 (ring_of_int R1)
                              (\i:num. x) f) =
            powser_extend (integer_ring,R2) J2 (ring_of_int R2)
                          (\i:num. hh x) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(powser_ring integer_ring {0:num},R1:A ring)
      (powser_extend (integer_ring,R1) J1 (ring_of_int R1) (\i:num. x:A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_EXTEND THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_SING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `R2:B ring`; `J2:B->bool`; `ring_of_int(R2:B ring)`;
    `{0:num}`; `\i:num. (hh:A->B) x`;
    `(hh:A->B) o
     powser_extend (integer_ring,R1) J1 (ring_of_int R1) (\i:num. x:A)`;
    `f:(num->num)->int`] POWSER_EXTEND_UNIQUE) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_SING;
               IN_SING] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `R1:A ring` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `a:int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `R1:A ring`; `J1:A->bool`;
                   `ring_of_int(R1:A ring)`; `{0:num}`; `\i:num. x:A`;
                   `a:int`] POWSER_EXTEND_CONST) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_SING] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
     (ASSUME `ring_homomorphism(R1:A ring,R2:B ring) hh`)];
    MP_TAC(ISPECL [`integer_ring`; `R1:A ring`; `J1:A->bool`;
                   `ring_of_int(R1:A ring)`; `{0:num}`; `\i:num. x:A`;
                   `0:num`] POWSER_EXTEND_VAR) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_SING;
                    IN_SING] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Kummer criterion on the Tate torsion.                                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* p-th roots of unity in a field: with zeta^p = 1, zeta <> 1 and p prime,   *)
(* the powers zeta^i, i < p, are distinct and are all the p-th roots of 1.   *)
(* ------------------------------------------------------------------------- *)

let KFM_ROOTS = prove
 (`!(c:C ring) zeta p.
        field c /\ prime p /\ zeta IN ring_carrier c /\
        ring_pow c zeta p = ring_1 c /\ ~(zeta = ring_1 c)
        ==> (!i i'. i < p /\ i' < p /\ ring_pow c zeta i = ring_pow c zeta i'
                    ==> i = i') /\
            (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                 ==> ?a. a < p /\ y = ring_pow c zeta a) /\
            (!k. ring_pow c zeta (k MOD p) = ring_pow c zeta k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_order c (zeta:C) = p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ORDER_UNIQUE_PRIME]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`c:C ring`; `zeta:C`] RING_POW_EQ_LT) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`c:C ring`; `zeta:C`; `p:num`]
      ROOTS_OF_UNITY_RING_ORDER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_IMP_NZ] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN MESON_TAC[];
    GEN_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_POW_MOD_ORDER_GEN THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An endomorphism g of the field c fixing z = theta^p (theta <> 0) maps     *)
(* zeta to zeta^a and theta to zeta^b theta.                                 *)
(* ------------------------------------------------------------------------- *)

let KFM_GALOIS_EXPONENTS = prove
 (`!(c:C ring) g zeta theta z p.
        field c /\ prime p /\ ring_homomorphism(c,c) g /\
        zeta IN ring_carrier c /\ ring_pow c zeta p = ring_1 c /\
        ~(zeta = ring_1 c) /\
        theta IN ring_carrier c /\ ~(theta = ring_0 c) /\
        ring_pow c theta p = z /\ g z = z
        ==> ?a b. g zeta = ring_pow c zeta a /\
                  g theta = ring_mul c (ring_pow c zeta b) theta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `zeta:C`; `p:num`] KFM_ROOTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "root" o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_unit c (theta:C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit c (z:C)` ASSUME_TAC THENL
   [UNDISCH_THEN `ring_pow c (theta:C) p = z` (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_UNIT_POW THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->C) zeta IN ring_carrier c /\ g theta IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?a. (g:C->C) zeta = ring_pow c zeta a` STRIP_ASSUME_TAC THENL
   [USE_THEN "root" (MP_TAC o SPEC `(g:C->C) zeta`) THEN
    ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th)]) THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_1);
    ALL_TAC] THEN
  EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "root" (MP_TAC o SPEC `ring_mul c ((g:C->C) theta)
                                    (ring_inv c theta)`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_INV; RING_MUL_POW; RING_POW_INV] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th)]) THEN
    ASM_SIMP_TAC[RING_MUL_RINV];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num` (ASSUME_TAC o SYM o CONJUNCT2)) THEN
  EXISTS_TAC `b:num` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_RID]);;

(* The map (i,j) |-> (a i + b j) mod p respects addition mod p.             *)

let KFM_MOD_LINEAR = prove
 (`!p a b i j i' j'.
        (a * ((i + i') MOD p) + b * ((j + j') MOD p)) MOD p =
        ((a * i + b * j) MOD p + (a * i' + b * j') MOD p) MOD p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MOD_ADD_MOD] THEN
  ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN
  REWRITE_TAC[MOD_MULT_RMOD] THEN
  REWRITE_TAC[MOD_ADD_MOD] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Kummer criterion on a grid: if E[p](c) is a grid pt i j (i, j < p)    *)
(* adding like (Z/p)^2, zeta is a primitive p-th root of unity, theta^p = v  *)
(* for a unit v of r, and Galois automorphisms act by                        *)
(* g(pt i j) = pt((a i + b j) mod p) j when g zeta = zeta^a and              *)
(* g theta = zeta^b theta, then E[p](c) is flat (FLAT_GALOIS_MODULE_KUMMER   *)
(* with kap(pt i j) = zeta^i theta^j and jj(pt i j) = j).                    *)
(* ------------------------------------------------------------------------- *)

let KFM_CARRY_RING = prove
 (`!(c:C ring) z1 z2 t1 t2 t0 w w'.
        z1 IN ring_carrier c /\ z2 IN ring_carrier c /\
        t1 IN ring_carrier c /\ t2 IN ring_carrier c /\
        t0 IN ring_carrier c /\ w IN ring_carrier c /\
        w' IN ring_carrier c /\
        ring_mul c t1 t2 = ring_mul c t0 w /\ ring_mul c w' w = ring_1 c
        ==> ring_mul c (ring_mul c z1 z2) t0 =
            ring_mul c w' (ring_mul c (ring_mul c z1 t1)
                                      (ring_mul c z2 t2))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let KFM_GRID_FLAT = prove
 (`!(r:A ring) (c:C ring) u a1 a2 a3 a4 a6 p
    (pt:num->num->(C#C)option) zeta theta v.
        PID r /\ field c /\ ring_monomorphism(r,c) u /\
        (!y. y IN ring_carrier c /\
             (!g. g IN group_carrier(galois_group(r,c) u) ==> g y = y)
             ==> ?a b. a IN ring_carrier r /\ b IN ring_carrier r /\
                       ~(b = ring_0 r) /\ ring_mul c (u b) y = u a) /\
        a1 IN ring_carrier c /\ a2 IN ring_carrier c /\
        a3 IN ring_carrier c /\ a4 IN ring_carrier c /\
        a6 IN ring_carrier c /\
        ~(ec_disc(c,a1,a2,a3,a4,a6) = ring_0 c) /\ prime p /\
        ec_tors(c,a1,a2,a3,a4,a6) p = {pt i j | i < p /\ j < p} /\
        (!i j i' j'.
           i < p /\ j < p /\ i' < p /\ j' < p /\ pt i j = pt i' j'
           ==> i = i' /\ j = j') /\
        (!i j i' j'.
           i < p /\ j < p /\ i' < p /\ j' < p
           ==> ec_add(c,a1,a2,a3,a4,a6) (pt i j) (pt i' j') =
               pt ((i + i') MOD p) ((j + j') MOD p)) /\
        zeta IN ring_carrier c /\ ring_pow c zeta p = ring_1 c /\
        ~(zeta = ring_1 c) /\
        theta IN ring_carrier c /\ ~(theta = ring_0 c) /\
        ring_unit r v /\ ring_pow c theta p = u v /\
        (!g a b i j.
           g IN group_carrier(galois_group(r,c) u) /\
           g zeta = ring_pow c zeta a /\
           g theta = ring_mul c (ring_pow c zeta b) theta /\
           i < p /\ j < p
           ==> ec_map g (pt i j) = pt ((a * i + b * j) MOD p) j)
        ==> flat_galois_module (r,c) u
             (subgroup_generated (ec_group(c,a1,a2,a3,a4,a6))
                                 (ec_tors(c,a1,a2,a3,a4,a6) p))
             (\g. ec_map g)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,c) -> if l = "" then ASSUME_TAC c else LABEL_TAC l c)
     (zip ["";"";"";"desc";"";"";"";"";"";"";"";"tors";"inj";"add";
           "";"";"";"";"";"";"";"gal"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `?ij:(C#C)option->num#num.
      !i j. i < p /\ j < p ==> ij((pt:num->num->(C#C)option) i j) = (i,j)`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`\x:num#num. (pt:num->num->(C#C)option) (FST x) (SND x)`;
      `{x:num#num | FST x < p /\ SND x < p}`] INJECTIVE_ON_LEFT_INVERSE) THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; PAIR_EQ; FST; SND] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    REWRITE_TAC[GSYM CONJ_ASSOC] THEN
    ANTS_TAC THENL [USE_THEN "inj" ACCEPT_TAC; MESON_TAC[]];
    REMOVE_THEN "inj" (K ALL_TAC) THEN STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN `(u:A->C) v IN ring_carrier c` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `a1:C`; `a2:C`; `a3:C`; `a4:C`; `a6:C`;
                 `p:num`] RVF_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2
   (LABEL_TAC "mul") (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
   (LABEL_TAC "ab") (CONJUNCTS_THEN2 (LABEL_TAC "fin") (K ALL_TAC)))))) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(r:A ring,c:C ring) u)
        ==> ring_homomorphism(c,c) g /\
            ?a b. g zeta = ring_pow c zeta a /\
                  g theta = ring_mul c (ring_pow c zeta b) theta /\
                  !i j. i < p /\ j < p
                        ==> ec_map g ((pt:num->num->(C#C)option) i j) =
                            pt ((a * i + b * j) MOD p) j`
  (LABEL_TAC "exps") THENL
   [X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->C`; `zeta:C`; `theta:C`;
                   `(u:A->C) v`; `p:num`] KFM_GALOIS_EXPONENTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GALOIS_GROUP_FIXES THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `c:C ring`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:num` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:num` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "gal" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "gal" (K ALL_TAC)] THEN
  ABBREV_TAC `M = subgroup_generated (ec_group(c:C ring,a1,a2,a3,a4,a6))
                    (ec_tors(c,a1,a2,a3,a4,a6) p)` THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `c:C ring`; `u:A->C`; `M:((C#C)option)group`;
    `\g:C->C. ec_map g`; `p:num`; `v:A`;
    `\x. ring_mul c (ring_pow c (zeta:C) (FST((ij:(C#C)option->num#num) x)))
                    (ring_pow c theta (SND(ij x)))`;
    `\x. SND((ij:(C#C)option->num#num) x)`] FLAT_GALOIS_MODULE_KUMMER) THEN
  BETA_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [USE_THEN "car" SUBST1_TAC THEN USE_THEN "fin" ACCEPT_TAC;
    X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN
    USE_THEN "exps" (MP_TAC o SPEC `g:C->C`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:num`
     (X_CHOOSE_THEN `b:num` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "act")))))) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
    USE_THEN "car" SUBST1_TAC THEN USE_THEN "mul" SUBST1_TAC THEN
    USE_THEN "tors" SUBST1_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC; IMP_CONJ;
                RIGHT_FORALL_IMP_THM] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [USE_THEN "act" (fun th -> ASM_SIMP_TAC[th]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`(a * i + b * j) MOD p`; `j:num`] THEN
      ASM_REWRITE_TAC[MOD_LT_EQ];
      ASM_SIMP_TAC[MOD_LT_EQ; KFM_MOD_LINEAR]];
    USE_THEN "car" SUBST1_TAC THEN USE_THEN "tors" SUBST1_TAC THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FST; SND; RING_MUL; RING_POW] THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE; RING_MUL_LID; RING_POW] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]);
    USE_THEN "car" SUBST1_TAC THEN USE_THEN "tors" SUBST1_TAC THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    MAP_EVERY (fun t -> X_GEN_TAC t THEN DISCH_TAC)
     [`i:num`; `j:num`; `i':num`; `j':num`] THEN
    ASM_SIMP_TAC[FST; SND] THEN
    DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `i:num = i'` (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`c:C ring`; `zeta:C`; `p:num`] KFM_ROOTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`c:C ring`; `ring_pow c (theta:C) j'`]
      INTEGRAL_DOMAIN_MUL_RCANCEL) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW;
                 INTEGRAL_DOMAIN_POW_EQ_0];
    USE_THEN "mul" SUBST1_TAC THEN USE_THEN "car" SUBST1_TAC THEN
    USE_THEN "tors" SUBST1_TAC THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    MAP_EVERY (fun t -> X_GEN_TAC t THEN DISCH_TAC)
     [`i:num`; `j:num`; `i':num`; `j':num`] THEN
    ASM_SIMP_TAC[FST; SND; MOD_LT_EQ] THEN
    MP_TAC(ISPECL [`c:C ring`; `zeta:C`; `p:num`] KFM_ROOTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
    ASM_SIMP_TAC[RING_POW_ADD; MOD_ADD_CASES] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[RING_POW_ADD; SRS_MUL_SWAP; RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul c (ring_pow c theta j) (ring_pow c theta j') =
      ring_mul c (ring_pow c theta ((j + j') - p)) ((u:A->C) v)`
    ASSUME_TAC THENL
     [UNDISCH_THEN `ring_pow c theta p = (u:A->C) v` (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN
      UNDISCH_TAC `~(j + j' < (p:num))` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul c ((u:A->C) (ring_inv r v)) (u v) = ring_1 c`
    ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th); RING_INV]) THEN
      ASM_SIMP_TAC[RING_MUL_LINV] THEN
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_1);
      ALL_TAC] THEN
    MATCH_MP_TAC KFM_CARRY_RING THEN EXISTS_TAC `(u:A->C) v` THEN
    ASM_SIMP_TAC[RING_POW] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[RING_INV];
    X_GEN_TAC `g:C->C` THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    DISCH_TAC THEN
    USE_THEN "exps" (MP_TAC o SPEC `g:C->C`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ghom") (X_CHOOSE_THEN `a:num`
     (X_CHOOSE_THEN `b:num` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "act")))))) THEN
    USE_THEN "car" SUBST1_TAC THEN USE_THEN "tors" SUBST1_TAC THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    USE_THEN "act" (fun th -> ASM_SIMP_TAC[th; FST; SND; MOD_LT_EQ]) THEN
    USE_THEN "ghom" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW]) THEN
    MP_TAC(ISPECL [`c:C ring`; `zeta:C`; `p:num`] KFM_ROOTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_POW_POW; RING_MUL_POW; RING_POW;
                 RING_MUL_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* Facts in the setting of the Tate curve: units of O are nonzero, the       *)
(* curve E_q0 has coefficients in L and Delta <> 0 (TATE_EVAL_DISC), the     *)
(* Galois action on zeta^i Q^j and on q0 = Q^p, and q0/(zeta^i Q^j) in J.    *)
(* ------------------------------------------------------------------------- *)

let KFM_UNIT_NZ = prove
 (`!(L:B ring) s x.
        field L /\ ring_unit (subring_generated L s) x
        ==> x IN ring_carrier L /\ ~(x = ring_0 L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    MP_TAC(ISPECL [`L:B ring`; `s:B->bool`]
      RING_CARRIER_SUBRING_GENERATED_SUBSET) THEN
    SET_TAC[];
    DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPEC `subring_generated (L:B ring) s` RING_UNIT_0) THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED; TRIVIAL_RING_10] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL]]);;

let KFM_CURVE_FACTS = prove
 (`!(L:B ring) Vs O J EV1 a4q a6q q0.
        field L /\ O = subring_generated L Vs /\
        ring_ideal O J /\ adically_complete O J /\
        EV1 = (\f q0. powser_extend (integer_ring,O) J (ring_of_int O)
                                  (\i:num. q0) (f:(num->num)->int)) /\
        a4q IN ring_carrier(powser_ring integer_ring {0}) /\
        a6q IN ring_carrier(powser_ring integer_ring {0}) /\
        a4q monomial_1 = &0 /\ a6q monomial_1 = &0 /\
        a6q (monomial_var 0) = -- &1 /\
        q0 IN J /\ ~(q0 = ring_0 O)
        ==> EV1 a4q q0 IN ring_carrier L /\ EV1 a6q q0 IN ring_carrier L /\
            ~(ec_disc(L,ring_1 L,ring_0 L,ring_0 L,EV1 a4q q0,EV1 a6q q0) =
              ring_0 L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:B ring`; `Vs:B->bool`; `O:B ring`; `J:B->bool`;
                `EV1:((num->num)->int)->B->B`; `a4q:(num->num)->int`;
                `a6q:(num->num)->int`; `q0:B`] TATE_EVAL_DISC) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN `ring_carrier(O:B ring) SUBSET ring_carrier L`
  (LABEL_TAC "sub") THENL
   [FIRST_ASSUM(SUBST1_TAC o check ((=) `O:B ring` o lhs o concl)) THEN
    REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN ring_carrier(powser_ring integer_ring {0})
        ==> (EV1:((num->num)->int)->B->B) f q0 IN ring_carrier L`
  (LABEL_TAC "ev") THENL
   [X_GEN_TAC `f:(num->num)->int` THEN DISCH_TAC THEN
    USE_THEN "sub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    FIRST_ASSUM(SUBST1_TAC o
      check ((=) `EV1:((num->num)->int)->B->B` o lhs o concl)) THEN
    BETA_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `J:B->bool`;
                   `ring_of_int(O:B ring)`; `{0:num}`; `\i:num. (q0:B)`;
                   `f:(num->num)->int`] POWSER_EXTEND) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_SING;
                  IN_SING; FORALL_UNWIND_THM2] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q0:B) IN ring_carrier L` ASSUME_TAC THENL
   [USE_THEN "sub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
      MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((q0:B) = ring_0 L)` ASSUME_TAC THENL
   [UNDISCH_TAC `~((q0:B) = ring_0 O)` THEN
    FIRST_ASSUM(SUBST1_TAC o check ((=) `O:B ring` o lhs o concl)) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:B) IN ring_carrier L /\ ~(d = ring_0 L)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC KFM_UNIT_NZ THEN EXISTS_TAC `Vs:B->bool` THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check ((=) `O:B ring` o lhs o concl)) THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "ev" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "ev" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL [`L:B ring`; `q0:B`; `d:B`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]]);;

let KFM_GALOIS_POWERS = prove
 (`!(c:C ring) g zeta theta pk Q e a b p i j.
        ring_homomorphism(c,c) g /\
        zeta IN ring_carrier c /\ theta IN ring_carrier c /\
        pk IN ring_carrier c /\ ring_pow c zeta p = ring_1 c /\
        g pk = pk /\ g zeta = ring_pow c zeta a /\
        g theta = ring_mul c (ring_pow c zeta b) theta /\
        Q = ring_mul c (ring_pow c pk e) theta
        ==> g(ring_mul c (ring_pow c zeta i) (ring_pow c Q j)) =
            ring_mul c (ring_pow c zeta ((a * i + b * j) MOD p))
                       (ring_pow c Q j) /\
            g(ring_pow c Q p) = ring_pow c Q p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(Q:C) IN ring_carrier c /\
    (g:C->C) Q = ring_mul c (ring_pow c zeta b) Q`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW]) THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW];
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `Q:C`))] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW]) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_pow c zeta ((a * i + b * j) MOD p) =
      ring_pow c (zeta:C) (a * i + b * j)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_POW_MOD_ORDER_GEN THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_POW_ADD; RING_POW_POW; RING_MUL_POW; RING_POW;
                   RING_MUL_ASSOC]];
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE; RING_MUL_LID; RING_POW]]);;

let KFM_ZQ_IDEAL = prove
 (`!(c:C ring) Vs O J zeta Q q0 p i j.
        field c /\ O = subring_generated c Vs /\ ring_ideal O J /\
        zeta IN ring_carrier O /\ ring_pow c zeta p = ring_1 c /\
        Q IN J /\ ~(Q = ring_0 c) /\ q0 = ring_pow c Q p /\ i < p /\ j < p
        ==> ring_mul c (ring_pow c zeta i) (ring_pow c Q j)
              IN ring_carrier O /\
            ring_div c q0
              (ring_mul c (ring_pow c zeta i) (ring_pow c Q j)) IN J`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `q0:C`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  ABBREV_TAC `S = subring_generated (c:C ring) Vs` THEN
  SUBGOAL_THEN
   `ring_mul S = ring_mul (c:C ring) /\ ring_pow S = ring_pow c /\
    ring_carrier S SUBSET ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
                RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier S SUBSET ring_carrier(c:C ring) /\
                J SUBSET ring_carrier S`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y. x IN ring_carrier S /\ y IN ring_carrier S
           ==> ring_mul c x y IN ring_carrier S) /\
    (!x n. x IN ring_carrier S ==> ring_pow c x n IN ring_carrier S) /\
    (!x y. x IN ring_carrier S /\ y IN J ==> ring_mul c x y IN J) /\
    (!x n. x IN J /\ ~(n = 0) ==> ring_pow c (x:C) n IN J)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
     [MP_TAC(ISPECL [`S:C ring`; `x:C`; `y:C`] RING_MUL);
      MP_TAC(ISPECL [`S:C ring`; `x:C`; `n:num`] RING_POW);
      MP_TAC(ISPECL [`S:C ring`; `J:C->bool`; `x:C`; `y:C`]
        IN_RING_IDEAL_LMUL);
      MP_TAC(ISPECL [`S:C ring`; `J:C->bool`; `x:C`; `n:num`]
        RING_POW_IN_IDEAL)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(zeta:C) IN ring_carrier c /\ (Q:C) IN ring_carrier c /\
                Q IN ring_carrier S`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `i < (p:num)` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(zeta = ring_0 (c:C ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow c (ring_0 c) p = ring_1 (c:C ring)` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow c Q p =
    ring_mul c (ring_mul c (ring_pow c zeta i) (ring_pow c Q j))
      (ring_mul c (ring_pow c zeta (p - i)) (ring_pow c (Q:C) (p - j)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `ring_pow c (zeta:C) i`; `ring_pow c (Q:C) j`;
                   `ring_pow c (zeta:C) (p - i)`; `ring_pow c (Q:C) (p - j)`]
      SRS_MUL_SWAP) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN
    ASM_SIMP_TAC[ARITH_RULE `(i:num) < p ==> i + p - i = p`] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PFORM_FIELD_MUL_DIV; RING_MUL; RING_POW; FIELD_MUL_EQ_0;
               FIELD_POW_EQ_0] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    can (find_term ((=) `ring_mul (c:C ring)`)) (concl th) &&
    can (find_term ((=) `J:C->bool`)) (concl th))) THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `j < (p:num)` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The p-adic setting: c is a field of characteristic 0, Z_p is a PID with   *)
(* a monomorphism into c and Galois descent (as in                           *)
(* EC_FLAT_GALOIS_MODULE_GOOD_REDUCTION), and the facts on zeta, theta,      *)
(* pi = p, Q = pi^e theta and q0 = Q^p in L-terms.                           *)
(* ------------------------------------------------------------------------- *)

let KFM_PADIC_FACTS = prove
 (`!p (c:C ring) h.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h
        ==> field c /\ ring_char c = 0 /\ PID(padic_integer_ring p) /\
            ring_monomorphism(padic_integer_ring p,c)
              (h o padic_integer_inclusion p) /\
            (!y. y IN ring_carrier c /\
                 (!g. g IN group_carrier
                        (galois_group(padic_integer_ring p,c)
                           (h o padic_integer_inclusion p))
                      ==> g y = y)
                 ==> ?a b. a IN ring_carrier(padic_integer_ring p) /\
                           b IN ring_carrier(padic_integer_ring p) /\
                           ~(b = ring_0(padic_integer_ring p)) /\
                           ring_mul c ((h o padic_integer_inclusion p) b) y =
                           (h o padic_integer_inclusion p) a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    galois_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION; galois_extension;
                 ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM];
                    ALL_TAC] THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN ASM_SIMP_TAC[DVR];
    X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `padic_number_field p`;
                   `c:C ring`; `padic_integer_inclusion p`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `y:C`] FIELD_OF_FRACTIONS_GALOIS_DESCENT) THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD]]);;

let KFM_LOCAL_FACTS = prove
 (`!p (c:C ring) h Vs O J zeta theta wu e Q q0.
        prime p /\ field c /\
        ring_monomorphism(padic_integer_ring p,c)
          (h o padic_integer_inclusion p) /\
        O = subring_generated c Vs /\ ring_ideal O J /\
        (!x. x IN ideal_generated (padic_integer_ring p)
                    {padic_integer_map p (&p)}
             ==> (h o padic_integer_inclusion p) x IN J) /\
        zeta IN ring_carrier O /\ ring_pow O zeta p = ring_1 O /\
        ~(zeta = ring_1 O) /\
        theta IN ring_carrier O /\ ring_unit O theta /\
        ring_pow O theta p = (h o padic_integer_inclusion p) wu /\
        1 <= e /\
        Q = ring_mul O (ring_pow O ((h o padic_integer_inclusion p)
                                      (padic_integer_map p (&p))) e) theta /\
        q0 = ring_pow O Q p
        ==> zeta IN ring_carrier c /\ ring_pow c zeta p = ring_1 c /\
            ~(zeta = ring_1 c) /\
            theta IN ring_carrier c /\ ~(theta = ring_0 c) /\
            ring_pow c theta p = (h o padic_integer_inclusion p) wu /\
            (h o padic_integer_inclusion p) (padic_integer_map p (&p))
              IN ring_carrier c /\
            Q = ring_mul c (ring_pow c ((h o padic_integer_inclusion p)
                                         (padic_integer_map p (&p))) e)
                           theta /\
            Q IN J /\ ~(Q = ring_0 c) /\
            q0 = ring_pow c Q p /\ ring_pow O Q p = q0 /\
            q0 IN J /\ ~(q0 = ring_0 O)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `q0:C`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `Q:C`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    lhs(concl th) = `O:C ring`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 SUBRING_GENERATED;
                              RING_POW_SUBRING_GENERATED]) THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED] THEN
  ABBREV_TAC `S = subring_generated (c:C ring) Vs` THEN
  ABBREV_TAC `pk = ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                    padic_integer_inclusion p) (padic_integer_map p (&p))` THEN
  SUBGOAL_THEN
   `ring_mul S = ring_mul (c:C ring) /\ ring_pow S = ring_pow c /\
    ring_0 S = ring_0 c /\
    (!x. x IN ring_carrier S ==> x IN ring_carrier c) /\
    (!x. x IN J ==> x IN ring_carrier S)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      EXPAND_TAC "S" THEN REWRITE_TAC[RING_POW_SUBRING_GENERATED];
      EXPAND_TAC "S" THEN REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      EXPAND_TAC "S" THEN
      REWRITE_TAC[GSYM SUBSET; RING_CARRIER_SUBRING_GENERATED_SUBSET];
      REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y. x IN J /\ y IN ring_carrier S ==> ring_mul c x y IN J) /\
    (!x n. x IN J /\ ~(n = 0) ==> ring_pow c (x:C) n IN J)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
     [MP_TAC(ISPECL [`S:C ring`; `J:C->bool`; `x:C`; `y:C`]
        IN_RING_IDEAL_RMUL);
      MP_TAC(ISPECL [`S:C ring`; `J:C->bool`; `x:C`; `n:num`]
        RING_POW_IN_IDEAL)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `padic_integer_map p (&p) IN ring_carrier(padic_integer_ring p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `integer_ring` THEN REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(pk:C) IN J` ASSUME_TAC THENL
   [EXPAND_TAC "pk" THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ideal_generated:((num->int->bool)ring)->
             ((num->int->bool)->bool)->((num->int->bool)->bool)`))
          (concl th))) THEN
    ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(pk = ring_0 (c:C ring))` ASSUME_TAC THENL
   [EXPAND_TAC "pk" THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `c:C ring`;
                   `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
                    padic_integer_inclusion p`;
                   `padic_integer_map p (&p)`] RING_MONOMORPHISM_EQ_0) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `padic_integer_ring p`;
                   `padic_integer_map p`; `&p:int`]
      RING_MONOMORPHISM_EQ_0) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[INTEGER_RING; IN_UNIV]];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INTEGER_RING; INT_OF_NUM_EQ] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `Vs:C->bool`; `theta:C`] KFM_UNIT_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(e = 0) /\ (pk:C) IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ);
      UNDISCH_TAC `1 <= e` THEN ARITH_TAC;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul c (ring_pow c pk e) theta IN (J:C->bool)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0; FIELD_POW_EQ_0; RING_MUL; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* T3: with Q = pi^e theta and q0 = Q^p, E_q0[p](c) is the grid             *)
(* TP(zeta^i Q^j) (TATE_TORSION_BASIS), adding like (Z/p)^2                 *)
(* (TATE_TORSION_ADD), with g TP(zeta^i Q^j) = TP(zeta^(a i + b j) Q^j)     *)
(* (TATE_TORSION_GALOIS), so KFM_GRID_FLAT applies.                          *)
(* ------------------------------------------------------------------------- *)

let TATE_KUMMER_FLAT_MODULE = prove
 (`!p (c:C ring) h Vs O J EV1 EV2 P R u v Du Dv Dw Dt XH YH a4q a6q A4 A6
   XHu XHv XHw YHu YHv YHw Nx Ny Sx Mx zeta theta wu e Q q0.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        O = subring_generated c Vs /\
        ring_ideal O J /\ adically_complete O J /\ ~(ring_1 O IN J) /\
        (!x. x IN ring_carrier(padic_integer_ring p)
             ==> (h o padic_integer_inclusion p) x IN ring_carrier O) /\
        (!x. x IN ideal_generated (padic_integer_ring p)
                    {padic_integer_map p (&p)}
             ==> (h o padic_integer_inclusion p) x IN J) /\
        (!g. g IN group_carrier(galois_group(padic_integer_ring p,c)
                                  (h o padic_integer_inclusion p))
             ==> (!x. x IN ring_carrier O ==> g x IN ring_carrier O) /\
                 (!x. x IN J ==> g x IN J)) /\
        EV1 = (\f q0. powser_extend (integer_ring,O) J (ring_of_int O)
                                  (\i:num. q0) (f:(num->num)->int)) /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        R = powser_ring integer_ring (:num) /\
        u = poly_var integer_ring (0:num) /\
        Du = ring_sub R (ring_1 R) u /\
        XH IN ring_carrier R /\ YH IN ring_carrier R /\
        (!m. ~(XH m = &0) \/ ~(YH m = &0) ==> !k. 2 <= k ==> m k = 0) /\
        (?c. !m. ~(XH m = &0) \/ ~(YH m = &0) ==> m 0 <= 2 * m 1 + c) /\
        (!a. XH (\i. if i = 0 then a else 0) = if a = 1 then &1 else &0) /\
        (!a. YH (\i. if i = 0 then a else 0) = if a = 2 then &1 else &0) /\
        a4q IN ring_carrier(powser_ring integer_ring {0}) /\
        a6q IN ring_carrier(powser_ring integer_ring {0}) /\
        a4q monomial_1 = &0 /\ a6q monomial_1 = &0 /\
        a6q (monomial_var 0) = -- &1 /\
        A4 = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                  then a4q (\i. if i = 0 then m 0 else 0) else &0) /\
        A6 = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                  then a6q (\i. if i = 0 then m 0 else 0) else &0) /\
        ring_add R (ring_pow R YH 2) (ring_mul R (ring_mul R Du XH) YH) =
        ring_add R (ring_pow R XH 3)
          (ring_add R (ring_mul R (ring_mul R A4 (ring_pow R Du 4)) XH)
                      (ring_mul R A6 (ring_pow R Du 6))) /\
        v = poly_var integer_ring (1:num) /\
        Dv = ring_sub R (ring_1 R) v /\
        Dw = ring_sub R (ring_1 R) (ring_mul R u v) /\
        XHu = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
                  then XH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        XHv = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
                  then XH (\i. if i = 0 then m 1 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        XHw = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1
                  then XH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        YHu = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
                  then YH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        YHv = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
                  then YH (\i. if i = 0 then m 1 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        YHw = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1
                  then YH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        Nx = ring_sub R (ring_mul R XHv (ring_pow R Du 2))
                        (ring_mul R XHu (ring_pow R Dv 2)) /\
        Ny = ring_sub R (ring_mul R YHv (ring_pow R Du 3))
                        (ring_mul R YHu (ring_pow R Dv 3)) /\
        Sx = ring_add R
              (ring_mul R XHw
                 (ring_mul R (ring_pow R Du 2) (ring_pow R Dv 2)))
              (ring_add R
                (ring_mul R XHu
                   (ring_mul R (ring_pow R Dw 2) (ring_pow R Dv 2)))
                (ring_mul R XHv
                   (ring_mul R (ring_pow R Dw 2) (ring_pow R Du 2)))) /\
        Mx = ring_sub R (ring_mul R (ring_mul R YHu XHv) Dv)
                        (ring_mul R (ring_mul R YHv XHu) Du) /\
        ring_mul R (ring_mul R Sx Nx) Nx =
        ring_mul R (ring_pow R Dw 2)
          (ring_add R (ring_pow R Ny 2)
                      (ring_mul R (ring_mul R Ny Nx) (ring_mul R Du Dv))) /\
        ring_mul R (ring_mul R YHw Nx) (ring_mul R Du Dv) =
        ring_sub R
          (ring_neg R (ring_mul R (ring_mul R (ring_add R Ny
             (ring_mul R Nx (ring_mul R Du Dv))) XHw) Dw))
          (ring_mul R Mx (ring_pow R Dw 3)) /\
        Dt = ring_sub R (ring_1 R) v /\
        ring_mul R
          (\m. XH (\i. if i = 0 then m 1 else if i = 1 then m 0 else m i))
          (ring_pow R Du 2) =
        ring_mul R XH (ring_pow R Dt 2) /\
        ring_mul R
          (\m. YH (\i. if i = 0 then m 1 else if i = 1 then m 0 else m i))
          (ring_pow R Du 3) =
        ring_neg R
          (ring_mul R (ring_pow R Dt 3) (ring_add R (ring_mul R XH Du) YH)) /\
        P = (\w t. if w = ring_1 c then NONE
                   else SOME(ring_div c (EV2 XH w t)
                              (ring_pow c (ring_sub c (ring_1 c) w) 2),
                             ring_div c (EV2 YH w t)
                              (ring_pow c (ring_sub c (ring_1 c) w) 3))) /\
        zeta IN ring_carrier O /\ ring_pow O zeta p = ring_1 O /\
        ~(zeta = ring_1 O) /\
        theta IN ring_carrier O /\ ring_unit O theta /\
        wu IN ring_carrier(padic_integer_ring p) /\
        ring_unit (padic_integer_ring p) wu /\
        ring_pow O theta p = (h o padic_integer_inclusion p) wu /\
        1 <= e /\
        Q = ring_mul O (ring_pow O ((h o padic_integer_inclusion p)
                                      (padic_integer_map p (&p))) e) theta /\
        q0 = ring_pow O Q p
        ==> flat_galois_module
             (padic_integer_ring p,c) (h o padic_integer_inclusion p)
             (subgroup_generated
               (ec_group(c,ring_1 c,ring_0 c,ring_0 c,EV1 a4q q0,EV1 a6q q0))
               (ec_tors(c,ring_1 c,ring_0 c,ring_0 c,EV1 a4q q0,EV1 a6q q0)
                  p))
             (\g. ec_map g)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> if l = "" then ASSUME_TAC t else LABEL_TAC l t)
     (zip ["";"";"";"";"";"";"";"";"";"stab";"";"";"";"";"";"";"";"";"";"";
          "";"";"";"";"";"";"";"";"";"";"";"";"";"";"";"";"";"";"";"";"";"";
          "";"";"";"";"";"";"";"";"";"";"";"";"";"";"";"";
          ""] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    KFM_PADIC_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "desc"))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `Vs:C->bool`; `O:C ring`; `J:C->bool`; `zeta:C`; `theta:C`;
                 `wu:num->int->bool`; `e:num`; `Q:C`; `q0:C`]
    KFM_LOCAL_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`c:C ring`; `Vs:C->bool`; `O:C ring`; `J:C->bool`;
                 `EV1:((num->num)->int)->C->C`; `a4q:(num->num)->int`;
                 `a6q:(num->num)->int`; `q0:C`] KFM_CURVE_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `?TP:C->(C#C)option. TP = (\w. P w (ring_div c q0 w))`
  STRIP_ASSUME_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?ZQ:num->num->C.
      ZQ = (\i j. ring_mul c (ring_pow c zeta i) (ring_pow c Q j))`
  STRIP_ASSUME_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`c:C ring`; `Vs:C->bool`; `O:C ring`; `J:C->bool`;
    `EV1:((num->num)->int)->C->C`; `EV2:((num->num)->int)->C->C->C`;
    `P:C->C->(C#C)option`; `TP:C->(C#C)option`; `R:((num->num)->int)ring`;
    `u:(num->num)->int`; `v:(num->num)->int`; `Du:(num->num)->int`;
    `Dv:(num->num)->int`; `Dw:(num->num)->int`; `Dt:(num->num)->int`;
    `XH:(num->num)->int`; `YH:(num->num)->int`; `a4q:(num->num)->int`;
    `a6q:(num->num)->int`; `A4:(num->num)->int`; `A6:(num->num)->int`;
    `XHu:(num->num)->int`; `XHv:(num->num)->int`; `XHw:(num->num)->int`;
    `YHu:(num->num)->int`; `YHv:(num->num)->int`; `YHw:(num->num)->int`;
    `Nx:(num->num)->int`; `Ny:(num->num)->int`; `Sx:(num->num)->int`;
    `Mx:(num->num)->int`; `p:num`; `zeta:C`; `Q:C`; `q0:C`;
    `ZQ:num->num->C`; `(EV1:((num->num)->int)->C->C) a4q q0`;
    `(EV1:((num->num)->int)->C->C) a6q q0`]
    TATE_TORSION_BASIS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REFL_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tors") (LABEL_TAC "inj"))] THEN
  MP_TAC(ISPECL
   [`c:C ring`; `Vs:C->bool`; `O:C ring`; `J:C->bool`;
    `EV1:((num->num)->int)->C->C`; `EV2:((num->num)->int)->C->C->C`;
    `P:C->C->(C#C)option`; `TP:C->(C#C)option`; `R:((num->num)->int)ring`;
    `u:(num->num)->int`; `v:(num->num)->int`; `Du:(num->num)->int`;
    `Dv:(num->num)->int`; `Dw:(num->num)->int`; `Dt:(num->num)->int`;
    `XH:(num->num)->int`; `YH:(num->num)->int`; `a4q:(num->num)->int`;
    `a6q:(num->num)->int`; `A4:(num->num)->int`; `A6:(num->num)->int`;
    `XHu:(num->num)->int`; `XHv:(num->num)->int`; `XHw:(num->num)->int`;
    `YHu:(num->num)->int`; `YHv:(num->num)->int`; `YHw:(num->num)->int`;
    `Nx:(num->num)->int`; `Ny:(num->num)->int`; `Sx:(num->num)->int`;
    `Mx:(num->num)->int`; `p:num`; `zeta:C`; `Q:C`; `q0:C`;
    `ZQ:num->num->C`; `(EV1:((num->num)->int)->C->C) a4q q0`;
    `(EV1:((num->num)->int)->C->C) a6q q0`]
    TATE_TORSION_ADD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REFL_TAC;
    DISCH_THEN(LABEL_TAC "add" o CONJUNCT1 o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `!g a b i j.
      g IN group_carrier(galois_group(padic_integer_ring p,c)
                           ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                            padic_integer_inclusion p)) /\
      g zeta = ring_pow c zeta a /\
      g theta = ring_mul c (ring_pow c zeta b) theta /\
      i < p /\ j < p
      ==> ec_map g ((TP:C->(C#C)option) ((ZQ:num->num->C) i j)) =
          TP (ZQ ((a * i + b * j) MOD p) j)`
  (LABEL_TAC "gal") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    USE_THEN "stab" (MP_TAC o SPEC `g:C->C`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(g:C->C)
        (((h:((num->int->bool)#(num->int->bool)->bool)->C) o
          padic_integer_inclusion p) (padic_integer_map p (&p))) =
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) (padic_integer_map p (&p))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_FIXES THEN
      MAP_EVERY EXISTS_TAC [`padic_integer_ring p`; `c:C ring`] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `integer_ring` THEN REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
      MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
                  MATCH_MP INTEGER_ADIC_COMPLETION);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->C`; `zeta:C`; `theta:C`;
                   `((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                     padic_integer_inclusion p) (padic_integer_map p (&p))`;
                   `Q:C`; `e:num`; `a:num`; `b:num`; `p:num`; `i:num`;
                   `j:num`] KFM_GALOIS_POWERS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gzq") ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`c:C ring`; `Vs:C->bool`; `O:C ring`; `J:C->bool`;
                   `zeta:C`; `Q:C`; `q0:C`; `p:num`; `i:num`; `j:num`]
      KFM_ZQ_IDEAL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `(g:C->C) q0 = q0` ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o
        check ((=) `q0 = ring_pow c (Q:C) p` o concl)) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`c:C ring`; `Vs:C->bool`; `O:C ring`; `J:C->bool`;
      `EV1:((num->num)->int)->C->C`; `EV2:((num->num)->int)->C->C->C`;
      `P:C->C->(C#C)option`; `TP:C->(C#C)option`;
      `R:((num->num)->int)ring`; `u:(num->num)->int`; `Du:(num->num)->int`;
      `XH:(num->num)->int`; `YH:(num->num)->int`; `a4q:(num->num)->int`;
      `a6q:(num->num)->int`; `A4:(num->num)->int`; `A6:(num->num)->int`;
      `q0:C`; `g:C->C`;
      `ring_mul c (ring_pow c zeta i) (ring_pow c (Q:C) j)`]
      TATE_TORSION_GALOIS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `ZQ:num->num->C`)) THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "gzq" SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`padic_integer_ring p`; `c:C ring`;
    `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p`;
    `ring_1 c:C`; `ring_0 c:C`; `ring_0 c:C`;
    `(EV1:((num->num)->int)->C->C) a4q q0`;
    `(EV1:((num->num)->int)->C->C) a6q q0`;
    `p:num`; `\i j. (TP:C->(C#C)option) ((ZQ:num->num->C) i j)`;
    `zeta:C`; `theta:C`; `wu:num->int->bool`] KFM_GRID_FLAT) THEN
  BETA_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[RING_0; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* TATE_KUMMER_FLAT.                                                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* For a theorem A1 /\ ... /\ An ==> C and names x1,...,xk (in order), each  *)
(* xi a variable with a conjunct xi = ti: instantiate xi to ti. The          *)
(* conjuncts become reflexive.                                               *)
(* ------------------------------------------------------------------------- *)

let KFT_UNWIND_RULE =
  let unwind th nm =
    let d = find (fun t -> is_eq t && is_var(lhs t) &&
                           fst(dest_var(lhs t)) = nm)
                 (conjuncts(lhand(concl th))) in
    INST [rhs d,lhs d] th in
  fun nms th -> rev_itlist (fun nm th -> unwind th nm) nms th;;

(* ------------------------------------------------------------------------- *)
(* T4. E_q[p](c) is a flat Galois module over Z_p.                           *)
(* ------------------------------------------------------------------------- *)

let TATE_KUMMER_FLAT = prove
 (`!p (c:C ring) h R u v Du Dv Dw Dt XH YH a4q a6q A4 A6
   XHu XHv XHw YHu YHv YHw Nx Ny Sx Mx q.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        R = powser_ring integer_ring (:num) /\
        u = poly_var integer_ring (0:num) /\
        Du = ring_sub R (ring_1 R) u /\
        XH IN ring_carrier R /\ YH IN ring_carrier R /\
        (!m. ~(XH m = &0) \/ ~(YH m = &0) ==> !k. 2 <= k ==> m k = 0) /\
        (?c. !m. ~(XH m = &0) \/ ~(YH m = &0) ==> m 0 <= 2 * m 1 + c) /\
        (!a. XH (\i. if i = 0 then a else 0) = if a = 1 then &1 else &0) /\
        (!a. YH (\i. if i = 0 then a else 0) = if a = 2 then &1 else &0) /\
        a4q IN ring_carrier(powser_ring integer_ring {0}) /\
        a6q IN ring_carrier(powser_ring integer_ring {0}) /\
        a4q monomial_1 = &0 /\ a6q monomial_1 = &0 /\
        a6q (monomial_var 0) = -- &1 /\
        A4 = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                  then a4q (\i. if i = 0 then m 0 else 0) else &0) /\
        A6 = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                  then a6q (\i. if i = 0 then m 0 else 0) else &0) /\
        ring_add R (ring_pow R YH 2) (ring_mul R (ring_mul R Du XH) YH) =
        ring_add R (ring_pow R XH 3)
          (ring_add R (ring_mul R (ring_mul R A4 (ring_pow R Du 4)) XH)
                      (ring_mul R A6 (ring_pow R Du 6))) /\
        v = poly_var integer_ring (1:num) /\
        Dv = ring_sub R (ring_1 R) v /\
        Dw = ring_sub R (ring_1 R) (ring_mul R u v) /\
        XHu = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
                  then XH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        XHv = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
                  then XH (\i. if i = 0 then m 1 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        XHw = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1
                  then XH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        YHu = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
                  then YH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        YHv = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
                  then YH (\i. if i = 0 then m 1 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        YHw = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1
                  then YH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        Nx = ring_sub R (ring_mul R XHv (ring_pow R Du 2))
                        (ring_mul R XHu (ring_pow R Dv 2)) /\
        Ny = ring_sub R (ring_mul R YHv (ring_pow R Du 3))
                        (ring_mul R YHu (ring_pow R Dv 3)) /\
        Sx = ring_add R
              (ring_mul R XHw
                 (ring_mul R (ring_pow R Du 2) (ring_pow R Dv 2)))
              (ring_add R
                (ring_mul R XHu
                   (ring_mul R (ring_pow R Dw 2) (ring_pow R Dv 2)))
                (ring_mul R XHv
                   (ring_mul R (ring_pow R Dw 2) (ring_pow R Du 2)))) /\
        Mx = ring_sub R (ring_mul R (ring_mul R YHu XHv) Dv)
                        (ring_mul R (ring_mul R YHv XHu) Du) /\
        ring_mul R (ring_mul R Sx Nx) Nx =
        ring_mul R (ring_pow R Dw 2)
          (ring_add R (ring_pow R Ny 2)
                      (ring_mul R (ring_mul R Ny Nx) (ring_mul R Du Dv))) /\
        ring_mul R (ring_mul R YHw Nx) (ring_mul R Du Dv) =
        ring_sub R
          (ring_neg R (ring_mul R (ring_mul R (ring_add R Ny
             (ring_mul R Nx (ring_mul R Du Dv))) XHw) Dw))
          (ring_mul R Mx (ring_pow R Dw 3)) /\
        Dt = ring_sub R (ring_1 R) v /\
        ring_mul R
          (\m. XH (\i. if i = 0 then m 1 else if i = 1 then m 0 else m i))
          (ring_pow R Du 2) =
        ring_mul R XH (ring_pow R Dt 2) /\
        ring_mul R
          (\m. YH (\i. if i = 0 then m 1 else if i = 1 then m 0 else m i))
          (ring_pow R Du 3) =
        ring_neg R
          (ring_mul R (ring_pow R Dt 3) (ring_add R (ring_mul R XH Du) YH)) /\
        q IN ideal_generated (padic_integer_ring p)
                    {padic_integer_map p (&p)} /\
        ~(q = ring_0(padic_integer_ring p)) /\
        (?e w. ring_unit (padic_integer_ring p) w /\
               q = ring_mul (padic_integer_ring p)
                     (ring_pow (padic_integer_ring p)
                       (padic_integer_map p (&p)) (p * e)) w)
        ==> flat_galois_module
             (padic_integer_ring p,c) (h o padic_integer_inclusion p)
             (subgroup_generated
               (ec_group
                 (c,ring_1 c,ring_0 c,ring_0 c,
                  (h o padic_integer_inclusion p)
                        (powser_extend (integer_ring,padic_integer_ring p)
                          (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)})
                          (ring_of_int (padic_integer_ring p))
                          (\i:num. q) a4q),
                  (h o padic_integer_inclusion p)
                        (powser_extend (integer_ring,padic_integer_ring p)
                          (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)})
                          (ring_of_int (padic_integer_ring p))
                          (\i:num. q) a6q)))
               (ec_tors
                 (c,ring_1 c,ring_0 c,ring_0 c,
                  (h o padic_integer_inclusion p)
                        (powser_extend (integer_ring,padic_integer_ring p)
                          (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)})
                          (ring_of_int (padic_integer_ring p))
                          (\i:num. q) a4q),
                  (h o padic_integer_inclusion p)
                        (powser_extend (integer_ring,padic_integer_ring p)
                          (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)})
                          (ring_of_int (padic_integer_ring p))
                          (\i:num. q) a6q)) p))
             (\g. ec_map g)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
    MP_TAC(last(CONJUNCTS th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num`
   (X_CHOOSE_THEN `wu:num->int->bool` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,c)
     ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
      padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `padic_number_field p` THEN CONJ_TAC THENL
     [MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD) THEN
      ASM_SIMP_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
      SIMP_TAC[field_extension]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `wu IN ring_carrier(padic_integer_ring p) /\
    padic_integer_map p (&p) IN ring_carrier(padic_integer_ring p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `integer_ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= (e:num)` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= (e:num) <=> ~(e = 0)`] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `proper_ideal (padic_integer_ring p)
       (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})`
    MP_TAC THENL
     [UNDISCH_TAC
       `maximal_ideal (padic_integer_ring p)
         (ideal_generated (padic_integer_ring p)
           {padic_integer_map p (&p)})` THEN
      SIMP_TAC[maximal_ideal];
      ALL_TAC] THEN
    REWRITE_TAC[PROPER_IDEAL_UNIT;
      SET_RULE `DISJOINT (s:A->bool) {x | P x} <=> !x. x IN s ==> ~P x`] THEN
    DISCH_THEN(MP_TAC o SPEC `wu:num->int->bool` o CONJUNCT2) THEN
    SUBGOAL_THEN `q:num->int->bool = wu` (SUBST_ALL_TAC o SYM) THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `q:num->int->bool`)) THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; RING_POW_0] THEN
      MATCH_MP_TAC RING_MUL_LID THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `wu:num->int->bool`] TATE_KUMMER_SETTING) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Vs:C->bool` (X_CHOOSE_THEN `O:C ring`
   (X_CHOOSE_THEN `J:C->bool` (X_CHOOSE_THEN `zeta:C`
   (X_CHOOSE_THEN `theta:C` (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
     (MAP_EVERY ASSUME_TAC o CONJUNCTS))))))) THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,O)
     ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
      padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`(h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p`;
      `padic_integer_ring p`; `c:C ring`; `Vs:C->bool`]
     RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN) THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `O:C ring`)) THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun f ->
    MP_TAC(ISPECL
     [`padic_integer_ring p`;
      `ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}`;
      `O:C ring`; `J:C->bool`;
      `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p`;
      f; `q:num->int->bool`] TATE_EVAL_ONE_IMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC])
   [`a4q:(num->num)->int`; `a6q:(num->num)->int`] THEN
  SUBGOAL_THEN
   `(h o padic_integer_inclusion p) (q:num->int->bool) =
    ring_pow O
     (ring_mul O
       (ring_pow O ((h:((num->int->bool)#(num->int->bool)->bool)->C o
                     padic_integer_inclusion p)
                    (padic_integer_map p (&p))) e) theta) p`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `q:num->int->bool`)) THEN
    SUBGOAL_THEN
     `((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) (padic_integer_map p (&p)) IN
      ring_carrier O`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW]) o
      check (fun th -> concl th =
       `ring_homomorphism(padic_integer_ring p,O)
         ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
          padic_integer_inclusion p)`)) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
      is_eq(concl th) &&
      rhs(concl th) =
        `((h:((num->int->bool)#(num->int->bool)->bool)->C) o
          padic_integer_inclusion p) wu`)) THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW_POW; RING_POW] THEN
    REWRITE_TAC[MULT_SYM];
    ALL_TAC] THEN
  MP_TAC(KFT_UNWIND_RULE ["Q"; "q0"; "EV1"; "EV2"; "P"]
    (SPEC_ALL TATE_KUMMER_FLAT_MODULE)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(FIRST_ASSUM(ACCEPT_TAC o SYM)) THEN REFL_TAC;
    BETA_TAC THEN DISCH_THEN ACCEPT_TAC]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ectatekummer_iface;;
type_invention_error := ellport_ectatekummer_tie;;
