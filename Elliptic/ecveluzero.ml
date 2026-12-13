(* ========================================================================= *)
(* Velu quotients and the zero component at a multiplicative prime q <> p.   *)
(*                                                                           *)
(*   E_0[l^e] has l^e points for every prime l, and lifting through          *)
(*   E_0 (EC_ZERO_COMPONENT_TORSION_CARD_EVERY, EC_ZERO_COMPONENT_LIFT,      *)
(*   EC_ZERO_COMPONENT_POWER_TORSION_CARD_EVERY)                             *)
(*   the rescaled Velu quotient by a subgroup of odd prime order p maps      *)
(*   E_0 into E'_0 (EC_VELU_ZERO_COMPONENT_IMAGE); its discriminant          *)
(*   stays multiplicative, and the image of a p-torsion point outside        *)
(*   <Q> is outside E'_0 when Q is in E_0 (EC_VELU_DISC_UNIT_                *)
(*   MULTIPLICATIVE, EC_VELU_TORSION_IMAGE_NOT_ZERO_COMPONENT)               *)
(*   phi(P) is in E'_0 iff some P - R (R in <Q>) is in E_0                   *)
(*   (EC_VELU_ZERO_COMPONENT_IFF, for q <> p)                                *)
(*   quotient data for Galois-stable cyclic subgroups of order p and         *)
(*   p^e (EC_QUOTIENT_DATUM_PRIME, EC_QUOTIENT_DATUM_PRIME_POWER)            *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecmultline.ml";;
needs "Elliptic/isogkernel.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecveluzero_iface = !the_interface;;
let ellport_ecveluzero_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The torsion of the zero component for every prime, and lifting.           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* At a multiplicative prime q, E_0[l] has l points for every prime l: l =   *)
(* q by EC_ZERO_COMPONENT_RESIDUE_TORSION_CARD; otherwise at most l          *)
(* (EC_ZERO_COMPONENT_TORSION_CARD_LE), and at least l for odd l             *)
(* (EC_ZERO_COMPONENT_TORSION_CARD_GE) and for l = 2 (O and the nonzero      *)
(* point of EC_TORSION_ZERO_COMPONENT_NONZERO).                              *)
(* ------------------------------------------------------------------------- *)

let EC_ZERO_COMPONENT_TORSION_CARD_EVERY = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q l v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\ prime l
        ==> FINITE {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) l /\
                        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} /\
            CARD {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) l /\
                      ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} = l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `l:num = q` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC EC_ZERO_COMPONENT_RESIDUE_TORSION_CARD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(l = 0) /\ ~(q divides l)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ; DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `l:num`; `v:A->bool`; `m:A->bool`]
    EC_ZERO_COMPONENT_TORSION_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `z = {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6) l /\
             ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ARITH_RULE `(c:num) <= l /\ l <= c ==> c = l`) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `l = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `2`; `v:A->bool`; `m:A->bool`]
      EC_TORSION_ZERO_COMPONENT_NONZERO) THEN
    ASM_REWRITE_TAC[PRIME_2] THEN
    DISCH_THEN(X_CHOOSE_THEN `R:(A#A)option` STRIP_ASSUME_TAC) THEN
    TRANS_TAC LE_TRANS `CARD {NONE:(A#A)option,R}` THEN CONJ_TAC THENL
     [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
      ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "z" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ec_zero_component; ec_tors; IN_ELIM_THM; ec_curve] THEN
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`] MRE_GROUP) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SPEC_TAC(`2`,`n:num`) THEN
      INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow; ec_add]];
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `l:num`; `v:A->bool`; `m:A->bool`]
      EC_ZERO_COMPONENT_TORSION_CARD_GE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* s - (u + w) = (s - u) - w in an abelian group.                            *)
(* ------------------------------------------------------------------------- *)

let LFT_ABELIAN_SUB_ADD = prove
 (`!G s u w:A.
        abelian_group G /\ s IN group_carrier G /\ u IN group_carrier G /\
        w IN group_carrier G
        ==> group_mul G s (group_inv G (group_mul G u w)) =
            group_mul G (group_mul G s (group_inv G u)) (group_inv G w)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GSYM GROUP_MUL_ASSOC; GROUP_INV] THEN
  AP_TERM_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
  ASM_SIMP_TAC[GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* A point S outside E_0 with 2 S in E_0 is antipodal: it is near the node,  *)
(* and if it were shallow, 2 S = S + S would be outside E_0                  *)
(* (MRD_SHALLOW_DOUBLE_NOTZ).                                                *)
(* ------------------------------------------------------------------------- *)

let LFT_TWO_ANTIPODAL = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 (w:A->real) S.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) S /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
         (group_pow
           (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                     ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
           S 2) /\
        ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) S
        ==> ?x y. S = SOME(x,y) /\
                  ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) (SOME(x,y)) /\
                  ring_sub k x x0 IN m /\
                  ring_div k (ring_pow k (ring_sub k x x0) 2)
                   (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2 (LABEL_TAC "m")
    STRIP_ASSUME_TAC)))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (S:(A#A)option)` THEN
  UNDISCH_TAC
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
     (group_pow
       (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                 ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
       (S:(A#A)option) 2)` THEN
  UNDISCH_TAC
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) S` THEN
  SPEC_TAC(`S:(A#A)option`,`S:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  CONJ_TAC THENL [REWRITE_TAC[ec_zero_component]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REPEAT DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_sub k x x0 IN (m:A->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x:A`; `y:A`] MRD_NODE) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[MRE_CURVE_CARRIER]; ALL_TAC] THEN
  ASM_CASES_TAC `x:A = x0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_POW_ZERO; ARITH_EQ; ring_div;
                 RING_MUL_LZERO; RING_INV] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k x x0 IN ring_carrier k /\
    ~(ring_sub k x x0 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
     (ring_pow k (ring_sub k x x0) 2) IN (m:A->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
      MRE_VAL_RULES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
      (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "divv")
        (LABEL_TAC "divm")))) THEN
    REMOVE_THEN "divm" (MP_TAC o SPECL
     [`ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`;
      `ring_pow k (ring_sub k x x0) 2:A`]) THEN
    REMOVE_THEN "divv" (MP_TAC o SPECL
     [`ring_pow k (ring_sub k x x0) 2:A`;
      `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`]) THEN
    SUBGOAL_THEN
     `ring_pow k (ring_sub k x x0) 2 IN ring_carrier k /\
      ~(ring_pow k (ring_sub k x x0) 2 = ring_0 (k:A ring))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(fun th -> DISCH_THEN SUBST1_TAC THEN MP_TAC th) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `x:A`; `y:A`] MRD_SHALLOW_DOUBLE_NOTZ) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6)`;
                 `SOME(x:A,y:A)`] GROUP_POW_2) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* PMF_LIFT for every odd prime l (q arbitrary): a point S with l S in E_0   *)
(* is congruent modulo E_0 to an l-torsion point. Otherwise every S - U, U   *)
(* in E[l], lies outside E_0 with l (S - U) = l S in E_0, so it has a level  *)
(* and a branch (PMF_NEAR_NODE), hence one of l - 1 classes; two points of   *)
(* E[l] in the same class differ by an element of E_0[l] (CTA_SAME_CLASS),   *)
(* and E[l] would have at most (l - 1) l < l^2 points (CTA_CARD_CLASSES,     *)
(* with l points in E_0[l] by EC_ZERO_COMPONENT_TORSION_CARD_EVERY).         *)
(* ------------------------------------------------------------------------- *)

let LFT_LIFT_ODD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q l v m S.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\ prime l /\ ~(l = 2) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) S /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
         (group_pow
           (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                     ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
           S l)
        ==> ?U. U IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) l /\
                ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                 (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                   S
                   (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) U))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(l = 0) /\ 3 <= l` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `l:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(l = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
    EC_CRITICAL_CENTRE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` MP_TAC)) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0:A,y0:A)`
    ASSUME_TAC THENL
     [STRIP_ASSUME_TAC th THEN
      ASM_REWRITE_TAC[ec_critical_centre; ec_centre_value];
      ALL_TAC]) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    EC_CRITICAL_CENTRE_TANGENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`] MRE_VAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` (CONJUNCTS_THEN2 (LABEL_TAC "mul")
    (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2 (LABEL_TAC "m")
      (K ALL_TAC))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abelian_group(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABELIAN_EC_GROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `l:num`; `v:A->bool`; `m:A->bool`]
    EC_ZERO_COMPONENT_TORSION_CARD_EVERY) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `l:num`] EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; GSYM ec_tors] THEN
  ABBREV_TAC
   `t = ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int (k:A ring) A6) l` THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `z = {R | R IN t /\
             ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(z:(A#A)option->bool) SUBSET t` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!U. U IN t
        ==> ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int (k:A ring) A6) U /\
            group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int (k:A ring) A6)) U l = NONE`
  (LABEL_TAC "tc") THENL
   [EXPAND_TAC "t" THEN SIMP_TAC[ec_tors; IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!P Q. ~(!U:(A#A)option. P U ==> ~Q U) ==> ?U. P U /\ Q U`) THEN
  DISCH_THEN(LABEL_TAC "no") THEN
  MP_TAC(BETA_RULE(ISPECL
   [`t:(A#A)option->bool`; `z:(A#A)option->bool`;
    `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6)`;
    `\(U:(A#A)option) (i:num).
       ?x y j. ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) S
                (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6) U) = SOME(x,y) /\
               ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6) (SOME(x,y)) /\
               ring_sub k x x0 IN m /\ ~(x = x0) /\
               ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                (ring_pow k (ring_sub k x x0) 2) IN m /\
               ring_div k (ring_sub k y y0) (ring_sub k x x0) IN v /\
               ring_sub k
                (ring_add k
                  (ring_pow k (ring_div k (ring_sub k y y0)
                                (ring_sub k x x0)) 2)
                  (ring_mul k (ring_of_int k A1)
                    (ring_div k (ring_sub k y y0) (ring_sub k x x0))))
                (ring_add k (ring_of_int k A2)
                            (ring_mul k (ring_of_num k 3) (x0:A))) IN m /\
               1 <= j /\ 2 * j < (l:num) /\
               &l * (w:A->real)(ring_sub k x x0) =
               &j * w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) /\
               (if ring_sub k (ring_div k (ring_sub k y y0) (ring_sub k x x0))
                     (a:A) IN m
                then j else l - j) = i + 1`;
    `l - 1`] CTA_CARD_CLASSES)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `U:(A#A)option` THEN DISCH_TAC THEN
      USE_THEN "tc" (MP_TAC o SPEC `U:(A#A)option`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                     `y0:A`; `w:A->real`; `l:num`;
                     `ec_add (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int (k:A ring) A6) S
                       (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) U)`]
        PMF_NEAR_NODE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC EC_CURVE_NEG THEN ASM_REWRITE_TAC[];
          MP_TAC(ISPECL
           [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,
                      ring_of_int (k:A ring) A6)`;
            `S:(A#A)option`; `U:(A#A)option`; `l:num`] PMF_POW_SUB_TORS) THEN
          ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
          ASM_REWRITE_TAC[];
          USE_THEN "no" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
        (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC))) THEN
      ABBREV_TAC
       `c = if ring_sub k (ring_div k (ring_sub k y y0) (ring_sub k x x0))
                 (a:A) IN m
            then j else (l:num) - j` THEN
      MP_TAC(ISPECL
       [`l:num`; `j:num`;
        `ring_sub k (ring_div k (ring_sub k y y0) (ring_sub k x x0))
           (a:A) IN m`; `c:num`] CTA_CLASS_NZ) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      EXISTS_TAC `c - 1` THEN CONJ_TAC THENL
       [UNDISCH_TAC `(c:num) < l` THEN UNDISCH_TAC `~(c = 0)` THEN ARITH_TAC;
        MAP_EVERY EXISTS_TAC [`x:A`; `y:A`; `j:num`] THEN
        ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(c = 0)` THEN ARITH_TAC];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`U1:(A#A)option`; `U2:(A#A)option`; `i:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      MP_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `y1:A` (X_CHOOSE_THEN `j1:num`
        STRIP_ASSUME_TAC)))
     (X_CHOOSE_THEN `x2:A` (X_CHOOSE_THEN `y2:A` (X_CHOOSE_THEN `j2:num`
        STRIP_ASSUME_TAC)))) THEN
    USE_THEN "tc" (MP_TAC o SPEC `U1:(A#A)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "tc" (MP_TAC o SPEC `U2:(A#A)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `j1:num = j2 /\
      (ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0)) a
       IN m <=>
       ring_sub k (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) (a:A)
       IN m)`
    MP_TAC THENL
     [MATCH_MP_TAC CTA_CLASS_ARITH THEN EXISTS_TAC `l:num` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)] THEN
    EXISTS_TAC
     `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) U1
       (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) U2)` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC CTA_EC_SUB_ADD THEN
      ASM_REWRITE_TAC[]] THEN
    EXPAND_TAC "z" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [EXPAND_TAC "t" THEN MATCH_MP_TAC MRB_TORS_SUB THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) U1
       (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) U2) =
      ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) (SOME(x2,y2))
       (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) (SOME(x1,y1)))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                  ring_of_int k A3,ring_of_int k A4,
                  ring_of_int (k:A ring) A6)`;
        `S:(A#A)option`; `U1:(A#A)option`; `U2:(A#A)option`]
       PMF_ABELIAN_SUB_SUB) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    MATCH_MP_TAC CTA_SAME_CLASS THEN
    MAP_EVERY EXISTS_TAC
     [`q:num`; `x0:A`; `y0:A`; `w:A->real`; `a:A`; `b:A`; `l:num`;
      `j2:num`] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[NOT_LE; EXP_2; LT_MULT_RCANCEL] THEN
    UNDISCH_TAC `~(l = 0)` THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The case l = 2 (any q): a point S with 2 S in E_0 is congruent modulo E_0 *)
(* to a 2-torsion point. If S is outside E_0 it is antipodal                 *)
(* (LFT_TWO_ANTIPODAL), and so is a point U of E[2] outside E_0 (there is    *)
(* one: E[2] has 4 points, E_0[2] has 2); then S - U = S + U is in E_0       *)
(* (EC_ZERO_COMPONENT_ADD_ANTIPODAL).                                        *)
(* ------------------------------------------------------------------------- *)

let LFT_LIFT_TWO = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m S.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) S /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
         (group_pow
           (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                     ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
           S 2)
        ==> ?U. U IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) 2 /\
                ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                 (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                   S
                   (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) U))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (S:(A#A)option)` THENL
   [EXISTS_TAC `NONE:(A#A)option` THEN
    ASM_REWRITE_TAC[ec_tors; IN_ELIM_THM; ec_curve; ec_neg; ec_add] THEN
    SPEC_TAC(`2`,`n:num`) THEN
    INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow; ec_add];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
    EC_CRITICAL_CENTRE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` MP_TAC)) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0:A,y0:A)`
    ASSUME_TAC THENL
     [STRIP_ASSUME_TAC th THEN
      ASM_REWRITE_TAC[ec_critical_centre; ec_centre_value];
      ALL_TAC]) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`] MRE_VAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `w:A->real`; `S:(A#A)option`] LFT_TWO_ANTIPODAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `y1:A`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (fun th -> lhs(concl th) = `S:(A#A)option`)) THEN
  SUBGOAL_THEN
   `?U. U IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int (k:A ring) A6) 2 /\
        ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) U`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[]
     `!P Q. ~(!R:(A#A)option. P R ==> Q R) ==> ?R. P R /\ ~Q R`) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `2`; `v:A->bool`; `m:A->bool`]
      EC_ZERO_COMPONENT_TORSION_CARD_EVERY) THEN
    ASM_REWRITE_TAC[PRIME_2] THEN
    SUBGOAL_THEN
     `{R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int (k:A ring) A6) 2 /\
           ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} =
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int (k:A ring) A6) 2`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `R:(A#A)option` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `2`] EC_TORSION_CARD) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ; GSYM ec_tors] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `?x2 y2. U = SOME(x2:A,y2:A)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (U:(A#A)option)` THEN
    SPEC_TAC(`U:(A#A)option`,`U:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_zero_component] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (fun th -> lhs(concl th) = `U:(A#A)option`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `w:A->real`; `x2:A`; `y2:A`] CTA_TWO_ANTIPODAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  EXISTS_TAC `SOME(x2:A,y2:A)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int (k:A ring) A6) (SOME(x2,y2)) =
    SOME(x2,y2)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)`;
                   `SOME(x2:A,y2:A)`; `SOME(x2:A,y2:A)`]
      GROUP_LINV_UNIQUE) THEN
    MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)`;
                   `SOME(x2:A,y2:A)`] GROUP_POW_2) THEN
    UNDISCH_TAC
     `SOME(x2:A,y2:A) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int (k:A ring) A6) 2` THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN ASM_REWRITE_TAC[IN] THEN
    MESON_TAC[];
    MATCH_MP_TAC EC_ZERO_COMPONENT_ADD_ANTIPODAL THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `x0:A`; `y0:A`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Every prime l (LFT_LIFT_TWO, LFT_LIFT_ODD).                               *)
(* ------------------------------------------------------------------------- *)

let LFT_LIFT_PRIME = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q l v m S.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\ prime l /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) S /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
         (group_pow
           (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                     ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
           S l)
        ==> ?U. U IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) l /\
                ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                 (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                   S
                   (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) U))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `l:num = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC LFT_LIFT_TWO THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LFT_LIFT_ODD THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* d | n gives E[d] SUBSET E[n]; and n (s - r) = n s - u when n r = u, in an *)
(* abelian group.                                                            *)
(* ------------------------------------------------------------------------- *)

let LFT_EC_TORS_DIVIDES = prove
 (`!f a1 a2 a3 a4 a6:A d n P.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        d divides n /\ P IN ec_tors(f,a1,a2,a3,a4,a6) d
        ==> P IN ec_tors(f,a1,a2,a3,a4,a6) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(P:(A#A)option) IN ec_tors(f,a1,a2,a3,a4,a6) d` THEN
  ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_POW_EQ_ID_DIVISOR THEN
  EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[]);;

let LFT_ABELIAN_POW_SUB = prove
 (`!G s r (u:A) n.
        abelian_group G /\ s IN group_carrier G /\ r IN group_carrier G /\
        group_pow G r n = u
        ==> group_pow G (group_mul G s (group_inv G r)) n =
            group_mul G (group_pow G s n) (group_inv G u)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))) THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_INV; GROUP_INV_POW]);;

(* ------------------------------------------------------------------------- *)
(* Lifting: at a multiplicative prime q, a point S with n S in E_0 (n >=     *)
(* 1) is congruent modulo E_0 to a point of E[n]. By induction on n: for n   *)
(* = l n' with l prime, LFT_LIFT_PRIME at n' S gives U1 in E[l] with n' S    *)
(* - U1 in E_0; U1 = n' R1 (EC_MUL_SURJECTIVE) with R1 in E[n], and n' (S    *)
(* - R1) = n' S - U1, so S - R1 - U2 is in E_0 for some U2 in E[n'].         *)
(* ------------------------------------------------------------------------- *)

let EC_ZERO_COMPONENT_LIFT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m n S.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\ ~(n = 0) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) S /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
         (group_pow
           (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                     ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
           S n)
        ==> ?U. U IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) n /\
                ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                 (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                   S
                   (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) U))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abelian_group(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABELIAN_EC_GROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P j. ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int (k:A ring) A6) P
          ==> ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int (k:A ring) A6)
               (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int (k:A ring) A6)) P j)`
  (LABEL_TAC "cpow") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int (k:A ring) A6)) P j IN
      group_carrier(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6))`
    MP_TAC THENL
     [MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
     (group_pow
       (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                 ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
       (S:(A#A)option) n)` THEN
  UNDISCH_TAC
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) S` THEN
  UNDISCH_TAC `~(n:num = 0)` THEN
  SPEC_TAC(`S:(A#A)option`,`S:(A#A)option`) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN REWRITE_TAC[IMP_IMP] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ind") THEN X_GEN_TAC `S:(A#A)option` THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `n:num = 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)`;
                   `S:(A#A)option`] GROUP_POW_1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    EXISTS_TAC `NONE:(A#A)option` THEN
    ASM_REWRITE_TAC[ec_tors; IN_ELIM_THM; ec_curve; ec_neg; ec_add] THEN
    MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)`;
                   `NONE:(A#A)option`] GROUP_POW_1) THEN
    ASM_REWRITE_TAC[IN; ec_curve];
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `n':num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(n':num = 0) /\ n' < l * n'` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `l:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(l * n':num = 0)` THEN
    REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `1 * n' < l * n' ==> n' < l * n'`) THEN
    ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN
    UNDISCH_TAC `2 <= l` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
     (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int (k:A ring) A6))
       (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int (k:A ring) A6))
         (S:(A#A)option) n') l)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)`;
                   `S:(A#A)option`; `n':num`; `l:num`] GROUP_POW_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `l:num`; `v:A->bool`; `m:A->bool`;
                 `group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int (k:A ring) A6))
                   (S:(A#A)option) n'`] LFT_LIFT_PRIME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "cpow" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `U1:(A#A)option` (CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o REWRITE_RULE[ec_tors; IN_ELIM_THM]) ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `n':num`; `U1:(A#A)option`]
    EC_MUL_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R1:(A#A)option` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6)
     (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) S
       (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) R1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EC_CURVE_NEG THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ind" (MP_TAC o SPEC `n':num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int (k:A ring) A6) S
     (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) R1)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)`;
                   `S:(A#A)option`; `R1:(A#A)option`; `U1:(A#A)option`;
                   `n':num`] LFT_ABELIAN_POW_SUB) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `U2:(A#A)option` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int (k:A ring) A6) R1 U2` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)`;
                   `ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6) (l * n')`;
                   `R1:(A#A)option`; `U2:(A#A)option`] IN_SUBGROUP_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC EC_TORS_SUBGROUP THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      SUBST1_TAC(SPECL [`l:num`; `n':num`] MULT_SYM) THEN
      MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int (k:A ring) A6)`;
                     `R1:(A#A)option`; `n':num`; `l:num`] GROUP_POW_MUL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[IN]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC LFT_EC_TORS_DIVIDES THEN EXISTS_TAC `n':num` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_LMUL THEN REWRITE_TAC[DIVIDES_REFL]];
    MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)`;
                   `S:(A#A)option`; `R1:(A#A)option`; `U2:(A#A)option`]
      LFT_ABELIAN_SUB_ADD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN] THEN
      UNDISCH_TAC
       `(U2:(A#A)option) IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int (k:A ring) A6) n'` THEN
      SIMP_TAC[ec_tors; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* At a multiplicative prime q, E_0[l^e] has l^e points for every prime l (l *)
(* = 2 and l = q included). Multiplication by l maps E_0[l^(e+1)] onto       *)
(* E_0[l^e] (EC_ZERO_COMPONENT_LIFT gives preimages in E_0) with kernel      *)
(* E_0[l], which has l points (EC_ZERO_COMPONENT_TORSION_CARD_EVERY).        *)
(* ------------------------------------------------------------------------- *)

let EC_ZERO_COMPONENT_POWER_TORSION_CARD_EVERY = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q l e v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\ prime l
        ==> FINITE {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) (l EXP e) /\
                        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} /\
            CARD {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) (l EXP e) /\
                      ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} =
            l EXP e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abelian_group(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABELIAN_EC_GROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int (k:A ring) A6)) NONE n = NONE`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow; ec_add]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ~(n = 0)
        ==> FINITE {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int (k:A ring) A6) n /\
                        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int (k:A ring) A6) n` THEN
    CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `n:num`] EC_TORSION_CARD) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO; GSYM ec_tors] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EXP_EQ_0] THEN
  SPEC_TAC(`e:num`,`e:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[EXP] THEN
    SUBGOAL_THEN
     `{R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int (k:A ring) A6) 1 /\
           ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} =
      {NONE}`
    SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[CARD_SING]] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; NOT_IN_EMPTY; ec_tors] THEN
    X_GEN_TAC `R:(A#A)option` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int (k:A ring) A6)`;
                     `R:(A#A)option`] GROUP_POW_1) THEN
      ASM_REWRITE_TAC[IN] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[ec_curve; ec_zero_component]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6)`;
    `ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6)`;
    `\R:(A#A)option.
       group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6)) R l`;
    `{R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int (k:A ring) A6) (l EXP SUC e) /\
          ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}`;
    `{R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int (k:A ring) A6) (l EXP e) /\
          ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}`;
    `{R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int (k:A ring) A6) l /\
          ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}`]
   PMF_HOM_CARD) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[EXP] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `l:num`; `v:A->bool`; `m:A->bool`]
      EC_ZERO_COMPONENT_TORSION_CARD_EVERY) THEN
    ASM_SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_POWERING THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORF_ZERO_TORS_SUBGROUP THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[EXP_EQ_0];
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `S:(A#A)option` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `R:(A#A)option`
        (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
      REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(R:(A#A)option) IN
        group_carrier(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int (k:A ring) A6))`
      ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN
         `group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int (k:A ring) A6)) R l IN
          group_carrier(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int (k:A ring) A6))`
        MP_TAC THENL
         [MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[IN]];
        ASM_SIMP_TAC[GSYM GROUP_POW_MUL; GSYM(CONJUNCT2 EXP)];
        MATCH_MP_TAC MRE_ZERO_COMPONENT_POW THEN EXISTS_TAC `q:num` THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                     `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                     `ring_of_int k A6:A`; `l:num`; `S:(A#A)option`]
        EC_MUL_SURJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `S0:(A#A)option` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `l:num`;
                     `S0:(A#A)option`] EC_ZERO_COMPONENT_LIFT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `U:(A#A)option` MP_TAC) THEN
      REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int (k:A ring) A6)`;
        `S0:(A#A)option`; `U:(A#A)option`; `l:num`] PMF_POW_SUB_TORS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      EXISTS_TAC
       `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6) S0
         (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) U)` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC EC_CURVE_NEG THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int (k:A ring) A6)
         (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int (k:A ring) A6) S0
          (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6) U))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC EC_CURVE_NEG THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[EXP] THEN
      MP_TAC(ISPECL
       [`ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int (k:A ring) A6)`;
        `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int (k:A ring) A6) S0
          (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6) U)`;
        `l:num`; `l EXP e`] GROUP_POW_MUL) THEN
      ASM_REWRITE_TAC[IN]];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; ec_tors] THEN
    X_GEN_TAC `R:(A#A)option` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6) R` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6)`;
      `R:(A#A)option`; `l:num`; `l EXP e`] GROUP_POW_MUL) THEN
    ASM_REWRITE_TAC[IN; GSYM(CONJUNCT2 EXP)] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC
     `group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int (k:A ring) A6)) R l = NONE` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Velu image of the zero component.                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The nodal computation: the summands of Velu x on a nodal cubic and        *)
(* the cyclotomic identity.                                                  *)
(* ------------------------------------------------------------------------- *)

let VZC_SUM_A = prove
 (`!r D X Xs id:A.
        D IN ring_carrier r /\ X IN ring_carrier r /\ Xs IN ring_carrier r /\
        id IN ring_carrier r /\ ring_mul r (ring_sub r X Xs) id = ring_1 r
        ==> ring_add r
             (ring_mul r
               (ring_add r (ring_mul r (ring_of_num r 6) (ring_pow r Xs 2))
                           (ring_mul r D Xs)) id)
             (ring_mul r
               (ring_add r (ring_mul r D (ring_pow r Xs 2))
                           (ring_mul r (ring_of_num r 4) (ring_pow r Xs 3)))
               (ring_pow r id 2)) =
            ring_sub r
             (ring_mul r
               (ring_mul r (ring_mul r X Xs)
                 (ring_add r (ring_mul r (ring_of_num r 2) X)
                   (ring_add r (ring_mul r (ring_of_num r 2) Xs) D)))
               (ring_pow r id 2))
             (ring_mul r (ring_of_num r 2) Xs)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let VZC_SUM_B = prove
 (`!r D z w ia ib:A.
        D IN ring_carrier r /\ z IN ring_carrier r /\ w IN ring_carrier r /\
        ia IN ring_carrier r /\ ib IN ring_carrier r /\
        ring_mul r (ring_sub r (ring_1 r) z) ia = ring_1 r /\
        ring_mul r (ring_sub r (ring_1 r) w) ib = ring_1 r
        ==> ring_sub r (ring_mul r D (ring_mul r z (ring_pow r ia 2)))
                       (ring_mul r D (ring_mul r w (ring_pow r ib 2))) =
            ring_mul r D
             (ring_mul r (ring_mul r (ring_sub r z w)
                                     (ring_sub r (ring_1 r) (ring_mul r z w)))
                         (ring_mul r (ring_pow r ia 2) (ring_pow r ib 2))) /\
            ring_mul r
             (ring_mul r (ring_mul r D (ring_mul r z (ring_pow r ia 2)))
                         (ring_mul r D (ring_mul r w (ring_pow r ib 2))))
             (ring_add r
               (ring_mul r (ring_of_num r 2)
                 (ring_mul r D (ring_mul r z (ring_pow r ia 2))))
               (ring_add r
                 (ring_mul r (ring_of_num r 2)
                   (ring_mul r D (ring_mul r w (ring_pow r ib 2)))) D)) =
            ring_mul r (ring_pow r D 3)
             (ring_mul r (ring_mul r z w)
               (ring_mul r (ring_pow r (ring_mul r (ring_pow r ia 2)
                                                   (ring_pow r ib 2)) 2)
                 (ring_add r (ring_pow r (ring_sub r z w) 2)
                   (ring_pow r (ring_sub r (ring_1 r) (ring_mul r z w)) 2))))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let VZC_SUM_C = prove
 (`!r D zz j e c id ie ic:A.
        D IN ring_carrier r /\ zz IN ring_carrier r /\ j IN ring_carrier r /\
        e IN ring_carrier r /\ c IN ring_carrier r /\
        id IN ring_carrier r /\ ie IN ring_carrier r /\ ic IN ring_carrier r /\
        ring_mul r (ring_mul r D (ring_mul r (ring_mul r e c) j)) id =
        ring_1 r /\
        ring_mul r e ie = ring_1 r /\ ring_mul r c ic = ring_1 r
        ==> ring_mul r
             (ring_mul r (ring_pow r D 3)
               (ring_mul r zz
                 (ring_mul r (ring_pow r j 2)
                   (ring_add r (ring_pow r e 2) (ring_pow r c 2)))))
             (ring_pow r id 2) =
            ring_add r (ring_mul r D (ring_mul r zz (ring_pow r ic 2)))
                       (ring_mul r D (ring_mul r zz (ring_pow r ie 2)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let VZC_SUM_D = prove
 (`!r z w w' ie ic':A.
        z IN ring_carrier r /\ w IN ring_carrier r /\ w' IN ring_carrier r /\
        ie IN ring_carrier r /\ ic' IN ring_carrier r /\
        ring_mul r w w' = ring_1 r /\
        ring_mul r (ring_sub r z w) ie = ring_1 r /\
        ring_mul r (ring_sub r (ring_1 r) (ring_mul r z w')) ic' = ring_1 r
        ==> ring_mul r (ring_mul r z w') (ring_pow r ic' 2) =
            ring_mul r (ring_mul r z w) (ring_pow r ie 2)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let VZC_SUMMAND = prove
 (`!f D z w w' X Xs:A.
        field f /\ D IN ring_carrier f /\ z IN ring_carrier f /\
        w IN ring_carrier f /\ w' IN ring_carrier f /\
        X IN ring_carrier f /\ Xs IN ring_carrier f /\
        ring_mul f w w' = ring_1 f /\
        ~(z = ring_1 f) /\ ~(w = ring_1 f) /\
        ~(ring_mul f z w = ring_1 f) /\ ~(ring_mul f z w' = ring_1 f) /\
        X = ring_mul f D
             (ring_div f z (ring_pow f (ring_sub f (ring_1 f) z) 2)) /\
        Xs = ring_mul f D
              (ring_div f w (ring_pow f (ring_sub f (ring_1 f) w) 2)) /\
        ~(X = Xs)
        ==> ring_add f
             (ring_div f
               (ring_add f (ring_mul f (ring_of_num f 6) (ring_pow f Xs 2))
                           (ring_mul f D Xs))
               (ring_sub f X Xs))
             (ring_div f
               (ring_add f (ring_mul f D (ring_pow f Xs 2))
                           (ring_mul f (ring_of_num f 4) (ring_pow f Xs 3)))
               (ring_pow f (ring_sub f X Xs) 2)) =
            ring_sub f
             (ring_add f
               (ring_mul f D
                 (ring_div f (ring_mul f z w)
                   (ring_pow f (ring_sub f (ring_1 f) (ring_mul f z w)) 2)))
               (ring_mul f D
                 (ring_div f (ring_mul f z w')
                   (ring_pow f (ring_sub f (ring_1 f) (ring_mul f z w')) 2))))
             (ring_mul f (ring_of_num f 2) Xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_sub f (ring_1 f) z = ring_0 f) /\
    ~(ring_sub f (ring_1 f) w = ring_0 f) /\
    ~(ring_sub f (ring_1 f) (ring_mul f z w) = ring_0 f) /\
    ~(ring_sub f (ring_1 f) (ring_mul f z w') = ring_0 f) /\
    ~(ring_sub f X Xs = ring_0 (f:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1; RING_MUL] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_div]) THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`f:A ring`; t; `2`] RING_INV_POW) THEN
    ANTS_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                         REWRITE_TAC[th]))
   [`ring_sub f (ring_1 f) (z:A)`; `ring_sub f (ring_1 f) (w:A)`;
    `ring_sub f (ring_1 f) (ring_mul f z (w:A))`;
    `ring_sub f (ring_1 f) (ring_mul f z (w':A))`;
    `ring_sub f X (Xs:A)`] THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`f:A ring`; t] FIELD_MUL_RINV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; t] RING_INV) THEN
    ANTS_TAC THENL [RING_CARRIER_TAC; ALL_TAC])
   [`ring_sub f (ring_1 f) (z:A)`; `ring_sub f (ring_1 f) (w:A)`;
    `ring_sub f (ring_1 f) (ring_mul f z (w:A))`;
    `ring_sub f (ring_1 f) (ring_mul f z (w':A))`;
    `ring_sub f X (Xs:A)`] THEN
  UNDISCH_TAC
   `X = ring_mul f D (ring_mul f z
         (ring_pow f (ring_inv f (ring_sub f (ring_1 f) z)) 2)):A` THEN
  UNDISCH_TAC
   `Xs = ring_mul f D (ring_mul f w
          (ring_pow f (ring_inv f (ring_sub f (ring_1 f) w)) 2)):A` THEN
  SPEC_TAC(`ring_inv f (ring_sub f X (Xs:A))`,`id:A`) THEN
  SPEC_TAC(`ring_inv f (ring_sub f (ring_1 f) (ring_mul f z (w':A)))`,
           `ic':A`) THEN
  SPEC_TAC(`ring_inv f (ring_sub f (ring_1 f) (ring_mul f z (w:A)))`,
           `ic:A`) THEN
  SPEC_TAC(`ring_inv f (ring_sub f (ring_1 f) (w:A))`,`ib:A`) THEN
  SPEC_TAC(`ring_inv f (ring_sub f (ring_1 f) (z:A))`,`ia:A`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `D:A`; `X:A`; `Xs:A`; `id:A`] VZC_SUM_A) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `X:A`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `Xs:A`)) THEN
  MP_TAC(ISPECL [`f:A ring`; `D:A`; `z:A`; `w:A`; `ia:A`; `ib:A`]
    VZC_SUM_B) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))
    SUBST1_TAC) THEN
  SUBGOAL_THEN `~(ring_sub f z w = ring_0 (f:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `ring_1 f:A` &&
      free_in `id:A` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_POW; RING_SUB;
                 RING_1; RING_MUL; RING_0] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_sub f z (w:A)`] FIELD_MUL_RINV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_sub f z (w:A)`] RING_INV) THEN
  ANTS_TAC THENL [RING_CARRIER_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `D:A`; `ring_mul f z (w:A)`;
                 `ring_mul f (ring_pow f ia 2) (ring_pow f ib 2):A`;
                 `ring_sub f z (w:A)`;
                 `ring_sub f (ring_1 f) (ring_mul f z (w:A))`;
                 `id:A`; `ring_inv f (ring_sub f z (w:A))`; `ic:A`]
    VZC_SUM_C) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && rhs(concl th) = `ring_1 f:A` &&
         free_in `id:A` (concl th)
      then ACCEPT_TAC th else NO_TAC);
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `z:A`; `w:A`; `w':A`;
                 `ring_inv f (ring_sub f z (w:A))`; `ic':A`] VZC_SUM_D) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REFL_TAC);;

let VZC_ORTH = prove
 (`!f (u:A) n m.
        field f /\ u IN ring_carrier f /\
        ring_pow f u (2 * n + 1) = ring_1 f /\
        (!k. 0 < k /\ k < 2 * n + 1 ==> ~(ring_pow f u k = ring_1 f)) /\
        0 < m /\ m < 2 * (2 * n + 1)
        ==> ring_sum f (0..2 * n) (\k. ring_pow f (ring_pow f u m) k) =
            if m = 2 * n + 1 then ring_of_num f (2 * n + 1) else ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[RING_POW_ONE] THEN
    SIMP_TAC[RING_SUM_CONST; FINITE_NUMSEG; RING_1; CARD_NUMSEG] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_OF_NUM] THEN
    AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NDV_GEOM THEN ASM_SIMP_TAC[RING_POW] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GSYM RING_POW_POW] THEN
    REWRITE_TAC[RING_POW_ONE];
    ALL_TAC] THEN
  ASM_CASES_TAC `m < 2 * n + 1` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `m = (2 * n + 1) + (m - (2 * n + 1))` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_ADD; RING_MUL_LID; RING_POW] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let VZC_CYC_TERM = prove
 (`!f (y:A) z n.
        field f /\ y IN ring_carrier f /\ z IN ring_carrier f /\
        ~(y = ring_1 f) /\
        ring_pow f y (2 * n + 1) = ring_pow f z (2 * n + 1)
        ==> ring_mul f
             (ring_pow f (ring_sub f (ring_1 f) (ring_pow f z (2 * n + 1))) 2)
             (ring_div f y (ring_pow f (ring_sub f (ring_1 f) y) 2)) =
            ring_sum f (0..2 * n)
             (\i. ring_sum f (0..2 * n)
                   (\j. ring_pow f y (i + j + 1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sum f (0..2 * n)
     (\i. ring_sum f (0..2 * n) (\j. ring_pow f y (i + j + 1))) =
    ring_mul f (ring_sum f (0..2 * n) (\i. ring_pow f y i))
     (ring_mul f (ring_sum f (0..2 * n) (\i. ring_pow f y i)) (y:A))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_SUM_RMUL; RING_SUM; RING_MUL; FINITE_NUMSEG;
             RING_POW] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_MUL; FINITE_NUMSEG; RING_POW] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1; RING_MUL_ASSOC; RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `y:A`; `2 * n`] RING_GEOM_SERIES) THEN
  ASM_REWRITE_TAC[ADD1] THEN
  SUBGOAL_THEN `ring_sum f (0..2 * n) (\i. ring_pow f (y:A) i) IN
                ring_carrier f` MP_TAC THENL
   [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SPEC_TAC(`ring_sum f (0..2 * n) (\i. ring_pow f (y:A) i)`,`g:A`) THEN
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ring_sub f (ring_1 f) y = ring_0 (f:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_sub f (ring_1 f) (y:A)`; `2`]
    RING_INV_POW) THEN
  ANTS_TAC THENL [RING_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_sub f (ring_1 f) (y:A)`]
    FIELD_MUL_RINV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_sub f (ring_1 f) (y:A)`] RING_INV) THEN
  ANTS_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  SPEC_TAC(`ring_inv f (ring_sub f (ring_1 f) (y:A))`,`v:A`) THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `ring_pow f (y:A) (2 * n + 1) = ring_pow f z (2 * n + 1)`)) THEN
  SUBGOAL_THEN `ring_pow f (z:A) (2 * n + 1) IN ring_carrier f` MP_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  SPEC_TAC(`ring_pow f (z:A) (2 * n + 1)`,`zn:A`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN RING_TAC);;

let VZC_CYCLO = prove
 (`!f (u:A) z n.
        field f /\ u IN ring_carrier f /\ z IN ring_carrier f /\
        ring_pow f u (2 * n + 1) = ring_1 f /\
        (!k. 0 < k /\ k < 2 * n + 1 ==> ~(ring_pow f u k = ring_1 f)) /\
        (!k. k <= 2 * n ==> ~(ring_mul f z (ring_pow f u k) = ring_1 f))
        ==> ring_mul f
             (ring_pow f (ring_sub f (ring_1 f) (ring_pow f z (2 * n + 1))) 2)
             (ring_sum f (0..2 * n)
               (\k. ring_div f (ring_mul f z (ring_pow f u k))
                     (ring_pow f
                       (ring_sub f (ring_1 f) (ring_mul f z (ring_pow f u k)))
                       2))) =
            ring_mul f (ring_pow f (ring_of_num f (2 * n + 1)) 2)
                       (ring_pow f z (2 * n + 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum f (0..2 * n)
     (\k. ring_sum f (0..2 * n)
       (\i. ring_sum f (0..2 * n)
         (\j. ring_mul f (ring_pow f z (i + j + 1))
                (ring_pow f (ring_pow f u (i + j + 1)) k)))):A` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN CONJ_TAC THENL
       [RING_CARRIER_TAC; ALL_TAC] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      RING_CARRIER_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_mul f z (ring_pow f u k):A`; `z:A`;
                   `n:num`] VZC_CYC_TERM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_MUL_POW] THEN
      SUBGOAL_THEN
       `ring_pow f (ring_pow f u k) (2 * n + 1) = ring_1 (f:A ring)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_POW_POW] THEN
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MULT_SYM] THEN
        ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
        ASM_SIMP_TAC[RING_MUL_RID; RING_POW]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_POW; RING_POW] THEN
    AP_TERM_TAC THEN ASM_SIMP_TAC[RING_POW_POW] THEN
    AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum f (0..2 * n)
     (\i. ring_sum f (0..2 * n)
       (\j. ring_sum f (0..2 * n)
         (\k. ring_mul f (ring_pow f z (i + j + 1))
                (ring_pow f (ring_pow f u (i + j + 1)) k)))):A` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[RING_SUM];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum f (0..2 * n)
     (\i. ring_sum f (0..2 * n)
       (\j. if j = 2 * n - i
            then ring_mul f (ring_pow f z (2 * n + 1))
                            (ring_of_num f (2 * n + 1))
            else ring_0 f)):A` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SUM_LMUL; RING_POW; FINITE_NUMSEG] THEN
    MP_TAC(ISPECL [`f:A ring`; `u:A`; `n:num`; `i + j + 1`] VZC_ORTH) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `i + j + 1 = 2 * n + 1 <=> j = 2 * n - i` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG] THEN
  SIMP_TAC[ARITH_RULE `0 <= 2 * n - i /\ 2 * n - i <= 2 * n`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_NUM] THEN
  ASM_SIMP_TAC[RING_SUM_CONST; FINITE_NUMSEG; CARD_NUMSEG; RING_MUL; RING_POW;
               RING_OF_NUM; SUB_0] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The singular point of the Velu quotient of a nodal cubic has              *)
(* x = x0 - 2 SX.                                                            *)
(* ------------------------------------------------------------------------- *)

let VZC_CRIT6 = prove
 (`!r a1 a2 a3 a4 a6 x y:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_add r (ring_mul r (ring_of_num r 2) y)
                   (ring_add r (ring_mul r a1 x) a3) = ring_0 r /\
        ring_mul r a1 y =
        ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r x 2))
                   (ring_add r (ring_mul r (ring_of_num r 2) (ring_mul r a2 x))
                               a4)
        ==> ring_add r (ring_mul r (ring_of_num r 6) (ring_pow r x 2))
             (ring_add r (ring_mul r (ec_b2(r,a1,a2,a3,a4,a6)) x)
                         (ec_b4(r,a1,a2,a3,a4,a6))) = ring_0 r`,
  REWRITE_TAC[ec_b2; ec_b4] THEN REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let VZC_SING2 = prove
 (`!f a1 a2 a3 a4 a6 x0 y0 x1 y1:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x0 IN ring_carrier f /\ y0 IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        ring_of_num f 2 = ring_0 f /\
        ring_add f (ring_mul f (ring_of_num f 2) y0)
                   (ring_add f (ring_mul f a1 x0) a3) = ring_0 f /\
        ring_add f (ring_mul f (ring_of_num f 2) y1)
                   (ring_add f (ring_mul f a1 x1) a3) = ring_0 f /\
        ~(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                     (ring_mul f (ring_of_num f 12) x0) = ring_0 f)
        ==> x1 = x0`,

  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_num f 4 = ring_0 f /\ ring_of_num f 12 = ring_0 (f:A ring)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `4 = 2 * 2 /\ 12 = 2 * 6`; RING_OF_NUM_MUL] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_OF_NUM; RING_0];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`ring_add f (ring_mul f (ring_of_num f 2) y0)
                (ring_add f (ring_mul f a1 x0) a3) = ring_0 (f:A ring)`;
    `ring_add f (ring_mul f (ring_of_num f 2) y1)
                (ring_add f (ring_mul f a1 x1) a3) = ring_0 (f:A ring)`;
    `~(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                  (ring_mul f (ring_of_num f 12) x0) =
       ring_0 (f:A ring))`] THEN
  REWRITE_TAC[ec_b2] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL;
               RING_ADD; RING_POW; RING_0] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(a1 = ring_0 (f:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(ring_pow f a1 2 = ring_0 (f:A ring))` THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul f a1 (ring_sub f x1 x0) = ring_0 (f:A ring)`
  MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ring_add f (ring_mul f a1 x0) a3 = ring_0 (f:A ring)`;
      `ring_add f (ring_mul f a1 x1) a3 = ring_0 (f:A ring)`] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REPEAT DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_SUB; RING_SUB_EQ_0]]);;

let VZC_SING3_ALG = prove
 (`!r a1 a2 a3 a4 a6 b6 TT SX SQ x0 x1:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ b6 IN ring_carrier r /\
        TT IN ring_carrier r /\ SX IN ring_carrier r /\ SQ IN ring_carrier r /\
        x0 IN ring_carrier r /\ x1 IN ring_carrier r /\
        ring_add r (ring_mul r (ring_of_num r 6) (ring_pow r x0 2))
         (ring_add r (ring_mul r (ec_b2(r,a1,a2,a3,a4,a6)) x0)
                     (ec_b4(r,a1,a2,a3,a4,a6))) = ring_0 r /\
        ring_add r (ring_mul r (ring_of_num r 6) (ring_pow r x1 2))
         (ring_add r
           (ring_mul r
             (ec_b2(r,a1,a2,a3,ring_sub r a4 (ring_mul r (ring_of_num r 5) TT),
                    b6)) x1)
           (ec_b4(r,a1,a2,a3,ring_sub r a4 (ring_mul r (ring_of_num r 5) TT),
                  b6))) = ring_0 r /\
        TT = ring_add r (ring_mul r (ring_of_num r 6) SQ)
             (ring_mul r (ring_add r (ec_b2(r,a1,a2,a3,a4,a6))
                                     (ring_mul r (ring_of_num r 12) x0)) SX)
        ==> ?w. w IN ring_carrier r /\
                ring_mul r (ec_b2(r,a1,a2,a3,a4,a6))
                 (ring_sub r x1
                   (ring_sub r x0 (ring_mul r (ring_of_num r 2) SX))) =
                ring_mul r (ring_of_num r 3) w`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `ring_add r
     (ring_mul r (ring_of_num r 2)
       (ring_sub r (ring_pow r x0 2) (ring_pow r x1 2)))
     (ring_add r (ring_mul r (ring_of_num r 20) SQ)
       (ring_mul r
         (ring_add r (ring_mul r (ring_of_num r 4) (ec_b2(r,a1,a2,a3,a4,a6)))
                     (ring_mul r (ring_of_num r 40) x0)) SX)):A` THEN
  CONJ_TAC THENL [REWRITE_TAC[ec_b2] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_b2; ec_b4]) THEN
  REWRITE_TAC[ec_b2; ec_b4] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `TT:A`)) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let VZC_SING3 = prove
 (`!f a1 a2 a3 a4 a6 b6 TT SX SQ x0 y0 x1 y1:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ b6 IN ring_carrier f /\
        TT IN ring_carrier f /\ SX IN ring_carrier f /\ SQ IN ring_carrier f /\
        x0 IN ring_carrier f /\ y0 IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        ring_of_num f 3 = ring_0 f /\
        ring_add f (ring_mul f (ring_of_num f 2) y0)
                   (ring_add f (ring_mul f a1 x0) a3) = ring_0 f /\
        ring_mul f a1 y0 =
        ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x0 2))
         (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x0)) a4) /\
        ring_add f (ring_mul f (ring_of_num f 2) y1)
                   (ring_add f (ring_mul f a1 x1) a3) = ring_0 f /\
        ring_mul f a1 y1 =
        ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
         (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x1))
                     (ring_sub f a4 (ring_mul f (ring_of_num f 5) TT))) /\
        TT = ring_add f (ring_mul f (ring_of_num f 6) SQ)
              (ring_mul f (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                                      (ring_mul f (ring_of_num f 12) x0))
                          SX) /\
        ~(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                     (ring_mul f (ring_of_num f 12) x0) = ring_0 f)
        ==> x1 = ring_sub f x0 (ring_mul f (ring_of_num f 2) SX)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] VZC_CRIT6) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ring_sub f a4 (ring_mul f (ring_of_num f 5) TT):A`;
                 `b6:A`; `x1:A`; `y1:A`] VZC_CRIT6) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE RING_CARRIER_TAC);
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `b6:A`; `TT:A`; `SX:A`; `SQ:A`; `x0:A`; `x1:A`]
    VZC_SING3_ALG) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO] THEN
  SUBGOAL_THEN `ring_of_num f 12 = ring_0 (f:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `12 = 3 * 4`; RING_OF_NUM_MUL] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_b2(f,a1,a2,a3,a4,a6) IN ring_carrier (f:A ring)`
  ASSUME_TAC THENL [REWRITE_TAC[ec_b2] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  UNDISCH_TAC
   `~(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                 (ring_mul f (ring_of_num f 12) x0) = ring_0 (f:A ring))` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_0] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub f x0 (ring_mul f (ring_of_num f 2) SX) IN ring_carrier (f:A ring)`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_SUB; RING_SUB_EQ_0]);;

let VZC_SING0_ALG = prove
 (`!r D D1 N:A.
        D IN ring_carrier r /\ D1 IN ring_carrier r /\ N IN ring_carrier r /\
        ring_mul r (ring_pow r N 4) (ring_pow r D 2) = ring_pow r D1 2 /\
        ring_mul r (ring_pow r N 6) (ring_neg r (ring_pow r D 3)) =
        ring_neg r (ring_pow r D1 3)
        ==> ring_mul r (ring_mul r (ring_pow r N 4) (ring_pow r D 2))
                       (ring_sub r D1 (ring_mul r (ring_pow r N 2) D)) =
            ring_0 r`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let VZC_SING0_ALG2 = prove
 (`!r b2 x0 x1 SX m:A.
        b2 IN ring_carrier r /\ x0 IN ring_carrier r /\ x1 IN ring_carrier r /\
        SX IN ring_carrier r /\ m IN ring_carrier r /\
        ring_add r b2 (ring_mul r (ring_of_num r 12) x1) =
        ring_mul r
         (ring_pow r
           (ring_add r (ring_mul r (ring_of_num r 2) m) (ring_1 r)) 2)
         (ring_add r b2 (ring_mul r (ring_of_num r 12) x0)) /\
        ring_mul r (ring_of_num r 12) SX =
        ring_mul r (ring_add r b2 (ring_mul r (ring_of_num r 12) x0))
         (ring_neg r (ring_mul r (ring_of_num r 2)
                       (ring_mul r m (ring_add r m (ring_1 r)))))
        ==> ring_mul r (ring_of_num r 12)
             (ring_sub r x1
               (ring_sub r x0 (ring_mul r (ring_of_num r 2) SX))) =
            ring_0 r`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let VZC_SING_INV = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ec_c4(f,a1,a2,a3,a4,a6) =
            ring_pow f (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                                   (ring_mul f (ring_of_num f 12) x0)) 2 /\
            ec_c6(f,a1,a2,a3,a4,a6) =
            ring_neg f
             (ring_pow f (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                                     (ring_mul f (ring_of_num f 12) x0)) 3)`,
  SMT_TAC[EC_SINGULAR_C4; NDV_SINGULAR_C6]);;

let VZC_SING0 = prove
 (`!f a1 a2 a3 a4 a6 a4' b6 x0 y0 x1 y1 SX:A n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        a4' IN ring_carrier f /\ b6 IN ring_carrier f /\
        SX IN ring_carrier f /\
        ~(ring_of_num f 2 = ring_0 f) /\ ~(ring_of_num f 3 = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_curve(f,a1,a2,a3,a4',b6) (SOME(x1,y1)) /\
        ~ec_points(f,a1,a2,a3,a4',b6) (SOME(x1,y1)) /\
        ~(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                     (ring_mul f (ring_of_num f 12) x0) = ring_0 f) /\
        ~(ring_of_num f (2 * n + 1) = ring_0 f) /\
        ec_c4(f,a1,a2,a3,a4',b6) =
        ring_mul f (ring_pow f (ring_of_num f (2 * n + 1)) 4)
                   (ec_c4(f,a1,a2,a3,a4,a6)) /\
        ec_c6(f,a1,a2,a3,a4',b6) =
        ring_mul f (ring_pow f (ring_of_num f (2 * n + 1)) 6)
                   (ec_c6(f,a1,a2,a3,a4,a6)) /\
        ring_mul f (ring_of_num f 12) SX =
        ring_mul f (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                               (ring_mul f (ring_of_num f 12) x0))
         (ring_neg f (ring_mul f (ring_of_num f 2)
                       (ring_mul f (ring_of_num f n)
                         (ring_add f (ring_of_num f n) (ring_1 f)))))
        ==> x1 = ring_sub f x0 (ring_mul f (ring_of_num f 2) SX)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f /\
    (x1:A) IN ring_carrier f /\ (y1:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0))`;
      `ec_curve(f,a1,a2,a3,a4',b6) (SOME(x1:A,y1))`] THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4':A`; `b6:A`;
                 `x1:A`; `y1:A`] VZC_SING_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] VZC_SING_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_b2(f,a1,a2,a3,a4',b6) = ec_b2(f,a1,a2,a3,a4,a6:A)`
  SUBST1_TAC THENL [REWRITE_TAC[ec_b2]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  UNDISCH_TAC
   `ec_c4(f,a1,a2,a3,a4',b6) =
    ring_mul f (ring_pow f (ring_of_num f (2 * n + 1)) 4)
     (ring_pow f (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                             (ring_mul f (ring_of_num f 12) x0)) 2):A` THEN
  UNDISCH_TAC
   `ec_c6(f,a1,a2,a3,a4',b6) =
    ring_mul f (ring_pow f (ring_of_num f (2 * n + 1)) 6)
     (ring_neg f
       (ring_pow f (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                               (ring_mul f (ring_of_num f 12) x0)) 3)):A` THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_b2(f,a1,a2,a3,a4,a6) IN ring_carrier (f:A ring)`
  ASSUME_TAC THENL [REWRITE_TAC[ec_b2] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`;
    `ring_add f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_mul f (ring_of_num f 12) x0)
     :A`;
    `ring_add f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_mul f (ring_of_num f 12) x1)
     :A`;
    `ring_of_num f (2 * n + 1):A`] VZC_SING0_ALG) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `D = ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                   (ring_mul f (ring_of_num f 12) (x0:A))` THEN
  ABBREV_TAC
   `D1 = ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                    (ring_mul f (ring_of_num f 12) (x1:A))` THEN
  SUBGOAL_THEN `(D:A) IN ring_carrier f /\ (D1:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["D"; "D1"] THEN CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_mul f (ring_pow f (ring_of_num f (2 * n + 1)) 4)
                 (ring_pow f D 2) = ring_0 (f:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_POW; RING_OF_NUM;
                 INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`;
    `ring_mul f (ring_pow f (ring_of_num f (2 * n + 1)) 4) (ring_pow f D 2)
     :A`;
    `ring_sub f D1 (ring_mul f (ring_pow f (ring_of_num f (2 * n + 1)) 2) D)
     :A`] FIELD_MUL_EQ_0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_CARRIER_TAC;
                  ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_mul f (ring_pow f (ring_of_num f (2 * n + 1)) 2) (D:A)
    IN ring_carrier f`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_b2(f,a1,a2,a3,a4,a6):A`; `x0:A`; `x1:A`;
                 `SX:A`; `ring_of_num f n:A`] VZC_SING0_ALG2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM] THEN
    REWRITE_TAC[GSYM RING_OF_NUM_1; GSYM RING_OF_NUM_MUL;
                GSYM RING_OF_NUM_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num f 12 = ring_0 (f:A ring))` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `12 = 2 * 2 * 3`; RING_OF_NUM_MUL] THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_OF_NUM; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub f x0 (ring_mul f (ring_of_num f 2) SX) IN ring_carrier (f:A ring)`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_OF_NUM; RING_SUB; RING_SUB_EQ_0]);;

let VZC_SING_EQS = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> x IN ring_carrier f /\ y IN ring_carrier f /\
            ring_add f (ring_mul f (ring_of_num f 2) y)
                       (ring_add f (ring_mul f a1 x) a3) = ring_0 f /\
            ring_mul f a1 y =
            ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
             (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x)) a4)`,
  REWRITE_TAC[ec_points] THEN
  REWRITE_TAC[TAUT `p /\ ~(p /\ ~q) <=> p /\ q`] THEN
  REWRITE_TAC[ec_curve] THEN MESON_TAC[]);;

let VZC_SING_X = prove
 (`!f a1 a2 a3 a4 a6 b6 TT SX SQ x0 y0 x1 y1:A n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ b6 IN ring_carrier f /\
        TT IN ring_carrier f /\ SX IN ring_carrier f /\ SQ IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_curve(f,a1,a2,a3,ring_sub f a4 (ring_mul f (ring_of_num f 5) TT),b6)
                (SOME(x1,y1)) /\
        ~ec_points(f,a1,a2,a3,ring_sub f a4 (ring_mul f (ring_of_num f 5) TT),
                   b6) (SOME(x1,y1)) /\
        ~(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                     (ring_mul f (ring_of_num f 12) x0) = ring_0 f) /\
        ~(ring_of_num f (2 * n + 1) = ring_0 f) /\
        ec_c4(f,a1,a2,a3,ring_sub f a4 (ring_mul f (ring_of_num f 5) TT),b6) =
        ring_mul f (ring_pow f (ring_of_num f (2 * n + 1)) 4)
                   (ec_c4(f,a1,a2,a3,a4,a6)) /\
        ec_c6(f,a1,a2,a3,ring_sub f a4 (ring_mul f (ring_of_num f 5) TT),b6) =
        ring_mul f (ring_pow f (ring_of_num f (2 * n + 1)) 6)
                   (ec_c6(f,a1,a2,a3,a4,a6)) /\
        TT = ring_add f (ring_mul f (ring_of_num f 6) SQ)
              (ring_mul f (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                                      (ring_mul f (ring_of_num f 12) x0))
                          SX) /\
        ring_mul f (ring_of_num f 12) SX =
        ring_mul f (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                               (ring_mul f (ring_of_num f 12) x0))
         (ring_neg f (ring_mul f (ring_of_num f 2)
                       (ring_mul f (ring_of_num f n)
                         (ring_add f (ring_of_num f n) (ring_1 f)))))
        ==> x1 = ring_sub f x0 (ring_mul f (ring_of_num f 2) SX)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] VZC_SING_EQS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ring_sub f a4 (ring_mul f (ring_of_num f 5) TT):A`; `b6:A`;
                 `x1:A`; `y1:A`] VZC_SING_EQS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_CASES_TAC `ring_of_num f 2 = ring_0 (f:A ring)` THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`; `x1:A`; `y1:A`] VZC_SING2) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_RZERO];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_of_num f 3 = ring_0 (f:A ring)` THENL
   [MATCH_MP_TAC VZC_SING3 THEN
    MAP_EVERY EXISTS_TAC [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `b6:A`;
                          `TT:A`; `SQ:A`; `y0:A`; `y1:A`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC VZC_SING0 THEN
  MAP_EVERY EXISTS_TAC
   [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `ring_sub f a4 (ring_mul f (ring_of_num f 5) TT):A`; `b6:A`;
    `y0:A`; `y1:A`; `n:num`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN RING_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Velu on a nodal cubic: the image of a smooth point not in <Q> is          *)
(* a smooth point of the quotient.                                           *)
(* ------------------------------------------------------------------------- *)

let VZC_SUM_HALVES = prove
 (`!f (g:num->A) n.
        (!k. g k IN ring_carrier f)
        ==> ring_sum f (0..2 * n) g =
            ring_add f (g 0)
             (ring_sum f (1..n) (\k. ring_add f (g k) (g((2 * n + 1) - k))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES] THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[RING_SUM_ADD; FINITE_NUMSEG] THEN
  REWRITE_TAC[MULT_2] THEN
  MP_TAC(ISPECL [`1`; `n:num`; `n:num`] NUMSEG_ADD_SPLIT) THEN
  REWRITE_TAC[ARITH_RULE `1 <= n + 1`] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_SUM_UNION; FINITE_NUMSEG; DISJOINT_NUMSEG;
               ARITH_RULE `n < n + 1`] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN
   `n + 1..n + n = IMAGE (\k. ((n + n) + 1) - k) (1..n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_NUMSEG] THEN
    X_GEN_TAC `x:num` THEN EQ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `((n + n) + 1) - x` THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF]);;

let VZC_ZU_NE = prove
 (`!f (u:A) z D n.
        field f /\ u IN ring_carrier f /\ z IN ring_carrier f /\
        D IN ring_carrier f /\
        ring_pow f u (2 * n + 1) = ring_1 f /\
        (!k. 0 < k /\ k < 2 * n + 1 ==> ~(ring_pow f u k = ring_1 f)) /\
        ~(z = ring_1 f) /\
        (!k. 1 <= k /\ k <= n
             ==> ~(ring_mul f D
                    (ring_div f z (ring_pow f (ring_sub f (ring_1 f) z) 2)) =
                   ring_mul f D
                    (ring_div f (ring_pow f u k)
                      (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k))
                                  2))))
        ==> !k. k <= 2 * n ==> ~(ring_mul f z (ring_pow f u k) = ring_1 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(k:num) = 0` THENL
   [ASM_SIMP_TAC[ring_pow; RING_MUL_RID]; ALL_TAC] THEN
  DISCH_TAC THEN ASM_CASES_TAC `(k:num) <= n` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL [VLA_ARITH_TAC; REWRITE_TAC[]] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC NDV_XI_SYM THEN
    ASM_SIMP_TAC[RING_POW] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[RING_MUL_SYM; RING_POW];
      FIRST_X_ASSUM MATCH_MP_TAC THEN VLA_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(2 * n + 1) - k`) THEN
  ANTS_TAC THENL [VLA_ARITH_TAC; REWRITE_TAC[]] THEN
  SUBGOAL_THEN `z = ring_pow f u ((2 * n + 1) - k):A` SUBST1_TAC THENL
   [ALL_TAC; REFL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f (ring_pow f u k) (ring_pow f u ((2 * n + 1) - k)) =
    ring_1 (f:A ring)`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN
    SUBGOAL_THEN `k + (2 * n + 1) - k = 2 * n + 1` SUBST1_TAC THENL
     [VLA_ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_mul f z (ring_pow f u k) = ring_1 (f:A ring)` THEN
  SUBGOAL_THEN `ring_pow f u k IN ring_carrier f /\
                ring_pow f u ((2 * n + 1) - k) IN ring_carrier (f:A ring)`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SPEC_TAC(`ring_pow f u ((2 * n + 1) - k):A`,`b:A`) THEN
  SPEC_TAC(`ring_pow f u k:A`,`a:A`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  REPEAT DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let VZC_UQ_NODE = prove
 (`!f a1 a2 a3 a4 a6 x0 y0 xs ys:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(xs,ys)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ec_velu_uq(f,a1,a2,a3,a4,a6) (xs,ys) =
            ring_add f
             (ring_mul f (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                                     (ring_mul f (ring_of_num f 12) x0))
                         (ring_pow f (ring_sub f xs x0) 2))
             (ring_mul f (ring_of_num f 4) (ring_pow f (ring_sub f xs x0) 3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(xs:A) IN ring_carrier f /\ (ys:A) IN ring_carrier f /\
    (x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ec_curve(f,a1,a2,a3,a4,a6) (SOME(xs:A,ys))`;
      `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0))`] THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `xs:A`; `ys:A`] NDV_TQ_WQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ec_velu_wq] THEN
  SUBGOAL_THEN
   `ec_velu_uq(f,a1,a2,a3,a4,a6) (xs,ys) IN ring_carrier f /\
    ec_velu_tq(f,a1,a2,a3,a4,a6) (xs,ys) IN ring_carrier f /\
    ec_b2(f,a1,a2,a3,a4,a6) IN ring_carrier (f:A ring)`
  MP_TAC THENL
   [REWRITE_TAC[ec_velu_uq; ec_velu_tq; ec_vgx; ec_vgy; ec_b2] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`ec_b2(f,a1,a2,a3,a4,a6):A`,`b2:A`) THEN
  SPEC_TAC(`ec_velu_tq(f,a1,a2,a3,a4,a6) (xs,ys):A`,`tq:A`) THEN
  SPEC_TAC(`ec_velu_uq(f,a1,a2,a3,a4,a6) (xs,ys):A`,`uq:A`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let VZC_SUB_RCANCEL = prove
 (`!r x y z:A.
        x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r
        ==> (ring_sub r x z = ring_sub r y z <=> x = y)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  DISCH_TAC THEN ONCE_REWRITE_TAC[GSYM RING_SUB_EQ_0] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC);;

let VZC_VELU_TERM = prove
 (`!f a1 a2 a3 a4 a6 x0 y0 xs ys x z w w':A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(xs,ys)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        x IN ring_carrier f /\ z IN ring_carrier f /\
        w IN ring_carrier f /\ w' IN ring_carrier f /\
        ring_mul f w w' = ring_1 f /\
        ~(z = ring_1 f) /\ ~(w = ring_1 f) /\
        ~(ring_mul f z w = ring_1 f) /\ ~(ring_mul f z w' = ring_1 f) /\
        ring_sub f x x0 =
        ring_mul f (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                               (ring_mul f (ring_of_num f 12) x0))
         (ring_div f z (ring_pow f (ring_sub f (ring_1 f) z) 2)) /\
        ring_sub f xs x0 =
        ring_mul f (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                               (ring_mul f (ring_of_num f 12) x0))
         (ring_div f w (ring_pow f (ring_sub f (ring_1 f) w) 2)) /\
        ~(x = xs)
        ==> ring_add f
             (ring_div f (ec_velu_tq(f,a1,a2,a3,a4,a6) (xs,ys))
                         (ring_sub f x xs))
             (ring_div f (ec_velu_uq(f,a1,a2,a3,a4,a6) (xs,ys))
                         (ring_pow f (ring_sub f x xs) 2)) =
            ring_sub f
             (ring_add f
               (ring_mul f (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                                       (ring_mul f (ring_of_num f 12) x0))
                 (ring_div f (ring_mul f z w)
                   (ring_pow f (ring_sub f (ring_1 f) (ring_mul f z w)) 2)))
               (ring_mul f (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                                       (ring_mul f (ring_of_num f 12) x0))
                 (ring_div f (ring_mul f z w')
                   (ring_pow f (ring_sub f (ring_1 f) (ring_mul f z w')) 2))))
             (ring_mul f (ring_of_num f 2) (ring_sub f xs x0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(xs:A) IN ring_carrier f /\ (ys:A) IN ring_carrier f /\
    (x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ec_curve(f,a1,a2,a3,a4,a6) (SOME(xs:A,ys))`;
      `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0))`] THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `xs:A`; `ys:A`] NDV_TQ_WQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `xs:A`; `ys:A`] VZC_UQ_NODE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_sub f x xs = ring_sub f (ring_sub f x x0) (ring_sub f xs (x0:A))`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x:A) IN ring_carrier f`; `(xs:A) IN ring_carrier f`;
      `(x0:A) IN ring_carrier f`] THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT DISCH_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC VZC_SUMMAND THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(REWRITE_TAC[ec_b2] THEN RING_CARRIER_TAC THEN NO_TAC) THEN
  ASM_SIMP_TAC[VZC_SUB_RCANCEL]);;

let VZC_POW_COORDS = prove
 (`!f a1 a2 a3 a4 a6 (Q:(A#A)option) n k.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        Q IN group_carrier (ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) Q = 2 * n + 1 /\
        0 < k /\ k < 2 * n + 1
        ==> ?xs ys. group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k = SOME(xs,ys) /\
                    ec_points(f,a1,a2,a3,a4,a6) (SOME(xs,ys))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `Q:(A#A)option`; `n:num`; `k:num`] NDV_POW_NONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (ec_group(f,a1,a2,a3,a4,a6)) (Q:(A#A)option) k IN
    group_carrier (ec_group(f,a1,a2,a3,a4,a6))`
  MP_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[EC_GROUP] THEN
  SPEC_TAC(`group_pow (ec_group(f,a1,a2,a3,a4,a6)) (Q:(A#A)option) k`,
           `p:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
              option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[IN] THEN MESON_TAC[]);;

let VZC_SUM_ALG = prove
 (`!f (g:num->A) (X:num->A) n.
        (!k. g k IN ring_carrier f) /\
        (!k. k IN 1..n ==> X k IN ring_carrier f)
        ==> ring_sum f (1..n)
             (\k. ring_sub f (ring_add f (g k) (g((2 * n + 1) - k)))
                             (ring_mul f (ring_of_num f 2) (X k))) =
            ring_sub f (ring_sub f (ring_sum f (0..2 * n) g) (g 0))
                       (ring_mul f (ring_of_num f 2) (ring_sum f (1..n) X))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_SUM_SUB; FINITE_NUMSEG; RING_ADD; RING_MUL;
               RING_OF_NUM] THEN
  ASM_SIMP_TAC[RING_SUM_LMUL; FINITE_NUMSEG; RING_OF_NUM] THEN
  MP_TAC(ISPECL [`f:A ring`; `g:num->A`; `n:num`] VZC_SUM_HALVES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_sum f (1..n) (\k. ring_add f (g k) (g((2 * n + 1) - k)))
    IN ring_carrier f /\
    ring_sum f (1..n) (X:num->A) IN ring_carrier f`
  MP_TAC THENL [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SPEC_TAC(`ring_sum f (1..n) (\k. ring_add f (g k) (g((2 * n + 1) - k)))
            :A`,`s1:A`) THEN
  SPEC_TAC(`ring_sum f (1..n) (X:num->A)`,`s2:A`) THEN
  SUBGOAL_THEN `(g:num->A) 0 IN ring_carrier f` MP_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`(g:num->A) 0`,`g0:A`) THEN
  REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN RING_TAC);;

let VZC_VELU_XS_NODAL = prove
 (`!f a1 a2 a3 a4 a6 x0 y0 (Q:(A#A)option) n u z x.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        Q IN group_carrier (ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) Q = 2 * n + 1 /\
        u IN ring_carrier f /\ ring_pow f u (2 * n + 1) = ring_1 f /\
        (!k. 0 < k /\ k < 2 * n + 1 ==> ~(ring_pow f u k = ring_1 f)) /\
        (!k. 1 <= k /\ k <= n
             ==> ring_sub f
                  (FST(ec_coords(group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k)))
                  x0 =
                 ring_mul f
                  (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                              (ring_mul f (ring_of_num f 12) x0))
                  (ring_div f (ring_pow f u k)
                    (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k))
                       2))) /\
        z IN ring_carrier f /\ x IN ring_carrier f /\ ~(z = ring_1 f) /\
        ring_sub f x x0 =
        ring_mul f
         (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                     (ring_mul f (ring_of_num f 12) x0))
         (ring_div f z (ring_pow f (ring_sub f (ring_1 f) z) 2)) /\
        (!k. 1 <= k /\ k <= n
             ==> ~(x = FST(ec_coords(group_pow (ec_group(f,a1,a2,a3,a4,a6))
                                                Q k))))
        ==> ring_sub f
             (ec_velu_xs(f,a1,a2,a3,a4,a6)
               (ec_summing_set(f,a1,a2,a3,a4,a6) Q n) x) x0 =
            ring_sub f
             (ring_sum f (0..2 * n)
               (\k. ring_mul f
                     (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                                 (ring_mul f (ring_of_num f 12) x0))
                     (ring_div f (ring_mul f z (ring_pow f u k))
                       (ring_pow f
                         (ring_sub f (ring_1 f)
                            (ring_mul f z (ring_pow f u k)))
                         2))))
             (ring_mul f (ring_of_num f 2)
               (ring_sum f (1..n)
                 (\k. ring_sub f
                       (FST(ec_coords(group_pow (ec_group(f,a1,a2,a3,a4,a6))
                                                Q k))) x0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "xne" o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `x:A`)) (concl th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "xk" o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `FST:A#A->A`)) (concl th) &&
    not(can (find_term ((=) `x:A`)) (concl th)))) THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `(ring_add f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_mul f (ring_of_num f 12) x0))
    IN ring_carrier (f:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[ec_b2] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= n
        ==> ?xs ys. (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k) =
              SOME(xs,ys) /\
                    ec_points(f,a1,a2,a3,a4,a6) (SOME(xs:A,ys)) /\
                    xs IN ring_carrier f /\ ys IN ring_carrier f /\
                    ring_sub f xs x0 =
                    ring_mul f
                      (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                         (ring_mul f (ring_of_num f 12) x0))
                     (ring_div f (ring_pow f u k)
                       (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k))
                                   2)) /\
                    ~(x = xs)`
  (LABEL_TAC "kq") THENL
   [X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `Q:(A#A)option`; `n:num`; `k:num`] VZC_POW_COORDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN VLA_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `xs:A` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `ys:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(xs:A) IN ring_carrier f /\ (ys:A) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ec_points(f,a1,a2,a3,a4,a6) (SOME(xs:A,ys))` THEN
      DISCH_THEN(MP_TAC o MATCH_MP EC_POINTS_IMP_CURVE) THEN
      SIMP_TAC[ec_curve];
      ALL_TAC] THEN
    USE_THEN "xk" (MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "xne" (MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ec_coords; FST] THEN REPEAT DISCH_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
           [`f:A ring`; `u:A`; `z:A`;
            `(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                (ring_mul f (ring_of_num f 12) x0)):A`; `n:num`]
           VZC_ZU_NE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    USE_THEN "kq" (MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `ring_sub f xs (x0:A)`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `ring_sub f x (x0:A)`)) THEN
    ASM_SIMP_TAC[VZC_SUB_RCANCEL];
    DISCH_THEN(LABEL_TAC "zu")] THEN
  REWRITE_TAC[ec_velu_xs] THEN ASM_SIMP_TAC[NDV_SUMMING_SUM] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`;
    `\k. ring_mul f
      (ring_add f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_mul f (ring_of_num f 12) x0))
          (ring_div f (ring_mul f z (ring_pow f u k))
            (ring_pow f (ring_sub f (ring_1 f) (ring_mul f z (ring_pow f u k)))
                        2)):A`;
    `\k. ring_sub f
      (FST(ec_coords((group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k)))) (x0:A)`;
    `n:num`] VZC_SUM_ALG)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [GEN_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
    REWRITE_TAC[IN_NUMSEG] THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    USE_THEN "kq" (MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[ec_coords] THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ring_pow; RING_MUL_RID] THEN
  ASM_SIMP_TAC[RING_MUL_RID] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `ring_sub f x (x0:A)`)) THEN
  SUBGOAL_THEN
   `ring_sum (f:A ring) (1..n)
     (\k. ring_add f
           (ring_div f
              (ec_velu_tq (f,a1,a2,a3,a4,a6)
                 (ec_coords (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k)))
                       (ring_sub f x
                          (FST(ec_coords
                                 (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q
                                    k)))))
           (ring_div f
              (ec_velu_uq (f,a1,a2,a3,a4,a6)
                 (ec_coords (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k)))
                       (ring_pow f
                          (ring_sub f x
                             (FST(ec_coords
                                    (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q
                                       k)))) 2))) =
    ring_sum f (1..n)
     (\k. ring_sub f
           (ring_add f
             (ring_mul f
                (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                   (ring_mul f (ring_of_num f 12) x0))
               (ring_div f (ring_mul f z (ring_pow f u k))
                 (ring_pow f
                   (ring_sub f (ring_1 f) (ring_mul f z (ring_pow f u k))) 2)))
             (ring_mul f
                (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                   (ring_mul f (ring_of_num f 12) x0))
               (ring_div f (ring_mul f z (ring_pow f u ((2 * n + 1) - k)))
                 (ring_pow f
                   (ring_sub f (ring_1 f)
                     (ring_mul f z (ring_pow f u ((2 * n + 1) - k)))) 2))))
           (ring_mul f (ring_of_num f 2)
             (ring_sub f
                (FST(ec_coords (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k)))
                x0)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "kq" (MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN
    UNDISCH_TAC `(group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k) =
      SOME(xs:A,ys)` THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ec_coords; FST] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`; `xs:A`; `ys:A`; `x:A`; `z:A`;
                   `ring_pow f u k:A`; `ring_pow f u ((2 * n + 1) - k):A`]
      VZC_VELU_TERM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; EC_POINTS_IMP_CURVE] THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN
        SUBGOAL_THEN `k + (2 * n + 1) - k = 2 * n + 1` SUBST1_TAC THENL
         [VLA_ARITH_TAC; ASM_REWRITE_TAC[]];
        FIRST_ASSUM MATCH_MP_TAC THEN VLA_ARITH_TAC;
        USE_THEN "zu" MATCH_MP_TAC THEN VLA_ARITH_TAC;
        USE_THEN "zu" MATCH_MP_TAC THEN VLA_ARITH_TAC];
      DISCH_THEN SUBST1_TAC THEN REFL_TAC];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_sum f (0..2 * n)
     (\k. ring_mul f
        (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
           (ring_mul f (ring_of_num f 12) x0))
           (ring_div f (ring_mul f z (ring_pow f u k))
             (ring_pow f
                (ring_sub f (ring_1 f) (ring_mul f z (ring_pow f u k)))
                         2))) IN ring_carrier f /\
    ring_sum f (1..n)
      (\k. ring_sub f
         (FST(ec_coords (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k))) (x0:A))
    IN ring_carrier f`
  MP_TAC THENL [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SPEC_TAC(`ring_sum f (0..2 * n)
     (\k. ring_mul f
        (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
           (ring_mul f (ring_of_num f 12) x0))
           (ring_div f (ring_mul f z (ring_pow f u k))
             (ring_pow f
                (ring_sub f (ring_1 f) (ring_mul f z (ring_pow f u k)))
                         2))):A`,`s1:A`) THEN
  SPEC_TAC(`ring_sum f (1..n)
             (\k. ring_sub f
                (FST(ec_coords (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k)))
                (x0:A))`,
           `s2:A`) THEN
  UNDISCH_TAC `(x:A) IN ring_carrier f` THEN
  UNDISCH_TAC `(x0:A) IN ring_carrier f` THEN
  REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN RING_TAC);;

let VZC_NODE_X = prove
 (`!f a1 a2 a3 a4 a6 x0 y0 x y:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_points(f,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> ~(x = x0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] VZC_SING_EQS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `x:A`; `y:A`] ZCC_NODE_FIELD) THEN
  ASM_SIMP_TAC[EC_POINTS_IMP_CURVE] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_add f (ring_mul f (ring_of_num f 2) y0)
                 (ring_add f (ring_mul f a1 x0) a3) = ring_0 (f:A ring)` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    RING_TAC;
    UNDISCH_TAC
     `ring_mul f a1 y0 =
      ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x0 2))
       (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x0))
                   (a4:A))` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    RING_TAC;
    UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0))` THEN
    REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && not(free_in `a6:A` (concl th))))) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    RING_TAC]);;

let VZC_TT_SUM = prove
 (`!f a1 a2 a3 a4 a6 x0 y0 (Q:(A#A)option) n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        Q IN group_carrier (ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) Q = 2 * n + 1
        ==> ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
             (ec_velu_tq(f,a1,a2,a3,a4,a6)) =
            ring_add f
             (ring_mul f (ring_of_num f 6)
               (ring_sum f (1..n)
                 (\k. ring_pow f
                       (ring_sub f
                         (FST(ec_coords(group_pow
                                (ec_group(f,a1,a2,a3,a4,a6)) Q k))) x0) 2)))
             (ring_mul f
               (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                           (ring_mul f (ring_of_num f 12) x0))
               (ring_sum f (1..n)
                 (\k. ring_sub f
                       (FST(ec_coords(group_pow
                              (ec_group(f,a1,a2,a3,a4,a6)) Q k))) x0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k IN 1..n
        ==> ?xs ys. (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k) =
              SOME(xs:A,ys) /\
                    ec_curve(f,a1,a2,a3,a4,a6) (SOME(xs,ys)) /\
                    xs IN ring_carrier f /\ ys IN ring_carrier f`
  (LABEL_TAC "kq") THENL
   [REWRITE_TAC[IN_NUMSEG] THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `Q:(A#A)option`; `n:num`; `k:num`] VZC_POW_COORDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN VLA_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `xs:A` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `ys:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP EC_POINTS_IMP_CURVE) THEN
    ASM_SIMP_TAC[] THEN SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `(ring_add f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_mul f (ring_of_num f 12) x0))
    IN ring_carrier (f:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[ec_b2] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NDV_SUMMING_SUM] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum f (1..n)
     (\k. ring_add f
           (ring_mul f (ring_of_num f 6)
             (ring_pow f
                (ring_sub f
                   (FST(ec_coords
                          (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k))) x0)
                2))
           (ring_mul f
              (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                 (ring_mul f (ring_of_num f 12) x0))
              (ring_sub f
                 (FST(ec_coords (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k)))
                 (x0:A))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "kq" (MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    UNDISCH_TAC `(group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k) =
      SOME(xs:A,ys)` THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ec_coords; FST] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`; `xs:A`; `ys:A`] NDV_TQ_WQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k IN 1..n
   ==> FST(ec_coords (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k)) IN
         ring_carrier (f:A ring)`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "kq" (MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ec_coords];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (fun th ->
      is_forall(concl th) &&
        not(is_exists(rand(snd(strip_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THEN RING_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THEN MATCH_MP_TAC RING_SUM_LMUL THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; RING_OF_NUM] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (fun th ->
    is_forall(concl th) &&
      not(is_exists(rand(snd(strip_forall(concl th))))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN RING_CARRIER_TAC);;

let VZC_SX12 = prove
 (`!f a1 a2 a3 a4 a6 x0 (Q:(A#A)option) n u.
        field f /\ x0 IN ring_carrier f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        u IN ring_carrier f /\ ring_pow f u (2 * n + 1) = ring_1 f /\
        (!k. 0 < k /\ k < 2 * n + 1 ==> ~(ring_pow f u k = ring_1 f)) /\
        (!k. 1 <= k /\ k <= n
             ==> ring_sub f
                  (FST(ec_coords(group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k)))
                  x0 =
                 ring_mul f
                  (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                              (ring_mul f (ring_of_num f 12) x0))
                  (ring_div f (ring_pow f u k)
                    (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k)) 2)))
        ==> ring_mul f (ring_of_num f 12)
             (ring_sum f (1..n)
               (\k. ring_sub f
                     (FST(ec_coords(group_pow (ec_group(f,a1,a2,a3,a4,a6))
                                              Q k))) x0)) =
            ring_mul f
             (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                         (ring_mul f (ring_of_num f 12) x0))
             (ring_neg f (ring_mul f (ring_of_num f 2)
                           (ring_mul f (ring_of_num f n)
                             (ring_add f (ring_of_num f n) (ring_1 f)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
    `(ring_add f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_mul f (ring_of_num f 12) x0))
    IN ring_carrier (f:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[ec_b2] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul f (ring_of_num f 12)
     (ring_sum f (1..n)
       (\k. ring_mul f
          (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
             (ring_mul f (ring_of_num f 12) x0))
             (ring_pow f
               (ring_div f (ring_pow f u k)
                 (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k)) 2))
               1))):A` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    REWRITE_TAC[IN_NUMSEG] THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_div f (ring_pow f u k)
        (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k)) 2) IN
      ring_carrier (f:A ring)`
    ASSUME_TAC THENL [RING_CARRIER_TAC; ASM_SIMP_TAC[RING_POW_1]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LMUL o rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    RING_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `u:A`; `n:num`] NDV_S1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sum f (1..n)
     (\k. ring_pow f
           (ring_div f (ring_pow f u k)
             (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k)) 2)) 1)
    IN ring_carrier (f:A ring)`
  MP_TAC THENL [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  UNDISCH_TAC
   `ring_mul f (ring_of_num f 12)
     (ring_sum f (1..n)
       (\k. ring_pow f
             (ring_div f (ring_pow f u k)
               (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k)) 2)) 1)) =
    ring_neg f
     (ring_mul f (ring_of_num f 2)
       (ring_mul f (ring_of_num f n) (ring_add f (ring_of_num f n)
                                                 (ring_1 (f:A ring)))))` THEN
  SPEC_TAC(`ring_sum f (1..n)
     (\k. ring_pow f
           (ring_div f (ring_pow f u k)
             (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k)) 2)) 1):A`,
           `s:A`) THEN
  UNDISCH_TAC
    `(ring_add f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_mul f (ring_of_num f 12) x0))
    IN ring_carrier (f:A ring)` THEN
  SPEC_TAC(`(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
               (ring_mul f (ring_of_num f 12) x0)):A`,`d:A`) THEN
  REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC);;

let VZC_NODAL_IMAGE = prove
 (`!f a1 a2 a3 a4 a6 x0 y0 al be (Q:(A#A)option) n x y Y1.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        al IN ring_carrier f /\ be IN ring_carrier f /\ ~(al = be) /\
        ring_add f al be = ring_neg f a1 /\
        ring_mul f al be =
        ring_neg f (ring_add f a2 (ring_mul f (ring_of_num f 3) x0)) /\
        Q IN group_carrier (ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) Q = 2 * n + 1 /\
        ec_points(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        (!s. s IN ec_summing_set(f,a1,a2,a3,a4,a6) Q n ==> ~(x = FST s)) /\
        ec_curve
         (ec_velu_quotient(f,a1,a2,a3,a4,a6)
           (ec_summing_set(f,a1,a2,a3,a4,a6) Q n))
         (SOME(ec_velu_xs(f,a1,a2,a3,a4,a6)
                 (ec_summing_set(f,a1,a2,a3,a4,a6) Q n) x,Y1))
        ==> ec_points
             (ec_velu_quotient(f,a1,a2,a3,a4,a6)
               (ec_summing_set(f,a1,a2,a3,a4,a6) Q n))
             (SOME(ec_velu_xs(f,a1,a2,a3,a4,a6)
                     (ec_summing_set(f,a1,a2,a3,a4,a6) Q n) x,Y1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f /\
    (x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0))` THEN
    UNDISCH_TAC `ec_points(f,a1,a2,a3,a4,a6) (SOME(x:A,y))` THEN
    DISCH_THEN(MP_TAC o MATCH_MP EC_POINTS_IMP_CURVE) THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `(ring_add f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_mul f (ring_of_num f 12) x0))
    IN ring_carrier (f:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[ec_b2] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
    `~((ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
          (ring_mul f (ring_of_num f 12) x0)) =
         ring_0 (f:A ring))` ASSUME_TAC THENL
   [SUBGOAL_THEN
      `((ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
           (ring_mul f (ring_of_num f 12) x0)):A) =
      ring_pow f (ring_sub f al be) 2` SUBST1_TAC THENL
     [REWRITE_TAC[ec_b2] THEN
      MAP_EVERY UNDISCH_TAC
       [`ring_add f al be = ring_neg f (a1:A)`;
        `ring_mul f al be =
         ring_neg f
           (ring_add f a2 (ring_mul f (ring_of_num f 3) (x0:A)))`] THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      REPEAT DISCH_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC;
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_SUB; RING_SUB_EQ_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `al:A`; `be:A`; `Q:(A#A)option`; `n:num`]
    NDV_NODE_PHI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "xk"))))) THEN
  MP_TAC(ISPECL [`f:A ring`; `u:A`; `2 * n + 1`] NDV_ORDER_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ADD_EQ_0; ARITH_EQ]; DISCH_TAC] THEN
  (* the split coordinate of P *)
  SUBGOAL_THEN
   `(ring_div f
       (ring_sub f (ring_sub f y y0) (ring_mul f al (ring_sub f x x0)))
       (ring_sub f (ring_sub f y y0) (ring_mul f be (ring_sub f x x0)))) IN
     ring_carrier (f:A ring)`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `al:A`; `be:A`; `x:A`;
                 `y:A`] NDV_POINT_X) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `z =
    (ring_div f
       (ring_sub f (ring_sub f y y0) (ring_mul f al (ring_sub f x x0)))
       (ring_sub f (ring_sub f y y0)
          (ring_mul f be (ring_sub f x x0)))):A` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(z = ring_1 (f:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
      `~((ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
            (ring_mul f (ring_of_num f 12) x0)) =
           ring_0 (f:A ring))` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `ring_sub f x (x0:A)`)) (lhs(concl th)))) THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_1; RING_POW_ZERO; ARITH_EQ;
                 RING_MUL_RZERO; RING_SUB; RING_MUL_RID] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
           [`f:A ring`; `ring_sub f x (x0:A)`;
            `(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                (ring_mul f (ring_of_num f 12) x0)):A`; `z:A`]
    NDV_X_XI) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `~(z = ring_0 (f:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`; `x:A`; `y:A`] VZC_NODE_X) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `ring_sub f x (x0:A)`)) THEN
    SUBGOAL_THEN
     `ring_div f (ring_0 f)
        (ring_pow f (ring_sub f (ring_1 f) (ring_0 f)) 2) = ring_0 (f:A ring)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_div] THEN MATCH_MP_TAC RING_MUL_LZERO THEN
      RING_CARRIER_TAC;
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_EQ_0]];
    ALL_TAC] THEN
  (* x differs from the x-coordinates of the multiples *)
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= n
   ==> ~((x:A) =
           FST(ec_coords
                 (group_pow (ec_group(f,a1,a2,a3,a4,a6)) (Q:(A#A)option) k)))`
  (LABEL_TAC "xne") THENL
   [X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[ec_summing_set; IN_IMAGE; IN_NUMSEG] THEN
    EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `Q:(A#A)option`; `n:num`; `u:A`; `z:A`;
                 `x:A`] VZC_VELU_XS_NODAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
           [`f:A ring`; `u:A`; `z:A`;
            `(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                (ring_mul f (ring_of_num f 12) x0)):A`; `n:num`]
           VZC_ZU_NE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `Q:(A#A)option`; `n:num`; `k:num`] VZC_POW_COORDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN VLA_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `xs:A` (X_CHOOSE_THEN `ys:A`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(xs:A) IN ring_carrier f` ASSUME_TAC THENL
     [UNDISCH_TAC `ec_points(f,a1,a2,a3,a4,a6) (SOME(xs:A,ys))` THEN
      DISCH_THEN(MP_TAC o MATCH_MP EC_POINTS_IMP_CURVE) THEN
      SIMP_TAC[ec_curve];
      ALL_TAC] THEN
    USE_THEN "xk" (MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "xne" (MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(group_pow (ec_group(f,a1,a2,a3,a4,a6)) (Q:(A#A)option) k) =
      SOME(xs:A,ys)` THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ec_coords; FST] THEN
    DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `ring_sub f x (x0:A)`)) THEN
    ASM_SIMP_TAC[VZC_SUB_RCANCEL];
    DISCH_TAC] THEN
  ASM_CASES_TAC
   `ec_points
     (ec_velu_quotient(f,a1,a2,a3,a4,a6)
        (ec_summing_set(f,a1,a2,a3,a4,a6) Q n))
     (SOME((ec_velu_xs(f,a1,a2,a3,a4,a6) (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
              x),Y1:A))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `Q:(A#A)option`; `n:num`] EC_VELU_NODAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC EC_SINGULAR_DISC THEN
      MAP_EVERY EXISTS_TAC [`x0:A`; `y0:A`] THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x0:A`; `y0:A`] EC_SINGULAR_C4) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `Q:(A#A)option`; `n:num`] VZC_TT_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `Q:(A#A)option`; `n:num`; `u:A`] VZC_SX12) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_velu_quotient]) THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `ring_sub f
      (ring_sub f a6
         (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6))
            (ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
               (ec_velu_tq(f,a1,a2,a3,a4,a6)))))
       (ring_mul f (ring_of_num f 7)
          (ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
             (ec_velu_wq(f,a1,a2,a3,a4,a6)))):A`;
    `(ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
        (ec_velu_tq(f,a1,a2,a3,a4,a6))):A`;
    `(ring_sum f (1..n)
        (\k. ring_sub f
           (FST(ec_coords
                  (group_pow (ec_group(f,a1,a2,a3,a4,a6)) (Q:(A#A)option) k)))
           x0)):A`;
    `(ring_sum f (1..n)
        (\k. ring_pow f
           (ring_sub f
              (FST(ec_coords
                     (group_pow (ec_group(f,a1,a2,a3,a4,a6)) (Q:(A#A)option)
                        k))) x0) 2)):A`; `x0:A`; `y0:A`;
    `(ec_velu_xs(f,a1,a2,a3,a4,a6) (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
        x):A`; `Y1:A`; `n:num`]
   VZC_SING_X) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(REWRITE_TAC[RING_SUM] THEN NO_TAC) THEN
    REWRITE_TAC[ec_b2] THEN RING_CARRIER_TAC THEN REWRITE_TAC[RING_SUM];
    DISCH_TAC] THEN
  SUBGOAL_THEN `ring_mul f
    (ring_add f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_mul f (ring_of_num f 12) x0))
    (ring_sum f (0..2 * n)
       (\k. ring_div f (ring_mul f z (ring_pow f u k))
          (ring_pow f (ring_sub f (ring_1 f) (ring_mul f z (ring_pow f u k)))
             2))) =
    ring_0 (f:A ring)` MP_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`f:A ring`;
      `\k. ring_div f (ring_mul f z (ring_pow f u k))
             (ring_pow f
                (ring_sub f (ring_1 f) (ring_mul f z (ring_pow f u k)))
                         2):A`;
      `(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
          (ring_mul f (ring_of_num f 12) x0)):A`;
      `0..2 * n`] RING_SUM_LMUL)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; X_GEN_TAC `k:num` THEN DISCH_TAC THEN
        RING_CARRIER_TAC];
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`ring_sub f
        (ec_velu_xs(f,a1,a2,a3,a4,a6) (ec_summing_set(f,a1,a2,a3,a4,a6) Q n) x)
        x0 =
       ring_sub f
         (ring_sum f (0..2 * n)
            (\k. ring_mul f
               (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                  (ring_mul f (ring_of_num f 12) x0))
               (ring_div f (ring_mul f z (ring_pow f u k))
                  (ring_pow f
                     (ring_sub f (ring_1 f) (ring_mul f z (ring_pow f u k)))
                     2))))
         (ring_mul f (ring_of_num f 2)
            (ring_sum f (1..n)
               (\k. ring_sub f
                  (FST(ec_coords
                         (group_pow (ec_group(f,a1,a2,a3,a4,a6))
                            (Q:(A#A)option) k))) x0))):A`;
      `(ec_velu_xs(f,a1,a2,a3,a4,a6) (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
          x) =
        ring_sub f x0
          (ring_mul f (ring_of_num f 2)
             (ring_sum f (1..n)
                (\k. ring_sub f
                   (FST(ec_coords
                          (group_pow (ec_group(f,a1,a2,a3,a4,a6))
                             (Q:(A#A)option) k))) x0))):A`] THEN
    SUBGOAL_THEN
     `(ec_velu_xs(f,a1,a2,a3,a4,a6) (ec_summing_set(f,a1,a2,a3,a4,a6) Q n) x)
       IN ring_carrier f /\
     (ring_sum f (0..2 * n)
        (\k. ring_mul f
           (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
              (ring_mul f (ring_of_num f 12) x0))
           (ring_div f (ring_mul f z (ring_pow f u k))
              (ring_pow f
                 (ring_sub f (ring_1 f) (ring_mul f z (ring_pow f u k))) 2))))
       IN ring_carrier f /\
      (ring_sum f (0..2 * n)
         (\k. ring_div f (ring_mul f z (ring_pow f u k))
            (ring_pow f (ring_sub f (ring_1 f) (ring_mul f z (ring_pow f u k)))
               2))) IN ring_carrier f /\
      (ring_sum f (1..n)
         (\k. ring_sub f
            (FST(ec_coords
                   (group_pow (ec_group(f,a1,a2,a3,a4,a6)) (Q:(A#A)option) k)))
            x0)) IN ring_carrier (f:A ring)`
    MP_TAC THENL
     [REWRITE_TAC[RING_SUM; ec_velu_xs] THEN RING_CARRIER_TAC THEN
      REWRITE_TAC[RING_SUM];
      ALL_TAC] THEN
    SPEC_TAC(`(ec_velu_xs(f,a1,a2,a3,a4,a6)
                 (ec_summing_set(f,a1,a2,a3,a4,a6) Q n) x):A`,`xb:A`) THEN
    SPEC_TAC(`(ring_sum f (0..2 * n)
                 (\k. ring_mul f
                    (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                       (ring_mul f (ring_of_num f 12) x0))
                    (ring_div f (ring_mul f z (ring_pow f u k))
                       (ring_pow f
                          (ring_sub f (ring_1 f)
                             (ring_mul f z (ring_pow f u k))) 2)))):A`,
             `s1:A`) THEN
    SPEC_TAC(`(ring_sum f (0..2 * n)
                 (\k. ring_div f (ring_mul f z (ring_pow f u k))
                    (ring_pow f
                       (ring_sub f (ring_1 f) (ring_mul f z (ring_pow f u k)))
                       2))):A`,`s2:A`) THEN
    SPEC_TAC(`(ring_sum f (1..n)
                 (\k. ring_sub f
                    (FST(ec_coords
                           (group_pow (ec_group(f,a1,a2,a3,a4,a6))
                              (Q:(A#A)option) k))) x0)):A`,`s3:A`) THEN
    UNDISCH_TAC `(x0:A) IN ring_carrier f` THEN
    UNDISCH_TAC
      `(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
          (ring_mul f (ring_of_num f 12) x0)) IN ring_carrier (f:A ring)` THEN
    SPEC_TAC(`(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                 (ring_mul f (ring_of_num f 12) x0)):A`,`d:A`) THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC;
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_SUM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `u:A`; `z:A`; `n:num`] VZC_CYCLO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `ring_mul f
       (ring_pow f (ring_sub f (ring_1 f) (ring_pow f z (2 * n + 1))) 2)
                 (ring_0 f) = ring_0 (f:A ring)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_RZERO THEN RING_CARRIER_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_POW; RING_OF_NUM;
                 INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN]] THEN
  ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Reduction of the Velu formulas: the rescaled model, residues of           *)
(* t_s, u_s, w_s and of Velu x, and the pole case.                           *)
(* ------------------------------------------------------------------------- *)

let VZC_COV_U = prove
 (`!f c1 c2 c3 c4 c6 u:A.
        c1 IN ring_carrier f /\ c2 IN ring_carrier f /\ c3 IN ring_carrier f /\
        c4 IN ring_carrier f /\ c6 IN ring_carrier f
        ==> ec_cov(f,c1,c2,c3,c4,c6) (u,ring_0 f,ring_0 f,ring_0 f) =
            (f,ring_div f c1 u,ring_div f c2 (ring_pow f u 2),
             ring_div f c3 (ring_pow f u 3),ring_div f c4 (ring_pow f u 4),
             ring_div f c6 (ring_pow f u 6))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_cov; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN RING_TAC);;

let VZC_COVPT_U = prove
 (`!f u X Y:A.
        X IN ring_carrier f /\ Y IN ring_carrier f
        ==> ec_cov_point f (u,ring_0 f,ring_0 f,ring_0 f) (SOME(X,Y)) =
            SOME(ring_div f X (ring_pow f u 2),ring_div f Y (ring_pow f u 3))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_cov_point; option_INJ; PAIR_EQ] THEN
  CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN RING_TAC);;

let VZC_RES_DIV = prove
 (`!(k:A ring) v m a b.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a IN v /\ b IN v /\ ~(b IN m)
        ==> ring_div k a b IN v /\
            ring_coset (subring_generated k v) m (ring_div k a b) =
              ring_div (quotient_ring (subring_generated k v) m)
                (ring_coset (subring_generated k v) m a)
                (ring_coset (subring_generated k v) m b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `b:A`]
           ZCC_VAL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] VMU_RES_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ring_div] THEN CONJ_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`b:A`; `ring_inv k b:A`] o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `ring_mul:(A)ring->A->A->A`)) (concl th) &&
    not(can (find_term ((=) `ring_add:(A)ring->A->A->A`)) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_MUL_RINV] THEN
  ONCE_REWRITE_TAC[GSYM RING_OF_NUM_1] THEN ASM_REWRITE_TAC[]);;

let VZC_HOM_UQ = prove
 (`!r r' (h:A->B) a1 a2 a3 a4 a6 x y.
        ring_homomorphism(r,r') h /\
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> h(ec_velu_uq(r,a1,a2,a3,a4,a6) (x,y)) =
            ec_velu_uq(r',h a1,h a2,h a3,h a4,h a6) (h x,h y) /\
            h(ec_velu_wq(r,a1,a2,a3,a4,a6) (x,y)) =
            ec_velu_wq(r',h a1,h a2,h a3,h a4,h a6) (h x,h y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_velu_wq; ec_velu_uq; ec_velu_tq; ec_vgx; ec_vgy] THEN
  CONJ_TAC THEN RING_HOMOMORPHISM_IMAGE_TAC
    (ASSUME `ring_homomorphism(r,r') (h:A->B)`) []);;

let VZC_RES_UQ = prove
 (`!(k:A ring) v m A1 A2 A3 A4 A6 x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN v /\ y IN v
        ==> ec_velu_uq
              (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) (x,y) IN v /\
            ring_coset (subring_generated k v) m
              (ec_velu_uq
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (x,y)) =
              ec_velu_uq
                ((quotient_ring (subring_generated k v) m),
                 ring_of_int (quotient_ring (subring_generated k v) m) A1,
                 ring_of_int (quotient_ring (subring_generated k v) m) A2,
                 ring_of_int (quotient_ring (subring_generated k v) m) A3,
                 ring_of_int (quotient_ring (subring_generated k v) m) A4,
                 ring_of_int (quotient_ring (subring_generated k v) m) A6)
                (ring_coset (subring_generated k v) m x,
                 ring_coset (subring_generated k v) m y) /\
            ec_velu_wq
              (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) (x,y) IN v /\
            ring_coset (subring_generated k v) m
              (ec_velu_wq
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (x,y)) =
              ec_velu_wq
                ((quotient_ring (subring_generated k v) m),
                 ring_of_int (quotient_ring (subring_generated k v) m) A1,
                 ring_of_int (quotient_ring (subring_generated k v) m) A2,
                 ring_of_int (quotient_ring (subring_generated k v) m) A3,
                 ring_of_int (quotient_ring (subring_generated k v) m) A4,
                 ring_of_int (quotient_ring (subring_generated k v) m) A6)
                (ring_coset (subring_generated k v) m x,
                 ring_coset (subring_generated k v) m y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_velu_uq
     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,
      ring_of_int k A6) (x:A,y) IN v /\
   ec_velu_wq
     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,
      ring_of_int k A6) (x:A,y) IN v`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ec_velu_uq; ec_vgx; ec_vgy] THEN MRA_MEM_TAC;
      REWRITE_TAC[ec_velu_wq; ec_velu_uq; ec_velu_tq; ec_vgx; ec_vgy] THEN
      MRA_MEM_TAC];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated (k:A ring) v`;
    `quotient_ring (subring_generated (k:A ring) v) m`;
    `ring_coset (subring_generated (k:A ring) v) m`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `x:A`; `y:A`] VZC_HOM_UQ) THEN
  ASM_SIMP_TAC[IN_SUBRING_INT] THEN
  REWRITE_TAC[ec_velu_uq; ec_velu_wq; ec_velu_tq; ec_vgx; ec_vgy;
              RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
              RING_OF_NUM_SUBRING_GENERATED;
              CONJUNCT2 SUBRING_GENERATED] THEN
  SIMP_TAC[]);;

let VZC_RES_SUM = prove
 (`!(k:A ring) v m (h:A#A->A) hb s.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        FINITE s /\
        (!p p'. p IN s /\ p' IN s /\
                ring_coset (subring_generated k v) m (FST p) =
                  ring_coset (subring_generated k v) m (FST p') /\
                ring_coset (subring_generated k v) m (SND p) =
                  ring_coset (subring_generated k v) m (SND p')
                ==> p = p') /\
        (!p. p IN s
         ==> h p IN v /\
             ring_coset (subring_generated k v) m (h p) =
               hb (ring_coset (subring_generated k v) m (FST p),
                   ring_coset (subring_generated k v) m (SND p)))
        ==> ring_sum k s h IN v /\
            ring_coset (subring_generated k v) m (ring_sum k s h) =
            ring_sum (quotient_ring (subring_generated k v) m)
              (IMAGE
                 (\p. ring_coset (subring_generated k v) m (FST p),
                  ring_coset (subring_generated k v) m (SND p)) s) hb`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(VMU_LABEL_TAC [""; ""; ""; "inj"; "hp"]) THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated (k:A ring) v) m`;
    `\p:A#A. ring_coset (subring_generated k v) m (FST p),
    ring_coset (subring_generated k v) m (SND p)`;
    `hb:(A->bool)#(A->bool)->(A->bool)`; `s:A#A->bool`] RING_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[PAIR_EQ] THEN REMOVE_THEN "inj" MATCH_ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `\z:A. z IN v`]
      RING_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k s (h:A#A->A) = ring_sum (subring_generated k v) s h`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_SUBRING_GENERATED] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`h:A#A->A`; `s:A#A->bool`] o
   MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:A#A` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[o_THM]);;

let VZC_RES_SUB = prove
 (`!(k:A ring) v m a b.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a IN v /\ b IN v
        ==> ring_sub k a b IN v /\
            ring_coset (subring_generated k v) m (ring_sub k a b) =
              ring_sub (quotient_ring (subring_generated k v) m)
                (ring_coset (subring_generated k v) m a)
                (ring_coset (subring_generated k v) m b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB o CONJUNCT1 o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let VZC_RES_XS = prove
 (`!(k:A ring) v m A1 A2 A3 A4 A6 s x.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        FINITE s /\ x IN v /\
        (!p. p IN s
             ==> FST p IN v /\ SND p IN v /\ ~(ring_sub k x (FST p) IN m)) /\
        (!p p'. p IN s /\ p' IN s /\
                ring_coset (subring_generated k v) m (FST p) =
                  ring_coset (subring_generated k v) m (FST p') /\
                ring_coset (subring_generated k v) m (SND p) =
                  ring_coset (subring_generated k v) m (SND p')
                ==> p = p')
        ==> ec_velu_xs
              (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) s x IN v /\
            ring_coset (subring_generated k v) m
              (ec_velu_xs
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) s x) =
            ec_velu_xs
              ((quotient_ring (subring_generated k v) m),
               ring_of_int (quotient_ring (subring_generated k v) m) A1,
               ring_of_int (quotient_ring (subring_generated k v) m) A2,
               ring_of_int (quotient_ring (subring_generated k v) m) A3,
               ring_of_int (quotient_ring (subring_generated k v) m) A4,
               ring_of_int (quotient_ring (subring_generated k v) m) A6)
             (IMAGE
                (\p. ring_coset (subring_generated k v) m (FST p),
                 ring_coset (subring_generated k v) m (SND p)) s)
               (ring_coset (subring_generated k v) m x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(VMU_LABEL_TAC [""; ""; ""; ""; "pts"; "inj"]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] VMU_RES_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `m:A->bool`;
    `\p:A#A. ring_add k
          (ring_div k
             (ec_velu_tq
                (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) p) (ring_sub k x (FST p)))
          (ring_div k
             (ec_velu_uq
                (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) p)
                      (ring_pow k (ring_sub k x (FST p)) 2))`;
    `\p:(A->bool)#(A->bool). ring_add (quotient_ring (subring_generated k v) m)
          (ring_div (quotient_ring (subring_generated k v) m)
             (ec_velu_tq
                ((quotient_ring (subring_generated k v) m),
                 ring_of_int (quotient_ring (subring_generated k v) m) A1,
                 ring_of_int (quotient_ring (subring_generated k v) m) A2,
                 ring_of_int (quotient_ring (subring_generated k v) m) A3,
                 ring_of_int (quotient_ring (subring_generated k v) m) A4,
                 ring_of_int (quotient_ring (subring_generated k v) m) A6) p)
             (ring_sub (quotient_ring (subring_generated k v) m)
                (ring_coset (subring_generated k v) m x) (FST p)))
          (ring_div (quotient_ring (subring_generated k v) m)
             (ec_velu_uq
                ((quotient_ring (subring_generated k v) m),
                 ring_of_int (quotient_ring (subring_generated k v) m) A1,
                 ring_of_int (quotient_ring (subring_generated k v) m) A2,
                 ring_of_int (quotient_ring (subring_generated k v) m) A3,
                 ring_of_int (quotient_ring (subring_generated k v) m) A4,
                 ring_of_int (quotient_ring (subring_generated k v) m) A6) p)
                      (ring_pow (quotient_ring (subring_generated k v) m)
                         (ring_sub (quotient_ring (subring_generated k v) m)
                            (ring_coset (subring_generated k v) m x) (FST p))
                         2))`;
    `s:A#A->bool`] VZC_RES_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`xs:A`; `ys:A`] THEN DISCH_TAC THEN
    USE_THEN "pts" (MP_TAC o SPEC `(xs:A,ys:A)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND]] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`; `xs:A`]
      VZC_RES_SUB) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `A1:int`; `A2:int`;
                   `A3:int`; `A4:int`; `A6:int`; `xs:A`; `ys:A`]
      VMU_RES_TQ) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `A1:int`; `A2:int`;
                   `A3:int`; `A4:int`; `A6:int`; `xs:A`; `ys:A`]
      VZC_RES_UQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
    DISCH_THEN(STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_pow k (ring_sub k x xs) 2 IN v /\
      ~(ring_pow k (ring_sub k x xs) 2 IN (m:A->bool))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(ring_sub k x xs IN (m:A->bool))` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC MRA_VAL_POW_M THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`; `2`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ec_velu_tq
                     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) (xs:A,ys:A)`;
                   `ring_sub k x xs:A`]
      VZC_RES_DIV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ec_velu_uq
                     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) (xs:A,ys:A)`;
                   `ring_pow k (ring_sub k x xs) 2:A`] VZC_RES_DIV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL [MRA_MEM_TAC; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  STRIP_TAC THEN REWRITE_TAC[ec_velu_xs] THEN CONJ_TAC THENL
   [MRA_MEM_TAC; ASM_SIMP_TAC[]]);;

let VZC_DIV_V = prove
 (`!(k:A ring) v m a d.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a IN v /\ d IN ring_carrier k /\ ~(d IN v)
        ==> ring_div k a d IN m /\ ring_div k a (ring_pow k d 2) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `d:A`] MRA_VAL_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ring_div; RING_INV_POW] THEN CONJ_TAC THEN MRA_MEM_TAC);;

let VZC_NONINT = prove
 (`!(k:A ring) v m A1 A2 A3 A4 A6 s x.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN ring_carrier k /\ ~(x IN v) /\
        (!p. p IN s ==> FST p IN v /\ SND p IN v)
        ==> ~(ec_velu_xs
                (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) s x IN v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_sum k s
    (\p:A#A. ring_add k
       (ring_div k
          (ec_velu_tq
             (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) p) (ring_sub k x (FST p)))
       (ring_div k
          (ec_velu_uq
             (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) p)
          (ring_pow k (ring_sub k x (FST p)) 2))) IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `\z:A. z IN v`]
      RING_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_ADD] THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`xs:A`; `ys:A`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(xs:A,ys:A)`) THEN
    ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `~(ring_sub k x xs IN v) /\ ring_sub k x xs IN ring_carrier (k:A ring)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `~((x:A) IN v)` THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `x = ring_add k (ring_sub k x xs) (xs:A)` SUBST1_TAC THENL
         [SUBGOAL_THEN `(xs:A) IN ring_carrier k` MP_TAC THENL
           [ASM SET_TAC[]; ALL_TAC] THEN
          UNDISCH_TAC `(x:A) IN ring_carrier k` THEN
          REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT DISCH_TAC THEN RING_TAC;
          MRA_MEM_TAC];
        SUBGOAL_THEN `(xs:A) IN ring_carrier k` MP_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        DISCH_TAC THEN RING_CARRIER_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `A1:int`; `A2:int`;
                   `A3:int`; `A4:int`; `A6:int`; `xs:A`; `ys:A`]
      VMU_RES_TQ) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `A1:int`; `A2:int`;
                   `A3:int`; `A4:int`; `A6:int`; `xs:A`; `ys:A`]
      VZC_RES_UQ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ec_velu_tq
                     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) (xs:A,ys:A)`;
                   `ring_sub k x xs:A`]
      VZC_DIV_V) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ec_velu_uq
                     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) (xs:A,ys:A)`;
                   `ring_sub k x xs:A`]
      VZC_DIV_V) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MRA_MEM_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ec_velu_xs] THEN DISCH_TAC THEN
  UNDISCH_TAC `~((x:A) IN v)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `x =
     ring_sub k
       (ring_add k x
          (ring_sum k s
             (\p:A#A. ring_add k
                (ring_div k
                   (ec_velu_tq
                      (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p)
                   (ring_sub k x (FST p)))
                (ring_div k
                   (ec_velu_uq
                      (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p)
                   (ring_pow k (ring_sub k x (FST p)) 2)))))
       (ring_sum k s
          (\p:A#A. ring_add k
             (ring_div k
                (ec_velu_tq
                   (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6) p)
                (ring_sub k x (FST p)))
             (ring_div k
                (ec_velu_uq
                   (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6) p)
                (ring_pow k (ring_sub k x (FST p)) 2))))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `ring_sum k s
      (\p:A#A. ring_add k
         (ring_div k
            (ec_velu_tq
               (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) p) (ring_sub k x (FST p)))
         (ring_div k
            (ec_velu_uq
               (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) p)
            (ring_pow k (ring_sub k x (FST p)) 2))) IN ring_carrier k`
      MP_TAC THENL
     [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    SPEC_TAC(`ring_sum k s
               (\p:A#A. ring_add k
                  (ring_div k
                     (ec_velu_tq
                        (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                         ring_of_int k A4,ring_of_int k A6) p)
                     (ring_sub k x (FST p)))
                  (ring_div k
                     (ec_velu_uq
                        (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                         ring_of_int k A4,ring_of_int k A6) p)
                     (ring_pow k (ring_sub k x (FST p)) 2)))`,`t:A`) THEN
    UNDISCH_TAC `(x:A) IN ring_carrier k` THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN RING_TAC;
    MRA_MEM_TAC]);;

let VZC_POLE_ALG = prove
 (`!f t u d:A.
        field f /\ t IN ring_carrier f /\ u IN ring_carrier f /\
        d IN ring_carrier f /\ ~(d = ring_0 f)
        ==> ring_mul f
             (ring_add f (ring_div f t d) (ring_div f u (ring_pow f d 2)))
             (ring_pow f d 2) =
            ring_add f (ring_mul f t d) u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[RING_INV_POW] THEN
  MP_TAC(ISPECL [`f:A ring`; `d:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `d:A`] RING_INV) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv f (d:A)`,`w:A`) THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC);;

let VZC_POLE = prove
 (`!(k:A ring) v m A1 A2 A3 A4 A6 s x xp yp.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        FINITE s /\ x IN v /\
        (!p. p IN s ==> FST p IN v /\ SND p IN v) /\
        (xp,yp) IN s /\ ring_sub k x xp IN m /\ ~(x = xp) /\
        ~(ec_velu_uq
            (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) (xp,yp) IN m) /\
        (!p. p IN s /\ ~(p = (xp,yp)) ==> ~(ring_sub k x (FST p) IN m))
        ==> ~(ec_velu_xs
                (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) s x IN v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(VMU_LABEL_TAC [""; ""; ""; ""; "pts"; ""; ""; ""; ""; "oth"]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_sum k (s DELETE (xp,yp))
    (\p:A#A. ring_add k
       (ring_div k
          (ec_velu_tq
             (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) p) (ring_sub k x (FST p)))
       (ring_div k
          (ec_velu_uq
             (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) p)
          (ring_pow k (ring_sub k x (FST p)) 2))) IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `\z:A. z IN v`]
      RING_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_ADD; IN_DELETE] THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`xs:A`; `ys:A`] THEN STRIP_TAC THEN
    USE_THEN "pts" (MP_TAC o SPEC `(xs:A,ys:A)`) THEN
    ANTS_TAC THENL
    [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND] THEN STRIP_TAC] THEN
    USE_THEN "oth" (MP_TAC o SPEC `(xs:A,ys:A)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[FST] THEN DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `A1:int`; `A2:int`;
                   `A3:int`; `A4:int`; `A6:int`; `xs:A`; `ys:A`]
      VMU_RES_TQ) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `A1:int`; `A2:int`;
                   `A3:int`; `A4:int`; `A6:int`; `xs:A`; `ys:A`]
      VZC_RES_UQ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_sub k x xs IN v /\ ring_pow k (ring_sub k x xs) 2 IN v /\
      ~(ring_pow k (ring_sub k x xs) 2 IN (m:A->bool))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL [MRA_MEM_TAC; MRA_MEM_TAC; ALL_TAC] THEN
      DISCH_TAC THEN
      UNDISCH_TAC `~(ring_sub k x xs IN (m:A->bool))` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC MRA_VAL_POW_M THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`; `2`] THEN
      ASM_REWRITE_TAC[] THEN MRA_MEM_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ec_velu_tq
                     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) (xs:A,ys:A)`;
                   `ring_sub k x xs:A`]
      VZC_RES_DIV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ec_velu_uq
                     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) (xs:A,ys:A)`;
                   `ring_pow k (ring_sub k x xs) 2:A`] VZC_RES_DIV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MRA_MEM_TAC;
    ALL_TAC] THEN
  USE_THEN "pts" (MP_TAC o SPEC `(xp:A,yp:A)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `A1:int`; `A2:int`;
                 `A3:int`; `A4:int`; `A6:int`; `xp:A`; `yp:A`] VMU_RES_TQ) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `A1:int`; `A2:int`;
                 `A3:int`; `A4:int`; `A6:int`; `xp:A`; `yp:A`] VZC_RES_UQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:A) IN ring_carrier k /\ (xp:A) IN ring_carrier k /\
    ec_velu_uq
      (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,
       ring_of_int k A6) (xp:A,yp:A) IN ring_carrier k /\
    ec_velu_tq
      (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,
       ring_of_int k A6) (xp:A,yp:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
    `~((ring_add k
          (ring_div k
             (ec_velu_tq
                (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) (xp:A,yp:A))
             (ring_sub k x xp))
          (ring_div k
             (ec_velu_uq
                (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) (xp:A,yp:A))
             (ring_pow k (ring_sub k x xp) 2))) IN v)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
      `~(ec_velu_uq
           (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int k A6) (xp:A,yp) IN m)` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(ring_sub k x xp = ring_0 (k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
    MP_TAC(ISPECL
             [`k:A ring`;
              `ec_velu_tq
                (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) (xp:A,yp:A)`;
                   `ec_velu_uq
                     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) (xp:A,yp:A)`;
                   `ring_sub k x xp:A`]
      VZC_POLE_ALG) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN
     `ec_velu_uq
       (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,
        ring_of_int k A6) (xp:A,yp:A) =
      ring_sub k
        (ring_mul k
           (ring_add k
              (ring_div k
                 (ec_velu_tq
                    (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) (xp:A,yp:A))
                 (ring_sub k x xp))
              (ring_div k
                 (ec_velu_uq
                    (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) (xp:A,yp:A))
                 (ring_pow k (ring_sub k x xp) 2)))
           (ring_pow k (ring_sub k x xp) 2))
                 (ring_mul k
                    (ec_velu_tq
                       (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6) (xp:A,yp:A))
                    (ring_sub k x xp))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ec_velu_uq
        (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,
         ring_of_int k A6) (xp:A,yp:A) IN ring_carrier k` THEN
      UNDISCH_TAC `ec_velu_tq
        (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,
         ring_of_int k A6) (xp:A,yp:A) IN ring_carrier k` THEN
      SPEC_TAC(`ec_velu_uq
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (xp:A,yp:A)`,`uu:A`) THEN
      SPEC_TAC(`ec_velu_tq
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (xp:A,yp:A)`,`tt:A`) THEN
      UNDISCH_TAC `(x:A) IN ring_carrier k` THEN
      UNDISCH_TAC `(xp:A) IN ring_carrier k` THEN
      REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT DISCH_TAC THEN
      REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN RING_TAC;
      MRA_MEM_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ec_velu_xs] THEN DISCH_TAC THEN
  UNDISCH_TAC
    `~((ring_add k
          (ring_div k
             (ec_velu_tq
                (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) (xp:A,yp:A))
             (ring_sub k x xp))
          (ring_div k
             (ec_velu_uq
                (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) (xp:A,yp:A))
             (ring_pow k (ring_sub k x xp) 2))) IN v)` THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
           [`k:A ring`;
            `(\p:A#A. ring_add k
                (ring_div k
                   (ec_velu_tq
                      (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p)
                   (ring_sub k x (FST p)))
                (ring_div k
                   (ec_velu_uq
                      (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p)
                   (ring_pow k (ring_sub k x (FST p)) 2)))`; `s:A#A->bool`;
            `(xp:A,yp:A)`]
    RING_SUM_DELETE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[FST] THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[FST] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(ring_add k
       (ring_div k
          (ec_velu_tq
             (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (xp:A,yp:A))
          (ring_sub k x xp))
       (ring_div k
          (ec_velu_uq
             (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (xp:A,yp:A))
          (ring_pow k (ring_sub k x xp) 2))) =
    ring_sub k
      (ring_sub k
         (ring_add k x
            (ring_sum k s
               (\p:A#A. ring_add k
                  (ring_div k
                     (ec_velu_tq
                        (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                         ring_of_int k A4,ring_of_int k A6) p)
                     (ring_sub k x (FST p)))
                  (ring_div k
                     (ec_velu_uq
                        (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                         ring_of_int k A4,ring_of_int k A6) p)
                     (ring_pow k (ring_sub k x (FST p)) 2))))) x)
               (ring_sum k (s DELETE (xp,yp))
                  (\p:A#A. ring_add k
                     (ring_div k
                        (ec_velu_tq
                           (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                           p) (ring_sub k x (FST p)))
                     (ring_div k
                        (ec_velu_uq
                           (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                           p) (ring_pow k (ring_sub k x (FST p)) 2))))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(ring_add k
         (ring_div k
            (ec_velu_tq
               (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) (xp:A,yp:A))
            (ring_sub k x xp))
         (ring_div k
            (ec_velu_uq
               (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) (xp:A,yp:A))
            (ring_pow k (ring_sub k x xp) 2))) IN ring_carrier k /\
     ring_sum k s
       (\p:A#A. ring_add k
          (ring_div k
             (ec_velu_tq
                (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) p) (ring_sub k x (FST p)))
          (ring_div k
             (ec_velu_uq
                (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) p)
             (ring_pow k (ring_sub k x (FST p)) 2))) IN ring_carrier k /\
      (x:A) IN ring_carrier k`
    MP_TAC THENL
     [REWRITE_TAC[RING_SUM] THEN CONJ_TAC THENL
       [RING_CARRIER_TAC; ASM SET_TAC[]];
      ALL_TAC] THEN
    SPEC_TAC(`(ring_add k
                 (ring_div k
                    (ec_velu_tq
                       (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6) (xp:A,yp:A))
                    (ring_sub k x xp))
                 (ring_div k
                    (ec_velu_uq
                       (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6) (xp:A,yp:A))
                    (ring_pow k (ring_sub k x xp) 2)))`,`h0:A`) THEN
    SPEC_TAC(`ring_sum k s
               (\p:A#A. ring_add k
                  (ring_div k
                     (ec_velu_tq
                        (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                         ring_of_int k A4,ring_of_int k A6) p)
                     (ring_sub k x (FST p)))
                  (ring_div k
                     (ec_velu_uq
                        (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                         ring_of_int k A4,ring_of_int k A6) p)
                     (ring_pow k (ring_sub k x (FST p)) 2)))`,`t:A`) THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN RING_TAC;
    MRA_MEM_TAC]);;

let VZC_DIV_M = prove
 (`!(k:A ring) v m a d.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a IN m /\ d IN v /\ ~(d IN m)
        ==> ring_div k a d IN m /\ ring_div k a (ring_pow k d 2) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `d:A`]
           ZCC_VAL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ring_div; RING_INV_POW] THEN CONJ_TAC THEN MRA_MEM_TAC);;

let VZC_B1 = prove
 (`!(k:A ring) v m A1 A2 A3 A4 A6 s x x0.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN v /\ x0 IN v /\ ~(ring_sub k x x0 IN m) /\
        (!p. p IN s
             ==> FST p IN v /\ SND p IN v /\ ring_sub k (FST p) x0 IN m /\
                 ec_velu_tq
                   (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6) p IN m /\
                 ec_velu_uq
                   (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6) p IN m)
        ==> ec_velu_xs
              (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) s x IN v /\
            ring_sub k
              (ec_velu_xs
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) s x) x IN m /\
            ring_sum k s
              (ec_velu_tq
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)) IN m /\
            ring_sum k s
              (ec_velu_wq
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)) IN m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(VMU_LABEL_TAC [""; ""; ""; ""; ""; "pts"]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_sum k s
    (\p:A#A. ring_add k
       (ring_div k
          (ec_velu_tq
             (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) p) (ring_sub k x (FST p)))
       (ring_div k
          (ec_velu_uq
             (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) p)
          (ring_pow k (ring_sub k x (FST p)) 2))) IN m` ASSUME_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `\z:A. z IN m`]
      RING_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`xs:A`; `ys:A`] THEN DISCH_TAC THEN
    USE_THEN "pts" (MP_TAC o SPEC `(xs:A,ys:A)`) THEN
    ANTS_TAC THENL
    [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND] THEN STRIP_TAC] THEN
    SUBGOAL_THEN `ring_sub k x xs IN v /\ ~(ring_sub k x xs IN (m:A->bool))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [MRA_MEM_TAC; DISCH_TAC] THEN
      UNDISCH_TAC `~(ring_sub k x x0 IN (m:A->bool))` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_sub k x x0 = ring_add k (ring_sub k x xs) (ring_sub k xs (x0:A))`
      SUBST1_TAC THENL
       [SUBGOAL_THEN
         `(x:A) IN ring_carrier k /\ (xs:A) IN ring_carrier k /\
          (x0:A) IN ring_carrier k`
        MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN RING_TAC;
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ec_velu_tq
                     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) (xs:A,ys:A)`;
                   `ring_sub k x xs:A`]
      VZC_DIV_M) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ec_velu_uq
                     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) (xs:A,ys:A)`;
                   `ring_sub k x xs:A`]
      VZC_DIV_M) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ec_velu_xs] THEN REPEAT CONJ_TAC THENL
   [MRA_MEM_TAC;
    SUBGOAL_THEN
     `ring_sub k
       (ring_add k x
          (ring_sum k s
             (\p:A#A. ring_add k
                (ring_div k
                   (ec_velu_tq
                      (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p)
                   (ring_sub k x (FST p)))
                (ring_div k
                   (ec_velu_uq
                      (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p)
                   (ring_pow k (ring_sub k x (FST p)) 2))))) x =
       ring_sum k s
         (\p:A#A. ring_add k
            (ring_div k
               (ec_velu_tq
                  (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6) p)
               (ring_sub k x (FST p)))
            (ring_div k
               (ec_velu_uq
                  (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6) p)
               (ring_pow k (ring_sub k x (FST p)) 2)))`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `ring_sum k s
      (\p:A#A. ring_add k
         (ring_div k
            (ec_velu_tq
               (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) p) (ring_sub k x (FST p)))
         (ring_div k
            (ec_velu_uq
               (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) p)
            (ring_pow k (ring_sub k x (FST p)) 2))) IN ring_carrier k /\
    (x:A) IN ring_carrier k`
    MP_TAC THENL [REWRITE_TAC[RING_SUM] THEN ASM SET_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`ring_sum k s
               (\p:A#A. ring_add k
                  (ring_div k
                     (ec_velu_tq
                        (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                         ring_of_int k A4,ring_of_int k A6) p)
                     (ring_sub k x (FST p)))
                  (ring_div k
                     (ec_velu_uq
                        (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                         ring_of_int k A4,ring_of_int k A6) p)
                     (ring_pow k (ring_sub k x (FST p)) 2)))`,`t:A`) THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN RING_TAC;
    MATCH_MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `\z:A. z IN m`]
      RING_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `p:A#A` THEN DISCH_TAC THEN
    USE_THEN "pts" (MP_TAC o SPEC `p:A#A`) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `\z:A. z IN m`]
      RING_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[FORALL_PAIR_THM; ec_velu_wq] THEN
    MAP_EVERY X_GEN_TAC [`xs:A`; `ys:A`] THEN DISCH_TAC THEN
    USE_THEN "pts" (MP_TAC o SPEC `(xs:A,ys:A)`) THEN
    ANTS_TAC THENL
    [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND] THEN STRIP_TAC] THEN
    MRA_MEM_TAC]);;

(* ------------------------------------------------------------------------- *)
(* E'_0 by reduction; x is not an x_s; the reduced summing set               *)
(* is determined by x-coordinates.                                           *)
(* ------------------------------------------------------------------------- *)

let VZC_FINAL_TRANSFER = prove
 (`!(k:A ring) v m c1 c2 c3 c4 c6 u B1 B2 B3 B4 B6 X Y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        c1 IN v /\ c2 IN v /\ c3 IN v /\ c4 IN v /\ c6 IN v /\
        u IN v /\ ~(u IN m) /\
        ring_div k c1 u = ring_of_int k B1 /\
        ring_div k c2 (ring_pow k u 2) = ring_of_int k B2 /\
        ring_div k c3 (ring_pow k u 3) = ring_of_int k B3 /\
        ring_div k c4 (ring_pow k u 4) = ring_of_int k B4 /\
        ring_div k c6 (ring_pow k u 6) = ring_of_int k B6 /\
        ec_curve (k,c1,c2,c3,c4,c6) (SOME(X,Y)) /\
        (X IN v /\ Y IN v /\
         ec_curve
           ((quotient_ring (subring_generated k v) m),
            ring_coset (subring_generated k v) m c1,
            ring_coset (subring_generated k v) m c2,
            ring_coset (subring_generated k v) m c3,
            ring_coset (subring_generated k v) m c4,
            ring_coset (subring_generated k v) m c6)
                  (SOME(ring_coset (subring_generated k v) m X,
                        ring_coset (subring_generated k v) m Y))
         ==> ec_points
              ((quotient_ring (subring_generated k v) m),
               ring_coset (subring_generated k v) m c1,
               ring_coset (subring_generated k v) m c2,
               ring_coset (subring_generated k v) m c3,
               ring_coset (subring_generated k v) m c4,
               ring_coset (subring_generated k v) m c6)
              (SOME(ring_coset (subring_generated k v) m X,
                    ring_coset (subring_generated k v) m Y)))
        ==> ec_zero_component k (v,m) (B1,B2,B3,B4,B6)
             (ec_cov_point k (u,ring_0 k,ring_0 k,ring_0 k) (SOME(X,Y)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(VMU_LABEL_TAC [""; ""; ""; ""; ""; ""; ""; ""; "";
                            "b1"; "b2"; "b3"; "b4"; "b6"; "crv"; "key"]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rint") (CONJUNCTS_THEN2 (LABEL_TAC "rcar")
     (CONJUNCTS_THEN2 (LABEL_TAC "rzero") (LABEL_TAC "req")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] VMU_RES_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(X:A) IN ring_carrier k /\ (Y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "crv" MP_TAC THEN SIMP_TAC[ec_curve]; ALL_TAC] THEN
  ASM_SIMP_TAC[VZC_COVPT_U; ZCC_ZERO_COMPONENT_SOME] THEN
  SUBGOAL_THEN
   `!j. ring_pow k u j IN v /\ ~(ring_pow k u j IN (m:A->bool))`
  (LABEL_TAC "upow") THENL
   [GEN_TAC THEN CONJ_TAC THENL [MRA_MEM_TAC; DISCH_TAC] THEN
    UNDISCH_TAC `~((u:A) IN m)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MRA_VAL_POW_M THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`; `j:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(X:A) IN v` THENL
   [DISJ2_TAC;
    DISJ1_TAC THEN DISCH_TAC THEN UNDISCH_TAC `~((X:A) IN v)` THEN
    REWRITE_TAC[] THEN
    USE_THEN "upow" (MP_TAC o SPEC `2`) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ring_pow k u 2:A`] ZCC_VAL_UNIT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `X = ring_mul k (ring_div k X (ring_pow k u 2))
                                 (ring_pow k u 2):A`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_div] THEN
      SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_POW; FIELD_MUL_LINV;
                   RING_MUL_RID];
      MRA_MEM_TAC]] THEN
  SUBGOAL_THEN `(Y:A) IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC ZCC_VAL_MONIC THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `m:A->bool`; `ring_add k (ring_mul k c1 X) c3:A`;
      `ring_neg k
        (ring_add k (ring_pow k X 3)
          (ring_add k (ring_mul k c2 (ring_pow k X 2))
            (ring_add k (ring_mul k c4 X) c6))):A`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY MRA_MEM_TAC THEN
    USE_THEN "crv" MP_TAC THEN REWRITE_TAC[ec_curve] THEN
    SUBGOAL_THEN
     `(c1:A) IN ring_carrier k /\ c2 IN ring_carrier k /\
      c3 IN ring_carrier k /\ c4 IN ring_carrier k /\ c6 IN ring_carrier k`
    MP_TAC THENL [REPEAT CONJ_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(X:A) IN ring_carrier k` THEN
    UNDISCH_TAC `(Y:A) IN ring_carrier k` THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `X:A`;
                 `ring_pow k u 2:A`] VZC_RES_DIV) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `Y:A`;
                 `ring_pow k u 3:A`] VZC_RES_DIV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "rint" (fun th -> REWRITE_TAC[GSYM th]) THEN
  MAP_EVERY (fun l -> REMOVE_THEN l (fun th -> REWRITE_TAC[GSYM th]))
   ["b1"; "b2"; "b3"; "b4"; "b6"] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `c1:A`; `u:A`]
    VZC_RES_DIV) THEN
  MAP_EVERY (fun (c,j) ->
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; c;
                   mk_comb(`ring_pow k (u:A)`,mk_small_numeral j)]
             VZC_RES_DIV))
   [`c2:A`,2; `c3:A`,3; `c4:A`,4; `c6:A`,6] THEN
  USE_THEN "upow" (fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated k v) m (c1:A) IN ring_carrier
     (quotient_ring (subring_generated k v) m) /\
   ring_coset (subring_generated k v) m c2 IN ring_carrier
     (quotient_ring (subring_generated k v) m) /\
    ring_coset (subring_generated k v) m c3 IN ring_carrier
      (quotient_ring (subring_generated k v) m) /\
    ring_coset (subring_generated k v) m c4 IN ring_carrier
      (quotient_ring (subring_generated k v) m) /\
    ring_coset (subring_generated k v) m c6 IN ring_carrier
      (quotient_ring (subring_generated k v) m) /\
    ring_coset (subring_generated k v) m u IN ring_carrier
      (quotient_ring (subring_generated k v) m) /\
    ring_coset (subring_generated k v) m X IN ring_carrier
      (quotient_ring (subring_generated k v) m) /\
    ring_coset (subring_generated k v) m Y IN ring_carrier
      (quotient_ring (subring_generated k v) m) /\
    ~(ring_coset (subring_generated k v) m u =
        ring_0 (quotient_ring (subring_generated k v) m))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
           [`quotient_ring (subring_generated (k:A ring) v) m`;
            `ring_coset (subring_generated (k:A ring) v) m (c1:A)`;
            `ring_coset (subring_generated (k:A ring) v) m (c2:A)`;
            `ring_coset (subring_generated (k:A ring) v) m (c3:A)`;
                 `ring_coset (subring_generated (k:A ring) v) m (c4:A)`;
                 `ring_coset (subring_generated (k:A ring) v) m (c6:A)`;
                 `ring_coset (subring_generated (k:A ring) v) m (u:A)`]
                   VZC_COV_U) THEN
  MP_TAC(ISPECL
           [`quotient_ring (subring_generated (k:A ring) v) m`;
            `ring_coset (subring_generated (k:A ring) v) m (u:A)`;
            `ring_coset (subring_generated (k:A ring) v) m (X:A)`;
            `ring_coset (subring_generated (k:A ring) v) m (Y:A)`]
    VZC_COVPT_U) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) EC_COV_POINTS_EQ o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_0; FIELD_QUOTIENT_RING;
     MAXIMAL_IMP_RING_IDEAL];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "key" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`subring_generated (k:A ring) v`;
    `quotient_ring (subring_generated (k:A ring) v) m`;
    `ring_coset (subring_generated (k:A ring) v) m`;
    `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`; `SOME(X:A,Y:A)`] EC_CURVE_MAP) THEN
  ASM_REWRITE_TAC[ec_map] THEN DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "crv" MP_TAC THEN
  REWRITE_TAC[ec_curve; CONJUNCT2 SUBRING_GENERATED;
              RING_POW_SUBRING_GENERATED] THEN
  ASM_SIMP_TAC[]);;

let VZC_NOT_IN_X = prove
 (`!f a1 a2 a3 a4 a6:A (Q:(A#A)option) n x y.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        Q IN group_carrier (ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) Q = 2 * n + 1 /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ~(SOME(x,y) IN
          group_carrier (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {Q}))
        ==> !s. s IN ec_summing_set(f,a1,a2,a3,a4,a6) Q n ==> ~(x = FST s)`,

  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:A#A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `Q:(A#A)option`; `n:num`] VLA_SUMMING_SET_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `s:A#A` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(s:A#A)`; `SOME(x:A,y:A)`] VLB_SAME_X) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[option_DISTINCT; ec_coords; FST]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = `x = FST(s:A#A)`)) THEN
  DISCH_THEN DISJ_CASES_TAC THENL
   [UNDISCH_TAC
     `~(SOME(x:A,y:A) IN
        group_carrier
          (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {Q}))` THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC
     `~(SOME(x:A,y:A) IN
        group_carrier
          (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {Q}))` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`subgroup_generated (ec_group(f,a1,a2,a3,a4,a6))
                     {Q:(A#A)option}`;
                   `SOME(s:A#A)`] GROUP_INV) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[EC_GROUP]]);;

let VZC_XI_INJ = prove
 (`!f a b:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(a = ring_1 f) /\ ~(b = ring_1 f) /\
        ring_div f a (ring_pow f (ring_sub f (ring_1 f) a) 2) =
        ring_div f b (ring_pow f (ring_sub f (ring_1 f) b) 2)
        ==> a = b \/ ring_mul f a b = ring_1 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_pow f (ring_sub f (ring_1 f) a) 2 = ring_0 f) /\
    ~(ring_pow f (ring_sub f (ring_1 f) b) 2 = ring_0 (f:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB;
                 RING_1; RING_SUB_EQ_0] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_div f a (ring_pow f (ring_sub f (ring_1 f) a) 2) =
    ring_div f b (ring_pow f (ring_sub f (ring_1 f) b) 2):A` THEN
  ASM_SIMP_TAC[FIELD_DIV_EQ_DIV; RING_POW; RING_SUB; RING_1] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul f (ring_sub f a b) (ring_sub f (ring_1 f) (ring_mul f a b)) =
    ring_0 (f:A ring)`
  MP_TAC THENL
   [UNDISCH_TAC
     `ring_mul f a (ring_pow f (ring_sub f (ring_1 f) b) 2) =
      ring_mul f b (ring_pow f (ring_sub f (ring_1 f) a) 2):A` THEN
    UNDISCH_TAC `(a:A) IN ring_carrier f` THEN
    UNDISCH_TAC `(b:A) IN ring_carrier f` THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC;
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_SUB; RING_MUL; RING_1;
                 RING_SUB_EQ_0] THEN
    MESON_TAC[]]);;

let VZC_POW_INJ = prove
 (`!f (u:A) N i j.
        field f /\ u IN ring_carrier f /\ ring_pow f u N = ring_1 f /\
        (!k. 0 < k /\ k < N ==> ~(ring_pow f u k = ring_1 f)) /\
        i < N /\ j < N /\ ring_pow f u i = ring_pow f u j
        ==> i = j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(u = ring_0 (f:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow f (ring_0 f) N = ring_1 (f:A ring)` THEN
    REWRITE_TAC[RING_POW_ZERO] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN
    UNDISCH_TAC `(i:num) < N` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a < b /\ b < N /\ ring_pow f u a = ring_pow f (u:A) b ==> F`
  (LABEL_TAC "lt") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `b - a:num` o check (is_forall o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]] THEN
    MATCH_MP_TAC(ISPEC `f:A ring` INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
    EXISTS_TAC `ring_pow f (u:A) a` THEN
    SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_1;
             INTEGRAL_DOMAIN_POW_EQ_0; ASSUME `field (f:A ring)`;
             ASSUME `(u:A) IN ring_carrier f`;
             ASSUME `~(u = ring_0 (f:A ring))`] THEN
    SIMP_TAC[RING_MUL_RID; RING_POW; GSYM RING_POW_ADD;
             ASSUME `(u:A) IN ring_carrier f`] THEN
    SUBGOAL_THEN `a + b - a = b:num` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISJ_CASES_TAC(ARITH_RULE `(i:num) < j \/ j < i \/ i = j`) THENL
   [USE_THEN "lt" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
    FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "lt" (MP_TAC o SPECL [`j:num`; `i:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]]);;

let VZC_NODAL_FST_INJ = prove
 (`!f a1 a2 a3 a4 a6 x0 y0 al be (Q:(A#A)option) n s s'.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        al IN ring_carrier f /\ be IN ring_carrier f /\ ~(al = be) /\
        ring_add f al be = ring_neg f a1 /\
        ring_mul f al be =
        ring_neg f (ring_add f a2 (ring_mul f (ring_of_num f 3) x0)) /\
        Q IN group_carrier (ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) Q = 2 * n + 1 /\
        s IN ec_summing_set(f,a1,a2,a3,a4,a6) Q n /\
        s' IN ec_summing_set(f,a1,a2,a3,a4,a6) Q n /\ FST s = FST s'
        ==> s = s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f` ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `(ring_add f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_mul f (ring_of_num f 12) x0))
    IN ring_carrier (f:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[ec_b2] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
    `~((ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
          (ring_mul f (ring_of_num f 12) x0)) =
         ring_0 (f:A ring))` ASSUME_TAC THENL
   [SUBGOAL_THEN
      `((ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
           (ring_mul f (ring_of_num f 12) x0)):A) =
      ring_pow f (ring_sub f al be) 2` SUBST1_TAC THENL
     [REWRITE_TAC[ec_b2] THEN
      MAP_EVERY UNDISCH_TAC
       [`ring_add f al be = ring_neg f (a1:A)`;
        `ring_mul f al be =
         ring_neg f
           (ring_add f a2 (ring_mul f (ring_of_num f 3) (x0:A)))`] THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      REPEAT DISCH_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC;
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_SUB; RING_SUB_EQ_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `al:A`; `be:A`; `Q:(A#A)option`; `n:num`]
    NDV_NODE_PHI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "xk"))))) THEN
  UNDISCH_TAC `(s:A#A) IN ec_summing_set(f,a1,a2,a3,a4,a6) Q n` THEN
  UNDISCH_TAC `(s':A#A) IN ec_summing_set(f,a1,a2,a3,a4,a6) Q n` THEN
  UNDISCH_TAC `FST(s:A#A) = FST(s':A#A)` THEN
  REWRITE_TAC[ec_summing_set; IN_IMAGE; IN_NUMSEG] THEN
  DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `j':num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    type_of(lhs(concl th)) = `:A#A`))) THEN
  SUBGOAL_THEN `j:num = j'` (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC VZC_POW_INJ THEN
  MAP_EVERY EXISTS_TAC [`f:A ring`; `u:A`; `2 * n + 1`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [VLA_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [VLA_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_pow f (u:A) j`; `ring_pow f (u:A) j'`]
    VZC_XI_INJ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN VLA_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN VLA_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `f:A ring` INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
    EXISTS_TAC
      `(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
          (ring_mul f (ring_of_num f 12) x0)):A` THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    USE_THEN "xk" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "xk" (MP_TAC o SPEC `j':num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ring_mul f (ring_pow f u j) (ring_pow f (u:A) j') = ring_1 f` THEN
  ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j + j':num` o check (fun th ->
    is_forall(concl th) && can (find_term is_neg) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN VLA_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The reduced curve at q: node and slopes; the points of <Q> for Q          *)
(* in E_0 and outside it.                                                    *)
(* ------------------------------------------------------------------------- *)

let VZC_SING_OF_CRIT = prove
 (`!r a1 a2 a3 a4 a6 x0 y0:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        x0 IN ring_carrier r /\ y0 IN ring_carrier r /\
        ring_add r (ring_add r (ring_mul r (ring_of_num r 2) y0)
                               (ring_mul r a1 x0)) a3 = ring_0 r /\
        ring_mul r a1 y0 =
        ring_add r
         (ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r x0 2))
                     (ring_mul r (ring_of_num r 2) (ring_mul r a2 x0))) a4 /\
        ring_0 r =
        ring_sub r
         (ring_add r
           (ring_add r (ring_pow r y0 2) (ring_mul r a1 (ring_mul r x0 y0)))
           (ring_mul r a3 y0))
         (ring_add r
           (ring_add r
             (ring_add r (ring_pow r x0 3) (ring_mul r a2 (ring_pow r x0 2)))
             (ring_mul r a4 x0))
           a6)
        ==> ec_curve(r,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
            ~ec_points(r,a1,a2,a3,a4,a6) (SOME(x0,y0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_points] THEN
  REWRITE_TAC[TAUT `p /\ ~(p /\ ~q) <=> p /\ q`] THEN
  REWRITE_TAC[ec_curve] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let VZC_RED_SLOPES = prove
 (`!f a1 a2 a3 a4 a6 x0:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ x0 IN ring_carrier f /\
        ~(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                     (ring_mul f (ring_of_num f 12) x0) = ring_0 f)
        ==> ?al be. al IN ring_carrier f /\ be IN ring_carrier f /\
                    ~(al = be) /\
                    ring_add f al be = ring_neg f a1 /\
                    ring_mul f al be =
                    ring_neg f
                      (ring_add f a2 (ring_mul f (ring_of_num f 3) x0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `2`; `a1:A`;
                 `ring_add f a2 (ring_mul f (ring_of_num f 3) x0):A`]
    ALGCLOSED_XPOW_LIN_ROOT) THEN
  ASM_SIMP_TAC[ARITH_EQ; RING_ADD; RING_MUL; RING_OF_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`al:A`; `ring_neg f (ring_add f a1 al):A`] THEN
  ASM_SIMP_TAC[RING_NEG; RING_ADD] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ZCB_ROOTS_DISTINCT THEN
    EXISTS_TAC `ring_add f a2 (ring_mul f (ring_of_num f 3) x0):A` THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM] THEN
    UNDISCH_TAC
     `~(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                   (ring_mul f (ring_of_num f 12) x0) =
                     ring_0 (f:A ring))` THEN
    REWRITE_TAC[ec_b2; CONTRAPOS_THM] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `ring_0 (f:A ring)`)) THEN
    UNDISCH_TAC `(a1:A) IN ring_carrier f` THEN
    UNDISCH_TAC `(a2:A) IN ring_carrier f` THEN
    UNDISCH_TAC `(x0:A) IN ring_carrier f` THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC;
    UNDISCH_TAC
     `ring_add f (ring_pow f al 2) (ring_mul f a1 al) =
      ring_add f a2 (ring_mul f (ring_of_num f 3) (x0:A))` THEN
    UNDISCH_TAC `(a1:A) IN ring_carrier f` THEN
    UNDISCH_TAC `(a2:A) IN ring_carrier f` THEN
    UNDISCH_TAC `(x0:A) IN ring_carrier f` THEN
    UNDISCH_TAC `(al:A) IN ring_carrier f` THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT DISCH_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC]);;

let VZC_E0_PTS = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m p Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        prime p /\ ~(p = 2) /\ ~(p = q) /\
        Q IN group_carrier
          (ec_group
             (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)) /\
        group_element_order
          (ec_group
             (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)) Q =
          p /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) Q
        ==> !s. s IN ec_summing_set
              (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) Q ((p - 1) DIV 2)
                ==> FST s IN v /\ SND s IN v /\
                    ~(ec_velu_uq
                        (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                         ring_of_int k A4,ring_of_int k A6) s IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` SSC_ODD_PRIME) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `n = (p - 1) DIV 2` THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `~(q divides 2 * n + 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_curve
    (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,
     ring_of_int (k:A ring) A6) Q` ASSUME_TAC THENL
   [UNDISCH_TAC `(Q:(A#A)option) IN group_carrier
      (ec_group
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6))` THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  REWRITE_TAC[ec_summing_set; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `Q:(A#A)option`; `n:num`; `j:num`]
    VMU_MULTIPLES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[ec_coords; FST; SND] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `2 * n + 1`;
                 `x:A`; `y:A`] VMU_E0_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `SOME(x:A,y:A)`)) THEN
    MATCH_MP_TAC MRE_ZERO_COMPONENT_POW THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[ec_velu_uq; ec_vgy] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `~(ring_add k (ring_mul k (ring_of_num k 2) y)
       (ring_add k (ring_mul k (ring_of_int k A1) x) (ring_of_int k A3))
      IN (m:A->bool))` THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC MRA_VAL_POW_M THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`; `2`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_pow k (ring_add k (ring_mul k (ring_of_num k 2) y)
       (ring_add k (ring_mul k (ring_of_int k A1) x) (ring_of_int k A3))) 2 =
    ring_pow k (ring_neg k (ring_add k (ring_mul k (ring_of_num k 2) y)
       (ring_add k (ring_mul k (ring_of_int k A1) x) (ring_of_int k A3)))) 2:A`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
    MP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t] RING_OF_INT))
     [`A1:int`; `A3:int`] THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ASM_REWRITE_TAC[]]);;

let VZC_NOTE0_PTS = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m p Q x0 y0.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        prime p /\ ~(p = 2) /\ ~(p = q) /\
        Q IN group_carrier
          (ec_group
             (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)) /\
        group_element_order
          (ec_group
             (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)) Q =
          p /\
        (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) Q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0)
        ==> !s. s IN ec_summing_set
              (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) Q ((p - 1) DIV 2)
                ==> FST s IN v /\ SND s IN v /\
                    ring_sub k (FST s) x0 IN m /\
                    ec_velu_tq
                      (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) s IN m /\
                    ec_velu_uq
                      (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) s IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` SSC_ODD_PRIME) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `n = (p - 1) DIV 2` THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0:A,y0:A)` THEN
  REWRITE_TAC[ec_critical_centre; ec_centre_value] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_int k A1 IN v /\ ring_of_int k A2 IN v /\
    ring_of_int k A3 IN v /\ ring_of_int k A4 IN v /\
    ring_of_int (k:A ring) A6 IN v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_INT]; ALL_TAC] THEN
  REWRITE_TAC[ec_summing_set; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `Q:(A#A)option`; `n:num`; `j:num`]
    VMU_MULTIPLES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[ec_coords; FST; SND] THEN
  SUBGOAL_THEN `(Q:(A#A)option) IN ec_tors
    (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,
     ring_of_int (k:A ring) A6) (2 * n + 1)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
             [`ec_group
                (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int (k:A ring) A6)`; `Q:(A#A)option`]
      GROUP_POW_ELEMENT_ORDER) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`] MRE_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(Q:(A#A)option) IN group_carrier
      (ec_group
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int (k:A ring) A6))` THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x:A,y:A))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check
      (fun th -> rand(concl th) = `SOME(x:A,y:A)`)) THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                  (Q:(A#A)option)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC MRE_ZERO_COMPONENT_COPRIME THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `2 * (n:num) + 1`; `j:num`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `0 < (j:num) /\ j < 2 * n + 1 /\ ~(2 * n + 1 = 1)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(j:num) IN 1..n` THEN REWRITE_TAC[IN_NUMSEG] THEN
      ARITH_TAC;
      ASM_SIMP_TAC[PRIME_COPRIME_LT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve
     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,
      ring_of_int (k:A ring) A6) (SOME(x:A,y:A))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `SOME(x:A,y:A) IN ec_tors
      (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,
       ring_of_int (k:A ring) A6) (2 * n + 1)` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve
      (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,
       ring_of_int (k:A ring) A6) (SOME(x:A,y:A))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x:A`; `y:A`] EC_ZERO_COMPONENT_NODE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRA_MEM_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN v` ASSUME_TAC THENL
   [SUBGOAL_THEN `x = ring_add k (ring_sub k x x0) (x0:A)` SUBST1_TAC THENL
     [UNDISCH_TAC `(x:A) IN ring_carrier k` THEN
      SUBGOAL_THEN `(x0:A) IN ring_carrier k` MP_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN RING_TAC;
      MRA_MEM_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN v` ASSUME_TAC THENL
   [UNDISCH_TAC `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                  (SOME(x:A,y:A))` THEN
    REWRITE_TAC[ZCC_ZERO_COMPONENT_SOME] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p ==> ~(p /\ q) ==> p`) THEN
    MATCH_MP_TAC ZCC_VAL_MONIC THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `m:A->bool`;
      `ring_add k (ring_mul k (ring_of_int k A1) x) (ring_of_int k A3):A`;
      `ring_neg k
        (ring_add k (ring_pow k x 3)
          (ring_add k (ring_mul k (ring_of_int k A2) (ring_pow k x 2))
            (ring_add k (ring_mul k (ring_of_int k A4) x)
                        (ring_of_int k A6)))):A`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY MRA_MEM_TAC THEN
    UNDISCH_TAC `ec_curve
      (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,
       ring_of_int (k:A ring) A6) (SOME(x:A,y:A))` THEN
    REWRITE_TAC[ec_curve] THEN
    MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t] RING_OF_INT))
     [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`] THEN
    UNDISCH_TAC `(x:A) IN ring_carrier k` THEN
    UNDISCH_TAC `(y:A) IN ring_carrier k` THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `x0:A`; `y0:A`; `x:A`; `y:A`]
    VMU_TQ_CENTRE) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `x0:A`; `y0:A`; `x:A`; `y:A`]
    VMU_UQ_CENTRE) THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier k /\ (y0:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `ec_curve
      (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,
       ring_of_int (k:A ring) A6) (SOME(x:A,y:A))` THEN
    SIMP_TAC[ec_curve];
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ZCC_INT_INVARIANTS] THEN CONJ_TAC THEN MRA_MEM_TAC);;

let VZC_NODE_X2 = prove
 (`!f a1 a2 a3 a4 a6 x0 y0 x y:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\ ~(x = x0)
        ==> ec_points(f,a1,a2,a3,a4,a6) (SOME(x,y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] VZC_SING_EQS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `x:A`; `y:A`] ZCC_NODE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_add f (ring_mul f (ring_of_num f 2) y0)
                 (ring_add f (ring_mul f a1 x0) a3) = ring_0 (f:A ring)` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    RING_TAC;
    UNDISCH_TAC
     `ring_mul f a1 y0 =
      ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x0 2))
       (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x0))
                   (a4:A))` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    RING_TAC;
    UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0))` THEN
    REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && not(free_in `a6:A` (concl th))))) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    RING_TAC]);;

let VZC_SUB_CANCEL = prove
 (`!r a b c:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_sub r (ring_sub r a b) a = ring_neg r b /\
            ring_sub r (ring_sub r (ring_sub r a b) c) a =
            ring_neg r (ring_add r b c)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main theorem.                                                         *)
(* ------------------------------------------------------------------------- *)

let EC_VELU_ZERO_COMPONENT_IMAGE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p Q B1 B2 B3 B4 B6 u q v m x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6)) Q = p /\
        u IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov
         (ec_velu_quotient (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
           (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
             Q ((p - 1) DIV 2)))
         (u,ring_0 k,ring_0 k,ring_0 k) =
        (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
         ring_of_int k B4,ring_of_int k B6) /\
        prime q /\ ~(q = p) /\
        (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        (&q:int) divides ec_disc(integer_ring,B1,B2,B3,B4,B6) /\
        ~((&q:int) divides ec_c4(integer_ring,B1,B2,B3,B4,B6)) /\
        valuation_lies_over k (v,m) q /\ u IN v /\ ~(u IN m) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (SOME(x,y)) /\
        ~(SOME(x,y) IN
          group_carrier
           (subgroup_generated
             (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6)) {Q})) /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x,y))
        ==> ec_zero_component k (v,m) (B1,B2,B3,B4,B6)
             (ec_cov_point k (u,ring_0 k,ring_0 k,ring_0 k)
               (SOME(ec_velu_xs (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6)
                      (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6)
                         Q ((p - 1) DIV 2)) x,
                     ec_velu_ys (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6)
                      (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6)
                         Q ((p - 1) DIV 2)) x y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_int k A1 IN v /\ ring_of_int k A2 IN v /\
    ring_of_int k A3 IN v /\ ring_of_int k A4 IN v /\
    ring_of_int (k:A ring) A6 IN v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_INT]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve
      (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,
       ring_of_int (k:A ring) A6) (SOME(x:A,y:A))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
    EC_CRITICAL_CENTRE_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0:A,y0:A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_critical_centre; ec_centre_value] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `p:num` SSC_ODD_PRIME) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `n = (p - 1) DIV 2` THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN
    `(ring_sub (k:A ring) (ring_of_int k A4)
        (ring_mul k (ring_of_num k 5)
           (ring_sum k
              (ec_summing_set
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) Q n)
              (ec_velu_tq
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6))))) IN ring_carrier
    (k:A ring) /\
  (ring_sub (k:A ring)
     (ring_sub k (ring_of_int k A6)
        (ring_mul k
           (ec_b2
              (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6))
           (ring_sum k
              (ec_summing_set
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) Q n)
              (ec_velu_tq
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)))))
     (ring_mul k (ring_of_num k 7)
        (ring_sum k
           (ec_summing_set
              (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) Q n)
           (ec_velu_wq
              (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6))))) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_b2] THEN CONJ_TAC THEN RING_CARRIER_TAC THEN
    REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "ec_cov"
     with Failure _ -> false))) THEN
  REWRITE_TAC[ec_velu_quotient] THEN ASM_SIMP_TAC[VZC_COV_U] THEN
  REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b1") (CONJUNCTS_THEN2
   (LABEL_TAC "b2") (CONJUNCTS_THEN2 (LABEL_TAC "b3") (CONJUNCTS_THEN2
     (LABEL_TAC "b4") (LABEL_TAC "b6"))))) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
    `(ring_sub (k:A ring) (ring_of_int k A4)
        (ring_mul k (ring_of_num k 5)
           (ring_sum k
              (ec_summing_set
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) Q n)
              (ec_velu_tq
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6))))) IN v /\
  (ring_sub (k:A ring)
     (ring_sub k (ring_of_int k A6)
        (ring_mul k
           (ec_b2
              (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6))
           (ring_sum k
              (ec_summing_set
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) Q n)
              (ec_velu_tq
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)))))
     (ring_mul k (ring_of_num k 7)
        (ring_sum k
           (ec_summing_set
              (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) Q n)
           (ec_velu_wq
              (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6))))) IN v`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `(ring_sub (k:A ring) (ring_of_int k A4)
           (ring_mul k (ring_of_num k 5)
              (ring_sum k
                 (ec_summing_set
                    (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) Q n)
                 (ec_velu_tq
                    (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6))))) =
         ring_mul k (ring_of_int k B4) (ring_pow k u 4)`
      SUBST1_TAC THENL
       [USE_THEN "b4" (SUBST1_TAC o SYM) THEN
        REWRITE_TAC[ring_div; GSYM RING_MUL_ASSOC] THEN
        ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_POW; FIELD_MUL_LINV;
                     RING_MUL_RID; INTEGRAL_DOMAIN_POW_EQ_0;
                     FIELD_IMP_INTEGRAL_DOMAIN];
        MRA_MEM_TAC];
      SUBGOAL_THEN
       `(ring_sub (k:A ring)
           (ring_sub k (ring_of_int k A6)
              (ring_mul k
                 (ec_b2
                    (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6))
                 (ring_sum k
                    (ec_summing_set
                       (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6) Q n)
                    (ec_velu_tq
                       (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6)))))
           (ring_mul k (ring_of_num k 7)
              (ring_sum k
                 (ec_summing_set
                    (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) Q n)
                 (ec_velu_wq
                    (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6))))) =
         ring_mul k (ring_of_int k B6) (ring_pow k u 6)`
      SUBST1_TAC THENL
       [USE_THEN "b6" (SUBST1_TAC o SYM) THEN
        REWRITE_TAC[ring_div; GSYM RING_MUL_ASSOC] THEN
        ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_POW; FIELD_MUL_LINV;
                     RING_MUL_RID; INTEGRAL_DOMAIN_POW_EQ_0;
                     FIELD_IMP_INTEGRAL_DOMAIN];
        MRA_MEM_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `Q:(A#A)option`; `n:num`; `x:A`; `y:A`]
    VZC_NOT_IN_X) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "xne")] THEN
  SUBGOAL_THEN `~(ring_of_num k 2 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `Q:(A#A)option`; `n:num`; `x:A`; `y:A`]
    EC_VELU_MAP_SUMMING_SET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ec_velu_quotient] THEN DISCH_THEN(LABEL_TAC "crv") THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRB_REDUCED_NODE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nc") (CONJUNCTS_THEN2
      (LABEL_TAC "np") (LABEL_TAC "nd")))] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `m:A->bool`; `ring_of_int k A1:A`;
    `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `(ring_sub (k:A ring) (ring_of_int k A4)
        (ring_mul k (ring_of_num k 5)
           (ring_sum k
              (ec_summing_set
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) Q n)
              (ec_velu_tq
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)))))`;
    `(ring_sub (k:A ring)
        (ring_sub k (ring_of_int k A6)
           (ring_mul k
              (ec_b2
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6))
              (ring_sum k
                 (ec_summing_set
                    (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) Q n)
                 (ec_velu_tq
                    (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6)))))
        (ring_mul k (ring_of_num k 7)
           (ring_sum k
              (ec_summing_set
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) Q n)
              (ec_velu_wq
                 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)))))`; `u:A`;
    `B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
    `(ec_velu_xs
        (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,
         ring_of_int (k:A ring) A6)
        (ec_summing_set
           (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int (k:A ring) A6) (Q:(A#A)option) n)
        (x:A))`;
    `(ec_velu_ys
        (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,
         ring_of_int (k:A ring) A6)
        (ec_summing_set
           (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int (k:A ring) A6) (Q:(A#A)option) n)
        (x:A) (y:A))`]
   VZC_FINAL_TRANSFER) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "rcrv"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rint") (CONJUNCTS_THEN2 (LABEL_TAC "rcar")
     (CONJUNCTS_THEN2 (LABEL_TAC "rzero") (LABEL_TAC "req")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] VMU_RES_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "rint" (fun th -> REWRITE_TAC[th] THEN
    REMOVE_THEN "rcrv" (LABEL_TAC "rcrv" o REWRITE_RULE[th])) THEN
  SUBGOAL_THEN `~(2 * n + 1 = q)` ASSUME_TAC THENL
   [VLA_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `ec_zero_component (k:A ring) (v,m) (A1,A2,A3,A4,A6) Q` THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `2 * n + 1`; `Q:(A#A)option`] VZC_E0_PTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(LABEL_TAC "pts") THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `2 * n + 1`; `Q:(A#A)option`] VMU_RES_SUMMING) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "inj") (LABEL_TAC "sbar")))) THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `2 * n + 1`; `Q:(A#A)option`] VMU_RES_ORDER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      VALUATION_SUBRING_RESIDUE_ALGEBRAICALLY_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
             [`(quotient_ring (subring_generated (k:A ring) v) m)`;
              `ring_of_int (quotient_ring (subring_generated (k:A ring) v) m)
                A1`;
              `ring_of_int (quotient_ring (subring_generated (k:A ring) v) m)
                A2`;
                   `ring_of_int
                     (quotient_ring (subring_generated (k:A ring) v) m) A3`;
                   `ring_of_int
                     (quotient_ring (subring_generated (k:A ring) v) m) A4`;
                   `ring_of_int
                     (quotient_ring (subring_generated (k:A ring) v) m) A6`;
                   `ring_coset (subring_generated (k:A ring) v) m (x0:A)`]
                     VZC_RED_SLOPES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INT] THEN USE_THEN "rcar" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `al:A->bool` (X_CHOOSE_THEN `be:A->bool`
        STRIP_ASSUME_TAC))] THEN
    SUBGOAL_THEN `(x:A) IN v` ASSUME_TAC THENL
     [ASM_CASES_TAC `(x:A) IN v` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `A1:int`;
                     `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                     `(ec_summing_set
                         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int (k:A ring) A6)
                         (Q:(A#A)option) n)`; `x:A`]
        VZC_NONINT) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(y:A) IN v /\
     ec_points
       ((quotient_ring (subring_generated k v) m),
        ring_of_int (quotient_ring (subring_generated k v) m) A1,
        ring_of_int (quotient_ring (subring_generated k v) m) A2,
        ring_of_int (quotient_ring (subring_generated k v) m) A3,
        ring_of_int (quotient_ring (subring_generated k v) m) A4,
        ring_of_int (quotient_ring (subring_generated k v) m) A6)
       (SOME(ring_coset (subring_generated k v) m x,
             ring_coset (subring_generated k v) m (y:A)))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                    (SOME(x:A,y:A))` THEN
      REWRITE_TAC[ZCC_ZERO_COMPONENT_SOME] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `?s. s IN
      (ec_summing_set
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int (k:A ring) A6) (Q:(A#A)option) n) /\
    ring_sub k x (FST s) IN (m:A->bool)` THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_exists o concl)) THEN
      REWRITE_TAC[EXISTS_PAIR_THM; FST] THEN
      DISCH_THEN(X_CHOOSE_THEN `xp:A` (X_CHOOSE_THEN `yp:A`
        STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `~(x:A = xp)` ASSUME_TAC THENL
       [USE_THEN "xne" (MP_TAC o SPEC `(xp:A,yp:A)`) THEN
        REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "pts" (MP_TAC o SPEC `(xp:A,yp:A)`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND]] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `A1:int`;
                     `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                     `(ec_summing_set
                         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int (k:A ring) A6)
                         (Q:(A#A)option) n)`; `x:A`;
                     `xp:A`; `yp:A`] VZC_POLE) THEN
      ANTS_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `pp:A#A` THEN STRIP_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `FST(pp:A#A) IN v /\ SND(pp:A#A) IN v` STRIP_ASSUME_TAC
      THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_coset (subring_generated k v) m (FST(pp:A#A)) =
        ring_coset (subring_generated k v) m (xp:A)` ASSUME_TAC THENL
       [SUBGOAL_THEN `ring_coset (subring_generated k v) m (x:A) =
          ring_coset (subring_generated k v) m (FST(pp:A#A)) /\
                      ring_coset (subring_generated k v) m (x:A) =
                        ring_coset (subring_generated k v) m (xp:A)`
                          MP_TAC THENL
         [USE_THEN "req" (fun th -> ASM_SIMP_TAC[th]); MESON_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL
               [`(quotient_ring (subring_generated (k:A ring) v) m)`;
                `ring_of_int (quotient_ring (subring_generated (k:A ring) v) m)
                  A1`;
                `ring_of_int (quotient_ring (subring_generated (k:A ring) v) m)
                  A2`;
                     `ring_of_int
                       (quotient_ring (subring_generated (k:A ring) v) m) A3`;
                     `ring_of_int
                       (quotient_ring (subring_generated (k:A ring) v) m) A4`;
                     `ring_of_int
                       (quotient_ring (subring_generated (k:A ring) v) m) A6`;
                     `ring_coset (subring_generated (k:A ring) v) m (x0:A)`;
                     `ring_coset (subring_generated (k:A ring) v) m (y0:A)`;
                     `al:A->bool`; `be:A->bool`; `ec_vreduce (k:A ring) v m Q`;
                     `n:num`;
                     `(ring_coset (subring_generated (k:A ring) v) m
                         (FST(pp:A#A)),
                       ring_coset (subring_generated (k:A ring) v) m
                         (SND(pp:A#A)))`;
                     `(ring_coset (subring_generated (k:A ring) v) m (xp:A),
                       ring_coset (subring_generated (k:A ring) v) m (yp:A))`]
                       VZC_NODAL_FST_INJ) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_INT; FST] THEN
        REWRITE_TAC[IN_IMAGE] THEN CONJ_TAC THENL
         [EXISTS_TAC `pp:A#A` THEN ASM_REWRITE_TAC[];
          EXISTS_TAC `(xp:A,yp:A)` THEN ASM_REWRITE_TAC[FST; SND]];
        REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC] THEN
      USE_THEN "inj" (MP_TAC o SPECL [`pp:A#A`; `(xp:A,yp:A)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[FST; SND]; ASM_REWRITE_TAC[]];
      FIRST_X_ASSUM(LABEL_TAC "reg" o
        REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`] o
        check (fun th -> is_neg(concl th) && is_exists(rand(concl th)))) THEN
      SUBGOAL_THEN
       `!pp. pp IN
         (ec_summing_set
            (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6) (Q:(A#A)option) n)
       ==> FST pp IN v /\ SND pp IN v /\
                             ~(ring_sub k x (FST pp) IN (m:A->bool))`
      ASSUME_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `A1:int`;
                     `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                     `(ec_summing_set
                         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int (k:A ring) A6)
                         (Q:(A#A)option) n)`; `x:A`]
        VZC_RES_XS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `A1:int`;
                     `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                     `(ec_summing_set
                         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int (k:A ring) A6)
                         (Q:(A#A)option) n)`]
        VMU_RES_SUM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                     `ec_velu_wq
                       (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int (k:A ring) A6)`;
                     `ec_velu_wq
                       ((quotient_ring (subring_generated (k:A ring) v) m),
                        ring_of_int
                          (quotient_ring (subring_generated (k:A ring) v) m)
                          A1,
                        ring_of_int
                          (quotient_ring (subring_generated (k:A ring) v) m)
                          A2,
                        ring_of_int
                          (quotient_ring (subring_generated (k:A ring) v) m)
                          A3,
                        ring_of_int
                          (quotient_ring (subring_generated (k:A ring) v) m)
                          A4,
                        ring_of_int
                          (quotient_ring (subring_generated (k:A ring) v) m)
                          A6)`;
                     `(ec_summing_set
                         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int (k:A ring) A6)
                         (Q:(A#A)option) n)`]
        VZC_RES_SUM) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `pp:A#A` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `A1:int`;
                       `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                       `FST(pp:A#A)`; `SND(pp:A#A)`] VZC_RES_UQ) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[PAIR] THEN SIMP_TAC[]];
        STRIP_TAC] THEN
      SUBGOAL_THEN
       `ec_b2
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int (k:A ring) A6) IN v /\
       ring_of_num k 5 IN v /\
        ring_of_num (k:A ring) 7 IN v`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[ZCC_INT_INVARIANTS] THEN REPEAT CONJ_TAC THEN
        MRA_MEM_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_coset (subring_generated k v) m
        (ec_b2
           (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int (k:A ring) A6)) =
        ec_b2
          ((quotient_ring (subring_generated k v) m),
           ring_of_int (quotient_ring (subring_generated k v) m) A1,
           ring_of_int (quotient_ring (subring_generated k v) m) A2,
           ring_of_int (quotient_ring (subring_generated k v) m) A3,
           ring_of_int (quotient_ring (subring_generated k v) m) A4,
           ring_of_int (quotient_ring (subring_generated k v) m) A6)`
          ASSUME_TAC THENL
       [REWRITE_TAC[ZCC_INT_INVARIANTS] THEN
        USE_THEN "rint" (fun th -> REWRITE_TAC[th]);
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul k (ring_of_num k 5)
         (ring_sum k
            (ec_summing_set
               (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) Q n)
            (ec_velu_tq
               (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6))) IN v /\
        ring_mul k
          (ec_b2
             (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6))
          (ring_sum k
             (ec_summing_set
                (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) Q n)
             (ec_velu_tq
                (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6))) IN v /\
        ring_mul k (ring_of_num k 7)
          (ring_sum k
             (ec_summing_set
                (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) Q n)
             (ec_velu_wq
                (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6))) IN v /\
        ring_sub k (ring_of_int k A6)
          (ring_mul k
             (ec_b2
                (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int (k:A ring) A6))
             (ring_sum k
                (ec_summing_set
                   (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6) Q n)
                (ec_velu_tq
                   (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6))))
          IN (v:A->bool)`
      STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN MRA_MEM_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_coset (subring_generated k v) m
         (ring_sub (k:A ring) (ring_of_int k A4)
            (ring_mul k (ring_of_num k 5)
               (ring_sum k
                  (ec_summing_set
                     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) Q n)
                  (ec_velu_tq
                     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6))))) =
        ring_sub (quotient_ring (subring_generated k v) m)
          (ring_of_int (quotient_ring (subring_generated k v) m) A4)
         (ring_mul (quotient_ring (subring_generated k v) m)
            (ring_of_num (quotient_ring (subring_generated k v) m) 5)
           (ring_sum (quotient_ring (subring_generated k v) m)
              (IMAGE
                 (\p. ring_coset (subring_generated k v) m (FST p),
                  ring_coset (subring_generated k v) m (SND p))
                 (ec_summing_set
                    (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) Q n))
              (ec_velu_tq
                 ((quotient_ring (subring_generated k v) m),
                  ring_of_int (quotient_ring (subring_generated k v) m) A1,
                  ring_of_int (quotient_ring (subring_generated k v) m) A2,
                  ring_of_int (quotient_ring (subring_generated k v) m) A3,
                  ring_of_int (quotient_ring (subring_generated k v) m) A4,
                  ring_of_int (quotient_ring (subring_generated k v) m)
                    A6)))) /\
        ring_coset (subring_generated k v) m
          (ring_sub (k:A ring)
             (ring_sub k (ring_of_int k A6)
                (ring_mul k
                   (ec_b2
                      (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6))
                   (ring_sum k
                      (ec_summing_set
                         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) Q n)
                      (ec_velu_tq
                         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6)))))
             (ring_mul k (ring_of_num k 7)
                (ring_sum k
                   (ec_summing_set
                      (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) Q n)
                   (ec_velu_wq
                      (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6))))) =
        ring_sub (quotient_ring (subring_generated k v) m)
         (ring_sub (quotient_ring (subring_generated k v) m)
            (ring_of_int (quotient_ring (subring_generated k v) m) A6)
           (ring_mul (quotient_ring (subring_generated k v) m)
              (ec_b2
                 ((quotient_ring (subring_generated k v) m),
                  ring_of_int (quotient_ring (subring_generated k v) m) A1,
                  ring_of_int (quotient_ring (subring_generated k v) m) A2,
                  ring_of_int (quotient_ring (subring_generated k v) m) A3,
                  ring_of_int (quotient_ring (subring_generated k v) m) A4,
                  ring_of_int (quotient_ring (subring_generated k v) m) A6))
             (ring_sum (quotient_ring (subring_generated k v) m)
                (IMAGE
                   (\p. ring_coset (subring_generated k v) m (FST p),
                    ring_coset (subring_generated k v) m (SND p))
                   (ec_summing_set
                      (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) Q n))
                (ec_velu_tq
                   ((quotient_ring (subring_generated k v) m),
                    ring_of_int (quotient_ring (subring_generated k v) m) A1,
                    ring_of_int (quotient_ring (subring_generated k v) m) A2,
                    ring_of_int (quotient_ring (subring_generated k v) m) A3,
                    ring_of_int (quotient_ring (subring_generated k v) m) A4,
                    ring_of_int (quotient_ring (subring_generated k v) m)
                      A6)))))
         (ring_mul (quotient_ring (subring_generated k v) m)
            (ring_of_num (quotient_ring (subring_generated k v) m) 7)
           (ring_sum (quotient_ring (subring_generated k v) m)
              (IMAGE
                 (\p. ring_coset (subring_generated k v) m (FST p),
                  ring_coset (subring_generated k v) m (SND p))
                 (ec_summing_set
                    (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) Q n))
              (ec_velu_wq
                 ((quotient_ring (subring_generated k v) m),
                  ring_of_int (quotient_ring (subring_generated k v) m) A1,
                  ring_of_int (quotient_ring (subring_generated k v) m) A2,
                  ring_of_int (quotient_ring (subring_generated k v) m) A3,
                  ring_of_int (quotient_ring (subring_generated k v) m) A4,
                  ring_of_int (quotient_ring (subring_generated k v) m) A6))))`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[VZC_RES_SUB]; ALL_TAC] THEN
      REMOVE_THEN "rcrv" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
               [`(quotient_ring (subring_generated (k:A ring) v) m)`;
                `ring_of_int (quotient_ring (subring_generated (k:A ring) v) m)
                  A1`;
                `ring_of_int (quotient_ring (subring_generated (k:A ring) v) m)
                  A2`;
                     `ring_of_int
                       (quotient_ring (subring_generated (k:A ring) v) m) A3`;
                     `ring_of_int
                       (quotient_ring (subring_generated (k:A ring) v) m) A4`;
                     `ring_of_int
                       (quotient_ring (subring_generated (k:A ring) v) m) A6`;
                     `ring_coset (subring_generated (k:A ring) v) m (x0:A)`;
                     `ring_coset (subring_generated (k:A ring) v) m (y0:A)`;
                     `al:A->bool`; `be:A->bool`; `ec_vreduce (k:A ring) v m Q`;
                     `n:num`;
                     `ring_coset (subring_generated (k:A ring) v) m (x:A)`;
                     `ring_coset (subring_generated (k:A ring) v) m (y:A)`;
                     `ring_coset (subring_generated (k:A ring) v) m
                       (ec_velu_ys
                          (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6)
                          (ec_summing_set
                             (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int (k:A ring) A6) (Q:(A#A)option) n)
                          (x:A) (y:A))`]
        VZC_NODAL_IMAGE) THEN
      USE_THEN "sbar" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[ec_velu_quotient] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RING_OF_INT] THEN
      REWRITE_TAC[FORALL_IN_IMAGE; FST] THEN
      X_GEN_TAC `pp:A#A` THEN DISCH_TAC THEN
      USE_THEN "req" (fun th -> ASM_SIMP_TAC[th])];
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `2 * n + 1`; `Q:(A#A)option`; `x0:A`; `y0:A`]
      VZC_NOTE0_PTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(LABEL_TAC "pts") THEN
    SUBGOAL_THEN `(x:A) IN v` ASSUME_TAC THENL
     [ASM_CASES_TAC `(x:A) IN v` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `A1:int`;
                     `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                     `(ec_summing_set
                         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int (k:A ring) A6)
                         (Q:(A#A)option) n)`; `x:A`]
        VZC_NONINT) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(y:A) IN v /\
     ec_points
       ((quotient_ring (subring_generated k v) m),
        ring_of_int (quotient_ring (subring_generated k v) m) A1,
        ring_of_int (quotient_ring (subring_generated k v) m) A2,
        ring_of_int (quotient_ring (subring_generated k v) m) A3,
        ring_of_int (quotient_ring (subring_generated k v) m) A4,
        ring_of_int (quotient_ring (subring_generated k v) m) A6)
       (SOME(ring_coset (subring_generated k v) m x,
             ring_coset (subring_generated k v) m (y:A)))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                    (SOME(x:A,y:A))` THEN
      REWRITE_TAC[ZCC_ZERO_COMPONENT_SOME] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x:A`; `y:A`] EC_ZERO_COMPONENT_NODE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRA_MEM_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `A1:int`;
                   `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                   `(ec_summing_set
                       (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int (k:A ring) A6)
                       (Q:(A#A)option) n)`; `x:A`;
                   `x0:A`] VZC_B1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A4:A`;
                   `ring_mul k (ring_of_num k 5)
                     (ring_sum k
                        (ec_summing_set
                           (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                           Q n)
                        (ec_velu_tq
                           (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6))):A`; `ring_0 k:A`]
      VZC_SUB_CANCEL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_0] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC THEN
      REWRITE_TAC[RING_SUM];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A6:A`;
                   `ring_mul k
                     (ec_b2
                        (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                         ring_of_int k A4,ring_of_int (k:A ring) A6))
                     (ring_sum k
                        (ec_summing_set
                           (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                           Q n)
                        (ec_velu_tq
                           (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6))):A`;
                   `ring_mul k (ring_of_num k 7)
                     (ring_sum k
                        (ec_summing_set
                           (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                           Q n)
                        (ec_velu_wq
                           (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6))):A`]
      VZC_SUB_CANCEL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ec_b2] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC THEN
      REWRITE_TAC[RING_SUM];
      DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    SUBGOAL_THEN
     `ring_coset (subring_generated k v) m
       (ec_velu_xs
          (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
           ring_of_int k A4,ring_of_int (k:A ring) A6)
          (ec_summing_set
             (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) (Q:(A#A)option) n)
          (x:A)) =
       ring_coset (subring_generated k v) m x /\
      ring_coset (subring_generated k v) m
        (ring_sub (k:A ring) (ring_of_int k A4)
           (ring_mul k (ring_of_num k 5)
              (ring_sum k
                 (ec_summing_set
                    (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) Q n)
                 (ec_velu_tq
                    (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6))))) =
        ring_of_int (quotient_ring (subring_generated k v) m) A4 /\
      ring_coset (subring_generated k v) m
        (ring_sub (k:A ring)
           (ring_sub k (ring_of_int k A6)
              (ring_mul k
                 (ec_b2
                    (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6))
                 (ring_sum k
                    (ec_summing_set
                       (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6) Q n)
                    (ec_velu_tq
                       (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6)))))
           (ring_mul k (ring_of_num k 7)
              (ring_sum k
                 (ec_summing_set
                    (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) Q n)
                 (ec_velu_wq
                    (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6))))) =
        ring_of_int (quotient_ring (subring_generated k v) m) A6`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "rint" (fun th -> REWRITE_TAC[GSYM th]) THEN
      USE_THEN "req" (fun th -> ASM_SIMP_TAC[th]) THEN
      REWRITE_TAC[ec_b2] THEN REPEAT CONJ_TAC THEN MRA_MEM_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "rcrv" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
             [`(quotient_ring (subring_generated (k:A ring) v) m)`;
              `ring_of_int (quotient_ring (subring_generated (k:A ring) v) m)
                A1`;
              `ring_of_int (quotient_ring (subring_generated (k:A ring) v) m)
                A2`;
                   `ring_of_int
                     (quotient_ring (subring_generated (k:A ring) v) m) A3`;
                   `ring_of_int
                     (quotient_ring (subring_generated (k:A ring) v) m) A4`;
                   `ring_of_int
                     (quotient_ring (subring_generated (k:A ring) v) m) A6`;
                   `ring_coset (subring_generated (k:A ring) v) m (x0:A)`;
                   `ring_coset (subring_generated (k:A ring) v) m (y0:A)`;
                   `ring_coset (subring_generated (k:A ring) v) m (x:A)`;
                   `ring_coset (subring_generated (k:A ring) v) m
                     (ec_velu_ys
                        (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                         ring_of_int k A4,ring_of_int (k:A ring) A6)
                        (ec_summing_set
                           (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int (k:A ring) A6) (Q:(A#A)option) n) (x:A)
                        (y:A))`] VZC_NODE_X2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INT] THEN
      USE_THEN "req" (fun th -> ASM_SIMP_TAC[th]);
      DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Discriminants of Velu quotients, and the dual isogeny.                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Discriminant valuations of the Velu quotient at a multiplicative q <>     *)
(* p: with Delta' (prod u_Q)^4 = Delta^p, prod u_Q is a unit (Q in E_0)      *)
(* or (prod u_Q)^(4p) / Delta^(p^2 - 1) is (Q outside E_0).                  *)
(* ------------------------------------------------------------------------- *)

let EC_VELU_DISC_UNIT_MULTIPLICATIVE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m p Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        prime p /\ ~(p = 2) /\ ~(p = q) /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6)) Q = p
        ==> (ec_zero_component k (v,m) (A1,A2,A3,A4,A6) Q
             ==> ring_div k
                  (ec_disc(ec_velu_quotient
                     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
                     (ec_summing_set
                        (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                        Q ((p - 1) DIV 2))))
                  (ring_pow k (ring_of_int k
                     (ec_disc(integer_ring,A1,A2,A3,A4,A6))) p) IN v /\
                 ~(ring_div k
                    (ec_disc(ec_velu_quotient
                       (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6)
                       (ec_summing_set
                          (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                          Q ((p - 1) DIV 2))))
                    (ring_pow k (ring_of_int k
                       (ec_disc(integer_ring,A1,A2,A3,A4,A6))) p) IN m)) /\
            (~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) Q
             ==> ring_div k
                  (ring_pow k
                    (ec_disc(ec_velu_quotient
                       (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6)
                       (ec_summing_set
                          (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                          Q ((p - 1) DIV 2)))) p)
                  (ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)))
                 IN v /\
                 ~(ring_div k
                    (ring_pow k
                      (ec_disc(ec_velu_quotient
                         (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                         (ec_summing_set
                            (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)
                            Q ((p - 1) DIV 2)))) p)
                    (ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)))
                   IN m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `Q:(A#A)option`] EC_VELU_PROD_UQ_MULTIPLICATIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "prod")] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(VMU_LABEL_TAC [""; ""; ""; ""; ""; ""; "g1"; "g2"; "g3"; "g4"])
  THEN
  MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC)) ["g1"; "g2"; "g3"; "g4"] THEN
  MP_TAC(SPEC `p:num` SSC_ODD_PRIME) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `Q:(A#A)option`; `(p - 1) DIV 2`]
    EC_VELU_QUOTIENT_DISC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `Q:(A#A)option`; `(p - 1) DIV 2`]
    EC_VELU_QUOTIENT_DISC_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`;
                 `ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int (k:A ring) A6)
                   Q ((p - 1) DIV 2)`]
    (ISPEC `k:A ring` VMU_QUOTIENT_TUPLE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b4:A` (X_CHOOSE_THEN `b6:A`
    (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[GXA_EC_DISC_INT_EQ] THEN
  SUBGOAL_THEN
   `ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,b4,b6)
    IN ring_carrier k /\
    ring_product k
     (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,
                      ring_of_int k A6)
       Q ((p - 1) DIV 2))
     (ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,
                  ring_of_int k A3,ring_of_int k A4,
                  ring_of_int (k:A ring) A6)) IN ring_carrier k /\
    ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)) IN ring_carrier k /\
    ~(ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)) = ring_0 k) /\
    ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)) IN m`
  MP_TAC THENL
   [REWRITE_TAC[RING_PRODUCT; RING_OF_INT] THEN
    ASM_SIMP_TAC[RING_OF_INT_EQ_0_CHAR_0] THEN
    REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`] RING_OF_INT) THEN
    MP_TAC(ISPECL [`k:A ring`; `A2:int`] RING_OF_INT) THEN
    MP_TAC(ISPECL [`k:A ring`; `A3:int`] RING_OF_INT) THEN
    REPEAT DISCH_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `P = ring_product k
         (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6)
           Q ((p - 1) DIV 2))
         (ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,
                      ring_of_int (k:A ring) A6))` THEN
  ABBREV_TAC
   `D = ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                b4,b6):A` THEN
  ABBREV_TAC `DE = ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)):A` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(P = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_mul k D (ring_pow k P 4) = ring_pow k (DE:A) p` THEN
    ASM_SIMP_TAC[RING_POW_ZERO; RING_MUL_RZERO; ARITH_EQ] THEN
    ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`] MRE_VAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` (VMU_LABEL_TAC ["mul"; "v"; "m"; ""]))
  THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(VMU_LABEL_TAC ["pow"; ""; "divv"; "divm"]) THEN
  SUBGOAL_THEN `w(D:A) + &4 * w(P:A) = &p * w(DE:A)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_mul k D (ring_pow k P 4) = ring_pow k (DE:A) p` THEN
    DISCH_THEN(MP_TAC o AP_TERM `w:A->real`) THEN
    USE_THEN "mul" (MP_TAC o SPECL [`D:A`; `ring_pow k (P:A) 4`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      DISCH_THEN SUBST1_TAC] THEN
    REMOVE_THEN "pow" (fun th ->
      MP_TAC(SPECL [`P:A`; `4`] th) THEN MP_TAC(SPECL [`DE:A`; `p:num`] th))
    THEN ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k (DE:A) p IN ring_carrier k /\
    ~(ring_pow k (DE:A) p = ring_0 k) /\
    ring_pow k (D:A) p IN ring_carrier k /\
    ~(ring_pow k (D:A) p = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `w(ring_pow k (DE:A) p) = &p * w DE /\
    w(ring_pow k (D:A) p) = &p * w D`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "pow" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < w(DE:A) /\ &0 < &p` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "m" (MP_TAC o SPEC `DE:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN ASM_SIMP_TAC[PRIME_IMP_NZ]];
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [REMOVE_THEN "prod" (MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `w(P:A) = &0` ASSUME_TAC THENL
     [USE_THEN "v" (MP_TAC o SPEC `P:A`) THEN
      USE_THEN "m" (MP_TAC o SPEC `P:A`) THEN
      REMOVE_THEN "v" (K ALL_TAC) THEN REMOVE_THEN "m" (K ALL_TAC) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "divv" (MP_TAC o SPECL [`D:A`; `ring_pow k (DE:A) p`]) THEN
    USE_THEN "divm" (MP_TAC o SPECL [`D:A`; `ring_pow k (DE:A) p`]) THEN
    REMOVE_THEN "divv" (K ALL_TAC) THEN REMOVE_THEN "divm" (K ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    UNDISCH_TAC `w(D:A) + &4 * w(P:A) = &p * w(DE:A)` THEN
    UNDISCH_TAC `w(P:A) = &0` THEN REAL_ARITH_TAC;
    REMOVE_THEN "prod" (MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_pow k (P:A) (4 * p) IN ring_carrier k /\
      ~(ring_pow k P (4 * p) = ring_0 k) /\
      ring_pow k (DE:A) (p EXP 2 - 1) IN ring_carrier k /\
      ~(ring_pow k DE (p EXP 2 - 1) = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN `&(4 * p) * w(P:A) = &(p EXP 2 - 1) * w(DE:A)`
    ASSUME_TAC THENL
     [REMOVE_THEN "pow" (fun th ->
        MP_TAC(SPECL [`P:A`; `4 * (p:num)`] th) THEN
        MP_TAC(SPECL [`DE:A`; `(p:num) EXP 2 - 1`] th)) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
      USE_THEN "divv" (MP_TAC o SPECL
       [`ring_pow k (P:A) (4 * p)`; `ring_pow k (DE:A) (p EXP 2 - 1)`]) THEN
      USE_THEN "divm" (MP_TAC o SPECL
       [`ring_pow k (P:A) (4 * p)`; `ring_pow k (DE:A) (p EXP 2 - 1)`]) THEN
      REMOVE_THEN "divv" (K ALL_TAC) THEN REMOVE_THEN "divm" (K ALL_TAC) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&((p:num) EXP 2 - 1) = &p pow 2 - &1` SUBST_ALL_TAC THENL
     [SUBGOAL_THEN `1 <= (p:num) EXP 2` ASSUME_TAC THENL
       [REWRITE_TAC[ARITH_RULE `1 <= (n:num) <=> ~(n = 0)`; EXP_EQ_0] THEN
        ASM_SIMP_TAC[PRIME_IMP_NZ];
        ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; REAL_OF_NUM_POW]];
      ALL_TAC] THEN
    SUBGOAL_THEN `&p * w(D:A) = w(DE:A)` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`&(4 * p) * w(P:A) = (&p pow 2 - &1) * w(DE:A)`;
        `w(D:A) + &4 * w(P:A) = &p * w(DE:A)`] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN CONV_TAC REAL_RING;
      ALL_TAC] THEN
    USE_THEN "divv" (MP_TAC o SPECL [`ring_pow k (D:A) p`; `DE:A`]) THEN
    USE_THEN "divm" (MP_TAC o SPECL [`ring_pow k (D:A) p`; `DE:A`]) THEN
    REMOVE_THEN "divv" (K ALL_TAC) THEN REMOVE_THEN "divm" (K ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Velu quantities under the scaling (u,0,0,0): t_Q scales by u^-4       *)
(* and w_Q by u^-6.                                                          *)
(* ------------------------------------------------------------------------- *)

let JDS_SCALE_TQ_WQ = prove
 (`!f a1 a2 a3 a4 a6 u x y:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\
        u IN ring_carrier f /\ ~(u = ring_0 f)
        ==> ec_velu_tq(f,ring_div f a1 u,ring_div f a2 (ring_pow f u 2),
                       ring_div f a3 (ring_pow f u 3),
                       ring_div f a4 (ring_pow f u 4),
                       ring_div f a6 (ring_pow f u 6))
             (ring_div f x (ring_pow f u 2),ring_div f y (ring_pow f u 3)) =
            ring_div f (ec_velu_tq(f,a1,a2,a3,a4,a6) (x,y))
                       (ring_pow f u 4) /\
            ec_velu_wq(f,ring_div f a1 u,ring_div f a2 (ring_pow f u 2),
                       ring_div f a3 (ring_pow f u 3),
                       ring_div f a4 (ring_pow f u 4),
                       ring_div f a6 (ring_pow f u 6))
             (ring_div f x (ring_pow f u 2),ring_div f y (ring_pow f u 3)) =
            ring_div f (ec_velu_wq(f,a1,a2,a3,a4,a6) (x,y))
                       (ring_pow f u 6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_velu_tq; ec_velu_wq; ec_velu_uq; ec_vgx; ec_vgy] THEN
  CONJ_TAC THEN COV_RING_TAC);;

(* Cancelling a nonzero denominator.                                         *)

let JDS_DIV_RCANCEL = prove
 (`!f a b c:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ ~(c = ring_0 f) /\
        ring_div f a c = ring_div f b c
        ==> a = b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `c:A`] FIELD_DIV_RMUL) THEN
  MP_TAC(ISPECL [`f:A ring`; `b:A`; `c:A`] FIELD_DIV_RMUL) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* A sum over the image of a set of points under (x,y) |-> (x/u^2,y/u^3).    *)

let JDS_SUM_SCALE = prove
 (`!f (g:A#A->A) h u c s.
        field f /\ u IN ring_carrier f /\ ~(u = ring_0 f) /\
        c IN ring_carrier f /\ FINITE s /\
        (!p. p IN s ==> FST p IN ring_carrier f /\ SND p IN ring_carrier f) /\
        (!p. p IN s ==> h p IN ring_carrier f) /\
        (!x y. x IN ring_carrier f /\ y IN ring_carrier f
               ==> g(ring_div f x (ring_pow f u 2),
                     ring_div f y (ring_pow f u 3)) =
                   ring_div f (h(x,y)) c)
        ==> ring_sum f (IMAGE (\p. ring_div f (FST p) (ring_pow f u 2),
                                   ring_div f (SND p) (ring_pow f u 3)) s) g =
            ring_div f (ring_sum f s h) c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "s")
   (CONJUNCTS_THEN2 (LABEL_TAC "h") (LABEL_TAC "g")))))))) THEN
  SUBGOAL_THEN
   `~(ring_pow f u 2 = ring_0 f) /\ ~(ring_pow f (u:A) 3 = ring_0 f) /\
    ring_pow f u 2 IN ring_carrier f /\ ring_pow f (u:A) 3 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(x1:A) IN ring_carrier f /\ (y1:A) IN ring_carrier f /\
      (x2:A) IN ring_carrier f /\ (y2:A) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "s" (MP_TAC o SPEC `(x1:A,y1:A)`) THEN
      USE_THEN "s" (MP_TAC o SPEC `(x2:A,y2:A)`) THEN
      REWRITE_TAC[FST; SND] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC JDS_DIV_RCANCEL THENL
     [EXISTS_TAC `f:A ring` THEN EXISTS_TAC `ring_pow f (u:A) 2`;
      EXISTS_TAC `f:A ring` THEN EXISTS_TAC `ring_pow f (u:A) 3`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [ring_div] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_INV];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[FORALL_PAIR_THM; o_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "s" (MP_TAC o SPEC `(x:A,y:A)`) THEN
    REWRITE_TAC[FST; SND] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "g" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ring_div]);;

(* The coefficients of the quotient under the scaling.                       *)

let JDS_SCALE_COEFFS = prove
 (`!f a1 a2 a3 a4 a6 u t w:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        t IN ring_carrier f /\ w IN ring_carrier f /\
        u IN ring_carrier f /\ ~(u = ring_0 f)
        ==> ring_sub f (ring_div f a4 (ring_pow f u 4))
             (ring_mul f (ring_of_num f 5) (ring_div f t (ring_pow f u 4))) =
            ring_div f (ring_sub f a4 (ring_mul f (ring_of_num f 5) t))
                       (ring_pow f u 4) /\
            ring_sub f
             (ring_sub f (ring_div f a6 (ring_pow f u 6))
               (ring_mul f
                 (ec_b2(f,ring_div f a1 u,ring_div f a2 (ring_pow f u 2),
                        ring_div f a3 (ring_pow f u 3),
                        ring_div f a4 (ring_pow f u 4),
                        ring_div f a6 (ring_pow f u 6)))
                 (ring_div f t (ring_pow f u 4))))
             (ring_mul f (ring_of_num f 7) (ring_div f w (ring_pow f u 6))) =
            ring_div f
             (ring_sub f
               (ring_sub f a6 (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) t))
               (ring_mul f (ring_of_num f 7) w))
             (ring_pow f u 6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_b2] THEN
  CONJ_TAC THEN COV_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Velu quotient of the scaled curve by the scaled points is the         *)
(* scaled Velu quotient.                                                     *)
(* ------------------------------------------------------------------------- *)

let JDS_VELU_QUOTIENT_SCALE = prove
 (`!f a1 a2 a3 a4 a6 u:A s.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ ~(u = ring_0 f) /\ FINITE s /\
        (!p. p IN s ==> FST p IN ring_carrier f /\ SND p IN ring_carrier f)
        ==> ec_velu_quotient
             (ec_cov(f,a1,a2,a3,a4,a6) (u,ring_0 f,ring_0 f,ring_0 f))
             (IMAGE (\p. ring_div f (FST p) (ring_pow f u 2),
                         ring_div f (SND p) (ring_pow f u 3)) s) =
            ec_cov(ec_velu_quotient(f,a1,a2,a3,a4,a6) s)
                  (u,ring_0 f,ring_0 f,ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[EC_COV_SCALE] THEN REWRITE_TAC[ec_velu_quotient] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) EC_COV_SCALE o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_b2] THEN
    CONJ_TAC THEN RING_CARRIER_TAC THEN REWRITE_TAC[RING_SUM];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`;
    `ec_velu_tq(f,ring_div f a1 u,ring_div f a2 (ring_pow f u 2),
                ring_div f a3 (ring_pow f u 3),ring_div f a4 (ring_pow f u 4),
                ring_div f a6 (ring_pow f (u:A) 6))`;
    `ec_velu_tq(f:A ring,a1,a2,a3,a4,a6)`; `u:A`; `ring_pow f (u:A) 4`;
    `s:A#A->bool`] JDS_SUM_SCALE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; JDS_SCALE_TQ_WQ] THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(x:A,y:A)`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
    REWRITE_TAC[ec_velu_tq; ec_vgx; ec_vgy] THEN RING_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`;
    `ec_velu_wq(f,ring_div f a1 u,ring_div f a2 (ring_pow f u 2),
                ring_div f a3 (ring_pow f u 3),ring_div f a4 (ring_pow f u 4),
                ring_div f a6 (ring_pow f (u:A) 6))`;
    `ec_velu_wq(f:A ring,a1,a2,a3,a4,a6)`; `u:A`; `ring_pow f (u:A) 6`;
    `s:A#A->bool`] JDS_SUM_SCALE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; JDS_SCALE_TQ_WQ] THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(x:A,y:A)`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
    REWRITE_TAC[ec_velu_wq; ec_velu_tq; ec_velu_uq; ec_vgx; ec_vgy] THEN
    RING_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[PAIR_EQ] THEN MATCH_MP_TAC JDS_SCALE_COEFFS THEN
  ASM_REWRITE_TAC[RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* The summing set of the scaled curve at the scaled point is the image of   *)
(* the summing set.                                                          *)
(* ------------------------------------------------------------------------- *)

let JDS_SUMMING_SET_ALT = prove
 (`!E (q:(A#A)option) n.
        ec_summing_set E q n =
        IMAGE (\j. ec_coords(group_pow (ec_group E) q j)) (1..n)`,
  REWRITE_TAC[FORALL_PAIR_THM; ec_summing_set]);;

let JDS_SUMMING_SET_SCALE = prove
 (`!f a1 a2 a3 a4 a6 u:A q n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        u IN ring_carrier f /\ ~(u = ring_0 f) /\
        q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) q = 2 * n + 1
        ==> ec_summing_set
             (ec_cov(f,a1,a2,a3,a4,a6) (u,ring_0 f,ring_0 f,ring_0 f))
             (ec_cov_point f (u,ring_0 f,ring_0 f,ring_0 f) q) n =
            IMAGE (\p. ring_div f (FST p) (ring_pow f u 2),
                       ring_div f (SND p) (ring_pow f u 3))
                  (ec_summing_set(f,a1,a2,a3,a4,a6) q n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`]
    EC_COV_GROUP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] VLA_EC_CYCLIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mul" o last o CONJUNCTS) THEN
  REWRITE_TAC[JDS_SUMMING_SET_ALT; GSYM IMAGE_o] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x. x IN s ==> (f:num->A#A) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  MP_TAC(ISPECL
   [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_group(ec_cov(f:A ring,a1,a2,a3,a4,a6)
                (u,ring_0 f,ring_0 f,ring_0 f))`;
    `ec_cov_point (f:A ring) (u,ring_0 f,ring_0 f,ring_0 f)`]
   GROUP_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`q:(A#A)option`; `j:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REMOVE_THEN "mul" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    MP_TAC)) THEN
  SPEC_TAC(`group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) q j`,
           `P:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
              ec_curve] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ec_cov_point; ec_coords; RING_SUB_RZERO; RING_MUL_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* For R in E[p] outside a subgroup g of order p, the image of R generates   *)
(* the kernel of the dual isogeny, so the quotient by it has the             *)
(* j-invariant of E (EC_VELU_DUAL_REVERSE).                                  *)
(* ------------------------------------------------------------------------- *)

let JDS_DUAL_KERNEL_JINV = prove
 (`!f a1 a2 a3 a4 a6:A g p R.
        algebraically_closed_field f /\ ring_char f = 0 /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        prime p /\ CARD g = p /\
        R IN ec_tors(f,a1,a2,a3,a4,a6) p /\ ~(R IN g)
        ==> ec_velu_map(f,a1,a2,a3,a4,a6) g R IN
            group_carrier(ec_group(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
            group_element_order (ec_group(ec_velu(f,a1,a2,a3,a4,a6) g))
              (ec_velu_map(f,a1,a2,a3,a4,a6) g R) = p /\
            ec_jinv(ec_velu(ec_velu(f,a1,a2,a3,a4,a6) g)
                     (group_carrier
                       (subgroup_generated
                         (ec_group(ec_velu(f,a1,a2,a3,a4,a6) g))
                         {ec_velu_map(f,a1,a2,a3,a4,a6) g R}))) =
            ec_jinv(f,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(ring_char (f:A ring) divides CARD(g:(A#A)option->bool))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ASM_SIMP_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  UNDISCH_TAC `R IN ec_tors(f:A ring,a1,a2,a3,a4,a6) p` THEN
  REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] FGF_VELU_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_MAP_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `R:(A#A)option`] VELU_MAP_CURVE) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `R:(A#A)option`] VELU_MAP_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `group_pow (ec_group(ec_velu(f,a1,a2,a3,a4,a6) g))
      (ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g R) p = NONE`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
      `ec_group(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
      `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g`] GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`R:(A#A)option`; `p:num`]) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `group_homomorphism
       (ec_group(f:A ring,a1,a2,a3,a4,a6),
        ec_group(ec_velu(f,a1,a2,a3,a4,a6) g))
       (ec_velu_map(f,a1,a2,a3,a4,a6) g)` THEN
    REWRITE_TAC[group_homomorphism] THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `T0 = ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g R` THEN
  SUBGOAL_THEN
   `(T0:(A#A)option) IN
    group_carrier(ec_group(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
    group_element_order (ec_group(ec_velu(f,a1,a2,a3,a4,a6) g)) T0 = p`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[IN]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`ec_group(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
                   `T0:(A#A)option`; `p:num`]
      GROUP_ELEMENT_ORDER_UNIQUE_PRIME) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_DUAL_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_DUAL_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `R:(A#A)option` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_DUAL_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [group_epimorphism]) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated
      (ec_group(ec_velu(f,a1,a2,a3,a4,a6) g)) {T0}) =
    {q | ec_curve(ec_velu(f:A ring,a1,a2,a3,a4,a6) g) q /\
         ec_velu_dual(f,a1,a2,a3,a4,a6) g q = NONE}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN CONJ_TAC THENL
       [REWRITE_TAC[SING_SUBSET; IN_ELIM_THM] THEN
        UNDISCH_TAC
         `(T0:(A#A)option) IN
          group_carrier(ec_group(ec_velu(f,a1,a2,a3,a4,a6) g))` THEN
        ASM_REWRITE_TAC[IN];
        MP_TAC(ISPECL
         [`ec_group(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
          `ec_group(f:A ring,a1,a2,a3,a4,a6)`;
          `ec_velu_dual(f:A ring,a1,a2,a3,a4,a6) g`]
         SUBGROUP_GROUP_KERNEL) THEN
        ASM_REWRITE_TAC[group_kernel] THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN REWRITE_TAC[IN]];
      MP_TAC(ISPECL [`ec_group(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
                     `T0:(A#A)option`] FINITE_CYCLIC_SUBGROUP_ORDER) THEN
      MP_TAC(ISPECL [`ec_group(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
                     `T0:(A#A)option`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] EC_VELU_DUAL_REVERSE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* The j-invariant and the base field of a Velu quotient.                    *)

let JDS_JINV_ALT = prove
 (`!E:(A ring#A#A#A#A#A).
        ec_jinv E =
        ring_div (FST E) (ring_pow (FST E) (ec_c4 E) 3) (ec_disc E)`,
  REWRITE_TAC[FORALL_PAIR_THM; ec_jinv; FST]);;

let JDS_VELU_QUOTIENT_FST = prove
 (`!f a1 a2 a3 a4 a6:A s.
        FST(ec_velu_quotient(f,a1,a2,a3,a4,a6) s) = f`,
  REWRITE_TAC[ec_velu_quotient; FST]);;

(* ------------------------------------------------------------------------- *)
(* For Q in E_0 and T in E[p] outside <Q>, the image of T in the             *)
(* rescaled quotient W' is outside E'_0. Otherwise T' = phi(T) has order     *)
(* p in E'_0, so the quotient E'' of W' by <T'> has Delta''/Delta'^p a       *)
(* unit; Delta' = Delta(E/<Q>)/u^12 with Delta(E/<Q>)/Delta^p a unit; c4     *)
(* of E and E'' are units; j(E'') = j(E) (scaling, kernel of the dual,       *)
(* EC_VELU_DUAL_REVERSE). So w(Delta) = p^2 w(Delta) with w(Delta) > 0.      *)
(* ------------------------------------------------------------------------- *)

let EC_VELU_TORSION_IMAGE_NOT_ZERO_COMPONENT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p Q B1 B2 B3 B4 B6 u q v m T.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6)) Q = p /\
        u IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov
         (ec_velu_quotient (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
           (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
             Q ((p - 1) DIV 2)))
         (u,ring_0 k,ring_0 k,ring_0 k) =
        (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
         ring_of_int k B4,ring_of_int k B6) /\
        prime q /\ ~(q = p) /\
        (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        (&q:int) divides ec_disc(integer_ring,B1,B2,B3,B4,B6) /\
        ~((&q:int) divides ec_c4(integer_ring,B1,B2,B3,B4,B6)) /\
        valuation_lies_over k (v,m) q /\ u IN v /\ ~(u IN m) /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) Q /\
        T IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) p /\
        ~(T IN group_carrier
               (subgroup_generated
                 (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6)) {Q}))
        ==> ~ec_zero_component k (v,m) (B1,B2,B3,B4,B6)
              (ec_cov_point k (u,ring_0 k,ring_0 k,ring_0 k)
                (ec_velu_map (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6)
                  (group_carrier
                    (subgroup_generated
                      (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6)) {Q})) T))`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`;
    `Q:(A#A)option`; `B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
    `u:A`; `q:num`; `v:A->bool`; `m:A->bool`; `R:(A#A)option`] THEN
  DISCH_THEN(VMU_LABEL_TAC
   [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "cov"; ""; ""; ""; ""; ""; "";
    ""; ""; ""; ""; ""; ""]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(p:num = q)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(q:num = p)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(VMU_LABEL_TAC [""; ""; ""; ""; ""; ""; "g1"; "g2"; "g3"; "g4"])
  THEN
  MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC)) ["g1"; "g2"; "g3"; "g4"] THEN
  SUBGOAL_THEN
   `ring_of_int k B1 IN ring_carrier k /\ ring_of_int k B2 IN ring_carrier k /\
    ring_of_int k B3 IN ring_carrier k /\ ring_of_int k B4 IN ring_carrier k /\
    ring_of_int (k:A ring) B6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
  MP_TAC(SPEC `p:num` SSC_ODD_PRIME) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `Q:(A#A)option`; `(p - 1) DIV 2`]
    VLA_EC_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)`;
                 `Q:(A#A)option`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `Q:(A#A)option`; `(p - 1) DIV 2`]
    EC_VELU_QUOTIENT_SUMMING_SET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`;
                 `ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int (k:A ring) A6)
                   Q ((p - 1) DIV 2)`]
    (ISPEC `k:A ring` VMU_QUOTIENT_TUPLE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e4:A` (X_CHOOSE_THEN `e6:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `Q:(A#A)option`; `(p - 1) DIV 2`]
    EC_VELU_QUOTIENT_DISC_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  REMOVE_THEN "cov" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "cov") THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`;
                 `group_carrier
                   (subgroup_generated
                     (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int (k:A ring) A6)) {Q})`;
                 `p:num`; `R:(A#A)option`] JDS_DUAL_KERNEL_JINV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC
   `T0 = ec_velu_map (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
          (group_carrier
            (subgroup_generated
              (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int (k:A ring) A6)) {Q})) R` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "j3"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `e4:A`; `e6:A`; `u:A`;
                 `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`]
    EC_COV_GROUP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_TAC THEN
  ABBREV_TAC
   `T1 = ec_cov_point k (u,ring_0 k,ring_0 k,ring_0 k) (T0:(A#A)option)` THEN
  SUBGOAL_THEN
   `(T1:(A#A)option) IN
    group_carrier (ec_group (k,ring_of_int k B1,ring_of_int k B2,
                             ring_of_int k B3,ring_of_int k B4,
                             ring_of_int k B6)) /\
    group_element_order (ec_group (k,ring_of_int k B1,ring_of_int k B2,
                                   ring_of_int k B3,ring_of_int k B4,
                                   ring_of_int k B6)) T1 = p`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "T1" THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism] o
        MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`ec_cov_point k (u,ring_0 k,ring_0 k,ring_0 k):
         (A#A)option->(A#A)option`;
        `ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                  ring_of_int k A3,e4,e6)`;
        `ec_group(k:A ring,ring_of_int k B1,ring_of_int k B2,
                  ring_of_int k B3,ring_of_int k B4,ring_of_int k B6)`;
        `T0:(A#A)option`] GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_MONOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,e4,e6)
    IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_int k (ec_disc(integer_ring,B1,B2,B3,B4,B6)) =
    ring_div k (ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        e4,e6))
               (ring_pow (k:A ring) u 12)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM GXA_EC_DISC_INT_EQ] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `e4:A`; `e6:A`; `u:A`;
                   `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`]
      EC_COV_INVARIANTS) THEN
    ASM_REWRITE_TAC[RING_0] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(integer_ring,B1,B2,B3,B4,B6) = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_of_int k (ec_disc(integer_ring,B1,B2,B3,B4,B6)) =
      ring_div k (ec_disc(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,e4,e6))
                 (ring_pow k (u:A) 12)` THEN
    ASM_REWRITE_TAC[RING_OF_INT_0] THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
    ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
              ring_of_int k B4,ring_of_int k B6) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GXA_EC_DISC_INT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `Q:(A#A)option`] EC_VELU_DISC_UNIT_MULTIPLICATIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "r1v") (LABEL_TAC "r1m")) THEN
  MP_TAC(ISPECL [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`;
                 `B6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `T1:(A#A)option`] EC_VELU_DISC_UNIT_MULTIPLICATIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "r2v") (LABEL_TAC "r2m")) THEN
  MP_TAC(ISPECL [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`;
                 `B6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `T1:(A#A)option`] EC_VELU_C4_MULTIPLICATIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c3v") (LABEL_TAC "c3m")) THEN
  SUBGOAL_THEN
   `ec_jinv(ec_velu_quotient (k,ring_of_int k B1,ring_of_int k B2,
                              ring_of_int k B3,ring_of_int k B4,
                              ring_of_int k B6)
             (ec_summing_set (k,ring_of_int k B1,ring_of_int k B2,
                              ring_of_int k B3,ring_of_int k B4,
                              ring_of_int k B6) T1 ((p - 1) DIV 2))) =
    ec_jinv(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int (k:A ring) A6)`
  ASSUME_TAC THENL
   [REMOVE_THEN "cov" (SUBST1_TAC o SYM) THEN EXPAND_TAC "T1" THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `e4:A`; `e6:A`; `u:A`;
                   `T0:(A#A)option`; `(p - 1) DIV 2`]
      JDS_SUMMING_SET_SCALE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `e4:A`; `e6:A`; `T0:(A#A)option`;
                   `(p - 1) DIV 2`] VLA_SUMMING_SET_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `e4:A`; `e6:A`; `u:A`;
                   `ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,e4,e6)
                      (T0:(A#A)option) ((p - 1) DIV 2)`]
      JDS_VELU_QUOTIENT_SCALE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `e4:A`; `e6:A`; `T0:(A#A)option`;
                   `(p - 1) DIV 2`] EC_VELU_QUOTIENT_SUMMING_SET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `e4:A`; `e6:A`;
                   `ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,e4,e6)
                      (T0:(A#A)option) ((p - 1) DIV 2)`]
      (ISPEC `k:A ring` VMU_QUOTIENT_TUPLE)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f4:A` (X_CHOOSE_THEN `f6:A`
      STRIP_ASSUME_TAC)) THEN
    REMOVE_THEN "j3" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `e4:A`; `e6:A`; `T0:(A#A)option`;
                   `(p - 1) DIV 2`] EC_VELU_QUOTIENT_DISC_NZ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `f4:A`; `f6:A`; `u:A`;
                   `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`] EC_COV_JINV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[JDS_JINV_ALT; JDS_VELU_QUOTIENT_FST; FST; ZCC_INT_INVARIANTS;
              GXA_EC_DISC_INT_EQ] THEN
  DISCH_THEN(LABEL_TAC "jeq") THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(VMU_LABEL_TAC [""; ""; "intm"]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)) IN ring_carrier k /\
    ~(ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)) = ring_0 k) /\
    ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)) IN m /\
    ring_of_int k (ec_c4(integer_ring,A1,A2,A3,A4,A6)) IN ring_carrier k /\
    ring_of_int k (ec_c4(integer_ring,A1,A2,A3,A4,A6)) IN v /\
    ~(ring_of_int (k:A ring) (ec_c4(integer_ring,A1,A2,A3,A4,A6)) IN m)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_INT; RING_OF_INT_EQ_0_CHAR_0; IN_SUBRING_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_disc(ec_velu_quotient (k,ring_of_int k B1,ring_of_int k B2,
                              ring_of_int k B3,ring_of_int k B4,
                              ring_of_int k B6)
             (ec_summing_set (k,ring_of_int k B1,ring_of_int k B2,
                              ring_of_int k B3,ring_of_int k B4,
                              ring_of_int k B6) T1 ((p - 1) DIV 2)))
    IN ring_carrier k /\
    ~(ec_disc(ec_velu_quotient (k,ring_of_int k B1,ring_of_int k B2,
                                ring_of_int k B3,ring_of_int k B4,
                                ring_of_int k B6)
               (ec_summing_set (k,ring_of_int k B1,ring_of_int k B2,
                                ring_of_int k B3,ring_of_int k B4,
                                ring_of_int k B6) T1 ((p - 1) DIV 2))) =
      ring_0 (k:A ring)) /\
    ec_c4(ec_velu_quotient (k,ring_of_int k B1,ring_of_int k B2,
                            ring_of_int k B3,ring_of_int k B4,
                            ring_of_int k B6)
           (ec_summing_set (k,ring_of_int k B1,ring_of_int k B2,
                            ring_of_int k B3,ring_of_int k B4,
                            ring_of_int k B6) T1 ((p - 1) DIV 2)))
    IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ec_velu_quotient; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
      RING_CARRIER_TAC THEN REWRITE_TAC[RING_SUM];
      MATCH_MP_TAC EC_VELU_QUOTIENT_DISC_NZ THEN ASM_REWRITE_TAC[];
      USE_THEN "c3v" MP_TAC THEN
      UNDISCH_TAC `v SUBSET ring_carrier (k:A ring)` THEN SET_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `DA = ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)):A` THEN
  ABBREV_TAC `CA = ring_of_int k (ec_c4(integer_ring,A1,A2,A3,A4,A6)):A` THEN
  ABBREV_TAC
   `D1 = ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 e4,e6):A` THEN
  ABBREV_TAC
   `D3 = ec_disc(ec_velu_quotient (k,ring_of_int k B1,ring_of_int k B2,
                                   ring_of_int k B3,ring_of_int k B4,
                                   ring_of_int k B6)
                  (ec_summing_set (k,ring_of_int k B1,ring_of_int k B2,
                                   ring_of_int k B3,ring_of_int k B4,
                                   ring_of_int k B6) T1 ((p - 1) DIV 2))):A`
  THEN
  ABBREV_TAC
   `C3 = ec_c4(ec_velu_quotient (k,ring_of_int k B1,ring_of_int k B2,
                                 ring_of_int k B3,ring_of_int k B4,
                                 ring_of_int k B6)
                (ec_summing_set (k,ring_of_int k B1,ring_of_int k B2,
                                 ring_of_int k B3,ring_of_int k B4,
                                 ring_of_int k B6) T1 ((p - 1) DIV 2))):A`
  THEN
  SUBGOAL_THEN `~(CA = ring_0 (k:A ring)) /\ ~(C3 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `~((CA:A) IN m)`; USE_THEN "c3m" MP_TAC] THEN
    UNDISCH_TAC `ring_0 (k:A ring) IN m` THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k (DA:A) p IN ring_carrier k /\ ~(ring_pow k DA p = ring_0 k) /\
    ring_pow k u 12 IN ring_carrier k /\ ~(ring_pow k (u:A) 12 = ring_0 k) /\
    ring_div k D1 (ring_pow k u 12) IN ring_carrier k /\
    ~(ring_div k (D1:A) (ring_pow k u 12) = ring_0 k) /\
    ring_pow k (ring_div k D1 (ring_pow k u 12)) p IN ring_carrier k /\
    ~(ring_pow k (ring_div k (D1:A) (ring_pow k u 12)) p = ring_0 k) /\
    ring_pow k (C3:A) 3 IN ring_carrier k /\ ~(ring_pow k C3 3 = ring_0 k) /\
    ring_pow k (CA:A) 3 IN ring_carrier k /\ ~(ring_pow k CA 3 = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_DIV; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; FIELD_DIV_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`] MRE_VAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` (VMU_LABEL_TAC ["mul"; "v"; "m"; ""]))
  THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(VMU_LABEL_TAC ["pow"; "div"; "divv"; "divm"]) THEN
  SUBGOAL_THEN `&0 < (w:A->real) DA` ASSUME_TAC THENL
   [REMOVE_THEN "m" (MP_TAC o SPEC `DA:A`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier k /\ ~(x = ring_0 k) /\ x IN v /\ ~(x IN m)
        ==> (w:A->real) x = &0`
  (LABEL_TAC "unit") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "v" (MP_TAC o SPEC `x:A`) THEN
    USE_THEN "m" (MP_TAC o SPEC `x:A`) THEN
    REMOVE_THEN "v" (K ALL_TAC) THEN REMOVE_THEN "m" (K ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
          ~(x = ring_0 k) /\ ~(y = ring_0 k) /\
          ring_div k x y IN v /\ ~(ring_div k x y IN m)
          ==> (w:A->real) x = w y`
  (LABEL_TAC "ratio") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "divv" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
    USE_THEN "divm" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
    REMOVE_THEN "divv" (K ALL_TAC) THEN REMOVE_THEN "divm" (K ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:A->real) u = &0` ASSUME_TAC THENL
   [USE_THEN "unit" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(w:A->real) D1 = &p * w DA` ASSUME_TAC THENL
   [USE_THEN "ratio" (MP_TAC o SPECL [`D1:A`; `ring_pow k (DA:A) p`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pow" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:A->real) D3 = &p * (w D1 - &12 * w u)` ASSUME_TAC THENL
   [USE_THEN "ratio" (MP_TAC o SPECL
     [`D3:A`; `ring_pow k (ring_div k (D1:A) (ring_pow k u 12)) p`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `(w:A->real)(ring_pow k (ring_div k D1 (ring_pow k u 12)) p) =
      &p * w(ring_div k D1 (ring_pow k u 12))`
    SUBST1_TAC THENL
     [USE_THEN "pow" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(w:A->real)(ring_div k D1 (ring_pow k u 12)) =
      w D1 - w(ring_pow k u 12)`
    SUBST1_TAC THENL
     [USE_THEN "div" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(w:A->real)(ring_pow k u 12) = &12 * w u` SUBST1_TAC THENL
     [USE_THEN "pow" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REFL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:A->real) D3 = w DA` ASSUME_TAC THENL
   [REMOVE_THEN "jeq" (MP_TAC o AP_TERM `w:A->real`) THEN
    USE_THEN "div" (fun th ->
      MP_TAC(SPECL [`ring_pow k (C3:A) 3`; `D3:A`] th) THEN
      MP_TAC(SPECL [`ring_pow k (CA:A) 3`; `DA:A`] th)) THEN
    USE_THEN "pow" (fun th ->
      MP_TAC(SPECL [`C3:A`; `3`] th) THEN MP_TAC(SPECL [`CA:A`; `3`] th)) THEN
    USE_THEN "unit" (fun th ->
      MP_TAC(SPEC `C3:A` th) THEN MP_TAC(SPEC `CA:A` th)) THEN
    REMOVE_THEN "div" (K ALL_TAC) THEN REMOVE_THEN "pow" (K ALL_TAC) THEN
    REMOVE_THEN "unit" (K ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:A->real) DA = &p * (&p * w DA)` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(w:A->real) D1 = &p * w DA`;
      `(w:A->real) D3 = &p * (w D1 - &12 * w u)`;
      `(w:A->real) u = &0`; `(w:A->real) D3 = w DA`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH
   `(z:real) = a * (b * z) <=> (a * b) * z = &1 * z`] THEN
  REWRITE_TAC[REAL_EQ_MUL_RCANCEL; REAL_OF_NUM_MUL; REAL_OF_NUM_EQ;
              MULT_EQ_1] THEN
  STRIP_TAC THENL
   [UNDISCH_TAC `prime p` THEN ASM_REWRITE_TAC[PRIME_1];
    UNDISCH_TAC `&0 < (w:A->real) DA` THEN ASM_REWRITE_TAC[REAL_LT_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The zero component of the Velu quotient.                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Part 1: the Velu map at a point outside <q> is given by the coordinates   *)
(* ec_velu_xs, ec_velu_ys over the summing set.                              *)
(* ------------------------------------------------------------------------- *)

let VCO_VELU_MAP_SOME = prove
 (`!f a1 a2 a3 a4 a6:A q n x y.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) q = 2 * n + 1 /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ~(SOME(x,y) IN
          group_carrier(subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q}))
        ==> ec_velu_map(f,a1,a2,a3,a4,a6)
              (group_carrier
                (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q}))
              (SOME(x,y)) =
            SOME(ec_velu_xs(f,a1,a2,a3,a4,a6)
                   (ec_summing_set(f,a1,a2,a3,a4,a6) q n) x,
                 ec_velu_ys(f,a1,a2,a3,a4,a6)
                   (ec_summing_set(f,a1,a2,a3,a4,a6) q n) x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] VLA_EC_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] VLA_SUMMING_SET_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sfacts")) THEN
  SUBGOAL_THEN
   `!p. p IN ec_summing_set(f,a1,a2,a3,a4,a6) q n ==> ~((x:A) = FST p)`
  (LABEL_TAC "xhyp") THENL
   [X_GEN_TAC `p:A#A` THEN DISCH_TAC THEN DISCH_TAC THEN
    USE_THEN "sfacts" (MP_TAC o SPEC `p:A#A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `SOME(p:A#A)`; `SOME(x:A,y:A)`] VLB_SAME_X) THEN
    ASM_REWRITE_TAC[option_DISTINCT; ec_coords; FST] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      CONJUNCT2) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    STRIP_TAC THENL
     [UNDISCH_TAC
       `~(SOME(x:A,y:A) IN
          group_carrier(subgroup_generated (ec_group(f,a1,a2,a3,a4,a6))
                          {q}))` THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `~(SOME(x:A,y:A) IN
          group_carrier(subgroup_generated (ec_group(f,a1,a2,a3,a4,a6))
                          {q}))` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GROUP_INV_SUBGROUP THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_velu_map] THEN
  SUBGOAL_THEN
   `!r. r IN group_carrier(subgroup_generated
                (ec_group(f:A ring,a1,a2,a3,a4,a6)) {q}) /\ ~(r = NONE)
        ==> FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) (SOME(x,y)) r)) IN
            ring_carrier f /\
            SND(ec_coords(ec_add(f,a1,a2,a3,a4,a6) (SOME(x,y)) r)) IN
            ring_carrier f /\
            FST(ec_coords r) IN ring_carrier f /\
            SND(ec_coords r) IN ring_carrier f`
  (LABEL_TAC "acar") THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC VLA_ADD_COORDS THEN
    EXISTS_TAC `group_carrier(subgroup_generated
                  (ec_group(f:A ring,a1,a2,a3,a4,a6)) {q})` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_px(f,a1,a2,a3,a4,a6)
      (group_carrier(subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q}))
      (SOME(x,y)) =
    ec_velu_xs(f,a1,a2,a3,a4,a6) (ec_summing_set(f,a1,a2,a3,a4,a6) q n)
      (x:A)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ec_velu_px; ec_velu_xs; ec_coords; FST] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `q:(A#A)option`; `n:num`;
                   `\r. ring_sub f
                         (FST(ec_coords(ec_add(f:A ring,a1,a2,a3,a4,a6)
                                          (SOME(x,y)) r)))
                         (FST(ec_coords r))`]
      VLA_SUM_PAIRS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:(A#A)option` THEN STRIP_TAC THEN
      USE_THEN "acar" (MP_TAC o SPEC `r:(A#A)option`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      REWRITE_TAC[] THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`xp:A`; `yp:A`] THEN DISCH_TAC THEN
    USE_THEN "sfacts" (MP_TAC o SPEC `(xp:A,yp:A)`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND] THEN STRIP_TAC] THEN
    USE_THEN "xhyp" (MP_TAC o SPEC `(xp:A,yp:A)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[FST] THEN DISCH_TAC] THEN
    REWRITE_TAC[FST; SND; ec_coords] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`; `xp:A`; `yp:A`] VLA_ORBIT_XY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_py(f,a1,a2,a3,a4,a6)
      (group_carrier(subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q}))
      (SOME(x,y)) =
    ec_velu_ys(f,a1,a2,a3,a4,a6) (ec_summing_set(f,a1,a2,a3,a4,a6) q n)
      (x:A) y`
  SUBST1_TAC THENL
   [REWRITE_TAC[ec_velu_py; ec_velu_ys; ec_coords; SND] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `q:(A#A)option`; `n:num`;
                   `\r. ring_sub f
                         (SND(ec_coords(ec_add(f:A ring,a1,a2,a3,a4,a6)
                                          (SOME(x,y)) r)))
                         (SND(ec_coords r))`]
      VLA_SUM_PAIRS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:(A#A)option` THEN STRIP_TAC THEN
      USE_THEN "acar" (MP_TAC o SPEC `r:(A#A)option`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      REWRITE_TAC[] THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [ring_sub] THEN AP_TERM_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_NEG o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`xp:A`; `yp:A`] THEN DISCH_TAC THEN
      USE_THEN "sfacts" (MP_TAC o SPEC `(xp:A,yp:A)`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND] THEN STRIP_TAC] THEN
      REWRITE_TAC[FST; SND; ec_velu_tq; ec_velu_uq; ec_vgx; ec_vgy] THEN
      RING_CARRIER_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`xp:A`; `yp:A`] THEN DISCH_TAC THEN
    USE_THEN "sfacts" (MP_TAC o SPEC `(xp:A,yp:A)`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND] THEN STRIP_TAC] THEN
    USE_THEN "xhyp" (MP_TAC o SPEC `(xp:A,yp:A)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[FST] THEN DISCH_TAC] THEN
    REWRITE_TAC[FST; SND; ec_coords] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`; `xp:A`; `yp:A`] VLA_ORBIT_XY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])];
    ALL_TAC] THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: the counting argument in an abstract abelian group G with         *)
(* subgroups Z0 (E_0), K (<Q>, killed by p) and H (the preimage of E'_0):    *)
(* lifting, the l-torsion and the p cases and the torsion of G/Z0 give       *)
(* H = Z0 + K.                                                               *)
(* ------------------------------------------------------------------------- *)

let VCO_GROUP_IDS = prove
 (`!G (x:A) y z.
        x IN group_carrier G /\ y IN group_carrier G /\ z IN group_carrier G
        ==> group_mul G (group_inv G (group_mul G x (group_inv G y))) x = y /\
            group_mul G (group_mul G x (group_inv G y)) y = x /\
            group_mul G (group_mul G x (group_inv G y))
                        (group_mul G y (group_inv G z)) =
            group_mul G x (group_inv G z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN GROUP_TAC);;

let VCO_ABSTRACT = prove
 (`!G (Z0:A->bool) K H p.
        abelian_group G /\ prime p /\
        Z0 subgroup_of G /\ K subgroup_of G /\ H subgroup_of G /\
        Z0 SUBSET H /\ K SUBSET H /\
        (!R. R IN K ==> group_pow G R p = group_id G) /\
        (!n S. ~(n = 0) /\ S IN group_carrier G /\ group_pow G S n IN Z0
               ==> ?U. U IN group_carrier G /\ group_pow G U n = group_id G /\
                       group_mul G S (group_inv G U) IN Z0) /\
        (!l W. prime l /\ ~(l = p) /\ W IN H /\
               group_pow G W l = group_id G
               ==> W IN Z0) /\
        (!U R. U IN H /\ R IN K /\
               group_mul G (group_pow G U p) (group_inv G R) IN Z0
               ==> ?R'. R' IN K /\ group_mul G U (group_inv G R') IN Z0) /\
        (!S. S IN group_carrier G ==> ?n. ~(n = 0) /\ group_pow G S n IN Z0)
        ==> !S. S IN H ==> ?R. R IN K /\ group_mul G S (group_inv G R) IN Z0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "kp")
   (CONJUNCTS_THEN2 (LABEL_TAC "lift") (CONJUNCTS_THEN2 (LABEL_TAC "tl")
   (CONJUNCTS_THEN2 (LABEL_TAC "tp") (LABEL_TAC "fin")))))))))))) THEN
  SUBGOAL_THEN
   `!x:A. (x IN Z0 ==> x IN group_carrier G) /\
          (x IN K ==> x IN group_carrier G) /\
          (x IN H ==> x IN group_carrier G)`
  (LABEL_TAC "car") THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[subgroup_of; SUBSET]) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. x IN H /\ y IN H ==> group_mul G x (group_inv G y) IN H`
  (LABEL_TAC "hdiv") THENL
   [UNDISCH_TAC `(H:A->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. x IN H /\ y IN H ==> group_mul G (group_inv G x) y IN H`
  (LABEL_TAC "hdiv2") THENL
   [UNDISCH_TAC `(H:A->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. x IN Z0 /\ y IN Z0 ==> group_mul G x y IN Z0`
  (LABEL_TAC "zmul") THENL
   [UNDISCH_TAC `(Z0:A->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n U. ~(n = 0) /\ U IN H /\ group_pow G U n = group_id G
          ==> ?R. R IN K /\ group_mul G U (group_inv G R) IN (Z0:A->bool)`
  (LABEL_TAC "tors") THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
    DISCH_THEN(LABEL_TAC "ih") THEN X_GEN_TAC `U:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(U:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `n = 1` THENL
     [EXISTS_TAC `group_id G:A` THEN
      UNDISCH_TAC `group_pow G (U:A) n = group_id G` THEN
      ASM_SIMP_TAC[GROUP_POW_1; GROUP_INV_ID; GROUP_MUL_RID] THEN
      DISCH_TAC THEN
      UNDISCH_TAC `(K:A->bool) subgroup_of G` THEN
      UNDISCH_TAC `(Z0:A->bool) subgroup_of G` THEN
      SIMP_TAC[subgroup_of];
      ALL_TAC] THEN
    MP_TAC(ISPEC `n:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num` (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `n':num` SUBST_ALL_TAC o REWRITE_RULE[divides]))) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    SUBGOAL_THEN `~(n' = 0) /\ n' < l * n'` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~(l * n' = 0)` THEN
      REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ARITH_RULE `1 * n' < l * n' ==> n' < l * (n':num)`) THEN
      ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC `n':num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `group_pow G (U:A) l`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[GSYM GROUP_POW_MUL]];
      DISCH_THEN(X_CHOOSE_THEN `R:A` STRIP_ASSUME_TAC)] THEN
    ASM_CASES_TAC `l:num = p` THENL
     [UNDISCH_THEN `l:num = p` SUBST_ALL_TAC THEN
      USE_THEN "tp" MATCH_MP_TAC THEN EXISTS_TAC `R:A` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`l:num`; `p:num`] DISTINCT_PRIME_COPRIME) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP CONG_SOLVE) THEN
    DISCH_THEN(X_CHOOSE_TAC `c:num`) THEN
    SUBGOAL_THEN `(R:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_pow G (group_pow G (R:A) c) l = R` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_POW_MUL] THEN
      UNDISCH_TAC `(l * c == 1) (mod p)` THEN REWRITE_TAC[CONG_TO_1] THEN
      STRIP_TAC THENL
       [UNDISCH_TAC `prime p` THEN ASM_REWRITE_TAC[PRIME_1]; ALL_TAC] THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1] THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GROUP_POW_MUL] THEN
      USE_THEN "kp" (fun th -> ASM_SIMP_TAC[th]) THEN
      ASM_SIMP_TAC[GROUP_POW_ID; GROUP_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow G (R:A) c IN K /\ group_pow G R c IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[GROUP_POW]];
      ALL_TAC] THEN
    ABBREV_TAC `R' = group_pow G (R:A) c` THEN
    EXISTS_TAC `R':A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_mul G (U:A) (group_inv G R') IN H /\
      group_mul G U (group_inv G R') IN group_carrier G /\
      group_pow G (group_mul G U (group_inv G R')) l IN Z0`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "hdiv" MATCH_MP_TAC THEN ASM SET_TAC[];
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
        ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_INV; GSYM GROUP_INV_POW]];
      ALL_TAC] THEN
    ABBREV_TAC `S = group_mul G (U:A) (group_inv G R')` THEN
    USE_THEN "lift" (MP_TAC o SPECL [`l:num`; `S:A`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[PRIME_0];
      DISCH_THEN(X_CHOOSE_THEN `W:A` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `(W:A) IN H` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `S:A`; `W:A`; `W:A`] VCO_GROUP_IDS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
      USE_THEN "hdiv2" MATCH_MP_TAC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    USE_THEN "tl" (MP_TAC o SPECL [`l:num`; `W:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `S:A`; `W:A`; `W:A`] VCO_GROUP_IDS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
    USE_THEN "zmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `S:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(S:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  USE_THEN "fin" (MP_TAC o SPEC `S:A`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)] THEN
  USE_THEN "lift" (MP_TAC o SPECL [`n:num`; `S:A`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `U:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(U:A) IN H` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `S:A`; `U:A`; `U:A`] VCO_GROUP_IDS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    USE_THEN "hdiv2" MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  USE_THEN "tors" (MP_TAC o SPECL [`n:num`; `U:A`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `R:A` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `R:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(R:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `S:A`; `U:A`; `R:A`] VCO_GROUP_IDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o
    CONJUNCT2) THEN
  USE_THEN "zmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 2a: tools for the torsion of E/E_0 at a multiplicative prime: a      *)
(* pigeonhole principle, a real valuation that is rational with a fixed      *)
(* denominator on a number subfield, multiples of a point stay in a number   *)
(* subfield, and level arithmetic.                                           *)
(* ------------------------------------------------------------------------- *)

let VCO_PIGEON = prove
 (`!N M (C:num->num->bool).
        M + 1 < N /\ (!j. 1 <= j /\ j <= N ==> ?t. t <= M /\ C j t)
        ==> ?i j t. 1 <= i /\ i < j /\ j <= N /\ C i t /\ C j t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `f:num->num`) THEN
  SUBGOAL_THEN
   `~(!i j. i IN 1..N /\ j IN 1..N /\ (f:num->num) i = f j ==> i = j)`
  MP_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:num->num`; `1..N`] CARD_IMAGE_INJ) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`IMAGE (f:num->num) (1..N)`; `0..M`] CARD_SUBSET) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; SUBSET; FORALL_IN_IMAGE; IN_NUMSEG] THEN
      ASM_MESON_TAC[LE_0];
      ASM_REWRITE_TAC[CARD_NUMSEG] THEN ASM_ARITH_TAC];
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; IN_NUMSEG] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
      STRIP_ASSUME_TAC))] THEN
  FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP
   (ARITH_RULE `~(i:num = j) ==> i < j \/ j < i`)) THENL
   [MAP_EVERY EXISTS_TAC [`i:num`; `j:num`; `(f:num->num) i`];
    MAP_EVERY EXISTS_TAC [`j:num`; `i:num`; `(f:num->num) i`]] THEN
  ASM_SMT_TAC[]);;

let VCO_VAL = prove
 (`!(k:A ring) q v m.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime q /\ valuation_lies_over k (v,m) q
        ==> ?w:A->real.
             (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                    ~(x = ring_0 k) /\ ~(y = ring_0 k)
                    ==> w(ring_mul k x y) = w x + w y) /\
             (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                  ==> (x IN v <=> &0 <= w x)) /\
             (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                  ==> (x IN m <=> &0 < w x)) /\
             (!l. l subfield_of k /\ number_field(subfield_generated k l)
                  ==> ?c (d:A->int).
                        !x. x IN l /\ ~(x = ring_0 k)
                            ==> w x = real_of_int(d x) / &c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [valuation_subring]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    ALGEBRAIC_VALUATION_SUBRING_RANK_ONE) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:A->real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "inv")
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "rat"))))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:A->real)(ring_1 k) = &0` ASSUME_TAC THENL
     [USE_THEN "mul" (MP_TAC o SPECL [`ring_1 k:A`; `ring_1 k:A`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
      SIMP_TAC[RING_MUL_LID; RING_1] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv k x IN ring_carrier k /\ ~(ring_inv k (x:A) = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `(w:A->real)(ring_inv k x) = --(w x)` ASSUME_TAC THENL
     [USE_THEN "mul" (MP_TAC o SPECL [`x:A`; `ring_inv k x:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `x:A`] FIELD_MUL_RINV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    X_GEN_TAC `l:A->bool` THEN STRIP_TAC THEN
    EXISTS_TAC
     `ramification_index
       (integer_ring,ring_of_integers(subfield_generated k l))
       (ring_of_int (ring_of_integers (subfield_generated k l)))
       (m INTER ring_carrier
                 (ring_of_integers (subfield_generated (k:A ring) l)))` THEN
    EXISTS_TAC
     `dedekind_valuation
       (ring_of_integers (subfield_generated k l),subfield_generated k l) I
       (m INTER ring_carrier
                 (ring_of_integers (subfield_generated (k:A ring) l)))` THEN
    REPEAT STRIP_TAC THEN USE_THEN "rat" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

let VCO_SUBFIELD_POW = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 e P.
        field k /\ ring_char k = 0 /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        e subfield_of k /\ ring_carrier(subfield_generated k e) = e /\
        ec_curve(subfield_generated k e,ring_of_int k A1,ring_of_int k A2,
                 ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) P
        ==> !n. ec_curve(subfield_generated k e,ring_of_int k A1,
                         ring_of_int k A2,ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6)
                 (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) P n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `e:A->bool`] GXA_SUBFIELD_CURVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "add" o last o CONJUNCTS) THEN
  SUBGOAL_THEN `field(subfield_generated k (e:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  SUBGOAL_THEN
   `ring_of_int k A1 IN ring_carrier(subfield_generated k (e:A->bool)) /\
    ring_of_int k A2 IN ring_carrier(subfield_generated k e) /\
    ring_of_int k A3 IN ring_carrier(subfield_generated k e) /\
    ring_of_int k A4 IN ring_carrier(subfield_generated k e) /\
    ring_of_int k A6 IN ring_carrier(subfield_generated k e)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_INT]; ALL_TAC] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow] THENL
   [REWRITE_TAC[ec_curve];
    USE_THEN "add" (MP_TAC o SPECL
     [`P:(A#A)option`;
      `group_pow (ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)) P n`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[]]);;

let VCO_LEVEL_ARITH = prove
 (`!c a b.
        ~(c = 0)
        ==> (&0 < real_of_int a / &c ==> &1 <= a) /\
            (&2 * (real_of_int a / &c) < real_of_int b / &c
             ==> &2 * a < b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < inv(&(c:num))` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LT_INV_EQ; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `&0 < x * y <=> &0 * y < x * y`] THEN
  ASM_SIMP_TAC[REAL_LT_RMUL_EQ] THEN
  REWRITE_TAC[GSYM int_of_num_th; GSYM int_mul_th; GSYM int_lt] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 2b: classes of points near the node. With a real valuation w that    *)
(* is in (1/c)Z on a number subfield e, a point of E(e) outside E_0 is       *)
(* antipodal (X^2/F0 in v) or shallow with one of finitely many levels       *)
(* w(X) = t/c, 1 <= t <= c w(F0); two points of the same class have sum or   *)
(* difference in E_0.                                                        *)
(* ------------------------------------------------------------------------- *)

let VCO_CLASS_EXISTS = prove
 (`!(k:A ring) v m (w:A->real) e c d x0 x1 D.
        field k /\ v subring_of k /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        e subring_of k /\
        (!x. x IN e /\ ~(x = ring_0 k) ==> w x = real_of_int(d x) / &c) /\
        x0 IN e /\ x1 IN e /\ D IN e /\
        D IN m /\ ~(D = ring_0 k) /\
        ring_sub k x1 x0 IN m
        ==> ~(c = 0) /\ &1 <= d D /\
            (ring_div k (ring_pow k (ring_sub k x1 x0) 2) D IN v \/
             ?t. 1 <= t /\ t <= num_of_int(d D) /\ ~(x1 = x0) /\
                 ring_div k D (ring_pow k (ring_sub k x1 x0) 2) IN m /\
                 w(ring_sub k x1 x0) = &t / &c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2 (LABEL_TAC "vw")
   (CONJUNCTS_THEN2 (LABEL_TAC "mw") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rat") STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `(e:A->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x0:A) IN ring_carrier k /\ x1 IN ring_carrier k /\ D IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pow") (CONJUNCTS_THEN2
    (LABEL_TAC "div") (CONJUNCTS_THEN2 (LABEL_TAC "divv")
    (LABEL_TAC "divm")))) THEN
  SUBGOAL_THEN `&0 < (w:A->real) D` ASSUME_TAC THENL
   [USE_THEN "mw" (MP_TAC o SPEC `D:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:A->real) D = real_of_int(d D) / &c` ASSUME_TAC THENL
   [USE_THEN "rat" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `&0 < (w:A->real) D` THEN
    ASM_REWRITE_TAC[real_div; REAL_INV_0; REAL_MUL_RZERO; REAL_LT_REFL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:num`; `(d:A->int) D`; `(d:A->int) D`] VCO_LEVEL_ARITH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `x1:A = x0` THENL
   [DISJ1_TAC THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_POW_ZERO; ARITH_EQ; ring_div;
                 RING_MUL_LZERO; RING_INV] THEN
    MATCH_MP_TAC IN_SUBRING_0 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k x1 x0 IN ring_carrier k /\
    ~(ring_sub k x1 x0 = ring_0 k) /\ ring_sub k x1 (x0:A) IN e`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
    MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k (ring_sub k x1 x0) 2 IN ring_carrier k /\
    ~(ring_pow k (ring_sub k x1 (x0:A)) 2 = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:A->real)(ring_pow k (ring_sub k x1 x0) 2) =
    &2 * w(ring_sub k x1 x0)`
  ASSUME_TAC THENL
   [USE_THEN "pow" (MP_TAC o SPECL [`ring_sub k x1 (x0:A)`; `2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (w:A->real)(ring_sub k x1 x0)` ASSUME_TAC THENL
   [USE_THEN "mw" (MP_TAC o SPEC `ring_sub k x1 (x0:A)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:A->real)(ring_sub k x1 x0) =
    real_of_int(d(ring_sub k x1 x0)) / &c`
  ASSUME_TAC THENL
   [USE_THEN "rat" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `&2 * (w:A->real)(ring_sub k x1 x0) < w D` THENL
   [DISJ2_TAC;
    DISJ1_TAC THEN
    USE_THEN "divv" (MP_TAC o SPECL
      [`ring_pow k (ring_sub k x1 (x0:A)) 2`; `D:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC] THEN
  MP_TAC(SPECL [`c:num`; `(d:A->int)(ring_sub k x1 x0)`; `(d:A->int) D`]
    VCO_LEVEL_ARITH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= (d:A->int)(ring_sub k x1 x0)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(d:A->int)(ring_sub k x1 x0) < d D`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(INT_ARITH
     `&1 <= a /\ &2 * a < b ==> (a:int) < b`) THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `num_of_int((d:A->int)(ring_sub k x1 x0))` THEN
  SUBGOAL_THEN
   `&(num_of_int((d:A->int)(ring_sub k x1 x0))) = d(ring_sub k x1 x0) /\
    &(num_of_int((d:A->int) D)) = d D`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    MATCH_MP_TAC(INT_ARITH `&1 <= x ==> &0 <= (x:int)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(d:A->int)(ring_sub k x1 x0) < d D` THEN INT_ARITH_TAC;
    USE_THEN "divm" (MP_TAC o SPECL
      [`D:A`; `ring_pow k (ring_sub k x1 (x0:A)) 2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_TAC `&2 * (w:A->real)(ring_sub k x1 x0) < w D` THEN
    UNDISCH_TAC
     `(w:A->real)(ring_pow k (ring_sub k x1 x0) 2) =
      &2 * w(ring_sub k x1 x0)` THEN
    REAL_ARITH_TAC;
    ASM_REWRITE_TAC[GSYM int_of_num_th]]);;

let VCO_CLASS_SAME = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 (w:A->real) x1 y1 x2 y2.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (SOME(x1,y1)) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (SOME(x2,y2)) /\
        ring_sub k x1 x0 IN m /\ ring_sub k x2 x0 IN m /\
        (ring_div k (ring_pow k (ring_sub k x1 x0) 2)
          (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v /\
         ring_div k (ring_pow k (ring_sub k x2 x0) 2)
          (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v \/
         (~(x1 = x0) /\
          ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
           (ring_pow k (ring_sub k x1 x0) 2) IN m) /\
         (~(x2 = x0) /\
          ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
           (ring_pow k (ring_sub k x2 x0) 2) IN m) /\
         w(ring_sub k x1 x0) = w(ring_sub k x2 x0))
        ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
             (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               (SOME(x1,y1)) (SOME(x2,y2))) \/
            ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
             (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               (SOME(x1,y1))
               (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6)
                 (SOME(x2,y2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC EC_ZERO_COMPONENT_ADD_ANTIPODAL THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `x0:A`; `y0:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`] MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x1:A) IN ring_carrier k /\ (y1:A) IN ring_carrier k /\
    (x2:A) IN ring_carrier k /\ (y2:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "divv")
    (LABEL_TAC "divm")))) THEN
  SUBGOAL_THEN
   `ring_sub k x1 x0 IN ring_carrier k /\
    ~(ring_sub k x1 x0 = ring_0 k) /\
    ring_sub k x2 x0 IN ring_carrier k /\
    ~(ring_sub k x2 (x0:A) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ring_sub k x1 x0) (ring_sub k x2 x0) IN v /\
    ~(ring_div k (ring_sub k x1 x0) (ring_sub k x2 (x0:A)) IN m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "divv" (MP_TAC o SPECL
        [`ring_sub k x1 (x0:A)`; `ring_sub k x2 (x0:A)`]);
      USE_THEN "divm" (MP_TAC o SPECL
        [`ring_sub k x1 (x0:A)`; `ring_sub k x2 (x0:A)`])] THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL; REAL_LT_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x1:A`; `y1:A`] EC_NODE_SLOPE_SHALLOW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x2:A`; `y2:A`] EC_NODE_SLOPE_SHALLOW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  ASM_CASES_TAC
   `ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
     (ring_div k (ring_sub k y2 y0) (ring_sub k x2 (x0:A))) IN m`
  THENL
   [DISJ2_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
      EC_ZERO_COMPONENT_SUB_BRANCH_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    DISJ1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
      EC_ZERO_COMPONENT_ADD_BRANCH_NE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_SUB THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]]);;

(* ------------------------------------------------------------------------- *)
(* Part 2c: at a multiplicative prime, E/E_0 is torsion: every point P has   *)
(* a multiple n P (n >= 1) in E_0. The multiples of P lie in E(e) for a      *)
(* number field e containing P and the critical centre; among the classes    *)
(* of P, 2P, ..., (N+2)P (N = c w(F0)) two agree, and their sum or           *)
(* difference is in E_0.                                                     *)
(* ------------------------------------------------------------------------- *)

let VCO_CLASS_PROP = prove
 (`!(t:num) a1 a2 b1 b2 (z1:real) z2 r.
        ((t = 0 /\ a1) \/ (1 <= t /\ b1 /\ z1 = r)) /\
        ((t = 0 /\ a2) \/ (1 <= t /\ b2 /\ z2 = r))
        ==> (a1 /\ a2) \/ (b1 /\ b2 /\ z1 = z2)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `t = 0` THEN
  ASM_REWRITE_TAC[ARITH_RULE `~(1 <= 0)`] THEN MESON_TAC[]);;

let VCO_POW_SUB = prove
 (`!G (x:A) i j.
        x IN group_carrier G /\ i <= j
        ==> group_mul G (group_pow G x j) (group_inv G (group_pow G x i)) =
            group_pow G x (j - i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP (ARITH_RULE
   `(i:num) <= j ==> j = (j - i) + i`)) THEN
  ASM_SIMP_TAC[GROUP_POW_ADD; ARITH_RULE `((j - i) + i) - i = j - (i:num)`]
  THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_POW; GROUP_INV; GROUP_MUL_RINV;
               GROUP_MUL_RID]);;

let VCO_SUBR_TAC =
  REPEAT(FIRST
   [CONJ_TAC; FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC IN_SUBRING_ADD; MATCH_MP_TAC IN_SUBRING_SUB;
    MATCH_MP_TAC IN_SUBRING_MUL; MATCH_MP_TAC IN_SUBRING_POW;
    MATCH_MP_TAC IN_SUBRING_NEG; MATCH_MP_TAC IN_SUBRING_INT;
    MATCH_MP_TAC IN_SUBRING_NUM]);;

let VCO_ZERO_COMPONENT_MULTIPLE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m P.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) P
        ==> ?n. ~(n = 0) /\
                ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                 (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) P n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(P:(A#A)option) IN
    group_carrier(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  ASM_CASES_TAC
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (P:(A#A)option)` THENL
   [EXISTS_TAC `1` THEN ASM_SIMP_TAC[GROUP_POW_1] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?x y. P = SOME(x:A,y:A)`
   (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` SUBST_ALL_TAC)) THENL
   [UNDISCH_TAC
     `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (P:(A#A)option)` THEN
    STRUCT_CASES_TAC(ISPEC `P:(A#A)option` (cases "option")) THEN
    REWRITE_TAC[ec_zero_component; option_INJ] THEN MESON_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
    EC_CRITICAL_CENTRE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0:A,y0:A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_critical_centre; ec_centre_value] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x1 y1. ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) (SOME(x1,y1))
            ==> (~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x1,y1))
                 <=> ring_sub k x1 (x0:A) IN m)`
  (LABEL_TAC "node") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_ZERO_COMPONENT_NODE THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `y0:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`] MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `{x:A,y,x0,y0}`] ZCA_SETUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; INSERT_SUBSET;
                    EMPTY_SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` (X_CHOOSE_THEN
    `i:(A->bool)->(A->bool)` (CONJUNCTS_THEN2 MP_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))))) THEN
  REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`] VCO_VAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` (CONJUNCTS_THEN2 (LABEL_TAC "mul")
    (CONJUNCTS_THEN2 (LABEL_TAC "vw") (CONJUNCTS_THEN2 (LABEL_TAC "mw")
    (MP_TAC o SPEC `e:A->bool`))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` (X_CHOOSE_THEN `d:A->int`
    (LABEL_TAC "rat"))) THEN
  SUBGOAL_THEN `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A) IN e`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_centre_value] THEN VCO_SUBR_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `e:A->bool`] GXA_SUBFIELD_CURVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "sfc" o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `e:A->bool`; `SOME(x:A,y:A)`] VCO_SUBFIELD_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "sfc" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "pows")] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`;
                 `e:A->bool`; `c:num`; `d:A->int`; `x0:A`; `x:A`;
                 `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`]
    VCO_CLASS_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "node" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (K ALL_TAC)))] THEN
  ABBREV_TAC
   `N = num_of_int((d:A->int)(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)))`
  THEN
  ASM_CASES_TAC
   `?j. 1 <= j /\ j <= N + 2 /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
         (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6)) (SOME(x:A,y:A)) j)`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `1 <= j` THEN ARITH_TAC;
    FIRST_X_ASSUM(LABEL_TAC "none" o REWRITE_RULE[NOT_EXISTS_THM])] THEN
  MP_TAC(ISPECL
   [`N + 2`; `N:num`;
    `\j t. ?xj yj.
            group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6)) (SOME(x:A,y:A)) j =
            SOME(xj,yj) /\
            ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) (SOME(xj,yj)) /\
            ring_sub k xj x0 IN m /\
            ((t = 0 /\
              ring_div k (ring_pow k (ring_sub k xj x0) 2)
               (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v) \/
             (1 <= t /\
              (~(xj = x0) /\
               ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                (ring_pow k (ring_sub k xj x0) 2) IN m) /\
              (w:A->real)(ring_sub k xj x0) = &t / &c))`]
   VCO_PIGEON) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    REMOVE_THEN "none" (MP_TAC o SPEC `j:num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6)) (SOME(x:A,y:A)) j IN
      group_carrier (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
    USE_THEN "pows" (ASSUME_TAC o SPEC `j:num`) THEN
    SUBGOAL_THEN
     `?xj yj. group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)) (SOME(x:A,y:A)) j =
              SOME(xj:A,yj:A)`
    (X_CHOOSE_THEN `xj:A` (X_CHOOSE_THEN `yj:A` (fun th ->
       RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th))) THENL
     [UNDISCH_TAC
       `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
          (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)) (SOME(x:A,y:A)) j)` THEN
      SPEC_TAC(`group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6)) (SOME(x:A,y:A)) j`,
               `R:(A#A)option`) THEN
      REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
      REWRITE_TAC[ec_zero_component; option_INJ] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) (SOME(xj:A,yj:A))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `SOME(xj:A,yj:A) IN
        group_carrier (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6))` THEN
      ASM_REWRITE_TAC[IN];
      ALL_TAC] THEN
    SUBGOAL_THEN `(xj:A) IN e` ASSUME_TAC THENL
     [UNDISCH_TAC
       `ec_curve (subfield_generated k e,ring_of_int k A1,ring_of_int k A2,
                  ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                 (SOME(xj:A,yj:A))` THEN
      USE_THEN "sfc" (fun th -> SIMP_TAC[th]);
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub k xj (x0:A) IN m` ASSUME_TAC THENL
     [USE_THEN "node" (MP_TAC o SPECL [`xj:A`; `yj:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`;
                   `e:A->bool`; `c:num`; `d:A->int`; `x0:A`; `xj:A`;
                   `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`]
      VCO_CLASS_EXISTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN MP_TAC o CONJUNCT2 o CONJUNCT2) THENL
     [DISCH_TAC THEN EXISTS_TAC `0` THEN
      REWRITE_TAC[LE_0] THEN
      MAP_EVERY EXISTS_TAC [`xj:A`; `yj:A`] THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `t:num` THEN CONJ_TAC THENL
       [UNDISCH_TAC
         `t <= num_of_int((d:A->int)
                (ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)))` THEN
        ASM_REWRITE_TAC[];
        MAP_EVERY EXISTS_TAC [`xj:A`; `yj:A`] THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN
    `t:num` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `x2:A` (X_CHOOSE_THEN `y2:A`
        (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))
      (X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `y1:A`
        (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `w:A->real`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
    VCO_CLASS_SAME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VCO_CLASS_PROP THEN
    MAP_EVERY EXISTS_TAC [`t:num`; `&t / &c`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    rand(concl th) = `SOME(x1:A,y1:A)`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    rand(concl th) = `SOME(x2:A,y2:A)`)) THEN
  SUBGOAL_THEN
   `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int k A6)
     (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6)) (SOME(x:A,y:A)) j)
     (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6)) (SOME(x,y)) i) =
    group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6)) (SOME(x,y)) (j + i)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_POW_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int k A6)
     (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6)) (SOME(x:A,y:A)) j)
     (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)
       (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6)) (SOME(x,y)) i)) =
    group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6)) (SOME(x,y)) (j - i)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6)`;
      `SOME(x:A,y:A)`; `i:num`; `j:num`] VCO_POW_SUB) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[LT_IMP_LE]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [EXISTS_TAC `j + i:num`; EXISTS_TAC `j - i:num`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`1 <= i`; `i:num < j`] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 4a: the torsion cases in an abstract setting. A homomorphism ph : G  *)
(* -> G' with kernel in K (killed by p) carrying Z0 into Z0': on the         *)
(* l-torsion (l <> p prime) ph is injective, so equal counts of Z0[l] and    *)
(* Z0'[l] force ph^-1(Z0') = Z0 there; for p, either K is inside Z0 (and     *)
(* the image of a p-torsion point outside K is outside Z0'), or K meets Z0   *)
(* trivially and the counts of Z0[p^2], Z0'[p^2] are equal.                  *)
(* ------------------------------------------------------------------------- *)

let VCO_COUNT = prove
 (`!(f:A->B) s t y.
        FINITE s /\ FINITE t /\ CARD s = CARD t /\
        (!x. x IN s ==> f x IN t) /\
        (!x x'. x IN s /\ x' IN s /\ f x = f x' ==> x = x') /\
        y IN t
        ==> ?x. x IN s /\ f x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->B`; `s:A->bool`] CARD_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `IMAGE (f:A->B) s = t` MP_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ASM SET_TAC[]]);;

let VCO_DIV_ID = prove
 (`!G (x:A) y.
        x IN group_carrier G /\ y IN group_carrier G
        ==> (group_mul G x (group_inv G y) = group_id G <=> x = y)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`; `y:A`; `y:A`] VCO_GROUP_IDS) THEN
    ASM_SIMP_TAC[GROUP_MUL_LID] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[GROUP_MUL_RINV]]);;

let VCO_ABEL_ID = prove
 (`!G (u:A) w w0.
        abelian_group G /\ u IN group_carrier G /\ w IN group_carrier G /\
        w0 IN group_carrier G
        ==> group_mul G u (group_inv G (group_mul G w (group_inv G w0))) =
            group_mul G (group_mul G u (group_inv G w)) w0`,
  REWRITE_TAC[abelian_group] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "comm") STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "comm" (MP_TAC o SPECL [`w0:A`; `group_inv G (w:A)`]) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV;
               GSYM GROUP_MUL_ASSOC]);;

let VCO_HOM_FACTS = prove
 (`!G G' (f:A->B).
        group_homomorphism(G,G') f
        ==> (!x. x IN group_carrier G ==> f x IN group_carrier G') /\
            f(group_id G) = group_id G' /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> f(group_mul G x (group_inv G y)) =
                       group_mul G' (f x) (group_inv G' (f y)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    SET_TAC[];
    ASM_MESON_TAC[GROUP_HOMOMORPHISM_OF_ID];
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GROUP_INV;
      MATCH_MP GROUP_HOMOMORPHISM_MUL th;
      MATCH_MP GROUP_HOMOMORPHISM_INV th])]);;

let VCO_LCASE = prove
 (`!G G' (ph:A->B) Z0 Z0' K p l W.
        abelian_group G /\ group_homomorphism(G,G') ph /\
        Z0 subgroup_of G /\ K subgroup_of G /\
        (!R. R IN Z0 ==> ph R IN Z0') /\
        (!R. R IN group_carrier G /\ ph R = group_id G' ==> R IN K) /\
        (!R. R IN K ==> group_pow G R p = group_id G) /\
        prime l /\ prime p /\ ~(l = p) /\
        FINITE {R | R IN Z0 /\ group_pow G R l = group_id G} /\
        FINITE {R | R IN Z0' /\ group_pow G' R l = group_id G'} /\
        CARD {R | R IN Z0 /\ group_pow G R l = group_id G} =
        CARD {R | R IN Z0' /\ group_pow G' R l = group_id G'} /\
        W IN group_carrier G /\ group_pow G W l = group_id G /\ ph W IN Z0'
        ==> W IN Z0`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ab hom z0 ks im ker kp l p lp fin1 fin2 card w wl wz" THEN
  SUBGOAL_THEN
   `(Z0:A->bool) SUBSET group_carrier G /\ K SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  USE_THEN "hom" (STRIP_ASSUME_TAC o MATCH_MP VCO_HOM_FACTS) THEN
  SUBGOAL_THEN
   `!R1 R2. R1 IN group_carrier G /\ R2 IN group_carrier G /\
            group_pow G R1 l = group_id G /\ group_pow G R2 l = group_id G /\
            (ph:A->B) R1 = ph R2
            ==> R1 = R2`
  (LABEL_TAC "inj") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `group_mul G R1 (group_inv G R2) IN (K:A->bool)`
    ASSUME_TAC THENL
     [USE_THEN "ker" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
      ASM_SIMP_TAC[GROUP_MUL_RINV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow G (group_mul G R1 (group_inv G R2)) l = group_id (G:A group)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_INV; GSYM GROUP_INV_POW;
                   GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow G (group_mul G R1 (group_inv G R2)) p = group_id (G:A group)`
    ASSUME_TAC THENL
     [USE_THEN "kp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `group_mul G R1 (group_inv G (R2:A))`;
                   `l:num`; `p:num`] GROUP_POW_COPRIME_EQ_ID) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; DISTINCT_PRIME_COPRIME; VCO_DIV_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ph:A->B`;
                 `{R | R IN (Z0:A->bool) /\ group_pow G R l = group_id G}`;
                 `{R | R IN (Z0':B->bool) /\ group_pow G' R l = group_id G'}`;
                 `(ph:A->B) W`] VCO_COUNT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `R:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(R:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [USE_THEN "im" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`G:A group`; `G':B group`; `ph:A->B`; `R:A`;
                       `l:num`] GRA_HOM_TORSION) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
      MAP_EVERY X_GEN_TAC [`R1:A`; `R2:A`] THEN STRIP_TAC THEN
      USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM SET_TAC[];
      MP_TAC(ISPECL [`G:A group`; `G':B group`; `ph:A->B`; `W:A`;
                     `l:num`] GRA_HOM_TORSION) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `W0:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `W0:A = W` (fun th -> ASM_SMT_TAC[th]) THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]]);;

let VCO_PCASE = prove
 (`!G G' (ph:A->B) Z0 Z0' K p U R.
        abelian_group G /\ group_homomorphism(G,G') ph /\ prime p /\
        Z0 subgroup_of G /\ Z0' subgroup_of G' /\ K subgroup_of G /\
        (!R. R IN Z0 ==> ph R IN Z0') /\
        (!R. R IN group_carrier G /\ ph R = group_id G' ==> R IN K) /\
        (!R. R IN K ==> group_pow G R p = group_id G) /\
        (!n S. ~(n = 0) /\ S IN group_carrier G /\ group_pow G S n IN Z0
               ==> ?W. W IN group_carrier G /\
                       group_pow G W n = group_id G /\
                       group_mul G S (group_inv G W) IN Z0) /\
        (K SUBSET Z0
         ==> !W. W IN group_carrier G /\ group_pow G W p = group_id G /\
                 ph W IN Z0'
                 ==> W IN K) /\
        (~(K SUBSET Z0)
         ==> (!R. R IN K /\ R IN Z0 ==> R = group_id G) /\
             FINITE {R | R IN Z0 /\ group_pow G R (p EXP 2) = group_id G} /\
             FINITE {R | R IN Z0' /\ group_pow G' R (p EXP 2) = group_id G'} /\
             CARD {R | R IN Z0 /\ group_pow G R (p EXP 2) = group_id G} =
             CARD {R | R IN Z0' /\ group_pow G' R (p EXP 2) = group_id G'}) /\
        U IN group_carrier G /\ ph U IN Z0' /\ R IN K /\
        group_mul G (group_pow G U p) (group_inv G R) IN Z0
        ==> ?R'. R' IN K /\ group_mul G U (group_inv G R') IN Z0`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ab hom p z0 z0' ks im ker kp lift jds cnt u uz r ur" THEN
  SUBGOAL_THEN
   `(Z0:A->bool) SUBSET group_carrier G /\ K SUBSET group_carrier G /\
    (Z0':B->bool) SUBSET group_carrier G'`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  USE_THEN "hom" (MP_TAC o MATCH_MP VCO_HOM_FACTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "hdiv"))) THEN
  SUBGOAL_THEN `(R:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!W. W IN group_carrier G /\ group_mul G U (group_inv G W) IN Z0
        ==> (ph:A->B) W IN Z0'`
  (LABEL_TAC "phw") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `U:A`; `W:A`] ECFDUAL_GROUP_CANCEL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    USE_THEN "hdiv" (MP_TAC o SPECL
      [`U:A`; `group_mul G U (group_inv G (W:A))`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_TAC `(Z0':B->bool) subgroup_of G'` THEN
    REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN USE_THEN "im" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(K:A->bool) SUBSET Z0` THENL
   [USE_THEN "lift" (MP_TAC o SPECL [`p:num`; `U:A`]) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC PRIME_IMP_NZ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`G:A group`; `group_pow G (U:A) p`; `R:A`; `R:A`]
        VCO_GROUP_IDS) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC GROUP_POW) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2)] THEN
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(K:A->bool) SUBSET Z0` THEN
      UNDISCH_TAC `(R:A) IN K` THEN SET_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `W:A` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `W:A` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "jds" (MP_TAC o SPEC `W:A` o C MP
      (ASSUME `(K:A->bool) SUBSET Z0`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "phw" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "cnt" (MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "triv") STRIP_ASSUME_TAC) THEN
  USE_THEN "lift" (MP_TAC o SPECL [`p EXP 2`; `U:A`]) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC PRIME_IMP_NZ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow G (U:A) (p EXP 2) =
      group_pow G (group_mul G (group_pow G U p) (group_inv G R)) p`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_POW; GROUP_INV;
                   GSYM GROUP_INV_POW; GROUP_INV_ID; GROUP_MUL_RID] THEN
      ASM_SIMP_TAC[GSYM GROUP_POW_MUL; EXP_2];
      MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `W:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(ph:A->B) W IN Z0'` ASSUME_TAC THENL
   [USE_THEN "phw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ph:A->B`;
    `{R | R IN (Z0:A->bool) /\ group_pow G R (p EXP 2) = group_id G}`;
    `{R | R IN (Z0':B->bool) /\ group_pow G' R (p EXP 2) = group_id G'}`;
    `(ph:A->B) W`] VCO_COUNT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `R1:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(R1:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [USE_THEN "im" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`G:A group`; `G':B group`; `ph:A->B`; `R1:A`;
                       `p EXP 2`] GRA_HOM_TORSION) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
      MAP_EVERY X_GEN_TAC [`R1:A`; `R2:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(R1:A) IN group_carrier G /\ R2 IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ONCE_REWRITE_TAC[GSYM(MATCH_MP VCO_DIV_ID (CONJ
        (ASSUME `(R1:A) IN group_carrier G`)
        (ASSUME `(R2:A) IN group_carrier G`)))] THEN
      USE_THEN "triv" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "ker" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
        ASM_SIMP_TAC[GROUP_MUL_RINV];
        UNDISCH_TAC `(Z0:A->bool) subgroup_of G` THEN
        REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
      MP_TAC(ISPECL [`G:A group`; `G':B group`; `ph:A->B`; `W:A`;
                     `p EXP 2`] GRA_HOM_TORSION) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `W0:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(W0:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `group_mul G W (group_inv G (W0:A))` THEN CONJ_TAC THENL
   [USE_THEN "ker" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    ASM_SIMP_TAC[GROUP_MUL_RINV];
    ASM_SIMP_TAC[VCO_ABEL_ID] THEN
    UNDISCH_TAC `(Z0:A->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 4b: E_0 as a subgroup, and the setting of the rescaled Velu map ph   *)
(* = (u,0,0,0) o phi_<Q>: a homomorphism onto the integral model W' with     *)
(* kernel <Q> (inside E[p]), given by ec_velu_xs, ec_velu_ys outside <Q>.    *)
(* ------------------------------------------------------------------------- *)

let VCO_ZERO_SUBGROUP = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q
        ==> {R | R IN group_carrier
                       (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6)) /\
                 ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}
            subgroup_of ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MATCH_MP_TAC STL_SUBGROUP_SUB THEN REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ec_zero_component];
    MAP_EVERY X_GEN_TAC [`R1:(A#A)option`; `R2:(A#A)option`] THEN
    REWRITE_TAC[IN] THEN STRIP_TAC THEN
    MATCH_MP_TAC EC_ZERO_COMPONENT_SUB THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[]]);;

let VCO_COV_NONE = prove
 (`!(f:A ring) u r s t P.
        ec_cov_point f (u,r,s,t) P = NONE <=> P = NONE`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point] THEN
  REWRITE_TAC[option_DISTINCT; GSYM option_DISTINCT]);;

let VCO_PHI_SETUP = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p Q B1 B2 B3 B4 B6 u ph.
        algebraically_closed_field k /\ ring_char k = 0 /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6)) Q = p /\
        u IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov
         (ec_velu_quotient (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
           (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
             Q ((p - 1) DIV 2)))
         (u,ring_0 k,ring_0 k,ring_0 k) =
        (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
         ring_of_int k B4,ring_of_int k B6) /\
        ph = ec_cov_point k (u,ring_0 k,ring_0 k,ring_0 k) o
             ec_velu_map (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
              (group_carrier
                (subgroup_generated
                  (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)) {Q}))
        ==> ~(ec_disc(integer_ring,B1,B2,B3,B4,B6) = &0) /\
            group_carrier
             (subgroup_generated
               (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6)) {Q})
            subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) /\
            group_carrier
             (subgroup_generated
               (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6)) {Q})
            SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) p /\
            group_homomorphism
             (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,ring_of_int k A6),
              ec_group (k,ring_of_int k B1,ring_of_int k B2,
                        ring_of_int k B3,ring_of_int k B4,ring_of_int k B6))
             ph /\
            (!R. ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) R
                 ==> (ph R = NONE <=>
                      R IN group_carrier
                            (subgroup_generated
                              (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                         ring_of_int k A3,ring_of_int k A4,
                                         ring_of_int k A6)) {Q}))) /\
            (!x y. ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) (SOME(x,y)) /\
                   ~(SOME(x,y) IN
                     group_carrier
                      (subgroup_generated
                        (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6)) {Q}))
                   ==> ph(SOME(x,y)) =
                       ec_cov_point k (u,ring_0 k,ring_0 k,ring_0 k)
                        (SOME(ec_velu_xs (k,ring_of_int k A1,ring_of_int k A2,
                                          ring_of_int k A3,ring_of_int k A4,
                                          ring_of_int k A6)
                               (ec_summing_set
                                 (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)
                                 Q ((p - 1) DIV 2)) x,
                              ec_velu_ys (k,ring_of_int k A1,ring_of_int k A2,
                                          ring_of_int k A3,ring_of_int k A4,
                                          ring_of_int k A6)
                               (ec_summing_set
                                 (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)
                                 Q ((p - 1) DIV 2)) x y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN POP_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `2 * ((p - 1) DIV 2) + 1 = p` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_ODD) THEN ASM_REWRITE_TAC[ODD_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST1_TAC) THEN
    REWRITE_TAC[ARITH_RULE `SUC(2 * r) - 1 = 2 * r`] THEN
    SIMP_TAC[DIV_MULT; ARITH_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `Q:(A#A)option`; `(p - 1) DIV 2`]
    VLA_EC_CYCLIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))] THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated
       (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)) {Q})
    SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) p`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SING_SUBSET; ec_tors; IN_ELIM_THM] THEN CONJ_TAC THENL
       [UNDISCH_TAC
         `(Q:(A#A)option) IN
          group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6))` THEN
        ASM_REWRITE_TAC[IN];
        MP_TAC(ISPECL
         [`ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int (k:A ring) A6)`;
          `Q:(A#A)option`; `p:num`] GROUP_POW_EQ_ID) THEN
        ASM_REWRITE_TAC[DIVIDES_REFL]];
      MATCH_MP_TAC EC_TORS_SUBGROUP THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `Q:(A#A)option`; `(p - 1) DIV 2`]
    EC_VELU_QUOTIENT_DISC_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `Q:(A#A)option`; `(p - 1) DIV 2`]
    EC_VELU_QUOTIENT_SUMMING_SET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; ec_velu]))] THEN
  SUBGOAL_THEN
   `ec_velu_a4 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)
     (group_carrier
       (subgroup_generated
         (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6)) {Q})) IN
    ring_carrier k /\
    ec_velu_a6 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)
     (group_carrier
       (subgroup_generated
         (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int (k:A ring) A6)) {Q})) IN
    ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_velu_a4; ec_velu_a6; ec_velu_t; ec_velu_w] THEN
    CONJ_TAC THEN RING_CARRIER_TAC THEN REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `~(ec_disc(k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
                ring_of_int k B4,ring_of_int (k:A ring) B6) = ring_0 k)`
    MP_TAC THENL
     [MATCH_MP_TAC EC_COV_DISC_NZ THEN
      MAP_EVERY EXISTS_TAC
       [`ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
        `ec_velu_a4 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6)
          (group_carrier
            (subgroup_generated
              (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int (k:A ring) A6)) {Q}))`;
        `ec_velu_a6 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6)
          (group_carrier
            (subgroup_generated
              (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int (k:A ring) A6)) {Q}))`;
        `u:A`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`] THEN
      ASM_REWRITE_TAC[RING_0];
      REWRITE_TAC[GXA_EC_DISC_INT_EQ; RING_OF_INT_EQ_0] THEN
      ASM_REWRITE_TAC[INTEGER_RULE `!x:int. &0 divides x <=> x = &0`]];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ec_velu_a4 (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6)
                 (group_carrier
                   (subgroup_generated
                     (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6)) {Q})),
                ec_velu_a6 (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6)
                 (group_carrier
                   (subgroup_generated
                     (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int (k:A ring) A6)) {Q})))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                     `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                     `ring_of_int k A6:A`;
                     `group_carrier
                       (subgroup_generated
                         (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int (k:A ring) A6)) {Q})`]
        VELU_MAP_HOM) THEN
      ASM_REWRITE_TAC[ec_velu];
      MP_TAC(ISPECL
       [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
        `ring_of_int k A3:A`;
        `ec_velu_a4 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6)
          (group_carrier
            (subgroup_generated
              (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int (k:A ring) A6)) {Q}))`;
        `ec_velu_a6 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6)
          (group_carrier
            (subgroup_generated
              (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int (k:A ring) A6)) {Q}))`;
        `u:A`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`]
       EC_COV_GROUP_ISOMORPHISM) THEN
      ASM_REWRITE_TAC[RING_0] THEN
      MATCH_ACCEPT_TAC GROUP_ISOMORPHISM_IMP_HOMOMORPHISM];
    X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM; VCO_COV_NONE] THEN
    MATCH_MP_TAC VELU_MAP_KERNEL THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC VCO_VELU_MAP_SOME THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 4c: group forms of the facts about one integral model at a           *)
(* multiplicative prime (E_0 as {R | R IN group_carrier G /\ E_0 R}):        *)
(* torsion sets, lifting, counts of E_0[l^e] and the torsion of G/E_0 (part  *)
(* 2).                                                                       *)
(* ------------------------------------------------------------------------- *)

let VCO_TORS_SET = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 (P:(A#A)option->bool) n.
        field k /\ ring_char k = 0 /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0)
        ==> {R | R IN {R | R IN group_carrier
                                  (ec_group(k,ring_of_int k A1,
                                            ring_of_int k A2,
                                            ring_of_int k A3,
                                            ring_of_int k A4,
                                            ring_of_int k A6)) /\
                           P R} /\
                 group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int k A6)) R n =
                 group_id (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6))} =
            {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) n /\
                 P R}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; ec_tors] THEN
  REWRITE_TAC[IN] THEN MESON_TAC[]);;

let VCO_LIFT_GROUP = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q
        ==> !n S. ~(n = 0) /\
                  S IN group_carrier
                        (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)) /\
                  group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) S n IN
                  {R | R IN group_carrier
                             (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6)) /\
                       ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}
                  ==> ?U. U IN group_carrier
                               (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                         ring_of_int k A3,ring_of_int k A4,
                                         ring_of_int k A6)) /\
                          group_pow (ec_group(k,ring_of_int k A1,
                                              ring_of_int k A2,
                                              ring_of_int k A3,
                                              ring_of_int k A4,
                                              ring_of_int k A6)) U n =
                          group_id (ec_group(k,ring_of_int k A1,
                                             ring_of_int k A2,
                                             ring_of_int k A3,
                                             ring_of_int k A4,
                                             ring_of_int k A6)) /\
                          group_mul (ec_group(k,ring_of_int k A1,
                                              ring_of_int k A2,
                                              ring_of_int k A3,
                                              ring_of_int k A4,
                                              ring_of_int k A6)) S
                           (group_inv (ec_group(k,ring_of_int k A1,
                                                ring_of_int k A2,
                                                ring_of_int k A3,
                                                ring_of_int k A4,
                                                ring_of_int k A6)) U) IN
                          {R | R IN group_carrier
                                     (ec_group(k,ring_of_int k A1,
                                               ring_of_int k A2,
                                               ring_of_int k A3,
                                               ring_of_int k A4,
                                               ring_of_int k A6)) /\
                               ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                                R}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `S:(A#A)option`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (S:(A#A)option)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(S:(A#A)option) IN
      group_carrier (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6))` THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `n:num`;
                 `S:(A#A)option`] EC_ZERO_COMPONENT_LIFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:(A#A)option` MP_TAC) THEN
  REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
  EXISTS_TAC `U:(A#A)option` THEN ASM_REWRITE_TAC[IN] THEN
  MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EC_CURVE_NEG THEN ASM_REWRITE_TAC[]);;

let VCO_MULT_GROUP = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q
        ==> !S. S IN group_carrier
                      (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6))
                ==> ?n. ~(n = 0) /\
                        group_pow (ec_group(k,ring_of_int k A1,
                                            ring_of_int k A2,
                                            ring_of_int k A3,
                                            ring_of_int k A4,
                                            ring_of_int k A6)) S n IN
                        {R | R IN group_carrier
                                   (ec_group(k,ring_of_int k A1,
                                             ring_of_int k A2,
                                             ring_of_int k A3,
                                             ring_of_int k A4,
                                             ring_of_int k A6)) /\
                             ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `S:(A#A)option` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `S:(A#A)option`] VCO_ZERO_COMPONENT_MULTIPLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`] MRE_GROUP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    UNDISCH_TAC
     `(S:(A#A)option) IN
      group_carrier (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6))` THEN
    ASM_REWRITE_TAC[IN];
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    STRIP_TAC THEN ASM_SIMP_TAC[IN_ELIM_THM; GROUP_POW]]);;

let VCO_CARD_GROUP = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q
        ==> !l e. prime l ==>
            FINITE
             {R | R IN {R | R IN group_carrier
                                  (ec_group(k,ring_of_int k A1,
                                            ring_of_int k A2,
                                            ring_of_int k A3,
                                            ring_of_int k A4,
                                            ring_of_int k A6)) /\
                           ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} /\
                  group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) R (l EXP e) =
                  group_id (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int k A6))} /\
            CARD
             {R | R IN {R | R IN group_carrier
                                  (ec_group(k,ring_of_int k A1,
                                            ring_of_int k A2,
                                            ring_of_int k A3,
                                            ring_of_int k A4,
                                            ring_of_int k A6)) /\
                           ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} /\
                  group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) R (l EXP e) =
                  group_id (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int k A6))} =
            l EXP e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `e:num`] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`;
                 `ec_zero_component (k:A ring) (v,m) (A1,A2,A3,A4,A6)`;
                 `l EXP e`] VCO_TORS_SET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC EC_ZERO_COMPONENT_POWER_TORSION_CARD_EVERY THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 4d: group forms of the Velu facts in the setting of the target: ph  *)
(* carries E_0 into E'_0, its kernel is <Q>, the image of a point of E[p]   *)
(* outside <Q> is outside E'_0 when Q is in E_0, and <Q> meets E_0          *)
(* trivially when Q is not in E_0.                                          *)
(* ------------------------------------------------------------------------- *)

let VCO_DROP_PH =
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    try fst(dest_var(lhs(concl th))) = "ph" with Failure _ -> false));;

let VCO_IM_GROUP = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p Q B1 B2 B3 B4 B6 u q v m ph.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6)) Q = p /\
        u IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov
         (ec_velu_quotient (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
           (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
             Q ((p - 1) DIV 2)))
         (u,ring_0 k,ring_0 k,ring_0 k) =
        (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
         ring_of_int k B4,ring_of_int k B6) /\
        prime q /\ ~(q = p) /\
        (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        (&q:int) divides ec_disc(integer_ring,B1,B2,B3,B4,B6) /\
        ~((&q:int) divides ec_c4(integer_ring,B1,B2,B3,B4,B6)) /\
        valuation_lies_over k (v,m) q /\ u IN v /\ ~(u IN m) /\
        ph = ec_cov_point k (u,ring_0 k,ring_0 k,ring_0 k) o
             ec_velu_map (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
              (group_carrier
                (subgroup_generated
                  (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)) {Q}))
        ==> !R. R IN {R | R IN group_carrier
                               (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                         ring_of_int k A3,ring_of_int k A4,
                                         ring_of_int k A6)) /\
                          ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}
                ==> ph R IN
                    {R | R IN group_carrier
                               (ec_group(k,ring_of_int k B1,ring_of_int k B2,
                                         ring_of_int k B3,ring_of_int k B4,
                                         ring_of_int k B6)) /\
                         ec_zero_component k (v,m) (B1,B2,B3,B4,B6) R}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `Q:(A#A)option`; `B1:int`; `B2:int`;
                 `B3:int`; `B4:int`; `B6:int`; `u:A`;
                 `ph:(A#A)option->(A#A)option`] VCO_PHI_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ker") (LABEL_TAC "coords")))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`;
                 `B6:int`] MRE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  VCO_DROP_PH THEN
  X_GEN_TAC `R:(A#A)option` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (R:(A#A)option)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(R:(A#A)option) IN
      group_carrier (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6))` THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> MP_TAC(CONJUNCT1(MATCH_MP VCO_HOM_FACTS th))) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `(R:(A#A)option) IN
    group_carrier
     (subgroup_generated
       (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)) {Q})`
  THENL
   [USE_THEN "ker" (MP_TAC o SPEC `R:(A#A)option`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ec_zero_component];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x1 y1. R = SOME(x1:A,y1:A)`
   (X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `y1:A` SUBST_ALL_TAC)) THENL
   [UNDISCH_TAC
     `~((R:(A#A)option) IN
        group_carrier
         (subgroup_generated
           (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)) {Q}))` THEN
    MP_TAC(ISPECL
     [`ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int (k:A ring) A6)`;
      `group_carrier
        (subgroup_generated
          (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int (k:A ring) A6)) {Q})`]
     IN_SUBGROUP_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    STRUCT_CASES_TAC(ISPEC `R:(A#A)option` (cases "option")) THEN
    ASM_REWRITE_TAC[option_INJ] THEN MESON_TAC[PAIR];
    ALL_TAC] THEN
  USE_THEN "coords" (MP_TAC o SPECL [`x1:A`; `y1:A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC EC_VELU_ZERO_COMPONENT_IMAGE THEN EXISTS_TAC `q:num` THEN
  ASM_REWRITE_TAC[]);;

let VCO_KER_GROUP = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p Q B1 B2 B3 B4 B6 u q v m ph.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6)) Q = p /\
        u IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov
         (ec_velu_quotient (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
           (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
             Q ((p - 1) DIV 2)))
         (u,ring_0 k,ring_0 k,ring_0 k) =
        (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
         ring_of_int k B4,ring_of_int k B6) /\
        prime q /\ ~(q = p) /\
        (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        (&q:int) divides ec_disc(integer_ring,B1,B2,B3,B4,B6) /\
        ~((&q:int) divides ec_c4(integer_ring,B1,B2,B3,B4,B6)) /\
        valuation_lies_over k (v,m) q /\ u IN v /\ ~(u IN m) /\
        ph = ec_cov_point k (u,ring_0 k,ring_0 k,ring_0 k) o
             ec_velu_map (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
              (group_carrier
                (subgroup_generated
                  (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)) {Q}))
        ==> !R. R IN group_carrier
                      (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6))
                ==> (ph R = group_id (ec_group(k,ring_of_int k B1,
                                               ring_of_int k B2,
                                               ring_of_int k B3,
                                               ring_of_int k B4,
                                               ring_of_int k B6)) <=>
                     R IN group_carrier
                           (subgroup_generated
                             (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6)) {Q}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `Q:(A#A)option`; `B1:int`; `B2:int`;
                 `B3:int`; `B4:int`; `B6:int`; `u:A`;
                 `ph:(A#A)option->(A#A)option`] VCO_PHI_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ker") (LABEL_TAC "coords")))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`;
                 `B6:int`] MRE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  VCO_DROP_PH THEN
  X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
  USE_THEN "ker" (MP_TAC o SPEC `R:(A#A)option`) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `(R:(A#A)option) IN
      group_carrier (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6))` THEN
    ASM_REWRITE_TAC[IN];
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]]);;

let VCO_JDS_GROUP = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p Q B1 B2 B3 B4 B6 u q v m ph.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6)) Q = p /\
        u IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov
         (ec_velu_quotient (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
           (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
             Q ((p - 1) DIV 2)))
         (u,ring_0 k,ring_0 k,ring_0 k) =
        (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
         ring_of_int k B4,ring_of_int k B6) /\
        prime q /\ ~(q = p) /\
        (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        (&q:int) divides ec_disc(integer_ring,B1,B2,B3,B4,B6) /\
        ~((&q:int) divides ec_c4(integer_ring,B1,B2,B3,B4,B6)) /\
        valuation_lies_over k (v,m) q /\ u IN v /\ ~(u IN m) /\
        ph = ec_cov_point k (u,ring_0 k,ring_0 k,ring_0 k) o
             ec_velu_map (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
              (group_carrier
                (subgroup_generated
                  (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)) {Q}))
        ==> group_carrier
             (subgroup_generated
               (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6)) {Q}) SUBSET
            {R | R IN group_carrier
                       (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6)) /\
                 ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}
            ==> !W. W IN group_carrier
                          (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6)) /\
                    group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6)) W p =
                    group_id (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6)) /\
                    ph W IN
                    {R | R IN group_carrier
                               (ec_group(k,ring_of_int k B1,ring_of_int k B2,
                                         ring_of_int k B3,ring_of_int k B4,
                                         ring_of_int k B6)) /\
                         ec_zero_component k (v,m) (B1,B2,B3,B4,B6) R}
                    ==> W IN group_carrier
                              (subgroup_generated
                                (ec_group (k,ring_of_int k A1,
                                           ring_of_int k A2,
                                           ring_of_int k A3,
                                           ring_of_int k A4,
                                           ring_of_int k A6)) {Q})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `Q:(A#A)option`; `B1:int`; `B2:int`;
                 `B3:int`; `B4:int`; `B6:int`; `u:A`;
                 `ph:(A#A)option->(A#A)option`] VCO_PHI_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ker") (LABEL_TAC "coords")))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`;
                 `B6:int`] MRE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `W:(A#A)option` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `(W:(A#A)option) IN
    group_carrier
     (subgroup_generated
       (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)) {Q})` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (Q:(A#A)option)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(Q:(A#A)option) IN
      group_carrier
       (subgroup_generated
         (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6)) {Q})`
    MP_TAC THENL
     [MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
      ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; IN_SING; NOT_IN_EMPTY];
      UNDISCH_TAC
       `group_carrier
         (subgroup_generated
           (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,
                      ring_of_int k A6)) {Q}) SUBSET
        {R | R IN group_carrier
                   (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)) /\
             ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)}` THEN
      SIMP_TAC[SUBSET; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (W:(A#A)option)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(W:(A#A)option) IN
      group_carrier (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6))` THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `Q:(A#A)option`; `B1:int`; `B2:int`;
                 `B3:int`; `B4:int`; `B6:int`; `u:A`; `q:num`; `v:A->bool`;
                 `m:A->bool`; `W:(A#A)option`]
    EC_VELU_TORSION_IMAGE_NOT_ZERO_COMPONENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ec_tors; IN_ELIM_THM]; ALL_TAC] THEN
  UNDISCH_TAC
   `ec_zero_component k (v,m) (B1,B2,B3,B4,B6)
     ((ph:(A#A)option->(A#A)option) W)` THEN
  ASM_REWRITE_TAC[o_THM] THEN MESON_TAC[]);;

let VCO_TRIV_GROUP = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p Q q v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6)) Q = p /\
        prime q /\ valuation_lies_over k (v,m) q
        ==> ~(group_carrier
               (subgroup_generated
                 (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6)) {Q}) SUBSET
              {R | R IN group_carrier
                         (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6)) /\
                   ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R})
            ==> !R. R IN group_carrier
                          (subgroup_generated
                            (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6)) {Q}) /\
                    R IN {R | R IN group_carrier
                                     (ec_group(k,ring_of_int k A1,
                                               ring_of_int k A2,
                                               ring_of_int k A3,
                                               ring_of_int k A4,
                                               ring_of_int k A6)) /\
                              ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}
                    ==> R = group_id (ec_group(k,ring_of_int k A1,
                                               ring_of_int k A2,
                                               ring_of_int k A3,
                                               ring_of_int k A4,
                                               ring_of_int k A6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `R:(A#A)option` THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
    VCO_ZERO_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `~((Q:(A#A)option) IN
      {R | R IN group_carrier
                 (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)) /\
           ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R})`
  ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `2 * ((p - 1) DIV 2) + 1 = p` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_ODD) THEN ASM_REWRITE_TAC[ODD_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST1_TAC) THEN
    REWRITE_TAC[ARITH_RULE `SUC(2 * r) - 1 = 2 * r`] THEN
    SIMP_TAC[DIV_MULT; ARITH_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `Q:(A#A)option`; `(p - 1) DIV 2`]
    VLA_EC_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "del") (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (LABEL_TAC "facts"))))))) THEN
  ASM_CASES_TAC `R:(A#A)option = NONE` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?j. j IN 1..(p - 1) DIV 2 /\
        group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)) Q j IN
        {R | R IN group_carrier
                   (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)) /\
             ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)}`
  (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN
     `(R:(A#A)option) IN
      group_carrier
       (subgroup_generated
         (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6)) {Q}) DELETE NONE`
    MP_TAC THENL [ASM_REWRITE_TAC[IN_DELETE]; ALL_TAC] THEN
    USE_THEN "del" SUBST1_TAC THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
    BETA_TAC THEN
    DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THENL
     [UNDISCH_TAC
       `R IN {R | R IN group_carrier
                        (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)) /\
                  ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                   (R:(A#A)option)}` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "facts" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)) Q j =
      ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (R:(A#A)option)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC EC_NEG_NEG THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int (k:A ring) A6)`;
      `{R | R IN group_carrier
                  (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6)) /\
            ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)}`;
      `R:(A#A)option`] IN_SUBGROUP_INV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6)) Q p =
    group_id (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int (k:A ring) A6))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int (k:A ring) A6)`;
      `Q:(A#A)option`; `p:num`] GROUP_POW_EQ_ID) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:num) < p /\ ~(j = 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(j:num) IN 1..(p - 1) DIV 2` THEN
    REWRITE_TAC[IN_NUMSEG] THEN
    UNDISCH_TAC `2 * ((p - 1) DIV 2) + 1 = p` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int (k:A ring) A6)`;
    `{R | R IN group_carrier
                (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6)) /\
          ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)}`;
    `Q:(A#A)option`; `p:num`; `j:num`] VLC_POW_IN_SUBGROUP) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 4e: the counting argument assembled in the abstract setting:         *)
(* ph^-1(Z0') = Z0 + K from the l-cases, the p-case, lifting and the torsion *)
(* of G/Z0.                                                                  *)
(* ------------------------------------------------------------------------- *)

let VCO_COMBINE = prove
 (`!G G' (ph:A->B) Z0 Z0' K p.
        abelian_group G /\ group_homomorphism(G,G') ph /\ prime p /\
        Z0 subgroup_of G /\ Z0' subgroup_of G' /\ K subgroup_of G /\
        (!R. R IN Z0 ==> ph R IN Z0') /\
        (!R. R IN group_carrier G ==> (ph R = group_id G' <=> R IN K)) /\
        (!R. R IN K ==> group_pow G R p = group_id G) /\
        (!n S. ~(n = 0) /\ S IN group_carrier G /\ group_pow G S n IN Z0
               ==> ?W. W IN group_carrier G /\
                       group_pow G W n = group_id G /\
                       group_mul G S (group_inv G W) IN Z0) /\
        (!S. S IN group_carrier G ==> ?n. ~(n = 0) /\ group_pow G S n IN Z0) /\
        (K SUBSET Z0
         ==> !W. W IN group_carrier G /\ group_pow G W p = group_id G /\
                 ph W IN Z0'
                 ==> W IN K) /\
        (~(K SUBSET Z0) ==> !R. R IN K /\ R IN Z0 ==> R = group_id G) /\
        (!l e. prime l
               ==> FINITE {R | R IN Z0 /\
                               group_pow G R (l EXP e) = group_id G} /\
                   CARD {R | R IN Z0 /\
                             group_pow G R (l EXP e) = group_id G} =
                   l EXP e) /\
        (!l e. prime l
               ==> FINITE {R | R IN Z0' /\
                               group_pow G' R (l EXP e) = group_id G'} /\
                   CARD {R | R IN Z0' /\
                             group_pow G' R (l EXP e) = group_id G'} =
                   l EXP e)
        ==> !S. S IN group_carrier G
                ==> (ph S IN Z0' <=>
                     ?R. R IN K /\ group_mul G S (group_inv G R) IN Z0)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ab hom p z0 z0' ks im kerK kp lift fin jds triv card card'" THEN
  SUBGOAL_THEN
   `!R. R IN group_carrier G /\ (ph:A->B) R = group_id G' ==> R IN K`
  (LABEL_TAC "ker") THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{R | R IN group_carrier G /\ (ph:A->B) R IN Z0'} subgroup_of G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `G':B group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Z0:A->bool) SUBSET group_carrier G /\ K SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `Z0:A->bool`; `K:A->bool`;
                 `{R | R IN group_carrier G /\ (ph:A->B) R IN Z0'}`;
                 `p:num`] VCO_ABSTRACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
       [ASM SET_TAC[]; USE_THEN "im" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `R:A` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(R:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
      SUBGOAL_THEN `(ph:A->B) R = group_id G'` SUBST1_TAC THENL
       [ASM_SMT_TAC[]; MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`l:num`; `W:A`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`G:A group`; `G':B group`; `ph:A->B`; `Z0:A->bool`; `Z0':B->bool`;
        `K:A->bool`; `p:num`; `l:num`; `W:A`] VCO_LCASE) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "card" (MP_TAC o C MP (ASSUME `prime l`) o
        SPECL [`l:num`; `1`]) THEN
      USE_THEN "card'" (MP_TAC o C MP (ASSUME `prime l`) o
        SPECL [`l:num`; `1`]) THEN
      REWRITE_TAC[EXP_1] THEN SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`U:A`; `R:A`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`G:A group`; `G':B group`; `ph:A->B`; `Z0:A->bool`; `Z0':B->bool`;
        `K:A->bool`; `p:num`; `U:A`; `R:A`] VCO_PCASE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
       [USE_THEN "triv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "card" (MP_TAC o C MP (ASSUME `prime p`) o
        SPECL [`p:num`; `2`]) THEN
      USE_THEN "card'" (MP_TAC o C MP (ASSUME `prime p`) o
        SPECL [`p:num`; `2`]) THEN
      SIMP_TAC[]];
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(LABEL_TAC "abs")] THEN
  X_GEN_TAC `S:A` THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN USE_THEN "abs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `R:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(R:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  USE_THEN "hom" (MP_TAC o MATCH_MP VCO_HOM_FACTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2
    (K ALL_TAC) (LABEL_TAC "div"))) THEN
  SUBGOAL_THEN
   `(ph:A->B) S = ph(group_mul G S (group_inv G R))`
  SUBST1_TAC THENL
   [USE_THEN "div" (MP_TAC o SPECL [`S:A`; `R:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `(ph:A->B) R = group_id G'` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GROUP_INV_ID] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_MUL_RID THEN USE_THEN "car" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    USE_THEN "im" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 5: the target. "If": ph(P) = ph(P - R) is in E'_0 by                 *)
(* EC_VELU_ZERO_COMPONENT_IMAGE. "Only if": the counting argument of         *)
(* VCO_COMBINE.                                                              *)
(* ------------------------------------------------------------------------- *)

let EC_VELU_ZERO_COMPONENT_IFF = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p Q B1 B2 B3 B4 B6 u q v m x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6)) Q = p /\
        u IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov
         (ec_velu_quotient (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
           (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
             Q ((p - 1) DIV 2)))
         (u,ring_0 k,ring_0 k,ring_0 k) =
        (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
         ring_of_int k B4,ring_of_int k B6) /\
        prime q /\ ~(q = p) /\
        (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        (&q:int) divides ec_disc(integer_ring,B1,B2,B3,B4,B6) /\
        ~((&q:int) divides ec_c4(integer_ring,B1,B2,B3,B4,B6)) /\
        valuation_lies_over k (v,m) q /\ u IN v /\ ~(u IN m) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (SOME(x,y)) /\
        ~(SOME(x,y) IN
          group_carrier
           (subgroup_generated
             (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6)) {Q}))
        ==> (ec_zero_component k (v,m) (B1,B2,B3,B4,B6)
              (ec_cov_point k (u,ring_0 k,ring_0 k,ring_0 k)
                (SOME(ec_velu_xs (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)
                       (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6)
                          Q ((p - 1) DIV 2)) x,
                      ec_velu_ys (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)
                       (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6)
                          Q ((p - 1) DIV 2)) x y))) <=>
             ?R. R IN group_carrier
                       (subgroup_generated
                         (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6)) {Q}) /\
                 ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                  (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                    (SOME(x,y))
                    (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) R)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ABBREV_TAC
   `ph = ec_cov_point k (u,ring_0 k,ring_0 k,ring_0 k) o
         ec_velu_map (k,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
          (group_carrier
            (subgroup_generated
              (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int (k:A ring) A6)) {Q}))` THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `Q:(A#A)option`; `B1:int`; `B2:int`;
                 `B3:int`; `B4:int`; `B6:int`; `u:A`;
                 `ph:(A#A)option->(A#A)option`] VCO_PHI_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "coords")))))) THEN
  MP_TAC(ISPECL
   [`ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int (k:A ring) A6)`;
    `ec_group (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
               ring_of_int k B4,ring_of_int (k:A ring) B6)`;
    `ph:(A#A)option->(A#A)option`;
    `{R | R IN group_carrier
               (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int (k:A ring) A6)) /\
          ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}`;
    `{R | R IN group_carrier
               (ec_group (k,ring_of_int k B1,ring_of_int k B2,
                          ring_of_int k B3,ring_of_int k B4,
                          ring_of_int (k:A ring) B6)) /\
          ec_zero_component k (v,m) (B1,B2,B3,B4,B6) R}`;
    `group_carrier
      (subgroup_generated
        (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int (k:A ring) A6)) {Q})`;
    `p:num`] VCO_COMBINE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ABELIAN_EC_GROUP THEN ASM_REWRITE_TAC[RING_OF_INT];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC VCO_ZERO_SUBGROUP THEN EXISTS_TAC `q:num` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC VCO_ZERO_SUBGROUP THEN EXISTS_TAC `q:num` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `p:num`; `Q:(A#A)option`; `B1:int`; `B2:int`;
                   `B3:int`; `B4:int`; `B6:int`; `u:A`; `q:num`; `v:A->bool`;
                   `m:A->bool`; `ph:(A#A)option->(A#A)option`]
        VCO_IM_GROUP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN MATCH_ACCEPT_TAC];
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `p:num`; `Q:(A#A)option`; `B1:int`; `B2:int`;
                   `B3:int`; `B4:int`; `B6:int`; `u:A`; `q:num`; `v:A->bool`;
                   `m:A->bool`; `ph:(A#A)option->(A#A)option`]
        VCO_KER_GROUP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN MATCH_ACCEPT_TAC];
      X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`] MRE_GROUP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      UNDISCH_TAC
       `group_carrier
         (subgroup_generated
           (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,
                      ring_of_int k A6)) {Q})
        SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int (k:A ring) A6) p` THEN
      REWRITE_TAC[SUBSET; ec_tors; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `R:(A#A)option`) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
        VCO_LIFT_GROUP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN MATCH_ACCEPT_TAC];
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
        VCO_MULT_GROUP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN MATCH_ACCEPT_TAC];
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `p:num`; `Q:(A#A)option`; `B1:int`; `B2:int`;
                   `B3:int`; `B4:int`; `B6:int`; `u:A`; `q:num`; `v:A->bool`;
                   `m:A->bool`; `ph:(A#A)option->(A#A)option`]
        VCO_JDS_GROUP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN MATCH_ACCEPT_TAC];
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`; `p:num`; `Q:(A#A)option`; `q:num`;
                     `v:A->bool`; `m:A->bool`] VCO_TRIV_GROUP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN MATCH_ACCEPT_TAC];
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
        VCO_CARD_GROUP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN MATCH_ACCEPT_TAC];
      MP_TAC(ISPECL [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`;
                     `B6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
        VCO_CARD_GROUP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN MATCH_ACCEPT_TAC]];
    DISCH_THEN(LABEL_TAC "main")] THEN
  USE_THEN "coords" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `SOME(x:A,y:A) IN
    group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ph:(A#A)option->(A#A)option) (SOME(x,y)) IN
    group_carrier (ec_group (k,ring_of_int k B1,ring_of_int k B2,
                             ring_of_int k B3,ring_of_int k B4,
                             ring_of_int k B6))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> MP_TAC(CONJUNCT1(MATCH_MP VCO_HOM_FACTS th))) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "main" (MP_TAC o SPEC `SOME(x:A,y:A)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC
   `(R:(A#A)option) IN
    group_carrier
     (subgroup_generated
       (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)) {Q})` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `a ==> (a /\ b <=> b)`) THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (R:(A#A)option)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(R:(A#A)option) IN
      group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6))`
    MP_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ASM_REWRITE_TAC[IN]];
    ALL_TAC] THEN
  REWRITE_TAC[IN] THEN MATCH_MP_TAC EC_CURVE_ADD THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EC_CURVE_NEG THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Quotient data for Galois-stable cyclic subgroups.                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Changes of variables (u,0,0,0) and the Velu map in coordinates.           *)
(* ------------------------------------------------------------------------- *)

let QDT_COV_POINT_MAP = prove
 (`!k (g:A->A) a1 a2 a3 a4 a6 u P.
        field k /\ ring_homomorphism(k,k) g /\
        u IN ring_carrier k /\ g u = u /\
        ec_curve(k,a1,a2,a3,a4,a6) P
        ==> ec_cov_point k (u,ring_0 k,ring_0 k,ring_0 k) (ec_map g P) =
            ec_map g (ec_cov_point k (u,ring_0 k,ring_0 k,ring_0 k) P)`,
  REPLICATE_TAC 8 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point; ec_map;
              ec_curve] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  FIND_ASSUM (fun fth -> FIND_ASSUM (fun hth ->
    CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV fth hth)))
    `ring_homomorphism(k,k) (g:A->A)`) `field(k:A ring)` THEN
  ASM_REWRITE_TAC[]);;

(* The Velu map at an affine point outside <q> in coordinates.               *)

let QDT_VELU_MAP_SUMMING_SET = prove
 (`!f a1 a2 a3 a4 a6:A q n x y.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) q = 2 * n + 1 /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ~(SOME(x,y) IN
          group_carrier(subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q}))
        ==> ec_velu_map(f,a1,a2,a3,a4,a6)
              (group_carrier
                (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q}))
              (SOME(x,y)) =
            SOME(ec_velu_xs(f,a1,a2,a3,a4,a6)
                   (ec_summing_set(f,a1,a2,a3,a4,a6) q n) x,
                 ec_velu_ys(f,a1,a2,a3,a4,a6)
                   (ec_summing_set(f,a1,a2,a3,a4,a6) q n) x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] VLA_EC_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] VLA_SUMMING_SET_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sfacts")) THEN
  SUBGOAL_THEN
   `!p. p IN ec_summing_set(f,a1,a2,a3,a4,a6) q n ==> ~(x:A = FST p)`
  (LABEL_TAC "xhyp") THENL
   [X_GEN_TAC `p:A#A` THEN DISCH_TAC THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    USE_THEN "sfacts" (MP_TAC o SPEC `p:A#A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `SOME(p:A#A)`; `SOME(x:A,y:A)`] VLB_SAME_X) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[option_DISTINCT; ec_coords; FST]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `group_carrier(subgroup_generated
                      (ec_group(f:A ring,a1,a2,a3,a4,a6)) {q})`]
      VIN_GROUP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. r IN group_carrier(subgroup_generated
                (ec_group(f:A ring,a1,a2,a3,a4,a6)) {q}) /\ ~(r = NONE)
        ==> FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) (SOME(x,y)) r)) IN
            ring_carrier f /\
            SND(ec_coords(ec_add(f,a1,a2,a3,a4,a6) (SOME(x,y)) r)) IN
            ring_carrier f /\
            FST(ec_coords r) IN ring_carrier f /\
            SND(ec_coords r) IN ring_carrier f`
  (LABEL_TAC "acar") THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC VLA_ADD_COORDS THEN
    EXISTS_TAC `group_carrier(subgroup_generated
                  (ec_group(f:A ring,a1,a2,a3,a4,a6)) {q})` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_velu_map] THEN
  SUBGOAL_THEN
   `ec_velu_px(f,a1,a2,a3,a4,a6)
      (group_carrier(subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q}))
      (SOME(x,y)) =
    ec_velu_xs(f,a1,a2,a3,a4,a6) (ec_summing_set(f,a1,a2,a3,a4,a6) q n)
      (x:A)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ec_velu_px; ec_velu_xs; ec_coords; FST] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `q:(A#A)option`; `n:num`;
                   `\r. ring_sub f
                         (FST(ec_coords(ec_add(f:A ring,a1,a2,a3,a4,a6)
                                          (SOME(x,y)) r)))
                         (FST(ec_coords r))`]
      VLA_SUM_PAIRS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:(A#A)option` THEN STRIP_TAC THEN
      USE_THEN "acar" (MP_TAC o SPEC `r:(A#A)option`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      REWRITE_TAC[] THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`xp:A`; `yp:A`] THEN DISCH_TAC THEN
    USE_THEN "sfacts" (MP_TAC o SPEC `(xp:A,yp:A)`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND] THEN STRIP_TAC] THEN
    USE_THEN "xhyp" (MP_TAC o SPEC `(xp:A,yp:A)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[FST] THEN DISCH_TAC] THEN
    REWRITE_TAC[FST; SND; ec_coords] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`; `xp:A`; `yp:A`] VLA_ORBIT_XY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_py(f,a1,a2,a3,a4,a6)
      (group_carrier(subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q}))
      (SOME(x,y)) =
    ec_velu_ys(f,a1,a2,a3,a4,a6) (ec_summing_set(f,a1,a2,a3,a4,a6) q n)
      (x:A) y`
  SUBST1_TAC THENL
   [REWRITE_TAC[ec_velu_py; ec_velu_ys; ec_coords; SND] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `q:(A#A)option`; `n:num`;
                   `\r. ring_sub f
                         (SND(ec_coords(ec_add(f:A ring,a1,a2,a3,a4,a6)
                                          (SOME(x,y)) r)))
                         (SND(ec_coords r))`]
      VLA_SUM_PAIRS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:(A#A)option` THEN STRIP_TAC THEN
      USE_THEN "acar" (MP_TAC o SPEC `r:(A#A)option`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      REWRITE_TAC[] THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [ring_sub] THEN AP_TERM_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_NEG o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`xp:A`; `yp:A`] THEN DISCH_TAC THEN
      USE_THEN "sfacts" (MP_TAC o SPEC `(xp:A,yp:A)`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND] THEN STRIP_TAC] THEN
      REWRITE_TAC[FST; SND; ec_velu_tq; ec_velu_uq; ec_vgx; ec_vgy] THEN
      RING_CARRIER_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`xp:A`; `yp:A`] THEN DISCH_TAC THEN
    USE_THEN "sfacts" (MP_TAC o SPEC `(xp:A,yp:A)`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND] THEN STRIP_TAC] THEN
    USE_THEN "xhyp" (MP_TAC o SPEC `(xp:A,yp:A)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[FST] THEN DISCH_TAC] THEN
    REWRITE_TAC[FST; SND; ec_coords] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`; `xp:A`; `yp:A`] VLA_ORBIT_XY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])];
    ALL_TAC] THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Generators of subgroups of prime order and of cyclic subgroups.           *)
(* ------------------------------------------------------------------------- *)

let QDT_PRIME_SUBGROUP = prove
 (`!G (L:A->bool) p.
        L subgroup_of G /\ FINITE L /\ CARD L = p /\ prime p
        ==> ?Q. Q IN L /\ group_element_order G Q = p /\
                group_carrier(subgroup_generated G {Q}) = L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?Q:A. Q IN L /\ ~(Q = group_id G)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[]
     `!P Q. ~(!R:A. P R ==> ~Q R) ==> ?R. P R /\ Q R`) THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(L:A->bool) SUBSET {group_id G}` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_SING] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`L:A->bool`; `{group_id G:A}`] CARD_SUBSET) THEN
    ASM_REWRITE_TAC[FINITE_SING; CARD_SING] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(Q:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `group_element_order G (Q:A) = p` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subgroup_generated G (L:A->bool)`; `Q:A`]
      GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_ELEMENT_ORDER_SUBGROUP_GENERATED] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [prime]) THEN
    DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
    ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_EQ_1];
    ALL_TAC] THEN
  EXISTS_TAC `Q:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated G {Q:A}) SUBSET L`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SING_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `Q:A`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ASM_REWRITE_TAC[]]);;

let QDT_CYCLIC_GENERATOR = prove
 (`!G (L:A->bool).
        L subgroup_of G /\ FINITE L /\ cyclic_group(subgroup_generated G L)
        ==> ?Q. Q IN L /\ group_carrier(subgroup_generated G {Q}) = L /\
                group_element_order G Q = CARD L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cyclic_group]) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `subgroup_generated G {Q:A} = subgroup_generated G L`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN
    ASM_REWRITE_TAC[SING_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated G {Q:A}) = L`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  EXISTS_TAC `Q:A` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC CARD_CYCLIC_SUBGROUP_ORDER THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The scale factor u = 1 / p^e of EC_VELU_RESCALE_INTEGRAL.                 *)
(* ------------------------------------------------------------------------- *)

let QDT_INV_POW_FACTS = prove
 (`!(k:A ring) p e.
        field k /\ ring_char k = 0 /\ prime p
        ==> ring_inv k (ring_pow k (ring_of_num k p) e) IN ring_carrier k /\
            ~(ring_inv k (ring_pow k (ring_of_num k p) e) = ring_0 k) /\
            !g. ring_homomorphism(k,k) g
                ==> g(ring_inv k (ring_pow k (ring_of_num k p) e)) =
                    ring_inv k (ring_pow k (ring_of_num k p) e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_pow k (ring_of_num k p) e IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL [SIMP_TAC[RING_POW; RING_OF_NUM]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM; RING_OF_NUM_EQ_0;
               DIVIDES_ZERO; PRIME_IMP_NZ] THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`] FIELD_HOMOMORPHISM_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`] RING_HOMOMORPHISM_POW) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
    RING_HOMOMORPHISM_RING_OF_NUM) THEN
  ASM_SIMP_TAC[RING_OF_NUM]);;

let QDT_INV_POW_UNIT = prove
 (`!(k:A ring) v m q p e.
        prime q /\ valuation_lies_over k (v,m) q /\ prime p /\ ~(p = q)
        ==> ring_inv k (ring_pow k (ring_of_num k p) e) IN v /\
            ~(ring_inv k (ring_pow k (ring_of_num k p) e) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`; `p:num`]
    VMU_NUM_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `P = ring_pow k (ring_of_num k p) e:A` THEN
  SUBGOAL_THEN `(P:A) IN v /\ ~(P IN m)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN CONJ_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num k p IN (m:A->bool))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC MRA_VAL_POW_M THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`; `e:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `P:A`]
    ZCC_VAL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_1 k = ring_mul k (P:A) (ring_inv k P)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_MUL_RINV THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    MRA_MEM_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The quotient datum for a Galois-stable subgroup of order p.               *)
(* ------------------------------------------------------------------------- *)

let EC_QUOTIENT_DATUM_PRIME = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p L.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        L subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        FINITE L /\ CARD L = p /\
        (!g R. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               R IN L
               ==> ec_map g R IN L)
        ==> ?B1 B2 B3 B4 B6 ph.
              ~(ec_disc(integer_ring,B1,B2,B3,B4,B6) = &0) /\
              group_homomorphism
               (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,ring_of_int k A6),
                ec_group (k,ring_of_int k B1,ring_of_int k B2,
                          ring_of_int k B3,ring_of_int k B4,ring_of_int k B6))
               ph /\
              (!R. ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) R
                   ==> (ph R = NONE <=> R IN L)) /\
              (!g R. g IN group_carrier
                       (galois_group(subfield_generated k {},k) I) /\
                     ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) R
                     ==> ph(ec_map g R) = ec_map g (ph R)) /\
              (!q. prime q /\ ~(q = p) /\
                   (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
                   ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))
                   ==> (&q:int) divides ec_disc(integer_ring,B1,B2,B3,B4,B6) /\
                       ~((&q:int) divides
                         ec_c4(integer_ring,B1,B2,B3,B4,B6)) /\
                       !v m R. valuation_lies_over k (v,m) q /\
                               ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                                         ring_of_int k A3,ring_of_int k A4,
                                         ring_of_int k A6) R
                               ==> (ec_zero_component k (v,m)
                                     (B1,B2,B3,B4,B6) (ph R) <=>
                                    ?S. S IN L /\
                                        ec_zero_component k (v,m)
                                         (A1,A2,A3,A4,A6)
                                         (ec_add (k,ring_of_int k A1,
                                                  ring_of_int k A2,
                                                  ring_of_int k A3,
                                                  ring_of_int k A4,
                                                  ring_of_int k A6)
                                           R
                                           (ec_neg (k,ring_of_int k A1,
                                                    ring_of_int k A2,
                                                    ring_of_int k A3,
                                                    ring_of_int k A4,
                                                    ring_of_int k A6) S))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "gst") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)`;
                 `L:(A#A)option->bool`; `p:num`] QDT_PRIME_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(A#A)option` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(Q:(A#A)option) IN group_carrier
     (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `2 * (p - 1) DIV 2 + 1 = p` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_ODD) THEN ASM_REWRITE_TAC[ODD_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST1_TAC) THEN
    REWRITE_TAC[ARITH_RULE `SUC(2 * r) - 1 = 2 * r`] THEN
    SIMP_TAC[DIV_MULT; ARITH_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_int k A1 IN ring_carrier k /\ ring_of_int k A2 IN ring_carrier k /\
    ring_of_int k A3 IN ring_carrier k /\ ring_of_int k A4 IN ring_carrier k /\
    ring_of_int (k:A ring) A6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) = ring_0 k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GXA_EC_DISC_INT_EQ; RING_OF_INT_EQ_0; INT_DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `Q:(A#A)option`]
    EC_VELU_RESCALE_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    USE_THEN "gst" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
                       `e:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ABBREV_TAC `u = ring_inv k (ring_pow k (ring_of_num k p) e):A` THEN
  DISCH_THEN(LABEL_TAC "cov") THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `e:num`] QDT_INV_POW_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ufix"))) THEN
  SUBGOAL_THEN
   `ec_velu_quotient (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
     (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
       Q ((p - 1) DIV 2)) =
    ec_velu (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6) L`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `Q:(A#A)option`; `(p - 1) DIV 2`]
      EC_VELU_QUOTIENT_SUMMING_SET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "cov" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "cov") THEN
  SUBGOAL_THEN
   `ec_velu_a4 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) L IN ring_carrier k /\
    ec_velu_a6 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6) L
    IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ec_velu_t (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) L IN ring_carrier k /\
      ec_velu_w (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int (k:A ring) A6) L
      IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ec_velu_t; ec_velu_w; RING_SUM]; ALL_TAC] THEN
    REWRITE_TAC[ec_velu_a4; ec_velu_a6] THEN CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
    `ec_cov_point k (u,ring_0 k,ring_0 k,ring_0 k) o
     ec_velu_map (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int (k:A ring) A6) L`] THEN
  ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `ec_group(ec_velu (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int (k:A ring) A6) L)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VELU_MAP_HOM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      USE_THEN "cov" (SUBST1_TAC o SYM) THEN REWRITE_TAC[ec_velu] THEN
      MATCH_MP_TAC EC_COV_GROUP_ISOMORPHISM THEN
      ASM_REWRITE_TAC[RING_0]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    REWRITE_TAC[VCO_COV_NONE] THEN
    MATCH_MP_TAC VELU_MAP_KERNEL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(k,k) (g:A->A)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_automorphism k (g:A->A)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM);
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. (g:A->A)(ring_of_int k n) = ring_of_int k n`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `g:A->A`]
      TMC_EC_MAP_AUTOMORPHISM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `g:A->A`; `L:(A#A)option->bool`]
      TMD_VELU_CORE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:(A#A)option` THEN DISCH_TAC THEN
      USE_THEN "gst" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `R:(A#A)option` o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC QDT_COV_POINT_MAP THEN
    MAP_EVERY EXISTS_TAC
     [`ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
      `ec_velu_a4 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int (k:A ring) A6) L`;
      `ec_velu_a6 (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int (k:A ring) A6) L`] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `L:(A#A)option->bool`;
                   `R:(A#A)option`] VELU_MAP_CURVE) THEN
    ASM_REWRITE_TAC[ec_velu];
    ALL_TAC] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] VALUATION_SUBRING_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:A->bool` (X_CHOOSE_THEN `m0:A->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `valuation_lies_over (k:A ring) (v0,m0) q` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v0:A->bool`; `m0:A->bool`; `p:num`;
                 `Q:(A#A)option`; `B1:int`; `B2:int`; `B3:int`; `B4:int`;
                 `B6:int`; `e:num`] EC_VELU_RESCALE_MULTIPLICATIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `R:(A#A)option`] THEN
  STRIP_TAC THEN ASM_CASES_TAC `(R:(A#A)option) IN L` THENL
   [ASM_REWRITE_TAC[ec_velu_map; ec_cov_point] THEN
    REWRITE_TAC[ec_zero_component] THEN EXISTS_TAC `R:(A#A)option` THEN
    ASM_SIMP_TAC[EC_ADD_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((R:(A#A)option) = NONE)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((R:(A#A)option) IN L)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `L:(A#A)option->bool`] VIN_GROUP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x y. (R:(A#A)option) = SOME(x,y)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC [`FST(ec_coords(R:(A#A)option))`;
                          `SND(ec_coords(R:(A#A)option))`] THEN
    ASM_SIMP_TAC[PAIR; VLA_SOME_COORDS];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `~(p:num = q)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`; `p:num`;
                 `e:num`] QDT_INV_POW_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `Q:(A#A)option`; `(p - 1) DIV 2`;
                 `x:A`; `y:A`] QDT_VELU_MAP_SUMMING_SET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `Q:(A#A)option`; `B1:int`; `B2:int`;
                 `B3:int`; `B4:int`; `B6:int`; `u:A`; `q:num`;
                 `v:A->bool`; `m:A->bool`; `x:A`; `y:A`]
    EC_VELU_ZERO_COMPONENT_IFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Group lemmas for composing quotient data.                                 *)
(* ------------------------------------------------------------------------- *)

(* If f has kernel K inside the subgroup L, then f R is in f(L) iff R is.   *)

let QDT_IMAGE_PREIMAGE = prove
 (`!G H (f:A->B) L K R.
        group_homomorphism(G,H) f /\ L subgroup_of G /\ K SUBSET L /\
        (!x. x IN group_carrier G ==> (f x = group_id H <=> x IN K)) /\
        R IN group_carrier G
        ==> (f R IN IMAGE f L <=> R IN L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  EQ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(S:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->B) S IN group_carrier H` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G R (group_inv G S) IN (K:A->bool)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `group_mul G R (group_inv G S):A`) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                                       MATCH_MP GROUP_HOMOMORPHISM_INV th;
                                       GROUP_INV]) THEN
    ASM_SIMP_TAC[GROUP_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN `R = group_mul G (group_mul G R (group_inv G S)) (S:A)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_INV;
                 GROUP_MUL_RID];
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM SET_TAC[]]);;

(* The order of f(L) from the kernel K inside L.                             *)

let QDT_IMAGE_CARD = prove
 (`!G H (f:A->B) L K.
        group_homomorphism(G,H) f /\ L subgroup_of G /\ FINITE L /\
        K SUBSET L /\
        (!x. x IN group_carrier G ==> (f x = group_id H <=> x IN K))
        ==> CARD K * CARD(IMAGE f L) = CARD L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `{x | x IN L /\ (f:A->B) x = group_id H} = K`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN L` THEN ASM_REWRITE_TAC[] THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (L:A->bool)`; `H:B group`;
                 `f:A->B`] CARD_GROUP_KERNEL_IMAGE) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP; group_kernel;
               group_image]);;

(* The image of a cyclic subgroup is cyclic.                                 *)

let QDT_CYCLIC_IMAGE = prove
 (`!G H (f:A->B) L.
        group_homomorphism(G,H) f /\ L subgroup_of G /\
        cyclic_group(subgroup_generated G L)
        ==> cyclic_group(subgroup_generated H (IMAGE f L))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CYCLIC_GROUP_EPIMORPHIC_IMAGE THEN
  EXISTS_TAC `subgroup_generated G (L:A->bool)` THEN
  EXISTS_TAC `f:A->B` THEN ASM_REWRITE_TAC[group_epimorphism] THEN
  SUBGOAL_THEN `IMAGE (f:A->B) L subgroup_of H` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED; SUBSET_REFL]);;

(* An endomorphism s that maps Q0 into <Q0> maps <Q0^n> into itself.        *)

let QDT_SUBGROUP_POW_STABLE = prove
 (`!G (s:A->A) Q0 n.
        group_homomorphism(G,G) s /\ Q0 IN group_carrier G /\
        s Q0 IN group_carrier(subgroup_generated G {Q0})
        ==> !R. R IN group_carrier(subgroup_generated G {group_pow G Q0 n})
                ==> s R IN
                    group_carrier(subgroup_generated G {group_pow G Q0 n})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_pow G Q0 n IN group_carrier G:A->bool` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  UNDISCH_TAC `(s:A->A) Q0 IN group_carrier(subgroup_generated G {Q0})` THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_BY_SING; IN_ELIM_THM; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:int` ASSUME_TAC) THEN
  X_GEN_TAC `R:A` THEN DISCH_THEN(X_CHOOSE_THEN `i:int` SUBST1_TAC) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_ZPOW th;
                                     MATCH_MP GROUP_HOMOMORPHISM_POW th]) THEN
  SUBGOAL_THEN
   `group_pow G (group_zpow G Q0 j) n = group_zpow G (group_pow G (Q0:A) n) j`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_NPOW; GSYM GROUP_ZPOW_MUL] THEN
    AP_TERM_TAC THEN REWRITE_TAC[INT_MUL_SYM];
    ALL_TAC] THEN
  EXISTS_TAC `j * i:int` THEN ASM_SIMP_TAC[GROUP_ZPOW_MUL]);;

(* An abelian identity: (R - s) - t = R - (s + t).                           *)

let QDT_ABELIAN_SUB_SUB = prove
 (`!G (R:A) s t.
        abelian_group G /\ R IN group_carrier G /\ s IN group_carrier G /\
        t IN group_carrier G
        ==> group_mul G (group_mul G R (group_inv G s)) (group_inv G t) =
            group_mul G R (group_inv G (group_mul G s t))`,
  REWRITE_TAC[abelian_group] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`group_inv G s:A`; `group_inv G t:A`]) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_INV_MUL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV]);;

(* Composing the class conditions: if Y1(f x) iff x - t is in Y0 for some t *)
(* in K (K inside L), then R - L meets Y0 iff f(R) - f(L) meets Y1.         *)

let QDT_CLASS_COMPOSE = prove
 (`!G H (f:A->B) L K (Y0:A->bool) (Y1:B->bool) R.
        group_homomorphism(G,H) f /\ abelian_group G /\
        L subgroup_of G /\ K subgroup_of G /\ K SUBSET L /\
        (!x. x IN group_carrier G
             ==> (Y1(f x) <=>
                  ?t. t IN K /\ Y0(group_mul G x (group_inv G t)))) /\
        R IN group_carrier G
        ==> ((?s. s IN IMAGE f L /\ Y1(group_mul H (f R) (group_inv H s))) <=>
             (?s. s IN L /\ Y0(group_mul G R (group_inv G s))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `L SUBSET group_carrier (G:A group) /\ K SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[EXISTS_IN_IMAGE] THEN
  SUBGOAL_THEN
   `!s. s IN L
        ==> (Y1(group_mul H (f R) (group_inv H ((f:A->B) s))) <=>
             ?t. t IN K /\
                 Y0(group_mul G (group_mul G R (group_inv G s))
                               (group_inv G t)))`
  (LABEL_TAC "cls") THENL
   [X_GEN_TAC `s:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(s:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul H (f R) (group_inv H ((f:A->B) s)) =
      f(group_mul G R (group_inv G s))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                                         MATCH_MP GROUP_HOMOMORPHISM_INV th;
                                         GROUP_INV]);
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "cls" (MP_TAC o SPEC `s:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `group_mul G s t:A` THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_MUL THEN
      ASM SET_TAC[];
      MP_TAC(ISPECL [`G:A group`; `R:A`; `s:A`; `t:A`]
        QDT_ABELIAN_SUB_SUB) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `s:A` THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "cls" (MP_TAC o SPEC `s:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `group_id G:A` THEN
    SUBGOAL_THEN `(s:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_RID; GROUP_MUL; GROUP_INV] THEN
    MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Homomorphisms of curve groups map curve points to curve points.           *)
(* ------------------------------------------------------------------------- *)

let QDT_EC_HOM_CURVE = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 (f:(A#A)option->(A#A)option) P.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\
        group_homomorphism
         (ec_group(k,a1,a2,a3,a4,a6),ec_group(k,b1,b2,b3,b4,b6)) f /\
        ec_curve(k,a1,a2,a3,a4,a6) P
        ==> ec_curve(k,b1,b2,b3,b4,b6) (f P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC
   `group_homomorphism
     (ec_group(k,a1,a2,a3,a4,a6),ec_group(k,b1,b2,b3,b4,b6))
     (f:(A#A)option->(A#A)option)` THEN
  ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `P:(A#A)option` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[IN]);;

(* ------------------------------------------------------------------------- *)
(* Cyclic subgroups of order p^e, by induction on e: the quotient by the     *)
(* subgroup L1 of order p first, then by the image of L.                     *)
(* ------------------------------------------------------------------------- *)

let EC_QUOTIENT_DATUM_PRIME_POWER = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p e L.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        L subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        FINITE L /\ CARD L = p EXP e /\
        cyclic_group(subgroup_generated
                      (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6)) L) /\
        (!g R. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               R IN L
               ==> ec_map g R IN L)
        ==> ?B1 B2 B3 B4 B6 ph.
              ~(ec_disc(integer_ring,B1,B2,B3,B4,B6) = &0) /\
              group_homomorphism
               (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,ring_of_int k A6),
                ec_group (k,ring_of_int k B1,ring_of_int k B2,
                          ring_of_int k B3,ring_of_int k B4,ring_of_int k B6))
               ph /\
              (!R. ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) R
                   ==> (ph R = NONE <=> R IN L)) /\
              (!g R. g IN group_carrier
                       (galois_group(subfield_generated k {},k) I) /\
                     ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) R
                     ==> ph(ec_map g R) = ec_map g (ph R)) /\
              (!q. prime q /\ ~(q = p) /\
                   (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
                   ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))
                   ==> (&q:int) divides ec_disc(integer_ring,B1,B2,B3,B4,B6) /\
                       ~((&q:int) divides
                         ec_c4(integer_ring,B1,B2,B3,B4,B6)) /\
                       !v m R. valuation_lies_over k (v,m) q /\
                               ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                                         ring_of_int k A3,ring_of_int k A4,
                                         ring_of_int k A6) R
                               ==> (ec_zero_component k (v,m)
                                     (B1,B2,B3,B4,B6) (ph R) <=>
                                    ?S. S IN L /\
                                        ec_zero_component k (v,m)
                                         (A1,A2,A3,A4,A6)
                                         (ec_add (k,ring_of_int k A1,
                                                  ring_of_int k A2,
                                                  ring_of_int k A3,
                                                  ring_of_int k A4,
                                                  ring_of_int k A6)
                                           R
                                           (ec_neg (k,ring_of_int k A1,
                                                    ring_of_int k A2,
                                                    ring_of_int k A3,
                                                    ring_of_int k A4,
                                                    ring_of_int k A6) S))))`,
  GEN_TAC THEN
  MAP_EVERY X_GEN_TAC [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                       `p:num`; `e:num`] THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`A6:int`; `A4:int`; `A3:int`; `A2:int`; `A1:int`] THEN
  SPEC_TAC(`e:num`,`e:num`) THEN INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN `L = {NONE:(A#A)option}` SUBST_ALL_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
      ASM_REWRITE_TAC[CARD_SING; EXP; SING_SUBSET; EMPTY_SUBSET] THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                     `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                     `ring_of_int k A6:A`; `L:(A#A)option->bool`]
        VIN_GROUP) THEN
      ASM_SIMP_TAC[RING_OF_INT; GXA_EC_DISC_INT_EQ; RING_OF_INT_EQ_0;
                   INT_DIVIDES_ZERO];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                          `\R:(A#A)option. R`] THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; IN_SING; NOT_IN_EMPTY] THEN
    REWRITE_TAC[UNWIND_THM2; ec_neg; ec_add] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "ih") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "gst") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `ring_of_int k A1 IN ring_carrier k /\ ring_of_int k A2 IN ring_carrier k /\
    ring_of_int k A3 IN ring_carrier k /\ ring_of_int k A4 IN ring_carrier k /\
    ring_of_int (k:A ring) A6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) = ring_0 k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GXA_EC_DISC_INT_EQ; RING_OF_INT_EQ_0; INT_DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)`;
                 `L:(A#A)option->bool`] QDT_CYCLIC_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q0:(A#A)option` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(Q0:(A#A)option) IN group_carrier
     (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `L1 = group_carrier
          (subgroup_generated
            (ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
            {group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6)) Q0 (p EXP e)})` THEN
  SUBGOAL_THEN
   `group_pow (ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
              Q0 (p EXP e) IN
    group_carrier
     (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6)) /\
    group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6))
              Q0 (p EXP e) IN L`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW] THEN MATCH_MP_TAC IN_SUBGROUP_POW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(L1:(A#A)option->bool) SUBSET L` ASSUME_TAC THENL
   [EXPAND_TAC "L1" THEN MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(L1:(A#A)option->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(L1:(A#A)option->bool) subgroup_of
    ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6)`
  ASSUME_TAC THENL
   [EXPAND_TAC "L1" THEN REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(L1:(A#A)option->bool) = p` ASSUME_TAC THENL
   [EXPAND_TAC "L1" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_CYCLIC_SUBGROUP_ORDER o
      lhand o snd) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_ELEMENT_ORDER_POW o
      lhand o snd) THEN
    ASM_REWRITE_TAC[EXP_EQ_0] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ; EXP; NUMBER_RULE `!a b:num. a divides b * a`]
    THEN DISCH_THEN SUBST1_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[DIV_MULT; EXP_EQ_0; PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> group_homomorphism
             (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6),
              ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6))
             (ec_map (g:A->A))`
  (LABEL_TAC "ghom") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM group_endomorphism] THEN
    MATCH_MP_TAC GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM THEN
    MATCH_MP_TAC TMC_EC_MAP_AUTOMORPHISM THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
      RING_HOMOMORPHISM_RING_OF_INT) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g R. g IN group_carrier(galois_group(subfield_generated k {},k) I)
          /\ R IN L1
          ==> ec_map (g:A->A) R IN L1`
  (LABEL_TAC "gst1") THENL
   [MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
    UNDISCH_TAC `(R:(A#A)option) IN L1` THEN EXPAND_TAC "L1" THEN
    SPEC_TAC(`R:(A#A)option`,`R:(A#A)option`) THEN
    MATCH_MP_TAC QDT_SUBGROUP_POW_STABLE THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `L1:(A#A)option->bool`]
    EC_QUOTIENT_DATUM_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
                       `ph1:(A#A)option->(A#A)option`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ker1") (CONJUNCTS_THEN2 (LABEL_TAC "gal1")
     (LABEL_TAC "mul1"))))) THEN
  SUBGOAL_THEN
   `ring_of_int k B1 IN ring_carrier k /\ ring_of_int k B2 IN ring_carrier k /\
    ring_of_int k B3 IN ring_carrier k /\ ring_of_int k B4 IN ring_carrier k /\
    ring_of_int (k:A ring) B6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
              ring_of_int k B4,ring_of_int (k:A ring) B6) = ring_0 k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GXA_EC_DISC_INT_EQ; RING_OF_INT_EQ_0; INT_DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier
          (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6))
        ==> (ph1 x = group_id
                      (ec_group(k,ring_of_int k B1,ring_of_int k B2,
                                ring_of_int k B3,ring_of_int k B4,
                                ring_of_int (k:A ring) B6)) <=>
             x IN L1)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`] VME_EC_GROUP) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k B1:A`; `ring_of_int k B2:A`;
                   `ring_of_int k B3:A`; `ring_of_int k B4:A`;
                   `ring_of_int k B6:A`] VME_EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `x:(A#A)option` THEN GEN_REWRITE_TAC LAND_CONV [IN] THEN
    DISCH_TAC THEN USE_THEN "ker1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!R. R IN L
        ==> ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int (k:A ring) A6) R`
  (LABEL_TAC "Lcur") THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `L:(A#A)option->bool`] VIN_GROUP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!R. ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int (k:A ring) A6) R
        ==> R IN group_carrier
                  (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6))`
  (LABEL_TAC "carA") THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`] VME_EC_GROUP) THEN
    ASM_SIMP_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!R. ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int (k:A ring) A6) R
        ==> ec_curve (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
                      ring_of_int k B4,ring_of_int k B6) (ph1 R)`
  (LABEL_TAC "c1") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QDT_EC_HOM_CURVE THEN
    MAP_EVERY EXISTS_TAC
     [`ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
      `ring_of_int k A4:A`; `ring_of_int k A6:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ph1:(A#A)option->(A#A)option) L subgroup_of
    ec_group(k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
             ring_of_int k B4,ring_of_int k B6)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(IMAGE (ph1:(A#A)option->(A#A)option) L)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD(IMAGE (ph1:(A#A)option->(A#A)option) L) = p EXP e`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)`;
      `ec_group(k:A ring,ring_of_int k B1,ring_of_int k B2,
                ring_of_int k B3,ring_of_int k B4,ring_of_int k B6)`;
      `ph1:(A#A)option->(A#A)option`; `L:(A#A)option->bool`;
      `L1:(A#A)option->bool`] QDT_IMAGE_CARD) THEN
    ASM_REWRITE_TAC[EXP; EQ_MULT_LCANCEL] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cyclic_group(subgroup_generated
     (ec_group(k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
               ring_of_int k B4,ring_of_int k B6))
     (IMAGE (ph1:(A#A)option->(A#A)option) L))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QDT_CYCLIC_IMAGE THEN
    EXISTS_TAC `ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g R. g IN group_carrier(galois_group(subfield_generated k {},k) I)
          /\ R IN IMAGE (ph1:(A#A)option->(A#A)option) L
          ==> ec_map (g:A->A) R IN IMAGE ph1 L`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    USE_THEN "gal1" (MP_TAC o SPECL [`g:A->A`; `R:(A#A)option`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "Lcur" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN USE_THEN "gst" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL
   [`B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
    `IMAGE (ph1:(A#A)option->(A#A)option) L`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`C1:int`; `C2:int`; `C3:int`; `C4:int`; `C6:int`;
                       `ph2:(A#A)option->(A#A)option`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ker2") (CONJUNCTS_THEN2 (LABEL_TAC "gal2")
     (LABEL_TAC "mul2"))))) THEN
  MAP_EVERY EXISTS_TAC
   [`C1:int`; `C2:int`; `C3:int`; `C4:int`; `C6:int`;
    `(ph2:(A#A)option->(A#A)option) o (ph1:(A#A)option->(A#A)option)`] THEN
  ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ec_group(k:A ring,ring_of_int k B1,ring_of_int k B2,
                         ring_of_int k B3,ring_of_int k B4,
                         ring_of_int k B6)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    USE_THEN "ker2" (MP_TAC o SPEC `(ph1:(A#A)option->(A#A)option) R`) THEN
    ANTS_TAC THENL
     [USE_THEN "c1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC QDT_IMAGE_PREIMAGE THEN
    MAP_EVERY EXISTS_TAC
     [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)`;
      `ec_group(k:A ring,ring_of_int k B1,ring_of_int k B2,
                ring_of_int k B3,ring_of_int k B4,ring_of_int k B6)`;
      `L1:(A#A)option->bool`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "carA" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
    USE_THEN "gal1" (MP_TAC o SPECL [`g:A->A`; `R:(A#A)option`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "gal2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "c1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  USE_THEN "mul1" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "iff1"))) THEN
  USE_THEN "mul2" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "iff2"))) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `R:(A#A)option`] THEN
  STRIP_TAC THEN
  USE_THEN "iff2" (MP_TAC o SPECL
   [`v:A->bool`; `m:A->bool`; `(ph1:(A#A)option->(A#A)option) R`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "c1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier
          (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6))
        ==> (ec_zero_component k (v,m) (B1,B2,B3,B4,B6)
              ((ph1:(A#A)option->(A#A)option) x) <=>
             ?t. t IN L1 /\
                 ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                  (group_mul
                    (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6))
                    x
                    (group_inv
                      (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int (k:A ring) A6)) t)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`] VME_EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `x:(A#A)option` THEN GEN_REWRITE_TAC LAND_CONV [IN] THEN
    DISCH_TAC THEN USE_THEN "iff1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
              ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)`;
    `ec_group(k:A ring,ring_of_int k B1,ring_of_int k B2,
              ring_of_int k B3,ring_of_int k B4,ring_of_int k B6)`;
    `ph1:(A#A)option->(A#A)option`; `L:(A#A)option->bool`;
    `L1:(A#A)option->bool`;
    `ec_zero_component (k:A ring) (v,m) (A1,A2,A3,A4,A6)`;
    `ec_zero_component (k:A ring) (v,m) (B1,B2,B3,B4,B6)`;
    `R:(A#A)option`] QDT_CLASS_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABELIAN_EC_GROUP THEN ASM_REWRITE_TAC[];
      USE_THEN "carA" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] VME_EC_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k B1:A`; `ring_of_int k B2:A`;
                 `ring_of_int k B3:A`; `ring_of_int k B4:A`;
                 `ring_of_int k B6:A`] VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecveluzero_iface;;
type_invention_error := ellport_ecveluzero_tie;;
