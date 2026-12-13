(* ========================================================================= *)
(* The semistable assembly relative to the Kummer step for the Tate curve:   *)
(* for an integer model semistable and peu ramifiee at an odd prime p (p |   *)
(* Delta implies p does not divide c4, and then p divides v_p(Delta)), if    *)
(* E_q[p](c) is a flat Galois module over Z_p for every q in pZ_p with p |   *)
(* v(q) (the Kummer step, which needs the uniformization), then E[p](c) is   *)
(* flat over Z_p (EC_FLAT_GALOIS_MODULE_SEMISTABLE_OF_TATE) and rho_{E,p} is *)
(* flat at p, also along a base change F_p -> kk                             *)
(* (EC_GALOIS_REP_FLAT_AT_SEMISTABLE_OF_TATE, _BASE_CHANGE_OF_TATE).         *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecflattwist.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecflatsemi_iface = !the_interface;;
let ellport_ecflatsemi_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Semistable and peu ramifiee at p: E[p] and rho_{E,p} flat.                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* E[p](c) is flat over Z_p at a semistable odd prime.                       *)
(* ------------------------------------------------------------------------- *)

(* q = Delta v in Z_p with Delta = p^(p m) D, D prime to p and v a unit, has *)
(* the shape of the Kummer step: q = p^(p m) (D v) with D v a unit           *)
(* (GFA_ZP_UNIT).                                                            *)

let FSA_TATE_PARAMETER_SHAPE = prove
 (`!p d m D q v.
        prime p /\ d = (&p:int) pow (p * m) * D /\ ~((&p:int) divides D) /\
        ring_unit (padic_integer_ring p) v /\
        q = ring_mul (padic_integer_ring p)
             (ring_of_int (padic_integer_ring p) d) v
        ==> ?e w. ring_unit (padic_integer_ring p) w /\
                  q = ring_mul (padic_integer_ring p)
                       (ring_pow (padic_integer_ring p)
                         (padic_integer_map p (&p)) (p * e)) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`m:num`;
    `ring_mul (padic_integer_ring p)
      (ring_of_int (padic_integer_ring p) D) v`] THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; GFA_ZP_UNIT] THEN
  REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_POW] THEN
  SUBGOAL_THEN
   `padic_integer_map p (&p) = ring_of_int (padic_integer_ring p) (&p)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
    MP_TAC(ISPECL [`integer_ring`; `padic_integer_ring p`;
                   `padic_integer_map p`] RING_HOMOMORPHISM_RING_OF_INT) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; INTEGER_RING_OF_INT;
                 I_THM];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
  ASM_SIMP_TAC[RING_POW; RING_OF_INT; RING_UNIT_IN_CARRIER]);;

let EC_FLAT_GALOIS_MODULE_SEMISTABLE_OF_TATE = prove
 (`!p (c:C ring) h A1 A2 A3 A4 A6 S4 S6.
        prime p /\ ~(p = 2) /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
         ==> ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
         ==> ?e D. ec_disc(integer_ring,A1,A2,A3,A4,A6) =
                   (&p:int) pow (p * e) * D /\
                   ~((&p:int) divides D)) /\
        S4 IN ring_carrier(powser_ring integer_ring {0}) /\
        S4 monomial_1 = &0 /\
        S6 IN ring_carrier(powser_ring integer_ring {0}) /\
        S6 monomial_1 = &0 /\ S6 (monomial_var 0) = --(&1) /\
        (!q. q IN ideal_generated (padic_integer_ring p)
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
                          (\i:num. q) S4),
                       (h o padic_integer_inclusion p)
                        (powser_extend (integer_ring,padic_integer_ring p)
                          (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)})
                          (ring_of_int (padic_integer_ring p))
                          (\i:num. q) S6)))
                    (ec_tors
                      (c,ring_1 c,ring_0 c,ring_0 c,
                       (h o padic_integer_inclusion p)
                        (powser_extend (integer_ring,padic_integer_ring p)
                          (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)})
                          (ring_of_int (padic_integer_ring p))
                          (\i:num. q) S4),
                       (h o padic_integer_inclusion p)
                        (powser_extend (integer_ring,padic_integer_ring p)
                          (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)})
                          (ring_of_int (padic_integer_ring p))
                          (\i:num. q) S6)) p))
                  (\g. ec_map g))
        ==> flat_galois_module
             (padic_integer_ring p,c) (h o padic_integer_inclusion p)
             (subgroup_generated
               (ec_group(c,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
                           ring_of_int c A4,ring_of_int c A6))
               (ec_tors(c,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
                          ring_of_int c A4,ring_of_int c A6) p))
             (\g. ec_map g)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `(&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [ALL_TAC; MATCH_MP_TAC GFA_TORS_FLAT THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`;
                 `S4:(num->num)->int`; `S6:(num->num)->int`]
    EC_TATE_PARAMETER_MULTIPLICATIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:num->int->bool`; `w:num->int->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?e w. ring_unit (padic_integer_ring p) w /\
          (q:num->int->bool) =
          ring_mul (padic_integer_ring p)
           (ring_pow (padic_integer_ring p)
             (padic_integer_map p (&p)) (p * e)) w`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FSA_TATE_PARAMETER_SHAPE THEN
    MAP_EVERY EXISTS_TAC
     [`ec_disc(integer_ring,A1,A2,A3,A4,A6)`; `e:num`; `D:int`;
      `w:num->int->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EC_FLAT_GALOIS_MODULE_MULTIPLICATIVE_OF_TATE THEN
  MAP_EVERY EXISTS_TAC
   [`S4:(num->num)->int`; `S6:(num->num)->int`; `q:num->int->bool`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ);
    FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* rho_{E,p} is flat at p, for given c, hc and e.                            *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_REP_FLAT_AT_SEMISTABLE_OF_TATE = prove
 (`!(k:A ring) (c:C ring) hc e A1 A2 A3 A4 A6 p P Q S4 S6.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) hc /\
        ring_monomorphism(k,c) e /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
         ==> ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
         ==> ?e D. ec_disc(integer_ring,A1,A2,A3,A4,A6) =
                   (&p:int) pow (p * e) * D /\
                   ~((&p:int) divides D)) /\
        S4 IN ring_carrier(powser_ring integer_ring {0}) /\
        S4 monomial_1 = &0 /\
        S6 IN ring_carrier(powser_ring integer_ring {0}) /\
        S6 monomial_1 = &0 /\ S6 (monomial_var 0) = --(&1) /\
        (!q. q IN ideal_generated (padic_integer_ring p)
                    {padic_integer_map p (&p)} /\
             ~(q = ring_0(padic_integer_ring p)) /\
             (?e w. ring_unit (padic_integer_ring p) w /\
                    q = ring_mul (padic_integer_ring p)
                          (ring_pow (padic_integer_ring p)
                            (padic_integer_map p (&p)) (p * e)) w)
             ==> flat_galois_module
                  (padic_integer_ring p,c) (hc o padic_integer_inclusion p)
                  (subgroup_generated
                    (ec_group
                      (c,ring_1 c,ring_0 c,ring_0 c,
                       (hc o padic_integer_inclusion p)
                        (powser_extend (integer_ring,padic_integer_ring p)
                          (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)})
                          (ring_of_int (padic_integer_ring p))
                          (\i:num. q) S4),
                       (hc o padic_integer_inclusion p)
                        (powser_extend (integer_ring,padic_integer_ring p)
                          (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)})
                          (ring_of_int (padic_integer_ring p))
                          (\i:num. q) S6)))
                    (ec_tors
                      (c,ring_1 c,ring_0 c,ring_0 c,
                       (hc o padic_integer_inclusion p)
                        (powser_extend (integer_ring,padic_integer_ring p)
                          (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)})
                          (ring_of_int (padic_integer_ring p))
                          (\i:num. q) S4),
                       (hc o padic_integer_inclusion p)
                        (powser_extend (integer_ring,padic_integer_ring p)
                          (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)})
                          (ring_of_int (padic_integer_ring p))
                          (\i:num. q) S6)) p))
                  (\g. ec_map g)) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) p (P,Q)
        ==> galois_rep_flat_at (subfield_generated k {},k) I
             (integer_mod_ring p) {ring_0(integer_mod_ring p)}
             (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) p (P,Q)) p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(integer_mod_ring p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `integer_mod_ring p`; `{ring_0(integer_mod_ring p)}`;
    `ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,
                    ring_of_int (k:A ring) A6) p (P:(A#A)option,Q)`;
    `p:num`; `c:C ring`;
    `hc:((num->int->bool)#(num->int->bool)->bool)->C`; `e:A->C`]
   GALOIS_REP_FLAT_AT_OF_PADIC) THEN
  ASM_SIMP_TAC[FIELD_IMP_LOCAL_RING; FIELD_IMP_NOETHERIAN_RING;
               PROPER_IDEAL_0; FIELD_IMP_NONTRIVIAL_RING] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`] GXB_QBAR_CURVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                   `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
                   `Q:(A#A)option`] EC_GALOIS_REP_RESIDUAL) THEN
    ASM_REWRITE_TAC[I_THM] THEN SIMP_TAC[RESIDUAL_GALOIS_REP_ADIC];
    ALL_TAC] THEN
  REWRITE_TAC[galois_rep_flat_at_padic] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`ring_carrier(quotient_ring (integer_mod_ring p)
                     {ring_0(integer_mod_ring p)})`;
      `ring_carrier(integer_mod_ring p)`] CARD_LE_FINITE) THEN
    ASM_SIMP_TAC[CARD_LE_QUOTIENT_RING; RING_IDEAL_0;
                 FINITE_INTEGER_MOD_RING; PRIME_IMP_NZ];
    ALL_TAC] THEN
  X_GEN_TAC `J:int->bool` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `J:int->bool` o CONJUNCT2 o
    GEN_REWRITE_RULE I [FIELD_EQ_TRIVIAL_IDEALS]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [MATCH_MP_TAC(ISPECL
     [`k:A ring`; `c:C ring`;
      `hc:((num->int->bool)#(num->int->bool)->bool)->C`; `e:A->C`;
      `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`;
      `P:(A#A)option`; `Q:(A#A)option`] EC_FLAT_GALOIS_MODULE_MATRIX) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL
     [`p:num`; `c:C ring`;
      `hc:((num->int->bool)#(num->int->bool)->bool)->C`;
      `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
      `S4:(num->num)->int`; `S6:(num->num)->int`]
     EC_FLAT_GALOIS_MODULE_SEMISTABLE_OF_TATE) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC GFA_FLAT_TRIVIAL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                     `hc:((num->int->bool)#(num->int->bool)->bool)->C`]
        PADIC_INTEGER_RING_EMBEDDED) THEN
      ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                   RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ASM_SIMP_TAC[TRIVIAL_QUOTIENT_RING; proper_ideal; PSUBSET_IRREFL]]]);;

(* ------------------------------------------------------------------------- *)
(* rho_{E,p} along a base change F_p -> kk.                                  *)
(* ------------------------------------------------------------------------- *)

(* The first two conjuncts of FBC_REP_FACTS, which do not need good          *)
(* reduction: kk/{0} is finite, and rho_{E,p} takes matrix values over F_p   *)
(* on the Galois group of Z_(p).                                             *)

let FSA_REP_FACTS = prove
 (`!(k:A ring) (kk:K ring) A1 A2 A3 A4 A6 p P Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ FINITE(ring_carrier kk) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) p (P,Q)
        ==> FINITE(ring_carrier(quotient_ring kk {ring_0 kk})) /\
            (!g. g IN group_carrier
                       (galois_group
                         (subring_generated k (rat_localized_at k p),k)
                         (\x. x))
                 ==> ring_matrix (integer_mod_ring p)
                      (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) p (P,Q) g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`ring_carrier(quotient_ring (kk:K ring) {ring_0 kk})`;
      `ring_carrier(kk:K ring)`] CARD_LE_FINITE) THEN
    ASM_SIMP_TAC[CARD_LE_QUOTIENT_RING; RING_IDEAL_0];
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`] GXB_QBAR_CURVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
                   `I:A->A`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
                   `Q:(A#A)option`] EC_GALOIS_REP_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[I_THM; PRIME_IMP_NZ] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP;
                IN_ELIM_THM] THEN
    SIMP_TAC[]]);;

let EC_GALOIS_REP_FLAT_AT_SEMISTABLE_BASE_CHANGE_OF_TATE = prove
 (`!(k:A ring) (c:C ring) hc e (kk:K ring) iota A1 A2 A3 A4 A6 p P Q S4 S6.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) hc /\
        ring_monomorphism(k,c) e /\
        FINITE(ring_carrier kk) /\
        ring_homomorphism(integer_mod_ring p,kk) iota /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
         ==> ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
         ==> ?e D. ec_disc(integer_ring,A1,A2,A3,A4,A6) =
                   (&p:int) pow (p * e) * D /\
                   ~((&p:int) divides D)) /\
        S4 IN ring_carrier(powser_ring integer_ring {0}) /\
        S4 monomial_1 = &0 /\
        S6 IN ring_carrier(powser_ring integer_ring {0}) /\
        S6 monomial_1 = &0 /\ S6 (monomial_var 0) = --(&1) /\
        (!q. q IN ideal_generated (padic_integer_ring p)
                    {padic_integer_map p (&p)} /\
             ~(q = ring_0(padic_integer_ring p)) /\
             (?e w. ring_unit (padic_integer_ring p) w /\
                    q = ring_mul (padic_integer_ring p)
                          (ring_pow (padic_integer_ring p)
                            (padic_integer_map p (&p)) (p * e)) w)
             ==> flat_galois_module
                  (padic_integer_ring p,c) (hc o padic_integer_inclusion p)
                  (subgroup_generated
                    (ec_group
                      (c,ring_1 c,ring_0 c,ring_0 c,
                       (hc o padic_integer_inclusion p)
                        (powser_extend (integer_ring,padic_integer_ring p)
                          (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)})
                          (ring_of_int (padic_integer_ring p))
                          (\i:num. q) S4),
                       (hc o padic_integer_inclusion p)
                        (powser_extend (integer_ring,padic_integer_ring p)
                          (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)})
                          (ring_of_int (padic_integer_ring p))
                          (\i:num. q) S6)))
                    (ec_tors
                      (c,ring_1 c,ring_0 c,ring_0 c,
                       (hc o padic_integer_inclusion p)
                        (powser_extend (integer_ring,padic_integer_ring p)
                          (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)})
                          (ring_of_int (padic_integer_ring p))
                          (\i:num. q) S4),
                       (hc o padic_integer_inclusion p)
                        (powser_extend (integer_ring,padic_integer_ring p)
                          (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)})
                          (ring_of_int (padic_integer_ring p))
                          (\i:num. q) S6)) p))
                  (\g. ec_map g)) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) p (P,Q)
        ==> galois_rep_flat_at (subfield_generated k {},k) I
             kk {ring_0 kk}
             (\g. ring_matrix_map iota
                   (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) p (P,Q) g)) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `kk:K ring`; `A1:int`; `A2:int`; `A3:int`;
                 `A4:int`; `A6:int`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`] FSA_REP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:C ring`;
    `hc:((num->int->bool)#(num->int->bool)->bool)->C`; `e:A->C`;
    `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`;
    `S4:(num->num)->int`; `S6:(num->num)->int`]
   EC_GALOIS_REP_FLAT_AT_SEMISTABLE_OF_TATE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `integer_mod_ring p`; `{ring_0(integer_mod_ring p)}`; `kk:K ring`;
    `{ring_0(kk:K ring)}`; `iota:int->K`;
    `ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int (k:A ring) A6) p
                   (P:(A#A)option,Q)`; `p:num`]
   GALOIS_REP_FLAT_AT_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecflatsemi_iface;;
type_invention_error := ellport_ecflatsemi_tie;;
