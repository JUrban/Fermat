(* ========================================================================= *)
(* Flatness at good odd primes at every level, from ecflatgood.ml and the    *)
(* flatness vocabulary (flatrep.ml, flatrep_padic.ml, galrepflatcond.ml):    *)
(*                                                                           *)
(*   for E over Z_p with good reduction, p odd and n odd, E[n](c) is a flat  *)
(*   Galois module over Z_p (EC_FLAT_GALOIS_MODULE_GOOD_REDUCTION_TORS), and *)
(*   for an integer model over Q with good reduction at an odd p, E[n](Qbar) *)
(*   is a flat Galois module over Z_(p) (_QBAR, by FLAT_GALOIS_MODULE_OF_    *)
(*   PADIC along an embedding of Qbar into an algebraic closure of Q_p)      *)
(*   for E over Q, rho_{E,p} is flat at p exactly when E[p] is a flat        *)
(*   Galois module over Z_(p) (EC_GALOIS_REP_FLAT_AT_MODULE),                *)
(*   and T_p(E) is flat at p exactly when every E[p^n] is                    *)
(*   (EC_TATE_REP_FLAT_AT_MODULES)                                           *)
(*   T_p(E) is flat at a good odd prime (EC_TATE_REP_FLAT_AT_GOOD); the      *)
(*   flat condition of T_p(E) along a base change Z_p -> O                   *)
(*   (EC_TATE_REP_FLAT_CONDITION), and the ordinary condition, the flat      *)
(*   condition and the Frobenius characteristic polynomials in one statement *)
(*   (EC_TATE_REP_CONDITION_CHARPOLY_FLAT)                                   *)
(*   rho_{E,p} along a base change F_p -> kk is flat at a good odd prime and *)
(*   satisfies the flat condition (EC_GALOIS_REP_FLAT_AT_GOOD_BASE_CHANGE,   *)
(*   EC_GALOIS_REP_FLAT_CONDITION_GOOD)                                      *)
(*                                                                           *)
(* FLT/galrepflatcond.ml is loaded with the term constants V, Z, PI and      *)
(* FV hidden, if they exist, and type_invention_error off; both are          *)
(* restored.                                                                 *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecflatgood.ml";;
needs "Elliptic/ecgalcond.ml";;
let ecflatadic_tie = !type_invention_error;;
let ecflatadic_hide =
  filter (fun c -> can get_const_type c && not(is_hidden c))
         ["V"; "Z"; "PI"; "FV"];;
type_invention_error := false;;
do_list hide_constant ecflatadic_hide;;
needs "FLT/galrepflatcond.ml";;
do_list unhide_constant ecflatadic_hide;;
type_invention_error := ecflatadic_tie;;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecflatadic_iface = !the_interface;;
let ellport_ecflatadic_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* E[n] is flat over Z_p and over Z_(p) at good odd primes, n odd.           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* FTN part 1: E[n](c) over Z_p, n odd.                                      *)
(* ------------------------------------------------------------------------- *)

(* EC_FLAT_GALOIS_MODULE_GOOD_REDUCTION (a1 = a3 = 0) at any odd n: the      *)
(* same proof, RVF_FLAT_GENERIC at r = Z_p already allows any odd n.         *)

let FTN_FLAT_A13 = prove
 (`!p n (c:C ring) h a1 a2 a3 a4 a6.
        prime p /\ ~(p = 2) /\ ODD n /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        a1 = ring_0(padic_integer_ring p) /\
        a3 = ring_0(padic_integer_ring p) /\
        a2 IN ring_carrier(padic_integer_ring p) /\
        a4 IN ring_carrier(padic_integer_ring p) /\
        a6 IN ring_carrier(padic_integer_ring p) /\
        ring_unit (padic_integer_ring p)
                  (ec_disc(padic_integer_ring p,a1,a2,a3,a4,a6))
        ==> flat_galois_module
             (padic_integer_ring p,c) (h o padic_integer_inclusion p)
             (subgroup_generated
               (ec_group(c,(h o padic_integer_inclusion p) a1,
                           (h o padic_integer_inclusion p) a2,
                           (h o padic_integer_inclusion p) a3,
                           (h o padic_integer_inclusion p) a4,
                           (h o padic_integer_inclusion p) a6))
               (ec_tors(c,(h o padic_integer_inclusion p) a1,
                          (h o padic_integer_inclusion p) a2,
                          (h o padic_integer_inclusion p) a3,
                          (h o padic_integer_inclusion p) a4,
                          (h o padic_integer_inclusion p) a6) n))
             (\g. ec_map g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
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
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `((h:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p) (ring_0(padic_integer_ring p)) =
    ring_0 c`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`padic_integer_ring p`; `c:C ring`;
    `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p`;
    `{x | x IN ring_carrier c /\ (g:C->real) x <= &1}`]
   RVF_FLAT_GENERIC) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN
    ASM_SIMP_TAC[DVR];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `padic_number_field p`;
                   `c:C ring`; `padic_integer_inclusion p`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `y:C`] FIELD_OF_FRACTIONS_GALOIS_DESCENT) THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    MATCH_MP_TAC NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* Any model over Z_p: complete the square as in                             *)
(* EC_FLAT_GALOIS_MODULE_GOOD_REDUCTION_ODD, with n in place of p.           *)

let EC_FLAT_GALOIS_MODULE_GOOD_REDUCTION_TORS = prove
 (`!p n (c:C ring) h a1 a2 a3 a4 a6.
        prime p /\ ~(p = 2) /\ ODD n /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        a1 IN ring_carrier(padic_integer_ring p) /\
        a2 IN ring_carrier(padic_integer_ring p) /\
        a3 IN ring_carrier(padic_integer_ring p) /\
        a4 IN ring_carrier(padic_integer_ring p) /\
        a6 IN ring_carrier(padic_integer_ring p) /\
        ring_unit (padic_integer_ring p)
                  (ec_disc(padic_integer_ring p,a1,a2,a3,a4,a6))
        ==> flat_galois_module
             (padic_integer_ring p,c) (h o padic_integer_inclusion p)
             (subgroup_generated
               (ec_group(c,(h o padic_integer_inclusion p) a1,
                           (h o padic_integer_inclusion p) a2,
                           (h o padic_integer_inclusion p) a3,
                           (h o padic_integer_inclusion p) a4,
                           (h o padic_integer_inclusion p) a6))
               (ec_tors(c,(h o padic_integer_inclusion p) a1,
                          (h o padic_integer_inclusion p) a2,
                          (h o padic_integer_inclusion p) a3,
                          (h o padic_integer_inclusion p) a4,
                          (h o padic_integer_inclusion p) a6) n))
             (\g. ec_map g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,c)
     ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
      padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      PADIC_INTEGER_RING_EMBEDDED) THEN
    ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(SPEC `p:num` GMC_TWO_UNIT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `a1:num->int->bool`] GMC_HALF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:num->int->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `a3:num->int->bool`] GMC_HALF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e3:num->int->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(ISPECL
   [`padic_integer_ring p`; `c:C ring`;
    `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p`;
    `a1:num->int->bool`; `a2:num->int->bool`; `a3:num->int->bool`;
    `a4:num->int->bool`; `a6:num->int->bool`;
    `e1:num->int->bool`; `e3:num->int->bool`;
    `ring_add (padic_integer_ring p) a2
      (ring_pow (padic_integer_ring p) e1 2)`;
    `ring_add (padic_integer_ring p) a4
      (ring_mul (padic_integer_ring p)
        (ring_of_num (padic_integer_ring p) 2)
        (ring_mul (padic_integer_ring p) e1 e3))`;
    `ring_add (padic_integer_ring p) a6
      (ring_pow (padic_integer_ring p) e3 2)`;
    `n:num`] GMC_FLAT_TRANSFER) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`padic_integer_ring p`; `c:C ring`;
      `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p`;
      `a1:num->int->bool`; `a2:num->int->bool`; `a3:num->int->bool`;
      `a4:num->int->bool`; `a6:num->int->bool`] EC_DISC_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `c:C ring`;
      `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p`;
      `ec_disc(padic_integer_ring p,a1,a2,a3,a4,a6)`]
     RING_UNIT_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_UNIT_0; TRIVIAL_RING_10; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`p:num`; `n:num`; `c:C ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `ring_0(padic_integer_ring p)`;
    `ring_add (padic_integer_ring p) a2
      (ring_pow (padic_integer_ring p) e1 2)`;
    `ring_0(padic_integer_ring p)`;
    `ring_add (padic_integer_ring p) a4
      (ring_mul (padic_integer_ring p)
        (ring_of_num (padic_integer_ring p) 2)
        (ring_mul (padic_integer_ring p) e1 e3))`;
    `ring_add (padic_integer_ring p) a6
      (ring_pow (padic_integer_ring p) e3 2)`]
   FTN_FLAT_A13) THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_POW; RING_OF_NUM] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `a1:num->int->bool`;
                 `a2:num->int->bool`; `a3:num->int->bool`;
                 `a4:num->int->bool`; `a6:num->int->bool`;
                 `e1:num->int->bool`; `e3:num->int->bool`] GMC_DISC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* FTN part 2: E[n](Qbar) over Z_(p), by transport along e : Qbar -> c.      *)
(* ------------------------------------------------------------------------- *)

(* E[n](c) is flat over Z_p for an integer model with good reduction at an   *)
(* odd p and n odd (GFA_TORS_FLAT at any odd n).                             *)

let FTN_TORS_FLAT = prove
 (`!p n (c:C ring) h A1 A2 A3 A4 A6.
        prime p /\ ~(p = 2) /\ ODD n /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6))
        ==> flat_galois_module
             (padic_integer_ring p,c) (h o padic_integer_inclusion p)
             (subgroup_generated
               (ec_group(c,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
                           ring_of_int c A4,ring_of_int c A6))
               (ec_tors(c,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
                          ring_of_int c A4,ring_of_int c A6) n))
             (\g. ec_map g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      PADIC_INTEGER_RING_EMBEDDED) THEN
    ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `n:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `ring_of_int (padic_integer_ring p) A1`;
                 `ring_of_int (padic_integer_ring p) A2`;
                 `ring_of_int (padic_integer_ring p) A3`;
                 `ring_of_int (padic_integer_ring p) A4`;
                 `ring_of_int (padic_integer_ring p) A6`]
    EC_FLAT_GALOIS_MODULE_GOOD_REDUCTION_TORS) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_OF_INT; GXA_EC_DISC_INT_EQ] THEN
  MATCH_MP_TAC GFA_ZP_UNIT THEN ASM_REWRITE_TAC[]);;

(* FLAT_GALOIS_MODULE_ISOMORPHIC with the isomorphism in the other           *)
(* direction: f maps M' onto M, the action m' preserves M' and f carries it  *)
(* to m.                                                                     *)

let FTN_FLAT_ISO_INV = prove
 (`!r w (u:A->D) (M:V group) m (M':W group) m' f.
        ring_homomorphism(r,w) u /\
        flat_galois_module (r,w) u M m /\ group_isomorphism (M',M) f /\
        (!g x. g IN group_carrier(galois_group(r,w) u) /\
               x IN group_carrier M'
               ==> m' g x IN group_carrier M' /\ f(m' g x) = m g (f x))
        ==> flat_galois_module (r,w) u M' m'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `f':V->W` o
    GEN_REWRITE_RULE I [group_isomorphism]) THEN
  MATCH_MP_TAC FLAT_GALOIS_MODULE_ISOMORPHIC THEN
  MAP_EVERY EXISTS_TAC [`M:V group`; `m:(D->D)->V->V`; `f':V->W`] THEN
  ASM_REWRITE_TAC[group_isomorphism] THEN CONJ_TAC THENL
   [EXISTS_TAC `f:W->V` THEN ONCE_REWRITE_TAC[GROUP_ISOMORPHISMS_SYM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [group_isomorphisms]) THEN
  MAP_EVERY X_GEN_TAC [`g:D->D`; `x:V`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f':V->W) x IN group_carrier M'` ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (M:V group,M':W group) f'` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`g:D->D`; `(f':V->W) x`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:W->V)(f' x) = x` (fun th -> RULE_ASSUM_TAC
   (REWRITE_RULE[th])) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `(m:(D->D)->V->V) g x`)) THEN
  ASM_SIMP_TAC[]);;

(* ec_map e is a group isomorphism of E[n](k) onto E[n](c) (GMT_TORS_IMAGE). *)

let FTN_TORS_ISO = prove
 (`!(k:A ring) (c:C ring) e A1 A2 A3 A4 A6 n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraically_closed_field c /\ ring_monomorphism(k,c) e /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ ~(n = 0)
        ==> group_isomorphism
             (subgroup_generated
               (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                           ring_of_int k A4,ring_of_int k A6))
               (ec_tors(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) n),
              subgroup_generated
               (ec_group(c,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
                           ring_of_int c A4,ring_of_int c A6))
               (ec_tors(c,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
                          ring_of_int c A4,ring_of_int c A6) n))
             (ec_map e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXA_EC_DISC_INT) THEN
  MP_TAC(ISPECL [`c:C ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXA_EC_DISC_INT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `A1:int`; `A2:int`;
                 `A3:int`; `A4:int`; `A6:int`; `n:num`] GMT_TORS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ring_of_int (k:A ring) A1`; `ring_of_int (k:A ring) A2`;
                 `ring_of_int (k:A ring) A3`; `ring_of_int (k:A ring) A4`;
                 `ring_of_int (k:A ring) A6`; `n:num`] EC_TORS_SUBGROUP) THEN
  MP_TAC(ISPECL [`c:C ring`;
                 `ring_of_int (c:C ring) A1`; `ring_of_int (c:C ring) A2`;
                 `ring_of_int (c:C ring) A3`; `ring_of_int (c:C ring) A4`;
                 `ring_of_int (c:C ring) A6`; `n:num`] EC_TORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_BETWEEN_SUBGROUPS THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`;
                 `ring_of_int (k:A ring) A1`; `ring_of_int (k:A ring) A2`;
                 `ring_of_int (k:A ring) A3`; `ring_of_int (k:A ring) A4`;
                 `ring_of_int (k:A ring) A6`] EC_MAP_GROUP_HOMOMORPHISM) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
  ASM_REWRITE_TAC[RING_OF_INT]);;

(* E[n](k) as a module for a Galois group fixing the coefficients: abelian,  *)
(* finite, the action by ec_map, endomorphisms, and the finite level given   *)
(* by the coordinates of the points.                                         *)

let FTN_TORS_ACTION = prove
 (`!(r:B ring) (k:A ring) u b1 b2 b3 b4 b6 n.
        field k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\ ~(n = 0) /\
        (!g. g IN group_carrier(galois_group(r,k) u)
             ==> g b1 = b1 /\ g b2 = b2 /\ g b3 = b3 /\ g b4 = b4 /\
                 g b6 = b6)
        ==> abelian_group
             (subgroup_generated (ec_group(k,b1,b2,b3,b4,b6))
                                 (ec_tors(k,b1,b2,b3,b4,b6) n)) /\
            FINITE(group_carrier
             (subgroup_generated (ec_group(k,b1,b2,b3,b4,b6))
                                 (ec_tors(k,b1,b2,b3,b4,b6) n))) /\
            group_action (galois_group(r,k) u)
             (group_carrier
               (subgroup_generated (ec_group(k,b1,b2,b3,b4,b6))
                                   (ec_tors(k,b1,b2,b3,b4,b6) n)))
             (\g. ec_map g) /\
            (!g. g IN group_carrier(galois_group(r,k) u)
                 ==> group_homomorphism
                      (subgroup_generated (ec_group(k,b1,b2,b3,b4,b6))
                                          (ec_tors(k,b1,b2,b3,b4,b6) n),
                       subgroup_generated (ec_group(k,b1,b2,b3,b4,b6))
                                          (ec_tors(k,b1,b2,b3,b4,b6) n))
                      (ec_map g)) /\
            (?s. FINITE s /\ s SUBSET ring_carrier k /\
                 !g. g IN group_carrier(galois_group(r,k) u) /\
                     (!x. x IN s ==> g x = x)
                     ==> !y. y IN group_carrier
                               (subgroup_generated
                                 (ec_group(k,b1,b2,b3,b4,b6))
                                 (ec_tors(k,b1,b2,b3,b4,b6) n))
                             ==> ec_map g y = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(r:B ring,k:A ring) u)
        ==> group_homomorphism
             (subgroup_generated (ec_group(k,b1,b2,b3,b4,b6))
                                 (ec_tors(k,b1,b2,b3,b4,b6) n),
              subgroup_generated (ec_group(k,b1,b2,b3,b4,b6))
                                 (ec_tors(k,b1,b2,b3,b4,b6) n))
             (ec_map g)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC RVF_GALOIS_HOM THEN
    SUBGOAL_THEN `ring_automorphism k (g:A->A)` ASSUME_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier(galois_group(r:B ring,k:A ring) u) /\
          x IN ec_tors(k,b1,b2,b3,b4,b6) n
          ==> ec_map g x IN ec_tors(k,b1,b2,b3,b4,b6) n`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:A->A`; `x:(A#A)option`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_homomorphism
       (subgroup_generated (ec_group(k,b1,b2,b3,b4,b6))
                           (ec_tors(k,b1,b2,b3,b4,b6) n),
        subgroup_generated (ec_group(k,b1,b2,b3,b4,b6))
                           (ec_tors(k,b1,b2,b3,b4,b6) n))
       (ec_map (g:A->A))`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                   `n:num`] RVF_MODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `n:num`] RVF_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[group_action; CONJUNCT2 GALOIS_GROUP; EC_MAP_COMPOSE] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; I_THM];
    ALL_TAC] THEN
  EXISTS_TAC
   `IMAGE FST {z:A#A | SOME z IN ec_tors(k,b1,b2,b3,b4,b6) n} UNION
    IMAGE SND {z:A#A | SOME z IN ec_tors(k,b1,b2,b3,b4,b6) n}` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNION] THEN
    SUBGOAL_THEN `FINITE {z:A#A | SOME z IN ec_tors(k,b1,b2,b3,b4,b6) n}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE_INJ THEN ASM_REWRITE_TAC[option_INJ];
      ASM_SIMP_TAC[FINITE_IMAGE]];
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                FORALL_PAIR_THM] THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `g:A->A` THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM] THEN
    STRIP_TAC THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map] THEN
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[]]);;

(* The target for given c algebraic over Q_p via hc and e : k -> c, at any   *)
(* type C: FLAT_GALOIS_MODULE_OF_PADIC, its module hypotheses from           *)
(* FTN_TORS_ACTION (the Galois group of Z_(p) in k is Gal(k/Q),              *)
(* RAT_LOCALIZED_AT_GALOIS_GROUP), and flatness over Z_p for the action      *)
(* through local_galois_to_global from E[n](c) by FTN_FLAT_ISO_INV.          *)

let FTN_QBAR_PADIC = prove
 (`!(k:A ring) (c:C ring) hc e A1 A2 A3 A4 A6 p n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\ ODD n /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) hc /\
        ring_monomorphism(k,c) e
        ==> flat_galois_module
             (subring_generated k (rat_localized_at k p),k) (\x. x)
             (subgroup_generated
               (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                           ring_of_int k A4,ring_of_int k A6))
               (ec_tors(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) n))
             (\g. ec_map g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ODD n` THEN ASM_REWRITE_TAC[ODD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXA_EC_DISC_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `n:num`] FTN_TORS_ACTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT] THEN X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(k,k) (g:A->A)` ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]);
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
  MATCH_MP_TAC FLAT_GALOIS_MODULE_OF_PADIC THEN
  MAP_EVERY EXISTS_TAC
   [`c:C ring`; `hc:((num->int->bool)#(num->int->bool)->bool)->C`;
    `e:A->C`] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,c)
      ((hc:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `hc:((num->int->bool)#(num->int->bool)->bool)->C`]
      PADIC_INTEGER_RING_EMBEDDED) THEN
    ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`padic_integer_ring p`; `c:C ring`;
    `(hc:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p`;
    `subgroup_generated
      (ec_group(c:C ring,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
                ring_of_int c A4,ring_of_int c A6))
      (ec_tors(c,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
               ring_of_int c A4,ring_of_int c A6) n)`;
    `\g:C->C. ec_map g`] FTN_FLAT_ISO_INV) THEN
  EXISTS_TAC `ec_map (e:A->C)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FTN_TORS_FLAT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC FTN_TORS_ISO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:C->C`; `R:(A#A)option`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_automorphism c (t:C->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `t:C->C`]
    LOCAL_GALOIS_TO_GLOBAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ring_of_int (k:A ring) A1`; `ring_of_int (k:A ring) A2`;
                 `ring_of_int (k:A ring) A3`; `ring_of_int (k:A ring) A4`;
                 `ring_of_int (k:A ring) A6`; `n:num`] EC_TORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GROUP_ACTION_ALT]) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `t:C->C`;
                 `ring_of_int (k:A ring) A1`; `ring_of_int (k:A ring) A2`;
                 `ring_of_int (k:A ring) A3`; `ring_of_int (k:A ring) A4`;
                 `ring_of_int (k:A ring) A6`; `R:(A#A)option`]
    EC_MAP_LOCAL_GALOIS_TO_GLOBAL) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `(R:(A#A)option) IN group_carrier
     (subgroup_generated
       (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6))
       (ec_tors(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) n))` THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  SIMP_TAC[ec_tors; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The target: c is an algebraic closure of Q_p at the type of Q_p's         *)
(* carrier paired with num, and e : k -> c is from PADIC_EMBEDDING_EXISTS.   *)
(* ------------------------------------------------------------------------- *)

let EC_FLAT_GALOIS_MODULE_GOOD_REDUCTION_QBAR = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\ ODD n
        ==> flat_galois_module
             (subring_generated k (rat_localized_at k p),k) (\x. x)
             (subgroup_generated
               (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                           ring_of_int k A4,ring_of_int k A6))
               (ec_tors(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) n))
             (\g. ec_map g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `padic_number_field p` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ANTS_TAC THENL
   [MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD) THEN
    ASM_SIMP_TAC[field_of_fractions];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `c:(((num->int->bool)#(num->int->bool)->bool)#num)ring`
   (X_CHOOSE_THEN
    `hc:((num->int->bool)#(num->int->bool)->bool)->
        ((num->int->bool)#(num->int->bool)->bool)#num`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`p:num`; `c:(((num->int->bool)#(num->int->bool)->bool)#num)ring`;
    `hc:((num->int->bool)#(num->int->bool)->bool)->
        ((num->int->bool)#(num->int->bool)->bool)#num`; `k:A ring`]
   PADIC_EMBEDDING_EXISTS) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `e:A->((num->int->bool)#(num->int->bool)->bool)#num`) THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `c:(((num->int->bool)#(num->int->bool)->bool)#num)ring`;
    `hc:((num->int->bool)#(num->int->bool)->bool)->
        ((num->int->bool)#(num->int->bool)->bool)#num`;
    `e:A->((num->int->bool)#(num->int->bool)->bool)#num`]
   FTN_QBAR_PADIC) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* rho_{E,p} is flat at p iff E[p] is a flat Galois module.                  *)
(* ------------------------------------------------------------------------- *)

(* An isomorphism j of M onto M', equivariant for the Galois actions, with   *)
(* each m g mapping M into itself, transfers flatness both ways.             *)

let FMD_FLAT_ISOMORPHIC_EQ = prove
 (`!r w (u:A->D) (M:V group) m (M':W group) m' j.
        ring_homomorphism(r,w) u /\ group_isomorphism (M,M') j /\
        (!g x. g IN group_carrier(galois_group(r,w) u) /\
               x IN group_carrier M
               ==> m g x IN group_carrier M /\ j(m g x) = m' g (j x))
        ==> (flat_galois_module (r,w) u M m <=>
             flat_galois_module (r,w) u M' m')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC FLAT_GALOIS_MODULE_ISOMORPHIC THEN
    MAP_EVERY EXISTS_TAC [`M:V group`; `m:(D->D)->V->V`; `j:V->W`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `j':W->V` o
    GEN_REWRITE_RULE I [group_isomorphism]) THEN
  MATCH_MP_TAC(INST_TYPE [`:W`,`:V`; `:V`,`:W`]
    FLAT_GALOIS_MODULE_ISOMORPHIC) THEN
  MAP_EVERY EXISTS_TAC [`M':W group`; `m':(D->D)->W->W`; `j':W->V`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[group_isomorphism] THEN EXISTS_TAC `j:V->W` THEN
    ONCE_REWRITE_TAC[GROUP_ISOMORPHISMS_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:D->D`; `y:W`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [group_isomorphisms]) THEN
  SUBGOAL_THEN `(j':W->V) y IN group_carrier M` ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (M':W group,M:V group) j'` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`g:D->D`; `(j':W->V) y`]) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(m':(D->D)->W->W) g y =
              (j:V->W)((m:(D->D)->V->V) g ((j':W->V) y))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]);;

(* Over Z/n with n prime the only ideals are {0} and the carrier, where the  *)
(* level module is trivial: flatness at p is flatness at the level {0}.      *)

let FMD_FLAT_AT_PRIME = prove
 (`!(k:A ring) (l:B ring) h (r:(B->B)->int^N^N) n p.
        prime n
        ==> (galois_rep_flat_at (k,l) h (integer_mod_ring n)
               {ring_0(integer_mod_ring n)} r p <=>
             flat_galois_module
              (subring_generated l (rat_localized_at l p),l) (\x. x)
              (FST(free_module
                    (quotient_ring (integer_mod_ring n)
                                   {ring_0(integer_mod_ring n)})
                    {i | i < dimindex(:N)}))
              (matrix_action
                (quotient_ring (integer_mod_ring n)
                               {ring_0(integer_mod_ring n)})
                (\g. ring_matrix_map
                      (ring_coset (integer_mod_ring n)
                                  {ring_0(integer_mod_ring n)})
                      (r g))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(integer_mod_ring n)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]; ALL_TAC] THEN
  REWRITE_TAC[galois_rep_flat_at] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (integer_mod_ring n)
                         {ring_0(integer_mod_ring n)}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`ring_carrier(quotient_ring (integer_mod_ring n)
                     {ring_0(integer_mod_ring n)})`;
      `ring_carrier(integer_mod_ring n)`] CARD_LE_FINITE) THEN
    ASM_SIMP_TAC[CARD_LE_QUOTIENT_RING; RING_IDEAL_0;
                 FINITE_INTEGER_MOD_RING; PRIME_IMP_NZ];
    ASM_REWRITE_TAC[]] THEN
  EQ_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `{ring_0(integer_mod_ring n)}`) THEN
    ASM_REWRITE_TAC[RING_IDEAL_0];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `J:int->bool` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `J:int->bool` o CONJUNCT2 o
    GEN_REWRITE_RULE I [FIELD_EQ_TRIVIAL_IDEALS]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated l (rat_localized_at l p:B->bool)`; `l:B ring`;
    `\x:B. x`;
    `quotient_ring (integer_mod_ring n) (ring_carrier(integer_mod_ring n))`;
    `\g. ring_matrix_map
          (ring_coset (integer_mod_ring n) (ring_carrier(integer_mod_ring n)))
          ((r:(B->B)->int^N^N) g)`;
    `\t:B->B. t`] GFA_FLAT_TRIVIAL) THEN
  REWRITE_TAC[ETA_AX; RING_HOMOMORPHISM_INCLUSION] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[TRIVIAL_QUOTIENT_RING; RING_IDEAL_CARRIER; proper_ideal;
           PSUBSET_IRREFL]);;

(* ------------------------------------------------------------------------- *)
(* The target.                                                               *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_REP_FLAT_AT_MODULE = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 p P Q.
        field k /\ ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        prime p /\ ec_torsion_basis (k,h a1,h a2,h a3,h a4,h a6) p (P,Q)
        ==> (galois_rep_flat_at (subfield_generated k {},k) I
               (integer_mod_ring p) {ring_0(integer_mod_ring p)}
               (ec_galois_rep (k,h a1,h a2,h a3,h a4,h a6) p (P,Q)) p <=>
             flat_galois_module
              (subring_generated k (rat_localized_at k p),k) (\x. x)
              (subgroup_generated (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                                  (ec_tors(k,h a1,h a2,h a3,h a4,h a6) p))
              (\g. ec_map g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    GRA_CURVE_IMAGE) THEN
  ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_SIMP_TAC[FMD_FLAT_AT_PRIME; DIMINDEX_2] THEN
  MP_TAC(ISPECL [`k:A ring`; `(h:real->A) a1`; `(h:real->A) a2`;
                 `(h:real->A) a3`; `(h:real->A) a4`; `(h:real->A) a6`;
                 `p:num`; `P:(A#A)option`; `Q:(A#A)option`]
    (INST_TYPE [`:A->A`,`:K`] GMT_EC_COORD_ISO)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:(A#A)option->num->int->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "act"))) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FMD_FLAT_ISOMORPHIC_EQ THEN
  EXISTS_TAC `j:(A#A)option->num->int->bool` THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated
      (ec_group(k,(h:real->A) a1,h a2,h a3,h a4,h a6))
      (ec_tors(k,h a1,h a2,h a3,h a4,h a6) p)) =
    ec_tors(k,h a1,h a2,h a3,h a4,h a6) p`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC EC_TORS_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`; `g:A->A`]
    EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`p:num`; `R:(A#A)option`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
  REMOVE_THEN "act" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[IN_RATIONAL_FIELD; ec_galois_rep]);;

(* ------------------------------------------------------------------------- *)
(* T_p(E) is flat at p iff every E[p^n] is.                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The level rings Z_p/(p)^n and the free modules over them.                 *)
(* ------------------------------------------------------------------------- *)

(* Cosets mod (p)^n in Z_p of integers agree iff the integers agree          *)
(* mod p^n.                                                                  *)

let FTA_PADIC_COSET_EQ = prove
 (`!p n x y.
        prime p
        ==> (ring_coset (padic_integer_ring p)
              (ideal_pow (padic_integer_ring p)
                (ideal_generated (padic_integer_ring p)
                  {padic_integer_map p (&p)}) n)
              (padic_integer_map p x) =
             ring_coset (padic_integer_ring p)
              (ideal_pow (padic_integer_ring p)
                (ideal_generated (padic_integer_ring p)
                  {padic_integer_map p (&p)}) n)
              (padic_integer_map p y) <=>
             (x == y) (mod &(p EXP n)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  SUBGOAL_THEN
   `!z. padic_integer_map p z IN ring_carrier(padic_integer_ring p)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `integer_ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TRB_PADIC_COSET_EQ] THEN
  REWRITE_TAC[TRA_PADIC_INTEGER_MAP; TRA_ZP_COSET_EQ]);;

(* (Z/p^n)/{0} and Z_p/(p)^n are isomorphic, the coset of x going to the     *)
(* coset of padic_integer_map p x.                                           *)

let FTA_LEVEL_RING_ISO = prove
 (`!p n.
        prime p
        ==> ?lv. ring_isomorphism
                  (quotient_ring (integer_mod_ring (p EXP n))
                                 {ring_0(integer_mod_ring (p EXP n))},
                   quotient_ring (padic_integer_ring p)
                    (ideal_pow (padic_integer_ring p)
                      (ideal_generated (padic_integer_ring p)
                        {padic_integer_map p (&p)}) n)) lv /\
                 !x. x IN ring_carrier(integer_mod_ring (p EXP n))
                     ==> lv(ring_coset (integer_mod_ring (p EXP n))
                              {ring_0(integer_mod_ring (p EXP n))} x) =
                         ring_coset (padic_integer_ring p)
                          (ideal_pow (padic_integer_ring p)
                            (ideal_generated (padic_integer_ring p)
                              {padic_integer_map p (&p)}) n)
                          (padic_integer_map p x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  SUBGOAL_THEN
   `!z. padic_integer_map p z IN ring_carrier(padic_integer_ring p)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `integer_ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `n:num`] FTA_PADIC_COSET_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ceq") THEN
  SUBGOAL_THEN `~(p EXP n = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  ABBREV_TAC
   `J = ideal_pow (padic_integer_ring p)
         (ideal_generated (padic_integer_ring p)
           {padic_integer_map p (&p)}) n` THEN
  SUBGOAL_THEN `ring_ideal (padic_integer_ring p) J` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  ABBREV_TAC `q = p EXP n` THEN
  SUBGOAL_THEN
   `!z. ring_coset (padic_integer_ring p) J
          (padic_integer_map p (z rem &q)) =
        ring_coset (padic_integer_ring p) J (padic_integer_map p z)`
  (LABEL_TAC "rem") THENL
   [USE_THEN "ceq" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[INT_REM_MOD_SELF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(integer_ring,quotient_ring (padic_integer_ring p) J)
      (ring_coset (padic_integer_ring p) J o padic_integer_map p)`
  MP_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `padic_integer_ring p` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  REWRITE_TAC[RING_HOMOMORPHISM; INTEGER_RING; o_THM; SUBSET;
              FORALL_IN_IMAGE; IN_UNIV] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(integer_mod_ring q,
                      quotient_ring (padic_integer_ring p) J)
      (\x. ring_coset (padic_integer_ring p) J (padic_integer_map p x))`
  (LABEL_TAC "hom") THENL
   [REWRITE_TAC[RING_HOMOMORPHISM; INTEGER_MOD_RING_CLAUSES;
                SUBSET; FORALL_IN_IMAGE] THEN
    USE_THEN "rem" (fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier(integer_mod_ring q) /\
          y IN ring_carrier(integer_mod_ring q) /\
          ring_coset (padic_integer_ring p) J (padic_integer_map p x) =
          ring_coset (padic_integer_ring p) J (padic_integer_map p y)
          ==> x = y`
  (LABEL_TAC "inj") THENL
   [USE_THEN "ceq" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_EQ] THEN
    REWRITE_TAC[GSYM INT_REM_EQ] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`x:int`; `&q:int`] INT_REM_LT) THEN
    MP_TAC(SPECL [`y:int`; `&q:int`] INT_REM_LT) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ceq" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `IMAGE (\x. ring_coset (padic_integer_ring p) J (padic_integer_map p x))
          (ring_carrier(integer_mod_ring q)) =
    ring_carrier(quotient_ring (padic_integer_ring p) J)`
  (LABEL_TAC "onto") THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [USE_THEN "hom" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `z:num->int->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`p:num`; `n:num`] TRB_COMPONENT_HOMOMORPHISM) THEN
    DISCH_THEN(MP_TAC o SPEC `z:num->int->bool` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW] THEN
    REWRITE_TAC[IN_ELIM_THM; INTEGER_RING; IN_UNIV] THEN
    DISCH_THEN(X_CHOOSE_TAC `w:int`) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `w rem &q` THEN
    USE_THEN "rem" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [ALL_TAC;
      ASM_REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_EQ;
                      INT_REM_POS_EQ; INT_LT_REM_EQ] THEN
      ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_ARITH_TAC] THEN
    EXPAND_TAC "J" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) TRB_PADIC_COSET_EQ o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[TRA_PADIC_INTEGER_MAP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring q`; `quotient_ring (padic_integer_ring p) J`;
    `{ring_0(integer_mod_ring q)}`;
    `\x. ring_coset (padic_integer_ring p) J (padic_integer_map p x)`]
   QUOTIENT_RING_UNIVERSAL_EXPLICIT) THEN
  USE_THEN "hom" (fun th -> REWRITE_TAC[th; RING_IDEAL_0]) THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_SIMP_TAC[RING_COSET_TRIVIAL; SET_RULE `{a:A} = {b} <=> a = b`];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `lv:(int->bool)->(num->int->bool)->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[RING_ISOMORPHISM] THEN
  SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_0] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  CONJ_TAC THENL
   [USE_THEN "onto" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o; o_DEF] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:int` THEN DISCH_TAC THEN
    X_GEN_TAC `y:int` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN AP_TERM_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* A ring isomorphism f : a -> b gives the isomorphism residue_vector n f    *)
(* of the free modules a^n and b^n, with inverse residue_vector n f'.        *)

let FTA_RESIDUE_VECTOR_ISO = prove
 (`!n (a:A ring) (b:B ring) f.
        ring_isomorphism(a,b) f
        ==> group_isomorphism (FST(free_module a {i | i < n}),
                               FST(free_module b {i | i < n}))
                              (residue_vector n f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':B->A` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[group_isomorphism; group_isomorphisms] THEN
  EXISTS_TAC `residue_vector n (f':B->A)` THEN
  MP_TAC(ISPECL [`n:num`; `a:A ring`; `b:B ring`; `f:A->B`]
    RESIDUE_VECTOR_RING_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`n:num`; `b:B ring`; `a:A ring`; `f':B->A`]
    RESIDUE_VECTOR_RING_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_GEN] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
  REWRITE_TAC[GEN_REWRITE_RULE (BINDER_CONV o BINDER_CONV o LAND_CONV) [IN]
               IN_EXTENSIONAL; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  REWRITE_TAC[residue_vector; FUN_EQ_THM; RESTRICTION; o_THM;
              IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The level-n matrices and modules of T_p(E).                               *)
(* ------------------------------------------------------------------------- *)

(* Reduced mod (p)^n, ec_tate_rep g is the image under lv of the matrix      *)
(* of ec_galois_rep at level n, as a coset mod (p)^n depends only on the     *)
(* n-th component.                                                           *)

let FTA_TATE_LEVEL_MATRIX = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q n lv g.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        g IN group_carrier(galois_group(k,l) h) /\
        (!x. x IN ring_carrier(integer_mod_ring (p EXP n))
             ==> lv(ring_coset (integer_mod_ring (p EXP n))
                      {ring_0(integer_mod_ring (p EXP n))} x) =
                 ring_coset (padic_integer_ring p)
                  (ideal_pow (padic_integer_ring p)
                    (ideal_generated (padic_integer_ring p)
                      {padic_integer_map p (&p)}) n)
                  (padic_integer_map p x))
        ==> ring_matrix_map lv
             (ring_matrix_map
               (ring_coset (integer_mod_ring (p EXP n))
                           {ring_0(integer_mod_ring (p EXP n))})
               (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) (p EXP n)
                              (P n,Q n) g)) =
            ring_matrix_map
             (ring_coset (padic_integer_ring p)
               (ideal_pow (padic_integer_ring p)
                 (ideal_generated (padic_integer_ring p)
                   {padic_integer_map p (&p)}) n))
             (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `P:num->(B#B)option`;
                 `Q:num->(B#B)option`; `g:B->B`] TRA_EC_TATE_REP_MATRIX) THEN
  ASM_REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (integer_mod_ring (p EXP n))
      (ec_galois_rep (l,(h:A->B) a1,h a2,h a3,h a4,h a6) (p EXP n)
                     ((P:num->(B#B)option) n,(Q:num->(B#B)option) n) g)`
  MP_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(k:A ring,l:B ring) h` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EC_GALOIS_REP_HOMOMORPHISM THEN
    ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ec_tate_bases]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TRB_PADIC_COSET_EQ o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `integer_ring` THEN
    REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
    SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[ec_tate_rep; LAMBDA_BETA; DIMINDEX_2; TRA_PADIC_INTEGER_MAP]);;

(* At each level n, E[p^n](k) and the level module (Z_p/(p)^n)^2 of          *)
(* ec_tate_rep are flat together: the coordinates in (P n,Q n)               *)
(* (GMT_EC_COORD_ISO) followed by residue_vector 2 lv.                       *)

let FTA_LEVEL_FLAT = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 p P Q n.
        field k /\ ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        prime p /\ ec_tate_bases (k,h a1,h a2,h a3,h a4,h a6) p (P,Q)
        ==> (flat_galois_module
              (subring_generated k (rat_localized_at k p),k) (\x. x)
              (subgroup_generated
                (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                (ec_tors(k,h a1,h a2,h a3,h a4,h a6) (p EXP n)))
              (\g. ec_map g) <=>
             flat_galois_module
              (subring_generated k (rat_localized_at k p),k) (\x. x)
              (FST(free_module
                    (quotient_ring (padic_integer_ring p)
                      (ideal_pow (padic_integer_ring p)
                        (ideal_generated (padic_integer_ring p)
                          {padic_integer_map p (&p)}) n))
                    {i | i < dimindex(:2)}))
              (matrix_action
                (quotient_ring (padic_integer_ring p)
                  (ideal_pow (padic_integer_ring p)
                    (ideal_generated (padic_integer_ring p)
                      {padic_integer_map p (&p)}) n))
                (\g. ring_matrix_map
                      (ring_coset (padic_integer_ring p)
                        (ideal_pow (padic_integer_ring p)
                          (ideal_generated (padic_integer_ring p)
                            {padic_integer_map p (&p)}) n))
                      (ec_tate_rep (k,h a1,h a2,h a3,h a4,h a6) p (P,Q)
                                   g))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    QGA_RATIONAL_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    GRA_CURVE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p EXP n = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(h:real->A) a1`; `(h:real->A) a2`;
                 `(h:real->A) a3`; `(h:real->A) a4`; `(h:real->A) a6`;
                 `p EXP n`; `(P:num->(A#A)option) n`;
                 `(Q:num->(A#A)option) n`]
    (INST_TYPE [`:A->A`,`:K`] GMT_EC_COORD_ISO)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ec_tate_bases]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:(A#A)option->num->int->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "act"))) THEN
  MP_TAC(SPECL [`p:num`; `n:num`] FTA_LEVEL_RING_ISO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lv:(int->bool)->(num->int->bool)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lv"))) THEN
  MATCH_MP_TAC FMD_FLAT_ISOMORPHIC_EQ THEN
  EXISTS_TAC
   `residue_vector 2 (lv:(int->bool)->(num->int->bool)->bool) o
    (j:(A#A)option->num->int->bool)` THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION; DIMINDEX_2] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `FST(free_module
           (quotient_ring (integer_mod_ring (p EXP n))
                          {ring_0(integer_mod_ring (p EXP n))})
           {i | i < 2})` THEN
    ASM_SIMP_TAC[FTA_RESIDUE_VECTOR_ISO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated
      (ec_group(k,(h:real->A) a1,h a2,h a3,h a4,h a6))
      (ec_tors(k,h a1,h a2,h a3,h a4,h a6) (p EXP n))) =
    ec_tors(k,h a1,h a2,h a3,h a4,h a6) (p EXP n)`
  (LABEL_TAC "car") THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC EC_TORS_SUBGROUP THEN ASM_REWRITE_TAC[];
    USE_THEN "car" (fun th -> REWRITE_TAC[th])] THEN
  MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`; `g:A->A`]
    EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`p EXP n`; `R:(A#A)option`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
  REWRITE_TAC[o_THM] THEN
  USE_THEN "act" (MP_TAC o SPECL
   [`ec_galois_rep (k,(h:real->A) a1,h a2,h a3,h a4,h a6) (p EXP n)
                   ((P:num->(A#A)option) n,(Q:num->(A#A)option) n)`;
    `g:A->A`; `g:A->A`; `R:(A#A)option`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ec_galois_rep]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (integer_mod_ring (p EXP n))
      (ec_galois_rep (k,(h:real->A) a1,h a2,h a3,h a4,h a6) (p EXP n)
                     ((P:num->(A#A)option) n,(Q:num->(A#A)option) n) g)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(rational_field,k:A ring) h` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EC_GALOIS_REP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ec_tate_bases]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring (integer_mod_ring (p EXP n))
                   {ring_0(integer_mod_ring (p EXP n))}`;
    `quotient_ring (padic_integer_ring p)
      (ideal_pow (padic_integer_ring p)
        (ideal_generated (padic_integer_ring p)
          {padic_integer_map p (&p)}) n)`;
    `lv:(int->bool)->(num->int->bool)->bool`;
    `\g. ring_matrix_map
          (ring_coset (integer_mod_ring (p EXP n))
                      {ring_0(integer_mod_ring (p EXP n))})
          (ec_galois_rep (k,(h:real->A) a1,h a2,h a3,h a4,h a6) (p EXP n)
                         ((P:num->(A#A)option) n,(Q:num->(A#A)option) n) g)`;
    `g:A->A`; `(j:(A#A)option->num->int->bool) R`]
   MATRIX_ACTION_RESIDUE) THEN
  REWRITE_TAC[DIMINDEX_2] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN
      EXISTS_TAC `integer_mod_ring (p EXP n)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_0];
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [group_homomorphism] o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM o
        check (fun th ->
          rand(concl th) = `j:(A#A)option->num->int->bool`)) THEN
      USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`; `p:num`;
                 `P:num->(A#A)option`; `Q:num->(A#A)option`; `n:num`;
                 `lv:(int->bool)->(num->int->bool)->bool`; `g:A->A`]
    FTA_TATE_LEVEL_MATRIX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[matrix_action; th]));;

(* ------------------------------------------------------------------------- *)
(* The target.                                                               *)
(* ------------------------------------------------------------------------- *)

let EC_TATE_REP_FLAT_AT_MODULES = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 p P Q.
        field k /\ ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        prime p /\ ec_tate_bases (k,h a1,h a2,h a3,h a4,h a6) p (P,Q)
        ==> (galois_rep_flat_at (subfield_generated k {},k) I
               (padic_integer_ring p)
               (ideal_generated (padic_integer_ring p)
                  {padic_integer_map p (&p)})
               (ec_tate_rep (k,h a1,h a2,h a3,h a4,h a6) p (P,Q)) p <=>
             !n. 0 < n
                 ==> flat_galois_module
                      (subring_generated k (rat_localized_at k p),k) (\x. x)
                      (subgroup_generated
                        (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                        (ec_tors(k,h a1,h a2,h a3,h a4,h a6) (p EXP n)))
                      (\g. ec_map g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  SUBGOAL_THEN
   `!n. FINITE(ring_carrier(quotient_ring (padic_integer_ring p)
                (ideal_pow (padic_integer_ring p)
                  (ideal_generated (padic_integer_ring p)
                    {padic_integer_map p (&p)}) n)))`
  (LABEL_TAC "fin") THENL
   [GEN_TAC THEN MP_TAC(SPECL [`p:num`; `n:num`] FTA_LEVEL_RING_ISO) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `lv:(int->bool)->(num->int->bool)->bool`
      (ASSUME_TAC o CONJUNCT1)) THEN
    MP_TAC(ISPECL
     [`quotient_ring (integer_mod_ring (p EXP n))
                     {ring_0(integer_mod_ring (p EXP n))}`;
      `quotient_ring (padic_integer_ring p)
        (ideal_pow (padic_integer_ring p)
          (ideal_generated (padic_integer_ring p)
            {padic_integer_map p (&p)}) n)`]
     ISOMORPHIC_RING_FINITENESS) THEN
    REWRITE_TAC[isomorphic_ring] THEN ANTS_TAC THENL
     [EXISTS_TAC `lv:(int->bool)->(num->int->bool)->bool` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPEC `integer_mod_ring (p EXP n)`
      QUOTIENT_RING_ZERO_ISOMORPHIC) THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_FINITENESS) THEN
    ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; EXP_EQ_0; PRIME_IMP_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[galois_rep_flat_at] THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o CONJUNCT2) THEN DISCH_TAC THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a1:real`; `a2:real`;
                   `a3:real`; `a4:real`; `a6:real`; `p:num`;
                   `P:num->(A#A)option`; `Q:num->(A#A)option`; `n:num`]
      FTA_LEVEL_FLAT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
    DISCH_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "fin" (MP_TAC o SPEC `1`) THEN
    SIMP_TAC[IDEAL_POW_1; RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  X_GEN_TAC `J:(num->int->bool)->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(J = {ring_0(padic_integer_ring p)})` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `FINITE(ring_carrier(quotient_ring (padic_integer_ring p)
                          {ring_0(padic_integer_ring p)}))` THEN
    MP_TAC(ISPEC `padic_integer_ring p` QUOTIENT_RING_ZERO_ISOMORPHIC) THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_FINITENESS) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`padic_integer_map p`; `(:int)`] FINITE_IMAGE_INJ_EQ) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC
       `ring_monomorphism(integer_ring,padic_integer_ring p)
          (padic_integer_map p)` THEN
      REWRITE_TAC[ring_monomorphism; INTEGER_RING; IN_UNIV] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[REWRITE_RULE[INFINITE] int_INFINITE] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ring_carrier(padic_integer_ring p)` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
    GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `integer_ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`;
                 `ideal_generated (padic_integer_ring p)
                    {padic_integer_map p (&p)}`;
                 `J:(num->int->bool)->bool`] DVR_IDEAL_MAXIMAL_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THEN
  ASM_CASES_TAC `n = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IDEAL_POW_0]) THEN
    REWRITE_TAC[IDEAL_POW_0] THEN
    MP_TAC(ISPECL
     [`subring_generated k (rat_localized_at k p:A->bool)`; `k:A ring`;
      `\x:A. x`;
      `quotient_ring (padic_integer_ring p)
                     (ring_carrier(padic_integer_ring p))`;
      `\g. ring_matrix_map
            (ring_coset (padic_integer_ring p)
                        (ring_carrier(padic_integer_ring p)))
            (ec_tate_rep (k,(h:real->A) a1,h a2,h a3,h a4,h a6) p
                         (P:num->(A#A)option,Q) g)`;
      `\t:A->A. t`] GFA_FLAT_TRIVIAL) THEN
    REWRITE_TAC[ETA_AX; RING_HOMOMORPHISM_INCLUSION] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[TRIVIAL_QUOTIENT_RING; proper_ideal; PSUBSET_IRREFL];
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a1:real`; `a2:real`;
                   `a3:real`; `a4:real`; `a6:real`; `p:num`;
                   `P:num->(A#A)option`; `Q:num->(A#A)option`; `n:num`]
      FTA_LEVEL_FLAT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* T_p(E) at good odd primes.                                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* T_p(E) is flat at a good odd prime p.                                     *)
(* ------------------------------------------------------------------------- *)

let EC_TATE_REP_FLAT_AT_GOOD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p P Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        ec_tate_bases (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p (P,Q)
        ==> galois_rep_flat_at (subfield_generated k {},k) I
             (padic_integer_ring p)
             (ideal_generated (padic_integer_ring p)
                {padic_integer_map p (&p)})
             (ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) p (P,Q)) p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` RATIONAL_FIELD_EMBEDDING_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int A1`; `real_of_int A2`;
                 `real_of_int A3`; `real_of_int A4`; `real_of_int A6`;
                 `p:num`; `P:num->(A#A)option`; `Q:num->(A#A)option`]
    EC_TATE_REP_FLAT_AT_MODULES) THEN
  ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT; QGF_DISC_INT] THEN
  REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ODD p` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_ODD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `p EXP n`]
    EC_FLAT_GALOIS_MODULE_GOOD_REDUCTION_QBAR) THEN
  ASM_REWRITE_TAC[ODD_EXP]);;

(* ------------------------------------------------------------------------- *)
(* E3, the flat conjunct: the flat condition for T_p(E) base-changed along   *)
(* f : Z_p -> O, at a good odd prime p.                                      *)
(* ------------------------------------------------------------------------- *)

let EC_TATE_REP_FLAT_CONDITION = prove
 (`!(k:A ring) (O:C ring) jO f A1 A2 A3 A4 A6 p P Q S.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        ec_tate_bases (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
        ring_homomorphism(padic_integer_ring p,O) f /\
        IMAGE f (ideal_generated (padic_integer_ring p)
                   {padic_integer_map p (&p)}) SUBSET jO /\
        FINITE(ring_carrier(quotient_ring O jO)) /\
        p IN S /\
        (!q. prime q /\ ~(q IN S)
             ==> ~((&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)))
        ==> galois_rep_flat_condition
             (subfield_generated k {},k) I O jO
             (\g. ring_matrix_map f
                   (ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6) p (P,Q) g))
             p S`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC GALOIS_REP_FLAT_CONDITION_BASE_CHANGE THEN
  MAP_EVERY EXISTS_TAC
   [`padic_integer_ring p`;
    `ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}`] THEN
  REWRITE_TAC[ETA_AX] THEN
  ASM_REWRITE_TAC[galois_rep_flat_condition] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                   `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `p:num`; `P:num->(A#A)option`;
                   `Q:num->(A#A)option`] EC_TATE_REP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[I_THM];
    MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `p:num`; `P:num->(A#A)option`;
                   `Q:num->(A#A)option`; `g:A->A`] TCF_GALOIS_MATRIX) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                   `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `p:num`; `P:num->(A#A)option`;
                   `Q:num->(A#A)option`] EC_TATE_REP_DET_CYCLOTOMIC) THEN
    ASM_REWRITE_TAC[I_THM];
    MATCH_MP_TAC EC_TATE_REP_FLAT_AT_GOOD THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC EC_TATE_REP_UNRAMIFIED THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The ordinary condition, the flat condition and the Frobenius              *)
(* characteristic polynomials of T_p(E) base-changed along f : Z_p ->        *)
(* O.                                                                        *)
(* ------------------------------------------------------------------------- *)

let EC_TATE_REP_CONDITION_CHARPOLY_FLAT = prove
 (`!(k:A ring) (O:C ring) jO f A1 A2 A3 A4 A6 p P Q S.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
         ==> ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        ec_tate_bases (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
        ring_homomorphism(padic_integer_ring p,O) f /\
        IMAGE f (ideal_generated (padic_integer_ring p)
                   {padic_integer_map p (&p)}) SUBSET jO /\
        FINITE(ring_carrier(quotient_ring O jO)) /\
        p IN S /\
        (!q. prime q /\ ~(q IN S)
             ==> ~((&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)))
        ==> (((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) \/
              ~((&p:int) divides
                ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                         A4 rem &p,A6 rem &p))
              ==> galois_rep_ordinary_condition
                   (subfield_generated k {},k) I O jO
                   (\g. ring_matrix_map f
                         (ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6) p (P,Q) g))
                   p S) /\
            (~(p = 2) /\
             ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6))
             ==> galois_rep_flat_condition
                   (subfield_generated k {},k) I O jO
                   (\g. ring_matrix_map f
                         (ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6) p (P,Q) g))
                   p S) /\
            (!l v m fr.
                prime l /\ ~(l IN S) /\
                valuation_lies_over k (v,m) l /\
                is_frobenius_at (subfield_generated k {},k) I
                  (v,m) l fr
                ==> ring_matrix_charpoly O
                      (ring_matrix_map f
                        (ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) p (P,Q) fr)) =
                    poly_add O
                     (poly_sub O
                       (poly_mul O (poly_var O one) (poly_var O one))
                       (poly_mul O
                         (poly_const O
                           (ring_of_int O
                             (ec_trace(integer_mod_ring l,A1 rem &l,
                                       A2 rem &l,A3 rem &l,A4 rem &l,
                                       A6 rem &l))))
                         (poly_var O one)))
                     (poly_const O (ring_of_num O l))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC EC_TATE_REP_ORDINARY_CONDITION THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN MATCH_MP_TAC EC_TATE_REP_FLAT_CONDITION THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC
     [`l:num`; `v:A->bool`; `m:A->bool`; `fr:A->A`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; `O:C ring`; `f:(num->int->bool)->C`; `A1:int`; `A2:int`;
      `A3:int`; `A4:int`; `A6:int`; `p:num`; `P:num->(A#A)option`;
      `Q:num->(A#A)option`; `l:num`; `v:A->bool`; `m:A->bool`; `fr:A->A`]
     EC_TATE_REP_CHARPOLY_FROBENIUS_BASE_CHANGE) THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* rho_{E,p} along a base change F_p -> kk.                                  *)
(* ------------------------------------------------------------------------- *)

(* The facts both targets need: kk/{0} is finite, the matrices of rho_{E,p}  *)
(* on the Galois group of Z_(p) are matrices over F_p, and rho_{E,p} is flat *)
(* at p over F_p with j = {0}.                                               *)

let FBC_REP_FACTS = prove
 (`!(k:A ring) (kk:K ring) A1 A2 A3 A4 A6 p P Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        FINITE(ring_carrier kk) /\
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
                                      ring_of_int k A6) p (P,Q) g)) /\
            galois_rep_flat_at (subfield_generated k {},k) I
             (integer_mod_ring p) {ring_0(integer_mod_ring p)}
             (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) p (P,Q)) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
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
    SIMP_TAC[];
    MATCH_MP_TAC EC_GALOIS_REP_FLAT_AT_GOOD THEN ASM_REWRITE_TAC[]]);;

let EC_GALOIS_REP_FLAT_AT_GOOD_BASE_CHANGE = prove
 (`!(k:A ring) (kk:K ring) iota A1 A2 A3 A4 A6 p P Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        FINITE(ring_carrier kk) /\
        ring_homomorphism(integer_mod_ring p,kk) iota /\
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
                 `Q:(A#A)option`] FBC_REP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `integer_mod_ring p`; `{ring_0(integer_mod_ring p)}`; `kk:K ring`;
    `{ring_0(kk:K ring)}`; `iota:int->K`;
    `ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int (k:A ring) A6) p
                   (P:(A#A)option,Q)`; `p:num`]
   GALOIS_REP_FLAT_AT_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[]);;

let EC_GALOIS_REP_FLAT_CONDITION_GOOD = prove
 (`!(k:A ring) (kk:K ring) iota A1 A2 A3 A4 A6 p P Q S.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        FINITE(ring_carrier kk) /\
        ring_homomorphism(integer_mod_ring p,kk) iota /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) p (P,Q) /\
        p IN S /\
        (!q. prime q /\ ~(q IN S)
             ==> ~((&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)))
        ==> galois_rep_flat_condition (subfield_generated k {},k) I
             kk {ring_0 kk}
             (\g. ring_matrix_map iota
                   (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) p (P,Q) g)) p S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `kk:K ring`; `A1:int`; `A2:int`; `A3:int`;
                 `A4:int`; `A6:int`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`] FBC_REP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `kk:K ring`; `iota:int->K`; `A1:int`;
                 `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`;
                 `P:(A#A)option`; `Q:(A#A)option`] ORG_REP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `integer_mod_ring p`; `{ring_0(integer_mod_ring p)}`; `kk:K ring`;
    `{ring_0(kk:K ring)}`; `iota:int->K`;
    `ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int (k:A ring) A6) p
                   (P:(A#A)option,Q)`; `p:num`; `S:num->bool`]
   GALOIS_REP_FLAT_CONDITION_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[galois_rep_flat_condition] THEN
  MATCH_MP_TAC ORG_UNRAMIFIED_OUTSIDE THEN ASM_REWRITE_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecflatadic_iface;;
type_invention_error := ellport_ecflatadic_tie;;
