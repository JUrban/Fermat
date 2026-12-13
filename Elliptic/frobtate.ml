(* ========================================================================= *)
(* Frobenius on the Tate module, Schoof's criterion, and the supersingular   *)
(* isogeny graph.                                                            *)
(*                                                                           *)
(* Let E have Delta <> 0 over the finite field f with q elements, let        *)
(* h: f -> k be a monomorphism into an algebraically closed field, pi =      *)
(* ec_qfrob k q the q-power Frobenius on E^h(k), and a = ec_trace E =        *)
(* q + 1 - #E(f).                                                            *)
(* - The Weil pairing commutes with monomorphisms of algebraically closed    *)
(*   fields, so e(pi P, pi Q) = e(P,Q)^q (EC_WEIL_MONOMORPHISM,              *)
(*   EC_WEIL_QFROB).                                                         *)
(* - pi^2 - a pi + q = 0 at every point of E^h(k): Manin's relation at the   *)
(*   generic point (EC_FROB_CHAR_EQ, ecfrob.ml), carried over by base change *)
(*   and specialization (EC_QFROB_CHAR_EQ).                                  *)
(* - On any basis of E[n], n prime to the characteristic, every matrix of    *)
(*   pi has determinant q and trace a modulo n, and #E(f) == det(1 - pi)     *)
(*   (mod n) (EC_FROB_TORSION_MATRIX, EC_FROB_TORSION_COUNT). On compatible  *)
(*   bases of the E[l^m] (EC_TATE_BASIS) the matrices are compatible, so pi  *)
(*   has characteristic polynomial x^2 - a x + q on T_l (EC_FROB_TATE).      *)
(* - Schoof's criterion: pi^2 - t pi + q = 0 on E[n] iff t == a (mod n).     *)
(*   With the Hasse bound, residues modulo primes with product N,            *)
(*   N^2 > 16 q, determine #E(f) (EC_SCHOOF_CRITERION, EC_SCHOOF_COUNT,      *)
(*   EC_SCHOOF).                                                             *)
(*                                                                           *)
(* Over an algebraically closed field:                                       *)
(* - E/G is supersingular iff E is, for every finite subgroup G              *)
(*   (EC_VELU_PTRIV, EC_VELU_SSJ); over F_q, an isogeny with a               *)
(*   Frobenius-stable kernel preserves the trace                             *)
(*   (EC_ISOGENY_SUPERSINGULAR);                                             *)
(* - for a prime l other than the characteristic, E has exactly l + 1        *)
(*   subgroups of order l (EC_LSUBGROUPS). So every supersingular            *)
(*   j-invariant has exactly l + 1 outgoing l-isogenies, all to              *)
(*   supersingular j-invariants (EC_SSJ_ISOGENY_GRAPH): the supersingular    *)
(*   l-isogeny graph is (l+1)-regular, counted with multiplicity.            *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/supersing.ml";;
needs "Elliptic/tatemod.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_frobtate_iface = !the_interface;;
let ellport_frobtate_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Type abbreviation for elements of the function field, removed at the      *)
(* end of the file.                                                          *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("ecL",
  `:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`);;

(* ------------------------------------------------------------------------- *)
(* The Weil pairing under field monomorphisms, and its Galois                *)
(* equivariance for the q-power Frobenius.                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Base change B = ec_fbase h E k on constants, X, Y, constant points and    *)
(* translations.                                                             *)
(* ------------------------------------------------------------------------- *)

let FRA_FBASE_BASICS = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6.
        field f /\ field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_monomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                              ec_ffield(k,h a1,h a2,h a3,h a4,h a6))
                             (ec_fbase h (f,a1,a2,a3,a4,a6) k) /\
            (!c. c IN ring_carrier f
                 ==> ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) IN
                     ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                     ec_fbase h (f,a1,a2,a3,a4,a6) k
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                     ec_fpoly(k,h a1,h a2,h a3,h a4,h a6)
                       (poly_const k (h c))) /\
            ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ec_fbase h (f,a1,a2,a3,a4,a6) k
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)) =
            ec_fembed(k,h a1,h a2,h a3,h a4,h a6) (ec_X k) /\
            ec_fbase h (f,a1,a2,a3,a4,a6) k
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) =
            ec_fembed(k,h a1,h a2,h a3,h a4,h a6) (ec_Y k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_FBASE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GENERIC_POINT) THEN
  ASM_REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `poly_const f (c:A) IN ring_carrier(poly_ring f (:1))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[POLY_CONST]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      AP_TERM_TAC THEN
      MATCH_MP_TAC POLY_COMPOSE_HOMOMORPHISM_CONST THEN
      ASM_REWRITE_TAC[]];
    UNDISCH_TAC
     `ec_map (ec_fbase (h:A->B) (f,a1,a2,a3,a4,a6) k)
             (ec_generic(f,a1,a2,a3,a4,a6)) =
      ec_generic(k,h a1,h a2,h a3,h a4,h a6)` THEN
    REWRITE_TAC[ec_generic; ec_map; option_INJ; PAIR_EQ]]);;

let FRA_FBASE_FCONST = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 p.
        field f /\ field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_map (ec_fbase h (f,a1,a2,a3,a4,a6) k)
                   (ec_fconst(f,a1,a2,a3,a4,a6) p) =
            ec_fconst(k,h a1,h a2,h a3,h a4,h a6) (ec_map h p)`,
  REPLICATE_TAC 8 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_fconst; ec_map;
              ec_curve] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] FRA_FBASE_BASICS) THEN
  ASM_SIMP_TAC[]);;

let FRA_FBASE_FTRANS = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 p z.
        algebraically_closed_field f /\ algebraically_closed_field k /\
        ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ec_fbase h (f,a1,a2,a3,a4,a6) k
              (ec_ftrans(f,a1,a2,a3,a4,a6) p z) =
            ec_ftrans(k,h a1,h a2,h a3,h a4,h a6) (ec_map h p)
              (ec_fbase h (f,a1,a2,a3,a4,a6) k z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD o
    check (fun th -> concl th = `algebraically_closed_field(f:A ring)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD o
    check (fun th -> concl th = `algebraically_closed_field(k:B ring)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier k /\ h a2 IN ring_carrier k /\
    h a3 IN ring_carrier k /\ h a4 IN ring_carrier k /\ h a6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(k,(h:A->B) a1,h a2,h a3,h a4,h a6) = ring_0 k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`] EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(k,(h:A->B) a1,h a2,h a3,h a4,h a6) (ec_map h p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_CURVE_MAP THEN EXISTS_TAC `f:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] FRA_FBASE_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_FBASE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_FBASE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `ec_map (h:A->B) p`]
    EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_map (ec_fbase (h:A->B) (f,a1,a2,a3,a4,a6) k o
            ec_ftrans(f,a1,a2,a3,a4,a6) p)
           (ec_generic(f,a1,a2,a3,a4,a6)) =
    ec_map (ec_ftrans(k,h a1,h a2,h a3,h a4,h a6) (ec_map h p) o
            ec_fbase h (f,a1,a2,a3,a4,a6) k)
           (ec_generic(f,a1,a2,a3,a4,a6))`
  MP_TAC THENL
   [REWRITE_TAC[GSYM EC_MAP_COMPOSE] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th]) o
      check (can (MATCH_MP GROUP_HOMOMORPHISM_MUL))) THEN
    ASM_SIMP_TAC[FRA_FBASE_FCONST];
    REWRITE_TAC[ec_generic; ec_map; option_INJ; PAIR_EQ; o_THM] THEN
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `ec_ffield(k:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
    `ec_fbase (h:A->B) (f,a1,a2,a3,a4,a6) k o ec_ftrans(f,a1,a2,a3,a4,a6) p`;
    `ec_ftrans(k,(h:A->B) a1,h a2,h a3,h a4,h a6) (ec_map h p) o
     ec_fbase h (f,a1,a2,a3,a4,a6) k`;
    `z:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`]
   DLA_FFIELD_HOM_EQ) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ec_ffield(k:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Slopes, line functions and Miller functions under base change.            *)
(* ------------------------------------------------------------------------- *)

let FRA_SLOPE_MAP = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 x1 y1 x2 y2.
        field f /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f
        ==> ec_slope(f,a1,a2,a3,a4,a6) (x1,y1) (x2,y2) IN ring_carrier f /\
            h(ec_slope(f,a1,a2,a3,a4,a6) (x1,y1) (x2,y2)) =
            ec_slope(k,h a1,h a2,h a3,h a4,h a6) (h x1,h y1) (h x2,h y2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[ec_slope] THEN
  MP_TAC(RING_MONOMORPHIC_IMAGE_RULE
    (ASSUME `ring_monomorphism(f,k) (h:A->B)`) `x1:A = x2`) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  (CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC]) THEN
  CONV_TAC(LAND_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV
    (ASSUME `field(f:A ring)`)
    (ASSUME `ring_homomorphism(f,k) (h:A->B)`))) THEN
  REFL_TAC);;

let FRA_LINE_PUSH = prove
 (`!l l' (th:C->D).
        field l /\ ring_homomorphism(l,l') th
        ==> !x y u v w.
              x IN ring_carrier l /\ y IN ring_carrier l /\
              u IN ring_carrier l /\ v IN ring_carrier l /\
              w IN ring_carrier l
              ==> th(ring_div l (ring_sub l (ring_sub l y (ring_mul l u x)) v)
                                (ring_sub l x w)) =
                  ring_div l' (ring_sub l' (ring_sub l' (th y)
                                             (ring_mul l' (th u) (th x)))
                                           (th v))
                              (ring_sub l' (th x) (th w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:C ring`; `l':D ring`; `th:C->D`]
    FIELD_HOMOMORPHISM_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul l u x IN ring_carrier l /\
    ring_sub l y (ring_mul l u x) IN ring_carrier l /\
    ring_sub l (ring_sub l y (ring_mul l u x)) v IN ring_carrier l /\
    ring_sub l x w IN ring_carrier (l:C ring)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL;
    MATCH_MP RING_HOMOMORPHISM_SUB
      (ASSUME `ring_homomorphism(l,l') (th:C->D)`);
    MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(l,l') (th:C->D)`)]);;

let FRA_FBASE_FLINE = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 p r.
        field f /\ field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) r
        ==> ec_fline(f,a1,a2,a3,a4,a6) p r IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ec_fbase h (f,a1,a2,a3,a4,a6) k (ec_fline(f,a1,a2,a3,a4,a6) p r) =
            ec_fline(k,h a1,h a2,h a3,h a4,h a6) (ec_map h p) (ec_map h r)`,
  let tac0 =
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_fline; ec_map] THEN
    MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`] FRA_FBASE_BASICS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
               CONJUNCT1) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    REWRITE_TAC[RING_1] in
  REPLICATE_TAC 8 GEN_TAC THEN MATCH_MP_TAC option_INDUCT THEN
  CONJ_TAC THENL [tac0; ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`] THEN
  MATCH_MP_TAC option_INDUCT THEN CONJ_TAC THENL [tac0; ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC [`x2:A`; `y2:A`] THEN
  REWRITE_TAC[ec_curve; ec_map] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] FRA_FBASE_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> rand(concl th) =
                     `ec_fbase (h:A->B) (f,a1,a2,a3,a4,a6) k`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> rand(concl th) = `h:A->B`)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ec_fline] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[] THEN
  MP_TAC(RING_MONOMORPHIC_IMAGE_RULE
    (ASSUME `ring_monomorphism(f,k) (h:A->B)`)
   `x1 = x2 /\
    ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f a1 x2) (a3:A))) =
    ring_0 f`) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
  COND_CASES_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
     `ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                        ec_ffield(k,h a1,h a2,h a3,h a4,h a6))
                       (ec_fbase (h:A->B) (f,a1,a2,a3,a4,a6) k)`)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
    FRA_SLOPE_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = ec_slope(f:A ring,a1,a2,a3,a4,a6) (x1,y1) (x2,y2)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  SUBGOAL_THEN
   `ring_sub f y1 (ring_mul f m x1) IN ring_carrier f /\
    ring_sub f (ring_add f (ring_pow f m 2) (ring_mul f a1 m))
               (ring_add f a2 (ring_add f x1 x2)) IN ring_carrier (f:A ring)`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP FRA_LINE_PUSH (CONJ
     (ASSUME `field(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`)
     (ASSUME
     `ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                        ec_ffield(k,h a1,h a2,h a3,h a4,h a6))
                       (ec_fbase (h:A->B) (f,a1,a2,a3,a4,a6) k)`))] THEN
  CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV
    (ASSUME `field(f:A ring)`)
    (ASSUME `ring_homomorphism(f,k) (h:A->B)`))) THEN
  REFL_TAC);;

let FRA_FBASE_FMILLER = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 t n.
        field f /\ field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) t
        ==> ec_fmiller(f,a1,a2,a3,a4,a6) t n IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ec_fbase h (f,a1,a2,a3,a4,a6) k
              (ec_fmiller(f,a1,a2,a3,a4,a6) t n) =
            ec_fmiller(k,h a1,h a2,h a3,h a4,h a6) (ec_map h t) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] FRA_FBASE_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
             CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_MAP_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[ec_fmiller; RING_1] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) o
      check (fun th -> rand(concl th) =
                       `ec_fbase (h:A->B) (f,a1,a2,a3,a4,a6) k`));
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ec_curve(f:A ring,a1,a2,a3,a4,a6)
      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) t n) /\
    ec_map (h:A->B) (group_pow (ec_group(f,a1,a2,a3,a4,a6)) t n) =
    group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) (ec_map h t) n`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `t:(A#A)option`;
                     `n:num`] GROUP_POW) THEN
      ASM_REWRITE_TAC[IN];
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[IN]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`;
                 `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) t n`;
                 `t:(A#A)option`] FRA_FBASE_FLINE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ec_fmiller; RING_MUL] THEN
  FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) o
    check (fun th -> rand(concl th) =
                     `ec_fbase (h:A->B) (f,a1,a2,a3,a4,a6) k`)));;

(* ------------------------------------------------------------------------- *)
(* The Weil pairing commutes with field monomorphisms, and the q-power       *)
(* Frobenius raises it to the q-th power.                                    *)
(* ------------------------------------------------------------------------- *)

let FRA_FCONST_UNIQUE = prove
 (`!k b1 b2 b3 b4 b6:B a x y.
        ring_mul (ec_ffield(k,b1,b2,b3,b4,b6))
          (ec_fpoly(k,b1,b2,b3,b4,b6) (poly_const k a)) x = y
        ==> !b. field k /\
                b1 IN ring_carrier k /\ b2 IN ring_carrier k /\
                b3 IN ring_carrier k /\ b4 IN ring_carrier k /\
                b6 IN ring_carrier k /\
                a IN ring_carrier k /\ b IN ring_carrier k /\
                x IN ring_carrier(ec_ffield(k,b1,b2,b3,b4,b6)) /\
                ~(x = ring_0(ec_ffield(k,b1,b2,b3,b4,b6))) /\
                ring_mul (ec_ffield(k,b1,b2,b3,b4,b6))
                  (ec_fpoly(k,b1,b2,b3,b4,b6) (poly_const k b)) x = y
                ==> b = a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`]
    ECFTRANS_KAPPA) THEN
  MP_TAC(ISPECL [`k:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN o CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  EXISTS_TAC `ec_ffield(k:B ring,b1,b2,b3,b4,b6)` THEN
  EXISTS_TAC
   `x:((((1->num)->B)#((1->num)->B))#(((1->num)->B)#((1->num)->B))->bool)` THEN
  ASM_SIMP_TAC[]);;

let EC_WEIL_MONOMORPHISM = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 n p1 p2.
        algebraically_closed_field f /\ algebraically_closed_field k /\
        ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p1 /\ ec_curve(f,a1,a2,a3,a4,a6) p2 /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p1 n = NONE /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p2 n = NONE
        ==> ec_weil(k,h a1,h a2,h a3,h a4,h a6) n (ec_map h p1) (ec_map h p2) =
            h(ec_weil(f,a1,a2,a3,a4,a6) n p1 p2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD o
    check (fun th -> concl th = `algebraically_closed_field(f:A ring)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD o
    check (fun th -> concl th = `algebraically_closed_field(k:B ring)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier k /\ h a2 IN ring_carrier k /\
    h a3 IN ring_carrier k /\ h a4 IN ring_carrier k /\ h a6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(k,(h:A->B) a1,h a2,h a3,h a4,h a6) = ring_0 k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`] EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_MAP_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE
        ==> ec_curve(k,(h:A->B) a1,h a2,h a3,h a4,h a6) (ec_map h p) /\
            group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) (ec_map h p) n =
            NONE /\
            ec_curve(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p) /\
            ec_map h (ec_neg(f,a1,a2,a3,a4,a6) p) =
            ec_neg(k,h a1,h a2,h a3,h a4,h a6) (ec_map h p)`
  (fun th -> MP_TAC(SPEC `p1:(A#A)option` th) THEN
             MP_TAC(SPEC `p2:(A#A)option` th)) THENL
   [GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC EC_CURVE_MAP THEN EXISTS_TAC `f:A ring` THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o SPECL [`p:(A#A)option`; `n:num`] o
        MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[IN; ec_map] THEN MESON_TAC[];
      MATCH_MP_TAC EC_CURVE_NEG THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EC_NEG_MAP THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p1:(A#A)option`; `p2:(A#A)option`] EC_WEIL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "wE"))) THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `n:num`; `ec_map (h:A->B) p1`;
                 `ec_map (h:A->B) p2`] EC_WEIL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "wK"))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p1:(A#A)option`] EC_FMILLER_TORSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p2:(A#A)option`] EC_FMILLER_TORSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p1:(A#A)option`; `p2:(A#A)option`]
    EC_FMILLER_TRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p2:(A#A)option`; `p1:(A#A)option`]
    EC_FMILLER_TRANS) THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `n:num`;
                 `ec_map (h:A->B) p2`] EC_FMILLER_TORSION) THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `n:num`;
                 `ec_map (h:A->B) p1`; `ec_map (h:A->B) p2`]
    EC_FMILLER_TRANS) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))) THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `ec_neg(f:A ring,a1,a2,a3,a4,a6) p1`;
                 `n:num`] FRA_FBASE_FMILLER) THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `ec_neg(f:A ring,a1,a2,a3,a4,a6) p2`;
                 `n:num`] FRA_FBASE_FMILLER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p2:(A#A)option`;
                 `ec_fmiller(f:A ring,a1,a2,a3,a4,a6)
                    (ec_neg(f,a1,a2,a3,a4,a6) p1) n`] FRA_FBASE_FTRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p1:(A#A)option`;
                 `ec_fmiller(f:A ring,a1,a2,a3,a4,a6)
                    (ec_neg(f,a1,a2,a3,a4,a6) p2) n`] FRA_FBASE_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] FRA_FBASE_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> rand(concl th) =
                     `ec_fbase (h:A->B) (f,a1,a2,a3,a4,a6) k`)) THEN
  REMOVE_THEN "wE"
   (MP_TAC o AP_TERM `ec_fbase (h:A->B) (f,a1,a2,a3,a4,a6) k`) THEN
  FIRST_ASSUM((fun th -> ASM_SIMP_TAC[RING_MUL;
    MATCH_MP RING_HOMOMORPHISM_MUL th]) o
    check (fun th -> rand(concl th) =
                     `ec_fbase (h:A->B) (f,a1,a2,a3,a4,a6) k`)) THEN
  DISCH_TAC THEN
  REMOVE_THEN "wK" (MP_TAC o MATCH_MP FRA_FCONST_UNIQUE) THEN
  DISCH_THEN(MP_TAC o SPEC `(h:A->B)(ec_weil(f,a1,a2,a3,a4,a6) n p1 p2)`) THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0; EC_FFIELD_BASICS] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let EC_WEIL_QFROB = prove
 (`!f a1 a2 a3 a4 a6:A q n p1 p2.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        prime(ring_char f) /\ (?r. 1 <= r /\ q = ring_char f EXP r) /\
        ring_pow f a1 q = a1 /\ ring_pow f a2 q = a2 /\ ring_pow f a3 q = a3 /\
        ring_pow f a4 q = a4 /\ ring_pow f a6 q = a6 /\
        ec_curve(f,a1,a2,a3,a4,a6) p1 /\ ec_curve(f,a1,a2,a3,a4,a6) p2 /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p1 n = NONE /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p2 n = NONE
        ==> ec_weil(f,a1,a2,a3,a4,a6) n (ec_qfrob f q p1) (ec_qfrob f q p2) =
            ring_pow f (ec_weil(f,a1,a2,a3,a4,a6) n p1 p2) q`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `q:num`] TMC_QPOW_AUTO) THEN
  ASM_REWRITE_TAC[ring_automorphism] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM o
             CONJUNCT2) THEN
  MP_TAC(ISPECL [`f:A ring`; `f:A ring`; `\z. ring_pow (f:A ring) z q`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`;
                 `p1:(A#A)option`; `p2:(A#A)option`] EC_WEIL_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[TMD_QFROB_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Frobenius over the algebraic closure of a finite field:                   *)
(* pi^2 - a pi + q = 0 at every point.                                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Bookkeeping: the base-changed curve over k and the q-power Frobenius.     *)
(* ------------------------------------------------------------------------- *)

let EC_QFROB_FINITE = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6.
        field f /\ FINITE(ring_carrier f) /\
        algebraically_closed_field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> h a1 IN ring_carrier k /\ h a2 IN ring_carrier k /\
            h a3 IN ring_carrier k /\ h a4 IN ring_carrier k /\
            h a6 IN ring_carrier k /\
            ~(ec_disc(k,h a1,h a2,h a3,h a4,h a6) = ring_0 k) /\
            ring_char k = ring_char f /\ prime(ring_char k) /\
            (?r. 1 <= r /\ CARD(ring_carrier f) = ring_char k EXP r) /\
            ring_pow k (h a1) (CARD(ring_carrier f)) = h a1 /\
            ring_pow k (h a2) (CARD(ring_carrier f)) = h a2 /\
            ring_pow k (h a3) (CARD(ring_carrier f)) = h a3 /\
            ring_pow k (h a4) (CARD(ring_carrier f)) = h a4 /\
            ring_pow k (h a6) (CARD(ring_carrier f)) = h a6 /\
            group_automorphism (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                               (ec_qfrob k (CARD(ring_carrier f)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier k /\ h a2 IN ring_carrier k /\
    h a3 IN ring_carrier k /\ h a4 IN ring_carrier k /\ h a6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(k,(h:A->B) a1,h a2,h a3,h a4,h a6) = ring_0 k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`] EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(k:B ring) = ring_char(f:A ring)` ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `h:A->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prime(ring_char(f:A ring)) /\
    ?r. 1 <= r /\ CARD(ring_carrier f) = ring_char(f:A ring) EXP r`
  (CONJUNCTS_THEN ASSUME_TAC) THENL
   [MP_TAC(ISPEC `f:A ring` FINITE_FIELD_CARD_CHAR_POW) THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= (r:num) <=> ~(r = 0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier f
        ==> ring_pow k ((h:A->B) c) (CARD(ring_carrier f)) = h c`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`c:A`; `CARD(ring_carrier(f:A ring))`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC FINITE_FIELD_POW_CARD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `CARD(ring_carrier(f:A ring))`]
    EC_QFROB_HOM) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Specialization of integer multiples of an arbitrary point of E(F(E)).     *)
(* ------------------------------------------------------------------------- *)

let FRB_FINITE_PAIR_MONO3 = prove
 (`!P Q R S U:A->B->bool.
        (!x y. P x y /\ Q x y /\ R x y /\ S x y ==> U x y)
        ==> FINITE {(x,y) | P x y /\ ~Q x y}
            ==> FINITE {(x,y) | P x y /\ ~R x y}
            ==> FINITE {(x,y) | P x y /\ ~S x y}
            ==> FINITE {(x,y) | P x y /\ ~U x y}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{(x,y) | (P:A->B->bool) x y /\ ~Q x y} UNION
              {(x,y) | P x y /\ ~R x y} UNION {(x,y) | P x y /\ ~S x y}` THEN
  ASM_REWRITE_TAC[FINITE_UNION; SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM;
                  IN_UNION] THEN
  ASM_SMT_TAC[]);;

let FRB_FSPEC_POW = prove
 (`!f a1 a2 a3 a4 a6:A r n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) r
        ==> FINITE
             {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                      ~(ec_fdef(f,a1,a2,a3,a4,a6) (x,y) r /\
                        ec_fdef(f,a1,a2,a3,a4,a6) (x,y)
                         (group_pow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                                    r n) /\
                        ec_fspec(f,a1,a2,a3,a4,a6) (x,y)
                         (group_pow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                                    r n) =
                        group_pow (ec_group(f,a1,a2,a3,a4,a6))
                          (ec_fspec(f,a1,a2,a3,a4,a6) (x,y) r) n)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow] THENL
   [REWRITE_TAC[ec_fdef; ec_fspec] THEN
    MATCH_MP_TAC EC_FDEF_COFINITE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `r:(ecL#ecL)option`;
    `group_pow (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))) r n`]
   EC_FSPEC_ADD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`;
      `r:(ecL#ecL)option`; `n:num`] GROUP_POW) THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_PAIR_MONO2 THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let FRB_FSPEC_ZPOW = prove
 (`!f a1 a2 a3 a4 a6:A r m.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) r
        ==> FINITE
             {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                      ~(ec_fdef(f,a1,a2,a3,a4,a6) (x,y) r /\
                        ec_fdef(f,a1,a2,a3,a4,a6) (x,y)
                         (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                                     r m) /\
                        ec_fspec(f,a1,a2,a3,a4,a6) (x,y)
                         (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                                     r m) =
                        group_zpow (ec_group(f,a1,a2,a3,a4,a6))
                          (ec_fspec(f,a1,a2,a3,a4,a6) (x,y) r) m)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST1_TAC)
    (SPEC `m:int` INT_IMAGE) THEN
  REWRITE_TAC[GROUP_ZPOW_POW] THENL
   [MATCH_MP_TAC FRB_FSPEC_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `r:(ecL#ecL)option`; `n:num`] FRB_FSPEC_POW) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] FINITE_PAIR_MONO) THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`;
                 `group_pow (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
                            r n`] EC_FSPEC_NEG) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A relation pi(pi(x)) = a pi(x) + c x between homomorphisms that holds at  *)
(* all but finitely many elements of an infinite abelian group holds         *)
(* everywhere.                                                               *)
(* ------------------------------------------------------------------------- *)

let FRB_GROUP_REL = prove
 (`!G (fr:A->A) a c.
        abelian_group G /\ INFINITE(group_carrier G) /\
        group_homomorphism(G,G) fr /\
        FINITE {x | x IN group_carrier G /\
                    ~(fr(fr x) =
                      group_mul G (group_zpow G (fr x) a) (group_zpow G x c))}
        ==> !x. x IN group_carrier G
                ==> fr(fr x) =
                    group_mul G (group_zpow G (fr x) a) (group_zpow G x c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`;
    `\x. (fr:A->A)(fr x) =
         group_mul G (group_zpow G (fr x) a) (group_zpow G x c)`]
   DLD_GROUP_COFINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(fr:A->A) x IN group_carrier G /\ fr y IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th]) THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_ZPOW] THEN
  MATCH_MP_TAC ABELIAN_GROUP_MUL_MUL_SWAP THEN ASM_SIMP_TAC[GROUP_ZPOW]);;

(* ------------------------------------------------------------------------- *)
(* From the relation at the generic point of E over F(E) to the relation at  *)
(* every point of E(k), for k algebraically closed.                          *)
(* ------------------------------------------------------------------------- *)

let FRB_EC_MAP_POW_POW = prove
 (`!(l:A ring) e1 e2 e3 e4 e6 m n p.
        ec_curve(l,e1,e2,e3,e4,e6) p
        ==> ec_map (\z. ring_pow l z m) (ec_map (\z. ring_pow l z n) p) =
            ec_map (\z. ring_pow l z (n * m)) p`,
  REPLICATE_TAC 8 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_curve] THEN
  SIMP_TAC[option_INJ; PAIR_EQ; RING_POW_POW]);;

let FRB_QFROB_QFROB = prove
 (`!k b1 b2 b3 b4 b6 (q:num) p.
        ec_curve(k:A ring,b1,b2,b3,b4,b6) p
        ==> ec_qfrob k q (ec_qfrob k q p) = ec_qfrob k (q * q) p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_qfrob] THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `q:num`; `q:num`; `p:(A#A)option`] FRB_EC_MAP_POW_POW) THEN
  ASM_REWRITE_TAC[]);;

let FRB_FINITE_OPTION = prove
 (`!(s:(A#B)option->bool) P.
        (!x y. SOME(x,y) IN s ==> P x y)
        ==> FINITE {(x,y) | P x y} ==> FINITE s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `NONE INSERT IMAGE SOME {(x:A,y:B) | P x y}` THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; FORALL_OPTION_THM; FORALL_PAIR_THM; IN_INSERT;
              IN_IMAGE; option_DISTINCT; option_INJ; UNWIND_THM1;
              IN_ELIM_PAIR_THM] THEN
  ASM_MESON_TAC[]);;

let FRB_SPEC_FINITE = prove
 (`!k b1 b2 b3 b4 b6:A q a c.
        field k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\
        ec_curve(ec_fcurve(k,b1,b2,b3,b4,b6))
          (ec_map (\z. ring_pow (ec_ffield(k,b1,b2,b3,b4,b6)) z q)
                  (ec_generic(k,b1,b2,b3,b4,b6))) /\
        ec_map (\z. ring_pow (ec_ffield(k,b1,b2,b3,b4,b6)) z (q * q))
               (ec_generic(k,b1,b2,b3,b4,b6)) =
        group_mul (ec_group(ec_fcurve(k,b1,b2,b3,b4,b6)))
          (group_zpow (ec_group(ec_fcurve(k,b1,b2,b3,b4,b6)))
             (ec_map (\z. ring_pow (ec_ffield(k,b1,b2,b3,b4,b6)) z q)
                     (ec_generic(k,b1,b2,b3,b4,b6))) a)
          (group_zpow (ec_group(ec_fcurve(k,b1,b2,b3,b4,b6)))
             (ec_generic(k,b1,b2,b3,b4,b6)) c)
        ==> FINITE {(x,y) | ec_curve(k,b1,b2,b3,b4,b6) (SOME(x,y)) /\
                    ~(ec_qfrob k q (ec_qfrob k q (SOME(x,y))) =
                      group_mul (ec_group(k,b1,b2,b3,b4,b6))
                        (group_zpow (ec_group(k,b1,b2,b3,b4,b6))
                           (ec_qfrob k q (SOME(x,y))) a)
                        (group_zpow (ec_group(k,b1,b2,b3,b4,b6))
                           (SOME(x,y)) c))}`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "rel") THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    EC_FCURVE_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "rel" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "rel") THEN
  SUBGOAL_THEN
   `ec_curve(ec_fcurve(k:A ring,b1,b2,b3,b4,b6))
            (ec_generic(k,b1,b2,b3,b4,b6))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ec_fcurve; ec_generic; EC_GENERIC_POINT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(ec_fcurve(k:A ring,b1,b2,b3,b4,b6))
     (group_zpow (ec_group(ec_fcurve(k,b1,b2,b3,b4,b6)))
        (ec_map (\z. ring_pow (ec_ffield(k,b1,b2,b3,b4,b6)) z q)
                (ec_generic(k,b1,b2,b3,b4,b6))) a) /\
    ec_curve(ec_fcurve(k:A ring,b1,b2,b3,b4,b6))
     (group_zpow (ec_group(ec_fcurve(k,b1,b2,b3,b4,b6)))
        (ec_generic(k,b1,b2,b3,b4,b6)) c)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`ec_group(ec_fcurve(k:A ring,b1,b2,b3,b4,b6))`;
        `ec_map (\z. ring_pow (ec_ffield(k:A ring,b1,b2,b3,b4,b6)) z q)
                (ec_generic(k,b1,b2,b3,b4,b6))`; `a:int`] GROUP_ZPOW);
      MP_TAC(ISPECL
       [`ec_group(ec_fcurve(k:A ring,b1,b2,b3,b4,b6))`;
        `ec_generic(k:A ring,b1,b2,b3,b4,b6)`; `c:int`] GROUP_ZPOW)] THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
    `ec_map (\z. ring_pow (ec_ffield(k:A ring,b1,b2,b3,b4,b6)) z q)
            (ec_generic(k,b1,b2,b3,b4,b6))`; `a:int`] FRB_FSPEC_ZPOW) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
    `ec_generic(k:A ring,b1,b2,b3,b4,b6)`; `c:int`] FRB_FSPEC_ZPOW) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
    `group_zpow (ec_group(ec_fcurve(k:A ring,b1,b2,b3,b4,b6)))
        (ec_map (\z. ring_pow (ec_ffield(k,b1,b2,b3,b4,b6)) z q)
                (ec_generic(k,b1,b2,b3,b4,b6))) a`;
    `group_zpow (ec_group(ec_fcurve(k:A ring,b1,b2,b3,b4,b6)))
        (ec_generic(k,b1,b2,b3,b4,b6)) c`] EC_FSPEC_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FRB_FINITE_PAIR_MONO3 THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `q:num`; `SOME(x:A,y:A)`] FRB_QFROB_QFROB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `x:A`; `y:A`; `(q:num) * q`] TMC_FSPEC_QPOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `x:A`; `y:A`; `q:num`] TMC_FSPEC_QPOW) THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `x:A`; `y:A`] EC_FSPEC_GENERIC) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let FRB_SPEC_RELATION = prove
 (`!k b1 b2 b3 b4 b6:A q a c.
        algebraically_closed_field k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\
        group_homomorphism(ec_group(k,b1,b2,b3,b4,b6),
                           ec_group(k,b1,b2,b3,b4,b6)) (ec_qfrob k q) /\
        ec_curve(ec_fcurve(k,b1,b2,b3,b4,b6))
          (ec_map (\z. ring_pow (ec_ffield(k,b1,b2,b3,b4,b6)) z q)
                  (ec_generic(k,b1,b2,b3,b4,b6))) /\
        ec_map (\z. ring_pow (ec_ffield(k,b1,b2,b3,b4,b6)) z (q * q))
               (ec_generic(k,b1,b2,b3,b4,b6)) =
        group_mul (ec_group(ec_fcurve(k,b1,b2,b3,b4,b6)))
          (group_zpow (ec_group(ec_fcurve(k,b1,b2,b3,b4,b6)))
             (ec_map (\z. ring_pow (ec_ffield(k,b1,b2,b3,b4,b6)) z q)
                     (ec_generic(k,b1,b2,b3,b4,b6))) a)
          (group_zpow (ec_group(ec_fcurve(k,b1,b2,b3,b4,b6)))
             (ec_generic(k,b1,b2,b3,b4,b6)) c)
        ==> !p. ec_curve(k,b1,b2,b3,b4,b6) p
                ==> ec_qfrob k q (ec_qfrob k q p) =
                    group_mul (ec_group(k,b1,b2,b3,b4,b6))
                      (group_zpow (ec_group(k,b1,b2,b3,b4,b6))
                         (ec_qfrob k q p) a)
                      (group_zpow (ec_group(k,b1,b2,b3,b4,b6)) p c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `q:num`; `a:int`; `c:int`] FRB_SPEC_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    VME_CURVE_INFINITE) THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       ASSUME_TAC(last(CONJUNCTS th))) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,b1,b2,b3,b4,b6)`; `ec_qfrob (k:A ring) q`;
                 `a:int`; `c:int`] FRB_GROUP_REL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_comb(concl th) && fst(dest_const(rator(concl th))) = "FINITE")) THEN
    MATCH_MP_TAC FRB_FINITE_OPTION THEN
    REWRITE_TAC[IN_ELIM_THM; IN] THEN MESON_TAC[];
    REWRITE_TAC[IN] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Base change of phi^2 - a phi + q = 0 to E^h over F(E^h), and the main     *)
(* theorem.                                                                  *)
(* ------------------------------------------------------------------------- *)

let FRB_BASE_CHAR_EQ = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6.
        field f /\ FINITE(ring_carrier f) /\ field k /\
        ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_curve(ec_fcurve(k,h a1,h a2,h a3,h a4,h a6))
              (ec_map (\z. ring_pow (ec_ffield(k,h a1,h a2,h a3,h a4,h a6)) z
                             (CARD(ring_carrier f)))
                      (ec_generic(k,h a1,h a2,h a3,h a4,h a6))) /\
            ec_map (\z. ring_pow (ec_ffield(k,h a1,h a2,h a3,h a4,h a6)) z
                          (CARD(ring_carrier f) * CARD(ring_carrier f)))
                   (ec_generic(k,h a1,h a2,h a3,h a4,h a6)) =
            group_mul (ec_group(ec_fcurve(k,h a1,h a2,h a3,h a4,h a6)))
              (group_zpow (ec_group(ec_fcurve(k,h a1,h a2,h a3,h a4,h a6)))
                 (ec_map (\z. ring_pow (ec_ffield(k,h a1,h a2,h a3,h a4,h a6))
                                       z (CARD(ring_carrier f)))
                         (ec_generic(k,h a1,h a2,h a3,h a4,h a6)))
                 (ec_trace(f,a1,a2,a3,a4,a6)))
              (group_zpow (ec_group(ec_fcurve(k,h a1,h a2,h a3,h a4,h a6)))
                 (ec_generic(k,h a1,h a2,h a3,h a4,h a6))
                 (--(&(CARD(ring_carrier f)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier k /\ h a2 IN ring_carrier k /\
    h a3 IN ring_carrier k /\ h a4 IN ring_carrier k /\ h a6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(k,(h:A->B) a1,h a2,h a3,h a4,h a6) = ring_0 k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`] EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_FBASE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "rhom" o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)
   (STRIP_ASSUME_TAC o REWRITE_RULE[ec_generic; ec_map; option_INJ; PAIR_EQ] o
    CONJUNCT1 o CONJUNCT2 o CONJUNCT2)) THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_FBASE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ghom") THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FROB_BASICS) THEN
  ASM_REWRITE_TAC[ec_ffrob] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GENERIC_POINT) THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`] EC_GENERIC_POINT) THEN
  ASM_REWRITE_TAC[ec_curve] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `ec_map (\z. ring_pow (ec_ffield(k,h a1,h a2,h a3,h a4,h a6)) z
                  (CARD(ring_carrier f)))
           (ec_generic(k,(h:A->B) a1,h a2,h a3,h a4,h a6)) =
    ec_map (ec_fbase h (f,a1,a2,a3,a4,a6) k)
      (ec_map (\z. ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z
                     (CARD(ring_carrier f)))
              (ec_generic(f,a1,a2,a3,a4,a6))) /\
    ec_map (\z. ring_pow (ec_ffield(k,h a1,h a2,h a3,h a4,h a6)) z
                  (CARD(ring_carrier f) * CARD(ring_carrier f)))
           (ec_generic(k,h a1,h a2,h a3,h a4,h a6)) =
    ec_map (ec_fbase h (f,a1,a2,a3,a4,a6) k)
      (ec_map (\z. ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z
                     (CARD(ring_carrier f)))
        (ec_map (\z. ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) z
                       (CARD(ring_carrier f)))
                (ec_generic(f,a1,a2,a3,a4,a6)))) /\
    ec_generic(k,h a1,h a2,h a3,h a4,h a6) =
    ec_map (ec_fbase h (f,a1,a2,a3,a4,a6) k) (ec_generic(f,a1,a2,a3,a4,a6))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ec_generic; ec_map; option_INJ; PAIR_EQ] THEN
    USE_THEN "rhom" (fun th ->
      ASM_SIMP_TAC[RING_POW; RING_POW_POW; MATCH_MP RING_HOMOMORPHISM_POW th]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`] EC_FCURVE_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    GEN_REWRITE_TAC I [GSYM IN] THEN
    ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FROB_CHAR_EQ) THEN
  ASM_REWRITE_TAC[ec_frob_comb; ec_ffrob] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "ghom" (fun th ->
    ASM_SIMP_TAC[GROUP_ZPOW; MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                 MATCH_MP GROUP_HOMOMORPHISM_ZPOW th]));;

let EC_QFROB_CHAR_EQ = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 p.
        field f /\ FINITE(ring_carrier f) /\
        algebraically_closed_field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(k,h a1,h a2,h a3,h a4,h a6) p
        ==> ec_qfrob k (CARD(ring_carrier f))
              (ec_qfrob k (CARD(ring_carrier f)) p) =
            group_mul (ec_group(k,h a1,h a2,h a3,h a4,h a6))
              (group_zpow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                 (ec_qfrob k (CARD(ring_carrier f)) p)
                 (ec_trace(f,a1,a2,a3,a4,a6)))
              (group_zpow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) p
                 (--(&(CARD(ring_carrier f)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_QFROB_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] FRB_BASE_CHAR_EQ) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `CARD(ring_carrier(f:A ring))`;
                 `ec_trace(f:A ring,a1,a2,a3,a4,a6)`;
                 `--(&(CARD(ring_carrier(f:A ring))):int)`]
    FRB_SPEC_RELATION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM) THEN
    REWRITE_TAC[group_endomorphism];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The matrix of Frobenius on E[n] and on T_l: determinant q and             *)
(* trace a = q + 1 - #E(F_q).                                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Generic lemmas: bases of a group killed by N, linear combinations.        *)
(* ------------------------------------------------------------------------- *)

(* A map from [0,N)^2 onto a set with N^2 elements is injective.             *)

let FRC_SPAN_INJ = prove
 (`!(h:num->num->A) N s.
        FINITE s /\ CARD s = N EXP 2 /\
        (!r. r IN s <=> ?a b. a < N /\ b < N /\ r = h a b)
        ==> !a b c d. a < N /\ b < N /\ c < N /\ d < N /\ h a b = h c d
                      ==> a = c /\ b = d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\z. (h:num->num->A) (FST z) (SND z))
          ({a:num | a < N} CROSS {b:num | b < N}) = s`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS;
                    IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\z. (h:num->num->A) (FST z) (SND z)`;
                 `{a:num | a < N} CROSS {b:num | b < N}`]
    CARD_IMAGE_EQ_INJ) THEN
  SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; CARD_CROSS; CARD_NUMSEG_LT] THEN
  ASM_REWRITE_TAC[EXP_2] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; PAIR_EQ] THEN
  MESON_TAC[]);;

(* Two elements killed by N with injective coordinates on [0,N)^2: the       *)
(* integer coordinates are unique modulo N.                                  *)

let FRC_INDEP = prove
 (`!G (x:A) y N.
        x IN group_carrier G /\ y IN group_carrier G /\ ~(N = 0) /\
        group_pow G x N = group_id G /\ group_pow G y N = group_id G /\
        (!a b c d. a < N /\ b < N /\ c < N /\ d < N /\
                   group_mul G (group_pow G x a) (group_pow G y b) =
                   group_mul G (group_pow G x c) (group_pow G y d)
                   ==> a = c /\ b = d)
        ==> !i j i' j'.
              group_mul G (group_zpow G x i) (group_zpow G y j) =
              group_mul G (group_zpow G x i') (group_zpow G y j') <=>
              (i == i') (mod &N) /\ (j == j') (mod &N)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  SUBGOAL_THEN `!u:int. &0 <= u rem &N /\ u rem &N < &N` ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC INT_REM_POS; MATCH_MP_TAC INT_LT_REM] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!u:int. num_of_int(u rem &N) < N` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. group_zpow G (x:A) u = group_pow G x (num_of_int(u rem &N)) /\
        group_zpow G (y:A) u = group_pow G y (num_of_int(u rem &N))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!(z:A) u. z IN group_carrier G /\ group_pow G z N = group_id G
                ==> group_zpow G z u = group_pow G z (num_of_int(u rem &N))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM GROUP_NPOW] THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT; GROUP_ZPOW_EQ] THEN
      MP_TAC(ISPECL [`G:A group`; `z:A`; `N:num`] GROUP_POW_EQ_ID) THEN
      ASM_REWRITE_TAC[num_divides] THEN
      MP_TAC(SPECL [`u:int`; `u:int`; `&N:int`] INT_CONG_LREM) THEN
      REWRITE_TAC[INT_CONG_REFL] THEN CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v:int. u rem &N = v rem &N <=>
              num_of_int(u rem &N) = num_of_int(v rem &N)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `int_of_num`) THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "inj") THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[GSYM INT_REM_EQ] THEN
  EQ_TAC THENL [DISCH_TAC; SIMP_TAC[]] THEN
  REMOVE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* Products and powers of linear combinations in an abelian group.           *)

let FRC_LIN_MUL = prove
 (`!G (x:A) y i j i' j'.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G (group_mul G (group_zpow G x i) (group_zpow G y j))
                        (group_mul G (group_zpow G x i') (group_zpow G y j')) =
            group_mul G (group_zpow G x (i + i')) (group_zpow G y (j + j'))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW_ADD] THEN
  MATCH_MP_TAC ABELIAN_GROUP_MUL_MUL_SWAP THEN ASM_SIMP_TAC[GROUP_ZPOW]);;

let FRC_LIN_ZPOW = prove
 (`!G (x:A) y i j m.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_zpow G (group_mul G (group_zpow G x i) (group_zpow G y j))
                       m =
            group_mul G (group_zpow G x (i * m)) (group_zpow G y (j * m))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_ZPOW; GROUP_ZPOW; GROUP_ZPOW_MUL]);;

(* In any ring: x y = 1 and x^p = x^m y^n give x^(p + n) = x^m.              *)

let FRC_RING_POW_CANCEL = prove
 (`!r (x:A) y m n p.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r x y = ring_1 r /\
        ring_pow r x p = ring_mul r (ring_pow r x m) (ring_pow r y n)
        ==> ring_pow r x (p + n) = ring_pow r x m`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_POW_ADD] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_pow r x n) (ring_pow r (y:A) n) = ring_1 r`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_ONE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow r (x:A) m IN ring_carrier r /\
    ring_pow r (x:A) n IN ring_carrier r /\
    ring_pow r (y:A) n IN ring_carrier r`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SPEC_TAC(`ring_pow r (x:A) m`,`u:A`) THEN
  SPEC_TAC(`ring_pow r (x:A) n`,`v:A`) THEN
  SPEC_TAC(`ring_pow r (y:A) n`,`w:A`) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  RING_TAC);;

(* The trace of an endomorphism fr on a free Z/N-module of rank two with     *)
(* basis x, y: if fr x = a x + c y, fr y = b x + d y, fr^2 = t fr - q with   *)
(* q prime to N and ad - bc == q, then a + d == t (mod N).                   *)

let FRC_TRACE_CORE = prove
 (`!G (x:A) y (fr:A->A) N a b c d t q.
        abelian_group G /\ group_homomorphism(G,G) fr /\
        x IN group_carrier G /\ y IN group_carrier G /\
        (!i j i' j'.
           group_mul G (group_zpow G x i) (group_zpow G y j) =
           group_mul G (group_zpow G x i') (group_zpow G y j') <=>
           (i == i') (mod N) /\ (j == j') (mod N)) /\
        fr x = group_mul G (group_zpow G x a) (group_zpow G y c) /\
        fr y = group_mul G (group_zpow G x b) (group_zpow G y d) /\
        fr(fr x) =
        group_mul G (group_zpow G (fr x) t) (group_zpow G x (--q)) /\
        fr(fr y) =
        group_mul G (group_zpow G (fr y) t) (group_zpow G y (--q)) /\
        (a * d - b * c == q) (mod N) /\ coprime(q,N)
        ==> (a + d == t) (mod N)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 (LABEL_TAC "px")
     (CONJUNCTS_THEN2 (LABEL_TAC "py") (CONJUNCTS_THEN2 (LABEL_TAC "ppx")
      (CONJUNCTS_THEN2 (LABEL_TAC "ppy") MP_TAC))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
  SUBGOAL_THEN
   `!i j k.
      group_mul G (group_mul G (group_zpow G x i) (group_zpow G y j))
                  (group_zpow G x k) =
      group_mul G (group_zpow G (x:A) (i + k)) (group_zpow G y j)`
  (LABEL_TAC "mul1") THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`; `y:A`; `i:int`; `j:int`; `k:int`;
                   `&0:int`] FRC_LIN_MUL) THEN
    ASM_SIMP_TAC[GROUP_ZPOW_0; GROUP_MUL_RID; GROUP_ZPOW; INT_ADD_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j k.
      group_mul G (group_mul G (group_zpow G x i) (group_zpow G y j))
                  (group_zpow G y k) =
      group_mul G (group_zpow G (x:A) i) (group_zpow G y (j + k))`
  (LABEL_TAC "mul2") THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`; `y:A`; `i:int`; `j:int`; `&0:int`;
                   `k:int`] FRC_LIN_MUL) THEN
    ASM_SIMP_TAC[GROUP_ZPOW_0; GROUP_MUL_LID; GROUP_ZPOW; INT_ADD_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j i' j'.
      group_mul G (group_mul G (group_zpow G x i) (group_zpow G y j))
                  (group_mul G (group_zpow G x i') (group_zpow G y j')) =
      group_mul G (group_zpow G (x:A) (i + i')) (group_zpow G y (j + j'))`
  (LABEL_TAC "mul") THENL [ASM_SIMP_TAC[FRC_LIN_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j m.
      group_zpow G (group_mul G (group_zpow G x i) (group_zpow G y j)) m =
      group_mul G (group_zpow G (x:A) (i * m)) (group_zpow G y (j * m))`
  (LABEL_TAC "zpow") THENL [ASM_SIMP_TAC[FRC_LIN_ZPOW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. (fr:A->A)(group_mul G (group_zpow G x i) (group_zpow G y j)) =
          group_mul G (group_zpow G x (a * i + b * j))
                      (group_zpow G y (c * i + d * j))`
  (LABEL_TAC "pi") THENL
   [REMOVE_THEN "ppx" (K ALL_TAC) THEN REMOVE_THEN "ppy" (K ALL_TAC) THEN
    ASM_SIMP_TAC[GROUP_ZPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_zpow G x (a * a + b * c))
                (group_zpow G y (c * a + d * c)) =
    group_mul G (group_zpow G (x:A) (a * t + --q))
                (group_zpow G y (c * t))`
  MP_TAC THENL
   [REMOVE_THEN "ppx" MP_TAC THEN
    USE_THEN "px" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[GROUP_ZPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_zpow G x (a * b + b * d))
                (group_zpow G y (c * b + d * d)) =
    group_mul G (group_zpow G (x:A) (b * t))
                (group_zpow G y (d * t + --q))`
  MP_TAC THENL
   [REMOVE_THEN "ppy" MP_TAC THEN
    USE_THEN "py" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[GROUP_ZPOW];
    ALL_TAC] THEN
  DISCH_THEN(fun cy -> DISCH_THEN(fun cx -> DISCH_THEN(fun dc ->
    DISCH_THEN(fun eq -> MP_TAC(REWRITE_RULE[eq] cx) THEN
      MP_TAC(REWRITE_RULE[eq] cy) THEN MP_TAC dc)))) THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Bases of E[n]: spanning P, Q are independent, since E[n] has n^2 points.  *)
(* ------------------------------------------------------------------------- *)

(* Exponents of an element killed by N can be reduced modulo N.              *)

let FRC_POW_MOD = prove
 (`!G (x:A) N i.
        x IN group_carrier G /\ group_pow G x N = group_id G
        ==> group_pow G x (i MOD N) = group_pow G x i`,
  (* Library/grouptheory.ml *)
  ACCEPT_TAC GROUP_POW_MOD);;

let FRC_BASIS_ABSTRACT = prove
 (`!G (P:A) Q n.
        abelian_group G /\ ~(n = 0) /\
        P IN group_carrier G /\ Q IN group_carrier G /\
        FINITE {r | r IN group_carrier G /\ group_pow G r n = group_id G} /\
        CARD {r | r IN group_carrier G /\ group_pow G r n = group_id G} =
        n EXP 2 /\
        (!r. r IN group_carrier G /\ group_pow G r n = group_id G <=>
             ?i j. r = group_mul G (group_pow G P i) (group_pow G Q j))
        ==> group_pow G P n = group_id G /\ group_pow G Q n = group_id G /\
            (!i j i' j'.
               i < n /\ j < n /\ i' < n /\ j' < n /\
               group_mul G (group_pow G P i) (group_pow G Q j) =
               group_mul G (group_pow G P i') (group_pow G Q j')
               ==> i = i' /\ j = j') /\
            (!i j i' j'.
               group_mul G (group_zpow G P i) (group_zpow G Q j) =
               group_mul G (group_zpow G P i') (group_zpow G Q j') <=>
               (i == i') (mod &n) /\ (j == j') (mod &n))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "span"))))))) THEN
  SUBGOAL_THEN
   `group_pow G (P:A) n = group_id G /\ group_pow G (Q:A) n = group_id G`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(?i j. (P:A) = group_mul G (group_pow G P i) (group_pow G Q j)) /\
      (?i j. (Q:A) = group_mul G (group_pow G P i) (group_pow G Q j))`
    MP_TAC THENL
     [CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC [`1`; `0`]; MAP_EVERY EXISTS_TAC [`0`; `1`]] THEN
      ASM_SIMP_TAC[GROUP_POW_1; GROUP_POW_0; GROUP_MUL_RID; GROUP_MUL_LID];
      USE_THEN "span" (fun th -> REWRITE_TAC[GSYM th]) THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. group_pow G (P:A) (i MOD n) = group_pow G P i /\
        group_pow G (Q:A) (i MOD n) = group_pow G Q i`
  (LABEL_TAC "mod") THENL
   [GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC FRC_POW_MOD THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. r IN {r | r IN group_carrier G /\ group_pow G r n = group_id G} <=>
        ?a b. a < n /\ b < n /\
              r = group_mul G (group_pow G (P:A) a) (group_pow G (Q:A) b)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    USE_THEN "span" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `r:A` THEN EQ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num` SUBST1_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`i MOD n`; `j MOD n`] THEN
    USE_THEN "mod" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[MOD_LT_EQ];
    ALL_TAC] THEN
  REMOVE_THEN "span" (K ALL_TAC) THEN
  MP_TAC(ISPECL
   [`\a b. group_mul G (group_pow G (P:A) a) (group_pow G (Q:A) b)`;
    `n:num`;
    `{r | r IN group_carrier G /\ group_pow G r n = group_id (G:A group)}`]
   FRC_SPAN_INJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "inj") THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FRC_INDEP THEN ASM_REWRITE_TAC[]);;

(* The same for E[n] over an algebraically closed field, in the forms used   *)
(* by EC_WEIL_ORDER (natural exponents) and FRC_TRACE_CORE (integers).       *)

let FRC_EC_BASIS = prove
 (`!k b1 b2 b3 b4 b6:B n P Q.
        algebraically_closed_field k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\
        ~(ring_char k divides n) /\
        ec_curve(k,b1,b2,b3,b4,b6) P /\ ec_curve(k,b1,b2,b3,b4,b6) Q /\
        (!r. r IN ec_tors(k,b1,b2,b3,b4,b6) n <=>
             ?i j. r = group_mul (ec_group(k,b1,b2,b3,b4,b6))
                         (group_pow (ec_group(k,b1,b2,b3,b4,b6)) P i)
                         (group_pow (ec_group(k,b1,b2,b3,b4,b6)) Q j))
        ==> ~(n = 0) /\
            group_pow (ec_group(k,b1,b2,b3,b4,b6)) P n = NONE /\
            group_pow (ec_group(k,b1,b2,b3,b4,b6)) Q n = NONE /\
            (!i j i' j'.
               i < n /\ j < n /\ i' < n /\ j' < n /\
               ec_add(k,b1,b2,b3,b4,b6)
                 (group_pow (ec_group(k,b1,b2,b3,b4,b6)) P i)
                 (group_pow (ec_group(k,b1,b2,b3,b4,b6)) Q j) =
               ec_add(k,b1,b2,b3,b4,b6)
                 (group_pow (ec_group(k,b1,b2,b3,b4,b6)) P i')
                 (group_pow (ec_group(k,b1,b2,b3,b4,b6)) Q j')
               ==> i = i' /\ j = j') /\
            (!i j i' j'.
               group_mul (ec_group(k,b1,b2,b3,b4,b6))
                 (group_zpow (ec_group(k,b1,b2,b3,b4,b6)) P i)
                 (group_zpow (ec_group(k,b1,b2,b3,b4,b6)) Q j) =
               group_mul (ec_group(k,b1,b2,b3,b4,b6))
                 (group_zpow (ec_group(k,b1,b2,b3,b4,b6)) P i')
                 (group_zpow (ec_group(k,b1,b2,b3,b4,b6)) Q j') <=>
               (i == i') (mod &n) /\ (j == j') (mod &n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[DIVIDES_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `n:num`]
    EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2
   (LABEL_TAC "id") (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
    (LABEL_TAC "mul") ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`ec_group(k:B ring,b1,b2,b3,b4,b6)`; `P:(B#B)option`;
                 `Q:(B#B)option`; `n:num`] FRC_BASIS_ABSTRACT) THEN
  REMOVE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
  REMOVE_THEN "id" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MP th)) THEN
  REMOVE_THEN "mul" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The determinant through the Weil pairing.                                 *)
(* ------------------------------------------------------------------------- *)

(* e(aP + cQ, bP + dQ) = e(P,Q)^(da) e(Q,P)^(bc).                            *)

let FRC_WEIL_BILIN = prove
 (`!k b1 b2 b3 b4 b6:B n P Q a b c d.
        algebraically_closed_field k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\
        ec_curve(k,b1,b2,b3,b4,b6) P /\ ec_curve(k,b1,b2,b3,b4,b6) Q /\
        group_pow (ec_group(k,b1,b2,b3,b4,b6)) P n = NONE /\
        group_pow (ec_group(k,b1,b2,b3,b4,b6)) Q n = NONE
        ==> ec_weil(k,b1,b2,b3,b4,b6) n
              (ec_add(k,b1,b2,b3,b4,b6)
                 (group_pow (ec_group(k,b1,b2,b3,b4,b6)) P a)
                 (group_pow (ec_group(k,b1,b2,b3,b4,b6)) Q c))
              (ec_add(k,b1,b2,b3,b4,b6)
                 (group_pow (ec_group(k,b1,b2,b3,b4,b6)) P b)
                 (group_pow (ec_group(k,b1,b2,b3,b4,b6)) Q d)) =
            ring_mul k
              (ring_pow k (ec_weil(k,b1,b2,b3,b4,b6) n P Q) (d * a))
              (ring_pow k (ec_weil(k,b1,b2,b3,b4,b6) n Q P) (b * c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `!m. ec_curve(k,b1,b2,b3,b4,b6)
          (group_pow (ec_group(k:B ring,b1,b2,b3,b4,b6)) P m) /\
        group_pow (ec_group(k,b1,b2,b3,b4,b6))
          (group_pow (ec_group(k,b1,b2,b3,b4,b6)) P m) n = NONE /\
        ec_curve(k,b1,b2,b3,b4,b6)
          (group_pow (ec_group(k,b1,b2,b3,b4,b6)) Q m) /\
        group_pow (ec_group(k,b1,b2,b3,b4,b6))
          (group_pow (ec_group(k,b1,b2,b3,b4,b6)) Q m) n = NONE`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[EC_TORSION_POW; EC_CURVE_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[EC_WEIL_LMUL; EC_TORSION_ADD; EC_CURVE_ADD] THEN
  ASM_SIMP_TAC[EC_WEIL_RMUL] THEN ASM_SIMP_TAC[EC_WEIL_POW] THEN
  ASM_SIMP_TAC[EC_WEIL_REFL; RING_POW_ONE; RING_POW_POW; EC_WEIL;
               RING_MUL_LID; RING_MUL_RID; RING_POW]);;

(* If e(aP + cQ, bP + dQ) = e(P,Q)^q for a basis P, Q of E[n], then          *)
(* q + bc == da (mod n).                                                     *)

let FRC_WEIL_DET = prove
 (`!k b1 b2 b3 b4 b6:B n P Q q a b c d.
        algebraically_closed_field k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\ ~(n = 0) /\
        ec_curve(k,b1,b2,b3,b4,b6) P /\ ec_curve(k,b1,b2,b3,b4,b6) Q /\
        group_pow (ec_group(k,b1,b2,b3,b4,b6)) P n = NONE /\
        group_pow (ec_group(k,b1,b2,b3,b4,b6)) Q n = NONE /\
        (!i j i' j'.
           i < n /\ j < n /\ i' < n /\ j' < n /\
           ec_add(k,b1,b2,b3,b4,b6)
             (group_pow (ec_group(k,b1,b2,b3,b4,b6)) P i)
             (group_pow (ec_group(k,b1,b2,b3,b4,b6)) Q j) =
           ec_add(k,b1,b2,b3,b4,b6)
             (group_pow (ec_group(k,b1,b2,b3,b4,b6)) P i')
             (group_pow (ec_group(k,b1,b2,b3,b4,b6)) Q j')
           ==> i = i' /\ j = j') /\
        ec_weil(k,b1,b2,b3,b4,b6) n
          (ec_add(k,b1,b2,b3,b4,b6)
             (group_pow (ec_group(k,b1,b2,b3,b4,b6)) P a)
             (group_pow (ec_group(k,b1,b2,b3,b4,b6)) Q c))
          (ec_add(k,b1,b2,b3,b4,b6)
             (group_pow (ec_group(k,b1,b2,b3,b4,b6)) P b)
             (group_pow (ec_group(k,b1,b2,b3,b4,b6)) Q d)) =
        ring_pow k (ec_weil(k,b1,b2,b3,b4,b6) n P Q) q
        ==> (q + b * c == d * a) (mod n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "inj") ASSUME_TAC))))))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
                 `n:num`; `P:(B#B)option`; `Q:(B#B)option`]
    EC_WEIL_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REMOVE_THEN "inj" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`k:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
                 `n:num`; `P:(B#B)option`; `Q:(B#B)option`] EC_WEIL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
                 `n:num`; `Q:(B#B)option`; `P:(B#B)option`] EC_WEIL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
                 `n:num`; `P:(B#B)option`; `Q:(B#B)option`]
    EC_WEIL_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
                 `n:num`; `P:(B#B)option`; `Q:(B#B)option`;
                 `a:num`; `b:num`; `c:num`; `d:num`] FRC_WEIL_BILIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `ec_weil(k:B ring,b1,b2,b3,b4,b6) n P Q`;
                 `ec_weil(k:B ring,b1,b2,b3,b4,b6) n Q P`;
                 `d * a:num`; `b * c:num`; `q:num`] FRC_RING_POW_CANCEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `ec_weil(k:B ring,b1,b2,b3,b4,b6) n P Q`;
                 `q + b * c:num`; `d * a:num`] RING_POW_EQ) THEN
  ASM_SIMP_TAC[FIELD_REGULAR]);;

(* ------------------------------------------------------------------------- *)
(* The matrix of Frobenius on a basis of E[n].                               *)
(* ------------------------------------------------------------------------- *)

let EC_FROB_TORSION_MATRIX = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 n P Q.
        field f /\ FINITE(ring_carrier f) /\
        algebraically_closed_field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ring_char f divides n) /\
        ec_curve(k,h a1,h a2,h a3,h a4,h a6) P /\
        ec_curve(k,h a1,h a2,h a3,h a4,h a6) Q /\
        (!r. r IN ec_tors(k,h a1,h a2,h a3,h a4,h a6) n <=>
             ?i j. r = group_mul (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                         (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                                    P i)
                         (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                                    Q j))
        ==> (?a b c d.
               ec_qfrob k (CARD(ring_carrier f)) P =
               group_mul (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                 (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) P a)
                 (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) Q c) /\
               ec_qfrob k (CARD(ring_carrier f)) Q =
               group_mul (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                 (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) P b)
                 (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) Q d)) /\
            (!a b c d.
               ec_qfrob k (CARD(ring_carrier f)) P =
               group_mul (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                 (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) P a)
                 (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) Q c) /\
               ec_qfrob k (CARD(ring_carrier f)) Q =
               group_mul (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                 (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) P b)
                 (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) Q d)
               ==> (&a * &d - &b * &c == &(CARD(ring_carrier f)):int)
                   (mod &n) /\
                   (&a + &d == ec_trace(f,a1,a2,a3,a4,a6)) (mod &n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "span" o check (is_forall o concl)) THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_QFROB_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `prime(ring_char(f:A ring))` ASSUME_TAC THENL
   [UNDISCH_TAC `prime(ring_char(k:B ring))` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(ring_char(k:B ring) divides n)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM) THEN
  REWRITE_TAC[group_endomorphism] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `abelian_group(ec_group(k,(h:A->B) a1,h a2,h a3,h a4,h a6)) /\
    P IN group_carrier(ec_group(k,(h:A->B) a1,h a2,h a3,h a4,h a6)) /\
    Q IN group_carrier(ec_group(k,(h:A->B) a1,h a2,h a3,h a4,h a6))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`] VME_EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[IN] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `n:num`; `P:(B#B)option`;
                 `Q:(B#B)option`] FRC_EC_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inj")
    (LABEL_TAC "indep"))))) THEN
  CONJ_TAC THENL
   [REMOVE_THEN "inj" (K ALL_TAC) THEN
    SUBGOAL_THEN
     `ec_qfrob k (CARD(ring_carrier(f:A ring))) P IN
      ec_tors(k,(h:A->B) a1,h a2,h a3,h a4,h a6) n /\
      ec_qfrob k (CARD(ring_carrier(f:A ring))) Q IN
      ec_tors(k,(h:A->B) a1,h a2,h a3,h a4,h a6) n`
    MP_TAC THENL
     [ALL_TAC;
      USE_THEN "span" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[]] THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier(ec_group(k,(h:A->B) a1,h a2,h a3,h a4,h a6))
          ==> ec_qfrob k (CARD(ring_carrier(f:A ring))) x IN
              group_carrier(ec_group(k,h a1,h a2,h a3,h a4,h a6))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_curve(k,(h:A->B) a1,h a2,h a3,h a4,h a6)
        (ec_qfrob k (CARD(ring_carrier(f:A ring))) P) /\
      ec_curve(k,(h:A->B) a1,h a2,h a3,h a4,h a6)
        (ec_qfrob k (CARD(ring_carrier(f:A ring))) Q)`
    (fun th -> REWRITE_TAC[th]) THENL
     [SUBGOAL_THEN
       `ec_qfrob k (CARD(ring_carrier(f:A ring))) P IN
        group_carrier(ec_group(k,(h:A->B) a1,h a2,h a3,h a4,h a6)) /\
        ec_qfrob k (CARD(ring_carrier(f:A ring))) Q IN
        group_carrier(ec_group(k,(h:A->B) a1,h a2,h a3,h a4,h a6))`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`;
                     `(h:A->B) a3`; `(h:A->B) a4`; `(h:A->B) a6`]
        VME_EC_GROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      REWRITE_TAC[IN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_qfrob k (CARD(ring_carrier(f:A ring))) NONE = NONE:(B#B)option`
    ASSUME_TAC THENL [REWRITE_TAC[ec_qfrob; ec_map]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `c:num`; `d:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fp") (LABEL_TAC "fq")) THEN
  SUBGOAL_THEN
   `(&a * &d - &b * &c == &(CARD(ring_carrier(f:A ring))):int) (mod &n)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `n:num`; `P:(B#B)option`;
                   `Q:(B#B)option`; `CARD(ring_carrier(f:A ring))`;
                   `a:num`; `b:num`; `c:num`; `d:num`] FRC_WEIL_DET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`;
                     `(h:A->B) a3`; `(h:A->B) a4`; `(h:A->B) a6`;
                     `CARD(ring_carrier(f:A ring))`; `n:num`;
                     `P:(B#B)option`; `Q:(B#B)option`] EC_WEIL_QFROB) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`;
                     `(h:A->B) a3`; `(h:A->B) a4`; `(h:A->B) a6`]
        VME_EC_GROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
      REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_ADD;
                  GSYM INT_OF_NUM_MUL] THEN
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  REMOVE_THEN "inj" (K ALL_TAC) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`ec_group(k:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
    `P:(B#B)option`; `Q:(B#B)option`;
    `ec_qfrob (k:B ring) (CARD(ring_carrier(f:A ring)))`;
    `&n:int`; `&a:int`; `&b:int`; `&c:int`; `&d:int`;
    `ec_trace(f:A ring,a1,a2,a3,a4,a6)`;
    `&(CARD(ring_carrier(f:A ring))):int`] FRC_TRACE_CORE) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "indep" ACCEPT_TAC;
    REWRITE_TAC[GROUP_NPOW] THEN USE_THEN "fp" ACCEPT_TAC;
    REWRITE_TAC[GROUP_NPOW] THEN USE_THEN "fq" ACCEPT_TAC;
    MATCH_MP_TAC EC_QFROB_CHAR_EQ THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EC_QFROB_CHAR_EQ THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC o
      check (is_exists o concl)) THEN
    ASM_REWRITE_TAC[GSYM num_coprime; COPRIME_LEXP] THEN DISJ1_TAC THEN
    MP_TAC(SPECL [`ring_char(f:A ring)`; `n:num`] PRIME_COPRIME_EQ) THEN
    ASM_REWRITE_TAC[]]);;

let EC_FROB_TORSION_COUNT = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 n P Q a b c d.
        field f /\ FINITE(ring_carrier f) /\
        algebraically_closed_field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ring_char f divides n) /\
        ec_curve(k,h a1,h a2,h a3,h a4,h a6) P /\
        ec_curve(k,h a1,h a2,h a3,h a4,h a6) Q /\
        (!r. r IN ec_tors(k,h a1,h a2,h a3,h a4,h a6) n <=>
             ?i j. r = group_mul (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                         (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                                    P i)
                         (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                                    Q j)) /\
        ec_qfrob k (CARD(ring_carrier f)) P =
        group_mul (ec_group(k,h a1,h a2,h a3,h a4,h a6))
          (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) P a)
          (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) Q c) /\
        ec_qfrob k (CARD(ring_carrier f)) Q =
        group_mul (ec_group(k,h a1,h a2,h a3,h a4,h a6))
          (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) P b)
          (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) Q d)
        ==> (&(CARD(ec_curve(f,a1,a2,a3,a4,a6))):int ==
             (&1 - &a) * (&1 - &d) - &b * &c) (mod &n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `n:num`; `P:(B#B)option`; `Q:(B#B)option`]
    EC_FROB_TORSION_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:num`; `b:num`; `c:num`; `d:num`] o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[ec_trace] THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Compatible matrices on the Tate module T_l.                               *)
(* ------------------------------------------------------------------------- *)

let EC_FROB_TATE = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 l P Q.
        field f /\ FINITE(ring_carrier f) /\
        algebraically_closed_field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        prime l /\ ~(ring_char f = l) /\
        (!m. ec_curve(k,h a1,h a2,h a3,h a4,h a6) (P m) /\
             ec_curve(k,h a1,h a2,h a3,h a4,h a6) (Q m)) /\
        (!m. group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) (P(SUC m)) l =
             P m /\
             group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) (Q(SUC m)) l =
             Q m) /\
        (!m r. r IN ec_tors(k,h a1,h a2,h a3,h a4,h a6) (l EXP m) <=>
               ?i j. i < l EXP m /\ j < l EXP m /\
                     r = group_mul (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                           (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                                      (P m) i)
                           (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                                      (Q m) j))
        ==> ?a b c d.
              (!m. ec_qfrob k (CARD(ring_carrier f)) (P m) =
                   group_mul (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                     (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                                (P m) (a m))
                     (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                                (Q m) (c m)) /\
                   ec_qfrob k (CARD(ring_carrier f)) (Q m) =
                   group_mul (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                     (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                                (P m) (b m))
                     (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                                (Q m) (d m))) /\
              (!m. (a(SUC m) == a m) (mod (l EXP m)) /\
                   (b(SUC m) == b m) (mod (l EXP m)) /\
                   (c(SUC m) == c m) (mod (l EXP m)) /\
                   (d(SUC m) == d m) (mod (l EXP m))) /\
              (!m. (&(a m) * &(d m) - &(b m) * &(c m) ==
                    &(CARD(ring_carrier f)):int) (mod &(l EXP m)) /\
                   (&(a m) + &(d m) == ec_trace(f,a1,a2,a3,a4,a6))
                   (mod &(l EXP m)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "curves") (CONJUNCTS_THEN2
         (LABEL_TAC "chain") (LABEL_TAC "bspan"))))))))))))))) THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_QFROB_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `prime(ring_char(f:A ring))` ASSUME_TAC THENL
   [UNDISCH_TAC `prime(ring_char(k:B ring))` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM) THEN
  REWRITE_TAC[group_endomorphism] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_IMP_NZ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!m. ~(ring_char(f:A ring) divides l EXP m)` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_char(f:A ring) divides l` MP_TAC THENL
     [MATCH_MP_TAC PRIME_DIVEXP THEN EXISTS_TAC `m:num` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`ring_char(f:A ring)`; `l:num`] DIVIDES_PRIME_PRIME) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC TAUT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abelian_group(ec_group(k,(h:A->B) a1,h a2,h a3,h a4,h a6)) /\
    (!m. (P:num->(B#B)option) m IN
         group_carrier(ec_group(k,h a1,h a2,h a3,h a4,h a6)) /\
         (Q:num->(B#B)option) m IN
         group_carrier(ec_group(k,h a1,h a2,h a3,h a4,h a6)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`;
                   `(h:A->B) a3`; `(h:A->B) a4`; `(h:A->B) a6`]
      VME_EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. group_pow (ec_group(k,(h:A->B) a1,h a2,h a3,h a4,h a6))
          (P(SUC m)) (l EXP SUC m) = NONE /\
        group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
          (Q(SUC m)) (l EXP SUC m) = NONE`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `1 < l EXP SUC m` ASSUME_TAC THENL
     [MP_TAC(SPECL [`l:num`; `0`; `SUC m`] LT_EXP) THEN
      REWRITE_TAC[CONJUNCT1 EXP; LT_0; NOT_SUC] THEN
      ASM_SIMP_TAC[PRIME_GE_2];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(P:num->(B#B)option) (SUC m) IN
      ec_tors(k,(h:A->B) a1,h a2,h a3,h a4,h a6) (l EXP SUC m) /\
      (Q:num->(B#B)option) (SUC m) IN
      ec_tors(k,(h:A->B) a1,h a2,h a3,h a4,h a6) (l EXP SUC m)`
    MP_TAC THENL
     [USE_THEN "bspan" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC [`1`; `0`]; MAP_EVERY EXISTS_TAC [`0`; `1`]] THEN
      ASM_SIMP_TAC[GROUP_POW_1; GROUP_POW_0; GROUP_MUL_RID; GROUP_MUL_LID;
                   ARITH_RULE `1 < n ==> 0 < n`];
      REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. group_pow (ec_group(k,(h:A->B) a1,h a2,h a3,h a4,h a6))
          (P m) (l EXP m) = NONE /\
        group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
          (Q m) (l EXP m) = NONE`
  ASSUME_TAC THENL
   [GEN_TAC THEN REMOVE_THEN "chain" (MP_TAC o SPEC `m:num`) THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_MUL; GSYM(CONJUNCT2 EXP)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m r. r IN ec_tors(k,(h:A->B) a1,h a2,h a3,h a4,h a6) (l EXP m) <=>
          ?i j. r = group_mul (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                      (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                                 (P m) i)
                      (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                                 (Q m) j)`
  (LABEL_TAC "uspan") THENL
   [REPEAT GEN_TAC THEN REMOVE_THEN "bspan" (fun th -> REWRITE_TAC[th]) THEN
    EQ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num` SUBST1_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`i MOD l EXP m`; `j MOD l EXP m`] THEN
    ASM_REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0] THEN
    MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`;
                   `(h:A->B) a3`; `(h:A->B) a4`; `(h:A->B) a6`]
      VME_EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[FRC_POW_MOD];
    ALL_TAC] THEN
  REMOVE_THEN "bspan" (K ALL_TAC) THEN
  MP_TAC(GEN `m:num` (ISPECL
   [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
    `a6:A`; `l EXP m`; `(P:num->(B#B)option) m`; `(Q:num->(B#B)option) m`]
   EC_FROB_TORSION_MATRIX)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mat") THEN
  SUBGOAL_THEN
   `!m i j i' j'.
      group_mul (ec_group(k,(h:A->B) a1,h a2,h a3,h a4,h a6))
        (group_zpow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) (P m) i)
        (group_zpow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) (Q m) j) =
      group_mul (ec_group(k,h a1,h a2,h a3,h a4,h a6))
        (group_zpow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) (P m) i')
        (group_zpow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) (Q m) j') <=>
      (i == i') (mod &(l EXP m)) /\ (j == j') (mod &(l EXP m))`
  (LABEL_TAC "indep") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `l EXP m`;
                   `(P:num->(B#B)option) m`; `(Q:num->(B#B)option) m`]
      FRC_EC_BASIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o last o CONJUNCTS);
    ALL_TAC] THEN
  USE_THEN "mat" (MP_TAC o REWRITE_RULE[SKOLEM_THM] o GEN `m:num` o
                  CONJUNCT1 o SPEC `m:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->num` (X_CHOOSE_THEN `b:num->num`
   (X_CHOOSE_THEN `c:num->num` (X_CHOOSE_THEN `d:num->num`
    (LABEL_TAC "abcd"))))) THEN
  MAP_EVERY EXISTS_TAC [`a:num->num`; `b:num->num`; `c:num->num`;
                        `d:num->num`] THEN
  CONJ_TAC THENL [USE_THEN "abcd" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `m:num` THEN
    SUBGOAL_THEN
     `group_mul (ec_group(k,(h:A->B) a1,h a2,h a3,h a4,h a6))
        (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) (P m) (a m))
        (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) (Q m) (c m)) =
      group_mul (ec_group(k,h a1,h a2,h a3,h a4,h a6))
        (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) (P m) (a(SUC m)))
        (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) (Q m) (c(SUC m))) /\
      group_mul (ec_group(k,h a1,h a2,h a3,h a4,h a6))
        (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) (P m) (b m))
        (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) (Q m) (d m)) =
      group_mul (ec_group(k,h a1,h a2,h a3,h a4,h a6))
        (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) (P m) (b(SUC m)))
        (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) (Q m) (d(SUC m)))`
    MP_TAC THENL
     [USE_THEN "abcd" (fun th -> REWRITE_TAC[GSYM th]) THEN
      REMOVE_THEN "chain" (MP_TAC o SPEC `m:num`) THEN
      DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th;
        ABELIAN_GROUP_MUL_POW; GROUP_POW; GSYM GROUP_POW_MUL]) THEN
      REWRITE_TAC[MULT_SYM];
      REWRITE_TAC[GSYM GROUP_NPOW] THEN
      USE_THEN "indep" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[GSYM num_congruent] THEN MESON_TAC[CONG_SYM]];
    X_GEN_TAC `m:num` THEN
    USE_THEN "mat" (MP_TAC o SPECL [`(a:num->num) m`; `(b:num->num) m`;
      `(c:num->num) m`; `(d:num->num) m`] o CONJUNCT2 o SPEC `m:num`) THEN
    USE_THEN "abcd" (fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* Schoof's criterion.                                                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The group theory behind Schoof's criterion: for an automorphism fr of G   *)
(* with fr^2 = a fr - q on the n-torsion s, which has an element of order n, *)
(* fr^2 = t fr - q on s exactly when t == a (mod n).                         *)
(* ------------------------------------------------------------------------- *)

let FRD_CRITERION_CORE = prove
 (`!G (fr:A->A) s n a q t x.
        group_automorphism G fr /\
        (!p. p IN s <=>
             p IN group_carrier G /\ group_pow G p n = group_id G) /\
        x IN s /\ group_element_order G x = n /\
        (!p. p IN s
             ==> fr(fr p) = group_mul G (group_zpow G (fr p) a)
                                       (group_zpow G p (--(&q))))
        ==> ((!p. p IN s
                  ==> fr(fr p) = group_mul G (group_zpow G (fr p) t)
                                            (group_zpow G p (--(&q))))
             <=> (t == a) (mod &n))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(fun th ->
    MP_TAC(CONJUNCT2 th) THEN REWRITE_TAC[CONJUNCT1 th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "a"))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
    GEN_REWRITE_RULE I [group_automorphism]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
  SUBGOAL_THEN `!z:A. z IN group_carrier G ==> fr z IN group_carrier G`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM])
    THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A. z IN group_carrier G ==> (fr z = group_id G <=> z = group_id G)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o last o CONJUNCTS o
        GEN_REWRITE_RULE I [GROUP_ISOMORPHISM_ALT] o
        GEN_REWRITE_RULE I [group_automorphism]) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A. z IN group_carrier G /\ group_pow G z n = group_id G
          ==> group_pow G (fr z) n = group_id G`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `(fr:A->A)(group_pow G z n)` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(LABEL_TAC "t") THEN
    SUBGOAL_THEN `?y:A. y IN group_carrier G /\ (fr:A->A) y = x`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
        GEN_REWRITE_RULE I [group_automorphism]) THEN
      UNDISCH_TAC `(x:A) IN group_carrier G` THEN SET_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
      check (fun th -> rhs(concl th) = `x:A`)) THEN
    SUBGOAL_THEN `group_pow G (y:A) n = group_id G` ASSUME_TAC THENL
     [SUBGOAL_THEN `(fr:A->A)(group_pow G y n) = group_id G` MP_TAC THENL
       [TRANS_TAC EQ_TRANS `group_pow G ((fr:A->A) y) n` THEN CONJ_TAC THENL
         [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
          ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[]];
        ASM_SIMP_TAC[GROUP_POW]];
      ALL_TAC] THEN
    REMOVE_THEN "t" (MP_TAC o SPEC `y:A`) THEN
    REMOVE_THEN "a" (MP_TAC o SPEC `y:A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_RCANCEL; GROUP_ZPOW; GROUP_ZPOW_EQ] THEN
    MESON_TAC[INT_CONG_SYM];
    DISCH_TAC THEN X_GEN_TAC `p:A` THEN STRIP_TAC THEN
    REMOVE_THEN "a" (MP_TAC o SPEC `p:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `(fr:A->A) p IN group_carrier G /\ group_pow G (fr p) n = group_id G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_EQ] THEN
    MP_TAC(ISPECL [`G:A group`; `(fr:A->A) p`; `n:num`] GROUP_POW_EQ_ID) THEN
    ASM_REWRITE_TAC[num_divides] THEN
    UNDISCH_TAC `(t:int == a) (mod &n)` THEN
    MATCH_ACCEPT_TAC(INTEGER_RULE
     `!a t m n:int. (t == a) (mod n) ==> m divides n ==> (a == t) (mod m)`)]);;

(* ------------------------------------------------------------------------- *)
(* E[n] has a point of order n (n prime to the characteristic).              *)
(* ------------------------------------------------------------------------- *)

let FRD_TORSION_ORDER = prove
 (`!f a1 a2 a3 a4 a6:A n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(ring_char f divides n)
        ==> ?p. p IN ec_tors(f,a1,a2,a3,a4,a6) n /\
                group_element_order (ec_group(f,a1,a2,a3,a4,a6)) p = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_0]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_TORSION_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(A#A)option` (X_CHOOSE_THEN `r:(A#A)option`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "ind") (K ALL_TAC)))))))) THEN
  EXISTS_TAC `p:(A#A)option` THEN
  ASM_REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `(p:(A#A)option) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  ABBREV_TAC
   `d = group_element_order (ec_group(f,a1,a2,a3,a4,a6)) (p:(A#A)option)` THEN
  SUBGOAL_THEN `(d:num) divides n` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `p:(A#A)option`;
                   `n:num`] GROUP_POW_EQ_ID) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (ec_group(f,a1,a2,a3,a4,a6)) (p:(A#A)option) d = NONE`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `p:(A#A)option`;
                   `d:num`] GROUP_POW_EQ_ID) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(d:num = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`d:num`; `n:num`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LE_LT] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "ind" (MP_TAC o SPECL [`d:num`; `0`; `0`; `0`]) THEN
  ASM_REWRITE_TAC[GROUP_POW_0] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Two integers of square at most 4q, congruent modulo n with n^2 > 16q, are *)
(* equal.                                                                    *)
(* ------------------------------------------------------------------------- *)

let FRD_TRACE_UNIQUE = prove
 (`!n q a b:int.
        (b == a) (mod &n) /\ a pow 2 <= &4 * &q /\ b pow 2 <= &4 * &q /\
        16 * q < n EXP 2
        ==> b = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(b - a:int) pow 2 < &n pow 2` ASSUME_TAC THENL
   [UNDISCH_TAC `16 * q < n EXP 2` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_MUL;
                GSYM INT_OF_NUM_POW] THEN
    MP_TAC(SPEC `b + a:int` INT_LE_POW_2) THEN
    UNDISCH_TAC `a pow 2 <= &4 * &q:int` THEN
    UNDISCH_TAC `b pow 2 <= &4 * &q:int` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&n divides (b - a:int)` MP_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!a b n:int. (b == a) (mod n) ==> n divides (b - a)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
  REWRITE_TAC[INT_LE_SQUARE_ABS] THEN
  UNDISCH_TAC `(b - a:int) pow 2 < &n pow 2` THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A product of distinct primes dividing d divides d.                        *)
(* ------------------------------------------------------------------------- *)

let FRD_NPRODUCT_DIVIDES = prove
 (`!s d:int.
        FINITE s /\ (!l. l IN s ==> prime l /\ &l divides d)
        ==> &(nproduct s (\l. l)) divides d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:num->bool`,`s:num->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[NPRODUCT_CLAUSES; INT_DIVIDES_1; FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `s:num->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (fun th -> ASSUME_TAC th THEN MP_TAC(MP ih th)))) THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!a b d:int. coprime(a,b) /\ a divides d /\ b divides d
                ==> (a * b) divides d`) THEN
  ASM_REWRITE_TAC[GSYM num_coprime] THEN
  MATCH_MP_TAC COPRIME_NPRODUCT THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Hasse bound for the trace a = q + 1 - #E(F_q): a^2 <= 4q.             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Schoof's criterion: a mod n is the unique t mod n with                    *)
(* pi^2 - t pi + q = 0 on E[n].                                              *)
(* ------------------------------------------------------------------------- *)

let EC_SCHOOF_CRITERION = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 n t.
        field f /\ FINITE(ring_carrier f) /\
        algebraically_closed_field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ring_char f divides n)
        ==> ((!p. p IN ec_tors(k,h a1,h a2,h a3,h a4,h a6) n
                  ==> ec_qfrob k (CARD(ring_carrier f))
                        (ec_qfrob k (CARD(ring_carrier f)) p) =
                      group_mul (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                        (group_zpow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                           (ec_qfrob k (CARD(ring_carrier f)) p) t)
                        (group_zpow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) p
                           (--(&(CARD(ring_carrier f))))))
             <=> (t == ec_trace(f,a1,a2,a3,a4,a6)) (mod &n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_QFROB_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `n:num`] FRD_TORSION_ORDER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(B#B)option` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC FRD_CRITERION_CORE THEN EXISTS_TAC `x:(B#B)option` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`] EC_GROUP_CURVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN REWRITE_TAC[IN];
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EC_QFROB_CHAR_EQ THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* With the Hasse bound, one modulus n with n^2 > 16q determines #E(F_q).    *)
(* ------------------------------------------------------------------------- *)

let EC_SCHOOF_COUNT = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 n t.
        field f /\ FINITE(ring_carrier f) /\
        algebraically_closed_field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ring_char f divides n) /\
        16 * CARD(ring_carrier f) < n EXP 2 /\
        (t:int) pow 2 <= &4 * &(CARD(ring_carrier f)) /\
        (!p. p IN ec_tors(k,h a1,h a2,h a3,h a4,h a6) n
             ==> ec_qfrob k (CARD(ring_carrier f))
                   (ec_qfrob k (CARD(ring_carrier f)) p) =
                 group_mul (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                   (group_zpow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                      (ec_qfrob k (CARD(ring_carrier f)) p) t)
                   (group_zpow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) p
                      (--(&(CARD(ring_carrier f))))))
        ==> &(CARD(ec_curve(f,a1,a2,a3,a4,a6))) =
            &(CARD(ring_carrier f)) + &1 - t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `n:num`; `t:int`] EC_SCHOOF_CRITERION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_TRACE_HASSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `CARD(ring_carrier(f:A ring))`;
                `ec_trace(f:A ring,a1,a2,a3,a4,a6)`; `t:int`]
    FRD_TRACE_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ec_trace] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Residues modulo distinct primes with product exceeding 4 sqrt(q) give     *)
(* the trace, hence #E(F_q).                                                 *)
(* ------------------------------------------------------------------------- *)

let EC_SCHOOF = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 s t.
        field f /\ FINITE(ring_carrier f) /\
        algebraically_closed_field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        FINITE s /\ (!l. l IN s ==> prime l /\ ~(l = ring_char f)) /\
        16 * CARD(ring_carrier f) < nproduct s (\l. l) EXP 2 /\
        (!l p. l IN s /\ p IN ec_tors(k,h a1,h a2,h a3,h a4,h a6) l
               ==> ec_qfrob k (CARD(ring_carrier f))
                     (ec_qfrob k (CARD(ring_carrier f)) p) =
                   group_mul (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                     (group_zpow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                        (ec_qfrob k (CARD(ring_carrier f)) p) (t l))
                     (group_zpow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) p
                        (--(&(CARD(ring_carrier f))))))
        ==> !b. (b pow 2 <= &4 * &(CARD(ring_carrier f)) /\
                 !l. l IN s ==> (b == t l) (mod &l)) <=>
                b = ec_trace(f,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime(ring_char(f:A ring))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`] EC_QFROB_FINITE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. l IN s
        ==> ((t:num->int) l == ec_trace(f:A ring,a1,a2,a3,a4,a6)) (mod &l)`
  (LABEL_TAC "cong") THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `l:num`; `(t:num->int) l`]
      EC_SCHOOF_CRITERION) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    X_GEN_TAC `p:(B#B)option` THEN DISCH_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_TRACE_HASSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `b:int` THEN EQ_TAC THENL
   [STRIP_TAC THEN MATCH_MP_TAC FRD_TRACE_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`nproduct s (\l:num. l)`; `CARD(ring_carrier(f:A ring))`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!a b n:int. n divides (b - a) ==> (b == a) (mod n)`) THEN
    MATCH_MP_TAC FRD_NPRODUCT_DIVIDES THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!a b c n:int. (b == c) (mod n) /\ (c == a) (mod n)
                    ==> n divides (b - a)`) THEN
    EXISTS_TAC `(t:num->int) l` THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[INT_CONG_SYM] THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Velu isogenies preserve supersingularity.                                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* An abstract lemma: p-torsion survives a homomorphism with finite kernel   *)
(* out of a group in which [p] is surjective.                                *)
(* ------------------------------------------------------------------------- *)

let FRE_POW_LIFT = prove
 (`!G (x:A) p.
        x IN group_carrier G /\
        (!y. y IN group_carrier G
             ==> ?z. z IN group_carrier G /\ group_pow G z p = y)
        ==> !k. ?r. r IN group_carrier G /\ group_pow G r (p EXP k) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [EXISTS_TAC `x:A` THEN ASM_SIMP_TAC[EXP; GROUP_POW_1];
    FIRST_X_ASSUM(X_CHOOSE_THEN `r:A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `r:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `z:A` THEN ASM_SIMP_TAC[EXP; GROUP_POW_MUL]]);;

let FRE_ORDER_PRIMEPOW = prove
 (`!G (r:A) p k.
        r IN group_carrier G /\ prime p /\
        group_pow G r (p EXP (k + 1)) = group_id G /\
        ~(group_pow G r (p EXP k) = group_id G)
        ==> group_element_order G r = p EXP (k + 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `r:A`; `p EXP (k + 1)`] GROUP_POW_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP DIVIDES_PRIMEPOW th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `i = k + 1` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `~(group_pow G (r:A) (p EXP k) = group_id G)` THEN
  ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  MATCH_MP_TAC DIVIDES_EXP_LE_IMP THEN
  UNDISCH_TAC `i <= k + 1` THEN UNDISCH_TAC `~(i = k + 1)` THEN ARITH_TAC);;

let FRE_HOM_PTORSION = prove
 (`!G1 G2 (al:A->B) p x.
        group_homomorphism(G1,G2) al /\ prime p /\
        FINITE(group_kernel(G1,G2) al) /\
        (!y. y IN group_carrier G1
             ==> ?z. z IN group_carrier G1 /\ group_pow G1 z p = y) /\
        x IN group_carrier G1 /\ ~(x = group_id G1) /\
        group_pow G1 x p = group_id G1
        ==> ?w. w IN group_carrier G2 /\ ~(w = group_id G2) /\
                group_pow G2 w p = group_id G2`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `N = CARD(group_kernel(G1,G2) (al:A->B))` THEN
  MP_TAC(ISPECL [`G1:A group`; `x:A`; `p:num`] FRE_POW_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:A` STRIP_ASSUME_TAC o SPEC `N:num`) THEN
  SUBGOAL_THEN `group_pow G1 (r:A) (p EXP (N + 1)) = group_id G1`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_ADD; EXP_1; GROUP_POW_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `group_element_order G1 (r:A) = p EXP (N + 1)` ASSUME_TAC THENL
   [MATCH_MP_TAC FRE_ORDER_PRIMEPOW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `N < p EXP (N + 1)` ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    MP_TAC(SPEC `N:num` LT_POW2_REFL) THEN
    MP_TAC(SPECL [`2`; `p:num`; `N:num`] EXP_MONO_LE) THEN
    MP_TAC(SPECL [`p:num`; `N:num`; `N + 1`] LT_EXP) THEN
    ASM_REWRITE_TAC[ARITH_RULE `N < N + 1`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(al:A->B) r IN group_carrier G2` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((al:A->B) r = group_id G2)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `group_carrier(subgroup_generated G1 {r:A}) SUBSET
      group_kernel(G1,G2) (al:A->B)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN CONJ_TAC THENL
       [REWRITE_TAC[SING_SUBSET; group_kernel; IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(group_carrier(subgroup_generated G1 {r:A}))`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G1:A group`; `r:A`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`group_carrier(subgroup_generated G1 {r:A})`;
                   `group_kernel(G1,G2) (al:A->B)`] CARD_SUBSET) THEN
    ASM_REWRITE_TAC[NOT_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow G2 ((al:A->B) r) (p EXP (N + 1)) = group_id G2`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID);
    ALL_TAC] THEN
  MP_TAC(ISPEC `\j. group_pow G2 ((al:A->B) r) (p EXP j) = group_id G2`
    num_WOP) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL [EXISTS_TAC `N + 1` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "min"))) THEN
  ASM_CASES_TAC `j = 0` THENL
   [UNDISCH_TAC
     `group_pow G2 ((al:A->B) r) (p EXP j) = group_id G2` THEN
    ASM_SIMP_TAC[EXP; GROUP_POW_1];
    ALL_TAC] THEN
  MP_TAC(SPEC `j:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THEN
  EXISTS_TAC `group_pow G2 ((al:A->B) r) (p EXP i)` THEN
  ASM_SIMP_TAC[GROUP_POW] THEN CONJ_TAC THENL
   [REMOVE_THEN "min" (MP_TAC o SPEC `i:num`) THEN
    REWRITE_TAC[ARITH_RULE `i < SUC i`];
    UNDISCH_TAC
     `group_pow G2 ((al:A->B) r) (p EXP SUC i) = group_id G2` THEN
    ASM_SIMP_TAC[ADD1; EXP_ADD; EXP_1; GROUP_POW_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Trivial p-torsion on curves: false in characteristic 0 over an            *)
(* algebraically closed field, and transported along homomorphisms with      *)
(* finite kernel.                                                            *)
(* ------------------------------------------------------------------------- *)

let FRE_PTRIV_CHAR0 = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ ring_char f = 0
        ==> ~ec_ptriv(f,a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_CURVE_INFINITE) THEN
  ASM_REWRITE_TAC[INFINITE] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{NONE:(A#A)option}` THEN
  REWRITE_TAC[FINITE_SING; SUBSET; IN_SING] THEN
  UNDISCH_TAC `ec_ptriv(f:A ring,a1,a2,a3,a4,a6)` THEN
  ASM_SIMP_TAC[ec_ptriv; group_pow; EC_GROUP] THEN REWRITE_TAC[IN]);;

let FRE_PTRIV_TRANSFER = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 (al:(A#A)option->(A#A)option).
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        ~(ec_disc(f,b1,b2,b3,b4,b6) = ring_0 f) /\
        group_homomorphism(ec_group(f,a1,a2,a3,a4,a6),
                           ec_group(f,b1,b2,b3,b4,b6)) al /\
        FINITE {p | ec_curve(f,a1,a2,a3,a4,a6) p /\ al p = NONE} /\
        ~ec_ptriv(f,a1,a2,a3,a4,a6)
        ==> ~ec_ptriv(f,b1,b2,b3,b4,b6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC `ring_char(f:A ring) = 0` THENL
   [MATCH_MP_TAC FRE_PTRIV_CHAR0 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `prime(ring_char(f:A ring))` ASSUME_TAC THENL
   [MP_TAC(ISPEC `f:A ring` INTEGRAL_DOMAIN_CHAR) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  UNDISCH_TAC `~ec_ptriv(f:A ring,a1,a2,a3,a4,a6)` THEN
  REWRITE_TAC[ec_ptriv; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(A#A)option` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_group(f:A ring,b1,b2,b3,b4,b6)`;
                 `al:(A#A)option->(A#A)option`; `ring_char(f:A ring)`;
                 `x:(A#A)option`] FRE_HOM_PTORSION) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[group_kernel] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      DVB_EC_GROUP_CARRIER) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_GROUP) THEN
    MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_MUL_SURJECTIVE THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      DVB_EC_GROUP_CARRIER) THEN
    MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Velu isogenies preserve supersingularity.                                 *)
(* ------------------------------------------------------------------------- *)

let EC_VELU_PTRIV = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> (ec_ptriv(ec_velu(f,a1,a2,a3,a4,a6) g) <=>
             ec_ptriv(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL VELU_NONSINGULAR) THEN
  MP_TAC(SPEC_ALL VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(CARD(g:(A#A)option->bool) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL VELU_MAP_HOM) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL VELU_DUAL_HOM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `FINITE {p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
                ec_velu_map(f,a1,a2,a3,a4,a6) g p = NONE}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `g:(A#A)option->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `p:(A#A)option`]
      VELU_MAP_KERNEL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {q | ec_curve(ec_velu(f:A ring,a1,a2,a3,a4,a6) g) q /\
                ec_velu_dual(f,a1,a2,a3,a4,a6) g q = NONE}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g)
            {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                 group_pow (ec_group(f,a1,a2,a3,a4,a6)) p (CARD g) =
                 NONE}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `CARD(g:(A#A)option->bool)`] EC_TORSION_CARD_LE) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `q:(A#A)option` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `q:(A#A)option`]
      VELU_MAP_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(A#A)option` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `p:(A#A)option` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL VELU_DUAL_COMPOSE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `p:(A#A)option` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  EQ_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `a1:A`; `a2:A`; `a3:A`;
                   `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                   `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                   `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g`]
      FRE_PTRIV_TRANSFER);
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                   `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                   `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                   `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ec_velu_dual(f:A ring,a1,a2,a3,a4,a6) g`]
      FRE_PTRIV_TRANSFER)] THEN
  REWRITE_TAC[GSYM ec_velu] THEN ASM_REWRITE_TAC[]);;

let EC_VELU_SSJ = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> (ec_jinv(ec_velu(f,a1,a2,a3,a4,a6) g) IN ec_ssj f <=>
             ec_jinv(f,a1,a2,a3,a4,a6) IN ec_ssj f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL VELU_NONSINGULAR) THEN
  MP_TAC(SPEC_ALL VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    SSE_SSJ_IFF) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`] SSE_SSJ_IFF) THEN
  REWRITE_TAC[GSYM ec_velu] THEN ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC EC_VELU_PTRIV THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Over a finite field: the model of E/G over F_q has the same trace, so the *)
(* same supersingularity.                                                    *)
(* ------------------------------------------------------------------------- *)

let EC_ISOGENY_SUPERSINGULAR = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 g.
        field f /\ FINITE(ring_carrier f) /\
        algebraically_closed_field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(k,h a1,h a2,h a3,h a4,h a6) /\ FINITE g /\
        (!p. p IN g ==> ec_qfrob k (CARD(ring_carrier f)) p IN g)
        ==> ?b4 b6. b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
                    h b4 = ec_velu_a4(k,h a1,h a2,h a3,h a4,h a6) g /\
                    h b6 = ec_velu_a6(k,h a1,h a2,h a3,h a4,h a6) g /\
                    ~(ec_disc(f,a1,a2,a3,b4,b6) = ring_0 f) /\
                    ec_trace(f,a1,a2,a3,b4,b6) = ec_trace(f,a1,a2,a3,a4,a6) /\
                    (ec_supersingular(f,a1,a2,a3,b4,b6) <=>
                     ec_supersingular(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EC_ISOGENY_COUNT_FINITE) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ec_supersingular; ec_trace]);;

(* ------------------------------------------------------------------------- *)
(* The l + 1 subgroups of order l, and the supersingular l-isogeny           *)
(* graph.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Subgroups of prime order in an arbitrary group.                           *)
(* ------------------------------------------------------------------------- *)

(* An element x <> 1 with x^l = 1, l prime, lies in exactly one subgroup of  *)
(* order l, the cyclic group it generates.                                   *)

let FRF_PRIME_SUBGROUP_UNIQUE = prove
 (`!G l x:A.
        prime l /\ x IN group_carrier G /\ ~(x = group_id G) /\
        group_pow G x l = group_id G
        ==> {g | g subgroup_of G /\ g HAS_SIZE l /\ x IN g} =
            {group_carrier(subgroup_generated G {x})}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`; `l:num`]
    GROUP_ELEMENT_ORDER_UNIQUE_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G {x:A}) HAS_SIZE l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `x:A`] FINITE_CYCLIC_SUBGROUP_ORDER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[HAS_SIZE; CARD_CYCLIC_SUBGROUP_ORDER];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `h:A->bool` THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
    RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SING_SUBSET];
    DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_SING]]);;

(* Counting: if t = {x | x^l = 1} is finite, l prime, then the subgroups of  *)
(* order l are finite in number and #t = (l - 1) * #subgroups + 1.           *)

let FRF_PRIME_SUBGROUPS = prove
 (`!G:A group l.
        prime l /\
        FINITE {x | x IN group_carrier G /\ group_pow G x l = group_id G}
        ==> FINITE {g | g subgroup_of G /\ g HAS_SIZE l} /\
            CARD {x | x IN group_carrier G /\ group_pow G x l = group_id G} =
            (l - 1) * CARD {g | g subgroup_of G /\ g HAS_SIZE l} + 1`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `t = {x:A | x IN group_carrier G /\ group_pow G x l = group_id G}` THEN
  ABBREV_TAC `s = {g:A->bool | g subgroup_of G /\ g HAS_SIZE l}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!g:A->bool. g IN s ==> g SUBSET t` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "t"] THEN
    REWRITE_TAC[IN_ELIM_THM; SUBSET; HAS_SIZE] THEN
    MESON_TAC[VMB_SUBGROUP_POW_CARD; SUBGROUP_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(s:(A->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{g:A->bool | g SUBSET t}` THEN
    ASM_SIMP_TAC[FINITE_POWERSET] THEN ASM SET_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(group_id G:A) IN t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM; GROUP_ID; GROUP_POW_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\g:A->bool x:A. x IN g`; `s:(A->bool)->bool`;
                 `t DELETE (group_id G:A)`; `1`] NSUM_MULTICOUNT) THEN
  ASM_REWRITE_TAC[FINITE_DELETE] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `l:num`; `x:A`]
      FRF_PRIME_SUBGROUP_UNIQUE) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(x:A) IN t` THEN EXPAND_TAC "t" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CARD_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nsum s (\g:A->bool. CARD {x:A | x IN t DELETE group_id G /\ x IN g}) =
    nsum s (\g. l - 1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `g:A->bool` THEN DISCH_TAC THEN
    BETA_TAC THEN SUBGOAL_THEN
     `{x:A | x IN t DELETE group_id G /\ x IN g} = g DELETE group_id G`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `g:A->bool`) THEN ASM SET_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `(g:A->bool) IN s` THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[IN_ELIM_THM; HAS_SIZE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[CARD_DELETE; IN_SUBGROUP_ID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NSUM_CONST; CARD_DELETE; FINITE_DELETE] THEN
  ONCE_REWRITE_TAC[ISPECL [`l - 1`; `CARD(s:(A->bool)->bool)`] MULT_SYM] THEN
  SPEC_TAC(`CARD(s:(A->bool)->bool) * (l - 1)`,`m:num`) THEN
  SUBGOAL_THEN `~(CARD(t:A->bool) = 0)` MP_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[]; ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The l + 1 subgroups of order l of E.                                      *)
(* ------------------------------------------------------------------------- *)

(* If l^2 = (l - 1) n + 1 with l >= 2, then n = l + 1.                       *)

let FRF_COUNT_ARITH = prove
 (`!l n:num. 2 <= l /\ l EXP 2 = (l - 1) * n + 1 ==> n = l + 1`,
  REWRITE_TAC[IMP_CONJ; LE_EXISTS; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `n:num`; `m:num`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ARITH_RULE `(2 + m) - 1 = m + 1`] THEN
  SUBGOAL_THEN `(2 + m) EXP 2 = (m + 1) * (m + 3) + 1` SUBST1_TAC THENL
   [REWRITE_TAC[EXP_2] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EQ_ADD_RCANCEL; EQ_MULT_LCANCEL] THEN ARITH_TAC);;

(* There are exactly l + 1 subgroups of order l in E, for a prime l other    *)
(* than the characteristic.                                                  *)

let EC_LSUBGROUPS = prove
 (`!f a1 a2 a3 a4 a6:A l.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        prime l /\ ~(ring_char f = l)
        ==> {g | g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ g HAS_SIZE l}
            HAS_SIZE (l + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `l:num`; `1`] TMB_CHAR_EXP) THEN
  ASM_REWRITE_TAC[EXP_1] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier(ec_group(f:A ring,a1,a2,a3,a4,a6)) /\
         group_pow (ec_group(f,a1,a2,a3,a4,a6)) x l =
         group_id(ec_group(f,a1,a2,a3,a4,a6))} =
    {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
         group_pow (ec_group(f,a1,a2,a3,a4,a6)) p l = NONE}`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `l:num`]
    EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `l:num`]
    FRF_PRIME_SUBGROUPS) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC FRF_COUNT_ARITH THEN ASM_SIMP_TAC[PRIME_GE_2]);;

(* ------------------------------------------------------------------------- *)
(* The supersingular l-isogeny graph.                                        *)
(* ------------------------------------------------------------------------- *)

(* A supersingular j-invariant has exactly l + 1 outgoing l-isogenies        *)
(* (Velu, one per subgroup of order l), and they all lead to supersingular   *)
(* j-invariants.                                                             *)

let EC_SSJ_ISOGENY_GRAPH = prove
 (`!f a1 a2 a3 a4 a6:A l.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_jinv(f,a1,a2,a3,a4,a6) IN ec_ssj f /\
        prime l /\ ~(ring_char f = l)
        ==> {g | g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ g HAS_SIZE l}
            HAS_SIZE (l + 1) /\
            !g. g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ g HAS_SIZE l
                ==> ~(ec_disc(ec_velu(f,a1,a2,a3,a4,a6) g) = ring_0 f) /\
                    ec_jinv(ec_velu(f,a1,a2,a3,a4,a6) g) IN ec_ssj f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC EC_LSUBGROUPS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `g:(A#A)option->bool` THEN REWRITE_TAC[HAS_SIZE] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] EC_VELU_SSJ) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_NONSINGULAR) THEN
  ASM_SIMP_TAC[]);;

remove_type_abbrev "ecL";;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_frobtate_iface;;
type_invention_error := ellport_frobtate_tie;;
