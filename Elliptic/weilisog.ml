(* ========================================================================= *)
(* The Weil pairing under Velu isogenies and under changes of variables.     *)
(*                                                                           *)
(* Let f be algebraically closed, G a finite subgroup of E(f), E' = E/G      *)
(* (ec_velu), phi = phi_G (ec_velu_map) with pullback phi^* : F(E') ->       *)
(* F(E) (ec_velu_pull) and dual phi-hat (ec_velu_dual).                      *)
(* - phi^* commutes with translations, tau_P o phi^* = phi^* o               *)
(*   tau'_(phi P) (VELU_PULL_TRANS), and preserves orders,                   *)
(*   ord_P(phi^* z) = ord_(phi P)(z): Velu isogenies are unramified          *)
(*   (VELU_PULL_ORD).                                                        *)
(* - For nP = O, phi^* of the Miller function of phi(P) on E' is a           *)
(*   constant times the product over q in G of the translates of the         *)
(*   Miller function of P (VELU_PULL_FMILLER).                               *)
(* - So e'(phi P, phi Q) = e(P,Q)^#G for P, Q in E[n] (EC_WEIL_VELU,         *)
(*   Silverman III.8.2), and for n prime to #G and to the characteristic     *)
(*   e'(phi P, Q') = e(P, phi-hat Q') and e(phi-hat P', phi-hat Q') =        *)
(*   e'(P',Q')^#G (EC_WEIL_VELU_ADJOINT, EC_WEIL_VELU_DUAL).                 *)
(* - The Weil pairing is invariant under changes of variables                *)
(*   (EC_WEIL_COV), so an endomorphism alpha = cov o phi_G has determinant   *)
(*   #G = deg(alpha) on every basis of E[n] (EC_VELU_ENDO_DET).              *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/frobtate.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_weilisog_iface = !the_interface;;
let ellport_weilisog_tie = !type_invention_error;;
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
(* The pullback along a Velu isogeny commutes with translations.             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Values under homomorphisms of function fields and translations.           *)
(* ------------------------------------------------------------------------- *)

(* Values under a homomorphism th : F(E1) -> F(E) fixing constants: if       *)
(* th(x) and th(y) have values x1, y1 at P0 and z has value c at (x1,y1)     *)
(* on E1, then th(z) has value c at P0.                                      *)

let WVA_FAT_HOM = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6:A th x0 y0 x1 y1 z c.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        ring_homomorphism(ec_ffield(f,b1,b2,b3,b4,b6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) th /\
        (!c. c IN ring_carrier f
             ==> th(ec_fpoly(f,b1,b2,b3,b4,b6) (poly_const f c)) =
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_curve(f,b1,b2,b3,b4,b6) (SOME(x1,y1)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
          (th(ec_fembed(f,b1,b2,b3,b4,b6) (ec_X f))) x1 /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
          (th(ec_fembed(f,b1,b2,b3,b4,b6) (ec_Y f))) y1 /\
        ec_fat(f,b1,b2,b3,b4,b6) (x1,y1) z c
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) (th z) c`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 17 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [ec_fat]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `G1:((1->num)->A)#((1->num)->A)`
   (X_CHOOSE_THEN `H1:((1->num)->A)#((1->num)->A)` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN ring_carrier(ec_coordinate_ring(f:A ring,b1,b2,b3,b4,b6))
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
              ((th:ecL->ecL) (ec_fembed(f,b1,b2,b3,b4,b6) w))
              (ec_eval f (x1,y1) w)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:(1->num)->A`; `v:(1->num)->A`] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `u IN ring_carrier(poly_ring (f:A ring) (:1)) /\
      v IN ring_carrier(poly_ring f (:1))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `(u,v) IN
        ring_carrier(ec_coordinate_ring(f:A ring,b1,b2,b3,b4,b6))` THEN
      ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                   `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`; `th:ecL->ecL`;
                   `u:(1->num)->A`; `v:(1->num)->A`] DLA_FEMBED_HOM) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ec_eval] THEN MATCH_MP_TAC EC_FAT_ADD THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC EC_FAT_MUL THEN ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC DLA_FAT_RATFUN_EVAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
      ((th:ecL->ecL) (ec_fembed(f,b1,b2,b3,b4,b6) G1))
      (ec_eval f (x1:A,y1) G1) /\
    ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
      ((th:ecL->ecL) (ec_fembed(f,b1,b2,b3,b4,b6) H1))
      (ec_eval f (x1:A,y1) H1)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(th:ecL->ecL) z IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    th(ec_fembed(f,b1,b2,b3,b4,b6) G1) IN
    ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    th(ec_fembed(f,b1,b2,b3,b4,b6) H1) IN
    ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ec_ffield(f:A ring,b1,b2,b3,b4,b6)` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x0:A`; `y0:A`;
                     `(th:ecL->ecL) (ec_fembed(f,b1,b2,b3,b4,b6) G1)`;
                     `ec_eval f (x1:A,y1) G1`] EC_FAT_IN_CARRIER) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x0:A`; `y0:A`;
                     `(th:ecL->ecL) (ec_fembed(f,b1,b2,b3,b4,b6) H1)`;
                     `ec_eval f (x1:A,y1) H1`] EC_FAT_IN_CARRIER) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) ((th:ecL->ecL) z)
      (th(ec_fembed(f,b1,b2,b3,b4,b6) H1)) =
    th(ec_fembed(f:A ring,b1,b2,b3,b4,b6) G1)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o AP_TERM `th:ecL->ecL` o
      check (fun th0 -> is_eq(concl th0) &&
                        rand(concl th0) =
                        `ec_fembed(f:A ring,b1,b2,b3,b4,b6) G1`)) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL o
      check (fun th0 -> rator(concl th0) =
        `ring_homomorphism(ec_ffield(f:A ring,b1,b2,b3,b4,b6),
                           ec_ffield(f,a1,a2,a3,a4,a6))`)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ec_coordinate_ring(f:A ring,b1,b2,b3,b4,b6)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((th:ecL->ecL) (ec_fembed(f,b1,b2,b3,b4,b6) H1) =
      ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_FAT_NONZERO THEN
    EXISTS_TAC `x0:A` THEN EXISTS_TAC `y0:A` THEN
    EXISTS_TAC `ec_eval f (x1:A,y1) H1` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(th:ecL->ecL) z =
    ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
      (th(ec_fembed(f,b1,b2,b3,b4,b6) G1))
      (th(ec_fembed(f,b1,b2,b3,b4,b6) H1))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EC_FAT_DIV THEN ASM_REWRITE_TAC[]);;

(* The value of tau_q z at P0 is the value of z at P0 + q, for P0 <> q.      *)

let WVA_FAT_FTRANS = prove
 (`!f a1 a2 a3 a4 a6:A q x0 y0 x1 y1 z c.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) q /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~(ec_add(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
                 (ec_neg(f,a1,a2,a3,a4,a6) q) = NONE) /\
        ec_add(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) q = SOME(x1,y1) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x1,y1) z c
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_ftrans(f,a1,a2,a3,a4,a6) q z) c`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`x0:A`; `y0:A`; `x1:A`; `y1:A`; `z:ecL`; `c:A`] THEN
    REWRITE_TAC[ec_add; option_INJ; PAIR_EQ] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
      check (fun th -> is_eq(concl th) && is_var(rhs(concl th)) &&
                       is_var(lhs(concl th))))) THEN
    FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `z:ecL`] EC_FTRANS_NONE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x0:A`; `y0:A`; `z:ecL`; `c:A`] EC_FAT_IN_CARRIER) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`xq:A`; `yq:A`; `x0:A`; `y0:A`; `x1:A`; `y1:A`; `z:ecL`; `c:A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(x0:A = xq)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `xq:A`; `y0:A`; `yq:A`] EC_CURVE_SAME_X) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `~(ec_add(f,a1,a2,a3,a4,a6) (SOME(xq:A,y0))
                (ec_neg(f,a1,a2,a3,a4,a6) (SOME(xq,y0))) = NONE)` THEN
      ASM_SIMP_TAC[EC_ADD_NEG];
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `xq:A`; `y0:A`; `xq:A`; `yq:A`] EC_ADD_EQ_NONE) THEN
      ASM_REWRITE_TAC[option_DISTINCT]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(xq:A,yq:A)`; `x0:A`; `y0:A`] VELU_FTRANS_VALUES) THEN
  ASM_REWRITE_TAC[option_DISTINCT; ec_coords; FST; SND] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(xq:A,yq:A)`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1:A,y1:A))` ASSUME_TAC
  THENL
   [UNDISCH_TAC
     `ec_add(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0)) (SOME(xq,yq)) = SOME(x1,y1)`
    THEN DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC EC_CURVE_ADD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC WVA_FAT_HOM THEN
  MAP_EVERY EXISTS_TAC
   [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x1:A`; `y1:A`] THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* Group facts, and equality of functions from values off a finite set.      *)
(* ------------------------------------------------------------------------- *)

(* Cancellation in E.                                                        *)

let WVA_EC_ADD_CANCEL = prove
 (`!f a1 a2 a3 a4 a6:A p q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q
        ==> ec_add(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p q)
              (ec_neg(f,a1,a2,a3,a4,a6) q) = p /\
            ec_add(f,a1,a2,a3,a4,a6)
              (ec_add(f,a1,a2,a3,a4,a6) p (ec_neg(f,a1,a2,a3,a4,a6) q)) q =
            p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `p:(A#A)option`;
                 `q:(A#A)option`]
    (GROUP_RULE
      `group_mul G (group_mul G (x:A) (group_inv G y)) y = x`)) THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `p:(A#A)option`;
                 `q:(A#A)option`]
    (GROUP_RULE `group_mul G (group_mul G (x:A) y) (group_inv G y) = x`)) THEN
  ASM_REWRITE_TAC[IN] THEN SIMP_TAC[]);;

(* phi_G is additive, in ec_add form.                                        *)

let WVA_VELU_MAP_ADD = prove
 (`!f a1 a2 a3 a4 a6:A g p q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q
        ==> ec_velu_map(f,a1,a2,a3,a4,a6) g (ec_add(f,a1,a2,a3,a4,a6) p q) =
            ec_add(ec_velu(f,a1,a2,a3,a4,a6) g)
              (ec_velu_map(f,a1,a2,a3,a4,a6) g p)
              (ec_velu_map(f,a1,a2,a3,a4,a6) g q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_group(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g`]
    GROUP_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[VELU_MAP_HOM] THEN
  DISCH_THEN(MP_TAC o SPECL [`p:(A#A)option`; `q:(A#A)option`]) THEN
  MP_TAC(SPEC_ALL VME_VELU_GROUP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[IN]);;

(* Removing finitely many points from E leaves infinitely many affine        *)
(* points.                                                                   *)

let WVA_AFFINE_INFINITE = prove
 (`!f a1 a2 a3 a4 a6:A b.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ FINITE b
        ==> INFINITE {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                              ~(SOME(x,y) IN b)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_CURVE_INFINITE) THEN
  ASM_REWRITE_TAC[INFINITE; CONTRAPOS_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `(NONE:(A#A)option) INSERT
    (b UNION
     IMAGE SOME {(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                         ~(SOME(x,y) IN b)})` THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_UNION; FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; FORALL_OPTION_THM; FORALL_PAIR_THM; IN_INSERT;
              IN_UNION; IN_IMAGE; EXISTS_PAIR_THM; option_INJ;
              option_DISTINCT; PAIR_EQ; IN_ELIM_PAIR_THM] THEN
  REWRITE_TAC[IN] THEN MESON_TAC[]);;

(* Two functions with the same values on an infinite set are equal.          *)

let WVA_FAT_EQ = prove
 (`!f a1 a2 a3 a4 a6:A z w s.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        INFINITE s /\
        (!x y. (x,y) IN s
               ==> ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                   ?c. ec_fat(f,a1,a2,a3,a4,a6) (x,y) z c /\
                       ec_fat(f,a1,a2,a3,a4,a6) (x,y) w c)
        ==> z = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TMB_FVAL_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `s:A#A->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EC_FAT_FREG THEN EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EC_FAT_FREG THEN EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`; `z:ecL`; `c:A`] EC_FVAL) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`; `w:ecL`; `c:A`] EC_FVAL) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The target.                                                               *)
(* ------------------------------------------------------------------------- *)

(* At a point P0 off G, -p + G and p + G, the four functions tau_p X_G,      *)
(* tau_p Y_G, phi^*(tau'_(phi p) x') and phi^*(tau'_(phi p) y') take the     *)
(* coordinates of phi(P0 + p).                                               *)

let WVA_TRANS_VALUES = prove
 (`!f a1 a2 a3 a4 a6:A g p x0 y0 x1 y1.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~(SOME(x0,y0) IN g) /\
        ~(ec_add(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
                 (ec_neg(f,a1,a2,a3,a4,a6) p) IN g) /\
        ec_add(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) p = SOME(x1,y1) /\
        ~(SOME(x1,y1) IN g)
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_ftrans(f,a1,a2,a3,a4,a6) p
                 (ec_velu_x(f,a1,a2,a3,a4,a6) g))
              (ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x1,y1))) /\
            ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_ftrans(f,a1,a2,a3,a4,a6) p
                 (ec_velu_y(f,a1,a2,a3,a4,a6) g))
              (ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(x1,y1))) /\
            ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_velu_pull(f,a1,a2,a3,a4,a6) g
                (ec_ftrans(ec_velu(f,a1,a2,a3,a4,a6) g)
                   (ec_velu_map(f,a1,a2,a3,a4,a6) g p)
                   (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) (ec_X f))))
              (ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x1,y1))) /\
            ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_velu_pull(f,a1,a2,a3,a4,a6) g
                (ec_ftrans(ec_velu(f,a1,a2,a3,a4,a6) g)
                   (ec_velu_map(f,a1,a2,a3,a4,a6) g p)
                   (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) (ec_Y f))))
              (ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(x1,y1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  SUBGOAL_THEN `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1:A,y1:A))` ASSUME_TAC
  THENL
   [UNDISCH_TAC
     `ec_add(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0)) p = SOME(x1,y1)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC EC_CURVE_ADD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_add(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0:A))
             (ec_neg(f,a1,a2,a3,a4,a6) p) = NONE)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(ec_add(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0:A))
                (ec_neg(f,a1,a2,a3,a4,a6) p) IN g)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(a /\ b) /\ (c /\ d) ==> a /\ b /\ c /\ d`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `x1:A`; `y1:A`] VELU_MAP_VALUES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC WVA_FAT_FTRANS THEN
    MAP_EVERY EXISTS_TAC [`x1:A`; `y1:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_NONSINGULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_velu_map(f,a1,a2,a3,a4,a6) g (SOME(x1,y1)) =
    SOME(ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x1:A,y1:A)),
         ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(x1,y1))) /\
    ec_velu_map(f,a1,a2,a3,a4,a6) g (SOME(x0,y0)) =
    SOME(ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x0:A,y0:A)),
         ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(x0,y0)))`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[ec_velu_map]; ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`u0 = ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x0:A,y0:A))`;
    `v0 = ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(x0:A,y0:A))`;
    `u2 = ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x1:A,y1:A))`;
    `v2 = ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(x1:A,y1:A))`] THEN
  SUBGOAL_THEN
   `ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g)
      (ec_velu_map(f,a1,a2,a3,a4,a6) g p) /\
    ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g) (SOME(u0:A,v0:A)) /\
    ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g) (SOME(u2:A,v2:A))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC VELU_MAP_CURVE THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ec_velu_map(f,a1,a2,a3,a4,a6) g (SOME(x0:A,y0:A)) =
                    SOME(u0,v0)`)) THEN
      MATCH_MP_TAC VELU_MAP_CURVE THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ec_velu_map(f,a1,a2,a3,a4,a6) g (SOME(x1:A,y1:A)) =
                    SOME(u2,v2)`)) THEN
      MATCH_MP_TAC VELU_MAP_CURVE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_add(ec_velu(f,a1,a2,a3,a4,a6) g) (SOME(u0,v0))
      (ec_velu_map(f,a1,a2,a3,a4,a6) g p) = SOME(u2:A,v2:A)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_velu_map(f,a1,a2,a3,a4,a6) g (SOME(x0:A,y0:A)) = SOME(u0,v0)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `ec_velu_map(f,a1,a2,a3,a4,a6) g (SOME(x1:A,y1:A)) = SOME(u2,v2)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `ec_add(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0)) p = SOME(x1,y1)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC WVA_VELU_MAP_ADD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_add(ec_velu(f,a1,a2,a3,a4,a6) g) (SOME(u0:A,v0:A))
        (ec_neg(ec_velu(f,a1,a2,a3,a4,a6) g)
           (ec_velu_map(f,a1,a2,a3,a4,a6) g p)) = NONE)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `p:(A#A)option`] VELU_MAP_NEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `ec_velu_map(f,a1,a2,a3,a4,a6) g (SOME(x0:A,y0:A)) = SOME(u0,v0)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `SOME(x0:A,y0:A)`;
                   `ec_neg(f:A ring,a1,a2,a3,a4,a6) p`] WVA_VELU_MAP_ADD) THEN
    ASM_SIMP_TAC[EC_CURVE_NEG] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`;
                   `ec_add(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y0))
                      (ec_neg(f,a1,a2,a3,a4,a6) p)`] VELU_MAP_KERNEL) THEN
    ASM_SIMP_TAC[EC_CURVE_ADD; EC_CURVE_NEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                 `u2:A`; `v2:A`] EC_FAT_GENERIC) THEN
  REWRITE_TAC[GSYM ec_velu] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g p`;
                 `u0:A`; `v0:A`; `u2:A`; `v2:A`] WVA_FAT_FTRANS) THEN
  REWRITE_TAC[GSYM ec_velu] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC VELU_PULL_VALUES THEN
  MAP_EVERY EXISTS_TAC [`u0:A`; `v0:A`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* tau_p X_G = phi^*(tau'_(phi p) x') and likewise for Y_G and y': the       *)
(* values agree off the finite set G u (-p + G) u (p + G).                   *)

let WVA_PULL_TRANS_XY = prove
 (`!f a1 a2 a3 a4 a6:A g p.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_ftrans(f,a1,a2,a3,a4,a6) p (ec_velu_x(f,a1,a2,a3,a4,a6) g) =
            ec_velu_pull(f,a1,a2,a3,a4,a6) g
              (ec_ftrans(ec_velu(f,a1,a2,a3,a4,a6) g)
                 (ec_velu_map(f,a1,a2,a3,a4,a6) g p)
                 (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) (ec_X f))) /\
            ec_ftrans(f,a1,a2,a3,a4,a6) p (ec_velu_y(f,a1,a2,a3,a4,a6) g) =
            ec_velu_pull(f,a1,a2,a3,a4,a6) g
              (ec_ftrans(ec_velu(f,a1,a2,a3,a4,a6) g)
                 (ec_velu_map(f,a1,a2,a3,a4,a6) g p)
                 (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) (ec_Y f)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  ABBREV_TAC
   `b = (g:(A#A)option->bool) UNION
        IMAGE (\q. ec_add(f,a1,a2,a3,a4,a6) q (ec_neg(f,a1,a2,a3,a4,a6) p))
              g UNION
        IMAGE (\q. ec_add(f,a1,a2,a3,a4,a6) q p) g` THEN
  SUBGOAL_THEN `FINITE(b:(A#A)option->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x0 y0. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
            ~(SOME(x0:A,y0:A) IN b)
            ==> ~(SOME(x0,y0) IN g) /\
                ~(ec_add(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) p IN g) /\
                ~(ec_add(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
                         (ec_neg(f,a1,a2,a3,a4,a6) p) IN g)`
  (LABEL_TAC "off") THENL
   [MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`] THEN EXPAND_TAC "b" THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; DE_MORGAN_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `SOME(x0:A,y0:A)`; `p:(A#A)option`] WVA_EC_ADD_CANCEL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN DISCH_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `INFINITE {(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                      ~(SOME(x,y) IN b)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC WVA_AFFINE_INFINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_NONSINGULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p:(A#A)option`] VELU_MAP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_PULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_VELU_NONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g p`] EC_FTRANS) THEN
  REWRITE_TAC[GSYM ec_velu] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`]
    EC_FFIELD_BASICS) THEN
  REWRITE_TAC[GSYM ec_velu] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) (ec_X f) IN
    ring_carrier(ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)) /\
    ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) (ec_Y f) IN
    ring_carrier(ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC
     `ec_coordinate_ring(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    REWRITE_TAC[ec_velu] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                   `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                   `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`]
      EC_COORDINATE_RING_ELEMENTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_ftrans(f,a1,a2,a3,a4,a6) p (ec_velu_x(f,a1,a2,a3,a4,a6) g) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ec_ftrans(f,a1,a2,a3,a4,a6) p (ec_velu_y(f,a1,a2,a3,a4,a6) g) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ec_velu_pull(f,a1,a2,a3,a4,a6) g
      (ec_ftrans(ec_velu(f,a1,a2,a3,a4,a6) g)
         (ec_velu_map(f,a1,a2,a3,a4,a6) g p)
         (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) (ec_X f))) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ec_velu_pull(f,a1,a2,a3,a4,a6) g
      (ec_ftrans(ec_velu(f,a1,a2,a3,a4,a6) g)
         (ec_velu_map(f,a1,a2,a3,a4,a6) g p)
         (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) (ec_Y f))) IN
    ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      EXISTS_TAC `ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
      EXISTS_TAC `ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`] THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x0 y0. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
            ~(SOME(x0:A,y0:A) IN b)
            ==> ?c d. ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                        (ec_ftrans(f,a1,a2,a3,a4,a6) p
                           (ec_velu_x(f,a1,a2,a3,a4,a6) g)) c /\
                      ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                        (ec_velu_pull(f,a1,a2,a3,a4,a6) g
                          (ec_ftrans(ec_velu(f,a1,a2,a3,a4,a6) g)
                             (ec_velu_map(f,a1,a2,a3,a4,a6) g p)
                             (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g)
                                (ec_X f)))) c /\
                      ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                        (ec_ftrans(f,a1,a2,a3,a4,a6) p
                           (ec_velu_y(f,a1,a2,a3,a4,a6) g)) d /\
                      ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                        (ec_velu_pull(f,a1,a2,a3,a4,a6) g
                          (ec_ftrans(ec_velu(f,a1,a2,a3,a4,a6) g)
                             (ec_velu_map(f,a1,a2,a3,a4,a6) g p)
                             (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g)
                                (ec_Y f)))) d`
  (LABEL_TAC "vals") THENL
   [MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`] THEN STRIP_TAC THEN
    REMOVE_THEN "off" (MP_TAC o SPECL [`x0:A`; `y0:A`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?x1 y1:A. ec_add(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) p = SOME(x1,y1)`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `~(ec_add(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0:A)) p = NONE)`
      MP_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC
         `~(ec_add(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0:A)) p IN g)` THEN
        ASM_REWRITE_TAC[];
        SPEC_TAC(`ec_add(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0:A)) p`,
                 `r:(A#A)option`) THEN
        REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
                    option_INJ; PAIR_EQ] THEN
        MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `p:(A#A)option`;
                   `x0:A`; `y0:A`; `x1:A`; `y1:A`] WVA_TRANS_VALUES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `~(ec_add(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0:A)) p IN g)` THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ec_velu_px(f:A ring,a1,a2,a3,a4,a6) g (SOME(x1,y1))`;
      `ec_velu_py(f:A ring,a1,a2,a3,a4,a6) g (SOME(x1,y1))`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC WVA_FAT_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `{(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
              ~(SOME(x,y) IN b)}`] THEN
  ASM_REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "vals" (MP_TAC o SPECL [`x0:A`; `y0:A`]) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

let VELU_PULL_TRANS = prove
 (`!f a1 a2 a3 a4 a6:A g p z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g))
        ==> ec_ftrans(f,a1,a2,a3,a4,a6) p
              (ec_velu_pull(f,a1,a2,a3,a4,a6) g z) =
            ec_velu_pull(f,a1,a2,a3,a4,a6) g
              (ec_ftrans(ec_velu(f,a1,a2,a3,a4,a6) g)
                 (ec_velu_map(f,a1,a2,a3,a4,a6) g p) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_NONSINGULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p:(A#A)option`] VELU_MAP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_PULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p:(A#A)option`]
    WVA_PULL_TRANS_XY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g p`] EC_FTRANS) THEN
  REWRITE_TAC[GSYM ec_velu] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p o
                  ec_velu_pull(f,a1,a2,a3,a4,a6) g`;
                 `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g o
                  ec_ftrans(ec_velu(f,a1,a2,a3,a4,a6) g)
                    (ec_velu_map(f,a1,a2,a3,a4,a6) g p)`;
                 `z:ecL`] DLA_FFIELD_HOM_EQ) THEN
  REWRITE_TAC[GSYM ec_velu; o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Velu isogenies are unramified: the pullback preserves orders.             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Orders of polynomials in a function with a pole.                          *)
(* ------------------------------------------------------------------------- *)

let WVB_FORD_RATFUN = prove
 (`!f a1 a2 a3 a4 a6:A p w q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ec_ford(f,a1,a2,a3,a4,a6) p w < &0 /\
        q IN ring_carrier(poly_ring f (:1)) /\ ~(q = poly_0 f)
        ==> ~(ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6)) q w =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) p
              (ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ec_fpoly(f,a1,a2,a3,a4,a6)) q w) =
            &(poly_deg f q) * ec_ford(f,a1,a2,a3,a4,a6) p w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`; `w:ecL`]
    RATFUN_EVAL) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n q. q IN ring_carrier(poly_ring f (:1)) /\ ~(q = poly_0 f) /\
          poly_deg f q = n
          ==> ~(ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f:A ring,a1,a2,a3,a4,a6)) q w =
                ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
              ec_ford(f,a1,a2,a3,a4,a6) p
                (ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ec_fpoly(f,a1,a2,a3,a4,a6)) q w) =
              &n * ec_ford(f,a1,a2,a3,a4,a6) p w`
   (fun th -> ASM_SMT_TAC[th]) THEN
  INDUCT_TAC THEN X_GEN_TAC `u:(1->num)->A` THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `u:(1->num)->A`] POLY_DEG_EQ_0) THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[POLY_CONST_EQ_0]) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `poly_const f c:(1->num)->A`] EC_FPOLY_NONZERO) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p:(A#A)option`; `c:A`] EC_FORD_CONST) THEN
    ASM_SIMP_TAC[POLY_CONST; POLY_CONST_EQ_0; INT_MUL_LZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `u:(1->num)->A`]
    ALGEBRAICALLY_CLOSED_FIELD_DECOMPOSE) THEN
  ASM_REWRITE_TAC[NOT_SUC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `q1:(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(q1 = poly_0(f:A ring):(1->num)->A)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(u = poly_0(f:A ring):(1->num)->A)` THEN
    ASM_REWRITE_TAC[POLY_CLAUSES] THEN MATCH_MP_TAC RING_MUL_RZERO THEN
    MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[POLY_CONST; POLY_VAR_UNIV];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q1:(1->num)->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`; `w:ecL`; `a:A`] VNS_FORD_SUB_LT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[POLY_CLAUSES] THEN
  FIRST_ASSUM((fun th ->
    ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th);
                 BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB th);
                 RING_SUB; POLY_CONST; POLY_VAR_UNIV]) o
    check (fun th -> rand(concl th) =
                     `\p. ratfun_eval f (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
                            (ec_fpoly(f,a1,a2,a3,a4,a6)) p w`)) THEN
  SUBGOAL_THEN
   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `poly_const f a:(1->num)->A`] EC_FPOLY_NONZERO) THEN
    ASM_SIMP_TAC[POLY_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`;
                 `ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) w
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a))`;
                 `ratfun_eval f (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
                    (ec_fpoly(f,a1,a2,a3,a4,a6)) q1 w`] EC_FORD_MUL) THEN
  ASM_SIMP_TAC[RING_SUB; INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               GSYM INT_OF_NUM_SUC] THEN
  DISCH_THEN(K ALL_TAC) THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Orders of u(X) + v(X) Y for functions X, Y with poles of orders 2 and 3.  *)
(* ------------------------------------------------------------------------- *)

let WVB_FORD_ADD_NE = prove
 (`!f a1 a2 a3 a4 a6:A p z w.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ~(w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ~(ec_ford(f,a1,a2,a3,a4,a6) p z = ec_ford(f,a1,a2,a3,a4,a6) p w)
        ==> ~(ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) p
              (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w) =
            min (ec_ford(f,a1,a2,a3,a4,a6) p z)
                (ec_ford(f,a1,a2,a3,a4,a6) p w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP (INT_ARITH
   `~(a:int = b) ==> a < b \/ b < a`)) THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p:(A#A)option`; `z:ecL`; `w:ecL`] EC_FORD_ADD_LT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INT_ARITH `!a b:int. a < b ==> a = min a b`) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p:(A#A)option`; `w:ecL`; `z:ecL`] EC_FORD_ADD_LT) THEN
    MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `w:ecL`; `z:ecL`]
      RING_ADD_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INT_ARITH `!a b:int. b < a ==> b = min a b`) THEN
    ASM_REWRITE_TAC[]]);;

let WVB_FORD_PAIR = prove
 (`!f a1 a2 a3 a4 a6:A p X Y u v.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        X IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        Y IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(X = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ~(Y = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ec_ford(f,a1,a2,a3,a4,a6) p X = --(&2) /\
        ec_ford(f,a1,a2,a3,a4,a6) p Y = --(&3) /\
        u IN ring_carrier(poly_ring f (:1)) /\
        v IN ring_carrier(poly_ring f (:1)) /\
        ~(u = poly_0 f /\ v = poly_0 f)
        ==> ~(ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
               (ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f,a1,a2,a3,a4,a6)) u X)
               (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_fpoly(f,a1,a2,a3,a4,a6)) v X) Y) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) p
              (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
               (ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f,a1,a2,a3,a4,a6)) u X)
               (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_fpoly(f,a1,a2,a3,a4,a6)) v X) Y)) =
            --(&(ec_wdeg f (u,v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`; `X:ecL`]
    RATFUN_EVAL) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q. q IN ring_carrier(poly_ring f (:1)) /\ ~(q = poly_0 f)
        ==> ~(ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f:A ring,a1,a2,a3,a4,a6)) q X =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) p
              (ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ec_fpoly(f,a1,a2,a3,a4,a6)) q X) =
            --(&(2 * poly_deg f q))`
  (LABEL_TAC "u") THENL
   [X_GEN_TAC `q:(1->num)->A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p:(A#A)option`; `X:ecL`; `q:(1->num)->A`]
      WVB_FORD_RATFUN) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN ring_carrier(poly_ring f (:1)) /\ ~(q = poly_0 f)
        ==> ~(ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
               (ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f:A ring,a1,a2,a3,a4,a6)) q X) Y =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) p
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
               (ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f:A ring,a1,a2,a3,a4,a6)) q X) Y) =
            --(&(2 * poly_deg f q + 3))`
  (LABEL_TAC "v") THENL
   [X_GEN_TAC `q:(1->num)->A` THEN STRIP_TAC THEN
    USE_THEN "u" (MP_TAC o SPEC `q:(1->num)->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p:(A#A)option`;
                   `ratfun_eval f (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
                      (ec_fpoly(f,a1,a2,a3,a4,a6)) q X`;
                   `Y:ecL`] EC_FORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `v = poly_0(f:A ring):(1->num)->A` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    USE_THEN "u" (MP_TAC o SPEC `u:(1->num)->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO] THEN
    REWRITE_TAC[ec_wdeg];
    ALL_TAC] THEN
  USE_THEN "v" (MP_TAC o SPEC `v:(1->num)->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_CASES_TAC `u = poly_0(f:A ring):(1->num)->A` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; RING_MUL] THEN
    ASM_REWRITE_TAC[ec_wdeg; POLY_DEG_0; MULT_CLAUSES; MAX; LE_0];
    ALL_TAC] THEN
  USE_THEN "u" (MP_TAC o SPEC `u:(1->num)->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`;
                 `ratfun_eval f (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
                    (ec_fpoly(f,a1,a2,a3,a4,a6)) u X`;
                 `ring_mul (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
                    (ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_fpoly(f,a1,a2,a3,a4,a6)) v X) Y`]
    WVB_FORD_ADD_NE) THEN
  ASM_SIMP_TAC[RING_MUL] THEN ANTS_TAC THENL
   [REWRITE_TAC[INT_EQ_NEG2; INT_OF_NUM_EQ] THEN
    DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
    REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)] THEN
  ASM_REWRITE_TAC[ec_wdeg; GSYM INT_OF_NUM_MAX] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A k-embedding F(E') -> F(E) with x' |-> X and y' |-> Y, where X and Y     *)
(* have poles of orders 2 and 3 at O, preserves orders at O.                 *)
(* ------------------------------------------------------------------------- *)

let WVB_HOM_FORD_NONE = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6:A th z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        ~(ec_disc(f,b1,b2,b3,b4,b6) = ring_0 f) /\
        ring_monomorphism(ec_ffield(f,b1,b2,b3,b4,b6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) th /\
        (!c. c IN ring_carrier f
             ==> th(ec_fpoly(f,b1,b2,b3,b4,b6) (poly_const f c)) =
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
        ec_ford(f,a1,a2,a3,a4,a6) NONE
          (th(ec_fembed(f,b1,b2,b3,b4,b6) (ec_X f))) = --(&2) /\
        ec_ford(f,a1,a2,a3,a4,a6) NONE
          (th(ec_fembed(f,b1,b2,b3,b4,b6) (ec_Y f))) = --(&3) /\
        z IN ring_carrier(ec_ffield(f,b1,b2,b3,b4,b6)) /\
        ~(z = ring_0(ec_ffield(f,b1,b2,b3,b4,b6)))
        ==> ec_ford(f,a1,a2,a3,a4,a6) NONE (th z) =
            ec_ford(f,b1,b2,b3,b4,b6) NONE z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN ring_carrier(ec_coordinate_ring(f,b1,b2,b3,b4,b6)) /\
        ~(g = ring_0(ec_coordinate_ring(f,b1,b2,b3,b4,b6)))
        ==> (th:ecL->ecL)(ec_fembed(f:A ring,b1,b2,b3,b4,b6) g) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(th(ec_fembed(f,b1,b2,b3,b4,b6) g) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))`
  (LABEL_TAC "nz") THENL
   [X_GEN_TAC `g:((1->num)->A)#((1->num)->A)` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                   `g:((1->num)->A)#((1->num)->A)`] EC_FEMBED_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ec_ffield(f:A ring,b1,b2,b3,b4,b6)`;
                   `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `th:ecL->ecL`;
                   `ec_fembed(f:A ring,b1,b2,b3,b4,b6) g`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ec_ffield(f:A ring,b1,b2,b3,b4,b6)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_X f = ring_0(ec_coordinate_ring(f:A ring,b1,b2,b3,b4,b6))) /\
    ~(ec_Y f = ring_0(ec_coordinate_ring(f:A ring,b1,b2,b3,b4,b6)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      EC_WDEG_0_1) THEN
    MP_TAC(ISPEC `f:A ring` EC_WDEG_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `ec_wdeg (f:A ring)`) THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  USE_THEN "nz" (MP_TAC o SPEC `ec_X(f:A ring)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "nz" (MP_TAC o SPEC `ec_Y(f:A ring)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN ring_carrier(ec_coordinate_ring(f,b1,b2,b3,b4,b6)) /\
        ~(g = ring_0(ec_coordinate_ring(f,b1,b2,b3,b4,b6)))
        ==> ec_ford(f:A ring,a1,a2,a3,a4,a6) NONE
              ((th:ecL->ecL)(ec_fembed(f,b1,b2,b3,b4,b6) g)) =
            --(&(ec_wdeg f g))`
  (LABEL_TAC "ord") THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:(1->num)->A`; `v:(1->num)->A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `u IN ring_carrier(poly_ring (f:A ring) (:1)) /\
      v IN ring_carrier(poly_ring f (:1))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `(u,v) IN
        ring_carrier(ec_coordinate_ring(f:A ring,b1,b2,b3,b4,b6))` THEN
      ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~((u:(1->num)->A) = poly_0 f /\ (v:(1->num)->A) = poly_0 f)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `~((u,v) = ring_0(ec_coordinate_ring(f:A ring,b1,b2,b3,b4,b6)))` THEN
      ASM_SIMP_TAC[ec_coordinate_ring; QUADRATIC_RING_CLAUSES; PAIR_EQ] THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                   `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`; `th:ecL->ecL`;
                   `u:(1->num)->A`; `v:(1->num)->A`] DLA_FEMBED_HOM) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`;
                   `(th:ecL->ecL)
                      (ec_fembed(f:A ring,b1,b2,b3,b4,b6) (ec_X f))`;
                   `(th:ecL->ecL)
                      (ec_fembed(f:A ring,b1,b2,b3,b4,b6) (ec_Y f))`;
                   `u:(1->num)->A`; `v:(1->num)->A`] WVB_FORD_PAIR) THEN
    ASM_REWRITE_TAC[ec_curve] THEN STRIP_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `z:ecL`]
    EC_FFIELD_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:((1->num)->A)#((1->num)->A)`
   (X_CHOOSE_THEN `h:((1->num)->A)#((1->num)->A)` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `NONE:(A#A)option`; `z:ecL`;
                 `g:((1->num)->A)#((1->num)->A)`;
                 `h:((1->num)->A)#((1->num)->A)`] EC_FORD) THEN
  ASM_SIMP_TAC[EC_FTRANS_NONE; ec_curve] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `h:((1->num)->A)#((1->num)->A)`] EC_FEMBED_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) ((th:ecL->ecL) z)
      (th(ec_fembed(f:A ring,b1,b2,b3,b4,b6) h)) =
    th(ec_fembed(f,b1,b2,b3,b4,b6) g)`
  ASSUME_TAC THENL
   [FIRST_ASSUM((fun eq -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM eq]) o
      check (fun eq -> rand(concl eq) =
                       `ec_fembed(f:A ring,b1,b2,b3,b4,b6) g`)) THEN
    CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL o
      check (fun th' -> rand(concl th') = `th:ecL->ecL`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_ffield(f:A ring,b1,b2,b3,b4,b6)`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `th:ecL->ecL`; `z:ecL`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(th:ecL->ecL) z IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ec_ffield(f:A ring,b1,b2,b3,b4,b6)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "nz" (MP_TAC o SPEC `h:((1->num)->A)#((1->num)->A)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `NONE:(A#A)option`; `(th:ecL->ecL) z`;
                 `(th:ecL->ecL)(ec_fembed(f:A ring,b1,b2,b3,b4,b6) h)`]
    EC_FORD_MUL) THEN
  ASM_SIMP_TAC[ec_curve] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Velu isogenies are unramified: ord_P(phi^* z) = ord_(phi P)(z).           *)
(* ------------------------------------------------------------------------- *)

let VELU_PULL_ORD = prove
 (`!f a1 a2 a3 a4 a6:A g p z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
        ~(z = ring_0(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)))
        ==> ec_ford(f,a1,a2,a3,a4,a6) p
              (ec_velu_pull(f,a1,a2,a3,a4,a6) g z) =
            ec_ford(ec_velu(f,a1,a2,a3,a4,a6) g)
              (ec_velu_map(f,a1,a2,a3,a4,a6) g p) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_NONSINGULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p:(A#A)option`] VELU_MAP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `NONE:(A#A)option`] VELU_ORD) THEN
  ASM_REWRITE_TAC[CONJUNCT1 ec_curve] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_PULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_velu_pull(f,a1,a2,a3,a4,a6) g z IN
    ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `NONE:(A#A)option`; `p:(A#A)option`;
                 `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g z`]
    EC_FORD_TRANS) THEN
  ASM_REWRITE_TAC[CONJUNCT1 ec_curve; CONJUNCT1 ec_add] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p:(A#A)option`; `z:ecL`]
    VELU_PULL_TRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g p`] EC_FTRANS) THEN
  REWRITE_TAC[GSYM ec_velu] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ec_ftrans(ec_velu(f,a1,a2,a3,a4,a6) g)
      (ec_velu_map(f,a1,a2,a3,a4,a6) g p) z IN
    ring_carrier(ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)) /\
    ~(ec_ftrans(ec_velu(f,a1,a2,a3,a4,a6) g)
        (ec_velu_map(f,a1,a2,a3,a4,a6) g p) z =
      ring_0(ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
                   `ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
                   `ec_ftrans(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)
                      (ec_velu_map(f,a1,a2,a3,a4,a6) g p)`; `z:ecL`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_ftrans(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)
                    (ec_velu_map(f,a1,a2,a3,a4,a6) g p) z`]
    WVB_HOM_FORD_NONE) THEN
  REWRITE_TAC[GSYM ec_velu] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                 `NONE:(A#A)option`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g p`; `z:ecL`]
    EC_FORD_TRANS) THEN
  REWRITE_TAC[CONJUNCT1 ec_curve; CONJUNCT1 ec_add] THEN
  REWRITE_TAC[GSYM ec_velu] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pullback of Miller functions.                                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Counting in a subgroup: x q = a^-1 for exactly one q in g if a x is in    *)
(* g, and for none otherwise.                                                *)
(* ------------------------------------------------------------------------- *)

let WVC_GROUP_COUNT = prove
 (`!G g x a:A.
        g subgroup_of G /\ x IN group_carrier G /\ a IN group_carrier G
        ==> isum g (\q. if group_mul G x q = group_inv G a then &1 else &0) =
            (if group_mul G a x IN g then &1 else &0) /\
            isum g (\q. if group_mul G x q = group_id G then &1 else &0) =
            (if x IN g then &1 else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!q:A. q IN g ==> q IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:A. y IN group_carrier G
                      ==> (group_inv G y IN g <=> y IN g)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `g:A->bool`; `group_inv G (y:A)`]
        IN_SUBGROUP_INV) THEN
      ASM_SIMP_TAC[GROUP_INV_INV];
      MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `isum g (\q:A. if q = group_inv G (group_mul G a x) then &1 else &0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `q:A` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:A group`; `a:A`; `q:A`; `x:A`]
        (GROUP_RULE `group_mul G x q = group_inv G a <=>
                     q = group_inv G (group_mul G a x:A)`)) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
      REWRITE_TAC[ISUM_DELTA] THEN ASM_SIMP_TAC[GROUP_MUL]];
    TRANS_TAC EQ_TRANS
     `isum g (\q:A. if q = group_inv G x then &1 else &0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `q:A` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:A group`; `q:A`; `x:A`]
        (GROUP_RULE `group_mul G x q = group_id G <=>
                     q = group_inv G (x:A)`)) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
      REWRITE_TAC[ISUM_DELTA] THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The product of the translates of F_(-P) by G has order                    *)
(* n [P + X in G] - n [X in G] at X.                                         *)
(* ------------------------------------------------------------------------- *)

let WVC_PROD_MILLER = prove
 (`!f a1 a2 a3 a4 a6:A g n p.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE
        ==> ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) g
              (\q. ec_ftrans(f,a1,a2,a3,a4,a6) q
                     (ec_fmiller(f,a1,a2,a3,a4,a6)
                        (ec_neg(f,a1,a2,a3,a4,a6) p) n)) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) g
                (\q. ec_ftrans(f,a1,a2,a3,a4,a6) q
                       (ec_fmiller(f,a1,a2,a3,a4,a6)
                          (ec_neg(f,a1,a2,a3,a4,a6) p) n)) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            !x. ec_curve(f,a1,a2,a3,a4,a6) x
                ==> ec_ford(f,a1,a2,a3,a4,a6) x
                      (ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) g
                        (\q. ec_ftrans(f,a1,a2,a3,a4,a6) q
                               (ec_fmiller(f,a1,a2,a3,a4,a6)
                                  (ec_neg(f,a1,a2,a3,a4,a6) p) n))) =
                    &n * (if ec_add(f,a1,a2,a3,a4,a6) p x IN g
                          then &1 else &0) -
                    &n * (if x IN g then &1 else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p:(A#A)option`] EC_FMILLER_TORSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ord"))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`;
                 `ec_fmiller(f:A ring,a1,a2,a3,a4,a6)
                    (ec_neg(f,a1,a2,a3,a4,a6) p) n`] VMD_ORBIT_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)] THEN
    LABEL_TAC "prod" (CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
  X_GEN_TAC `x:(A#A)option` THEN DISCH_TAC THEN
  REMOVE_THEN "prod" (MP_TAC o SPEC `x:(A#A)option`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `isum g (\q. &n * (if ec_add(f:A ring,a1,a2,a3,a4,a6) x q =
                         ec_neg(f,a1,a2,a3,a4,a6) p then &1 else &0) -
                &n * (if ec_add(f:A ring,a1,a2,a3,a4,a6) x q = NONE
                      then &1 else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN REMOVE_THEN "ord" MATCH_MP_TAC THEN
    MATCH_MP_TAC EC_CURVE_ADD THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ISUM_SUB; ISUM_LMUL] THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `g:(A#A)option->bool`;
                 `x:(A#A)option`; `p:(A#A)option`] WVC_GROUP_COUNT) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN]; ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The Miller function of phi(P) on E/G has order                            *)
(* n [P + X in G] - n [X in G] at phi(X).                                    *)
(* ------------------------------------------------------------------------- *)

let WVC_VELU_MILLER = prove
 (`!f a1 a2 a3 a4 a6:A g n p.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE
        ==> ec_fmiller(ec_velu(f,a1,a2,a3,a4,a6) g)
              (ec_neg(ec_velu(f,a1,a2,a3,a4,a6) g)
                 (ec_velu_map(f,a1,a2,a3,a4,a6) g p)) n IN
            ring_carrier(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
            ~(ec_fmiller(ec_velu(f,a1,a2,a3,a4,a6) g)
                (ec_neg(ec_velu(f,a1,a2,a3,a4,a6) g)
                   (ec_velu_map(f,a1,a2,a3,a4,a6) g p)) n =
              ring_0(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g))) /\
            !x. ec_curve(f,a1,a2,a3,a4,a6) x
                ==> ec_ford(ec_velu(f,a1,a2,a3,a4,a6) g)
                      (ec_velu_map(f,a1,a2,a3,a4,a6) g x)
                      (ec_fmiller(ec_velu(f,a1,a2,a3,a4,a6) g)
                         (ec_neg(ec_velu(f,a1,a2,a3,a4,a6) g)
                            (ec_velu_map(f,a1,a2,a3,a4,a6) g p)) n) =
                    &n * (if ec_add(f,a1,a2,a3,a4,a6) p x IN g
                          then &1 else &0) -
                    &n * (if x IN g then &1 else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_NONSINGULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VME_VELU_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_MAP_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. ec_curve(f:A ring,a1,a2,a3,a4,a6) x
        ==> ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g)
                    (ec_velu_map(f,a1,a2,a3,a4,a6) g x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC VELU_MAP_CURVE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (ec_group(ec_velu(f:A ring,a1,a2,a3,a4,a6) g))
              (ec_velu_map(f,a1,a2,a3,a4,a6) g p) n = NONE`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`p:(A#A)option`; `n:num`] o
      MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                 `n:num`; `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g p`]
    EC_FMILLER_TORSION) THEN
  REWRITE_TAC[GSYM ec_velu] THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ord"))) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:(A#A)option` THEN DISCH_TAC THEN
  REMOVE_THEN "ord"
   (MP_TAC o SPEC `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g x`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g x =
     ec_neg(ec_velu(f,a1,a2,a3,a4,a6) g)
       (ec_velu_map(f,a1,a2,a3,a4,a6) g p) <=>
     ec_add(f,a1,a2,a3,a4,a6) p x IN g) /\
    (ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g x = NONE <=> x IN g)`
  (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC VELU_MAP_KERNEL THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g p`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g x`]
    VMD_ADD_EQ_NONE) THEN
  REWRITE_TAC[GSYM ec_velu] THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `ec_add(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)
      (ec_velu_map(f,a1,a2,a3,a4,a6) g p)
      (ec_velu_map(f,a1,a2,a3,a4,a6) g x) =
    ec_velu_map(f,a1,a2,a3,a4,a6) g (ec_add(f,a1,a2,a3,a4,a6) p x)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`p:(A#A)option`; `x:(A#A)option`] o
      MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN]; ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    MATCH_MP_TAC VELU_MAP_KERNEL THEN ASM_SIMP_TAC[EC_CURVE_ADD]]);;

(* ------------------------------------------------------------------------- *)
(* Both functions have the same orders everywhere (VELU_PULL_ORD).           *)
(* ------------------------------------------------------------------------- *)

let VELU_PULL_FMILLER = prove
 (`!f a1 a2 a3 a4 a6:A g n p.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE
        ==> ?c. c IN ring_carrier f /\ ~(c = ring_0 f) /\
                ec_velu_pull(f,a1,a2,a3,a4,a6) g
                  (ec_fmiller(ec_velu(f,a1,a2,a3,a4,a6) g)
                     (ec_neg(ec_velu(f,a1,a2,a3,a4,a6) g)
                        (ec_velu_map(f,a1,a2,a3,a4,a6) g p)) n) =
                ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))
                  (ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) g
                     (\q. ec_ftrans(f,a1,a2,a3,a4,a6) q
                            (ec_fmiller(f,a1,a2,a3,a4,a6)
                               (ec_neg(f,a1,a2,a3,a4,a6) p) n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `n:num`; `p:(A#A)option`]
    WVC_VELU_MILLER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ord'"))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `n:num`; `p:(A#A)option`]
    WVC_PROD_MILLER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ord"))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_PULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC EC_FORD_EQ THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    FIRST_ASSUM(MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] RING_MONOMORPHISM_EQ_0)) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `x:(A#A)option`;
                   `ec_fmiller(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)
                      (ec_neg(ec_velu(f,a1,a2,a3,a4,a6) g)
                         (ec_velu_map(f,a1,a2,a3,a4,a6) g p)) n`]
      VELU_PULL_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Weil pairing under a Velu isogeny.                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Cancellation in an integral domain.                                       *)
(* ------------------------------------------------------------------------- *)

let WVD_DOMAIN_CANCEL = prove
 (`!r k1 k2 c1 c2 n1 n2 m1 m2:A.
        ring_mul r k1 (ring_mul r (ring_mul r c2 n2) (ring_mul r c1 m1)) =
        ring_mul r (ring_mul r c1 n1) (ring_mul r c2 m2)
        ==> ring_mul r k2 (ring_mul r n2 m1) = ring_mul r n1 m2
            ==> integral_domain r /\
                k1 IN ring_carrier r /\ k2 IN ring_carrier r /\
                c1 IN ring_carrier r /\ c2 IN ring_carrier r /\
                n1 IN ring_carrier r /\ n2 IN ring_carrier r /\
                m1 IN ring_carrier r /\ m2 IN ring_carrier r /\
                ~(c1 = ring_0 r) /\ ~(c2 = ring_0 r) /\
                ~(n2 = ring_0 r) /\ ~(m1 = ring_0 r)
                ==> k1 = k2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `r:A ring` INTEGRAL_DOMAIN_MUL_RCANCEL) THEN
  EXISTS_TAC `ring_mul r (ring_mul r c1 c2) (ring_mul r n2 m1):A` THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Products of the translates of a function by the points of a finite set.   *)
(* ------------------------------------------------------------------------- *)

let WVD_FTRANS_FACTS = prove
 (`!f a1 a2 a3 a4 a6:A q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) q
        ==> ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                              ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_ftrans(f,a1,a2,a3,a4,a6) q) /\
            (!z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
                 ==> ec_ftrans(f,a1,a2,a3,a4,a6) q z IN
                     ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                     (ec_ftrans(f,a1,a2,a3,a4,a6) q z =
                      ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) <=>
                      z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))) /\
            (!z w. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                   w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
                   ==> ec_ftrans(f,a1,a2,a3,a4,a6) q
                         (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z w) =
                       ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                         (ec_ftrans(f,a1,a2,a3,a4,a6) q z)
                         (ec_ftrans(f,a1,a2,a3,a4,a6) q w)) /\
            (!c. c IN ring_carrier f
                 ==> ec_ftrans(f,a1,a2,a3,a4,a6) q
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:((((1->num)->A)#((1->num)->A))#
                  (((1->num)->A)#((1->num)->A))->bool)` THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_MONOMORPHISM_EQ_0 THEN
      ASM_REWRITE_TAC[ETA_AX]];
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_MUL)]);;

let WVD_FTRANS_PRODUCT = prove
 (`!f a1 a2 a3 a4 a6:A g p z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        FINITE g /\ (!q. q IN g ==> ec_curve(f,a1,a2,a3,a4,a6) q) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ec_ftrans(f,a1,a2,a3,a4,a6) p
              (ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) g
                 (\q. ec_ftrans(f,a1,a2,a3,a4,a6) q z)) =
            ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) g
              (\q. ec_ftrans(f,a1,a2,a3,a4,a6) q
                     (ec_ftrans(f,a1,a2,a3,a4,a6) p z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    WVD_FTRANS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(ec_ffield(f:A ring,a1,a2,a3,a4,a6),
                      ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_ftrans(f,a1,a2,a3,a4,a6) p)`
  (MP_TAC o ISPECL [`\q. ec_ftrans(f:A ring,a1,a2,a3,a4,a6) q z`;
                    `g:(A#A)option->bool`] o
   MATCH_MP RING_HOMOMORPHISM_PRODUCT)
  THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `q:(A#A)option` THEN
  DISCH_TAC THEN REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[EC_FTRANS_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC EC_ADD_SYM THEN
  ASM_SIMP_TAC[]);;

let WVD_PRODUCT_MUL = prove
 (`!f a1 a2 a3 a4 a6:A g z w.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        FINITE g /\ (!q. q IN g ==> ec_curve(f,a1,a2,a3,a4,a6) q) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) g
              (\q. ec_ftrans(f,a1,a2,a3,a4,a6) q
                     (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z w)) =
            ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) g
                 (\q. ec_ftrans(f,a1,a2,a3,a4,a6) q z))
              (ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) g
                 (\q. ec_ftrans(f,a1,a2,a3,a4,a6) q w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    WVD_FTRANS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_product (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) g
      (\q. ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
             (ec_ftrans(f,a1,a2,a3,a4,a6) q z)
             (ec_ftrans(f,a1,a2,a3,a4,a6) q w))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `q:(A#A)option` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `\q. ec_ftrans(f:A ring,a1,a2,a3,a4,a6) q z`;
                   `\q. ec_ftrans(f:A ring,a1,a2,a3,a4,a6) q w`;
                   `g:(A#A)option->bool`] RING_PRODUCT_MUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[]]);;

let WVD_PRODUCT_FPOLY = prove
 (`!f a1 a2 a3 a4 a6:A g c z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        FINITE g /\ (!q. q IN g ==> ec_curve(f,a1,a2,a3,a4,a6) q) /\
        c IN ring_carrier f /\ z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) g
              (\q. ec_ftrans(f,a1,a2,a3,a4,a6) q
                     (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) z)) =
            ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6)
                 (poly_const f (ring_pow f c (CARD g))))
              (ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) g
                 (\q. ec_ftrans(f,a1,a2,a3,a4,a6) q z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
                 `z:((((1->num)->A)#((1->num)->A))#
                     (((1->num)->A)#((1->num)->A))->bool)`]
    WVD_PRODUCT_MUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    WVD_FTRANS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_product (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) g
      (\q:(A#A)option. ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `q:(A#A)option` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_PRODUCT_CONST]] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`c:A`; `CARD(g:(A#A)option->bool)`] o
    MATCH_MP RING_HOMOMORPHISM_POW o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* phi_G maps E[n] into E/G[n].                                              *)
(* ------------------------------------------------------------------------- *)

let WVD_VELU_MAP_TORS = prove
 (`!f a1 a2 a3 a4 a6:A g n p.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE
        ==> ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g)
              (ec_velu_map(f,a1,a2,a3,a4,a6) g p) /\
            group_pow (ec_group(ec_velu(f,a1,a2,a3,a4,a6) g))
              (ec_velu_map(f,a1,a2,a3,a4,a6) g p) n = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VELU_MAP_CURVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_MAP_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`p:(A#A)option`; `n:num`] o
    MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[ec_velu_map]);;

(* ------------------------------------------------------------------------- *)
(* The Weil identity on E, multiplied over the translates by points of g.    *)
(* ------------------------------------------------------------------------- *)

let WVD_NORM_WEIL = prove
 (`!f a1 a2 a3 a4 a6:A g n p1 p2.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        FINITE g /\ (!q. q IN g ==> ec_curve(f,a1,a2,a3,a4,a6) q) /\
        ec_curve(f,a1,a2,a3,a4,a6) p1 /\ ec_curve(f,a1,a2,a3,a4,a6) p2 /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p1 n = NONE /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p2 n = NONE
        ==> ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6)
                 (poly_const f
                    (ring_pow f (ec_weil(f,a1,a2,a3,a4,a6) n p1 p2) (CARD g))))
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) g
                    (\q. ec_ftrans(f,a1,a2,a3,a4,a6) q
                           (ec_fmiller(f,a1,a2,a3,a4,a6)
                              (ec_neg(f,a1,a2,a3,a4,a6) p2) n)))
                 (ec_ftrans(f,a1,a2,a3,a4,a6) p2
                    (ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) g
                       (\q. ec_ftrans(f,a1,a2,a3,a4,a6) q
                              (ec_fmiller(f,a1,a2,a3,a4,a6)
                                 (ec_neg(f,a1,a2,a3,a4,a6) p1) n))))) =
            ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) g
                 (\q. ec_ftrans(f,a1,a2,a3,a4,a6) q
                        (ec_fmiller(f,a1,a2,a3,a4,a6)
                           (ec_neg(f,a1,a2,a3,a4,a6) p1) n)))
              (ec_ftrans(f,a1,a2,a3,a4,a6) p1
                 (ring_product (ec_ffield(f,a1,a2,a3,a4,a6)) g
                    (\q. ec_ftrans(f,a1,a2,a3,a4,a6) q
                           (ec_fmiller(f,a1,a2,a3,a4,a6)
                              (ec_neg(f,a1,a2,a3,a4,a6) p2) n))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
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
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC o CONJUNCT1))) THEN
  ASM_SIMP_TAC[WVD_FTRANS_PRODUCT] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p1:(A#A)option`; `p2:(A#A)option`] EC_WEIL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `\z. ring_product (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) g
          (\q. ec_ftrans(f,a1,a2,a3,a4,a6) q z)`) THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[WVD_PRODUCT_FPOLY; RING_MUL] THEN
  ASM_SIMP_TAC[WVD_PRODUCT_MUL; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The Weil pairing under a Velu isogeny: e'(phi P, phi Q) = e(P,Q)^#G.      *)
(* ------------------------------------------------------------------------- *)

let EC_WEIL_VELU = prove
 (`!f a1 a2 a3 a4 a6:A g n p1 p2.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p1 /\ ec_curve(f,a1,a2,a3,a4,a6) p2 /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p1 n = NONE /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p2 n = NONE
        ==> ec_weil(ec_velu(f,a1,a2,a3,a4,a6) g) n
              (ec_velu_map(f,a1,a2,a3,a4,a6) g p1)
              (ec_velu_map(f,a1,a2,a3,a4,a6) g p2) =
            ring_pow f (ec_weil(f,a1,a2,a3,a4,a6) n p1 p2) (CARD g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_NONSINGULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `n:num`; `p1:(A#A)option`]
    WVD_VELU_MAP_TORS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `n:num`; `p2:(A#A)option`]
    WVD_VELU_MAP_TORS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`]
    EC_FKAPPA_CLAUSES) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`; `n:num`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g p1`]
    EC_FMILLER_TORSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`; `n:num`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g p2`]
    EC_FMILLER_TORSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`; `n:num`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g p1`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g p2`]
    EC_FMILLER_TRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`; `n:num`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g p2`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g p1`]
    EC_FMILLER_TRANS) THEN
  REWRITE_TAC[GSYM ec_velu] THEN ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC o CONJUNCT1))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`; `n:num`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g p1`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g p2`] EC_WEIL) THEN
  REWRITE_TAC[GSYM ec_velu] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_PULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)
   (ASSUME_TAC o CONJUNCT1)) THEN
  DISCH_THEN(MP_TAC o AP_TERM `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g`) THEN
  FIRST_ASSUM((fun th -> ASM_SIMP_TAC[RING_MUL;
    MATCH_MP RING_HOMOMORPHISM_MUL th]) o
    check (fun th -> rand(concl th) =
                     `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g`)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p2:(A#A)option`;
                 `ec_fmiller(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)
                    (ec_neg(ec_velu(f,a1,a2,a3,a4,a6) g)
                       (ec_velu_map(f,a1,a2,a3,a4,a6) g p1)) n`]
    VELU_PULL_TRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p1:(A#A)option`;
                 `ec_fmiller(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)
                    (ec_neg(ec_velu(f,a1,a2,a3,a4,a6) g)
                       (ec_velu_map(f,a1,a2,a3,a4,a6) g p2)) n`]
    VELU_PULL_TRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `n:num`; `p1:(A#A)option`]
    VELU_PULL_FMILLER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `n:num`; `p2:(A#A)option`]
    VELU_PULL_FMILLER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    WVD_FTRANS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[RING_PRODUCT] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p1:(A#A)option`; `p2:(A#A)option`] EC_WEIL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `n:num`; `p1:(A#A)option`;
                 `p2:(A#A)option`] WVD_NORM_WEIL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th2 -> DISCH_THEN(fun th1 ->
    MP_TAC(MATCH_MP (MATCH_MP WVD_DOMAIN_CANCEL th1) th2))) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FFIELD_BASICS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN o
      CONJUNCT1) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `n:num`; `p1:(A#A)option`] EC_FMILLER_TORSION) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `n:num`; `p2:(A#A)option`] EC_FMILLER_TORSION) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o CONJUNCT1))) THEN
    ASM_SIMP_TAC[RING_PRODUCT; RING_POW; VNS_KAPPA_NZ;
                 VMD_ORBIT_PRODUCT];
    ASM_SIMP_TAC[EC_FKAPPA_CLAUSES; RING_POW]]);;

(* ------------------------------------------------------------------------- *)
(* The Weil pairing under changes of variables.                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Field homomorphisms commute with changes of variables, on the curve       *)
(* coefficients and on points.                                               *)
(* ------------------------------------------------------------------------- *)

let WVF_COV_HOM = prove
 (`!f (l:B ring) (h:A->B) a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        field f /\ ring_homomorphism(f,l) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\
        ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) = (f,b1,b2,b3,b4,b6)
        ==> ec_cov(l,h a1,h a2,h a3,h a4,h a6) (h u,h r,h s,h t) =
            (l,h b1,h b2,h b3,h b4,h b6)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ec_cov; PAIR_EQ] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th))))) THEN
  FIND_ASSUM (fun fth -> FIND_ASSUM (fun hth ->
    CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV fth hth)))
    `ring_homomorphism(f,l) (h:A->B)`) `field(f:A ring)` THEN
  REWRITE_TAC[]);;

let WVF_COV_POINT_HOM = prove
 (`!f (l:B ring) (h:A->B) a1 a2 a3 a4 a6 u r s t p.
        field f /\ ring_homomorphism(f,l) h /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_map h (ec_cov_point f (u,r,s,t) p) =
            ec_cov_point l (h u,h r,h s,h t) (ec_map h p)`,
  REPLICATE_TAC 12 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point; ec_map;
              ec_curve] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  FIND_ASSUM (fun fth -> FIND_ASSUM (fun hth ->
    CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV fth hth)))
    `ring_homomorphism(f,l) (h:A->B)`) `field(f:A ring)` THEN
  REWRITE_TAC[]);;

(* A ring identity used for y'. *)

let WVF_RING_SUB_SUB = prove
 (`!r y a b:B.
        y IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_sub r (ring_sub r y a) b = ring_sub r y (ring_add r a b)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The change of variables of the generic point: x' = (x - r)/u^2 and        *)
(* y' = (y - s(x - r) - t)/u^3 are nonzero, of orders -2 and -3 at O.        *)
(* ------------------------------------------------------------------------- *)

let WVF_COV_GENERIC = prove
 (`!f a1 a2 a3 a4 a6 u r s t:A x y.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_covs f /\
        ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
          (ec_generic(f,a1,a2,a3,a4,a6)) = SOME(x,y)
        ==> x IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            y IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(x = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ~(y = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) NONE x = --(&2) /\
            ec_ford(f,a1,a2,a3,a4,a6) NONE y = --(&3)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_EC_COVS; ec_generic; ec_cov_point; option_INJ; PAIR_EQ] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ec_curve(f:A ring,a1,a2,a3,a4,a6) NONE` ASSUME_TAC THENL
   [REWRITE_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FORD_GENERIC_NONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* The generic coordinates are nonzero. *)
  SUBGOAL_THEN
   `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ~(ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f) =
      ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
    ~(ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f) =
      ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC; ALL_TAC] THEN
    W(fun (asl,w) -> MP_TAC(ISPECL
     [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
      `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`; rand(lhand(rand w))]
     RING_MONOMORPHISM_EQ_0)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `ec_wdeg (f:A ring)`) THEN
    ASM_SIMP_TAC[EC_WDEG_CLAUSES; EC_WDEG_0_1] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  (* Constants. *)
  SUBGOAL_THEN
   `!c. c IN ring_carrier f /\ ~(c = ring_0 f)
        ==> ~(ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) NONE
              (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)) = &0`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                     `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
                     `c:A`] RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[EC_FORD_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_pow (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f u)) n IN
        ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(ring_pow (ec_ffield(f,a1,a2,a3,a4,a6))
            (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f u)) n =
          ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ec_ford(f,a1,a2,a3,a4,a6) NONE
          (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6))
            (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f u)) n) = &0`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0] THEN
    ASM_SIMP_TAC[EC_FORD_POW; INT_MUL_RZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `(a1 /\ b1 /\ c1) /\ (a2 /\ b2 /\ c2)
    ==> a1 /\ a2 /\ b1 /\ b2 /\ c1 /\ c2`) THEN
  CONJ_TAC THENL
   [(* The x-coordinate. *)
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`;
                   `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`; `r:A`]
      VNS_FORD_SUB_LT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [INT_ARITH_TAC; STRIP_TAC] THEN
    ASM_SIMP_TAC[RING_DIV; RING_SUB; FIELD_DIV_EQ_0; EC_FORD_DIV] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  (* The y-coordinate. *)
  SUBGOAL_THEN
   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_var f one) =
    ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)`
  ASSUME_TAC THENL [REWRITE_TAC[ec_fpoly; ec_X]; ALL_TAC] THEN
  ABBREV_TAC
   `q = poly_add f (poly_mul f (poly_const f s)
                     (poly_sub f (poly_var f one) (poly_const f r)))
                   (poly_const f (t:A))` THEN
  SUBGOAL_THEN `q IN ring_carrier(poly_ring (f:A ring) (:1))` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR;
                 RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_MUL;
                 RING_POLYNOMIAL_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg f (q:(1->num)->A) <= 1` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN
    MP_TAC(ISPECL [`f:A ring`;
                   `poly_mul f (poly_const f s)
                     (poly_sub f (poly_var f one) (poly_const f r)):
                    (1->num)->A`;
                   `poly_const f t:(1->num)->A`] POLY_DEG_ADD_LE) THEN
    MP_TAC(ISPECL [`f:A ring`; `poly_const f s:(1->num)->A`;
                   `poly_sub f (poly_var f one) (poly_const f r):
                    (1->num)->A`] POLY_DEG_MUL_LE) THEN
    MP_TAC(ISPECL [`f:A ring`; `one`; `r:A`] POLY_DEG_VAR_MINUS_A) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR;
                 RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_MUL;
                 POLY_DEG_CONST; FIELD_IMP_NONTRIVIAL_RING] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) q IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
     (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
       (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s))
         (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
           (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r)))))
     (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t)) =
    ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
     (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
     (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) q)`
  SUBST1_TAC THENL
   [W(fun (asl,w) ->
      let l = lhs w in
      let a = rand(lhand l) and b = rand l and yy = lhand(lhand l) in
      MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; yy; a; b]
        WVF_RING_SUB_SUB)) THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN EXPAND_TAC "q" THEN REWRITE_TAC[POLY_CLAUSES] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      check (fun th ->
        rand(concl th) = `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`)) THEN
    FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_SUB th;
                   RING_ADD; RING_MUL; RING_SUB; POLY_CONST; POLY_VAR_UNIV]) o
      check (fun th ->
        rand(concl th) = `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)` &&
        fst(dest_const(fst(strip_comb(concl th)))) = "ring_homomorphism"));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
       (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) q) =
      ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
    ec_ford(f,a1,a2,a3,a4,a6) NONE
      (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
       (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) q)) = --(&3)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `(q:(1->num)->A) = poly_0 f` THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o
        MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o check (fun th ->
        rand(concl th) = `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`)) THEN
      ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_SUB_RZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ec_fpoly(f:A ring,a1,a2,a3,a4,a6) q =
        ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
      ec_ford(f,a1,a2,a3,a4,a6) NONE (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) q) =
      --(&(2 * poly_deg f q))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `q:(1->num)->A`] EC_FORD_FPOLY_NONE) THEN
      MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                     `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                     `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`; `q:(1->num)->A`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
      REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`;
                   `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`;
                   `ring_neg (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) q)`]
      EC_FORD_ADD_LT) THEN
    ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0; EC_FORD_NEG; GSYM ring_sub] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `poly_deg f (q:(1->num)->A) <= 1` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_DIV; RING_SUB; FIELD_DIV_EQ_0; EC_FORD_DIV] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The substitution theta: F(E2) -> F(E) for E2 = ec_cov E (u,r,s,t), a      *)
(* monomorphism fixing constants that sends the generic point of E2 to the   *)
(* image of the generic point of E under the change of variables over F(E). *)
(* ------------------------------------------------------------------------- *)

let WVF_THETA_EXISTS = prove
 (`!f a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_covs f /\
        ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) = (f,b1,b2,b3,b4,b6) /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f
        ==> ?th. ring_monomorphism(ec_ffield(f,b1,b2,b3,b4,b6),
                                   ec_ffield(f,a1,a2,a3,a4,a6)) th /\
                 (!c. c IN ring_carrier f
                      ==> th(ec_fpoly(f,b1,b2,b3,b4,b6) (poly_const f c)) =
                          ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
                 ec_map th (ec_generic(f,b1,b2,b3,b4,b6)) =
                 ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                    ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                    ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                    ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                   (ec_generic(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_EC_COVS]) THEN
  SUBGOAL_THEN `ec_curve(f:A ring,a1,a2,a3,a4,a6) NONE` ASSUME_TAC THENL
   [REWRITE_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?x y. ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
            (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
            (ec_generic(f:A ring,a1,a2,a3,a4,a6)) = SOME(x,y)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_generic; ec_cov_point; option_INJ; PAIR_EQ] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `x:ecL`; `y:ecL`]
    WVF_COV_GENERIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* The point (x,y) lies on E2 over F(E). *)
  SUBGOAL_THEN
   `ec_curve(ec_ffield(f,a1,a2,a3,a4,a6),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b1),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b2),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b3),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b4),
             ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f b6))
            (SOME(x,y))`
  ASSUME_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
      `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
      `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] WVF_COV_HOM)) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `SOME(x:ecL,y:ecL)`)) THEN
    MATCH_MP_TAC EC_COV_CURVE THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                     `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
                     `u:A`] RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[ec_generic] THEN MATCH_MP_TAC EC_GENERIC_POINT THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* x is transcendental over f. *)
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring f (:1)) /\
        ~(p = ring_0(poly_ring f (:1)))
        ==> ~(ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f:A ring,a1,a2,a3,a4,a6)) p x =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DLA_RATFUN_EVAL_NONZERO THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`; `x:ecL`; `c:A`] VNS_FORD_SUB_LT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [INT_ARITH_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`;
    `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `x:ecL`; `y:ecL`]
   ECFSUBST_EXTEND) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `th:ecL->ecL` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`; `x:ecL`]
    RATFUN_EVAL) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ec_fpoly] THEN
    ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER; POLY_CONST; POLY_0_1_IN_RING] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; EC_FCOEFF_IN];
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `SOME(x:ecL,y:ecL)`)) THEN
    REWRITE_TAC[ec_generic; ec_map; option_INJ; PAIR_EQ; ec_X; ec_Y] THEN
    ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER; POLY_CONST; POLY_VAR_UNIV;
                 POLY_0_1_IN_RING] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_LID; RING_ADD_RZERO;
                 RING_ADD_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* theta commutes with translations: theta o tau'_(cov P) = tau_P o theta.   *)
(* ------------------------------------------------------------------------- *)

let WVF_THETA_FTRANS = prove
 (`!f a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6:A th p z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_covs f /\
        ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) = (f,b1,b2,b3,b4,b6) /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        ~(ec_disc(f,b1,b2,b3,b4,b6) = ring_0 f) /\
        ring_monomorphism(ec_ffield(f,b1,b2,b3,b4,b6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) th /\
        (!c. c IN ring_carrier f
             ==> th(ec_fpoly(f,b1,b2,b3,b4,b6) (poly_const f c)) =
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
        ec_map th (ec_generic(f,b1,b2,b3,b4,b6)) =
        ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
          (ec_generic(f,a1,a2,a3,a4,a6)) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,b1,b2,b3,b4,b6))
        ==> th(ec_ftrans(f,b1,b2,b3,b4,b6) (ec_cov_point f (u,r,s,t) p) z) =
            ec_ftrans(f,a1,a2,a3,a4,a6) p (th z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_EC_COVS]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC `q = ec_cov_point f (u,r,s,t) (p:(A#A)option)` THEN
  SUBGOAL_THEN `ec_curve(f:A ring,b1,b2,b3,b4,b6) q` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN
    UNDISCH_TAC
     `ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) = (f:A ring,b1,b2,b3,b4,b6)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC EC_COV_CURVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `q:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    ECFTRANS_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* The change of variables over F(E) goes from E to E2. *)
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
    `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] WVF_COV_HOM)) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f u) =
      ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
                   `u:A`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))
            (ec_generic(f,a1,a2,a3,a4,a6)) /\
    ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))
            (ec_fconst(f,a1,a2,a3,a4,a6) p)`
  MP_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ec_fcurve; ec_generic] THEN
      MATCH_MP_TAC EC_GENERIC_POINT THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_FCONST) THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[ec_fcurve] THEN STRIP_TAC] THEN
  (* The two sides as points of E2 over F(E). *)
  SUBGOAL_THEN
   `ec_map (ec_ftrans(f,a1,a2,a3,a4,a6) p)
     (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
       (ec_generic(f,a1,a2,a3,a4,a6))) =
    ec_add(ec_ffield(f,a1,a2,a3,a4,a6),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b1),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b2),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b3),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b4),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b6))
     (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
       (ec_generic(f,a1,a2,a3,a4,a6)))
     (ec_map (\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)) q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a2)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a4)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a6)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f u)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f r)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f s)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f t)`;
      `ec_generic(f:A ring,a1,a2,a3,a4,a6)`] WVF_COV_POINT_HOM) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FCURVE_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `ec_map (ec_ftrans(f,a1,a2,a3,a4,a6) p) (ec_generic(f,a1,a2,a3,a4,a6)) =
      group_mul (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
                (ec_generic(f,a1,a2,a3,a4,a6))
                (ec_fconst(f,a1,a2,a3,a4,a6) p)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ec_fcurve] THEN
    MP_TAC(ISPECL
     [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a2)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a4)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a6)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f u)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f r)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f s)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f t)`;
      `ec_generic(f:A ring,a1,a2,a3,a4,a6)`;
      `ec_fconst(f:A ring,a1,a2,a3,a4,a6) p`] EC_COV_ADD) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[ec_fconst] THEN EXPAND_TAC "q" THEN
    MP_TAC(BETA_RULE(ISPECL
     [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
      `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
      `p:(A#A)option`] WVF_COV_POINT_HOM)) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_map (th:ecL->ecL)
     (group_mul (ec_group(ec_fcurve(f:A ring,b1,b2,b3,b4,b6)))
       (ec_generic(f,b1,b2,b3,b4,b6)) (ec_fconst(f,b1,b2,b3,b4,b6) q)) =
    ec_add(ec_ffield(f,a1,a2,a3,a4,a6),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b1),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b2),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b3),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b4),
           ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b6))
     (ec_map th (ec_generic(f,b1,b2,b3,b4,b6)))
     (ec_map (\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)) q)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_fcurve] THEN RULE_ASSUM_TAC(REWRITE_RULE[ec_fcurve]) THEN
    MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      EC_FCURVE_GROUP) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_fcurve] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`ec_ffield(f:A ring,b1,b2,b3,b4,b6)`;
      `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `th:ecL->ecL`;
      `ec_fpoly(f:A ring,b1,b2,b3,b4,b6) (poly_const f b1)`;
      `ec_fpoly(f:A ring,b1,b2,b3,b4,b6) (poly_const f b2)`;
      `ec_fpoly(f:A ring,b1,b2,b3,b4,b6) (poly_const f b3)`;
      `ec_fpoly(f:A ring,b1,b2,b3,b4,b6) (poly_const f b4)`;
      `ec_fpoly(f:A ring,b1,b2,b3,b4,b6) (poly_const f b6)`]
     EC_MAP_GROUP_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f b1)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f b2)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f b3)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f b4)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f b6)`] EC_GROUP) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN AP_TERM_TAC THEN
    REWRITE_TAC[ec_fconst; EC_MAP_COMPOSE] THEN
    MATCH_MP_TAC EC_MAP_EQ_CURVE THEN
    MAP_EVERY EXISTS_TAC
     [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  (* Compare the two homomorphisms on the generators of F(E2). *)
  SUBGOAL_THEN
   `ec_map ((th:ecL->ecL) o ec_ftrans(f,b1,b2,b3,b4,b6) q)
           (ec_generic(f,b1,b2,b3,b4,b6)) =
    ec_map (ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p o th)
           (ec_generic(f,b1,b2,b3,b4,b6))`
  MP_TAC THENL
   [REWRITE_TAC[GSYM EC_MAP_COMPOSE] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ec_generic; ec_map; option_INJ; PAIR_EQ; o_THM] THEN
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
    `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `(th:ecL->ecL) o ec_ftrans(f,b1,b2,b3,b4,b6) q`;
    `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p o (th:ecL->ecL)`; `z:ecL`]
   DLA_FFIELD_HOM_EQ) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ec_ffield(f:A ring,b1,b2,b3,b4,b6)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* theta preserves orders: ord_P(theta z) = ord_(cov P)(z).                  *)
(* ------------------------------------------------------------------------- *)

let WVF_THETA = prove
 (`!f a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_covs f /\
        ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) = (f,b1,b2,b3,b4,b6) /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        ~(ec_disc(f,b1,b2,b3,b4,b6) = ring_0 f)
        ==> ?th. ring_monomorphism(ec_ffield(f,b1,b2,b3,b4,b6),
                                   ec_ffield(f,a1,a2,a3,a4,a6)) th /\
                 (!c. c IN ring_carrier f
                      ==> th(ec_fpoly(f,b1,b2,b3,b4,b6) (poly_const f c)) =
                          ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
                 (!p z. ec_curve(f,a1,a2,a3,a4,a6) p /\
                        z IN ring_carrier(ec_ffield(f,b1,b2,b3,b4,b6))
                        ==> th(ec_ftrans(f,b1,b2,b3,b4,b6)
                                 (ec_cov_point f (u,r,s,t) p) z) =
                            ec_ftrans(f,a1,a2,a3,a4,a6) p (th z)) /\
                 (!p z. ec_curve(f,a1,a2,a3,a4,a6) p /\
                        z IN ring_carrier(ec_ffield(f,b1,b2,b3,b4,b6)) /\
                        ~(z = ring_0(ec_ffield(f,b1,b2,b3,b4,b6)))
                        ==> ec_ford(f,a1,a2,a3,a4,a6) p (th z) =
                            ec_ford(f,b1,b2,b3,b4,b6)
                              (ec_cov_point f (u,r,s,t) p) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_EC_COVS]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] WVF_THETA_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `th:ecL->ecL` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p z. ec_curve(f,a1,a2,a3,a4,a6) p /\
          z IN ring_carrier(ec_ffield(f,b1,b2,b3,b4,b6))
          ==> (th:ecL->ecL)(ec_ftrans(f,b1,b2,b3,b4,b6)
                              (ec_cov_point f (u,r,s,t) p) z) =
              ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p (th z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC WVF_THETA_FTRANS THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  (* The images of x2 and y2 have orders -2 and -3 at O. *)
  SUBGOAL_THEN
   `?x y. ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
            (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
            (ec_generic(f:A ring,a1,a2,a3,a4,a6)) = SOME(x,y)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_generic; ec_cov_point; option_INJ; PAIR_EQ] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `x:ecL`; `y:ecL`]
    WVF_COV_GENERIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(th:ecL->ecL)(ec_fembed(f,b1,b2,b3,b4,b6) (ec_X f)) = x /\
    (th:ecL->ecL)(ec_fembed(f:A ring,b1,b2,b3,b4,b6) (ec_Y f)) = y`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_map (th:ecL->ecL) (ec_generic(f:A ring,b1,b2,b3,b4,b6)) =
      ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
        (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
         ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
         ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
         ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
        (ec_generic(f,a1,a2,a3,a4,a6))` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ec_generic; ec_map; option_INJ; PAIR_EQ];
    ALL_TAC] THEN
  (* Reduce to O by translation. *)
  MAP_EVERY X_GEN_TAC [`p:(A#A)option`; `z:ecL`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_curve(f:A ring,b1,b2,b3,b4,b6) (ec_cov_point f (u,r,s,t) p)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) = (f:A ring,b1,b2,b3,b4,b6)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC EC_COV_CURVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_curve(f:A ring,a1,a2,a3,a4,a6) NONE /\
                ec_curve(f:A ring,b1,b2,b3,b4,b6) NONE`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `ec_cov_point f (u,r,s,t) (p:(A#A)option)`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ec_ftrans(f:A ring,b1,b2,b3,b4,b6) (ec_cov_point f (u,r,s,t) p) z IN
    ring_carrier(ec_ffield(f,b1,b2,b3,b4,b6)) /\
    ~(ec_ftrans(f:A ring,b1,b2,b3,b4,b6) (ec_cov_point f (u,r,s,t) p) z =
      ring_0(ec_ffield(f,b1,b2,b3,b4,b6))) /\
    (th:ecL->ecL) z IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `NONE:(A#A)option`; `p:(A#A)option`; `(th:ecL->ecL) z`]
    EC_FORD_TRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `NONE:(A#A)option`;
                 `ec_cov_point f (u,r,s,t) (p:(A#A)option)`;
                 `z:ecL`] EC_FORD_TRANS) THEN
  ASM_REWRITE_TAC[CONJUNCT1 ec_add] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  SUBGOAL_THEN
   `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p ((th:ecL->ecL) z) =
    th(ec_ftrans(f,b1,b2,b3,b4,b6) (ec_cov_point f (u,r,s,t) p) z)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC WVB_HOM_FORD_NONE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Points under a change of variables, and the Weil pairing.                 *)
(* ------------------------------------------------------------------------- *)

let WVF_COV_POINTS = prove
 (`!f a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_covs f /\
        ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) = (f,b1,b2,b3,b4,b6)
        ==> (!p. ec_curve(f,a1,a2,a3,a4,a6) p
                 ==> ec_curve(f,b1,b2,b3,b4,b6)
                       (ec_cov_point f (u,r,s,t) p)) /\
            (!p q. ec_curve(f,a1,a2,a3,a4,a6) p /\
                   ec_curve(f,a1,a2,a3,a4,a6) q
                   ==> (ec_cov_point f (u,r,s,t) p =
                        ec_cov_point f (u,r,s,t) q <=> p = q)) /\
            (!p. ec_cov_point f (u,r,s,t) p = NONE <=> p = NONE) /\
            (!p. ec_curve(f,a1,a2,a3,a4,a6) p
                 ==> ec_neg(f,b1,b2,b3,b4,b6) (ec_cov_point f (u,r,s,t) p) =
                     ec_cov_point f (u,r,s,t) (ec_neg(f,a1,a2,a3,a4,a6) p)) /\
            (!p n. ec_curve(f,a1,a2,a3,a4,a6) p
                   ==> group_pow (ec_group(f,b1,b2,b3,b4,b6))
                         (ec_cov_point f (u,r,s,t) p) n =
                       ec_cov_point f (u,r,s,t)
                         (group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_EC_COVS]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_GROUP_ISOMORPHISM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_NEG) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_CURVE) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN EQ_TAC THENL [DISCH_TAC; SIMP_TAC[]] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
      check (fun thm -> fst(dest_const(fst(strip_comb(concl thm)))) =
                        "group_isomorphism")) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN];
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point;
                option_DISTINCT];
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW o
      MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[IN]]);;

let WVF_MONO_NONZERO = prove
 (`!(h:B->C) k k' z.
        ring_monomorphism(k,k') h /\ z IN ring_carrier k /\
        ~(z = ring_0 k)
        ==> h z IN ring_carrier k' /\ ~(h z = ring_0 k')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `k':C ring`; `h:B->C`; `z:B`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:B ring` THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let EC_WEIL_COV = prove
 (`!f a1 a2 a3 a4 a6:A u r s t n p1 p2.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_covs f /\
        ec_curve(f,a1,a2,a3,a4,a6) p1 /\ ec_curve(f,a1,a2,a3,a4,a6) p2 /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p1 n = NONE /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p2 n = NONE
        ==> ec_weil(ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t)) n
              (ec_cov_point f (u,r,s,t) p1) (ec_cov_point f (u,r,s,t) p2) =
            ec_weil(f,a1,a2,a3,a4,a6) n p1 p2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_EC_COVS]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:A` (X_CHOOSE_THEN `b2:A` (X_CHOOSE_THEN `b3:A`
   (X_CHOOSE_THEN `b4:A` (X_CHOOSE_THEN `b6:A` STRIP_ASSUME_TAC))))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] EC_COV_DISC_NZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] WVF_COV_POINTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] WVF_THETA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `th:ecL->ecL` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun thm -> rand(concl thm) = `th:ecL->ecL`)) THEN
  (* The points on E2. *)
  SUBGOAL_THEN
   `ec_curve(f:A ring,b1,b2,b3,b4,b6) (ec_cov_point f (u,r,s,t) p1) /\
    ec_curve(f:A ring,b1,b2,b3,b4,b6) (ec_cov_point f (u,r,s,t) p2) /\
    group_pow (ec_group(f:A ring,b1,b2,b3,b4,b6))
      (ec_cov_point f (u,r,s,t) p1) n = NONE /\
    group_pow (ec_group(f:A ring,b1,b2,b3,b4,b6))
      (ec_cov_point f (u,r,s,t) p2) n = NONE`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN REWRITE_TAC[ec_cov_point]; ALL_TAC] THEN
  (* The Weil identity on E2, and Miller functions on E2. *)
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `n:num`; `ec_cov_point f (u,r,s,t) (p1:(A#A)option)`;
                 `ec_cov_point f (u,r,s,t) (p2:(A#A)option)`] EC_WEIL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "w2"))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p1:(A#A)option`; `p2:(A#A)option`] EC_WEIL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `n:num`; `ec_cov_point f (u,r,s,t) (p1:(A#A)option)`]
    EC_FMILLER_TORSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `n:num`; `ec_cov_point f (u,r,s,t) (p2:(A#A)option)`]
    EC_FMILLER_TORSION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `F1 = ec_fmiller(f:A ring,b1,b2,b3,b4,b6)
           (ec_neg(f,b1,b2,b3,b4,b6) (ec_cov_point f (u,r,s,t) p1)) n` THEN
  ABBREV_TAC
   `F2 = ec_fmiller(f:A ring,b1,b2,b3,b4,b6)
           (ec_neg(f,b1,b2,b3,b4,b6) (ec_cov_point f (u,r,s,t) p2)) n` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d2"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d1"))) THEN
  (* Translations on E2 and E, and the constants. *)
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `ec_cov_point f (u,r,s,t) (p1:(A#A)option)`] EC_FTRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `ec_cov_point f (u,r,s,t) (p2:(A#A)option)`] EC_FTRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p1:(A#A)option`] EC_FTRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p2:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  (* Carrier and nonzero facts. *)
  MP_TAC(ISPECL [`th:ecL->ecL`; `ec_ffield(f:A ring,b1,b2,b3,b4,b6)`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `F1:ecL`]
    WVF_MONO_NONZERO) THEN
  MP_TAC(ISPECL [`th:ecL->ecL`; `ec_ffield(f:A ring,b1,b2,b3,b4,b6)`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `F2:ecL`]
    WVF_MONO_NONZERO) THEN
  MP_TAC(ISPECL [`ec_ftrans(f:A ring,b1,b2,b3,b4,b6)
                    (ec_cov_point f (u,r,s,t) p2)`;
                 `ec_ffield(f:A ring,b1,b2,b3,b4,b6)`;
                 `ec_ffield(f:A ring,b1,b2,b3,b4,b6)`; `F1:ecL`]
    WVF_MONO_NONZERO) THEN
  MP_TAC(ISPECL [`ec_ftrans(f:A ring,b1,b2,b3,b4,b6)
                    (ec_cov_point f (u,r,s,t) p1)`;
                 `ec_ffield(f:A ring,b1,b2,b3,b4,b6)`;
                 `ec_ffield(f:A ring,b1,b2,b3,b4,b6)`; `F2:ecL`]
    WVF_MONO_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p2`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `(th:ecL->ecL) F1`]
    WVF_MONO_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* Apply theta to the identity on E2. *)
  REMOVE_THEN "w2" (MP_TAC o AP_TERM `th:ecL->ecL`) THEN
  FIRST_ASSUM((fun thm -> ASM_SIMP_TAC[RING_MUL;
    MATCH_MP RING_HOMOMORPHISM_MUL thm]) o
    check (fun thm -> rand(concl thm) = `th:ecL->ecL` &&
      fst(dest_const(fst(strip_comb(concl thm)))) = "ring_homomorphism")) THEN
  DISCH_TAC THEN
  (* The divisors of theta(F1) and theta(F2). *)
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `p1:(A#A)option`; `p2:(A#A)option`;
                 `(th:ecL->ecL) F1`; `(th:ecL->ecL) F2`] EC_WEIL_ANY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `x:(A#A)option` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[EC_CURVE_NEG];
    DISCH_THEN(MP_TAC o MATCH_MP FRA_FCONST_UNIQUE)] THEN
  DISCH_THEN(MP_TAC o SPEC
   `ec_weil(f:A ring,b1,b2,b3,b4,b6) n
      (ec_cov_point f (u,r,s,t) p1) (ec_cov_point f (u,r,s,t) p2)`) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN]);;

(* ------------------------------------------------------------------------- *)
(* The adjoint property, the dual isogeny, and det = deg.                    *)
(* ------------------------------------------------------------------------- *)

(* For n prime to #G and the characteristic, every point of E/G[n] is the   *)
(* image of a point of E[n] (EC_TATE_VELU_ISO).                             *)

let WVE_VELU_TORS_PREIMAGE = prove
 (`!f a1 a2 a3 a4 a6:A g n q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ~(ring_char f divides n) /\ coprime(n,CARD g) /\
        q IN ec_tors(ec_velu(f,a1,a2,a3,a4,a6) g) n
        ==> ?q0. ec_curve(f,a1,a2,a3,a4,a6) q0 /\
                 group_pow (ec_group(f,a1,a2,a3,a4,a6)) q0 n = NONE /\
                 ec_velu_map(f,a1,a2,a3,a4,a6) g q0 = q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_TATE_VELU_ISO) THEN ASM_REWRITE_TAC[BIJ; SURJ] THEN
  DISCH_THEN(MP_TAC o SPEC `q:(A#A)option` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[ec_tors; IN_ELIM_THM; GSYM CONJ_ASSOC]);;

(* The adjoint property e'(phi P, Q') = e(P, phi-hat Q') for n prime to #G. *)

let EC_WEIL_VELU_ADJOINT = prove
 (`!f a1 a2 a3 a4 a6:A g n p q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ~(ring_char f divides n) /\ coprime(n,CARD g) /\
        p IN ec_tors(f,a1,a2,a3,a4,a6) n /\
        q IN ec_tors(ec_velu(f,a1,a2,a3,a4,a6) g) n
        ==> ec_weil(ec_velu(f,a1,a2,a3,a4,a6) g) n
              (ec_velu_map(f,a1,a2,a3,a4,a6) g p) q =
            ec_weil(f,a1,a2,a3,a4,a6) n p
              (ec_velu_dual(f,a1,a2,a3,a4,a6) g q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL WVE_VELU_TORS_PREIMAGE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q0:(A#A)option`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (SUBST1_TAC o SYM)))) THEN
  UNDISCH_TAC `(p:(A#A)option) IN ec_tors(f,a1,a2,a3,a4,a6) n` THEN
  REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL VELU_DUAL_COMPOSE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
  ASM_SIMP_TAC[EC_WEIL_VELU; EC_WEIL_POW]);;

(* e(phi-hat P', phi-hat Q') = e'(P',Q')^#G for n prime to #G.              *)

let EC_WEIL_VELU_DUAL = prove
 (`!f a1 a2 a3 a4 a6:A g n p q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ~(ring_char f divides n) /\ coprime(n,CARD g) /\
        p IN ec_tors(ec_velu(f,a1,a2,a3,a4,a6) g) n /\
        q IN ec_tors(ec_velu(f,a1,a2,a3,a4,a6) g) n
        ==> ec_weil(f,a1,a2,a3,a4,a6) n
              (ec_velu_dual(f,a1,a2,a3,a4,a6) g p)
              (ec_velu_dual(f,a1,a2,a3,a4,a6) g q) =
            ring_pow f (ec_weil(ec_velu(f,a1,a2,a3,a4,a6) g) n p q) (CARD g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL WVE_VELU_TORS_PREIMAGE) THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `g:(A#A)option->bool`; `n:num`; `p:(A#A)option`]
    WVE_VELU_TORS_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:(A#A)option`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (SUBST1_TAC o SYM)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `q0:(A#A)option`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (SUBST1_TAC o SYM)))) THEN
  MP_TAC(SPEC_ALL VELU_DUAL_COMPOSE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[EC_WEIL_VELU; EC_WEIL_POW; EC_CURVE_POW; EC_TORSION_POW]);;

(* det = deg for alpha = cov o phi_G: if alpha P = aP + cQ and              *)
(* alpha Q = bP + dQ for a basis P, Q of E[n], then ad - bc == #G (mod n).  *)

let EC_VELU_ENDO_DET = prove
 (`!f a1 a2 a3 a4 a6:A g u r s t n P Q a b c d.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        (u,r,s,t) IN ec_covs f /\
        ec_cov(ec_velu(f,a1,a2,a3,a4,a6) g) (u,r,s,t) = (f,a1,a2,a3,a4,a6) /\
        ~(ring_char f divides n) /\
        ec_curve(f,a1,a2,a3,a4,a6) P /\ ec_curve(f,a1,a2,a3,a4,a6) Q /\
        (!x. x IN ec_tors(f,a1,a2,a3,a4,a6) n <=>
             ?i j. x = group_mul (ec_group(f,a1,a2,a3,a4,a6))
                         (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P i)
                         (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q j)) /\
        ec_cov_point f (u,r,s,t) (ec_velu_map(f,a1,a2,a3,a4,a6) g P) =
        group_mul (ec_group(f,a1,a2,a3,a4,a6))
          (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P a)
          (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q c) /\
        ec_cov_point f (u,r,s,t) (ec_velu_map(f,a1,a2,a3,a4,a6) g Q) =
        group_mul (ec_group(f,a1,a2,a3,a4,a6))
          (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P b)
          (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q d)
        ==> (&a * &d - &b * &c == &(CARD g):int) (mod &n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 14 DISCH_TAC THEN DISCH_THEN(LABEL_TAC "span") THEN
  DISCH_THEN(LABEL_TAC "cp") THEN DISCH_THEN(LABEL_TAC "cq") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`;
                 `P:(A#A)option`; `Q:(A#A)option`] FRC_EC_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inj")
     (K ALL_TAC))))) THEN
  REMOVE_THEN "span" (K ALL_TAC) THEN
  MP_TAC(SPEC_ALL VMD_VELU_COEFFS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL VELU_NONSINGULAR) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `n:num`; `P:(A#A)option`]
    WVD_VELU_MAP_TORS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `n:num`; `Q:(A#A)option`]
    WVD_VELU_MAP_TORS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`;
                 `P:(A#A)option`; `Q:(A#A)option`;
                 `CARD(g:(A#A)option->bool)`;
                 `a:num`; `b:num`; `c:num`; `d:num`] FRC_WEIL_DET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REMOVE_THEN "inj" (K ALL_TAC) THEN
    SUBGOAL_THEN
     `ec_add(f:A ring,a1,a2,a3,a4,a6) =
      group_mul(ec_group(f,a1,a2,a3,a4,a6))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[EC_GROUP]; ALL_TAC] THEN
    REMOVE_THEN "cp" (SUBST1_TAC o SYM) THEN
    REMOVE_THEN "cq" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                   `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                   `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                   `u:A`; `r:A`; `s:A`; `t:A`; `n:num`;
                   `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g P`;
                   `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g Q`]
      EC_WEIL_COV) THEN
    ASM_REWRITE_TAC[GSYM ec_velu] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EC_WEIL_VELU THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_ADD;
                GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC INTEGER_RULE]);;

remove_type_abbrev "ecL";;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_weilisog_iface;;
type_invention_error := ellport_weilisog_tie;;
