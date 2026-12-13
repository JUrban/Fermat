(* ========================================================================= *)
(* The pullback along the Velu isogeny, and the dual isogeny.                *)
(*                                                                           *)
(* Over an algebraically closed field, for a finite subgroup G of a          *)
(* nonsingular E with n = #G, E' = E/G and phi = phi_G (veluiso.ml):         *)
(* - the pullback phi^* : F(E') -> F(E) (ec_velu_pull) is the k-linear       *)
(*   field embedding with x' |-> X_G and y' |-> Y_G (VELU_PULL); its         *)
(*   values at P are those of the function at phi(P) (VELU_PULL_VALUES);     *)
(* - its image is exactly the field of G-invariant functions                 *)
(*   (VELU_INVARIANT_FIELD), and a G-invariant function regular outside G    *)
(*   is phi^* of an element of the coordinate ring of E'                     *)
(*   (VELU_INVARIANT_POLY);                                                  *)
(* - E(k) is divisible (EC_MUL_SURJECTIVE);                                  *)
(* - the dual isogeny phi-hat(Q) = n P for any P with phi(P) = Q             *)
(*   (ec_velu_dual) satisfies phi-hat o phi = [n] and phi o phi-hat = [n]    *)
(*   (VELU_DUAL_COMPOSE). It is a surjective homomorphism E' -> E            *)
(*   (VELU_DUAL_HOM) with n points in its kernel when the characteristic     *)
(*   does not divide n (VELU_DUAL_KERNEL). It is a rational map: a point     *)
(*   of E over F(E') whose values agree with phi-hat outside finitely many   *)
(*   points (VELU_DUAL_RATIONAL).                                            *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/kohel.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecdual_iface = !the_interface;;
let ellport_ecdual_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The pullback along phi_G and the dual isogeny.                            *)
(* ------------------------------------------------------------------------- *)

(* Type abbreviation for elements of the function field, removed at the end *)
(* of the file.                                                              *)

new_type_abbrev("ecL",
  `:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`);;

(* The pullback phi_G^* : F(E/G) -> F(E), the k-linear homomorphism with   *)
(* x' |-> X_G and y' |-> Y_G (an epsilon term; VELU_PULL shows it exists).  *)

let ec_velu_pull = define
 `ec_velu_pull(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (g:(A#A)option->bool) =
        @h. ring_homomorphism(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g),
                              ec_ffield(f,a1,a2,a3,a4,a6)) h /\
            (!c. c IN ring_carrier f
                 ==> h(ec_fpoly(ec_velu(f,a1,a2,a3,a4,a6) g)
                         (poly_const f c)) =
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
            h(ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) (ec_X f)) =
            ec_velu_x(f,a1,a2,a3,a4,a6) g /\
            h(ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) (ec_Y f)) =
            ec_velu_y(f,a1,a2,a3,a4,a6) g`;;

(* The dual isogeny E/G -> E: phi-hat(Q) = n P for any P with phi_G(P) = Q, *)
(* n = #G.                                                                   *)

let ec_velu_dual = define
 `ec_velu_dual(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (g:(A#A)option->bool) q =
        group_pow (ec_group(f,a1,a2,a3,a4,a6))
          (@p. ec_curve(f,a1,a2,a3,a4,a6) p /\
               ec_velu_map(f,a1,a2,a3,a4,a6) g p = q)
          (CARD g)`;;

(* ------------------------------------------------------------------------- *)
(* The pullback phi_G^* : F(E/G) -> F(E).                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Transcendence: a function that differs from every constant is not a root  *)
(* of a nonzero polynomial over an algebraically closed field.               *)
(* ------------------------------------------------------------------------- *)

let DLA_RATFUN_EVAL_NONZERO = prove
 (`!(f:A ring) (l:B ring) iota w.
        algebraically_closed_field f /\ field l /\
        ring_monomorphism(poly_ring f (:1),l) iota /\ w IN ring_carrier l /\
        (!c. c IN ring_carrier f
             ==> ~(ring_sub l w (iota(poly_const f c)) = ring_0 l))
        ==> !p. p IN ring_carrier(poly_ring f (:1)) /\
                ~(p = ring_0(poly_ring f (:1)))
                ==> ~(ratfun_eval f l iota p w = ring_0 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `w:B`]
    RATFUN_EVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n p. p IN ring_carrier(poly_ring f (:1)) /\
          ~(p = ring_0(poly_ring f (:1))) /\ poly_deg f p = n
          ==> ~(ratfun_eval f l (iota:((1->num)->A)->B) p w = ring_0 l)`
   (fun th -> MESON_TAC[th]) THEN
  INDUCT_TAC THEN X_GEN_TAC `p:(1->num)->A` THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `p:(1->num)->A`] POLY_DEG_EQ_0) THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `l:B ring`;
                   `iota:((1->num)->A)->B`;
                   `poly_const (f:A ring) c:(1->num)->A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[POLY_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `p:(1->num)->A`]
    ALGEBRAICALLY_CLOSED_FIELD_DECOMPOSE) THEN
  ASM_REWRITE_TAC[NOT_SUC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `q:(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(q = ring_0(poly_ring (f:A ring) (:1)))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(p = ring_0(poly_ring (f:A ring) (:1)))` THEN
    ASM_REWRITE_TAC[POLY_CLAUSES] THEN MATCH_MP_TAC RING_MUL_RZERO THEN
    MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[POLY_CONST; POLY_VAR_UNIV];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:(1->num)->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  ASM_REWRITE_TAC[POLY_CLAUSES] THEN
  FIRST_ASSUM((fun th ->
    ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th);
                 BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB th);
                 RING_SUB; POLY_CONST; POLY_VAR_UNIV]) o
    check (fun th -> rand(concl th) =
                     `\p. ratfun_eval f l (iota:((1->num)->A)->B) p w`)) THEN
  SUBGOAL_THEN `(iota:((1->num)->A)->B) (poly_const f a) IN ring_carrier l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN ASM_SIMP_TAC[POLY_CONST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_SUB]);;

(* ------------------------------------------------------------------------- *)
(* Homomorphisms out of F(E) are determined by their values on the           *)
(* constants, x and y; values at points commute with polynomials in a        *)
(* function.                                                                 *)
(* ------------------------------------------------------------------------- *)

let DLA_FPOLY_HOM = prove
 (`!f a1 a2 a3 a4 a6:A (l:B ring) iota th p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ring_homomorphism(poly_ring f (:1),l) iota /\
        ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),l) th /\
        (!c. c IN ring_carrier f
             ==> th(ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                 iota(poly_const f c)) /\
        p IN ring_carrier(poly_ring f (:1))
        ==> th(ec_fpoly(f,a1,a2,a3,a4,a6) p) =
            ratfun_eval f l iota p (th(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(th:ecL->B) (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)) IN
    ring_carrier l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`;
                 `(th:ecL->B) (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f))`]
    RATFUN_EVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `(:1)`;
                 `(th:ecL->B) o ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`;
                 `\p. ratfun_eval f l (iota:((1->num)->A)->B) p
                       ((th:ecL->B)
                          (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)))`]
    POLY_RING_HOMOMORPHISM_UNIQUE) THEN
  REWRITE_TAC[o_THM] THEN
  DISCH_THEN(MATCH_MP_TAC o REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[FORALL_ONE_THM; IN_UNIV; ec_fpoly; ec_X]]);;

let DLA_FEMBED_HOM = prove
 (`!f a1 a2 a3 a4 a6:A (l:B ring) iota th u v.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ring_homomorphism(poly_ring f (:1),l) iota /\
        ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),l) th /\
        (!c. c IN ring_carrier f
             ==> th(ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                 iota(poly_const f c)) /\
        (u,v) IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
        ==> th(ec_fembed(f,a1,a2,a3,a4,a6) (u,v)) =
            ring_add l
             (ratfun_eval f l iota u
                (th(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))))
             (ring_mul l
               (ratfun_eval f l iota v
                  (th(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))))
               (th(ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `u IN ring_carrier(poly_ring (f:A ring) (:1)) /\
    v IN ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(u,v) IN ring_carrier(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))` THEN
    ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) u IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ec_fpoly(f:A ring,a1,a2,a3,a4,a6) v IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `poly_ring (f:A ring) (:1)`;
      EXISTS_TAC `poly_ring (f:A ring) (:1)`;
      EXISTS_TAC `ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`] THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EC_FEMBED_PAIR] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
                (ASSUME `ring_homomorphism(ec_ffield(f:A ring,a1,a2,a3,a4,a6),
                                           l) (th:ecL->B)`);
               MATCH_MP RING_HOMOMORPHISM_MUL
                (ASSUME `ring_homomorphism(ec_ffield(f:A ring,a1,a2,a3,a4,a6),
                                           l) (th:ecL->B)`);
               RING_MUL] THEN
  BINOP_TAC THENL [ALL_TAC; AP_THM_TAC THEN AP_TERM_TAC] THEN
  MATCH_MP_TAC DLA_FPOLY_HOM THEN ASM_REWRITE_TAC[]);;

let DLA_FFIELD_HOM_EQ = prove
 (`!f a1 a2 a3 a4 a6:A (l:B ring) th1 th2 z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),l) th1 /\
        ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),l) th2 /\
        (!c. c IN ring_carrier f
             ==> th1(ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                 th2(ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))) /\
        th1(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)) =
        th2(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)) /\
        th1(ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) =
        th2(ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> th1 z = th2 z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring f (:1),l)
      ((th1:ecL->B) o ec_fpoly(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`; `l:B ring`;
                 `th1:ecL->B`; `th2:ecL->B`; `z:ecL`]
    FRACTION_RING_HOMOMORPHISM_EQ) THEN
  REWRITE_TAC[GSYM ec_ffield; GSYM ec_fembed] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_EC_COORDINATE_RING; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:(1->num)->A`; `v:(1->num)->A`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `l:B ring`;
                 `(th1:ecL->B) o ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`]
    DLA_FEMBED_HOM) THEN
  DISCH_THEN(fun th ->
    MP_TAC(ISPECL [`th1:ecL->B`; `u:(1->num)->A`; `v:(1->num)->A`] th) THEN
    MP_TAC(ISPECL [`th2:ecL->B`; `u:(1->num)->A`; `v:(1->num)->A`] th)) THEN
  ASM_SIMP_TAC[o_THM]);;

let DLA_FAT_RATFUN_EVAL = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A z c p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) z c /\
        p IN ring_carrier(poly_ring f (:1))
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
              (ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ec_fpoly(f,a1,a2,a3,a4,a6)) p z)
              (poly_eval f p c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `z:ecL`; `c:A`] EC_FAT_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`; `z:ecL`]
    RATFUN_EVAL) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `(:1)`; `c:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `p IN ring_carrier(poly_ring (f:A ring) (:1))` THEN
  SPEC_TAC(`p:(1->num)->A`,`p:(1->num)->A`) THEN
  MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `d:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[POLY_EVAL_CONST] THEN
    MATCH_MP_TAC EC_FAT_FCOEFF THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[FORALL_ONE_THM; IN_UNIV; POLY_EVAL_VAR];
    MAP_EVERY X_GEN_TAC [`p:(1->num)->A`; `q:(1->num)->A`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_ADD th)]) o
      check (fun th -> rand(concl th) =
        `\p. ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
               (ec_fpoly(f:A ring,a1,a2,a3,a4,a6)) p (z:ecL)`)) THEN
    FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_ADD th)]) o
      check (fun th -> rand(concl th) = `\p. poly_eval f p (c:A)`)) THEN
    MATCH_MP_TAC EC_FAT_ADD THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`p:(1->num)->A`; `q:(1->num)->A`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th)]) o
      check (fun th -> rand(concl th) =
        `\p. ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
               (ec_fpoly(f:A ring,a1,a2,a3,a4,a6)) p (z:ecL)`)) THEN
    FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th)]) o
      check (fun th -> rand(concl th) = `\p. poly_eval f p (c:A)`)) THEN
    MATCH_MP_TAC EC_FAT_MUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The pullback along the Velu isogeny.                                      *)
(* ------------------------------------------------------------------------- *)

let VELU_PULL = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> ring_monomorphism(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g),
                              ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_velu_pull(f,a1,a2,a3,a4,a6) g) /\
            (!c. c IN ring_carrier f
                 ==> ec_velu_pull(f,a1,a2,a3,a4,a6) g
                       (ec_fpoly(ec_velu(f,a1,a2,a3,a4,a6) g)
                          (poly_const f c)) =
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
            ec_velu_pull(f,a1,a2,a3,a4,a6) g
              (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) (ec_X f)) =
            ec_velu_x(f,a1,a2,a3,a4,a6) g /\
            ec_velu_pull(f,a1,a2,a3,a4,a6) g
              (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) (ec_Y f)) =
            ec_velu_y(f,a1,a2,a3,a4,a6) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `NONE:(A#A)option`] VELU_ORD) THEN
  ASM_REWRITE_TAC[ec_curve] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `?h. ring_homomorphism(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g),
                          ec_ffield(f,a1,a2,a3,a4,a6)) h /\
        (!c. c IN ring_carrier f
             ==> h(ec_fpoly(ec_velu(f,a1,a2,a3,a4,a6) g)
                     (poly_const f c)) =
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
        h(ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) (ec_X f)) =
        ec_velu_x(f,a1,a2,a3,a4,a6) g /\
        h(ec_fembed(ec_velu(f:A ring,a1,a2,a3,a4,a6) g) (ec_Y f)) =
        ec_velu_y(f,a1,a2,a3,a4,a6) g`
  MP_TAC THENL
   [REWRITE_TAC[ec_velu] THEN
    MP_TAC(ISPECL
     [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`; `a1:A`; `a2:A`; `a3:A`;
      `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
      `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
      `ec_velu_x(f:A ring,a1,a2,a3,a4,a6) g`;
      `ec_velu_y(f:A ring,a1,a2,a3,a4,a6) g`] ECFSUBST_EXTEND) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; VELU_EQUATION] THEN
      MATCH_MP_TAC DLA_RATFUN_EVAL_NONZERO THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `g:(A#A)option->bool`; `c:A`] VMB_XMINUS) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:ecL->ecL` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_velu_x(f:A ring,a1,a2,a3,a4,a6) g`] RATFUN_EVAL) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN STRIP_TAC THEN
    REWRITE_TAC[ec_X; ec_Y] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ec_fpoly];
      ALL_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER; POLY_CONST; POLY_VAR_UNIV;
                 POLY_0_1_IN_RING] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_LID; RING_ADD_RZERO;
                 RING_ADD_LZERO; EC_FCOEFF_IN];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN REWRITE_TAC[GSYM ec_velu_pull] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
  ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
  REWRITE_TAC[ec_velu] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Pullbacks are G-invariant.                                                *)
(* ------------------------------------------------------------------------- *)

let VELU_PULL_INVARIANT = prove
 (`!f a1 a2 a3 a4 a6:A g h q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        h IN ring_carrier(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)) /\ q IN g
        ==> ec_ftrans(f,a1,a2,a3,a4,a6) q
              (ec_velu_pull(f,a1,a2,a3,a4,a6) g h) =
            ec_velu_pull(f,a1,a2,a3,a4,a6) g h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_PULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `q:(A#A)option`] VELU_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `q:(A#A)option` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) q o
                  ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g`; `h:ecL`]
    DLA_FFIELD_HOM_EQ) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_velu]) THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The values of pullbacks at points.                                        *)
(* ------------------------------------------------------------------------- *)

let DLA_PULL_FEMBED = prove
 (`!f a1 a2 a3 a4 a6:A g u v.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        (u,v) IN
        ring_carrier(ec_coordinate_ring(ec_velu(f,a1,a2,a3,a4,a6) g))
        ==> ec_velu_pull(f,a1,a2,a3,a4,a6) g
              (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) (u,v)) =
            ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
             (ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6)) u
                (ec_velu_x(f,a1,a2,a3,a4,a6) g))
             (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
               (ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f,a1,a2,a3,a4,a6)) v
                  (ec_velu_x(f,a1,a2,a3,a4,a6) g))
               (ec_velu_y(f,a1,a2,a3,a4,a6) g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_PULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g`;
                 `u:(1->num)->A`; `v:(1->num)->A`]
    DLA_FEMBED_HOM) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_velu]) THEN REWRITE_TAC[ec_velu] THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let DLA_PULL_FAT_EMBED = prove
 (`!f a1 a2 a3 a4 a6:A g x0 y0 x1 y1 w.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_velu_map(f,a1,a2,a3,a4,a6) g (SOME(x0,y0)) = SOME(x1,y1) /\
        w IN ring_carrier(ec_coordinate_ring(ec_velu(f,a1,a2,a3,a4,a6) g))
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_velu_pull(f,a1,a2,a3,a4,a6) g
                 (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) w))
              (ec_eval f (x1,y1) w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `~(SOME(x0:A,y0) IN g) /\
    ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x0,y0)) = x1 /\
    ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(x0,y0)) = y1`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_velu_map(f,a1,a2,a3,a4,a6) g (SOME(x0:A,y0)) = SOME(x1,y1)` THEN
    REWRITE_TAC[ec_velu_map] THEN COND_CASES_TAC THEN
    REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `x0:A`; `y0:A`] VELU_MAP_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `w IN ring_carrier(ec_coordinate_ring(ec_velu(f:A ring,a1,a2,a3,a4,a6) g))`
  THEN SPEC_TAC(`w:((1->num)->A)#((1->num)->A)`,
                `w:((1->num)->A)#((1->num)->A)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:(1->num)->A`; `v:(1->num)->A`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `u:(1->num)->A`; `v:(1->num)->A`]
    DLA_PULL_FEMBED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `u IN ring_carrier(poly_ring (f:A ring) (:1)) /\
    v IN ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(u,v) IN ring_carrier(ec_coordinate_ring(ec_velu(f:A ring,a1,a2,a3,a4,a6)
                                              g))` THEN
    ASM_SIMP_TAC[ec_velu; EC_COORDINATE_RING_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[ec_eval] THEN MATCH_MP_TAC EC_FAT_ADD THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC EC_FAT_MUL THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC DLA_FAT_RATFUN_EVAL THEN ASM_REWRITE_TAC[]);;

let VELU_PULL_VALUES = prove
 (`!f a1 a2 a3 a4 a6:A g h x0 y0 x1 y1 c.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_velu_map(f,a1,a2,a3,a4,a6) g (SOME(x0,y0)) = SOME(x1,y1) /\
        ec_fat(ec_velu(f,a1,a2,a3,a4,a6) g) (x1,y1) h c
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ec_velu_pull(f,a1,a2,a3,a4,a6) g h) c`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 11 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fat") MP_TAC o
    REWRITE_RULE[ec_velu; ec_fat]) THEN
  DISCH_THEN(X_CHOOSE_THEN `G1:((1->num)->A)#((1->num)->A)`
   (X_CHOOSE_THEN `H1:((1->num)->A)#((1->num)->A)` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_PULL) THEN
  ASM_REWRITE_TAC[ec_velu] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `x0:A`; `y0:A`; `x1:A`; `y1:A`;
                 `G1:((1->num)->A)#((1->num)->A)`] DLA_PULL_FAT_EMBED) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `x0:A`; `y0:A`; `x1:A`; `y1:A`;
                 `H1:((1->num)->A)#((1->num)->A)`] DLA_PULL_FAT_EMBED) THEN
  ASM_REWRITE_TAC[ec_velu] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_fembed(f,a1,a2,a3,ec_velu_a4(f,a1,a2,a3,a4,a6) g,
              ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g) G1 IN
    ring_carrier(ec_ffield(f,a1,a2,a3,ec_velu_a4(f,a1,a2,a3,a4,a6) g,
                           ec_velu_a6(f,a1,a2,a3,a4,a6) g)) /\
    ec_fembed(f,a1,a2,a3,ec_velu_a4(f,a1,a2,a3,a4,a6) g,
              ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g) H1 IN
    ring_carrier(ec_ffield(f,a1,a2,a3,ec_velu_a4(f,a1,a2,a3,a4,a6) g,
                           ec_velu_a6(f,a1,a2,a3,a4,a6) g))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ec_coordinate_ring(f,a1,a2,a3,ec_velu_a4(f,a1,a2,a3,a4,a6) g,
                           ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC `P = ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g` THEN
  ABBREV_TAC `G = ec_fembed(f,a1,a2,a3,ec_velu_a4(f,a1,a2,a3,a4,a6) g,
                            ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g) G1` THEN
  ABBREV_TAC `H = ec_fembed(f,a1,a2,a3,ec_velu_a4(f,a1,a2,a3,a4,a6) g,
                            ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g) H1` THEN
  SUBGOAL_THEN
   `(P:ecL->ecL) h IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    P G IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    P H IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ec_ffield(f,a1,a2,a3,ec_velu_a4(f,a1,a2,a3,a4,a6) g,
                           ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) ((P:ecL->ecL) h) (P H) = P G`
  ASSUME_TAC THENL
   [FIRST_ASSUM((fun th -> MP_TAC(AP_TERM `P:ecL->ecL` th)) o
      check (fun th -> is_eq(concl th) && rand(concl th) = `G:ecL` &&
                       (try fst(dest_const(fst(strip_comb(lhs(concl th))))) =
                            "ring_mul" with Failure _ -> false))) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
      `ring_homomorphism
         (ec_ffield(f,a1,a2,a3,ec_velu_a4(f,a1,a2,a3,a4,a6) g,
                    ec_velu_a6(f,a1,a2,a3,a4,a6) g),
          ec_ffield(f:A ring,a1,a2,a3,a4,a6)) (P:ecL->ecL)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((P:ecL->ecL) H = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(ec_eval f (x1:A,y1) H1 = ring_0 f)` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                         `x0:A`; `y0:A`; `(P:ecL->ecL) H`] EC_FAT_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `(P:ecL->ecL) H`)) THEN
    MATCH_MP_TAC EC_FAT_0 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(P:ecL->ecL) h =
    ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) (P G) (P H)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EC_FAT_DIV THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* G-invariant functions regular outside G come from the coordinate          *)
(* ring of E/G.                                                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The pullback of the coordinate ring of E/G, and its generators.           *)
(* ------------------------------------------------------------------------- *)

let DLB_HOM = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> ring_homomorphism
             (ec_coordinate_ring(ec_velu(f,a1,a2,a3,a4,a6) g),
              ec_ffield(f,a1,a2,a3,a4,a6))
             (\w. ec_velu_pull(f,a1,a2,a3,a4,a6) g
                    (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) w)) /\
            (!w. w IN ring_carrier
                        (ec_coordinate_ring(ec_velu(f,a1,a2,a3,a4,a6) g))
                 ==> ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) w IN
                     ring_carrier(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
                     ec_velu_pull(f,a1,a2,a3,a4,a6) g
                       (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) w) IN
                     ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_X f IN
            ring_carrier(ec_coordinate_ring(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
            ec_Y f IN
            ring_carrier(ec_coordinate_ring(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
            (!c. c IN ring_carrier f
                 ==> ec_const f c IN
                     ring_carrier
                      (ec_coordinate_ring(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
                     ec_velu_pull(f,a1,a2,a3,a4,a6) g
                       (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g)
                          (ec_const f c)) =
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
            ec_velu_pull(f,a1,a2,a3,a4,a6) g
              (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) (ec_X f)) =
            ec_velu_x(f,a1,a2,a3,a4,a6) g /\
            ec_velu_pull(f,a1,a2,a3,a4,a6) g
              (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) (ec_Y f)) =
            ec_velu_y(f,a1,a2,a3,a4,a6) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_PULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[GSYM ec_velu] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. ec_fembed(ec_velu(f:A ring,a1,a2,a3,a4,a6) g) (ec_const f c) =
        ec_fpoly(ec_velu(f,a1,a2,a3,a4,a6) g) (poly_const f c)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_velu; ec_fpoly; ec_const]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\w. ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g
             (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) w)) =
      ec_velu_pull(f,a1,a2,a3,a4,a6) g o
      ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM]]);;

let DLB_GEN = prove
 (`!f a1 a2 a3 a4 a6:A g n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ 2 <= n
        ==> ?u. u IN ring_carrier
                       (ec_coordinate_ring(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
                ~(ec_velu_pull(f,a1,a2,a3,a4,a6) g
                    (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) u) =
                  ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g)
                     ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p
                                (ec_velu_pull(f,a1,a2,a3,a4,a6) g
                                  (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g)
                                     u))) /\
                ec_ford(f,a1,a2,a3,a4,a6) NONE
                  (ec_velu_pull(f,a1,a2,a3,a4,a6) g
                    (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) u)) =
                --(&n)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 9 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_VELU_NONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] DLB_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom") STRIP_ASSUME_TAC) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN MATCH_MP_TAC num_WF THEN
  X_GEN_TAC `n:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN DISCH_TAC THEN
  ASM_CASES_TAC `n = 2` THENL
   [EXISTS_TAC `ec_X(f:A ring)` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `p:(A#A)option`] VELU_ORD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 3` THENL
   [EXISTS_TAC `ec_Y(f:A ring)` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `p:(A#A)option`] VELU_ORD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `n - 2`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:((1->num)->A)#((1->num)->A)`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "reg") ASSUME_TAC)))) THEN
  EXISTS_TAC
   `ring_mul (ec_coordinate_ring(ec_velu(f:A ring,a1,a2,a3,a4,a6) g))
      (ec_X f) u` THEN
  USE_THEN "hom" (MP_TAC o
    SPECL [`ec_X(f:A ring)`; `u:((1->num)->A)#((1->num)->A)`] o
    BETA_RULE o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g
      (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) u) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `U = ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g
          (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) u)` THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN CONJ_TAC THENL
   [X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p:(A#A)option`; `ec_velu_x(f:A ring,a1,a2,a3,a4,a6) g`;
                   `U:ecL`] EC_FORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `p:(A#A)option`] VELU_ORD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "reg" (MP_TAC o SPEC `p:(A#A)option`) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`; `ec_velu_x(f:A ring,a1,a2,a3,a4,a6) g`;
                   `U:ecL`] EC_FORD_MUL) THEN
    ASM_REWRITE_TAC[CONJUNCT1 ec_curve] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; ARITH_RULE
     `~(n = 2) /\ ~(n = 3) /\ 2 <= n ==> 2 <= n`] THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Small algebra: cancelling a coefficient, and undoing an addition.         *)
(* ------------------------------------------------------------------------- *)

let DLB_FIELD_CANCEL = prove
 (`!(k:A ring) a e.
        field k /\ a IN ring_carrier k /\ e IN ring_carrier k /\
        ~(e = ring_0 k)
        ==> ring_add k a (ring_mul k (ring_neg k (ring_div k a e)) e) =
            ring_0 k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A`] FIELD_MUL_LINV) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_inv k (e:A) IN ring_carrier k` MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv k (e:A)`,`v:A`) THEN REPEAT STRIP_TAC THEN
  RING_TAC);;

let DLB_RING_SUB = prove
 (`!(r:B ring) x y.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> x = ring_sub r (ring_add r x y) y`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Functions with at most a simple pole at O, and induction on the order.    *)
(* ------------------------------------------------------------------------- *)

let DLB_SIMPLE = prove
 (`!f a1 a2 a3 a4 a6:A g z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (!q. q IN g ==> ec_ftrans(f,a1,a2,a3,a4,a6) q z = z) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g)
             ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p z) /\
        (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
         --(&1) <= ec_ford(f,a1,a2,a3,a4,a6) NONE z)
        ==> ?w. w IN ring_carrier
                       (ec_coordinate_ring(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
                z = ec_velu_pull(f,a1,a2,a3,a4,a6) g
                      (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) w)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 12 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] DLB_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom") STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `z = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THENL
   [DISCH_THEN(K ALL_TAC) THEN
    EXISTS_TAC
     `ring_0(ec_coordinate_ring(ec_velu(f:A ring,a1,a2,a3,a4,a6) g))` THEN
    USE_THEN "hom" (fun th ->
      REWRITE_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_0 th)]) THEN
    ASM_REWRITE_TAC[RING_0];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `z:ecL`]
    VELU_SIMPLE_POLES_CONSTANT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`; `p:(A#A)option`; `z:ecL`]
      EC_FORD_TRANS) THEN
    ASM_SIMP_TAC[CONJUNCT1 ec_curve; CONJUNCT1 ec_add] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ec_const f (c:A)` THEN ASM_SIMP_TAC[]]);;

let DLB_MAIN = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> !n z.
              z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
              (!q. q IN g ==> ec_ftrans(f,a1,a2,a3,a4,a6) q z = z) /\
              (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g)
                   ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p z) /\
              (z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
               --(&n) <= ec_ford(f,a1,a2,a3,a4,a6) NONE z)
              ==> ?w. w IN ring_carrier
                             (ec_coordinate_ring
                               (ec_velu(f,a1,a2,a3,a4,a6) g)) /\
                      z = ec_velu_pull(f,a1,a2,a3,a4,a6) g
                            (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `z:ecL` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
    MATCH_MP_TAC DLB_SIMPLE THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    MATCH_MP_TAC(TAUT `(b ==> c) ==> (a \/ b ==> a \/ c)`) THEN
    INT_ARITH_TAC;
    POP_ASSUM(LABEL_TAC "ih")] THEN
  X_GEN_TAC `z:ecL` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inv")
    (CONJUNCTS_THEN2 (LABEL_TAC "reg") MP_TAC))) THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[ARITH_RULE `SUC 0 = 1`] THEN DISCH_TAC THEN
    MATCH_MP_TAC DLB_SIMPLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `z = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THENL
   [DISCH_TAC THEN MATCH_MP_TAC DLB_SIMPLE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] DLB_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom") STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `SUC n`] DLB_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:((1->num)->A)#((1->num)->A)`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "ureg") ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g
      (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) u) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    (!q. q IN g
         ==> ec_ftrans(f,a1,a2,a3,a4,a6) q
               (ec_velu_pull(f,a1,a2,a3,a4,a6) g
                 (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) u)) =
             ec_velu_pull(f,a1,a2,a3,a4,a6) g
               (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) u))`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uinv")) THENL
   [ASM_SIMP_TAC[] THEN X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`;
                   `ec_fembed(ec_velu(f:A ring,a1,a2,a3,a4,a6) g) u`;
                   `q:(A#A)option`] VELU_PULL_INVARIANT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `U = ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g
          (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) u)` THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VMC_LAURENT_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `U:ecL`] EC_LAURENT_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_laurent(f:A ring,a1,a2,a3,a4,a6) U`]
    LAURENT_ORD) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < --(&(SUC n))
        ==> laurent_coeff f i (ec_laurent(f:A ring,a1,a2,a3,a4,a6) z) =
            ring_0 f`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:int` THEN DISCH_TAC THEN MATCH_MP_TAC VMC_COEFF_LOW THEN
    EXISTS_TAC `--(&(SUC n)):int` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `az = laurent_coeff f (--(&(SUC n)))
           (ec_laurent(f:A ring,a1,a2,a3,a4,a6) z)` THEN
  ABBREV_TAC
   `au = laurent_coeff f (--(&(SUC n)))
           (ec_laurent(f:A ring,a1,a2,a3,a4,a6) U)` THEN
  SUBGOAL_THEN `(az:A) IN ring_carrier f /\ au IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["az"; "au"] THEN CONJ_TAC THEN
    MATCH_MP_TAC LAURENT_COEFF_IN_CARRIER THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `c = ring_neg f (ring_div f az au):A` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[RING_NEG; RING_DIV]; ALL_TAC] THEN
  ABBREV_TAC
   `z1 = ring_add (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) z
           (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) U)` THEN
  SUBGOAL_THEN `z1 IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [EXPAND_TAC "z1" THEN ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < --(&n)
        ==> laurent_coeff f i (ec_laurent(f:A ring,a1,a2,a3,a4,a6) z1) =
            ring_0 f`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `z:ecL`; `U:ecL`; `c:A`; `i:int`] VMC_COEFF_COMB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN2 ASSUME_TAC SUBST1_TAC o MATCH_MP
      (REWRITE_RULE[INT_OF_NUM_SUC] (INT_ARITH
        `!i:int n. i < --(&n) ==> i < --(&n + &1) \/ i = --(&n + &1)`)))
    THEN
    ASM_SIMP_TAC[VMC_RING_LEMMAS] THEN
    EXPAND_TAC "c" THEN MATCH_MP_TAC DLB_FIELD_CANCEL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `z1:ecL`; `--(&n):int`] VMC_ORD_FROM_COEFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!q. q IN g ==> ec_ftrans(f:A ring,a1,a2,a3,a4,a6) q z1 = z1`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    EXPAND_TAC "z1" THEN MATCH_MP_TAC VMC_TRANS_COMB THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?w1. w1 IN ring_carrier
                 (ec_coordinate_ring(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)) /\
         z1 = ec_velu_pull(f,a1,a2,a3,a4,a6) g
                (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) w1)`
  (X_CHOOSE_THEN `w1:((1->num)->A)#((1->num)->A)`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "w1eq" o SYM))) THENL
   [ASM_CASES_TAC `z1 = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THENL
     [EXISTS_TAC
       `ring_0(ec_coordinate_ring(ec_velu(f:A ring,a1,a2,a3,a4,a6) g))` THEN
      USE_THEN "hom" (fun th ->
        REWRITE_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_0 th)]) THEN
      ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    USE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p:(A#A)option`; `z:ecL`; `U:ecL`; `c:A`; `&0:int`]
      VMC_OB_COMB) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_sub (ec_coordinate_ring(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)) w1
      (ring_mul (ec_coordinate_ring(ec_velu(f,a1,a2,a3,a4,a6) g))
         (ec_const f c) u)` THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN
  USE_THEN "hom" (fun th ->
    ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB th);
                 BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th); RING_MUL]) THEN
  REMOVE_THEN "w1eq" (K ALL_TAC) THEN
  EXPAND_TAC "z1" THEN MATCH_MP_TAC DLB_RING_SUB THEN
  ASM_SIMP_TAC[RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The main theorem.                                                         *)
(* ------------------------------------------------------------------------- *)

let VELU_INVARIANT_POLY = prove
 (`!f a1 a2 a3 a4 a6:A g z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        (!q. q IN g ==> ec_ftrans(f,a1,a2,a3,a4,a6) q z = z) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g)
             ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p z)
        ==> ?w. w IN ring_carrier
                       (ec_coordinate_ring(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
                z = ec_velu_pull(f,a1,a2,a3,a4,a6) g
                      (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] DLB_MAIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`num_of_int(abs(ec_ford(f:A ring,a1,a2,a3,a4,a6) NONE z))`;
    `z:ecL`]) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Remove the type abbreviation.                                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The function field of E/G is the field of G-invariant functions.          *)
(* ------------------------------------------------------------------------- *)

(* The function field of E/G is a field containing x', the constants and   *)
(* the coordinate ring of E/G.                                             *)

let DLC_VELU_FFIELD = prove
 (`!f a1 a2 a3 a4 a6:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> field(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
            ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) (ec_X f) IN
            ring_carrier(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
            (!c. c IN ring_carrier f
                 ==> ec_fpoly(ec_velu(f,a1,a2,a3,a4,a6) g) (poly_const f c) IN
                     ring_carrier(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g))) /\
            (!w. w IN
                 ring_carrier(ec_coordinate_ring(ec_velu(f,a1,a2,a3,a4,a6) g))
                 ==> ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) w IN
                     ring_carrier(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[ec_velu] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`]
    EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`] VIN_XY) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`] ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* X_G - X_G(p) vanishes at a point p outside G.                           *)

let DLC_FACTOR = prove
 (`!f a1 a2 a3 a4 a6:A g p.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g)
        ==> ec_velu_px(f,a1,a2,a3,a4,a6) g p IN ring_carrier f /\
            &0 < ec_ford(f,a1,a2,a3,a4,a6) p
                   (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_velu_x(f,a1,a2,a3,a4,a6) g)
                      (ec_fpoly(f,a1,a2,a3,a4,a6)
                         (poly_const f (ec_velu_px(f,a1,a2,a3,a4,a6) g p))))`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`] VIN_GROUP) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `x0:A`; `y0:A`] VELU_MAP_VALUES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `v = ec_velu_px(f:A ring,a1,a2,a3,a4,a6) g (SOME(x0,y0))` THEN
  SUBGOAL_THEN `(v:A) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_SMT_TAC[EC_FAT_IN_CARRIER]; ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `v:A`] VMB_XMINUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`;
                 `ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
                    (ec_velu_x(f,a1,a2,a3,a4,a6) g)
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f v))`;
                 `ring_0 f:A`] EC_FAT_FORD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  SUBGOAL_THEN `ring_0 f = ring_sub f v (v:A)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_REFL]; ALL_TAC] THEN
  MATCH_MP_TAC EC_FAT_SUB THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `poly_const (f:A ring) v:(1->num)->A`]
    EC_FAT_FPOLY) THEN
  ASM_SIMP_TAC[POLY_CONST; POLY_EVAL_CONST]);;

(* Division undoes multiplication in a field.                               *)

(* A nonzero m in F(E/G) whose pullback is regular outside G and has order *)
(* at least n at the points of a finite set s outside G.                  *)

let DLC_MULTIPLIER = prove
 (`!f a1 a2 a3 a4 a6:A g n s.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ FINITE s
        ==> ?m. m IN ring_carrier(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
                ~(m = ring_0(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g))) /\
                (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g)
                     ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p
                                (ec_velu_pull(f,a1,a2,a3,a4,a6) g m)) /\
                (!p. p IN s /\ ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g)
                     ==> &n <= ec_ford(f,a1,a2,a3,a4,a6) p
                                (ec_velu_pull(f,a1,a2,a3,a4,a6) g m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_PULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(LABEL_TAC "hom" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] DLC_VELU_FFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `FINITE(s:(A#A)option->bool)` THEN
  SPEC_TAC(`s:(A#A)option->bool`,`s:(A#A)option->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [EXISTS_TAC `ring_1(ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g))` THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; NOT_IN_EMPTY] THEN
    USE_THEN "hom" (SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[EC_FORD_1; INT_LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:(A#A)option`; `s:(A#A)option->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `m:ecL` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) c /\ ~(c IN g)` THENL
   [ALL_TAC;
    EXISTS_TAC `m:ecL` THEN ASM_REWRITE_TAC[IN_INSERT] THEN
    X_GEN_TAC `p:(A#A)option` THEN
    ASM_CASES_TAC `p:(A#A)option = c` THEN ASM_SIMP_TAC[]] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `c:(A#A)option`] DLC_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `v = ec_velu_px(f:A ring,a1,a2,a3,a4,a6) g c` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `v:A`] VMB_XMINUS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `u = ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
                    (ec_velu_x(f,a1,a2,a3,a4,a6) g)
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f v))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub (ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g))
      (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) (ec_X f))
      (ec_fpoly(ec_velu(f,a1,a2,a3,a4,a6) g) (poly_const f v)) IN
    ring_carrier(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
    ec_velu_pull(f,a1,a2,a3,a4,a6) g
      (ring_sub (ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g))
        (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) (ec_X f))
        (ec_fpoly(ec_velu(f,a1,a2,a3,a4,a6) g) (poly_const f v))) = u`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_SUB] THEN
    USE_THEN "hom" (MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  ABBREV_TAC
   `u' = ring_sub (ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g))
           (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) (ec_X f))
           (ec_fpoly(ec_velu(f,a1,a2,a3,a4,a6) g) (poly_const f v))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_velu_pull(f,a1,a2,a3,a4,a6) g m IN
    ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    ~(ec_velu_pull(f,a1,a2,a3,a4,a6) g m =
      ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
                     `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                     `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g`; `m:ecL`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) u n IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ~(ring_pow (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) u n =
      ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_pull(f,a1,a2,a3,a4,a6) g
      (ring_mul (ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)) m
        (ring_pow (ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)) u' n)) =
    ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
      (ec_velu_pull(f,a1,a2,a3,a4,a6) g m)
      (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) u n)`
  ASSUME_TAC THENL
   [USE_THEN "hom" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. ec_curve(f:A ring,a1,a2,a3,a4,a6) p
        ==> ec_ford(f,a1,a2,a3,a4,a6) p
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ec_velu_pull(f,a1,a2,a3,a4,a6) g m)
                 (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6)) u n)) =
            ec_ford(f,a1,a2,a3,a4,a6) p
              (ec_velu_pull(f,a1,a2,a3,a4,a6) g m) +
            &n * ec_ford(f,a1,a2,a3,a4,a6) p u`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EC_FORD_MUL; EC_FORD_POW];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_mul (ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)) m
      (ring_pow (ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)) u' n)` THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g`) THEN
    USE_THEN "hom"
     (fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(INT_ARITH `&0 <= a /\ &0 <= b ==> &0 <= a + b:int`) THEN
    ASM_SIMP_TAC[INT_LE_MUL; INT_POS];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INSERT] THEN X_GEN_TAC `p:(A#A)option` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[] THENL
   [MP_TAC(ISPECL [`&n:int`; `ec_ford(f:A ring,a1,a2,a3,a4,a6) c u - &1`]
      INT_LE_MUL) THEN
    SUBGOAL_THEN
     `&0 <= ec_ford(f:A ring,a1,a2,a3,a4,a6) c
              (ec_velu_pull(f,a1,a2,a3,a4,a6) g m)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `&0 < ec_ford(f:A ring,a1,a2,a3,a4,a6) c u` THEN
    REWRITE_TAC[INT_POS] THEN INT_ARITH_TAC;
    MP_TAC(ISPECL [`&n:int`; `ec_ford(f:A ring,a1,a2,a3,a4,a6) p u`]
      INT_LE_MUL) THEN
    SUBGOAL_THEN
     `&n <= ec_ford(f:A ring,a1,a2,a3,a4,a6) p
              (ec_velu_pull(f,a1,a2,a3,a4,a6) g m) /\
      &0 <= ec_ford(f:A ring,a1,a2,a3,a4,a6) p u`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[INT_POS] THEN INT_ARITH_TAC]);;

let VELU_INVARIANT_FIELD = prove
 (`!f a1 a2 a3 a4 a6:A g z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ((!q. q IN g ==> ec_ftrans(f,a1,a2,a3,a4,a6) q z = z) <=>
             ?h. h IN ring_carrier(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
                 z = ec_velu_pull(f,a1,a2,a3,a4,a6) g h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `h:ecL`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    MATCH_MP_TAC VELU_PULL_INVARIANT THEN ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_PULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(LABEL_TAC "hom" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] DLC_VELU_FFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `z = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))` THENL
   [EXISTS_TAC `ring_0(ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g))` THEN
    ASM_REWRITE_TAC[RING_0] THEN
    USE_THEN "hom" (fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. q IN g ==> ec_curve(f:A ring,a1,a2,a3,a4,a6) q`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`] VIN_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o CONJUNCT1 o CONJUNCT2);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `z:ecL`] EC_FORD_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `s = {p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
             ~(ec_ford(f,a1,a2,a3,a4,a6) p z = &0)}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?n. !p. p IN s ==> --(ec_ford(f:A ring,a1,a2,a3,a4,a6) p z) <= &n`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\p. num_of_int(abs(ec_ford(f:A ring,a1,a2,a3,a4,a6) p z))`;
      `s:(A#A)option->bool`] FINITE_IMAGE) THEN
    ASM_REWRITE_TAC[num_FINITE; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `n:num` THEN
    X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:(A#A)option`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `n:num`; `s:(A#A)option->bool`]
    DLC_MULTIPLIER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:ecL` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ec_velu_pull(f,a1,a2,a3,a4,a6) g m IN
    ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    ~(ec_velu_pull(f,a1,a2,a3,a4,a6) g m =
      ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
                     `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                     `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g`; `m:ecL`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`;
                 `ring_mul (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) z
                    (ec_velu_pull(f,a1,a2,a3,a4,a6) g m)`]
    VELU_INVARIANT_POLY) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL];
      X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `q:(A#A)option`] EC_FTRANS) THEN
      ASM_SIMP_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
                 CONJUNCT1) THEN
      DISCH_THEN(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                     VELU_PULL_INVARIANT]);
      X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[EC_FORD_MUL] THEN
      ASM_CASES_TAC `(p:(A#A)option) IN s` THENL
       [SUBGOAL_THEN
         `--(ec_ford(f:A ring,a1,a2,a3,a4,a6) p z) <= &n /\
          &n <= ec_ford(f,a1,a2,a3,a4,a6) p
                  (ec_velu_pull(f,a1,a2,a3,a4,a6) g m)`
        MP_TAC THENL [ASM_SIMP_TAC[]; INT_ARITH_TAC];
        SUBGOAL_THEN `ec_ford(f:A ring,a1,a2,a3,a4,a6) p z = &0`
        SUBST1_TAC THENL
         [UNDISCH_TAC `~((p:(A#A)option) IN s)` THEN EXPAND_TAC "s" THEN
          ASM_REWRITE_TAC[IN_ELIM_THM];
          ASM_SIMP_TAC[INT_ADD_LID]]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:((1->num)->A)#((1->num)->A)`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  EXISTS_TAC
   `ring_div (ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g))
      (ec_fembed(ec_velu(f,a1,a2,a3,a4,a6) g) w) m` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g`]
    FIELD_HOMOMORPHISM_DIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th; FIELD_DIV_MUL_CANCEL]));;

(* ------------------------------------------------------------------------- *)
(* Divisibility of E(k), and the dual isogeny.                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* E(k) is divisible: [n] is surjective over an algebraically closed field.  *)
(* ------------------------------------------------------------------------- *)

(* A property closed under multiplication that holds for all but finitely  *)
(* many elements of an infinite group holds everywhere: x = (x y^-1) y for *)
(* any y such that neither y nor x y^-1 is one of the finitely many bad    *)
(* elements.                                                               *)

let DLD_GROUP_COFINITE = prove
 (`!G (P:A->bool).
        INFINITE(group_carrier G) /\
        FINITE {x | x IN group_carrier G /\ ~P x} /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G /\ P x /\ P y
               ==> P(group_mul G x y))
        ==> !x. x IN group_carrier G ==> P x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`group_carrier G:A->bool`;
    `{x | x IN group_carrier G /\ ~(P:A->bool) x} UNION
     IMAGE (\b. group_mul G (group_inv G b) (x:A))
           {x | x IN group_carrier G /\ ~(P:A->bool) x}`]
    INFINITE_AVOID_FINITE) THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM; DE_MORGAN_THM;
              NOT_EXISTS_THM] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `group_mul G x (group_inv G (y:A))`)) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_INV_MUL; GROUP_INV_INV;
               GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `x = group_mul G (group_mul G x (group_inv G y)) (y:A)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]]);;

(* For all x-coordinates u outside a finite set, every point (u,w) is a     *)
(* multiple n P: with [n] xi = (a/b, Y) in lowest terms, a point P with     *)
(* a(x(P)) = u b(x(P)) away from the exceptional set of EC_FSPEC_POW has    *)
(* n P = (u,v) with v = w or v = -w - a1 u - a3.                            *)

let DLD_MUL_COFINITE = prove
 (`!f a1 a2 a3 a4 a6:A n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0)
        ==> ?U. FINITE U /\
                !u w. ec_curve(f,a1,a2,a3,a4,a6) (SOME(u,w)) /\ ~(u IN U)
                      ==> ?p. ec_curve(f,a1,a2,a3,a4,a6) p /\
                              group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n =
                              SOME(u,w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_GENERIC_POW_X) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`x:ecL`; `y:ecL`; `a:(1->num)->A`; `b:(1->num)->A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `a:(1->num)->A`; `b:(1->num)->A`] EC_ROOT_FIBRES) THEN
  ASM_REWRITE_TAC[EXP_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_FSPEC_POW) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `S = {(x',y') | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x',y')) /\
                   ~(ec_fdef(f,a1,a2,a3,a4,a6) (x',y') (SOME(x,y)) /\
                     ec_fspec(f,a1,a2,a3,a4,a6) (x',y') (SOME(x,y)) =
                     group_pow (ec_group(f,a1,a2,a3,a4,a6))
                               (SOME(x',y')) n)}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `x IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FCURVE_GROUP) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_GENERIC_POINT) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`;
                   `ec_generic(f:A ring,a1,a2,a3,a4,a6)`; `n:num`]
      GROUP_POW) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN] THEN REWRITE_TAC[ec_fcurve; ec_generic] THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN; ec_fcurve; ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `(s0:A->bool) UNION
    IMAGE (\p. ec_fval(f:A ring,a1,a2,a3,a4,a6) p (x:ecL)) S` THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `w:A`] THEN
  REWRITE_TAC[IN_UNION; DE_MORGAN_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `x:ecL`; `a:(1->num)->A`; `b:(1->num)->A`;
                 `u:A`] EC_FAT_RATFUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((x0:A,y0:A) IN S)` MP_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~((u:A) IN
        IMAGE (\p. ec_fval(f:A ring,a1,a2,a3,a4,a6) p (x:ecL)) S)` THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(x0:A,y0:A)` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC EC_FVAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
  ASM_REWRITE_TAC[ec_fdef; ec_fspec] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_fval(f,a1,a2,a3,a4,a6) (x0,y0) (x:ecL) = (u:A)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [MATCH_MP_TAC EC_FVAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    fst(dest_const(fst(strip_comb(lhs(concl th))))) = "SOME")) THEN
  SPEC_TAC(`ec_fval(f,a1,a2,a3,a4,a6) (x0,y0) (y:ecL):A`,`v:A`) THEN
  X_GEN_TAC `v:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(u,v))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
      check (fun th -> rand(concl th) = `SOME(u:A,v:A)`)) THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `SOME(x0:A,y0:A)`;
                   `n:num`] GROUP_POW) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `v:A`; `w:A`] EC_CURVE_SAME_X) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THENL
   [EXISTS_TAC `SOME(x0:A,y0:A)` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ec_neg(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y0))` THEN
  ASM_SIMP_TAC[EC_CURVE_NEG] THEN
  SUBGOAL_THEN `(v:A) IN ring_carrier f /\ (w:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `SOME(x0:A,y0:A)`;
                 `n:num`] GROUP_INV_POW) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && rand(concl th) = `ring_0(f:A ring)`)) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let EC_MUL_SURJECTIVE = prove
 (`!f a1 a2 a3 a4 a6:A n q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(n = 0) /\ ec_curve(f,a1,a2,a3,a4,a6) q
        ==> ?p. ec_curve(f,a1,a2,a3,a4,a6) p /\
                group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL DLD_MUL_COFINITE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cof"))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
       ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) NONE n = NONE`
  ASSUME_TAC THENL
   [FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th; GROUP_POW_ID]) o
      check (fun th -> rand(concl th) = `NONE:(A#A)option`));
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `\r. ?p. ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
                          group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = r`]
    DLD_GROUP_COFINITE) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `q:(A#A)option`) THEN
    ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[IN]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[VME_CURVE_INFINITE];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE SOME {(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                          x IN U}` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; EC_CURVE_XSET_FINITE] THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `w:A`] THEN
    REWRITE_TAC[IN_IMAGE; option_INJ; UNWIND_THM1; IN_ELIM_PAIR_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o REWRITE_RULE[IN])
      ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "cof" (MP_TAC o SPECL [`u:A`; `w:A`]) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`r1:(A#A)option`; `r2:(A#A)option`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `p1:(A#A)option` STRIP_ASSUME_TAC)
                      (X_CHOOSE_THEN `p2:(A#A)option` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC
     `group_mul (ec_group(f:A ring,a1,a2,a3,a4,a6)) p1 p2` THEN
    SUBGOAL_THEN
     `p1 IN group_carrier(ec_group(f:A ring,a1,a2,a3,a4,a6)) /\
      p2 IN group_carrier(ec_group(f:A ring,a1,a2,a3,a4,a6))`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                     `p1:(A#A)option`; `p2:(A#A)option`] GROUP_MUL) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN];
      MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                     `p1:(A#A)option`; `p2:(A#A)option`; `n:num`]
        ABELIAN_GROUP_MUL_POW) THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The dual isogeny pointwise: phi-hat o phi = [n], phi o phi-hat = [n], and *)
(* phi-hat is a surjective homomorphism.                                     *)
(* ------------------------------------------------------------------------- *)

(* The chosen preimage in the definition of the dual.                      *)

let DLD_DUAL_SELECT = prove
 (`!f a1 a2 a3 a4 a6:A g q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g) q
        ==> ec_curve(f,a1,a2,a3,a4,a6)
              (@p. ec_curve(f,a1,a2,a3,a4,a6) p /\
                   ec_velu_map(f,a1,a2,a3,a4,a6) g p = q) /\
            ec_velu_map(f,a1,a2,a3,a4,a6) g
              (@p. ec_curve(f,a1,a2,a3,a4,a6) p /\
                   ec_velu_map(f,a1,a2,a3,a4,a6) g p = q) = q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
  MATCH_MP_TAC VELU_MAP_SURJECTIVE THEN ASM_REWRITE_TAC[]);;

let VELU_DUAL_COMPOSE = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> (!q. ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g) q
                 ==> ec_curve(f,a1,a2,a3,a4,a6)
                       (ec_velu_dual(f,a1,a2,a3,a4,a6) g q)) /\
            (!p. ec_curve(f,a1,a2,a3,a4,a6) p
                 ==> ec_velu_dual(f,a1,a2,a3,a4,a6) g
                       (ec_velu_map(f,a1,a2,a3,a4,a6) g p) =
                     group_pow (ec_group(f,a1,a2,a3,a4,a6)) p (CARD g)) /\
            (!q. ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g) q
                 ==> ec_velu_map(f,a1,a2,a3,a4,a6) g
                       (ec_velu_dual(f,a1,a2,a3,a4,a6) g q) =
                     group_pow (ec_group(ec_velu(f,a1,a2,a3,a4,a6) g)) q
                               (CARD g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    DVB_EC_GROUP_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ABELIAN_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ec_velu_dual] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `q:(A#A)option`]
      DLD_DUAL_SELECT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ASM_SMT_TAC[GROUP_POW];
    X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`;
                   `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g p`]
      DLD_DUAL_SELECT) THEN
    ASM_SIMP_TAC[VELU_MAP_CURVE] THEN
    SPEC_TAC(`@p'. ec_curve(f:A ring,a1,a2,a3,a4,a6) p' /\
                   ec_velu_map(f,a1,a2,a3,a4,a6) g p' =
                   ec_velu_map(f,a1,a2,a3,a4,a6) g p`,`p0:(A#A)option`) THEN
    X_GEN_TAC `p0:(A#A)option` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `p:(A#A)option`; `p0:(A#A)option`]
      VELU_MAP_FIBRES) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      VME_EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    ABBREV_TAC `G = ec_group(f:A ring,a1,a2,a3,a4,a6)` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `p0 = group_mul G (group_mul G p0 (group_inv G p)) (p:(A#A)option)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:((A#A)option)group`;
                   `group_mul G p0 (group_inv G (p:(A#A)option))`;
                   `p:(A#A)option`; `CARD(g:(A#A)option->bool)`]
      ABELIAN_GROUP_MUL_POW) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`G:((A#A)option)group`; `g:(A#A)option->bool`;
                   `group_mul G p0 (group_inv G (p:(A#A)option))`]
      VMB_SUBGROUP_POW_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_POW];
    X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `q:(A#A)option`]
      DLD_DUAL_SELECT) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`@p. ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
                  ec_velu_map(f,a1,a2,a3,a4,a6) g p = q`,`p0:(A#A)option`) THEN
    X_GEN_TAC `p0:(A#A)option` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL VELU_MAP_HOM) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`p0:(A#A)option`; `CARD(g:(A#A)option->bool)`] o
      MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[]]);;

let DLD_CARD_SUBGROUP_NZ = prove
 (`!G g:A->bool. g subgroup_of G /\ FINITE g ==> ~(CARD g = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[CARD_EQ_0] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  EXISTS_TAC `group_id G:A` THEN ASM_SIMP_TAC[IN_SUBGROUP_ID]);;

(* The facts of VELU_DUAL_COMPOSE, VELU_MAP_SURJECTIVE and                 *)
(* EC_MUL_SURJECTIVE in terms of the group carriers.                       *)

let DLD_DUAL_GROUP_FACTS = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> abelian_group(ec_group(f,a1,a2,a3,a4,a6)) /\
            group_homomorphism
              (ec_group(f,a1,a2,a3,a4,a6),
               ec_group(ec_velu(f,a1,a2,a3,a4,a6) g))
              (ec_velu_map(f,a1,a2,a3,a4,a6) g) /\
            (!q. q IN group_carrier(ec_group(ec_velu(f,a1,a2,a3,a4,a6) g))
                 ==> ec_velu_dual(f,a1,a2,a3,a4,a6) g q IN
                     group_carrier(ec_group(f,a1,a2,a3,a4,a6))) /\
            (!q. q IN group_carrier(ec_group(ec_velu(f,a1,a2,a3,a4,a6) g))
                 ==> ?p. p IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
                         ec_velu_map(f,a1,a2,a3,a4,a6) g p = q) /\
            (!p. p IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))
                 ==> ec_velu_dual(f,a1,a2,a3,a4,a6) g
                       (ec_velu_map(f,a1,a2,a3,a4,a6) g p) =
                     group_pow (ec_group(f,a1,a2,a3,a4,a6)) p (CARD g)) /\
            (!r. r IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))
                 ==> ?p. p IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
                         group_pow (ec_group(f,a1,a2,a3,a4,a6)) p (CARD g) =
                         r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `g:(A#A)option->bool`]
    DLD_CARD_SUBGROUP_NZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL VME_VELU_GROUP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC VELU_MAP_HOM THEN ASM_REWRITE_TAC[];
    MP_TAC(SPEC_ALL VELU_DUAL_COMPOSE) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC VELU_MAP_SURJECTIVE THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPEC_ALL VELU_DUAL_COMPOSE) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_MUL_SURJECTIVE THEN
    ASM_REWRITE_TAC[]]);;

let VELU_DUAL_HOM = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> group_epimorphism
              (ec_group(ec_velu(f,a1,a2,a3,a4,a6) g),
               ec_group(f,a1,a2,a3,a4,a6))
              (ec_velu_dual(f,a1,a2,a3,a4,a6) g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DLD_DUAL_GROUP_FACTS) THEN
  POP_ASSUM(K ALL_TAC) THEN
  SPEC_TAC(`CARD(g:(A#A)option->bool)`,`n:num`) THEN
  SPEC_TAC(`ec_velu_dual(f:A ring,a1,a2,a3,a4,a6) g`,
           `d:(A#A)option->(A#A)option`) THEN
  SPEC_TAC(`ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g`,
           `h:(A#A)option->(A#A)option`) THEN
  SPEC_TAC(`ec_group(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`,
           `G':((A#A)option)group`) THEN
  SPEC_TAC(`ec_group(f:A ring,a1,a2,a3,a4,a6)`,
           `G:((A#A)option)group`) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cur") (CONJUNCTS_THEN2 (LABEL_TAC "sur")
     (CONJUNCTS_THEN2 (LABEL_TAC "dm") (LABEL_TAC "mus")))))) THEN
  SUBGOAL_THEN
   `!p. p IN group_carrier G
        ==> (h:(A#A)option->(A#A)option) p IN group_carrier G'`
  (LABEL_TAC "hcar") THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (d:(A#A)option->(A#A)option) (group_carrier G') =
    group_carrier G`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE] THEN
    X_GEN_TAC `r:(A#A)option` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `q:(A#A)option`
        (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      USE_THEN "cur" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      REMOVE_THEN "mus" (MP_TAC o SPEC `r:(A#A)option`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `p:(A#A)option`
        (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
      EXISTS_TAC `(h:(A#A)option->(A#A)option) p` THEN
      USE_THEN "dm" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "hcar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[group_epimorphism; GROUP_HOMOMORPHISM; SUBSET_REFL] THEN
  MAP_EVERY X_GEN_TAC [`q1:(A#A)option`; `q2:(A#A)option`] THEN
  STRIP_TAC THEN
  REMOVE_THEN "sur" (fun th ->
    MP_TAC(SPEC `q2:(A#A)option` th) THEN
    MP_TAC(SPEC `q1:(A#A)option` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p1:(A#A)option`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  DISCH_THEN(X_CHOOSE_THEN `p2:(A#A)option`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  MP_TAC(ISPECL [`G:((A#A)option)group`; `G':((A#A)option)group`;
                 `h:(A#A)option->(A#A)option`] GROUP_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`p1:(A#A)option`; `p2:(A#A)option`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "dm" (fun th ->
    ASM_SIMP_TAC[th; GROUP_MUL; ABELIAN_GROUP_MUL_POW]));;

(* ------------------------------------------------------------------------- *)
(* The kernel of the dual: phi_G(E[n]) has n elements.                       *)
(* ------------------------------------------------------------------------- *)

let DLD_CARD_UNIFORM_FIBRES = prove
 (`!(h:A->B) s k.
        FINITE s /\
        (!x. x IN s ==> CARD {y | y IN s /\ h y = h x} = k)
        ==> CARD s = CARD(IMAGE h s) * k`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CARD_EQ_NSUM] THEN
  MP_TAC(ISPECL [`h:A->B`; `(\x. 1):A->num`; `s:A->bool`] NSUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS `nsum (IMAGE (h:A->B) s) (\y. k)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARD_EQ_NSUM THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:A->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ASM_SIMP_TAC[NSUM_CONST; FINITE_IMAGE]]);;

(* If the fibres of h on an abelian group are the cosets of a finite      *)
(* subgroup g with n elements, and G[n] has n^2 elements, then h(G[n]) has *)
(* n elements.                                                             *)

let DLD_IMAGE_TORSION_CARD = prove
 (`!G (g:A->bool) (h:A->B) n.
        abelian_group G /\ g subgroup_of G /\ FINITE g /\ CARD g = n /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> (h y = h x <=> group_mul G y (group_inv G x) IN g)) /\
        FINITE {x | x IN group_carrier G /\ group_pow G x n = group_id G} /\
        CARD {x | x IN group_carrier G /\ group_pow G x n = group_id G} =
        n EXP 2
        ==> CARD (IMAGE h {x | x IN group_carrier G /\
                               group_pow G x n = group_id G}) = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `g:A->bool`] DLD_CARD_SUBGROUP_NZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x:A. x IN g ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN g ==> group_pow G x n = group_id G`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `g:A->bool`; `x:A`]
      VMB_SUBGROUP_POW_CARD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `t = {x:A | x IN group_carrier G /\ group_pow G x n = group_id G}` THEN
  MP_TAC(ISPECL [`h:A->B`; `t:A->bool`; `n:num`] DLD_CARD_UNIFORM_FIBRES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G /\ group_pow G x n = group_id G`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(x:A) IN t` THEN EXPAND_TAC "t" THEN
      REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{y | y IN t /\ (h:A->B) y = h x} = IMAGE (\r. group_mul G r x) g`
    SUBST1_TAC THENL
     [EXPAND_TAC "t" THEN GEN_REWRITE_TAC I [EXTENSION] THEN
      X_GEN_TAC `y:A` THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
      EQ_TAC THENL
       [STRIP_TAC THEN EXISTS_TAC `group_mul G y (group_inv G x):A` THEN
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                     GROUP_MUL_RID] THEN
        ASM_MESON_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `r:A`
          (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        SUBGOAL_THEN `(r:A) IN group_carrier G` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_MUL; ABELIAN_GROUP_MUL_POW; GROUP_MUL_LID;
                     GROUP_ID] THEN
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_RID]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `CARD(g:A->bool)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[GROUP_MUL_RCANCEL];
    ALL_TAC] THEN
  REWRITE_TAC[EXP_2; EQ_MULT_RCANCEL] THEN ASM_MESON_TAC[]);;

let VELU_DUAL_KERNEL = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ~(ring_char f divides CARD g)
        ==> FINITE {q | ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g) q /\
                        ec_velu_dual(f,a1,a2,a3,a4,a6) g q = NONE} /\
            CARD {q | ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g) q /\
                      ec_velu_dual(f,a1,a2,a3,a4,a6) g q = NONE} = CARD g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `CARD(g:(A#A)option->bool)`] EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL VELU_DUAL_COMPOSE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "dm") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `{q | ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g) q /\
         ec_velu_dual(f,a1,a2,a3,a4,a6) g q = NONE} =
    IMAGE (ec_velu_map(f,a1,a2,a3,a4,a6) g)
      {p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
           group_pow (ec_group(f,a1,a2,a3,a4,a6)) p (CARD g) = NONE}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `q:(A#A)option` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN EQ_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `g:(A#A)option->bool`; `q:(A#A)option`]
        VELU_MAP_SURJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `p:(A#A)option`
        (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
      EXISTS_TAC `p:(A#A)option` THEN ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "dm" (MP_TAC o SPEC `p:(A#A)option`) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `p:(A#A)option`
        (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VELU_MAP_CURVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REMOVE_THEN "dm" (MP_TAC o SPEC `p:(A#A)option`) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    DVB_EC_GROUP_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `g:(A#A)option->bool`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g`;
                 `CARD(g:(A#A)option->bool)`] DLD_IMAGE_TORSION_CARD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC VELU_MAP_FIBRES THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Remove the type abbreviation.                                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The dual isogeny is a rational map.                                       *)
(* ------------------------------------------------------------------------- *)

(* A ring monomorphism reflects the Weierstrass equation.                   *)

let DLE_CURVE_MONO = prove
 (`!K K' (h:A->B) c1 c2 c3 c4 c6 u v.
        ring_monomorphism(K',K) h /\
        c1 IN ring_carrier K' /\ c2 IN ring_carrier K' /\
        c3 IN ring_carrier K' /\ c4 IN ring_carrier K' /\
        c6 IN ring_carrier K' /\ u IN ring_carrier K' /\
        v IN ring_carrier K' /\
        ec_curve(K,h c1,h c2,h c3,h c4,h c6) (SOME(h u,h v))
        ==> ec_curve(K',c1,c2,c3,c4,c6) (SOME(u,v))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIND_ASSUM (fun th -> MP_TAC(RING_MONOMORPHIC_IMAGE_RULE th
   `ring_add K' (ring_pow K' v 2)
      (ring_add K' (ring_mul K' c1 (ring_mul K' u v)) (ring_mul K' c3 v)) =
    ring_add K' (ring_pow K' u 3)
      (ring_add K' (ring_mul K' c2 (ring_pow K' u 2))
                   (ring_add K' (ring_mul K' c4 u) (c6:A)))`))
   `ring_monomorphism(K',K) (h:A->B)` THEN
  ASM_REWRITE_TAC[]);;

(* A finite cover of a set of pairs.                                        *)

let DLE_FINITE_COVER = prove
 (`!(P:A->B->bool) Q R S (W:C->D->bool) (k:C#D->A#B).
        (!x y. P x y /\ Q x y /\ R x y /\ ~S x y
               ==> ?x' y'. W x' y' /\ k(x',y') = (x,y))
        ==> FINITE {(x,y) | P x y /\ ~Q x y}
            ==> FINITE {(x,y) | P x y /\ ~R x y}
                ==> FINITE {(x,y) | W x y}
                    ==> FINITE {(x,y) | P x y /\ ~S x y}`,
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{(x,y) | (P:A->B->bool) x y /\ ~Q x y} UNION
              {(x,y) | P x y /\ ~R x y} UNION
              IMAGE (k:C#D->A#B) {(x,y) | (W:C->D->bool) x y}` THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_UNION;
              IN_IMAGE; EXISTS_PAIR_THM] THEN
  ASM_SMT_TAC[]);;

(* Multiples of the generic point lie on E over the function field.        *)

let DLE_GENERIC_POW_CURVE = prove
 (`!f a1 a2 a3 a4 a6:A n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6))
              (group_pow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                         (ec_generic(f,a1,a2,a3,a4,a6)) n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`;
    `ec_generic(f:A ring,a1,a2,a3,a4,a6)`; `n:num`] GROUP_POW) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[EC_GENERIC_ODD]);;

(* The coordinates of n xi are invariant under translation by q if         *)
(* n q = O.                                                                 *)

let DLE_POW_INVARIANT = prove
 (`!f a1 a2 a3 a4 a6:A q n x y.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) q /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) q n = NONE /\
        group_pow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                  (ec_generic(f,a1,a2,a3,a4,a6)) n = SOME(x,y)
        ==> ec_ftrans(f,a1,a2,a3,a4,a6) q x = x /\
            ec_ftrans(f,a1,a2,a3,a4,a6) q y = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2 (LABEL_TAC "id")
     (K ALL_TAC))))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCONST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom")
   (MP_TAC o SPEC `q:(A#A)option` o CONJUNCT1)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_generic(f:A ring,a1,a2,a3,a4,a6) IN
    group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
    ec_fconst(f:A ring,a1,a2,a3,a4,a6) q IN
    group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "car" SUBST1_TAC THEN REWRITE_TAC[IN] THEN
    ASM_SIMP_TAC[EC_GENERIC_ODD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
      (ec_fconst(f,a1,a2,a3,a4,a6) q) n =
    group_id(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [REMOVE_THEN "hom" (MP_TAC o SPECL [`q:(A#A)option`; `n:num`] o
      MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      VME_EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[ec_fconst; ec_map];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SOME(x:ecL,y:ecL) IN group_carrier(ec_group(ec_fcurve(f:A ring,
                                           a1,a2,a3,a4,a6)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `SOME(x:ecL,y:ecL)`)) THEN
    MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_map (ec_ftrans(f:A ring,a1,a2,a3,a4,a6) q) (SOME(x:ecL,y:ecL)) =
    SOME(x,y)`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[ec_map; option_INJ; PAIR_EQ]] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`] EC_FTRANS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`] EC_FTRANS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`ec_generic(f:A ring,a1,a2,a3,a4,a6)`; `n:num`] o
    MATCH_MP GROUP_HOMOMORPHISM_POW o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  MP_TAC(ISPECL [`ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`;
                 `ec_generic(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fconst(f:A ring,a1,a2,a3,a4,a6) q`; `n:num`]
    ABELIAN_GROUP_MUL_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "id" (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC GROUP_MUL_RID THEN ASM_REWRITE_TAC[]);;

let DLE_FINITE = prove
 (`!f a1 a2 a3 a4 a6 b4 b6:A (h:ecL->ecL)
    (m:(A#A)option->(A#A)option) (d:(A#A)option->(A#A)option) n X Y u v.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        group_pow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                  (ec_generic(f,a1,a2,a3,a4,a6)) n = SOME(X,Y) /\
        u IN ring_carrier(ec_ffield(f,a1,a2,a3,b4,b6)) /\
        v IN ring_carrier(ec_ffield(f,a1,a2,a3,b4,b6)) /\
        h u = X /\ h v = Y /\ m NONE = NONE /\
        (!q. ec_curve(f,a1,a2,a3,b4,b6) q
             ==> ?p. ec_curve(f,a1,a2,a3,a4,a6) p /\ m p = q) /\
        (!x0 y0 x1 y1 z c.
             ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
             m(SOME(x0,y0)) = SOME(x1,y1) /\
             ec_fat(f,a1,a2,a3,b4,b6) (x1,y1) z c
             ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) (h z) c) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p
             ==> d(m p) = group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n)
        ==> FINITE {(x,y) | ec_curve(f,a1,a2,a3,b4,b6) (SOME(x,y)) /\
                            ~(ec_fdef(f,a1,a2,a3,b4,b6) (x,y) (SOME(u,v)) /\
                              ec_fspec(f,a1,a2,a3,b4,b6) (x,y) (SOME(u,v)) =
                              d(SOME(x,y)))}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
   ["fld"; "c1"; "c2"; "c3"; "c4"; "c6"; "b4"; "b6"; "disc"; "pn";
    "u"; "v"; "hu"; "hv"; "m0"; "sur"; "val"; "dual"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_FSPEC_POW) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `b4:A`; `b6:A`; `v:ecL`]
    EC_FREG_COFINITE) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `b4:A`; `b6:A`; `u:ecL`]
    EC_FREG_COFINITE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC DLE_FINITE_COVER THEN
  EXISTS_TAC `\p:A#A. ec_coords((m:(A#A)option->(A#A)option) (SOME p))` THEN
  REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bad")))) THEN
  REMOVE_THEN "sur" (MP_TAC o SPEC `SOME(x1:A,y1:A)`) THEN
  ASM_REWRITE_TAC[EXISTS_OPTION_THM; EXISTS_PAIR_THM; option_DISTINCT] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`x0:A`; `y0:A`] THEN ASM_REWRITE_TAC[ec_coords] THEN
  SUBGOAL_THEN
   `ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) X
          (ec_fval(f:A ring,a1,a2,a3,b4,b6) (x1,y1) u)`
  ASSUME_TAC THENL
   [USE_THEN "hu" (SUBST1_TAC o SYM) THEN USE_THEN "val" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`x1:A`; `y1:A`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `b4:A`; `b6:A`;
                   `x1:A`; `y1:A`; `u:ecL`] EC_FREG) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) Y
          (ec_fval(f:A ring,a1,a2,a3,b4,b6) (x1,y1) v)`
  ASSUME_TAC THENL
   [USE_THEN "hv" (SUBST1_TAC o SYM) THEN USE_THEN "val" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`x1:A`; `y1:A`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `b4:A`; `b6:A`;
                   `x1:A`; `y1:A`; `v:ecL`] EC_FREG) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `Y:ecL`;
                 `ec_fval(f:A ring,a1,a2,a3,b4,b6) (x1,y1) v`] EC_FVAL) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `X:ecL`;
                 `ec_fval(f:A ring,a1,a2,a3,b4,b6) (x1,y1) u`] EC_FVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  REMOVE_THEN "dual" (MP_TAC o SPEC `SOME(x0:A,y0:A)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_freg(f,a1,a2,a3,a4,a6) (x0,y0) X /\
    ec_freg(f:A ring,a1,a2,a3,a4,a6) (x0,y0) Y`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_freg] THEN CONJ_TAC THENL
     [EXISTS_TAC `ec_fval(f:A ring,a1,a2,a3,b4,b6) (x1,y1) u`;
      EXISTS_TAC `ec_fval(f:A ring,a1,a2,a3,b4,b6) (x1,y1) v`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "bad" MP_TAC THEN REWRITE_TAC[ec_fdef; ec_fspec] THEN
  ASM_REWRITE_TAC[]);;

let DLE_ABSTRACT = prove
 (`!f a1 a2 a3 a4 a6 b4 b6:A g (h:ecL->ecL)
    (m:(A#A)option->(A#A)option) (d:(A#A)option->(A#A)option) n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        (!q. q IN g
             ==> ec_curve(f,a1,a2,a3,a4,a6) q /\
                 group_pow (ec_group(f,a1,a2,a3,a4,a6)) q n = NONE) /\
        ring_monomorphism(ec_ffield(f,a1,a2,a3,b4,b6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) h /\
        (!c. c IN ring_carrier f
             ==> h(ec_fpoly(f,a1,a2,a3,b4,b6) (poly_const f c)) =
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
        (!z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
             (!q. q IN g ==> ec_ftrans(f,a1,a2,a3,a4,a6) q z = z)
             ==> ?w. w IN ring_carrier(ec_ffield(f,a1,a2,a3,b4,b6)) /\
                     z = h w) /\
        m NONE = NONE /\
        (!q. ec_curve(f,a1,a2,a3,b4,b6) q
             ==> ?p. ec_curve(f,a1,a2,a3,a4,a6) p /\ m p = q) /\
        (!x0 y0 x1 y1 z c.
             ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
             m(SOME(x0,y0)) = SOME(x1,y1) /\
             ec_fat(f,a1,a2,a3,b4,b6) (x1,y1) z c
             ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) (h z) c) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p
             ==> d(m p) = group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n)
        ==> ?u v.
              u IN ring_carrier(ec_ffield(f,a1,a2,a3,b4,b6)) /\
              v IN ring_carrier(ec_ffield(f,a1,a2,a3,b4,b6)) /\
              ec_curve(ec_ffield(f,a1,a2,a3,b4,b6),
                       ec_fpoly(f,a1,a2,a3,b4,b6) (poly_const f a1),
                       ec_fpoly(f,a1,a2,a3,b4,b6) (poly_const f a2),
                       ec_fpoly(f,a1,a2,a3,b4,b6) (poly_const f a3),
                       ec_fpoly(f,a1,a2,a3,b4,b6) (poly_const f a4),
                       ec_fpoly(f,a1,a2,a3,b4,b6) (poly_const f a6))
                      (SOME(u,v)) /\
              FINITE {(x,y) | ec_curve(f,a1,a2,a3,b4,b6) (SOME(x,y)) /\
                              ~(ec_fdef(f,a1,a2,a3,b4,b6) (x,y) (SOME(u,v)) /\
                                ec_fspec(f,a1,a2,a3,b4,b6) (x,y) (SOME(u,v)) =
                                d(SOME(x,y)))}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
   ["acf"; "c1"; "c2"; "c3"; "c4"; "c6"; "b4"; "b6"; "disc"; "nz";
    "gq"; "mono"; "hc"; "inv"; "m0"; "sur"; "val"; "dual"]
   (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_GENERIC_POW_X) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`X:ecL`; `Y:ecL`; `pa:(1->num)->A`; `pb:(1->num)->A`]
  THEN DISCH_THEN(LABEL_TAC "pn" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ec_curve(ec_ffield(f:A ring,a1,a2,a3,a4,a6),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a2),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a4),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a6))
            (SOME(X:ecL,Y))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ec_fcurve] THEN USE_THEN "pn" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC DLE_GENERIC_POW_CURVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `X IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    Y IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> not(is_eq(concl th)) &&
      rand(concl th) = `SOME(X:ecL,Y:ecL)`)) THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN g
        ==> ec_ftrans(f:A ring,a1,a2,a3,a4,a6) q X = X /\
            ec_ftrans(f,a1,a2,a3,a4,a6) q Y = Y`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    REMOVE_THEN "gq" (MP_TAC o SPEC `q:(A#A)option`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC DLE_POW_INVARIANT THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?u v. u IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,b4,b6)) /\
          v IN ring_carrier(ec_ffield(f,a1,a2,a3,b4,b6)) /\
          (h:ecL->ecL) u = X /\ h v = Y`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "inv" (fun th ->
      MP_TAC(SPEC `Y:ecL` th) THEN MP_TAC(SPEC `X:ecL` th)) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`u:ecL`; `v:ecL`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      `ec_ffield(f:A ring,a1,a2,a3,b4,b6)`; `h:ecL->ecL`;
      `ec_fpoly(f:A ring,a1,a2,a3,b4,b6) (poly_const f a1)`;
      `ec_fpoly(f:A ring,a1,a2,a3,b4,b6) (poly_const f a2)`;
      `ec_fpoly(f:A ring,a1,a2,a3,b4,b6) (poly_const f a3)`;
      `ec_fpoly(f:A ring,a1,a2,a3,b4,b6) (poly_const f a4)`;
      `ec_fpoly(f:A ring,a1,a2,a3,b4,b6) (poly_const f a6)`;
      `u:ecL`; `v:ecL`] DLE_CURVE_MONO) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[EC_FCOEFF_IN];
    MATCH_MP_TAC(ISPECL
     [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `b4:A`; `b6:A`;
      `h:ecL->ecL`; `m:(A#A)option->(A#A)option`;
      `d:(A#A)option->(A#A)option`; `n:num`; `X:ecL`; `Y:ecL`;
      `u:ecL`; `v:ecL`] DLE_FINITE) THEN
    ASM_REWRITE_TAC[]]);;

let VELU_DUAL_RATIONAL = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> ?u v.
              u IN ring_carrier(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
              v IN ring_carrier(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
              ec_curve(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g),
                       ec_fpoly(ec_velu(f,a1,a2,a3,a4,a6) g) (poly_const f a1),
                       ec_fpoly(ec_velu(f,a1,a2,a3,a4,a6) g) (poly_const f a2),
                       ec_fpoly(ec_velu(f,a1,a2,a3,a4,a6) g) (poly_const f a3),
                       ec_fpoly(ec_velu(f,a1,a2,a3,a4,a6) g) (poly_const f a4),
                       ec_fpoly(ec_velu(f,a1,a2,a3,a4,a6) g) (poly_const f a6))
                      (SOME(u,v)) /\
              FINITE {(x,y) | ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g)
                                       (SOME(x,y)) /\
                              ~(ec_fdef(ec_velu(f,a1,a2,a3,a4,a6) g) (x,y)
                                  (SOME(u,v)) /\
                                ec_fspec(ec_velu(f,a1,a2,a3,a4,a6) g) (x,y)
                                  (SOME(u,v)) =
                                ec_velu_dual(f,a1,a2,a3,a4,a6) g
                                  (SOME(x,y)))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_PULL) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_DUAL_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(CARD(g:(A#A)option->bool) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `NONE:(A#A)option` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN g
        ==> ec_curve(f,a1,a2,a3,a4,a6) q /\
            group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) q (CARD g) = NONE`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                   `g:(A#A)option->bool`; `q:(A#A)option`]
      VMB_SUBGROUP_POW_CARD) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      VME_EC_GROUP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
        (!q. q IN g ==> ec_ftrans(f,a1,a2,a3,a4,a6) q z = z)
        ==> ?w. w IN ring_carrier(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
                z = ec_velu_pull(f,a1,a2,a3,a4,a6) g w`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:ecL` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `z:ecL`] VELU_INVARIANT_FIELD) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g NONE = NONE`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ec_velu_map]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. ec_curve(ec_velu(f:A ring,a1,a2,a3,a4,a6) g) q
        ==> ?p. ec_curve(f,a1,a2,a3,a4,a6) p /\
                ec_velu_map(f,a1,a2,a3,a4,a6) g p = q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC VELU_MAP_SURJECTIVE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x0 y0 x1 y1 z c.
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_velu_map(f,a1,a2,a3,a4,a6) g (SOME(x0,y0)) = SOME(x1,y1) /\
        ec_fat(ec_velu(f:A ring,a1,a2,a3,a4,a6) g) (x1,y1) z c
        ==> ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ec_velu_pull(f,a1,a2,a3,a4,a6) g z) c`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC VELU_PULL_VALUES THEN
    MAP_EVERY EXISTS_TAC [`x1:A`; `y1:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
    `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`; `g:(A#A)option->bool`;
    `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g`;
    `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g`;
    `ec_velu_dual(f:A ring,a1,a2,a3,a4,a6) g`; `CARD(g:(A#A)option->bool)`]
   DLE_ABSTRACT) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_velu]) THEN REWRITE_TAC[ec_velu] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Remove the type abbreviation.                                             *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "ecL";;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecdual_iface;;
type_invention_error := ellport_ecdual_tie;;
