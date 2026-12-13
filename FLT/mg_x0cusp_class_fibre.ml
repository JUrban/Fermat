(* ========================================================================= *)
(* THE HECKE CORRESPONDENCES OF X_0(p) ON THE TWO CUSPS.                     *)
(*                                                                           *)
(* Let k be an algebraically closed field with a homomorphism h from the     *)
(* rationals, p a prime, F n the function field of X_0(n) over k (the base   *)
(* change of the field of the j(q^d), d dividing n), and for a prime l let   *)
(* alpha (the inclusion) and beta (q to q^l) be the two maps of F p into     *)
(* F (p l). The Hecke correspondence at l sends a divisor of F p to the      *)
(* push forward along alpha of its pull back along beta. On the cusps:       *)
(*                                                                           *)
(*   l other than p:  each cusp goes to (1 + l) times itself                 *)
(*                    (HECKE_DIV_BAR_CUSP, for both cusps);                  *)
(*   l = p:           (infinity) goes to p (infinity), and (0) goes to       *)
(*                    (0) + (p - 1) (infinity)                               *)
(*                    (HECKE_DIV_BAR_SELF_CUSP_INFTY,                        *)
(*                     HECKE_DIV_BAR_SELF_CUSP_ZERO).                        *)
(*                                                                           *)
(* How it goes. A place of F (p l) at which one of j, j(q^p), j(q^l),        *)
(* j(q^(p l)) has a pole has a cusp as its trace on F p along alpha and      *)
(* along beta, and on F l along the inclusion and along q to q^p (a place    *)
(* of prime level at which j or j(q^n) has a pole is one of the two cusps:   *)
(* MODULAR_FUNCTION_FIELD_BAR_PRIME_POLE_CUSP, by the theorem on the two     *)
(* cusps and the Fricke involution). The orders of the j(q^d) at the cusps   *)
(* of prime level then tie the four orders at the place to each other, and   *)
(* for l other than p the trace along alpha is the trace along beta. For     *)
(* l = p the place of the q-expansion is alone over (infinity) along beta,   *)
(* and the fundamental identity along alpha counts the places over (0).      *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0cusp_class_fibre_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_degen_degrees.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/curvetaterank.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/cuspidaldivisor.ml";;
type_invention_error := false;;
needs "FLT/jzerocuspdiv.ml";;
type_invention_error := false;;
needs "FLT/modcurve_tubeequation.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/modcurve_bcconstants.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/curvecorrdegree.ml";;

let mg_x0cusp_class_fibre_saved_interface = !the_interface;;
prioritize_real();;
prioritize_int();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The trace of a place along an algebraic extension is a place, and the     *)
(* orders at the place are one multiple of the orders at the trace.          *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_TRACE_ORD = prove
 (`!k l l' (h:A->B) (j:B->C) w.
        field_extension (k,l) h /\ algebraic_extension (l,l') j /\
        curve_place (k,l') (j o h) w
        ==> curve_place (k,l) h {y | y IN ring_carrier l /\ j y IN w} /\
            ?e. !x. x IN ring_carrier l
                    ==> curve_ord l' w (j x) =
                        &e * curve_ord l
                               {y | y IN ring_carrier l /\ j y IN w} x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `w:C->bool`] CURVE_PLACE_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC
   `ramification_index
     (subring_generated l {y | y IN ring_carrier l /\ (j:B->C) y IN w},
      subring_generated l' w) j
     {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}` THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MATCH_MP_TAC CURVE_ORD_RESTRICT THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
  ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The two maps of the Hecke correspondence are the identity on the          *)
(* constants: places and their degrees are the same over either map.         *)
(* ------------------------------------------------------------------------- *)

let HECKE_BAR_PLACE_CONG = prove
 (`!(k:A ring) n m
    (l':(((1->num)->A)#((1->num)->A)->bool)ring).
        field k /\ ~(m = 0)
        ==> curve_place (k,l') (hecke_alpha_bar k n m o laurent_const k) =
            curve_place (k,l') (laurent_const k) /\
            curve_place (k,l') (hecke_beta_bar k n m o laurent_const k) =
            curve_place (k,l') (laurent_const k) /\
            curve_place_degree
             (k,l') (hecke_alpha_bar k n m o laurent_const k) =
            curve_place_degree (k,l') (laurent_const k) /\
            curve_place_degree
             (k,l') (hecke_beta_bar k n m o laurent_const k) =
            curve_place_degree (k,l') (laurent_const k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l':(((1->num)->A)#((1->num)->A)->bool)ring`;
    `hecke_alpha_bar (k:A ring) n m o laurent_const k`;
    `laurent_const (k:A ring)`] CURVE_PLACE_CONG) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l':(((1->num)->A)#((1->num)->A)->bool)ring`;
    `hecke_beta_bar (k:A ring) n m o laurent_const k`;
    `laurent_const (k:A ring)`] CURVE_PLACE_CONG) THEN
  ASM_SIMP_TAC[o_THM; hecke_alpha_bar; hecke_beta_bar;
               LAURENT_QEXPAND_CONST] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The functions j and j(q^d), d dividing n, in the field of level n.        *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FUNCTION_FIELD_BAR_JQ_IN = prove
 (`!(k:A ring) (h:real->A) n.
        field k /\ ring_homomorphism(rational_field,k) h
        ==> laurent_coeffmap (rational_field,k) h
             (modular_jq rational_field) IN
            ring_carrier(modular_function_field_bar k h n) /\
            !d. ~(d = 0) /\ d divides n
                ==> laurent_coeffmap (rational_field,k) h
                     (laurent_qexpand rational_field d
                       (modular_jq rational_field)) IN
                    ring_carrier(modular_function_field_bar k h n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM MODULAR_JBAR; modular_function_field_bar] THEN
    ASM_SIMP_TAC[MODULAR_JBAR_IN_BASE_CHANGE];
    ALL_TAC] THEN
  X_GEN_TAC `d:num` THEN STRIP_TAC THEN
  REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP; LAURENT_QEXPAND; MODULAR_JQ; IN_UNION;
               FIELD_RATIONAL_FIELD] THEN
  DISJ2_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
  MATCH_MP_TAC X0_FULL_QEXPAND_MODULAR_JQ THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* At prime level n a place at which j or j(q^n) has a pole is one of the    *)
(* two cusps: for j this is the theorem on the two cusps; the Fricke         *)
(* involution exchanges j and j(q^n), and the image of the place under it    *)
(* is then a cusp, at which the orders of both are known.                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FUNCTION_FIELD_BAR_PRIME_POLE_CUSP = prove
 (`!(k:A ring) (h:real->A) n v.
     field k /\ ring_homomorphism(rational_field,k) h /\ prime n /\
     curve_place (k,modular_function_field_bar k h n) (laurent_const k) v /\
     (curve_ord (modular_function_field_bar k h n) v
        (laurent_coeffmap (rational_field,k) h
          (modular_jq rational_field)) < &0 \/
      curve_ord (modular_function_field_bar k h n) v
        (laurent_coeffmap (rational_field,k) h
          (laurent_qexpand rational_field n
            (modular_jq rational_field))) < &0)
     ==> v = cusp_infty_bar k h n \/ v = cusp_zero_bar k h n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  SUBGOAL_THEN `~(n = 0) /\ 0 < n` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `n:num`]
    MODULAR_FUNCTION_FIELD_BAR_JQ_IN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `n:num`)) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!u. curve_place (k,modular_function_field_bar k h n) (laurent_const k) u /\
        curve_ord (modular_function_field_bar k h n) u
          (laurent_coeffmap (rational_field,k) h
            (modular_jq rational_field)) < &0
        ==> u = cusp_infty_bar (k:A ring) h n \/ u = cusp_zero_bar k h n`
  (LABEL_TAC "t1") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EQ_CUSP_INFTY_BAR_OR_EQ_CUSP_ZERO_BAR THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `modular_function_field_bar (k:A ring) h n`;
      `laurent_const (k:A ring)`;
      `u:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `laurent_coeffmap (rational_field,k) (h:real->A)
         (modular_jq rational_field)`] CURVE_PLACE_NOT_MEM_ORD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
   [REMOVE_THEN "t1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord (modular_function_field_bar k h n) v
      (laurent_coeffmap (rational_field,k) (h:real->A)
        (modular_jq rational_field)) < &0`
   (fun th -> REMOVE_THEN "t1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[th]) THEN
  ABBREV_TAC `fri = fricke_involution_bar (k:A ring) h n` THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `n:num`]
    FRICKE_INVOLUTION_BAR_IN_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `is_fricke_aut_full n (fricke_involution_full n)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IS_FRICKE_AUT_FULL_FRICKE_INVOLUTION_FULL_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(fri:(((1->num)->A)#((1->num)->A)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))
     (laurent_coeffmap (rational_field,k) (h:real->A)
       (laurent_qexpand rational_field n (modular_jq rational_field))) =
    laurent_coeffmap (rational_field,k) h (modular_jq rational_field) /\
    fri (laurent_coeffmap (rational_field,k) h (modular_jq rational_field)) =
    laurent_coeffmap (rational_field,k) h
      (laurent_qexpand rational_field n (modular_jq rational_field))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "fri" THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `n:num`; `n:num`; `1`]
        FRICKE_INVOLUTION_BAR_COEFFMAP_QEXPAND);
      MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `n:num`; `1`; `n:num`]
        FRICKE_INVOLUTION_BAR_COEFFMAP_QEXPAND)] THEN
    ASM_SIMP_TAC[MULT_CLAUSES; LAURENT_QEXPAND_1; MODULAR_JQ;
                 FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place (k,modular_function_field_bar k h n) (laurent_const k)
      (IMAGE (fri:(((1->num)->A)#((1->num)->A)->bool)->
                 (((1->num)->A)#((1->num)->A)->bool)) v)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN EXISTS_TAC `I:A->A` THEN
    ASM_SIMP_TAC[RING_AUTOMORPHISM_I; I_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `modular_function_field_bar (k:A ring) h n`;
    `laurent_const (k:A ring)`;
    `fri:(((1->num)->A)#((1->num)->A)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)`;
    `v:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `laurent_coeffmap (rational_field,k) (h:real->A)
       (laurent_qexpand rational_field n (modular_jq rational_field))`]
   CURVE_ORD_IMAGE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `modular_function_field_bar (k:A ring) h n`;
    `laurent_const (k:A ring)`;
    `fri:(((1->num)->A)#((1->num)->A)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)`;
    `v:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `laurent_coeffmap (rational_field,k) (h:real->A)
       (modular_jq rational_field)`]
   CURVE_ORD_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  REMOVE_THEN "t1" (MP_TAC o SPEC
   `IMAGE (fri:(((1->num)->A)#((1->num)->A)->bool)->
              (((1->num)->A)#((1->num)->A)->bool)) v`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[ORD_CUSP_INFTY_BAR_COEFFEMB_QEXPAND;
               ORD_CUSP_ZERO_BAR_COEFFEMB_JQN; DIVIDES_REFL] THEN
  REWRITE_TAC[INT_NEG_LT0; INT_OF_NUM_LT] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The orders of j and of j(q^n) at the two cusps of prime level n.          *)
(* ------------------------------------------------------------------------- *)

let CUSP_BAR_PRIME_ORDS = prove
 (`!(k:A ring) (h:real->A) n.
     field k /\ ring_homomorphism(rational_field,k) h /\ prime n
     ==> curve_ord (modular_function_field_bar k h n) (cusp_infty_bar k h n)
           (laurent_coeffmap (rational_field,k) h
             (modular_jq rational_field)) = -- &1 /\
         curve_ord (modular_function_field_bar k h n) (cusp_infty_bar k h n)
           (laurent_coeffmap (rational_field,k) h
             (laurent_qexpand rational_field n
               (modular_jq rational_field))) = -- &n /\
         curve_ord (modular_function_field_bar k h n) (cusp_zero_bar k h n)
           (laurent_coeffmap (rational_field,k) h
             (modular_jq rational_field)) = -- &n /\
         curve_ord (modular_function_field_bar k h n) (cusp_zero_bar k h n)
           (laurent_coeffmap (rational_field,k) h
             (laurent_qexpand rational_field n
               (modular_jq rational_field))) = -- &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[ORD_CUSP_INFTY_BAR_COEFFEMB_QEXPAND; DIVIDES_REFL;
               ORD_CUSP_ZERO_BAR_COEFFEMB_JQ; ORD_CUSP_ZERO_BAR_COEFFEMB_JQN;
               IS_FRICKE_AUT_FULL_FRICKE_INVOLUTION_FULL_PRIME] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `n:num`; `1`]
    ORD_CUSP_INFTY_BAR_COEFFEMB_QEXPAND) THEN
  ASM_SIMP_TAC[DIVIDES_1; ARITH_EQ; LAURENT_QEXPAND_1; MODULAR_JQ;
               FIELD_RATIONAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The two maps of the correspondence on j and on the j(q^d).                *)
(* ------------------------------------------------------------------------- *)

let HECKE_BAR_JQ = prove
 (`!(k:A ring) (h:real->A) n m.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(m = 0)
     ==> (!x. hecke_alpha_bar k n m x = x) /\
         hecke_beta_bar k n m
          (laurent_coeffmap (rational_field,k) h
            (modular_jq rational_field)) =
         laurent_coeffmap (rational_field,k) h
          (laurent_qexpand rational_field m (modular_jq rational_field)) /\
         (!d. ~(d = 0) /\ d divides n
              ==> hecke_beta_bar k n m
                   (laurent_coeffmap (rational_field,k) h
                     (laurent_qexpand rational_field d
                       (modular_jq rational_field))) =
                  laurent_coeffmap (rational_field,k) h
                   (laurent_qexpand rational_field (m * d)
                     (modular_jq rational_field)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[hecke_alpha_bar] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_BETA_BAR_COEFFEMB THEN
    ASM_SIMP_TAC[X0_FULL_MODULAR_JQ; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  X_GEN_TAC `d:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `n:num`; `m:num`;
    `laurent_qexpand rational_field d (modular_jq rational_field)`]
   HECKE_BETA_BAR_COEFFEMB) THEN
  ASM_SIMP_TAC[X0_FULL_QEXPAND_MODULAR_JQ; FIELD_RATIONAL_FIELD;
               LAURENT_QEXPAND_QEXPAND; MODULAR_JQ]);;

(* ------------------------------------------------------------------------- *)
(* The trace on level n of a place of level n m along either map of the      *)
(* correspondence at a prime m: a place, with one multiple for the orders.   *)
(* ------------------------------------------------------------------------- *)

let HECKE_BAR_TRACE = prove
 (`!(k:A ring) (h:real->A) n m w mp.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(n = 0) /\
     prime m /\
     curve_place (k,modular_function_field_bar k h (n * m))
                 (laurent_const k) w /\
     (mp = hecke_alpha_bar k n m \/ mp = hecke_beta_bar k n m)
     ==> curve_place (k,modular_function_field_bar k h n) (laurent_const k)
           {y | y IN ring_carrier(modular_function_field_bar k h n) /\
                mp y IN w} /\
         (!x. x IN ring_carrier(modular_function_field_bar k h n)
              ==> mp x IN
                  ring_carrier(modular_function_field_bar k h (n * m))) /\
         ?e. !x. x IN ring_carrier(modular_function_field_bar k h n)
                 ==> curve_ord (modular_function_field_bar k h (n * m)) w
                       (mp x) =
                     &e * curve_ord (modular_function_field_bar k h n)
                           {y | y IN ring_carrier
                                      (modular_function_field_bar k h n) /\
                                mp y IN w} x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_extension
     (modular_function_field_bar k h n,
      modular_function_field_bar k h (n * m))
     (mp:(((1->num)->A)#((1->num)->A)->bool)->
          (((1->num)->A)#((1->num)->A)->bool)) /\
    curve_place (k,modular_function_field_bar k h (n * m))
                (mp o laurent_const (k:A ring)) w`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[HECKE_BAR_PLACE_CONG; FINITE_IMP_ALGEBRAIC_EXTENSION;
                 FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME;
                 FINITE_ALONG_HECKE_BETA_BAR_OF_PRIME];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `modular_function_field_bar (k:A ring) h n`;
    `modular_function_field_bar (k:A ring) h (n * m)`;
    `laurent_const (k:A ring)`;
    `mp:(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   CURVE_PLACE_TRACE_ORD) THEN
  ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION; FIELD_EXTENSION_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The trace on prime level n of a place of level n m, along either map: if  *)
(* the image of j or of j(q^n) has a pole at the place, the trace is a cusp; *)
(* at the cusp at infinity the order of the image of j(q^n) is n times that  *)
(* of the image of j, at the cusp at zero it is the other way round.         *)
(* ------------------------------------------------------------------------- *)

let HECKE_BAR_TRACE_CUSP =
  let il1 = prove
   (`!e (z:int). &e * z < &0 ==> z < &0`,
    REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_NOT_LE; CONTRAPOS_THM] THEN
    DISCH_TAC THEN MATCH_MP_TAC INT_LE_MUL THEN
    ASM_REWRITE_TAC[INT_POS]) in
  prove
 (`!(k:A ring) (h:real->A) n m w mp.
     field k /\ ring_homomorphism(rational_field,k) h /\ prime n /\
     prime m /\
     curve_place (k,modular_function_field_bar k h (n * m))
                 (laurent_const k) w /\
     (mp = hecke_alpha_bar k n m \/ mp = hecke_beta_bar k n m)
     ==> (curve_ord (modular_function_field_bar k h (n * m)) w
            (mp (laurent_coeffmap (rational_field,k) h
                  (modular_jq rational_field))) < &0 \/
          curve_ord (modular_function_field_bar k h (n * m)) w
            (mp (laurent_coeffmap (rational_field,k) h
                  (laurent_qexpand rational_field n
                    (modular_jq rational_field)))) < &0
          ==> {y | y IN ring_carrier(modular_function_field_bar k h n) /\
                   mp y IN w} = cusp_infty_bar k h n \/
              {y | y IN ring_carrier(modular_function_field_bar k h n) /\
                   mp y IN w} = cusp_zero_bar k h n) /\
         ({y | y IN ring_carrier(modular_function_field_bar k h n) /\
               mp y IN w} = cusp_infty_bar k h n
          ==> curve_ord (modular_function_field_bar k h (n * m)) w
                (mp (laurent_coeffmap (rational_field,k) h
                      (modular_jq rational_field))) < &0 /\
              curve_ord (modular_function_field_bar k h (n * m)) w
                (mp (laurent_coeffmap (rational_field,k) h
                      (laurent_qexpand rational_field n
                        (modular_jq rational_field)))) < &0 /\
              curve_ord (modular_function_field_bar k h (n * m)) w
                (mp (laurent_coeffmap (rational_field,k) h
                      (laurent_qexpand rational_field n
                        (modular_jq rational_field)))) =
              &n * curve_ord (modular_function_field_bar k h (n * m)) w
                     (mp (laurent_coeffmap (rational_field,k) h
                           (modular_jq rational_field)))) /\
         ({y | y IN ring_carrier(modular_function_field_bar k h n) /\
               mp y IN w} = cusp_zero_bar k h n
          ==> curve_ord (modular_function_field_bar k h (n * m)) w
                (mp (laurent_coeffmap (rational_field,k) h
                      (modular_jq rational_field))) < &0 /\
              curve_ord (modular_function_field_bar k h (n * m)) w
                (mp (laurent_coeffmap (rational_field,k) h
                      (laurent_qexpand rational_field n
                        (modular_jq rational_field)))) < &0 /\
              curve_ord (modular_function_field_bar k h (n * m)) w
                (mp (laurent_coeffmap (rational_field,k) h
                      (modular_jq rational_field))) =
              &n * curve_ord (modular_function_field_bar k h (n * m)) w
                     (mp (laurent_coeffmap (rational_field,k) h
                           (laurent_qexpand rational_field n
                             (modular_jq rational_field)))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(n = 0) /\ 0 < n` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; ARITH_RULE `0 < n <=> ~(n = 0)`]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `n:num`; `m:num`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `mp:(((1->num)->A)#((1->num)->A)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)`] HECKE_BAR_TRACE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `t = {y | y IN ring_carrier(modular_function_field_bar (k:A ring) h n) /\
             (mp:(((1->num)->A)#((1->num)->A)->bool)->
                 (((1->num)->A)#((1->num)->A)->bool)) y IN w}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mem") MP_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `n:num`]
    MODULAR_FUNCTION_FIELD_BAR_JQ_IN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `n:num`)) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `n:num`] CUSP_BAR_PRIME_ORDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(modular_function_field_bar (k:A ring) h n) /\
        curve_ord (modular_function_field_bar k h n) t x < &0
        ==> curve_ord (modular_function_field_bar k h (n * m)) w
              ((mp:(((1->num)->A)#((1->num)->A)->bool)->
                   (((1->num)->A)#((1->num)->A)->bool)) x) < &0`
  (LABEL_TAC "neg") THENL
   [X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `modular_function_field_bar (k:A ring) h (n * m)`;
      `laurent_const (k:A ring)`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `(mp:(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)) x`]
     CURVE_PLACE_NOT_MEM_ORD) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `modular_function_field_bar (k:A ring) h n`;
      `laurent_const (k:A ring)`;
      `t:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `x:((1->num)->A)#((1->num)->A)->bool`]
     CURVE_PLACE_NOT_MEM_ORD) THEN
    ASM_SIMP_TAC[] THEN
    EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (fun th ->
    MP_TAC(SPEC
     `laurent_coeffmap (rational_field,k) (h:real->A)
        (modular_jq rational_field)` th) THEN
    MP_TAC(SPEC
     `laurent_coeffmap (rational_field,k) (h:real->A)
        (laurent_qexpand rational_field n (modular_jq rational_field))`
     th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_PRIME_POLE_CUSP THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_OR THEN CONJ_TAC THEN MATCH_ACCEPT_TAC il1;
    DISCH_THEN SUBST_ALL_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "neg" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[INT_NEG_LT0; INT_OF_NUM_LT; ARITH];
      USE_THEN "neg" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[INT_NEG_LT0; INT_OF_NUM_LT; ARITH];
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    DISCH_THEN SUBST_ALL_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "neg" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[INT_NEG_LT0; INT_OF_NUM_LT; ARITH];
      USE_THEN "neg" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[INT_NEG_LT0; INT_OF_NUM_LT; ARITH];
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Arithmetic of four pole orders: a, b, c, d the pole orders of j, j(q^p),  *)
(* j(q^l), j(q^(p l)) at a place of level p l. The traces on level l give    *)
(* c = l a or a = l c, and d = l b or b = l d; then the traces on level p    *)
(* along the two maps are cusps of the same kind.                            *)
(* ------------------------------------------------------------------------- *)

let NUM_CUSP_ORDER_LEMMA =
  let lemma_sq = prove
   (`!a b. a * a = b * b ==> a = b`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `~(a < b) /\ ~(b < a) ==> a = b`) THEN
    CONJ_TAC THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP LT_MULT2 (CONJ th th))) THEN
    ASM_REWRITE_TAC[LT_REFL]) in
  let lemma1 = prove
   (`!m z. 1 < m /\ ~(z = 0) ==> ~(z = m * z)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `a < b ==> ~(a = b)`) THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `z = 1 * z`] THEN
    ASM_REWRITE_TAC[LT_MULT_RCANCEL]) in
  let lemma2 = prove
   (`!p l x y.
        1 < p /\ 1 < l /\ ~(p = l) /\ ~(x = 0) /\ ~(y = 0) /\
        (x = y \/ y = (l * l) * x \/ x = (l * l) * y)
        ==> ~(x = (p * p) * y) /\ ~(y = (p * p) * x)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN
     `1 < p * p /\ 1 < ((p * p) * l) * l /\
      ~(l * l = p * p) /\ ~(p * p = l * l)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC(ARITH_RULE `~(n = 0) /\ ~(n = 1) ==> 1 < n`) THEN
        REWRITE_TAC[MULT_EQ_0; MULT_EQ_1] THEN ASM_ARITH_TAC;
        MATCH_MP_TAC(ARITH_RULE `~(n = 0) /\ ~(n = 1) ==> 1 < n`) THEN
        REWRITE_TAC[MULT_EQ_0; MULT_EQ_1] THEN ASM_ARITH_TAC;
        ASM_MESON_TAC[lemma_sq];
        ASM_MESON_TAC[lemma_sq]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC
      (DISJ_CASES_THEN SUBST_ALL_TAC) o check (is_disj o concl)) THEN
    REWRITE_TAC[MULT_ASSOC] THEN
    ASM_SIMP_TAC[lemma1; EQ_MULT_RCANCEL]) in
  prove
   (`!p l a b c d.
        1 < p /\ 1 < l /\ ~(p = l) /\
        0 < a /\ 0 < b /\ 0 < c /\ 0 < d /\
        (c = l * a \/ a = l * c) /\ (d = l * b \/ b = l * d)
        ==> ~(d = p * c /\ a = p * b) /\ ~(c = p * d /\ b = p * a)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(SPECL [`p:num`; `l:num`; `a * d:num`; `b * c:num`] lemma2) THEN
    ASM_SIMP_TAC[MULT_EQ_0; ARITH_RULE `0 < n ==> ~(n = 0)`] THEN
    ANTS_TAC THENL
     [REPEAT(FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl))) THEN
      POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC NUM_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT
     `(u ==> s) /\ (v ==> t) ==> ~s /\ ~t ==> ~u /\ ~v`) THEN
    CONJ_TAC THEN CONV_TAC NUM_RING);;

let INT_CUSP_ORDER_LEMMA = prove
 (`!p l (oa:int) ob oc od.
     1 < p /\ 1 < l /\ ~(p = l) /\
     oa < &0 /\ ob < &0 /\ oc < &0 /\ od < &0 /\
     (oc = &l * oa \/ oa = &l * oc) /\ (od = &l * ob \/ ob = &l * od)
     ==> ~(od = &p * oc /\ oa = &p * ob) /\
         ~(oc = &p * od /\ ob = &p * oa)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?a b c d. oa = -- &a /\ ob = -- &b /\ oc = -- &c /\ od = -- &d`
  (REPEAT_TCL CHOOSE_THEN (REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC)) THENL
   [MAP_EVERY EXISTS_TAC
     [`num_of_int(--oa)`; `num_of_int(--ob)`; `num_of_int(--oc)`;
      `num_of_int(--od)`] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `x < &0 ==> &0 <= --x`;
                 INT_NEG_NEG];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [INT_MUL_RNEG; INT_EQ_NEG2; INT_NEG_LT0; INT_OF_NUM_MUL;
    INT_OF_NUM_EQ; INT_OF_NUM_LT]) THEN
  REWRITE_TAC[INT_MUL_RNEG; INT_EQ_NEG2; INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN
  MATCH_MP_TAC NUM_CUSP_ORDER_LEMMA THEN EXISTS_TAC `l:num` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For two distinct primes p and l: a place of level p l whose trace on      *)
(* level p along q -> q^l is a cusp has the same cusp as its trace along     *)
(* the inclusion.                                                            *)
(* ------------------------------------------------------------------------- *)

let HECKE_BAR_CUSP_FIBRE_TRACE = prove
 (`!(k:A ring) (h:real->A) p l v w.
     field k /\ ring_homomorphism(rational_field,k) h /\
     prime p /\ prime l /\ ~(p = l) /\
     (v = cusp_infty_bar k h p \/ v = cusp_zero_bar k h p) /\
     curve_place (k,modular_function_field_bar k h (p * l))
                 (laurent_const k) w /\
     {y | y IN ring_carrier(modular_function_field_bar k h p) /\
          hecke_beta_bar k p l y IN w} = v
     ==> {y | y IN ring_carrier(modular_function_field_bar k h p) /\
              hecke_alpha_bar k p l y IN w} = v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(l = 0) /\ 1 < p /\ 1 < l`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_GE_2) THEN MP_TAC(SPEC `l:num` PRIME_GE_2) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place (k,modular_function_field_bar k h (l * p))
                (laurent_const (k:A ring)) w`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `l:num`; `p:num`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `hecke_beta_bar (k:A ring) l p`] HECKE_BAR_TRACE_CUSP) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `l:num`; `p:num`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `hecke_alpha_bar (k:A ring) l p`] HECKE_BAR_TRACE_CUSP) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `l:num`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `hecke_beta_bar (k:A ring) p l`] HECKE_BAR_TRACE_CUSP) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `l:num`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `hecke_alpha_bar (k:A ring) p l`] HECKE_BAR_TRACE_CUSP) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[hecke_alpha_bar] THEN
  ASM_SIMP_TAC[HECKE_BAR_JQ; DIVIDES_REFL] THEN
  SUBST1_TAC(SPECL [`l:num`; `p:num`] MULT_SYM) THEN
  MAP_EVERY ABBREV_TAC
   [`oa = curve_ord (modular_function_field_bar k h (p * l)) w
            (laurent_coeffmap (rational_field,k) (h:real->A)
              (modular_jq rational_field))`;
    `ob = curve_ord (modular_function_field_bar k h (p * l)) w
            (laurent_coeffmap (rational_field,k) (h:real->A)
              (laurent_qexpand rational_field p
                (modular_jq rational_field)))`;
    `oc = curve_ord (modular_function_field_bar k h (p * l)) w
            (laurent_coeffmap (rational_field,k) (h:real->A)
              (laurent_qexpand rational_field l
                (modular_jq rational_field)))`;
    `od = curve_ord (modular_function_field_bar k h (p * l)) w
            (laurent_coeffmap (rational_field,k) (h:real->A)
              (laurent_qexpand rational_field (p * l)
                (modular_jq rational_field)))`] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (is_disj o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`p:num`; `l:num`; `oa:int`; `ob:int`; `oc:int`; `od:int`]
    INT_CUSP_ORDER_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The two maps of the correspondence at a prime m: finite, separable, and   *)
(* the identity on the constants.                                            *)
(* ------------------------------------------------------------------------- *)

let HECKE_BAR_MAP_FACTS = prove
 (`!(k:A ring) (h:real->A) n m.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(n = 0) /\
     prime m
     ==> field_extension (k,modular_function_field_bar k h n)
                         (laurent_const k) /\
         finite_extension
          (modular_function_field_bar k h n,
           modular_function_field_bar k h (n * m)) (hecke_alpha_bar k n m) /\
         finite_extension
          (modular_function_field_bar k h n,
           modular_function_field_bar k h (n * m)) (hecke_beta_bar k n m) /\
         algebraic_extension
          (modular_function_field_bar k h n,
           modular_function_field_bar k h (n * m)) (hecke_alpha_bar k n m) /\
         algebraic_extension
          (modular_function_field_bar k h n,
           modular_function_field_bar k h (n * m)) (hecke_beta_bar k n m) /\
         separable_extension
          (modular_function_field_bar k h n,
           modular_function_field_bar k h (n * m)) (hecke_alpha_bar k n m) /\
         separable_extension
          (modular_function_field_bar k h n,
           modular_function_field_bar k h (n * m)) (hecke_beta_bar k n m) /\
         (!c. c IN ring_carrier k
              ==> hecke_alpha_bar k n m (laurent_const k c) =
                  laurent_const k c) /\
         (!c. c IN ring_carrier k
              ==> hecke_beta_bar k n m (laurent_const k c) =
                  laurent_const k c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(k:A ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `n:num`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_char (modular_function_field_bar k (h:real->A) n) = 0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`k:A ring`; `modular_function_field_bar k (h:real->A) n`;
      `laurent_const (k:A ring)`] RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[field_extension]) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_ALONG_HECKE_BETA_BAR_OF_PRIME;
               FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME;
               FINITE_IMP_ALGEBRAIC_EXTENSION; SEPARABLE_EXTENSION_CHAR0;
               hecke_alpha_bar; hecke_beta_bar; LAURENT_QEXPAND_CONST]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke correspondence at a prime l on a place v of level p, when       *)
(* every place of level p l with trace v along q -> q^l has trace v along    *)
(* the inclusion: the degree of q -> q^l times v.                            *)
(* ------------------------------------------------------------------------- *)

let HECKE_DIV_BAR_OF_FIBRE_TRACE = prove
 (`!(k:A ring) (h:real->A) p l v.
     algebraically_closed_field k /\ ring_homomorphism(rational_field,k) h /\
     ~(p = 0) /\ prime l /\
     curve_place (k,modular_function_field_bar k h p) (laurent_const k) v /\
     (!w. curve_place (k,modular_function_field_bar k h (p * l))
                      (laurent_const k) w /\
          {y | y IN ring_carrier(modular_function_field_bar k h p) /\
               hecke_beta_bar k p l y IN w} = v
          ==> {y | y IN ring_carrier(modular_function_field_bar k h p) /\
                   hecke_alpha_bar k p l y IN w} = v)
     ==> hecke_div_bar k h p l (frag_of v) =
         frag_cmul (&(if l divides p then l else l + 1)) (frag_of v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(l = 0) /\ ~(p * l = 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MULT_EQ_0] THEN ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `l:num`]
    HECKE_BAR_MAP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `modular_function_field_bar (k:A ring) h p`;
    `modular_function_field_bar (k:A ring) h (p * l)`;
    `laurent_const (k:A ring)`; `hecke_beta_bar (k:A ring) p l`;
    `hecke_alpha_bar (k:A ring) p l`;
    `v:(((1->num)->A)#((1->num)->A)->bool)->bool`; `&1:int`]
   CURVE_CORRESPONDENCE_SINGLE_FINRANK) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `modular_function_field_bar (k:A ring) h (p * l)`;
        `hecke_beta_bar (k:A ring) p l o laurent_const k`;
        `laurent_const (k:A ring)`] CURVE_PLACE_CONG) THEN
      ASM_SIMP_TAC[o_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `l:num`]
        HECKE_INPUTS_ALL_TRANSPOSE) THEN
      ASM_REWRITE_TAC[curve_has_principal_divisors] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2);
      ALL_TAC] THEN
    X_GEN_TAC `w:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `curve_place (k,modular_function_field_bar k h (p * l))
        (laurent_const (k:A ring))
        (w:(((1->num)->A)#((1->num)->A)->bool)->bool)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `curve_place (k,modular_function_field_bar k h (p * l))
          (hecke_beta_bar (k:A ring) p l o laurent_const k)
          (w:(((1->num)->A)#((1->num)->A)->bool)->bool)` THEN
      ASM_SIMP_TAC[HECKE_BAR_PLACE_CONG];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{y | y IN ring_carrier(modular_function_field_bar (k:A ring) h p) /\
           hecke_beta_bar k p l y IN w} = v`
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `modular_function_field_bar (k:A ring) h p`;
        `laurent_const (k:A ring)`;
        `v:(((1->num)->A)#((1->num)->A)->bool)->bool`] CURVE_PLACE_IMP) THEN
      ASM_REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool` o
      check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `p:num`; `p * l:num`;
      `hecke_beta_bar (k:A ring) p l`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
     LAURENT_BASE_CHANGE_X0_FULL_INERTIA_DEGREE_ONE) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `p:num`; `p * l:num`;
      `hecke_alpha_bar (k:A ring) p l`;
      `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
     LAURENT_BASE_CHANGE_X0_FULL_INERTIA_DEGREE_ONE) THEN
    ASM_REWRITE_TAC[GSYM modular_function_field_bar] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  REWRITE_TAC[hecke_div_bar; GSYM modular_function_field_bar;
              FRAG_MODULE `frag_cmul (&1) (x:B frag) = x`] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[REWRITE_RULE[GSYM modular_function_field_bar]
                FINRANK_ALONG_HECKE_BETA_BAR]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke correspondence at a prime l other than p on a cusp of X_0(p):   *)
(* (1 + l) times the cusp.                                                   *)
(* ------------------------------------------------------------------------- *)

let HECKE_DIV_BAR_CUSP = prove
 (`!(k:A ring) (h:real->A) p l v.
     algebraically_closed_field k /\ ring_homomorphism(rational_field,k) h /\
     prime p /\ prime l /\ ~(p = l) /\
     (v = cusp_infty_bar k h p \/ v = cusp_zero_bar k h p)
     ==> hecke_div_bar k h p l (frag_of v) =
         frag_cmul (&(l + 1)) (frag_of v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(l divides p)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIVIDES_PRIME_PRIME] THEN ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `l:num`;
    `v:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   HECKE_DIV_BAR_OF_FIBRE_TRACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
    ASM_SIMP_TAC[CUSP_INFTY_BAR_CURVE_PLACE; CUSP_ZERO_BAR_CURVE_PLACE];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_BAR_CUSP_FIBRE_TRACE THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Level p p: the place of the q-expansion has the cusp at infinity of       *)
(* level p as its trace along both maps.                                     *)
(* ------------------------------------------------------------------------- *)

let HECKE_BAR_SELF_QADIC_TRACES =
  let arith = prove
   (`!p. 1 < p ==> ~(p * p = 1) /\ ~(p = p * p * p)`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `1 < p * p` ASSUME_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `~(n = 0) /\ ~(n = 1) ==> 1 < n`) THEN
      REWRITE_TAC[MULT_EQ_0; MULT_EQ_1] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(ARITH_RULE `a < b ==> ~(a = b)`) THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `p = p * 1`] THEN
    ASM_REWRITE_TAC[LT_MULT_LCANCEL] THEN ASM_ARITH_TAC) in
  prove
 (`!(k:A ring) (h:real->A) p.
     field k /\ ring_homomorphism(rational_field,k) h /\ prime p
     ==> {y | y IN ring_carrier(modular_function_field_bar k h p) /\
              hecke_beta_bar k p p y IN cusp_infty_bar k h (p * p)} =
         cusp_infty_bar k h p /\
         {y | y IN ring_carrier(modular_function_field_bar k h p) /\
              hecke_alpha_bar k p p y IN cusp_infty_bar k h (p * p)} =
         cusp_infty_bar k h p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ 1 < p /\ ~(p * p = 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MULT_EQ_0] THEN MP_TAC(SPEC `p:num` PRIME_GE_2) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `p:num` arith) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p * p:num`]
    CUSP_INFTY_BAR_CURVE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `curve_ord (modular_function_field_bar k h (p * p))
      (cusp_infty_bar k h (p * p))
      (laurent_coeffmap (rational_field,k) (h:real->A)
        (modular_jq rational_field)) = -- &1 /\
    curve_ord (modular_function_field_bar k h (p * p))
      (cusp_infty_bar k h (p * p))
      (laurent_coeffmap (rational_field,k) (h:real->A)
        (laurent_qexpand rational_field p (modular_jq rational_field))) =
    -- &p /\
    curve_ord (modular_function_field_bar k h (p * p))
      (cusp_infty_bar k h (p * p))
      (laurent_coeffmap (rational_field,k) (h:real->A)
        (laurent_qexpand rational_field (p * p)
          (modular_jq rational_field))) = -- &(p * p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ORD_CUSP_INFTY_BAR_COEFFEMB_QEXPAND; DIVIDES_REFL;
                 NUMBER_RULE `(p:num) divides p * p`] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p * p:num`; `1`]
      ORD_CUSP_INFTY_BAR_COEFFEMB_QEXPAND) THEN
    ASM_SIMP_TAC[DIVIDES_1; ARITH_EQ; LAURENT_QEXPAND_1; MODULAR_JQ;
                 FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `p:num`;
    `cusp_infty_bar (k:A ring) h (p * p)`;
    `hecke_beta_bar (k:A ring) p p`] HECKE_BAR_TRACE_CUSP) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `p:num`;
    `cusp_infty_bar (k:A ring) h (p * p)`;
    `hecke_alpha_bar (k:A ring) p p`] HECKE_BAR_TRACE_CUSP) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[hecke_alpha_bar] THEN
  ASM_SIMP_TAC[HECKE_BAR_JQ; DIVIDES_REFL] THEN
  REWRITE_TAC[INT_NEG_LT0; INT_OF_NUM_LT; INT_MUL_RNEG; INT_EQ_NEG2;
              INT_OF_NUM_MUL; INT_OF_NUM_EQ; ARITH] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* Level p p: the place of the q-expansion is the only place whose trace     *)
(* along q -> q^p is the cusp at infinity (its ramification index p is the   *)
(* degree of the map: the fundamental identity leaves no room).              *)
(* ------------------------------------------------------------------------- *)

let HECKE_BAR_SELF_FIBRE_INFTY = prove
 (`!(k:A ring) (h:real->A) p w.
     algebraically_closed_field k /\ ring_homomorphism(rational_field,k) h /\
     prime p /\
     curve_place (k,modular_function_field_bar k h (p * p))
                 (laurent_const k) w /\
     {y | y IN ring_carrier(modular_function_field_bar k h p) /\
          hecke_beta_bar k p p y IN w} = cusp_infty_bar k h p
     ==> w = cusp_infty_bar k h (p * p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p * p = 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MULT_EQ_0] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `p:num`]
    HECKE_BAR_MAP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    HECKE_BAR_SELF_QADIC_TRACES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p * p:num`]
    CUSP_INFTY_BAR_CURVE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    CUSP_INFTY_BAR_CURVE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    MODULAR_FUNCTION_FIELD_BAR_JQ_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] CUSP_BAR_PRIME_ORDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `eb = \u. ramification_index
              (subring_generated (modular_function_field_bar (k:A ring) h p)
                 (cusp_infty_bar k h p),
               subring_generated (modular_function_field_bar k h (p * p)) u)
              (hecke_beta_bar k p p)
              {y | y IN u /\
                   (y = ring_0 (modular_function_field_bar k h (p * p)) \/
                    ~(ring_inv (modular_function_field_bar k h (p * p)) y
                      IN u))}` THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    GEN `u:(((1->num)->A)#((1->num)->A)->bool)->bool` o BETA_RULE o
    (fun th -> AP_THM th
       `u:(((1->num)->A)#((1->num)->A)->bool)->bool`)) THEN
  ABBREV_TAC
   `fs = {u | curve_place (k,modular_function_field_bar k h (p * p))
                          (laurent_const (k:A ring)) u /\
              !x. x IN ring_carrier(modular_function_field_bar k h p)
                  ==> (hecke_beta_bar k p p x IN u <=>
                       x IN cusp_infty_bar k h p)}` THEN
  SUBGOAL_THEN
   `!u. curve_place (k,modular_function_field_bar k h (p * p))
                    (laurent_const (k:A ring)) u /\
        {y | y IN ring_carrier(modular_function_field_bar k h p) /\
             hecke_beta_bar k p p y IN u} = cusp_infty_bar k h p
        ==> u IN fs /\
            curve_ord (modular_function_field_bar k h (p * p)) u
              (laurent_coeffmap (rational_field,k) (h:real->A)
                (laurent_qexpand rational_field p
                  (modular_jq rational_field))) = -- &(eb u) /\
            1 <= eb u`
  (LABEL_TAC "a") THENL
   [X_GEN_TAC `u:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
      ASSUME_TAC th THEN MP_TAC(GEN_REWRITE_RULE I [EXTENSION] th))) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier(modular_function_field_bar (k:A ring) h p)
          ==> (hecke_beta_bar k p p x IN u <=> x IN cusp_infty_bar k h p)`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "fs" THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `modular_function_field_bar (k:A ring) h p`;
      `modular_function_field_bar (k:A ring) h (p * p)`;
      `laurent_const (k:A ring)`; `hecke_beta_bar (k:A ring) p p`;
      `cusp_infty_bar (k:A ring) h p`;
      `u:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `laurent_coeffmap (rational_field,k) (h:real->A)
         (modular_jq rational_field)`] CURVE_ORD_RESTRICT) THEN
    ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION; HECKE_BAR_JQ;
                 HECKE_BAR_PLACE_CONG] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `p:num`; `p:num`;
      `u:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `hecke_beta_bar (k:A ring) p p`] HECKE_BAR_TRACE_CUSP) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[HECKE_BAR_JQ; DIVIDES_REFL] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT1) THEN
    REWRITE_TAC[INT_MUL_RNEG; INT_MUL_RID; INT_NEG_LT0; INT_OF_NUM_LT] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "a" (MP_TAC o SPEC `cusp_infty_bar (k:A ring) h (p * p)`) THEN
  REMOVE_THEN "a" (MP_TAC o SPEC
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ORD_CUSP_INFTY_BAR_COEFFEMB_QEXPAND;
               NUMBER_RULE `(p:num) divides p * p`] THEN
  REWRITE_TAC[INT_EQ_NEG2; INT_OF_NUM_EQ] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(fs:((((1->num)->A)#((1->num)->A)->bool)->bool)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "fs" THEN
    MP_TAC(ISPECL
     [`k:A ring`; `modular_function_field_bar (k:A ring) h p`;
      `modular_function_field_bar (k:A ring) h (p * p)`;
      `laurent_const (k:A ring)`; `hecke_beta_bar (k:A ring) p p`;
      `cusp_infty_bar (k:A ring) h p`] CURVE_PLACE_RESTRICT_FIBER_FINITE) THEN
    ASM_SIMP_TAC[HECKE_BAR_PLACE_CONG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `p:num`]
    HECKE_INPUTS_ALONG_OF_PRIME) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[hecke_inputs_along] THEN
  DISCH_THEN(MP_TAC o SPEC `cusp_infty_bar (k:A ring) h p` o
    el 5 o CONJUNCTS) THEN
  ASM_SIMP_TAC[HECKE_BAR_PLACE_CONG;
               MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE;
               REWRITE_RULE[GSYM modular_function_field_bar]
                 FINRANK_ALONG_HECKE_BETA_BAR;
               DIVIDES_REFL; MULT_CLAUSES] THEN
  SUBGOAL_THEN
   `nsum fs (\w. eb w *
                 curve_place_degree
                  (k,modular_function_field_bar k h (p * p))
                  (laurent_const (k:A ring)) w) =
    nsum fs eb`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN EXPAND_TAC "fs" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE; MULT_CLAUSES];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~q ==> F) ==> q`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`{cusp_infty_bar (k:A ring) h (p * p),
      (w:(((1->num)->A)#((1->num)->A)->bool)->bool)}`;
    `fs:((((1->num)->A)#((1->num)->A)->bool)->bool)->bool`;
    `eb:((((1->num)->A)#((1->num)->A)->bool)->bool)->num`]
   NSUM_SUBSET_SIMPLE) THEN
  ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; NSUM_CLAUSES; FINITE_INSERT;
               FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Hecke correspondence at p on the cusp at infinity of X_0(p):          *)
(* p times the cusp.                                                         *)
(* ------------------------------------------------------------------------- *)

let HECKE_DIV_BAR_SELF_CUSP_INFTY = prove
 (`!(k:A ring) (h:real->A) p.
     algebraically_closed_field k /\ ring_homomorphism(rational_field,k) h /\
     prime p
     ==> hecke_div_bar k h p p (frag_of (cusp_infty_bar k h p)) =
         frag_cmul (&p) (frag_of (cusp_infty_bar k h p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `p:num`;
    `cusp_infty_bar (k:A ring) h p`] HECKE_DIV_BAR_OF_FIBRE_TRACE) THEN
  ASM_SIMP_TAC[CUSP_INFTY_BAR_CURVE_PLACE; DIVIDES_REFL] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `w:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   HECKE_BAR_SELF_FIBRE_INFTY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[HECKE_BAR_SELF_QADIC_TRACES]);;

(* ------------------------------------------------------------------------- *)
(* Level p p: a place whose trace along the inclusion is the cusp at zero    *)
(* has the cusp at zero as its trace along q -> q^p.                         *)
(* ------------------------------------------------------------------------- *)

let HECKE_BAR_SELF_ALPHA_ZERO_TRACE = prove
 (`!(k:A ring) (h:real->A) p w.
     algebraically_closed_field k /\ ring_homomorphism(rational_field,k) h /\
     prime p /\
     curve_place (k,modular_function_field_bar k h (p * p))
                 (laurent_const k) w /\
     {y | y IN ring_carrier(modular_function_field_bar k h p) /\
          hecke_alpha_bar k p p y IN w} = cusp_zero_bar k h p
     ==> {y | y IN ring_carrier(modular_function_field_bar k h p) /\
              hecke_beta_bar k p p y IN w} = cusp_zero_bar k h p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(p = 0) /\ 1 < p` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(cusp_zero_bar k h p = cusp_infty_bar (k:A ring) h p) /\
    ~(cusp_infty_bar k h p = cusp_zero_bar (k:A ring) h p)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[] `~(a:B = b) ==> ~(a = b) /\ ~(b = a)`) THEN
    MATCH_MP_TAC CUSP_ZERO_BAR_NE_CUSP_INFTY_BAR THEN
    ASM_SIMP_TAC[IS_FRICKE_AUT_FULL_FRICKE_INVOLUTION_FULL_PRIME];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `p:num`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `hecke_beta_bar (k:A ring) p p`] HECKE_BAR_TRACE_CUSP) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `p:num`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `hecke_alpha_bar (k:A ring) p p`] HECKE_BAR_TRACE_CUSP) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[hecke_alpha_bar] THEN
  ASM_SIMP_TAC[HECKE_BAR_JQ; DIVIDES_REFL] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   HECKE_BAR_SELF_FIBRE_INFTY) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    HECKE_BAR_SELF_QADIC_TRACES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ASM_CASES_TAC
   `{y | y IN ring_carrier(modular_function_field_bar (k:A ring) h p) /\
         hecke_beta_bar k p p y IN w} = cusp_infty_bar k h p` THEN
  ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `{y | y IN ring_carrier(modular_function_field_bar (k:A ring) h p) /\
           hecke_alpha_bar k p p y IN cusp_infty_bar k h (p * p)} =
      cusp_zero_bar k h p` THEN
    ASM_REWRITE_TAC[];
    CONV_TAC TAUT]);;

(* ------------------------------------------------------------------------- *)
(* Level p p: a place whose trace along q -> q^p is the cusp at zero has a   *)
(* cusp as its trace along the inclusion; if that is the cusp at zero, the   *)
(* ramification index along the inclusion is p times the index along         *)
(* q -> q^p.                                                                 *)
(* ------------------------------------------------------------------------- *)

let HECKE_BAR_SELF_ZERO_MEMBER =
  let fibre_of_trace = prove
   (`!(s:B->bool) (j:B->C) (w:C->bool) v.
        {y | y IN s /\ j y IN w} = v
        ==> !x. x IN s ==> (j x IN w <=> x IN v)`,
    REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SIMP_TAC[IN_ELIM_THM]) in
  let fibre_of_trace_id = prove
   (`!(s:B->bool) (w:B->bool) v.
        {y | y IN s /\ y IN w} = v
        ==> !x. x IN s ==> (x IN w <=> x IN v)`,
    REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SIMP_TAC[IN_ELIM_THM]) in
  prove
 (`!(k:A ring) (h:real->A) p w.
     algebraically_closed_field k /\ ring_homomorphism(rational_field,k) h /\
     prime p /\
     curve_place (k,modular_function_field_bar k h (p * p))
                 (laurent_const k) w /\
     {y | y IN ring_carrier(modular_function_field_bar k h p) /\
          hecke_beta_bar k p p y IN w} = cusp_zero_bar k h p
     ==> ({y | y IN ring_carrier(modular_function_field_bar k h p) /\
               hecke_alpha_bar k p p y IN w} = cusp_infty_bar k h p \/
          {y | y IN ring_carrier(modular_function_field_bar k h p) /\
               hecke_alpha_bar k p p y IN w} = cusp_zero_bar k h p) /\
         ({y | y IN ring_carrier(modular_function_field_bar k h p) /\
               hecke_alpha_bar k p p y IN w} = cusp_zero_bar k h p
          ==> ramification_index
               (subring_generated (modular_function_field_bar k h p)
                  (cusp_zero_bar k h p),
                subring_generated (modular_function_field_bar k h (p * p)) w)
               (hecke_alpha_bar k p p)
               {y | y IN w /\
                    (y = ring_0 (modular_function_field_bar k h (p * p)) \/
                     ~(ring_inv (modular_function_field_bar k h (p * p)) y
                       IN w))} =
              ramification_index
               (subring_generated (modular_function_field_bar k h p)
                  (cusp_zero_bar k h p),
                subring_generated (modular_function_field_bar k h (p * p)) w)
               (hecke_beta_bar k p p)
               {y | y IN w /\
                    (y = ring_0 (modular_function_field_bar k h (p * p)) \/
                     ~(ring_inv (modular_function_field_bar k h (p * p)) y
                       IN w))} * p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_alpha_bar] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `p:num`]
    HECKE_BAR_MAP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    CUSP_ZERO_BAR_CURVE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    MODULAR_FUNCTION_FIELD_BAR_JQ_IN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `p:num`)) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] CUSP_BAR_PRIME_ORDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP fibre_of_trace o
    check (is_eq o concl)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `p:num`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `hecke_beta_bar (k:A ring) p p`] HECKE_BAR_TRACE_CUSP) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `p:num`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `hecke_alpha_bar (k:A ring) p p`] HECKE_BAR_TRACE_CUSP) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[HECKE_BAR_JQ; DIVIDES_REFL] THEN
  REWRITE_TAC[hecke_alpha_bar] THEN
  DISCH_THEN(fun tha -> DISCH_THEN(fun thb ->
    SUBGOAL_THEN
     `{y | y IN ring_carrier(modular_function_field_bar (k:A ring) h p) /\
           y IN w} = cusp_infty_bar k h p \/
      {y | y IN ring_carrier(modular_function_field_bar (k:A ring) h p) /\
           y IN w} = cusp_zero_bar k h p`
    ASSUME_TAC THENL
     [MP_TAC tha THEN MP_TAC thb THEN CONV_TAC TAUT; ALL_TAC])) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(MATCH_MP fibre_of_trace_id th)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `modular_function_field_bar (k:A ring) h p`;
    `modular_function_field_bar (k:A ring) h (p * p)`;
    `laurent_const (k:A ring)`; `hecke_alpha_bar (k:A ring) p p`;
    `cusp_zero_bar (k:A ring) h p`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `laurent_coeffmap (rational_field,k) (h:real->A)
       (laurent_qexpand rational_field p (modular_jq rational_field))`]
   CURVE_ORD_RESTRICT) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `modular_function_field_bar (k:A ring) h p`;
    `modular_function_field_bar (k:A ring) h (p * p)`;
    `laurent_const (k:A ring)`; `hecke_beta_bar (k:A ring) p p`;
    `cusp_zero_bar (k:A ring) h p`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `laurent_coeffmap (rational_field,k) (h:real->A)
       (modular_jq rational_field)`]
   CURVE_ORD_RESTRICT) THEN
  ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION; HECKE_BAR_PLACE_CONG;
               HECKE_BAR_JQ] THEN
  REWRITE_TAC[hecke_alpha_bar] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_MUL_RNEG; INT_MUL_RID; INT_EQ_NEG2; INT_OF_NUM_MUL;
              INT_OF_NUM_EQ; MULT_CLAUSES] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* A count for a correspondence whose fibre splits in two parts s and t:     *)
(* eb the ramification indices along the first map (sum p over the fibre),   *)
(* ea those along the second map on s (sum p), ea = eb p on s, the residue   *)
(* degrees ra equal to 1: then the weights of s and t are 1 and p - 1.       *)
(* ------------------------------------------------------------------------- *)

let CORRESPONDENCE_SPLIT_COUNT =
  let int_of_num_nsum = prove
   (`!(f:B->num) s. FINITE s ==> isum s (\i. &(f i)) = &(nsum s f)`,
    GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[NSUM_CLAUSES; ISUM_CLAUSES; GSYM INT_OF_NUM_ADD]) in
  prove
   (`!(s:B->bool) t (eb:B->num) (ea:B->num) (ra:B->num) p.
        FINITE s /\ FINITE t /\ DISJOINT s t /\ ~(p = 0) /\
        nsum (s UNION t) eb = p /\ nsum s ea = p /\
        (!w. w IN s ==> ea w = eb w * p) /\
        (!w. w IN s \/ w IN t ==> ra w = 1)
        ==> isum s (\w. &(eb w * ra w)) = &1 /\
            isum t (\w. &(eb w * ra w)) = &p - &1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `nsum s (eb:B->num) = 1` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ea:B->num`; `\w:B. (eb:B->num) w * p`; `s:B->bool`]
        NSUM_EQ) THEN
      ASM_SIMP_TAC[NSUM_RMUL] THEN
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ARITH_RULE `p = 1 * p`] THEN
      ASM_REWRITE_TAC[EQ_MULT_RCANCEL] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `nsum t (eb:B->num) = p - 1` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`eb:B->num`; `s:B->bool`; `t:B->bool`] NSUM_UNION) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `isum s (\w:B. &((eb:B->num) w))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[MULT_CLAUSES];
        ASM_SIMP_TAC[int_of_num_nsum]];
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `isum t (\w:B. &((eb:B->num) w))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[MULT_CLAUSES];
        ASM_SIMP_TAC[int_of_num_nsum; INT_OF_NUM_SUB;
                     ARITH_RULE `~(p = 0) ==> 1 <= p`]]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke correspondence at p on the cusp at zero of X_0(p): the cusp at  *)
(* zero plus (p - 1) times the cusp at infinity. The places over (0) along   *)
(* q -> q^p have trace (0) or (infinity) along the inclusion; those with     *)
(* trace (0) are all the places over (0) along the inclusion, with index p   *)
(* times the index along q -> q^p, and the two fundamental identities        *)
(* count them.                                                               *)
(* ------------------------------------------------------------------------- *)

let HECKE_DIV_BAR_SELF_CUSP_ZERO =
  let trace_eq_iff = prove
   (`!(s:B->bool) (j:B->C) (w:C->bool) v.
        v SUBSET s
        ==> ({y | y IN s /\ j y IN w} = v <=>
             !x. x IN s ==> (j x IN w <=> x IN v))`,
    REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM SET_TAC[]) in
  prove
 (`!(k:A ring) (h:real->A) p.
     algebraically_closed_field k /\ ring_homomorphism(rational_field,k) h /\
     prime p
     ==> hecke_div_bar k h p p (frag_of (cusp_zero_bar k h p)) =
         frag_add (frag_of (cusp_zero_bar k h p))
                  (frag_cmul (&p - &1) (frag_of (cusp_infty_bar k h p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p * p = 0) /\ 1 < p` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MULT_EQ_0] THEN MP_TAC(SPEC `p:num` PRIME_GE_2) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `p:num`]
    HECKE_BAR_MAP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    CUSP_ZERO_BAR_CURVE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(cusp_zero_bar k h p = cusp_infty_bar (k:A ring) h p) /\
    ~(cusp_infty_bar k h p = cusp_zero_bar (k:A ring) h p)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[] `~(a:B = b) ==> ~(a = b) /\ ~(b = a)`) THEN
    MATCH_MP_TAC CUSP_ZERO_BAR_NE_CUSP_INFTY_BAR THEN
    ASM_SIMP_TAC[IS_FRICKE_AUT_FULL_FRICKE_INVOLUTION_FULL_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cusp_zero_bar (k:A ring) h p SUBSET
    ring_carrier(modular_function_field_bar k h p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `modular_function_field_bar (k:A ring) h p`;
      `laurent_const (k:A ring)`; `cusp_zero_bar (k:A ring) h p`]
     CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `s = {w | curve_place (k,modular_function_field_bar k h (p * p))
                         (laurent_const (k:A ring)) w /\
             {y | y IN ring_carrier(modular_function_field_bar (k:A ring) h p)
               /\
              hecke_beta_bar k p p y IN w} = cusp_zero_bar k h p /\
             {y | y IN ring_carrier(modular_function_field_bar (k:A ring) h p)
               /\
              hecke_alpha_bar k p p y IN w} = cusp_zero_bar k h p}` THEN
  ABBREV_TAC
   `t = {w | curve_place (k,modular_function_field_bar k h (p * p))
                         (laurent_const (k:A ring)) w /\
             {y | y IN ring_carrier(modular_function_field_bar (k:A ring) h p)
               /\
              hecke_beta_bar k p p y IN w} = cusp_zero_bar k h p /\
             {y | y IN ring_carrier(modular_function_field_bar (k:A ring) h p)
               /\
              hecke_alpha_bar k p p y IN w} = cusp_infty_bar k h p}` THEN
  SUBGOAL_THEN
   `!w. curve_place (k,modular_function_field_bar k h (p * p))
          (hecke_beta_bar (k:A ring) p p o laurent_const k) w /\
        (!x. x IN ring_carrier(modular_function_field_bar k h p)
             ==> (hecke_beta_bar k p p x IN w <=>
                  x IN cusp_zero_bar k h p)) <=>
        w IN s \/ w IN t`
  (LABEL_TAC "e1") THENL
   [X_GEN_TAC `w:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
    ASM_SIMP_TAC[HECKE_BAR_PLACE_CONG; GSYM trace_eq_iff] THEN
    MAP_EVERY EXPAND_TAC ["s"; "t"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC
     `curve_place (k,modular_function_field_bar k h (p * p))
        (laurent_const (k:A ring))
          (w:(((1->num)->A)#((1->num)->A)->bool)->bool)` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `{y | y IN ring_carrier(modular_function_field_bar (k:A ring) h p) /\
              hecke_beta_bar k p p y IN w} = cusp_zero_bar k h p` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `p:num`;
       `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
     HECKE_BAR_SELF_ZERO_MEMBER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `DISJOINT (s:((((1->num)->A)#((1->num)->A)->bool)->bool)->bool)
    t` ASSUME_TAC THENL
   [REWRITE_TAC[DISJOINT] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_INTER; NOT_IN_EMPTY] THEN
    MAP_EVERY EXPAND_TAC ["s"; "t"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (s:((((1->num)->A)#((1->num)->A)->bool)->bool)->bool)
    /\ FINITE (t:((((1->num)->A)#((1->num)->A)->bool)->bool)->bool)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM FINITE_UNION] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `modular_function_field_bar (k:A ring) h p`;
      `modular_function_field_bar (k:A ring) h (p * p)`;
      `laurent_const (k:A ring)`; `hecke_beta_bar (k:A ring) p p`;
      `cusp_zero_bar (k:A ring) h p`] CURVE_PLACE_RESTRICT_FIBER_FINITE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_UNION];
    ALL_TAC] THEN
  ABBREV_TAC
   `eb = \u. ramification_index
          (subring_generated (modular_function_field_bar (k:A ring) h p)
             (cusp_zero_bar k h p),
           subring_generated (modular_function_field_bar k h (p * p)) u)
          (hecke_beta_bar k p p)
          {y | y IN u /\
               (y = ring_0 (modular_function_field_bar k h (p * p)) \/
                ~(ring_inv (modular_function_field_bar k h (p * p)) y
                  IN u))}` THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    GEN `u:(((1->num)->A)#((1->num)->A)->bool)->bool` o BETA_RULE o
    (fun th -> AP_THM th
       `u:(((1->num)->A)#((1->num)->A)->bool)->bool`)) THEN
  ABBREV_TAC
   `ea = \u. ramification_index
          (subring_generated (modular_function_field_bar (k:A ring) h p)
             (cusp_zero_bar k h p),
           subring_generated (modular_function_field_bar k h (p * p)) u)
          (hecke_alpha_bar k p p)
          {y | y IN u /\
               (y = ring_0 (modular_function_field_bar k h (p * p)) \/
                ~(ring_inv (modular_function_field_bar k h (p * p)) y
                  IN u))}` THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    GEN `u:(((1->num)->A)#((1->num)->A)->bool)->bool` o BETA_RULE o
    (fun th -> AP_THM th
       `u:(((1->num)->A)#((1->num)->A)->bool)->bool`)) THEN
  ABBREV_TAC
   `ra = \u. residue_degree
          (subring_generated (modular_function_field_bar (k:A ring) h p)
             {x | x IN ring_carrier(modular_function_field_bar k h p) /\
                  hecke_alpha_bar k p p x IN u},
           subring_generated (modular_function_field_bar k h (p * p)) u)
          (hecke_alpha_bar k p p)
          {y | y IN u /\
               (y = ring_0 (modular_function_field_bar k h (p * p)) \/
                ~(ring_inv (modular_function_field_bar k h (p * p)) y
                  IN u))}` THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    GEN `u:(((1->num)->A)#((1->num)->A)->bool)->bool` o BETA_RULE o
    (fun th -> AP_THM th
       `u:(((1->num)->A)#((1->num)->A)->bool)->bool`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `p:num`]
    HECKE_INPUTS_ALONG_OF_PRIME) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[hecke_inputs_along] THEN
  DISCH_THEN(MP_TAC o SPEC `cusp_zero_bar (k:A ring) h p` o
    el 5 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{w | w IN s \/ w IN t} =
     (s:((((1->num)->A)#((1->num)->A)->bool)->bool)->bool) UNION t`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_UNION];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HECKE_BAR_PLACE_CONG;
               MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE;
               REWRITE_RULE[GSYM modular_function_field_bar]
                 FINRANK_ALONG_HECKE_BETA_BAR;
               DIVIDES_REFL; MULT_CLAUSES] THEN
  SUBGOAL_THEN
   `nsum (s UNION t)
      (\w. eb w *
           curve_place_degree
            (k,modular_function_field_bar k h (p * p))
            (laurent_const (k:A ring)) w) =
    nsum (s UNION t) eb`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[IN_UNION] THEN
    MAP_EVERY EXPAND_TAC ["s"; "t"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE; MULT_CLAUSES];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `p:num`]
    HECKE_INPUTS_ALL_TRANSPOSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `cusp_zero_bar (k:A ring) h p` o
    el 3 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{w | curve_place (k,modular_function_field_bar k h (p * p))
           (hecke_alpha_bar (k:A ring) p p o laurent_const k) w /\
         (!x. x IN ring_carrier(modular_function_field_bar k h p)
              ==> (hecke_alpha_bar k p p x IN w <=>
                   x IN cusp_zero_bar k h p))} = s`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `w:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN EXPAND_TAC
      "s" THEN
    ASM_SIMP_TAC[IN_ELIM_THM; HECKE_BAR_PLACE_CONG; GSYM trace_eq_iff] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `p:num`;
       `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
     HECKE_BAR_SELF_ALPHA_ZERO_TRACE) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  ASM_SIMP_TAC[HECKE_BAR_PLACE_CONG;
               MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE;
               FINRANK_ALONG_HECKE_ALPHA_BAR; DIVIDES_REFL; MULT_CLAUSES] THEN
  SUBGOAL_THEN
   `nsum s
      (\w. ea w *
           curve_place_degree
            (k,modular_function_field_bar k h (p * p))
            (laurent_const (k:A ring)) w) =
    nsum s ea`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE; MULT_CLAUSES];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`s:((((1->num)->A)#((1->num)->A)->bool)->bool)->bool`;
     `t:((((1->num)->A)#((1->num)->A)->bool)->bool)->bool`;
    `eb:((((1->num)->A)#((1->num)->A)->bool)->bool)->num`;
      `ea:((((1->num)->A)#((1->num)->A)->bool)->bool)->num`;
        `ra:((((1->num)->A)#((1->num)->A)->bool)->bool)->num`; `p:num`]
   CORRESPONDENCE_SPLIT_COUNT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `w:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN STRIP_TAC
        THEN
      MP_TAC(ISPECL
       [`k:A ring`; `h:real->A`; `p:num`;
         `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
       HECKE_BAR_SELF_ZERO_MEMBER) THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY EXPAND_TAC ["s"; "t"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `w:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
      DISCH_THEN(fun th ->
        SUBGOAL_THEN
         `curve_place (k,modular_function_field_bar k h (p * p))
            (laurent_const (k:A ring))
            (w:(((1->num)->A)#((1->num)->A)->bool)->bool)`
        ASSUME_TAC THENL [MP_TAC th THEN CONV_TAC TAUT; ALL_TAC]) THEN
      MP_TAC(ISPECL
       [`k:A ring`; `h:real->A`; `p:num`; `p * p:num`;
        `hecke_alpha_bar (k:A ring) p p`;
          `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
       LAURENT_BASE_CHANGE_X0_FULL_INERTIA_DEGREE_ONE) THEN
      REWRITE_TAC[GSYM modular_function_field_bar] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `modular_function_field_bar (k:A ring) h p`;
    `modular_function_field_bar (k:A ring) h (p * p)`;
    `laurent_const (k:A ring)`; `hecke_beta_bar (k:A ring) p p`;
    `hecke_alpha_bar (k:A ring) p p`; `cusp_zero_bar (k:A ring) h p`;
    `s:((((1->num)->A)#((1->num)->A)->bool)->bool)->bool`;
      `t:((((1->num)->A)#((1->num)->A)->bool)->bool)->bool`;
    `cusp_zero_bar (k:A ring) h p`; `cusp_infty_bar (k:A ring) h p`]
   CURVE_CORRESPONDENCE_FRAG_OF_FIBER_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [EXPAND_TAC "s"; EXPAND_TAC "t"] THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_div_bar; GSYM modular_function_field_bar] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC FRAG_MODULE);;

the_interface := mg_x0cusp_class_fibre_saved_interface;;
type_invention_error := mg_x0cusp_class_fibre_saved_tie;;
