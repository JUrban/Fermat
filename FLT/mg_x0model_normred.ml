(* ========================================================================= *)
(* THE NORM REDUCTION OF THE MODEL OF X_0(N q).                              *)
(*                                                                           *)
(* For a prolongation tuple (w1,r1), (w2,r2) of the model of X_0(N q) (two   *)
(* regular prolongations of v to the function field LL of level N q over     *)
(* k0, the second the transport of the first by the Atkin-Lehner             *)
(* involution, with residues in the function field of X_0(N) over kr and     *)
(* iota into the function field kap over k) and a function f in both rings:  *)
(*                                                                           *)
(*   X0NQ_NORM_RESIDUE_OF_TUPLE: f lies in the order S of                    *)
(*   FLT/mg_x0model_order_base.ml, its norm along the field K of level       *)
(*   N lies in the localized modular ring of level N and reduces to          *)
(*   iota(r1 f) times the coefficientwise q-th power of iota(r2 f);          *)
(*                                                                           *)
(*   X0NQ_NORM_REDUCTION_OF_TUPLE, X0NQ_NORM_REDUCTION: if the two residues  *)
(*   of f are not 0, the reduction of the norm is not 0 and its order at     *)
(*   the Frobenius image F u of a place u of kap is the order of iota(r1 f)  *)
(*   at F u plus the order of iota(r2 f) at u.                               *)
(*                                                                           *)
(* The proof: a fraction x = r / s of two series of LL with coefficients in  *)
(* v, the reduction of s not 0, lies in w1 and iota(r1 x) is its reduction   *)
(* (the series lie in w1 with coefficientwise residues, and s is a unit of   *)
(* w1). So the generators of S and their images under the involution lie in  *)
(* the ring of the x in w1 with iota(r1 x) = the reduction of x; hence S     *)
(* lies in w1 and in w2, and iota o r1, iota o r2 are the two residue maps   *)
(* of S. The order theorem X0NQ_ORDER_NORM_RESIDUE of                        *)
(* FLT/mg_x0model_order.ml gives w1 INTER w2 = S and the norm; the           *)
(* orders follow since the q-substitution of the q-th power of the           *)
(* coefficients is the q-th power.                                           *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_normred_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_order.ml";;
type_invention_error := true;;

let mg_x0model_normred_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* 1. FRACTIONS OF SERIES OVER v IN THE FIRST RING OF A TUPLE.               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The reduction of the coefficients in two steps (v -> kr -> k).            *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_INTEGRAL_COMPOSE = prove
 (`!(k0:B ring) (kr:C ring) (k:A ring) v (res:B->C) (redbar:C->A)
    (red:B->A) x.
        field k0 /\ field kr /\ field k /\ v subring_of k0 /\
        ring_homomorphism(subring_generated k0 v,kr) res /\
        ring_homomorphism(kr,k) redbar /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        (!a. a IN v ==> redbar(res a) = red a) /\
        x IN laurent_integral_coeffs k0 v
        ==> laurent_coeffmap (kr,k) redbar (laurent_coeffmap (k0,kr) res x) =
            laurent_coeffmap (k0,k) red x`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_UNIQUE THEN
  EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `kr:C ring`; `v:B->bool`; `res:B->C`;
    `x:((1->num)->B)#((1->num)->B)->bool`] LAURENT_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`kr:C ring`; `k:A ring`; `redbar:C->A`;
    `laurent_coeffmap (k0:B ring,kr:C ring) res x`] LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:int` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `x IN laurent_integral_coeffs (k0:B ring) v` THEN
  SIMP_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* A function x of level N q with x s = r, where r and s are series of       *)
(* level N q with coefficients in v and the reduction of s is not 0, lies    *)
(* in the first ring of a tuple, and iota(r1 x) is its reduction: r and s    *)
(* lie in w1 with coefficientwise residues, the residue of s is not 0, so s  *)
(* is a unit of w1.                                                          *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TUPLE_FRACTION = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 x r s.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\
        ~(q = 0) /\ valuation_subring k0 v /\ field k /\ field kr /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        ring_homomorphism(subring_generated k0 v,kr) res /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        x IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
        r IN laurent_integral_coeffs k0 v /\
        r IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
        s IN laurent_integral_coeffs k0 v /\
        s IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
        ~(laurent_coeffmap (k0,k) red s = ring_0(laurent_field k)) /\
        ring_mul (laurent_field k0) x s = r
        ==> x IN w1 /\
            x IN laurent_localized_at_ker (k0,k) red
                   (laurent_integral_coeffs k0 v) /\
            iota (r1 x) =
            laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_subring (k0:B ring) v` THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  (* the clauses of the tuple and of its first prolongation *)
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PROLONGATION_TUPLE]) THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths) THEN
    LABEL_TAC "ioh" (el 2 ths) THEN LABEL_TAC "ioc" (el 3 ths) THEN
    LABEL_TAC "c7" (el 6 ths) THEN
    MP_TAC(GEN_REWRITE_RULE I [regular_prolongation] (el 4 ths))) THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [valuation_subring] (el 0 ths)) THEN
    LABEL_TAC "ker" (el 4 ths) THEN MP_TAC(el 2 ths)) THEN
  DISCH_THEN(fun r1h -> FIRST_ASSUM(fun th ->
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_ON_SUBRING_CLAUSES (CONJ th r1h)))) THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "r1c" (el 0 ths) THEN LABEL_TAC "r1m" (el 6 ths)) THEN
  USE_THEN "ioh" (fun th ->
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_0 th) THEN
    LABEL_TAC "iom" (MATCH_MP RING_HOMOMORPHISM_MUL th) THEN
    LABEL_TAC "ioin" (CONJUNCT1
     (REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] th))) THEN
  SUBGOAL_THEN
   `ring_0 (x0_function_field (k:A ring) N) = ring_0 (laurent_field k) /\
    ring_mul (x0_function_field k N) = ring_mul (laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field; CONJUNCT2 SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(x0_function_field (k:A ring) N)
        ==> z IN ring_carrier(laurent_field k)`
  (LABEL_TAC "klk") THENL
   [REWRITE_TAC[x0_function_field] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  (* the product of the field of level N q is that of the series *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ORDER_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "lllf" (REWRITE_RULE[SUBSET] (el 5 ths)) THEN
    SUBGOAL_THEN
     `ring_mul (modular_function_field_bar (k0:B ring) hq (N * q)) x s = r`
    (LABEL_TAC "xs") THENL
     [SUBST1_TAC(el 1 ths) THEN
      REWRITE_TAC[x0_function_field; CONJUNCT2 SUBFIELD_GENERATED] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC]) THEN
  (* r and s lie in w1 with coefficientwise residues *)
  USE_THEN "c7" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (CONJ
     (ASSUME `r IN laurent_integral_coeffs (k0:B ring) v`)
     (ASSUME `r IN ring_carrier
                (modular_function_field_bar (k0:B ring) hq (N * q))`))) THEN
    STRIP_ASSUME_TAC(MATCH_MP th (CONJ
     (ASSUME `s IN laurent_integral_coeffs (k0:B ring) v`)
     (ASSUME `s IN ring_carrier
                (modular_function_field_bar (k0:B ring) hq (N * q))`)))) THEN
  USE_THEN "r1c" (fun th -> MAP_EVERY (fun t ->
    MP_TAC(MATCH_MP th (ASSUME t)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [`r IN (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
    `s IN (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`]) THEN
  SUBGOAL_THEN
   `iota (laurent_coeffmap (k0:B ring,kr:C ring) res r) =
    laurent_coeffmap (k0,k:A ring) red r /\
    iota (laurent_coeffmap (k0,kr) res s) = laurent_coeffmap (k0,k) red s`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ioc" (fun th -> ASM_SIMP_TAC[th]) THEN CONJ_TAC THEN
    MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_COMPOSE THEN
    EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the residue of s is not 0, so s is a unit of w1 *)
  SUBGOAL_THEN
   `~(laurent_coeffmap (k0:B ring,kr:C ring) res s =
      ring_0 (x0_function_field_full kr N))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `iota (laurent_coeffmap (k0:B ring,kr:C ring) res s) =
      laurent_coeffmap (k0,k:A ring) red s` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ker" (fun th -> MP_TAC(MATCH_MP th (ASSUME
   `s IN (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`))) THEN
  ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `x IN (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `x = ring_mul (modular_function_field_bar (k0:B ring) hq (N * q)) r
            (ring_inv (modular_function_field_bar k0 hq (N * q)) s)`
    SUBST1_TAC THENL
     [USE_THEN "xs" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `ring_mul (r:A ring) c d = ring_1 r
        ==> a = ring_mul r (ring_mul r a c) d`)) THEN
      ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the residue of x times the reduction of s is the reduction of r *)
  SUBGOAL_THEN
   `ring_mul (laurent_field k)
      (iota ((r1:(((1->num)->B)#((1->num)->B)->bool)->
                 (((1->num)->C)#((1->num)->C)->bool)) x))
      (laurent_coeffmap (k0:B ring,k:A ring) red s) =
    laurent_coeffmap (k0,k) red r`
  (LABEL_TAC "key") THENL
   [USE_THEN "r1m" (fun th -> MP_TAC(MATCH_MP th (CONJ
     (ASSUME `x IN (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`)
     (ASSUME `s IN (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`)))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM
     `iota:(((1->num)->C)#((1->num)->C)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)`) THEN
    USE_THEN "iom" (fun th -> ASM_SIMP_TAC[th]) THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
    `x:((1->num)->B)#((1->num)->B)->bool`;
    `r:((1->num)->B)#((1->num)->B)->bool`;
    `s:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_RED_LOC_INTEGRAL_FRACTION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
    `laurent_integral_coeffs (k0:B ring) v`;
    `x:((1->num)->B)#((1->num)->B)->bool`] LAURENT_RED_LOC_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBSET_REFL; LAURENT_INTEGRAL_COEFFS_SUBRING]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  MAP_EVERY EXISTS_TAC
   [`r:((1->num)->B)#((1->num)->B)->bool`;
    `s:((1->num)->B)#((1->num)->B)->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "klk" MATCH_MP_TAC THEN USE_THEN "ioin" MATCH_MP_TAC THEN
  USE_THEN "r1c" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The functions x of level N q in w1 that are fractions of series over v    *)
(* with iota(r1 x) = the reduction of x form a subring of the field of       *)
(* level N q.                                                                *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TUPLE_FIRST_SUBRING = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\
        ~(q = 0) /\ valuation_subring k0 v /\ field k /\ field kr /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        ring_homomorphism(subring_generated k0 v,kr) res /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2))
        ==> {x | x IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
                 x IN w1 /\
                 x IN laurent_localized_at_ker (k0,k) red
                        (laurent_integral_coeffs k0 v) /\
                 iota (r1 x) =
                 laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v) x}
            subring_of modular_function_field_bar k0 hq (N * q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_subring (k0:B ring) v` THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  (* the operations of the two fields are those of the series fields *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ORDER_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    SUBGOAL_THEN
     `ring_0 (modular_function_field_bar (k0:B ring) hq (N * q)) =
      ring_0 (laurent_field k0) /\
      ring_1 (modular_function_field_bar k0 hq (N * q)) =
      ring_1 (laurent_field k0) /\
      ring_neg (modular_function_field_bar k0 hq (N * q)) =
      ring_neg (laurent_field k0) /\
      ring_add (modular_function_field_bar k0 hq (N * q)) =
      ring_add (laurent_field k0) /\
      ring_mul (modular_function_field_bar k0 hq (N * q)) =
      ring_mul (laurent_field k0)`
    (LABEL_TAC "lo") THENL
     [SUBST1_TAC(el 1 ths) THEN
      REWRITE_TAC[x0_function_field; CONJUNCT2 SUBFIELD_GENERATED];
      ALL_TAC] THEN
    LABEL_TAC "llc" (REWRITE_RULE[subring_of; SUBSET] (el 6 ths))) THEN
  SUBGOAL_THEN
   `ring_0 (x0_function_field (k:A ring) N) = ring_0 (laurent_field k) /\
    ring_1 (x0_function_field k N) = ring_1 (laurent_field k) /\
    ring_neg (x0_function_field k N) = ring_neg (laurent_field k) /\
    ring_add (x0_function_field k N) = ring_add (laurent_field k) /\
    ring_mul (x0_function_field k N) = ring_mul (laurent_field k)`
  (LABEL_TAC "ko") THENL
   [REWRITE_TAC[x0_function_field; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  (* the rules of r1 on w1 and of iota *)
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PROLONGATION_TUPLE]) THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "ioh" (el 2 ths) THEN
    MP_TAC(GEN_REWRITE_RULE I [regular_prolongation] (el 4 ths))) THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    let ws = CONJUNCT1(CONJUNCT2
      (GEN_REWRITE_RULE I [valuation_subring] (el 0 ths))) in
    USE_THEN "lo" (fun lo ->
      LABEL_TAC "w1c" (REWRITE_RULE[lo]
        (REWRITE_RULE[subring_of; SUBSET] ws)) THEN
      LABEL_TAC "r1cl" (REWRITE_RULE[lo]
        (MATCH_MP RING_HOMOMORPHISM_ON_SUBRING_CLAUSES
          (CONJ ws (el 2 ths)))))) THEN
  USE_THEN "ioh" (fun th -> USE_THEN "ko" (fun ko ->
    LABEL_TAC "iocl" (REWRITE_RULE[ko]
      (REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] th)))) THEN
  (* the fractions of series over v and their reduction *)
  SUBGOAL_THEN
   `laurent_localized_at_ker (k0:B ring,k:A ring) red
      (laurent_integral_coeffs k0 v) subring_of laurent_field k0 /\
    ring_homomorphism
     (subring_generated (laurent_field k0)
        (laurent_localized_at_ker (k0,k) red (laurent_integral_coeffs k0 v)),
      laurent_field k)
     (laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v))`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LAURENT_LOCALIZED_AT_KER_SUBRING;
      MATCH_MP_TAC LAURENT_RED_LOC_HOMOMORPHISM] THEN
    EXISTS_TAC `v:B->bool` THEN
    ASM_SIMP_TAC[SUBSET_REFL; LAURENT_INTEGRAL_COEFFS_SUBRING];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "fic" (REWRITE_RULE[subring_of; SUBSET] (CONJUNCT1 th)) THEN
    LABEL_TAC "rhocl" (MATCH_MP RING_HOMOMORPHISM_ON_SUBRING_CLAUSES th)) THEN
  USE_THEN "lo" (fun lo ->
    REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM; lo]) THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* 2. THE ORDER LIES IN BOTH RINGS OF A TUPLE.                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The two rings of a tuple are subrings of the field of level N q with      *)
(* ring homomorphisms iota o r1, iota o r2 to kap; the order lies in both,   *)
(* and on it they are the reduction of fractions and its composition with    *)
(* the Atkin-Lehner involution.                                              *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TUPLE_ORDER = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ ~(q divides N) /\ valuation_subring k0 v /\ field k /\
        field kr /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        ring_homomorphism(subring_generated k0 v,kr) res /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2))
        ==> w1 subring_of modular_function_field_bar k0 hq (N * q) /\
            w2 subring_of modular_function_field_bar k0 hq (N * q) /\
            ring_homomorphism
             (subring_generated (modular_function_field_bar k0 hq (N * q)) w1,
              x0_function_field k N) (iota o r1) /\
            ring_homomorphism
             (subring_generated (modular_function_field_bar k0 hq (N * q)) w2,
              x0_function_field k N) (iota o r2) /\
            (!z. z IN ring_carrier(subring_generated
                   (modular_function_field_bar k0 hq (N * q))
                   ({laurent_qexpand k0 q (modular_jq k0),
                     laurent_qexpand k0 q
                      (laurent_qexpand k0 N (modular_jq k0))} UNION
                    modular_localized (k0,k) v red N))
                 ==> z IN w1 /\ z IN w2 /\
                     iota (r1 z) =
                     laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v)
                       z /\
                     iota (r2 z) =
                     laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v)
                       (atkin_lehner_bar k0 hq N q z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_subring (k0:B ring) v` THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k0:B ring` LAURENT_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  (* the ring of the fractions in w1 with the right residue, its preimage    *)
  (* under the involution, and the fraction lemma                            *)
  FIRST_ASSUM(fun pt -> MP_TAC(PART_MATCH
    (fun t -> el 9 (conjuncts(lhand t))) X0NQ_TUPLE_FIRST_SUBRING
    (concl pt))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "tsub") THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    ATKIN_LEHNER_BAR_RING_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun ah -> USE_THEN "tsub" (fun ts ->
    LABEL_TAC "usub"
     (MATCH_MP SUBRING_OF_HOMOMORPHIC_PREIMAGE (CONJ ah ts)))) THEN
  FIRST_ASSUM(fun pt -> MP_TAC(GENL
    [`x:((1->num)->B)#((1->num)->B)->bool`;
     `r:((1->num)->B)#((1->num)->B)->bool`;
     `s:((1->num)->B)#((1->num)->B)->bool`]
    (PART_MATCH (fun t -> el 9 (conjuncts(lhand t))) X0NQ_TUPLE_FRACTION
      (concl pt)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "frac") THEN
  (* the series over v, the fields, the values of the involution *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ORDER_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "subp" (REWRITE_RULE[SUBSET] (el 4 ths)) THEN
    LABEL_TAC "lllf" (REWRITE_RULE[SUBSET] (el 5 ths)) THEN
    ASSUME_TAC(MATCH_MP IN_SUBRING_1 (el 6 ths)) THEN
    ASSUME_TAC(el 7 ths) THEN ASSUME_TAC(el 8 ths) THEN
    LABEL_TAC "beta" (el 9 ths)) THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`]
    LAURENT_INTEGRAL_COEFFS_SUBRING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP IN_SUBRING_1 th) THEN LABEL_TAC "rsub" th) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`]
    LAURENT_COEFFMAP_INTEGRAL_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun hm -> USE_THEN "rsub" (fun th ->
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_ON_SUBRING_CLAUSES (CONJ th hm)))) THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "cmc" (el 0 ths) THEN ASSUME_TAC(el 2 ths)) THEN
  (* a series over v of level N q lies in the ring *)
  SUBGOAL_THEN
   `!y. y IN laurent_integral_coeffs (k0:B ring) v /\
        y IN ring_carrier(modular_function_field_bar k0 hq (N * q))
        ==> y IN w1 /\
            y IN laurent_localized_at_ker (k0,k:A ring) red
                   (laurent_integral_coeffs k0 v) /\
            iota ((r1:(((1->num)->B)#((1->num)->B)->bool)->
                      (((1->num)->C)#((1->num)->C)->bool)) y) =
            laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v) y`
  (LABEL_TAC "int") THENL
   [X_GEN_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
    USE_THEN "frac" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`y:((1->num)->B)#((1->num)->B)->bool`;
      `ring_1 (laurent_field (k0:B ring))`] THEN
    ASM_SIMP_TAC[RING_MUL_RID; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  (* j, j(q^N) and their q-substitutions *)
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    X0N_GAUSS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "mi" o REWRITE_RULE[SUBSET] o el 5 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `modular_jq k0 IN laurent_integral_coeffs (k0:B ring) v /\
    laurent_qexpand k0 N (modular_jq k0) IN laurent_integral_coeffs k0 v`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "mi" MATCH_MP_TAC THEN
    REWRITE_TAC[MODULAR_RING] THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[MODULAR_JQ; LAURENT_QEXPAND; IN_UNION; IN_INSERT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    X0N_GAUSS_FRACTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "ex" (CONJUNCT1 th) THEN
    LABEL_TAC "mr" (CONJUNCT2(CONJUNCT2 th))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `red:B->A`] X0NQ_ORDER_RESIDUE_VALUES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "va") (LABEL_TAC "vb")) THEN
  USE_THEN "va" (fun th -> MAP_EVERY (fun (a,b) ->
    let ths = CONJUNCTS(MATCH_MP th (CONJ (ASSUME a) (ASSUME b))) in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 2 ths))
   [`modular_jq k0 IN laurent_integral_coeffs (k0:B ring) v`,
    `modular_jq k0 IN
     ring_carrier(modular_function_field_bar (k0:B ring) hq N)`;
    `laurent_qexpand k0 N (modular_jq k0) IN
     laurent_integral_coeffs (k0:B ring) v`,
    `laurent_qexpand k0 N (modular_jq k0) IN
     ring_carrier(modular_function_field_bar (k0:B ring) hq N)`]) THEN
  SUBGOAL_THEN
   `laurent_qexpand k0 q (modular_jq k0) IN
    laurent_integral_coeffs (k0:B ring) v /\
    laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq k0)) IN
    laurent_integral_coeffs k0 v /\
    modular_jq k0 IN
    ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
    laurent_qexpand k0 N (modular_jq k0) IN
    ring_carrier(modular_function_field_bar k0 hq (N * q))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND_INTEGRAL_COEFFS]; ALL_TAC] THEN
  USE_THEN "int" (fun th -> MAP_EVERY (fun (a,b) ->
    STRIP_ASSUME_TAC(MATCH_MP th (CONJ (ASSUME a) (ASSUME b))))
   [`laurent_qexpand k0 q (modular_jq k0) IN
     laurent_integral_coeffs (k0:B ring) v`,
    `laurent_qexpand k0 q (modular_jq k0) IN
     ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`;
    `laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq k0)) IN
     laurent_integral_coeffs (k0:B ring) v`,
    `laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq k0)) IN
     ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`;
    `modular_jq k0 IN laurent_integral_coeffs (k0:B ring) v`,
    `modular_jq k0 IN
     ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`;
    `laurent_qexpand k0 N (modular_jq k0) IN
     laurent_integral_coeffs (k0:B ring) v`,
    `laurent_qexpand k0 N (modular_jq k0) IN
     ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`]) THEN
  (* the elements of the localized ring of level N, their q-substitutions *)
  SUBGOAL_THEN
   `!t. t IN modular_localized (k0:B ring,k:A ring) v red N
        ==> t IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            t IN w1 /\
            t IN laurent_localized_at_ker (k0,k) red
                   (laurent_integral_coeffs k0 v) /\
            iota ((r1:(((1->num)->B)#((1->num)->B)->bool)->
                      (((1->num)->C)#((1->num)->C)->bool)) t) =
            laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v) t /\
            atkin_lehner_bar k0 hq N q t IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            atkin_lehner_bar k0 hq N q t IN w1 /\
            atkin_lehner_bar k0 hq N q t IN
            laurent_localized_at_ker (k0,k) red
              (laurent_integral_coeffs k0 v) /\
            iota (r1 (atkin_lehner_bar k0 hq N q t)) =
            laurent_red_loc (k0,k) red (laurent_integral_coeffs k0 v)
              (atkin_lehner_bar k0 hq N q t)`
  (LABEL_TAC "vt") THENL
   [X_GEN_TAC `t:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    USE_THEN "ex" (fun th -> MP_TAC(MATCH_MP th (ASSUME
     `t IN modular_localized (k0:B ring,k:A ring) v red N`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `r:((1->num)->B)#((1->num)->B)->bool`
     (X_CHOOSE_THEN `s:((1->num)->B)#((1->num)->B)->bool`
       STRIP_ASSUME_TAC)) THEN
    USE_THEN "mr" (fun th -> MAP_EVERY (fun a ->
      ASSUME_TAC(CONJUNCT1(MATCH_MP th (ASSUME a))))
     [`r IN modular_ring (k0:B ring) v N`;
      `s IN modular_ring (k0:B ring) v N`]) THEN
    USE_THEN "vb" (fun th -> MAP_EVERY (fun a ->
      let ths = CONJUNCTS(MATCH_MP th (ASSUME a)) in
      ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 3 ths))
     [`r IN modular_localized (k0:B ring,k:A ring) v red N`;
      `s IN modular_localized (k0:B ring,k:A ring) v red N`]) THEN
    USE_THEN "vb" (fun th ->
      let ths = CONJUNCTS(MATCH_MP th (ASSUME
       `t IN modular_localized (k0:B ring,k:A ring) v red N`)) in
      ASSUME_TAC(el 0 ths) THEN SUBST1_TAC(el 2 ths) THEN
      ASSUME_TAC(el 3 ths)) THEN
    USE_THEN "mi" (fun th -> MAP_EVERY (fun a ->
      ASSUME_TAC(MATCH_MP th (ASSUME a)))
     [`r IN modular_ring (k0:B ring) v N`;
      `s IN modular_ring (k0:B ring) v N`]) THEN
    SUBGOAL_THEN
     `t IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q)) /\
      r IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
      s IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
      t IN ring_carrier(laurent_field k0) /\
      s IN ring_carrier(laurent_field k0) /\
      laurent_qexpand k0 q r IN laurent_integral_coeffs k0 v /\
      laurent_qexpand k0 q s IN laurent_integral_coeffs k0 v /\
      laurent_coeffmap (k0,k:A ring) red s IN ring_carrier(laurent_field k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_QEXPAND_INTEGRAL_COEFFS]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT
     `(a /\ b /\ c) /\ (d /\ e /\ f) ==> a /\ b /\ c /\ d /\ e /\ f`) THEN
    CONJ_TAC THEN USE_THEN "frac" MATCH_MP_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`r:((1->num)->B)#((1->num)->B)->bool`;
        `s:((1->num)->B)#((1->num)->B)->bool`] THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC
       [`laurent_qexpand (k0:B ring) q r`;
        `laurent_qexpand (k0:B ring) q s`] THEN
      ASM_SIMP_TAC[GSYM LAURENT_QEXPAND_MUL] THEN
      MP_TAC(ISPECL
       [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `q:num`;
        `s:((1->num)->B)#((1->num)->B)->bool`]
        LAURENT_COEFFMAP_INTEGRAL_QEXPAND) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_EQ_ZERO_IFF]];
    ALL_TAC] THEN
  (* the generators lie in the ring and in its preimage: so does the order *)
  (let g0 =
    `{laurent_qexpand k0 q (modular_jq k0),
      laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq k0))}
     UNION modular_localized (k0:B ring,k:A ring) v red N`
   and minimal = REWRITE_RULE[IMP_CONJ_ALT] SUBRING_GENERATED_MINIMAL in
   USE_THEN "tsub" (MP_TAC o SPEC g0 o MATCH_MP minimal) THEN
   USE_THEN "usub" (MP_TAC o SPEC g0 o MATCH_MP minimal)) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_IN_UNION; FORALL_IN_INSERT;
              NOT_IN_EMPTY] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "vt" (fun th -> SIMP_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "su") THEN DISCH_THEN(LABEL_TAC "st") THEN
  (* the two rings, their residue maps, the clauses of the second ring *)
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PROLONGATION_TUPLE]) THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    let p1 = CONJUNCTS(GEN_REWRITE_RULE I [regular_prolongation] (el 4 ths))
    and p2 = CONJUNCTS(GEN_REWRITE_RULE I [regular_prolongation] (el 5 ths))
    in
    ASSUME_TAC(CONJUNCT1(CONJUNCT2
      (GEN_REWRITE_RULE I [valuation_subring] (el 0 p1)))) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2
      (GEN_REWRITE_RULE I [valuation_subring] (el 0 p2)))) THEN
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_COMPOSE
      (CONJ (el 2 p1) (el 2 ths))) THEN
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_COMPOSE
      (CONJ (el 2 p2) (el 2 ths))) THEN
    LABEL_TAC "c8" (el 7 ths) THEN LABEL_TAC "c9" (el 8 ths) THEN
    LABEL_TAC "c10" (el 9 ths)) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
  REMOVE_THEN "st" (MP_TAC o SPEC
   `z:((1->num)->B)#((1->num)->B)->bool`) THEN
  REMOVE_THEN "su" (MP_TAC o SPEC
   `z:((1->num)->B)#((1->num)->B)->bool`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `z IN (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`
  ASSUME_TAC THENL
   [USE_THEN "c9" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
     `z IN ring_carrier
            (modular_function_field_bar (k0:B ring) hq (N * q))`)]) THEN
    USE_THEN "c8" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (ASSUME
     `atkin_lehner_bar k0 hq N q z IN
      ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`))])
    THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "c10" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
   `z IN (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`)]) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 3. THE NORM OF A FUNCTION IN BOTH RINGS OF A TUPLE.                       *)
(* ========================================================================= *)

let X0NQ_NORM_RESIDUE_OF_TUPLE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 f.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\ field kr /\
        ring_homomorphism(subring_generated k0 v,kr) res /\
        IMAGE res v = ring_carrier kr /\
        (!a. a IN v
             ==> (res a = ring_0 kr <=>
                  a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        algebraically_closed_field k /\ ~(q divides N) /\
        IMAGE red v = ring_carrier k /\
        f IN w1 /\ f IN w2
        ==> f IN ring_carrier(subring_generated
                   (modular_function_field_bar k0 hq (N * q))
                   ({laurent_qexpand k0 q (modular_jq k0),
                     laurent_qexpand k0 q
                      (laurent_qexpand k0 N (modular_jq k0))} UNION
                    modular_localized (k0,k) v red N)) /\
            algebra_norm
             (modular_function_field_bar k0 hq N,
              modular_function_field_bar k0 hq (N * q))
             (hecke_alpha_bar k0 N q) f IN
            modular_localized (k0,k) v red N /\
            modular_red_loc_hom (k0,k) v red N
             (algebra_norm
               (modular_function_field_bar k0 hq N,
                modular_function_field_bar k0 hq (N * q))
               (hecke_alpha_bar k0 N q) f) =
            ring_mul (laurent_field k) (iota (r1 f))
             (laurent_coeffmap (k,k) (\a. ring_pow k a q) (iota (r2 f)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(rational_field,k0) (hq:real->B) /\
    valuation_subring k0 v`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                    FIELD_EXTENSION_IMP_HOMOMORPHISM];
      UNDISCH_TAC `valuation_lies_over (k0:B ring) (v,m) q` THEN
      SIMP_TAC[valuation_lies_over]];
    ALL_TAC] THEN
  (* the order lies in both rings; their residue maps on it *)
  FIRST_ASSUM(fun pt -> MP_TAC(PART_MATCH
    (fun t -> el 10 (conjuncts(lhand t))) X0NQ_TUPLE_ORDER (concl pt))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 4 ths)) THEN
    LABEL_TAC "to" (el 4 ths)) THEN
  (* the order theorem *)
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`] X0NQ_ORDER_NORM_RESIDUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nb")
   (LABEL_TAC "ci" o CONJUNCT2)) THEN
  (* f lies in the order: the two rings meet in it *)
  SUBGOAL_THEN
   `f IN ring_carrier(subring_generated
           (modular_function_field_bar (k0:B ring) hq (N * q))
           ({laurent_qexpand k0 q (modular_jq k0),
             laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq k0))}
            UNION modular_localized (k0,k:A ring) v red N))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool) INTER w2 =
      ring_carrier(subring_generated
        (modular_function_field_bar (k0:B ring) hq (N * q))
        ({laurent_qexpand k0 q (modular_jq k0),
          laurent_qexpand k0 q (laurent_qexpand k0 N (modular_jq k0))}
         UNION modular_localized (k0,k:A ring) v red N))`
    (SUBST1_TAC o SYM) THENL
     [USE_THEN "ci" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`(iota:(((1->num)->C)#((1->num)->C)->bool)->
               (((1->num)->A)#((1->num)->A)->bool)) o
         (r1:(((1->num)->B)#((1->num)->B)->bool)->
             (((1->num)->C)#((1->num)->C)->bool))`;
        `(iota:(((1->num)->C)#((1->num)->C)->bool)->
               (((1->num)->A)#((1->num)->A)->bool)) o
         (r2:(((1->num)->B)#((1->num)->B)->bool)->
             (((1->num)->C)#((1->num)->C)->bool))`] THEN
      ASM_REWRITE_TAC[SUBSET; o_THM] THEN
      USE_THEN "to" (fun th -> SIMP_TAC[th]);
      ASM_REWRITE_TAC[IN_INTER]];
    ALL_TAC] THEN
  REMOVE_THEN "nb" (MP_TAC o SPEC
   `f:((1->num)->B)#((1->num)->B)->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 4 ths; el 5 ths]) THEN
  REMOVE_THEN "to" (MP_TAC o SPEC
   `f:((1->num)->B)#((1->num)->B)->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 2 ths; el 3 ths]) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 4. THE NORM REDUCTION.                                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The strong form: no place specialization and no integrality of the two    *)
(* degeneracy maps is used. If the residues of f are not 0, the reduction    *)
(* of the norm is a product of two functions that are not 0, and the order   *)
(* of the coefficientwise q-th power of b at the Frobenius image F u is the  *)
(* order of b at u (its q-substitution is the q-th power of b).              *)
(* ------------------------------------------------------------------------- *)

let X0NQ_NORM_REDUCTION_OF_TUPLE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 f.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\ field kr /\
        ring_homomorphism(subring_generated k0 v,kr) res /\
        IMAGE res v = ring_carrier kr /\
        (!a. a IN v
             ==> (res a = ring_0 kr <=>
                  a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        algebraically_closed_field k /\ ~(q divides N) /\
        IMAGE red v = ring_carrier k /\
        f IN w1 /\ f IN w2 /\
        ~(r1 f = ring_0(x0_function_field_full kr N)) /\
        ~(r2 f = ring_0(x0_function_field_full kr N))
        ==> algebra_norm
             (modular_function_field_bar k0 hq N,
              modular_function_field_bar k0 hq (N * q))
             (hecke_alpha_bar k0 N q) f IN
            modular_localized (k0,k) v red N /\
            ~(modular_red_loc_hom (k0,k) v red N
               (algebra_norm
                 (modular_function_field_bar k0 hq N,
                  modular_function_field_bar k0 hq (N * q))
                 (hecke_alpha_bar k0 N q) f) =
              ring_0(x0_function_field k N)) /\
            (!u. curve_place (k,x0_function_field k N) (laurent_const k) u
                 ==> curve_ord (x0_function_field k N)
                       (frob_on_places_geom_level k q N u)
                       (modular_red_loc_hom (k0,k) v red N
                         (algebra_norm
                           (modular_function_field_bar k0 hq N,
                            modular_function_field_bar k0 hq (N * q))
                           (hecke_alpha_bar k0 N q) f)) =
                     curve_ord (x0_function_field k N)
                       (frob_on_places_geom_level k q N u) (iota (r1 f)) +
                     curve_ord (x0_function_field k N) u (iota (r2 f)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  (* the norm and its reduction *)
  FIRST_ASSUM(fun pt -> MP_TAC(PART_MATCH
    (fun t -> el 13 (conjuncts(lhand t))) X0NQ_NORM_RESIDUE_OF_TUPLE
    (concl pt))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 1 ths; el 2 ths]) THEN
  (* the fields; the operations of kap *)
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `field (x0_function_field_full (kr:C ring) N) /\
    field (x0_function_field (k:A ring) N) /\
    ring_0 (laurent_field k) = ring_0 (x0_function_field k N) /\
    ring_mul (laurent_field k) = ring_mul (x0_function_field k N)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field_full; x0_function_field;
                CONJUNCT2 SUBFIELD_GENERATED] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(x0_function_field (k:A ring) N)
        ==> z IN ring_carrier(laurent_field k)`
  (LABEL_TAC "klk") THENL
   [REWRITE_TAC[x0_function_field] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  (* the residues of f lie in the field over kr; iota is injective *)
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PROLONGATION_TUPLE]) THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    let p1 = CONJUNCTS(GEN_REWRITE_RULE I [regular_prolongation] (el 4 ths))
    and p2 = CONJUNCTS(GEN_REWRITE_RULE I [regular_prolongation] (el 5 ths))
    in
    let s1 = CONJUNCT1(CONJUNCT2
      (GEN_REWRITE_RULE I [valuation_subring] (el 0 p1)))
    and s2 = CONJUNCT1(CONJUNCT2
      (GEN_REWRITE_RULE I [valuation_subring] (el 0 p2))) in
    LABEL_TAC "ioh" (el 2 ths) THEN
    LABEL_TAC "r1c" (CONJUNCT1
      (MATCH_MP RING_HOMOMORPHISM_ON_SUBRING_CLAUSES (CONJ s1 (el 2 p1))))
    THEN
    LABEL_TAC "r2c" (CONJUNCT1
      (MATCH_MP RING_HOMOMORPHISM_ON_SUBRING_CLAUSES (CONJ s2 (el 2 p2)))))
  THEN
  USE_THEN "ioh" (fun th -> MP_TAC(MATCH_MP
    FIELD_HOMOMORPHISM_IMP_MONOMORPHISM (CONJ th (ASSUME
     `field (x0_function_field_full (kr:C ring) N)`)))) THEN
  MATCH_MP_TAC(TAUT `~p /\ (q ==> r) ==> p \/ q ==> r`) THEN CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC
     `ring_1 (x0_function_field_full (kr:C ring) N)`) THEN
    USE_THEN "ioh" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th; RING_1]) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    DISCH_THEN(LABEL_TAC "iom")] THEN
  USE_THEN "r1c" (fun th -> ASSUME_TAC(MATCH_MP th (ASSUME
   `f IN (w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`))) THEN
  USE_THEN "r2c" (fun th -> ASSUME_TAC(MATCH_MP th (ASSUME
   `f IN (w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`))) THEN
  USE_THEN "ioh" (fun ioh -> USE_THEN "iom" (fun iom ->
    MAP_EVERY (fun a -> let mth = ASSUME a in
      ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ ioh mth)) THEN
      MP_TAC(MATCH_MP RING_MONOMORPHISM_EQ_0 (CONJ iom mth)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC)
     [`(r1:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->C)#((1->num)->C)->bool)) f IN
       ring_carrier(x0_function_field_full (kr:C ring) N)`;
      `(r2:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->C)#((1->num)->C)->bool)) f IN
       ring_carrier(x0_function_field_full (kr:C ring) N)`])) THEN
  ABBREV_TAC
   `ra:((1->num)->A)#((1->num)->A)->bool =
    iota ((r1:(((1->num)->B)#((1->num)->B)->bool)->
              (((1->num)->C)#((1->num)->C)->bool)) f)` THEN
  ABBREV_TAC
   `rb:((1->num)->A)#((1->num)->A)->bool =
    iota ((r2:(((1->num)->B)#((1->num)->B)->bool)->
              (((1->num)->C)#((1->num)->C)->bool)) f)` THEN
  (* the coefficientwise q-th power of rb *)
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `N:num`;
    `rb:((1->num)->A)#((1->num)->A)->bool`]
    X0_FUNCTION_FIELD_COEFFMAP_FROBENIUS_IN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `N:num`;
    `rb:((1->num)->A)#((1->num)->A)->bool`]
    X0_FUNCTION_FIELD_QEXPAND_COEFFMAP_FROBENIUS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`;
    `laurent_coeffmap (k:A ring,k) (\c. ring_pow k c q) rb`]
    LAURENT_QEXPAND_EQ_ZERO_IFF) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN
  (* the orders *)
  X_GEN_TAC `u:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `N:num`;
    `u:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    CURVE_PLACE_FROB_ON_PLACES_GEOM_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
    `frob_on_places_geom_level (k:A ring) q N u`;
    `ra:((1->num)->A)#((1->num)->A)->bool`;
    `laurent_coeffmap (k:A ring,k) (\c. ring_pow k c q) rb`]
    CURVE_ORD_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `N:num`;
    `u:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `laurent_coeffmap (k:A ring,k) (\c. ring_pow k c q) rb`]
    CURVE_ORD_LAURENT_QEXPAND_EQ_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
    `u:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `rb:((1->num)->A)#((1->num)->A)->bool`; `q:num`] CURVE_ORD_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The norm reduction as the model of X_0(N q) states it (with a place       *)
(* specialization and the integrality of the two degeneracy maps among its   *)
(* conditions): a special case of the strong form.                           *)
(* ------------------------------------------------------------------------- *)

let X0NQ_NORM_REDUCTION = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 f.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
       N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr
       /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
       ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
       k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v
       red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\
       algebraically_closed_field k /\ ~(q divides N) /\
   IMAGE red v = ring_carrier k /\
   f IN w1 /\ f IN w2 /\ ~(r1 f = ring_0(x0_function_field_full kr N)) /\
       ~(r2 f = ring_0(x0_function_field_full kr N))
   ==> algebra_norm (modular_function_field_bar k0 hq
       N,modular_function_field_bar k0 hq (N * q)) (hecke_alpha_bar k0 N q)
       f IN modular_localized (k0,k) v red N /\
       ~(modular_red_loc_hom (k0,k) v red N (algebra_norm
           (modular_function_field_bar k0 hq N,modular_function_field_bar
           k0 hq (N * q)) (hecke_alpha_bar k0 N q) f) =
           ring_0(x0_function_field k N)) /\
       !u. curve_place (k,x0_function_field k N) (laurent_const k) u
           ==> curve_ord (x0_function_field k N) (frob_on_places_geom_level
               k q N u)
                 (modular_red_loc_hom (k0,k) v red N (algebra_norm
                     (modular_function_field_bar k0 hq
                     N,modular_function_field_bar k0 hq (N * q))
                     (hecke_alpha_bar k0 N q) f)) =
               curve_ord (x0_function_field k N) (frob_on_places_geom_level
                   k q N u) (iota(r1 f)) +
               curve_ord (x0_function_field k N) u (iota(r2 f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC X0NQ_NORM_REDUCTION_OF_TUPLE THEN
  MAP_EVERY EXISTS_TAC
   [`m:B->bool`; `kr:C ring`; `res:B->C`; `redbar:C->A`;
    `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `w2:(((1->num)->B)#((1->num)->B)->bool)->bool`] THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_x0model_normred_saved_interface;;
type_invention_error := mg_x0model_normred_saved_tie;;
