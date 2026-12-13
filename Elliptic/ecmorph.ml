(* ========================================================================= *)
(* Morphisms of Weierstrass curves: base change along field homomorphisms   *)
(* and changes of variables                                                 *)
(*                                                                           *)
(*         x = u^2 x' + r,     y = u^3 y' + u^2 s x' + t     (u <> 0)       *)
(*                                                                           *)
(* as group homomorphisms and isomorphisms, with the transformation of the  *)
(* coefficients and invariants (Silverman, AEC III.1, Table 3.1), and the   *)
(* normal form y^2 = x^3 + a x^2 + b x for a curve with a 2-torsion point.  *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecgroup.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecmorph_iface = !the_interface;;
let ellport_ecmorph_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;


(* ------------------------------------------------------------------------- *)
(* Base change of points along a ring homomorphism, which commutes with the  *)
(* group operations when it is a monomorphism of fields.                     *)
(* ------------------------------------------------------------------------- *)

let FIELD_HOMOMORPHISM_IMAGE_RULE =
  let pth = prove
   (`!r r' (f:A->B).
          field r /\ ring_homomorphism(r,r') f
          ==> (!x. x IN ring_carrier r
                   ==> x IN ring_carrier r /\ f x = f x) /\
              (ring_0 r IN ring_carrier r /\ f(ring_0 r) = ring_0 r') /\
              (ring_1 r IN ring_carrier r /\ f(ring_1 r) = ring_1 r') /\
              (!n. ring_of_num r n IN ring_carrier r /\
                   f(ring_of_num r n) = ring_of_num r' n) /\
              (!x x'. x IN ring_carrier r /\ f x = x'
                      ==> ring_neg r x IN ring_carrier r /\
                          f(ring_neg r x) = ring_neg r' x') /\
              (!x x'. x IN ring_carrier r /\ f x = x'
                      ==> ring_inv r x IN ring_carrier r /\
                          f(ring_inv r x) = ring_inv r' x') /\
              (!n x x'.
                  x IN ring_carrier r /\ f x = x'
                  ==> ring_pow r x n IN ring_carrier r /\
                      f(ring_pow r x n) = ring_pow r' x' n) /\
              (!x x' y y'.
                  (x IN ring_carrier r /\ f x = x') /\
                  (y IN ring_carrier r /\ f y = y')
                  ==> ring_add r x y IN ring_carrier r /\
                      f(ring_add r x y) = ring_add r' x' y') /\
              (!x x' y y'.
                  (x IN ring_carrier r /\ f x = x') /\
                  (y IN ring_carrier r /\ f y = y')
                  ==> ring_sub r x y IN ring_carrier r /\
                      f(ring_sub r x y) = ring_sub r' x' y') /\
              (!x x' y y'.
                  (x IN ring_carrier r /\ f x = x') /\
                  (y IN ring_carrier r /\ f y = y')
                  ==> ring_mul r x y IN ring_carrier r /\
                      f(ring_mul r x y) = ring_mul r' x' y') /\
              (!x x' y y'.
                  (x IN ring_carrier r /\ f x = x') /\
                  (y IN ring_carrier r /\ f y = y')
                  ==> ring_div r x y IN ring_carrier r /\
                      f(ring_div r x y) = ring_div r' x' y')`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MAP_EVERY (fun th -> MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`] th))
     [FIELD_HOMOMORPHISM_INV; FIELD_HOMOMORPHISM_DIV;
      RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_RING_OF_NUM;
      RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_ADD;
      RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL] THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    REWRITE_TAC[RING_0; RING_1; RING_OF_NUM] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rhs(concl th))))) THEN
    ASM_SIMP_TAC[RING_NEG; RING_INV; RING_POW; RING_ADD; RING_SUB; RING_MUL;
                 RING_DIV]) in
  fun fth hth ->
    let [pth_asm; pth_0; pth_1; pth_num; pth_neg; pth_inv; pth_pow;
         pth_add; pth_sub; pth_mul],pth_div =
      splitlist CONJ_PAIR (MATCH_MP pth (CONJ fth hth)) in
    let rec mterm tm =
      match tm with
        Comb(Const("ring_0",_),_) -> pth_0
      | Comb(Const("ring_1",_),_) -> pth_1
      | Comb(Comb(Const("ring_of_num",_),_),n) -> SPEC n pth_num
      | Comb(Comb(Const("ring_neg",_),_),s) ->
          MATCH_MP pth_neg (mterm s)
      | Comb(Comb(Const("ring_inv",_),_),s) ->
          MATCH_MP pth_inv (mterm s)
      | Comb(Comb(Comb(Const("ring_pow",_),_),s),n) ->
          MATCH_MP (SPEC n pth_pow) (mterm s)
      | Comb(Comb(Comb(Const("ring_add",_),_),s),t) ->
          MATCH_MP pth_add (CONJ (mterm s) (mterm t))
      | Comb(Comb(Comb(Const("ring_sub",_),_),s),t) ->
          MATCH_MP pth_sub (CONJ (mterm s) (mterm t))
      | Comb(Comb(Comb(Const("ring_mul",_),_),s),t) ->
          MATCH_MP pth_mul (CONJ (mterm s) (mterm t))
      | Comb(Comb(Comb(Const("ring_div",_),_),s),t) ->
          MATCH_MP pth_div (CONJ (mterm s) (mterm t))
      | _ -> UNDISCH(SPEC tm pth_asm) in
    fun tm -> CONJUNCT2(mterm tm);;

let FIELD_HOMOMORPHISM_IMAGE_CONV fth hth =
  let hfn = rand(concl hth) in
  fun tm ->
    match tm with
      Comb(f,t) when f = hfn ->
        let th = FIELD_HOMOMORPHISM_IMAGE_RULE fth hth t in
        if rand(concl th) = tm then failwith "no change" else th
    | _ -> failwith "FIELD_HOMOMORPHISM_IMAGE_CONV";;

let ec_map = define
 `(ec_map (h:A->B) NONE = NONE) /\
  (ec_map h (SOME(x,y)) = SOME(h x,h y))`;;

let EC_CURVE_MAP = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 p.
        ring_homomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ec_curve(k,a1,a2,a3,a4,a6) p
        ==> ec_curve(k',h a1,h a2,h a3,h a4,h a6) (ec_map h p)`,
  REPLICATE_TAC 8 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_curve; ec_map] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `h:A->B` o check (is_eq o concl)) THEN
  FIRST_ASSUM((fun th ->
    REWRITE_TAC[RING_HOMOMORPHISM_IMAGE_RULE th
     `ring_add k (ring_pow k y 2)
        (ring_add k (ring_mul k a1 (ring_mul k x y)) (ring_mul k a3 (y:A)))`;
                RING_HOMOMORPHISM_IMAGE_RULE th
     `ring_add k (ring_pow k x 3)
        (ring_add k (ring_mul k a2 (ring_pow k x 2))
                    (ring_add k (ring_mul k a4 x) (a6:A)))`]) o
    check (can (term_match [] `ring_homomorphism(k,k') (h:A->B)`) o
           concl)) THEN
  ASM_REWRITE_TAC[]);;

let EC_NEG_MAP = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 p.
        ring_homomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a3 IN ring_carrier k /\
        ec_curve(k,a1,a2,a3,a4,a6) p
        ==> ec_map h (ec_neg(k,a1,a2,a3,a4,a6) p) =
            ec_neg(k',h a1,h a2,h a3,h a4,h a6) (ec_map h p)`,
  REPLICATE_TAC 8 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_curve; ec_map;
              ec_neg] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[RING_HOMOMORPHISM_IMAGE_RULE th
     `ring_neg k (ring_add k y (ring_add k (ring_mul k a1 x) (a3:A)))`]) o
    check (can (term_match [] `ring_homomorphism(k,k') (h:A->B)`) o concl)));;

let EC_ADD_MAP = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 p q.
        field k /\ ring_monomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ec_curve(k,a1,a2,a3,a4,a6) p /\ ec_curve(k,a1,a2,a3,a4,a6) q
        ==> ec_map h (ec_add(k,a1,a2,a3,a4,a6) p q) =
            ec_add(k',h a1,h a2,h a3,h a4,h a6) (ec_map h p) (ec_map h q)`,
  REPLICATE_TAC 8 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_curve; ec_map;
              ec_add] THEN
  MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  MP_TAC(RING_MONOMORPHIC_IMAGE_RULE
    (ASSUME `ring_monomorphism(k,k') (h:A->B)`)
   `x1 = x2 /\
    ring_add k y1 (ring_add k y2 (ring_add k (ring_mul k a1 x2) (a3:A))) =
    ring_0 k`) THEN
  MP_TAC(RING_MONOMORPHIC_IMAGE_RULE
    (ASSUME `ring_monomorphism(k,k') (h:A->B)`)
   `x1:A = x2`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ec_map] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ec_map; option_INJ; PAIR_EQ] THEN
  ASM_CASES_TAC `x1:A = x2` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV
    (ASSUME `field(k:A ring)`)
    (ASSUME `ring_homomorphism(k,k') (h:A->B)`))) THEN
  REWRITE_TAC[]);;

let EC_DISC_MAP = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6.
        ring_homomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ec_disc(k',h a1,h a2,h a3,h a4,h a6) =
            h(ec_disc(k,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

let EC_DISC_MONOMORPHISM = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6.
        ring_monomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> (ec_disc(k',h a1,h a2,h a3,h a4,h a6) = ring_0 k' <=>
             ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  ASM_SIMP_TAC[EC_DISC_MAP] THEN MATCH_MP_TAC RING_MONOMORPHISM_EQ_0 THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC);;

let EC_MAP_GROUP_HOMOMORPHISM = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6.
        field k /\ field k' /\ ring_monomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> group_homomorphism(ec_group(k,a1,a2,a3,a4,a6),
                               ec_group(k',h a1,h a2,h a3,h a4,h a6))
                              (ec_map h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier k' /\ h a2 IN ring_carrier k' /\
    h a3 IN ring_carrier k' /\ h a4 IN ring_carrier k' /\
    h a6 IN ring_carrier k'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(k',(h:A->B) a1,h a2,h a3,h a4,h a6) = ring_0 k')`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_DISC_MONOMORPHISM]; ALL_TAC] THEN
  ASM_SIMP_TAC[group_homomorphism; EC_GROUP_NONSINGULAR; ec_nonsingular] THEN
  ASM_SIMP_TAC[EC_GROUP] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ec_map] THEN
  REWRITE_TAC[IN] THEN
  ASM_SIMP_TAC[EC_NEG_MAP; EC_ADD_MAP] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_CURVE_MAP THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Changes of variables. ec_cov E (u,r,s,t) is the transformed curve and     *)
(* ec_cov_point f (u,r,s,t) the map on points, with inverse                  *)
(* ec_uncov_point f (u,r,s,t). The identities are proved by ring             *)
(* arithmetic with an inverse of u, so hold in every characteristic.         *)
(* ------------------------------------------------------------------------- *)

let ec_cov = define
 `ec_cov (f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (u:A,r:A,s:A,t:A) =
        f,
        ring_div f (ring_add f a1 (ring_mul f (ring_of_num f 2) s)) u,
        ring_div f
         (ring_sub f
           (ring_add f (ring_sub f a2 (ring_mul f s a1))
                       (ring_mul f (ring_of_num f 3) r))
           (ring_pow f s 2))
         (ring_pow f u 2),
        ring_div f
         (ring_add f (ring_add f a3 (ring_mul f r a1))
                     (ring_mul f (ring_of_num f 2) t))
         (ring_pow f u 3),
        ring_div f
         (ring_sub f
           (ring_add f
             (ring_sub f
               (ring_add f (ring_sub f a4 (ring_mul f s a3))
                           (ring_mul f (ring_of_num f 2) (ring_mul f r a2)))
               (ring_mul f (ring_add f t (ring_mul f r s)) a1))
             (ring_mul f (ring_of_num f 3) (ring_pow f r 2)))
           (ring_mul f (ring_of_num f 2) (ring_mul f s t)))
         (ring_pow f u 4),
        ring_div f
         (ring_sub f
           (ring_sub f
             (ring_sub f
               (ring_add f
                 (ring_add f (ring_add f a6 (ring_mul f r a4))
                             (ring_mul f (ring_pow f r 2) a2))
                 (ring_pow f r 3))
               (ring_mul f t a3))
             (ring_pow f t 2))
           (ring_mul f r (ring_mul f t a1)))
         (ring_pow f u 6)`;;

let ec_cov_point = define
 `(ec_cov_point (f:A ring) (u:A,r:A,s:A,t:A) NONE = NONE) /\
  (ec_cov_point f (u,r,s,t) (SOME(x,y)) =
        SOME(ring_div f (ring_sub f x r) (ring_pow f u 2),
             ring_div f
              (ring_sub f (ring_sub f y (ring_mul f s (ring_sub f x r))) t)
                        (ring_pow f u 3)))`;;

let ec_uncov_point = define
 `(ec_uncov_point (f:A ring) (u:A,r:A,s:A,t:A) NONE = NONE) /\
  (ec_uncov_point f (u,r,s,t) (SOME(x,y)) =
        SOME(ring_add f (ring_mul f (ring_pow f u 2) x) r,
             ring_add f
              (ring_add f (ring_mul f (ring_pow f u 3) y)
                          (ring_mul f s (ring_mul f (ring_pow f u 2) x)))
              t))`;;

let FIELD_EQ_SCALE_LEMMA = prove
 (`!f p q r s c:A.
        field f /\
        p IN ring_carrier f /\ q IN ring_carrier f /\
        r IN ring_carrier f /\ s IN ring_carrier f /\
        c IN ring_carrier f /\ ~(c = ring_0 f) /\
        ring_sub f p q = ring_mul f c (ring_sub f r s)
        ==> (p = q <=> r = s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `p:A`; `q:A`] RING_SUB_EQ_0) THEN
  MP_TAC(ISPECL [`f:A ring`; `r:A`; `s:A`] RING_SUB_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_SUB]);;

let COV_RING_TAC : tactic =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_var(rhs(concl th))
    then SUBST1_TAC(SYM th) else NO_TAC)) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  REWRITE_TAC[ring_div] THEN ASM_SIMP_TAC[RING_INV_POW] THEN
  SUBGOAL_THEN `ring_mul f u (ring_inv f u) = ring_1 (f:A ring)` MP_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv f u IN ring_carrier (f:A ring)` MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv f u:A`,`v:A`) THEN GEN_TAC THEN REPEAT DISCH_TAC THEN
  RING_TAC;;

let EC_COV_CURVE = prove
 (`!f a1 a2 a3 a4 a6 u r s t p:(A#A)option.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_curve(ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t))
                    (ec_cov_point f (u,r,s,t) p)`,
  REPLICATE_TAC 10 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov; ec_cov_point;
              ec_curve] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
  UNDISCH_TAC
   `ring_add f (ring_pow f y 2)
      (ring_add f (ring_mul f a1 (ring_mul f x y)) (ring_mul f a3 y)) =
    ring_add f (ring_pow f x 3)
      (ring_add f (ring_mul f a2 (ring_pow f x 2))
                  (ring_add f (ring_mul f a4 x) (a6:A)))` THEN
  MATCH_MP_TAC(TAUT `(q <=> p) ==> p ==> q`) THEN
  MATCH_MP_TAC FIELD_EQ_SCALE_LEMMA THEN
  MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_inv f (ring_pow f u 6):A`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THENL
   [ASM_SIMP_TAC[FIELD_INV_EQ_0; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    FIELD_TAC]);;

let EC_ADD_BY_SLOPE = prove
 (`!f a1 a2 a3 a4 a6 x1 y1 x2 y2 l:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        ~(x1 = x2 /\
          ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f a1 x2) a3)) =
          ring_0 f) /\
        l IN ring_carrier f /\
        (if x1 = x2
         then ring_mul f l
               (ring_add f (ring_mul f (ring_of_num f 2) y1)
                           (ring_add f (ring_mul f a1 x1) a3)) =
              ring_sub f
               (ring_add f
                 (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_add f
                   (ring_mul f (ring_of_num f 2) (ring_mul f a2 x1))
                   a4))
               (ring_mul f a1 y1)
         else ring_mul f l (ring_sub f x2 x1) = ring_sub f y2 y1)
        ==> ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
            SOME(ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                            (ring_add f a2 (ring_add f x1 x2)),
                 ring_sub f
                  (ring_neg f
                    (ring_add f
                      (ring_mul f (ring_add f l a1)
                        (ring_sub f
                          (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                          (ring_add f a2 (ring_add f x1 x2))))
                      (ring_sub f y1 (ring_mul f l x1))))
                  a3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`] EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l0:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(l:A) = l0` (fun th -> REWRITE_TAC[th]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN SPLIT_ASSUM_TAC THEN
  ASM_CASES_TAC `x1:A = x2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[]);
    POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                        ASSUME_TAC th)] THEN
  MATCH_MP_TAC(ISPEC `f:A ring` INTEGRAL_DOMAIN_MUL_RCANCEL) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC o
      check (is_conj o concl)) THEN
    EXISTS_TAC
     `ring_add f (ring_mul f (ring_of_num f 2) y1)
                 (ring_add f (ring_mul f a1 x2) (a3:A))` THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    UNDISCH_TAC
     `~(ring_add f y1 (ring_add f y1 (ring_add f (ring_mul f a1 x2) a3)) =
        ring_0 (f:A ring))` THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> ~p ==> ~q`) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN RING_TAC;
    EXISTS_TAC `ring_sub f x2 (x1:A)` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN ASM_MESON_TAC[]]);;

let EC_COV_NEG = prove
 (`!f a1 a2 a3 a4 a6 u r s t p:(A#A)option.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_cov_point f (u,r,s,t) (ec_neg(f,a1,a2,a3,a4,a6) p) =
            ec_neg(ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t))
                  (ec_cov_point f (u,r,s,t) p)`,
  REPLICATE_TAC 10 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov; ec_cov_point;
              ec_neg; ec_curve] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN REPEAT STRIP_TAC THEN
  COV_RING_TAC);;

let EC_COV_ADD = prove
 (`!f a1 a2 a3 a4 a6 u r s t p q:(A#A)option.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q
        ==> ec_cov_point f (u,r,s,t) (ec_add(f,a1,a2,a3,a4,a6) p q) =
            ec_add(ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t))
                  (ec_cov_point f (u,r,s,t) p) (ec_cov_point f (u,r,s,t) q)`,
  REPLICATE_TAC 10 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point] THEN
  REWRITE_TAC[ec_cov; CONJUNCT1 ec_add; CONJUNCT1(CONJUNCT2 ec_add);
              ec_cov_point] THEN
  REWRITE_TAC[GSYM ec_cov] THEN
  MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `SOME(x1:A,y1:A)`]
    EC_COV_CURVE) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `SOME(x2:A,y2:A)`]
    EC_COV_CURVE) THEN
  ASM_REWRITE_TAC[ec_cov; ec_cov_point] THEN
  REPEAT DISCH_TAC THEN
  let tm = rhs(concl(SPEC_ALL ec_cov)) in
  let cs = tl(striplist dest_pair tm) in
  MAP_EVERY (fun (n,t) -> ABBREV_TAC(mk_eq(mk_var(n,`:A`),t)))
            (zip ["e1";"e2";"e3";"e4";"e6"] cs) THEN
  ABBREV_TAC `X1 = ring_div f (ring_sub f x1 r) (ring_pow f u 2):A` THEN
  ABBREV_TAC `X2 = ring_div f (ring_sub f x2 r) (ring_pow f u 2):A` THEN
  ABBREV_TAC
   `Y1 = ring_div f
          (ring_sub f (ring_sub f y1 (ring_mul f s (ring_sub f x1 r))) t)
          (ring_pow f u 3):A` THEN
  ABBREV_TAC
   `Y2 = ring_div f
          (ring_sub f (ring_sub f y2 (ring_mul f s (ring_sub f x2 r))) t)
          (ring_pow f u 3):A` THEN
  SUBGOAL_THEN
   `(x1:A) IN ring_carrier f /\ (y1:A) IN ring_carrier f /\
    (x2:A) IN ring_carrier f /\ (y2:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(e1:A) IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f /\
    e4 IN ring_carrier f /\ e6 IN ring_carrier f /\
    (X1:A) IN ring_carrier f /\ X2 IN ring_carrier f /\
    (Y1:A) IN ring_carrier f /\ Y2 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["e1"; "e2"; "e3"; "e4"; "e6";
                           "X1"; "X2"; "Y1"; "Y2"] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(X1:A) = X2 <=> (x1:A) = x2` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["X1"; "X2"] THEN
    MATCH_MP_TAC FIELD_EQ_SCALE_LEMMA THEN
    MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_inv f (ring_pow f u 2):A`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THENL
     [ASM_SIMP_TAC[FIELD_INV_EQ_0; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      COV_RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((X1:A) = X2 /\
     ring_add f Y1 (ring_add f Y2 (ring_add f (ring_mul f e1 X2) e3)) =
     ring_0 f) <=>
    ((x1:A) = x2 /\
     ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f a1 x2) a3)) =
     ring_0 f)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `x1:A = x2` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_EQ_SCALE_LEMMA THEN
    MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_inv f (ring_pow f u 3):A`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THENL
     [ASM_SIMP_TAC[FIELD_INV_EQ_0; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      FIRST_X_ASSUM(SUBST_ALL_TAC o
        check (fun th -> concl th = `x1:A = x2`)) THEN
      COV_RING_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `x1 = x2 /\
    ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f a1 x2) a3)) =
    ring_0 (f:A ring)` THENL
   [SUBGOAL_THEN
     `ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2:A,y2)) = NONE /\
      ec_add(f,e1,e2,e3,e4,e6) (SOME(X1,Y1)) (SOME(X2:A,Y2)) = NONE`
     (fun th -> REWRITE_TAC[th; ec_cov_point]) THEN
    ASM_REWRITE_TAC[EC_ADD_EQ_NONE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`] EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  REWRITE_TAC[ec_cov_point] THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`f:A ring`; `e1:A`; `e2:A`; `e3:A`; `e4:A`; `e6:A`;
                 `X1:A`; `Y1:A`; `X2:A`; `Y2:A`;
                 `ring_div f (ring_sub f l s) u:A`] EC_ADD_BY_SLOPE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `x1:A = x2` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
    ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o
        check (fun th -> concl th = `x1:A = x2`)) THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC) THEN COV_RING_TAC;
      COV_RING_TAC];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    CONJ_TAC THEN COV_RING_TAC]);;

let EC_COV_UNCOV = prove
 (`!f u r s t x y:A.
        field f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f) /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> ec_cov_point f (u,r,s,t) (ec_uncov_point f (u,r,s,t) (SOME(x,y))) =
            SOME(x,y) /\
            ec_uncov_point f (u,r,s,t) (ec_cov_point f (u,r,s,t) (SOME(x,y))) =
            SOME(x,y)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_cov_point; ec_uncov_point; option_INJ; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN COV_RING_TAC);;

let EC_COV_CURVE_EQ = prove
 (`!f a1 a2 a3 a4 a6 u r s t x y:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f) /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> (ec_curve(ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t))
                     (ec_cov_point f (u,r,s,t) (SOME(x,y))) <=>
             ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_cov; ec_cov_point; ec_curve] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_div f (ring_sub f x r) (ring_pow f u 2) IN ring_carrier f /\
    ring_div f (ring_sub f (ring_sub f y (ring_mul f s (ring_sub f x r))) t)
               (ring_pow f u 3) IN ring_carrier (f:A ring)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MATCH_MP_TAC FIELD_EQ_SCALE_LEMMA THEN
  MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_inv f (ring_pow f u 6):A`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THENL
   [ASM_SIMP_TAC[FIELD_INV_EQ_0; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    COV_RING_TAC]);;

let EC_COV_POINTS_EQ = prove
 (`!f a1 a2 a3 a4 a6 u r s t x y:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f) /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> (ec_points(ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t))
                      (ec_cov_point f (u,r,s,t) (SOME(x,y))) <=>
             ec_points(f,a1,a2,a3,a4,a6) (SOME(x,y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_COV_CURVE_EQ) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ec_cov; ec_cov_point; ec_points] THEN
  REWRITE_TAC[GSYM ec_cov_point; GSYM ec_cov] THEN
  DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(TAUT `(a' <=> a) /\ (a ==> (b' <=> b))
                     ==> (a' /\ b' <=> a /\ b)`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_EQ_SCALE_LEMMA THEN
    MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_inv f (ring_pow f u 3):A`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THENL
     [ASM_SIMP_TAC[FIELD_INV_EQ_0; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      COV_RING_TAC];
    DISCH_THEN(fun th ->
      MATCH_MP_TAC FIELD_EQ_SCALE_LEMMA THEN
      MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_inv f (ring_pow f u 4):A`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THENL
       [ASM_SIMP_TAC[FIELD_INV_EQ_0; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                     FIELD_IMP_INTEGRAL_DOMAIN];
        MP_TAC th THEN COV_RING_TAC])]);;

let EC_COV_GROUP_ISOMORPHISM = prove
 (`!f a1 a2 a3 a4 a6 u r s t:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f)
        ==> group_isomorphism (ec_group(f,a1,a2,a3,a4,a6),
                               ec_group(ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t)))
                              (ec_cov_point f (u,r,s,t))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_POINTS_EQ) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_NEG) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_ADD) THEN
  MP_TAC(ISPECL [`f:A ring`; `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_UNCOV) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_cov] THEN
  (let tm = rhs(concl(SPEC_ALL ec_cov)) in
   let cs = tl(striplist dest_pair tm) in
   MAP_EVERY (fun (n,t) -> ABBREV_TAC(mk_eq(mk_var(n,`:A`),t)))
             (zip ["e1";"e2";"e3";"e4";"e6"] cs)) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(e1:A) IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f /\
    e4 IN ring_carrier f /\ e6 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["e1"; "e2"; "e3"; "e4"; "e6"] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_ISOMORPHISM; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE; EXTENSION; IN_IMAGE] THEN
  ASM_SIMP_TAC[EC_GROUP] THEN REWRITE_TAC[IN] THEN
  SUBGOAL_THEN
   `!x:(A#A)option.
        ec_points(f,a1,a2,a3,a4,a6) x
        ==> ec_points(f,e1,e2,e3,e4,e6) (ec_cov_point f (u,r,s,t) x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
    REWRITE_TAC[CONJUNCT1 ec_cov_point; CONJUNCT1 ec_points] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ec_points; ec_curve]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[CONJUNCT1 ec_cov_point] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[EC_POINTS_IMP_CURVE];
    ASM_MESON_TAC[EC_POINTS_IMP_CURVE];
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
     [REWRITE_TAC[CONJUNCT1 ec_points] THEN
      EXISTS_TAC `NONE:(A#A)option` THEN REWRITE_TAC[ec_cov_point; ec_points];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `p:(A#A)option`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ec_points; ec_curve]; ALL_TAC] THEN
    EXISTS_TAC `ec_uncov_point f (u,r,s,t) (SOME(x:A,y))` THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ec_cov_point f (u,r,s,t) (ec_uncov_point f (u,r,s,t) (SOME(x:A,y))) =
      SOME(x,y)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT2 ec_uncov_point] THEN
    W(fun (asl,w) ->
      let x0,y0 = dest_pair(rand(rand(rand w))) in
      FIRST_ASSUM(MP_TAC o SPECL [x0; y0] o
        check (fun th -> can (term_match []
          `!x y:A. x IN ring_carrier f /\ y IN ring_carrier f
                   ==> (ec_points (f,e1,e2,e3,e4,e6)
                         (ec_cov_point f (u,r,s,t) (SOME (x,y))) <=>
                        ec_points (f,a1,a2,a3,a4,a6) (SOME (x,y)))`)
          (concl th)))) THEN
    ANTS_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
    REWRITE_TAC[ec_cov_point; option_DISTINCT] THEN
    REWRITE_TAC[GSYM ec_cov_point] THEN
    MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(x1:A) IN ring_carrier f /\ (y1:A) IN ring_carrier f /\
      (x2:A) IN ring_carrier f /\ (y2:A) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ec_points; ec_curve]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM
     `ec_uncov_point f (u,r,s,t):(A#A)option->(A#A)option` o
     check (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
                      is_comb(rator(lhs(concl th))))) THEN
    ASM_SIMP_TAC[]]);;

let EC_COV_ISOMORPHIC_GROUP = prove
 (`!f a1 a2 a3 a4 a6 u r s t:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f)
        ==> ec_group(f,a1,a2,a3,a4,a6) isomorphic_group
            ec_group(ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[isomorphic_group] THEN
  EXISTS_TAC `ec_cov_point f (u,r,s,t):(A#A)option->(A#A)option` THEN
  ASM_SIMP_TAC[EC_COV_GROUP_ISOMORPHISM]);;

let EC_COV_INVARIANTS = prove
 (`!f a1 a2 a3 a4 a6 u r s t:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f)
        ==> ec_c4(ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t)) =
            ring_div f (ec_c4(f,a1,a2,a3,a4,a6)) (ring_pow f u 4) /\
            ec_c6(ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t)) =
            ring_div f (ec_c6(f,a1,a2,a3,a4,a6)) (ring_pow f u 6) /\
            ec_disc(ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t)) =
            ring_div f (ec_disc(f,a1,a2,a3,a4,a6)) (ring_pow f u 12)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_cov] THEN
  REWRITE_TAC[ec_c4; ec_c6; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  REPEAT CONJ_TAC THEN COV_RING_TAC);;

let EC_COV_JINV = prove
 (`!f a1 a2 a3 a4 a6 u r s t:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f) /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_jinv(ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t)) =
            ec_jinv(f,a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_COV_INVARIANTS) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ec_cov] THEN REWRITE_TAC[GSYM ec_cov] THEN
  REWRITE_TAC[ec_jinv; ec_cov] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ec_c4(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ec_disc(f,a1,a2,a3,a4,a6) IN ring_carrier (f:A ring)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  FIELD_TAC);;

let EC_COV_SCALE = prove
 (`!f a1 a2 a3 a4 a6 u:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ ~(u = ring_0 f)
        ==> ec_cov(f,a1,a2,a3,a4,a6) (u,ring_0 f,ring_0 f,ring_0 f) =
            (f,ring_div f a1 u,ring_div f a2 (ring_pow f u 2),
             ring_div f a3 (ring_pow f u 3),ring_div f a4 (ring_pow f u 4),
             ring_div f a6 (ring_pow f u 6))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_cov; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN COV_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Moving a 2-torsion point to the origin and completing the square: the     *)
(* curve becomes y^2 = x^3 + a x^2 + b x (when 2 is invertible).             *)
(* ------------------------------------------------------------------------- *)

let EC_COV_TWO_TORSION = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_neg(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) = SOME(x0,y0)
        ==> ?a b. a IN ring_carrier f /\ b IN ring_carrier f /\
                  ec_cov(f,a1,a2,a3,a4,a6)
                   (ring_1 f,x0,ring_neg f (ring_div f a1 (ring_of_num f 2)),
                    y0) =
                  (f,ring_0 f,a,ring_0 f,b,ring_0 f) /\
                  ec_cov_point f
                   (ring_1 f,x0,ring_neg f (ring_div f a1 (ring_of_num f 2)),
                    y0)
                   (SOME(x0,y0)) =
                  SOME(ring_0 f,ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (let tm = rhs(concl(SPEC_ALL ec_cov)) in
   let tm' = vsubst [`ring_1 f:A`,`u:A`; `x0:A`,`r:A`;
                     `ring_neg f (ring_div f a1 (ring_of_num f 2)):A`,`s:A`;
                     `y0:A`,`t:A`] tm in
   let cs = striplist dest_pair tm' in
   MAP_EVERY EXISTS_TAC [el 2 cs; el 4 cs]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_curve; ec_neg; option_INJ; PAIR_EQ]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  REWRITE_TAC[ec_cov; ec_cov_point; PAIR_EQ; option_INJ] THEN
  SUBGOAL_THEN
   `ring_mul f (ring_of_num f 2) (ring_inv f (ring_of_num f 2)) =
    ring_1 (f:A ring) /\
    ring_inv f (ring_of_num f 2) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_RINV; RING_OF_NUM; RING_INV]; ALL_TAC] THEN
  REWRITE_TAC[RING_POW_ONE; ring_div; RING_INV_1] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  UNDISCH_TAC `ring_inv f (ring_of_num f 2) IN ring_carrier (f:A ring)` THEN
  SPEC_TAC(`ring_inv f (ring_of_num f 2):A`,`h:A`) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecmorph_iface;;
type_invention_error := ellport_ecmorph_tie;;
