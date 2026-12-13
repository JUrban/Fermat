(* ========================================================================= *)
(* The 2-isogeny phi : C -> Cbar between                                     *)
(*                                                                           *)
(*   C : y^2 = x^3 + a x^2 + b x,   Cbar : y^2 = x^3 - 2 a x^2 + (a^2-4 b) x *)
(*                                                                           *)
(* over a field of characteristic not 2, and its dual psi : Cbar -> C. Both *)
(* are group homomorphisms, psi o phi = 2, and a point is in the image of   *)
(* phi (resp. psi) iff alpha of it is a square, where alpha(O) = 1,         *)
(* alpha(0,0) = b and alpha(x,y) = x; alpha is multiplicative modulo        *)
(* squares (Silverman and Tate, III.4-5).                                   *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecmorph.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecisog_iface = !the_interface;;
let ellport_ecisog_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* phi : C -> Cbar, (x,y) |-> (y^2/x^2, y (x^2 - b)/x^2), with the kernel    *)
(* {O, (0,0)} sent to O; psi : Cbar -> C is the same construction applied   *)
(* to Cbar followed by the isomorphism (x,y) |-> (x/4, y/8) back to C.       *)
(* ------------------------------------------------------------------------- *)

let ec_isog2 = define
 `(ec_isog2 (f:A ring) (a:A,b:A) NONE = NONE) /\
  (ec_isog2 f (a,b) (SOME(x,y)) =
        if x = ring_0 f then NONE
        else SOME(ring_div f (ring_pow f y 2) (ring_pow f x 2),
                  ring_div f (ring_mul f y (ring_sub f (ring_pow f x 2) b))
                             (ring_pow f x 2)))`;;

let ec_isog2_dual = new_definition
 `ec_isog2_dual (f:A ring) (a:A,b:A) =
        ec_cov_point f (ring_of_num f 2,ring_0 f,ring_0 f,ring_0 f) o
        ec_isog2 f (ring_neg f (ring_mul f (ring_of_num f 2) a),
                    ring_sub f (ring_pow f a 2)
                               (ring_mul f (ring_of_num f 4) b))`;;

(* ------------------------------------------------------------------------- *)
(* alpha(O) = 1, alpha((0,0)) = b and alpha((x,y)) = x otherwise; modulo    *)
(* squares this is a homomorphism with kernel the image of psi.             *)
(* ------------------------------------------------------------------------- *)

let ec_isog2_alpha = define
 `(ec_isog2_alpha (f:A ring) (a:A,b:A) NONE = ring_1 f) /\
  (ec_isog2_alpha f (a,b) (SOME(x,y:A)) = if x = ring_0 f then b else x)`;;

(* ------------------------------------------------------------------------- *)
(* Field facts and tactics. NONZERO_TAC proves that products and powers      *)
(* of nonzero elements are nonzero. INV_RING_TAC pushes inverses down to     *)
(* atoms, replaces each ring_inv f t by a new variable v with t * v = 1      *)
(* and calls RING_TAC, so works in every characteristic. KEEP_EQS_TAC        *)
(* removes the equations that RING_TAC should not use.                       *)
(* ------------------------------------------------------------------------- *)

let FIELD_INV_CARRIER_MUL = prove
 (`!f t:A. field f /\ t IN ring_carrier f /\ ~(t = ring_0 f)
           ==> ring_inv f t IN ring_carrier f /\
               ring_mul f t (ring_inv f t) = ring_1 f`,
  SIMP_TAC[RING_INV; FIELD_MUL_RINV]);;

let FIELD_INV_INV = prove
 (`!f x:A. field f /\ x IN ring_carrier f ==> ring_inv f (ring_inv f x) = x`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `x:A = ring_0 f` THEN
  ASM_SIMP_TAC[RING_INV_0; RING_INV_INV; FIELD_UNIT]);;

let FIELD_MUL_NONZERO = prove
 (`!f x y:A. field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
             ~(x = ring_0 f) /\ ~(y = ring_0 f)
             ==> ~(ring_mul f x y = ring_0 f)`,
  SIMP_TAC[FIELD_MUL_EQ_0]);;

let FIELD_POW_NONZERO = prove
 (`!f x:A n. field f /\ x IN ring_carrier f /\ ~(x = ring_0 f)
             ==> ~(ring_pow f x n = ring_0 f)`,
  SIMP_TAC[FIELD_POW_EQ_0]);;

let FIELD_MUL_LCANCEL_0 = prove
 (`!f c q:A.
        field f /\ c IN ring_carrier f /\ q IN ring_carrier f /\
        ~(c = ring_0 f) /\ ring_mul f c q = ring_0 f
        ==> q = ring_0 f`,
  MESON_TAC[FIELD_MUL_EQ_0]);;

let FIELD_QUOTIENT_EXISTS = prove
 (`!f x y:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        ~(x = ring_0 f)
        ==> ?l. l IN ring_carrier f /\ ring_mul f l x = y`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `ring_div f y x:A` THEN
  ASM_SIMP_TAC[RING_DIV; FIELD_DIV_RMUL]);;

let rec NONZERO_TAC g =
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (MATCH_MP_TAC FIELD_MUL_NONZERO THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN (RING_CARRIER_TAC ORELSE NONZERO_TAC)) ORELSE
   (MATCH_MP_TAC FIELD_POW_NONZERO THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN (RING_CARRIER_TAC ORELSE NONZERO_TAC))) g;;

let INV_RING_TAC : tactic =
  let is_inv = can (term_match [] `ring_inv (f:A ring) x`)
  and is_invpow = can (term_match [] `ring_inv (f:A ring) (ring_pow f x n)`)
  and is_invmul = can (term_match [] `ring_inv (f:A ring) (ring_mul f x y)`)
  and is_invinv = can (term_match [] `ring_inv (f:A ring) (ring_inv f x)`)
  and ctm = `(x:A) IN ring_carrier (f:A ring)` in
  let carrier f x = subst [f,`f:A ring`; x,`x:A`] ctm in
  let pull_tac : tactic = fun (asl,w as g) ->
    let tac =
      try let tm = find_term is_invpow w in
          let f = rand(rator tm) and x = lhand(rand tm) in
          SUBGOAL_THEN (carrier f x)
            (fun th -> REWRITE_TAC[MATCH_MP RING_INV_POW th]) THENL
           [RING_CARRIER_TAC; ALL_TAC]
      with Failure _ -> try
          let tm = find_term is_invmul w in
          let f = rand(rator tm) and x = lhand(rand tm)
          and y = rand(rand tm) in
          SUBGOAL_THEN (mk_conj(carrier f x,carrier f y))
            (fun th -> REWRITE_TAC[MATCH_MP RING_INV_MUL th]) THENL
           [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC]
      with Failure _ ->
          let tm = find_term is_invinv w in
          let f = rand(rator tm) and x = rand(rand tm) in
          SUBGOAL_THEN (carrier f x)
            (fun th -> FIRST_ASSUM(fun fth ->
               REWRITE_TAC[MATCH_MP FIELD_INV_INV (CONJ fth th)])) THENL
           [RING_CARRIER_TAC; ALL_TAC] in
    tac g in
  REWRITE_TAC[ring_div] THEN REPEAT pull_tac THEN
  REPEAT(W(fun (asl,w) ->
    let tms = sort free_in (find_terms is_inv w) in
    if tms = [] then NO_TAC else
    let tm = hd tms in
    let v = variant (frees w @ freesl(map (concl o snd) asl))
                    (mk_var("v",type_of tm)) in
    MP_TAC(ISPECL [rand(rator tm); rand tm] FIELD_INV_CARRIER_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; ALL_TAC] THEN
    SPEC_TAC(tm,v) THEN GEN_TAC THEN STRIP_TAC)) THEN
  RING_TAC;;

let KEEP_EQS_TAC (tms:term list) : tactic =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && not(mem (concl th) tms))));;

let FIELD_SQUARE_SCALE = prove
 (`!f c t:A.
        field f /\ c IN ring_carrier f /\ t IN ring_carrier f /\
        ~(c = ring_0 f)
        ==> ((?w. w IN ring_carrier f /\
                  ring_mul f (ring_pow f c 2) t = ring_pow f w 2) <=>
             (?w. w IN ring_carrier f /\ t = ring_pow f w 2))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN STRIP_TAC THENL
   [EXISTS_TAC `ring_div f w c:A` THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; INV_RING_TAC];
    EXISTS_TAC `ring_mul f c w:A` THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ASM_REWRITE_TAC[] THEN RING_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Curves with a1 = a3 = 0: nonsingularity of C and Cbar, the points with    *)
(* x = 0, and the sum of two points on a line y = l x + n when the third     *)
(* intersection (counted with multiplicity) has a given x-coordinate.        *)
(* ------------------------------------------------------------------------- *)

let EC_ISOG2_NONSINGULAR = prove
 (`!f (a:A) b.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        ~(ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b) =
          ring_0 f)
        ==> ec_nonsingular(f,ring_0 f,a,ring_0 f,b,ring_0 f) /\
            ec_nonsingular
             (f,ring_0 f,ring_neg f (ring_mul f (ring_of_num f 2) a),ring_0 f,
              ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b),
              ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_nonsingular] THEN
  ONCE_REWRITE_TAC[ec_disc] THEN REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8] THEN
  CONJ_TAC THEN MATCH_MP_TAC(MESON[]
   `!z:A. ~(z = ring_0 f) /\ x = z ==> ~(x = ring_0 f)`) THENL
   [EXISTS_TAC
     `ring_mul f (ring_pow f (ring_of_num f 2) 4)
       (ring_mul f (ring_pow f b 2)
         (ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b))):A`;
    EXISTS_TAC
     `ring_mul f (ring_pow f (ring_of_num f 2) 8)
       (ring_mul f (ring_pow f (ring_sub f (ring_pow f a 2)
                               (ring_mul f (ring_of_num f 4) b)) 2) b):A`] THEN
  (CONJ_TAC THENL [NONZERO_TAC; RING_TAC]));;

let EC_CURVE_X0 = prove
 (`!f (a:A) b y.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ec_curve (f,ring_0 f,a,ring_0 f,b,ring_0 f) (SOME(ring_0 f,y))
        ==> y = ring_0 f`,
  REWRITE_TAC[ec_curve] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `y:A`; `2`] FIELD_POW_EQ_0) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  RING_TAC);;

let EC_ADD_COLLINEAR = prove
 (`!f a2 a4 a6 x1 y1 x2 y2 x3 y3 l n:A.
        field f /\
        a2 IN ring_carrier f /\ a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_nonsingular(f,ring_0 f,a2,ring_0 f,a4,a6) /\
        ec_curve(f,ring_0 f,a2,ring_0 f,a4,a6) (SOME(x1,y1)) /\
        ec_curve(f,ring_0 f,a2,ring_0 f,a4,a6) (SOME(x2,y2)) /\
        x3 IN ring_carrier f /\ l IN ring_carrier f /\ n IN ring_carrier f /\
        y1 = ring_add f (ring_mul f l x1) n /\
        y2 = ring_add f (ring_mul f l x2) n /\
        ring_add f (ring_add f x1 x2) x3 = ring_sub f (ring_pow f l 2) a2 /\
        ring_add f (ring_add f (ring_mul f x1 x2) (ring_mul f x1 x3))
                   (ring_mul f x2 x3) =
        ring_sub f a4 (ring_mul f (ring_of_num f 2) (ring_mul f l n)) /\
        y3 = ring_neg f (ring_add f (ring_mul f l x3) n)
        ==> ec_add(f,ring_0 f,a2,ring_0 f,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
            SOME(x3,y3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `ring_0 f:A`; `a4:A`;
                 `a6:A`; `SOME(x1:A,y1:A)`] EC_POINTS_NONSINGULAR) THEN
  ASM_REWRITE_TAC[RING_0] THEN REWRITE_TAC[ec_points] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN SPLIT_ASSUM_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
  SUBGOAL_THEN
   `(x1:A) = x2
    ==> ring_mul f l (ring_mul f (ring_of_num f 2)
                       (ring_add f (ring_mul f l x1) n)) =
        ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
         (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x1)) a4)`
  ASSUME_TAC THENL [DISCH_THEN SUBST_ALL_TAC THEN RING_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `ring_0 f:A`; `a4:A`;
                 `a6:A`; `x1:A`; `ring_add f (ring_mul f l x1) n:A`;
                 `x2:A`; `ring_add f (ring_mul f l x2) n:A`; `l:A`]
                EC_ADD_BY_SLOPE) THEN
  ASM_REWRITE_TAC[RING_0; ec_curve] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        concl th = `x1:A = x2`)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN CONJ_TAC THEN RING_TAC;
      COND_CASES_TAC THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
        RING_TAC;
        RING_TAC]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    CONJ_TAC THEN RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* phi maps C to Cbar and is a homomorphism. As in Silverman and Tate,       *)
(* phi(-P) = -phi(P), phi(P + T) = phi(P) for T = (0,0), and phi maps        *)
(* points on y = l x + n to points on Y = L X + N, where                     *)
(* L = (l n - b) / n and N = (n^2 - a l n + b l^2) / n.                      *)
(* ------------------------------------------------------------------------- *)

let EC_ISOG2_CURVE = prove
 (`!f (a:A) b p.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        ~(ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b) =
          ring_0 f) /\
        ec_curve (f,ring_0 f,a,ring_0 f,b,ring_0 f) p
        ==> ec_curve
             (f,ring_0 f,ring_neg f (ring_mul f (ring_of_num f 2) a),ring_0 f,
              ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b),
              ring_0 f)
             (ec_isog2 f (a,b) p)`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_isog2; ec_curve] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[ec_curve] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN INV_RING_TAC);;

let EC_ISOG2_NEG = prove
 (`!f (a:A) b p.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        ~(ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b) =
          ring_0 f) /\
        ec_curve (f,ring_0 f,a,ring_0 f,b,ring_0 f) p
        ==> ec_isog2 f (a,b) (ec_neg (f,ring_0 f,a,ring_0 f,b,ring_0 f) p) =
            ec_neg
             (f,ring_0 f,ring_neg f (ring_mul f (ring_of_num f 2) a),ring_0 f,
              ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b),
              ring_0 f)
             (ec_isog2 f (a,b) p)`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_isog2; ec_neg;
              ec_curve] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN
  CONJ_TAC THEN INV_RING_TAC);;

let EC_ISOG2_ADD_T = prove
 (`!f (a:A) b p.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        ~(ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b) =
          ring_0 f) /\
        ec_curve (f,ring_0 f,a,ring_0 f,b,ring_0 f) p
        ==> ec_isog2 f (a,b)
             (ec_add (f,ring_0 f,a,ring_0 f,b,ring_0 f) p
                     (SOME(ring_0 f,ring_0 f))) =
            ec_isog2 f (a,b) p`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; CONJUNCT1 ec_add;
              ec_isog2] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REWRITE_TAC[ec_curve] THEN
  STRIP_TAC THEN ASM_CASES_TAC `x:A = ring_0 f` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `y:A = ring_0 f` SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `y:A`; `2`] FIELD_POW_EQ_0) THEN
      ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      RING_TAC;
      SUBGOAL_THEN
       `ec_add (f,ring_0 f,a,ring_0 f,b,ring_0 f)
          (SOME(ring_0 f,ring_0 f)) (SOME(ring_0 f,ring_0 (f:A ring))) =
        NONE`
       SUBST1_TAC THENL
       [REWRITE_TAC[EC_ADD_EQ_NONE] THEN RING_TAC; REWRITE_TAC[ec_isog2]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `x:A`; `y:A`] FIELD_QUOTIENT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`;
                 `ring_0 f:A`; `x:A`; `y:A`; `ring_0 f:A`; `ring_0 f:A`;
                 `l:A`] EC_ADD_BY_SLOPE) THEN
  ASM_REWRITE_TAC[RING_0; ec_curve] THEN ANTS_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ABBREV_TAC
   `x3 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f (ring_0 f) l))
                    (ring_add f a (ring_add f x (ring_0 f))):A` THEN
  SUBGOAL_THEN `(x3:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "x3" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(x3:A = ring_0 f)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(b:A = ring_0 f)` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `x:A`] FIELD_INV_CARRIER_MUL) THEN
    ASM_REWRITE_TAC[] THEN SPEC_TAC(`ring_inv f x:A`,`v:A`) THEN
    GEN_TAC THEN STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_isog2; option_INJ; PAIR_EQ] THEN
  CONJ_TAC THEN INV_RING_TAC);;

let EC_ISOG2_LINE_POINT = prove
 (`!f (a:A) b x l n L N.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        x IN ring_carrier f /\ l IN ring_carrier f /\ n IN ring_carrier f /\
        ~(x = ring_0 f) /\ ~(n = ring_0 f) /\
        ring_pow f (ring_add f (ring_mul f l x) n) 2 =
        ring_add f (ring_pow f x 3)
         (ring_add f (ring_mul f a (ring_pow f x 2)) (ring_mul f b x)) /\
        L = ring_div f (ring_sub f (ring_mul f l n) b) n /\
        N = ring_div f
             (ring_add f
               (ring_sub f (ring_pow f n 2) (ring_mul f a (ring_mul f l n)))
               (ring_mul f b (ring_pow f l 2))) n
        ==> ring_div f
             (ring_mul f (ring_add f (ring_mul f l x) n)
                         (ring_sub f (ring_pow f x 2) b))
             (ring_pow f x 2) =
            ring_add f
             (ring_mul f L
               (ring_div f (ring_pow f (ring_add f (ring_mul f l x) n) 2)
                           (ring_pow f x 2)))
             N /\
            ring_div f
             (ring_mul f (ring_neg f (ring_add f (ring_mul f l x) n))
                         (ring_sub f (ring_pow f x 2) b))
             (ring_pow f x 2) =
            ring_neg f
             (ring_add f
               (ring_mul f L
                 (ring_div f
                   (ring_pow f (ring_neg f (ring_add f (ring_mul f l x) n)) 2)
                   (ring_pow f x 2)))
               N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
  CONJ_TAC THEN INV_RING_TAC);;

let EC_ISOG2_LINE_SUMS = prove
 (`!f (a:A) b x1 x2 x3 l n L N X1 X2 X3.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        x1 IN ring_carrier f /\ x2 IN ring_carrier f /\ x3 IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        ~(x1 = ring_0 f) /\ ~(x2 = ring_0 f) /\ ~(x3 = ring_0 f) /\
        ~(n = ring_0 f) /\
        ring_add f (ring_add f x1 x2) x3 = ring_sub f (ring_pow f l 2) a /\
        ring_add f (ring_add f (ring_mul f x1 x2) (ring_mul f x1 x3))
                   (ring_mul f x2 x3) =
        ring_sub f b (ring_mul f (ring_of_num f 2) (ring_mul f l n)) /\
        ring_mul f (ring_mul f x1 x2) x3 = ring_pow f n 2 /\
        L = ring_div f (ring_sub f (ring_mul f l n) b) n /\
        N = ring_div f
             (ring_add f
               (ring_sub f (ring_pow f n 2) (ring_mul f a (ring_mul f l n)))
               (ring_mul f b (ring_pow f l 2))) n /\
        X1 = ring_div f (ring_pow f (ring_add f (ring_mul f l x1) n) 2)
                        (ring_pow f x1 2) /\
        X2 = ring_div f (ring_pow f (ring_add f (ring_mul f l x2) n) 2)
                        (ring_pow f x2 2) /\
        X3 = ring_div f
              (ring_pow f (ring_neg f (ring_add f (ring_mul f l x3) n)) 2)
              (ring_pow f x3 2)
        ==> ring_add f (ring_add f X1 X2) X3 =
            ring_sub f (ring_pow f L 2)
                       (ring_neg f (ring_mul f (ring_of_num f 2) a)) /\
            ring_add f (ring_add f (ring_mul f X1 X2) (ring_mul f X1 X3))
                       (ring_mul f X2 X3) =
            ring_sub f
             (ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b))
             (ring_mul f (ring_of_num f 2) (ring_mul f L N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th))))) THEN
  SUBGOAL_THEN
   `a = ring_sub f (ring_pow f l 2) (ring_add f (ring_add f x1 x2) x3) /\
    b = ring_add f (ring_add f (ring_add f (ring_mul f x1 x2)
                                          (ring_mul f x1 x3))
                               (ring_mul f x2 x3))
                   (ring_mul f (ring_of_num f 2) (ring_mul f l (n:A)))`
  MP_TAC THENL [CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    (free_in `a:A` (concl th) || free_in `b:A` (concl th))))) THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  CONJ_TAC THEN INV_RING_TAC);;

let EC_ISOG2_ADD_LINE = prove
 (`!f (a:A) b x1 x2 x3 l n.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        ~(ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b) =
          ring_0 f) /\
        x1 IN ring_carrier f /\ x2 IN ring_carrier f /\ x3 IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        ~(x1 = ring_0 f) /\ ~(x2 = ring_0 f) /\ ~(x3 = ring_0 f) /\
        ring_add f (ring_add f x1 x2) x3 = ring_sub f (ring_pow f l 2) a /\
        ring_add f (ring_add f (ring_mul f x1 x2) (ring_mul f x1 x3))
                   (ring_mul f x2 x3) =
        ring_sub f b (ring_mul f (ring_of_num f 2) (ring_mul f l n)) /\
        ring_mul f (ring_mul f x1 x2) x3 = ring_pow f n 2
        ==> ec_add
             (f,ring_0 f,ring_neg f (ring_mul f (ring_of_num f 2) a),ring_0 f,
              ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b),
              ring_0 f)
             (ec_isog2 f (a,b) (SOME(x1,ring_add f (ring_mul f l x1) n)))
             (ec_isog2 f (a,b) (SOME(x2,ring_add f (ring_mul f l x2) n))) =
            ec_isog2 f (a,b)
             (SOME(x3,ring_neg f (ring_add f (ring_mul f l x3) n)))`,
  let ltm = `ring_div f (ring_sub f (ring_mul f l n) b) n:A`
  and ntm = `ring_div f
              (ring_add f
                (ring_sub f (ring_pow f n 2) (ring_mul f a (ring_mul f l n)))
                (ring_mul f b (ring_pow f l 2))) n:A`
  and xtm t = subst [t,`x:A`]
   `ring_div f (ring_pow f (ring_add f (ring_mul f l x) n) 2)
               (ring_pow f x 2):A`
  and xtm' t = subst [t,`x:A`]
   `ring_div f (ring_pow f (ring_neg f (ring_add f (ring_mul f l x) n)) 2)
               (ring_pow f x 2):A` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_mul f (ring_mul f x1 x2) x3 = ring_0 (f:A ring))`
  MP_TAC THENL [NONZERO_TAC; ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[FIELD_POW_EQ_0; ARITH_EQ] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN {x1,x2,x3}
          ==> ring_pow f (ring_add f (ring_mul f l x) n) 2 =
              ring_add f (ring_pow f x 3)
               (ring_add f (ring_mul f a (ring_pow f x 2)) (ring_mul f b x))`
  MP_TAC THENL
   [REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM SUBST1_TAC THEN RING_TAC;
    REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `ec_curve (f,ring_0 f,a,ring_0 f,b,ring_0 f)
      (SOME(x1,ring_add f (ring_mul f l x1) n)) /\
    ec_curve (f,ring_0 f,a,ring_0 f,b,ring_0 f)
      (SOME(x2:A,ring_add f (ring_mul f l x2) n))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_curve] THEN REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
    RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`] EC_ISOG2_NONSINGULAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`;
                   mk_icomb(`SOME:A#A->(A#A)option`,
                            mk_pair(t,subst [t,`x:A`]
                              `ring_add f (ring_mul f l x) n:A`))]
                  EC_ISOG2_CURVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ec_isog2; ASSUME(mk_neg(mk_eq(t,`ring_0 f:A`)))] THEN
    DISCH_TAC)
   [`x1:A`; `x2:A`] THEN
  REWRITE_TAC[ec_isog2; ASSUME `~(x1:A = ring_0 f)`;
              ASSUME `~(x2:A = ring_0 f)`; ASSUME `~(x3:A = ring_0 f)`] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `x1:A`; `x2:A`; `x3:A`; `l:A`;
                 `n:A`; ltm; ntm; xtm `x1:A`; xtm `x2:A`; xtm' `x3:A`]
                EC_ISOG2_LINE_SUMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; t; `l:A`; `n:A`; ltm; ntm]
                  EC_ISOG2_LINE_POINT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC])
   [`x1:A`; `x2:A`; `x3:A`] THEN
  MATCH_MP_TAC EC_ADD_COLLINEAR THEN MAP_EVERY EXISTS_TAC [ltm; ntm] THEN
  REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE RING_CARRIER_TAC));;

let EC_ISOG2_ADD_GENERIC = prove
 (`!f (a:A) b x1 y1 x2 y2 x3 y3.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        ~(ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b) =
          ring_0 f) /\
        ec_curve (f,ring_0 f,a,ring_0 f,b,ring_0 f) (SOME(x1,y1)) /\
        ec_curve (f,ring_0 f,a,ring_0 f,b,ring_0 f) (SOME(x2,y2)) /\
        ~(x1 = ring_0 f) /\ ~(x2 = ring_0 f) /\ ~(x3 = ring_0 f) /\
        ec_add (f,ring_0 f,a,ring_0 f,b,ring_0 f)
               (SOME(x1,y1)) (SOME(x2,y2)) = SOME(x3,y3)
        ==> ec_isog2 f (a,b) (SOME(x3,y3)) =
            ec_add
             (f,ring_0 f,ring_neg f (ring_mul f (ring_of_num f 2) a),ring_0 f,
              ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b),
              ring_0 f)
             (ec_isog2 f (a,b) (SOME(x1,y1)))
             (ec_isog2 f (a,b) (SOME(x2,y2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x1:A) IN ring_carrier f /\ (y1:A) IN ring_carrier f /\
    (x2:A) IN ring_carrier f /\ (y2:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`;
                 `ring_0 f:A`; `SOME(x1:A,y1:A)`; `SOME(x2:A,y2:A)`]
                EC_CURVE_ADD) THEN
  ASM_REWRITE_TAC[RING_0; ec_curve] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`;
                 `ring_0 f:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
                EC_ADD_EQ_NONE) THEN
  ASM_REWRITE_TAC[option_DISTINCT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`;
                 `ring_0 f:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
                EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[RING_0; option_INJ; PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`;
                 `ring_0 f:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`; `l:A`]
                EC_SLOPE_PARAMETRIZE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; STRIP_TAC] THEN
  ABBREV_TAC `n = ring_sub f y1 (ring_mul f l x1):A` THEN
  SUBGOAL_THEN `(n:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `y1 = ring_add f (ring_mul f l x1) n /\
    y2 = ring_add f (ring_mul f l x2) n /\
    y3 = ring_neg f (ring_add f (ring_mul f l x3) n) /\
    ring_add f (ring_add f x1 x2) x3 = ring_sub f (ring_pow f l 2) a /\
    ring_add f (ring_add f (ring_mul f x1 x2) (ring_mul f x1 x3))
               (ring_mul f x2 x3) =
    ring_sub f b (ring_mul f (ring_of_num f 2) (ring_mul f l n)) /\
    ring_mul f (ring_mul f x1 x2) x3 = ring_pow f (n:A) 2`
  MP_TAC THENL
   [W(fun (asl,w) ->
      let eqs = filter is_eq (map (concl o snd) asl) in
      let eql l = find (fun t -> lhs t = l) eqs
      and eqr r = find (fun t -> rhs t = r) eqs in
      let ex3 = eql `x3:A` and ey3 = eql `y3:A` and ey2 = eql `y2:A`
      and eb = eql `b:A` and ec = eql `ring_0 f:A` and en = eqr `n:A` in
      REPEAT CONJ_TAC THENL
       [KEEP_EQS_TAC [en]; KEEP_EQS_TAC [ey2; en]; KEEP_EQS_TAC [ex3; ey3];
        KEEP_EQS_TAC [ex3]; KEEP_EQS_TAC [ex3; ey2; eb; en];
        KEEP_EQS_TAC [ex3; ey2; eb; ec; en]] THEN
      RING_TAC);
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC))) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EC_ISOG2_ADD_LINE THEN
  ASM_REWRITE_TAC[]);;

let EC_ISOG2_ADD = prove
 (`!f (a:A) b p q.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        ~(ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b) =
          ring_0 f) /\
        ec_curve (f,ring_0 f,a,ring_0 f,b,ring_0 f) p /\
        ec_curve (f,ring_0 f,a,ring_0 f,b,ring_0 f) q
        ==> ec_isog2 f (a,b) (ec_add (f,ring_0 f,a,ring_0 f,b,ring_0 f) p q) =
            ec_add
             (f,ring_0 f,ring_neg f (ring_mul f (ring_of_num f 2) a),ring_0 f,
              ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b),
              ring_0 f)
             (ec_isog2 f (a,b) p) (ec_isog2 f (a,b) q)`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; CONJUNCT1 ec_add;
              CONJUNCT1(CONJUNCT2 ec_add); CONJUNCT1 ec_isog2] THEN
  MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x1:A) IN ring_carrier f /\ (y1:A) IN ring_carrier f /\
    (x2:A) IN ring_carrier f /\ (y2:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_neg f (ring_mul f (ring_of_num f 2) a) IN ring_carrier f /\
    ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b)
    IN ring_carrier (f:A ring)`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `x1:A = ring_0 f` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `y1:A = ring_0 f` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC EC_CURVE_X0 THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`;
                   `ring_0 f:A`; `SOME(ring_0 f:A,ring_0 f)`;
                   `SOME(x2:A,y2:A)`] EC_ADD_SYM) THEN
    ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `SOME(x2:A,y2:A)`]
                  EC_ISOG2_ADD_T) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ec_isog2; CONJUNCT1 ec_add];
    ALL_TAC] THEN
  ASM_CASES_TAC `x2:A = ring_0 f` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `y2:A = ring_0 f` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC EC_CURVE_X0 THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `SOME(x1:A,y1:A)`]
                  EC_ISOG2_ADD_T) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ec_isog2; CONJUNCT1(CONJUNCT2 ec_add)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`] EC_ISOG2_NONSINGULAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `SOME(x1:A,y1:A)`]
                EC_ISOG2_CURVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `r = ec_add (f,ring_0 f,a,ring_0 f,b,ring_0 f)
                         (SOME(x1,y1)) (SOME(x2:A,y2))` THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`r:(A#A)option`,`r:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; CONJUNCT1 ec_isog2] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `SOME(x2:A,y2) =
      ec_neg (f,ring_0 f,a,ring_0 f,b,ring_0 f) (SOME(x1,y1))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EC_ADD_EQ_NONE]) THEN
      REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC) THEN
      REWRITE_TAC[] THEN RING_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `SOME(x1:A,y1:A)`]
                  EC_ISOG2_NEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC EC_ADD_NEG THEN
    ASM_REWRITE_TAC[RING_0];
    MAP_EVERY X_GEN_TAC [`x3:A`; `y3:A`] THEN DISCH_TAC THEN
    ASM_CASES_TAC `x3:A = ring_0 f` THENL
     [ALL_TAC;
      MATCH_MP_TAC EC_ISOG2_ADD_GENERIC THEN ASM_REWRITE_TAC[]] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `y3:A = ring_0 f` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC EC_CURVE_X0 THEN
      MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `ec_isog2 f (a,b) (SOME(ring_0 f,ring_0 (f:A ring))) = NONE`
    SUBST1_TAC THENL [REWRITE_TAC[ec_isog2]; ALL_TAC] THEN
    SUBGOAL_THEN
     `SOME(x2:A,y2) =
      ec_add (f,ring_0 f,a,ring_0 f,b,ring_0 f)
       (ec_neg (f,ring_0 f,a,ring_0 f,b,ring_0 f) (SOME(x1,y1)))
       (SOME(ring_0 f,ring_0 f))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `SOME(ring_0 f:A,ring_0 f)`)) THEN
      MP_TAC(ISPECL
       [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`; `ring_0 f:A`;
        `ec_neg (f,ring_0 f,a,ring_0 f,b,ring_0 f) (SOME(x1:A,y1))`;
        `SOME(x1:A,y1:A)`; `SOME(x2:A,y2:A)`] EC_ADD_ASSOC) THEN
      MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`;
                     `ring_0 f:A`] EC_POINTS_NONSINGULAR) THEN
      ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[EC_CURVE_NEG; RING_0]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`;
                     `ring_0 f:A`; `SOME(x1:A,y1:A)`] EC_ADD_LNEG) THEN
      ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[CONJUNCT1 ec_add];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`;
                   `ec_neg (f,ring_0 f,a,ring_0 f,b,ring_0 f) (SOME(x1:A,y1))`]
                  EC_ISOG2_ADD_T) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[EC_CURVE_NEG; RING_0]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `SOME(x1:A,y1:A)`]
                  EC_ISOG2_NEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC EC_ADD_NEG THEN
    ASM_REWRITE_TAC[RING_0]]);;

let EC_ISOG2_HOMOMORPHISM = prove
 (`!f (a:A) b.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        ~(ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b) =
          ring_0 f)
        ==> group_homomorphism
             (ec_group(f,ring_0 f,a,ring_0 f,b,ring_0 f),
              ec_group(f,ring_0 f,ring_neg f (ring_mul f (ring_of_num f 2) a),
                       ring_0 f,
                       ring_sub f (ring_pow f a 2)
                                  (ring_mul f (ring_of_num f 4) b),
                       ring_0 f))
             (ec_isog2 f (a,b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`] EC_ISOG2_NONSINGULAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_neg f (ring_mul f (ring_of_num f 2) a) IN ring_carrier f /\
    ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b)
    IN ring_carrier (f:A ring)`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; EC_GROUP_NONSINGULAR; RING_0] THEN
  ASM_SIMP_TAC[EC_GROUP; RING_0] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REWRITE_TAC[IN] THEN
  ASM_SIMP_TAC[EC_ISOG2_CURVE; EC_ISOG2_ADD]);;

(* ------------------------------------------------------------------------- *)
(* The dual psi is the phi of Cbar followed by (x,y) |-> (x/4,y/8), and      *)
(* psi o phi is multiplication by 2.                                         *)
(* ------------------------------------------------------------------------- *)

let EC_ISOG2_DUAL_COEFFS = prove
 (`!f (a:A) b.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        ~(ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b) =
          ring_0 f)
        ==> ~(ring_sub f
               (ring_pow f (ring_neg f (ring_mul f (ring_of_num f 2) a)) 2)
               (ring_mul f (ring_of_num f 4)
                 (ring_sub f (ring_pow f a 2)
                             (ring_mul f (ring_of_num f 4) b))) =
              ring_0 f) /\
            ec_cov
             (f,ring_0 f,
              ring_neg f (ring_mul f (ring_of_num f 2)
                (ring_neg f (ring_mul f (ring_of_num f 2) a))),
              ring_0 f,
              ring_sub f
               (ring_pow f (ring_neg f (ring_mul f (ring_of_num f 2) a)) 2)
               (ring_mul f (ring_of_num f 4)
                 (ring_sub f (ring_pow f a 2)
                             (ring_mul f (ring_of_num f 4) b))),
              ring_0 f)
             (ring_of_num f 2,ring_0 f,ring_0 f,ring_0 f) =
            (f,ring_0 f,a,ring_0 f,b,ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[]
     `!z:A. ~(z = ring_0 f) /\ x = z ==> ~(x = ring_0 f)`) THEN
    EXISTS_TAC `ring_mul f (ring_pow f (ring_of_num f 2) 4) b:A` THEN
    CONJ_TAC THENL [NONZERO_TAC; RING_TAC];
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhs o rand) EC_COV_SCALE (lhs w))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[PAIR_EQ] THEN REPEAT CONJ_TAC THEN INV_RING_TAC]);;

let EC_ISOG2_DUAL_HOMOMORPHISM = prove
 (`!f (a:A) b.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        ~(ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b) =
          ring_0 f)
        ==> group_homomorphism
             (ec_group(f,ring_0 f,ring_neg f (ring_mul f (ring_of_num f 2) a),
                       ring_0 f,
                       ring_sub f (ring_pow f a 2)
                                  (ring_mul f (ring_of_num f 4) b),
                       ring_0 f),
              ec_group(f,ring_0 f,a,ring_0 f,b,ring_0 f))
             (ec_isog2_dual f (a,b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`] EC_ISOG2_DUAL_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_isog2_dual] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  W(fun (asl,w) ->
    let th = ISPECL [`f:A ring`;
                     `ring_neg f (ring_mul f (ring_of_num f 2) a):A`;
                     `ring_sub f (ring_pow f a 2)
                                 (ring_mul f (ring_of_num f 4) b):A`]
                    EC_ISOG2_HOMOMORPHISM in
    EXISTS_TAC(rand(lhand(rand(concl th)))) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
      ALL_TAC]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_HOMOMORPHISM THEN
  MATCH_MP_TAC EC_COV_GROUP_ISOMORPHISM THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

let EC_ISOG2_DUAL_ISOG2 = prove
 (`!f (a:A) b p.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        ~(ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b) =
          ring_0 f) /\
        ec_curve (f,ring_0 f,a,ring_0 f,b,ring_0 f) p
        ==> ec_isog2_dual f (a,b) (ec_isog2 f (a,b) p) =
            ec_add (f,ring_0 f,a,ring_0 f,b,ring_0 f) p p`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_isog2_dual; o_THM] THEN
  REWRITE_TAC[CONJUNCT1 ec_isog2; CONJUNCT1 ec_cov_point;
              CONJUNCT1 ec_add] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  ASM_CASES_TAC `x:A = ring_0 f` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `y:A = ring_0 f` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC EC_CURVE_X0 THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ec_isog2; CONJUNCT1 ec_cov_point] THEN
    CONV_TAC SYM_CONV THEN REWRITE_TAC[EC_ADD_EQ_NONE] THEN RING_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `y:A = ring_0 f` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[ec_isog2] THEN
    SUBGOAL_THEN
     `ring_div f (ring_pow f (ring_0 f) 2) (ring_pow f x 2) = ring_0 f /\
      ring_div f (ring_mul f (ring_0 f) (ring_sub f (ring_pow f x 2) b))
                 (ring_pow f x 2) = ring_0 (f:A ring)`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN INV_RING_TAC; ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT1 ec_cov_point] THEN
    CONV_TAC SYM_CONV THEN REWRITE_TAC[EC_ADD_EQ_NONE] THEN RING_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_isog2] THEN
  SUBGOAL_THEN
   `~(ring_div f (ring_pow f y 2) (ring_pow f x 2) = ring_0 (f:A ring))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_POW; FIELD_POW_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div f
     (ring_pow f
       (ring_div f (ring_mul f y (ring_sub f (ring_pow f x 2) b))
                   (ring_pow f x 2)) 2)
     (ring_pow f (ring_div f (ring_pow f y 2) (ring_pow f x 2)) 2) =
    ring_div f (ring_pow f (ring_sub f (ring_pow f x 2) b) 2)
               (ring_pow f y 2) /\
    ring_div f
     (ring_mul f
       (ring_div f (ring_mul f y (ring_sub f (ring_pow f x 2) b))
                   (ring_pow f x 2))
       (ring_sub f
         (ring_pow f (ring_div f (ring_pow f y 2) (ring_pow f x 2)) 2)
         (ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b))))
     (ring_pow f (ring_div f (ring_pow f y 2) (ring_pow f x 2)) 2) =
    ring_mul f (ring_sub f (ring_pow f x 2) b)
     (ring_sub f (ring_div f y (ring_pow f x 2))
       (ring_div f
         (ring_mul f
           (ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b))
           (ring_pow f x 2))
         (ring_pow f (y:A) 3)))`
  (fun th -> REWRITE_TAC[th]) THENL [CONJ_TAC THEN INV_RING_TAC; ALL_TAC] THEN
  REWRITE_TAC[ec_cov_point] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`;
     `ring_0 f:A`; `x:A`; `y:A`; `x:A`; `y:A`;
     `ring_div f
       (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
         (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x)) b))
       (ring_mul f (ring_of_num f 2) y):A`]
    EC_ADD_BY_SLOPE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_0] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(MESON[]
       `!z:A. ~(z = ring_0 f) /\ x = z ==> ~(x = ring_0 f)`) THEN
      EXISTS_TAC `ring_mul f (ring_of_num f 2) y:A` THEN
      CONJ_TAC THENL [NONZERO_TAC; RING_TAC];
      RING_CARRIER_TAC;
      INV_RING_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN SPLIT_ASSUM_TAC THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN CONJ_TAC THEN INV_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The images of phi and psi (Silverman and Tate, III.5, (ii) and (iii)).    *)
(* For psi, apply the result for phi to Cbar at the point (4x,8y).           *)
(* ------------------------------------------------------------------------- *)

let EC_ISOG2_IMAGE = prove
 (`!f (a:A) b x y.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        ~(ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b) =
          ring_0 f) /\
        ec_curve
         (f,ring_0 f,ring_neg f (ring_mul f (ring_of_num f 2) a),ring_0 f,
          ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b),
          ring_0 f)
         (SOME(x,y))
        ==> ((?p. ec_curve (f,ring_0 f,a,ring_0 f,b,ring_0 f) p /\
                  ec_isog2 f (a,b) p = SOME(x,y)) <=>
             ?w. w IN ring_carrier f /\
                 ec_isog2_alpha f
                  (ring_neg f (ring_mul f (ring_of_num f 2) a),
                   ring_sub f (ring_pow f a 2)
                              (ring_mul f (ring_of_num f 4) b))
                  (SOME(x,y)) =
                 ring_pow f w 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_isog2_alpha] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
    REWRITE_TAC[ec_isog2; option_DISTINCT] THEN
    MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`] THEN
    ASM_CASES_TAC `x0:A = ring_0 f` THEN
    ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
    REWRITE_TAC[ec_curve] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
      (SUBST_ALL_TAC o SYM) (SUBST_ALL_TAC o SYM))) THEN
    COND_CASES_TAC THENL
     [EXISTS_TAC `ring_add f (ring_mul f (ring_of_num f 2) x0) a:A` THEN
      CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `y0:A = ring_0 f` SUBST_ALL_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
        ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_POW; FIELD_POW_EQ_0; ARITH_EQ];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`f:A ring`; `x0:A`] FIELD_INV_CARRIER_MUL) THEN
      ASM_REWRITE_TAC[] THEN SPEC_TAC(`ring_inv f x0:A`,`v:A`) THEN
      GEN_TAC THEN STRIP_TAC THEN RING_TAC;
      EXISTS_TAC `ring_div f y0 x0:A` THEN
      CONJ_TAC THENL [RING_CARRIER_TAC; INV_RING_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN SPLIT_ASSUM_TAC THEN
  ASM_CASES_TAC `x:A = ring_0 f` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    SUBGOAL_THEN `y:A = ring_0 f` SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `y:A`; `2`] FIELD_POW_EQ_0) THEN
      ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      RING_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_of_num f 2:A`; `ring_sub f w a:A`]
                  FIELD_QUOTIENT_EXISTS) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    ANTS_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `w = ring_add f (ring_mul f (ring_of_num f 2) x0) (a:A)`
    SUBST_ALL_TAC THENL [RING_TAC; ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && not(free_in `b:A` (concl th))))) THEN
    SUBGOAL_THEN `~(x0:A = ring_0 f)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN
       `~(ring_mul f (ring_pow f (ring_of_num f 2) 2) b = ring_0 (f:A ring))`
      MP_TAC THENL [NONZERO_TAC; REWRITE_TAC[] THEN RING_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add f (ring_pow f x0 2) (ring_add f (ring_mul f a x0) b) =
      ring_0 (f:A ring)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_MUL_LCANCEL_0 THEN
      EXISTS_TAC `ring_pow f (ring_of_num f 2) 2:A` THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THENL
       [NONZERO_TAC; RING_TAC];
      ALL_TAC] THEN
    EXISTS_TAC `SOME(x0:A,ring_0 (f:A ring))` THEN
    ASM_REWRITE_TAC[ec_curve; ec_isog2; option_INJ; PAIR_EQ; RING_0] THEN
    KEEP_EQS_TAC
     [`ring_add f (ring_pow f x0 2) (ring_add f (ring_mul f a x0) b) =
       ring_0 (f:A ring)`] THEN
    REPEAT CONJ_TAC THEN INV_RING_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && is_cond(lhs(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `~(w:A = ring_0 f)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(ring_pow f w 2 = ring_0 (f:A ring))` THEN
    ASM_SIMP_TAC[FIELD_POW_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_mul f (ring_of_num f 2) w:A`;
    `ring_add f (ring_mul f w (ring_sub f (ring_pow f w 2) a)) y:A`]
    FIELD_QUOTIENT_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
    NONZERO_TAC;
    DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `y = ring_sub f (ring_mul f (ring_mul f (ring_of_num f 2) w) x0)
                   (ring_mul f w (ring_sub f (ring_pow f w 2) (a:A)))`
  SUBST_ALL_TAC THENL
   [KEEP_EQS_TAC
     [`ring_mul f x0 (ring_mul f (ring_of_num f 2) w) =
       ring_add f (ring_mul f w (ring_sub f (ring_pow f w 2) a)) (y:A)`] THEN
    RING_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) =
    `ring_mul f x0 (ring_mul f (ring_of_num f 2) (w:A))`)) THEN
  SUBGOAL_THEN
   `ring_add f (ring_sub f (ring_pow f x0 2)
                           (ring_mul f x0 (ring_sub f (ring_pow f w 2) a)))
               b = ring_0 (f:A ring)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_MUL_LCANCEL_0 THEN
    EXISTS_TAC
     `ring_mul f (ring_pow f (ring_of_num f 2) 2) (ring_pow f w 2):A` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THENL
     [NONZERO_TAC; RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x0:A = ring_0 f)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(b:A = ring_0 f)` THEN REWRITE_TAC[] THEN
    KEEP_EQS_TAC
     [`ring_add f (ring_sub f (ring_pow f x0 2)
                    (ring_mul f x0 (ring_sub f (ring_pow f w 2) a)))
                  b = ring_0 (f:A ring)`; `x0:A = ring_0 f`] THEN
    RING_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `SOME(x0:A,ring_mul f w x0)` THEN
  ASM_REWRITE_TAC[ec_curve; ec_isog2; option_INJ; PAIR_EQ] THEN
  KEEP_EQS_TAC
   [`ring_add f (ring_sub f (ring_pow f x0 2)
                  (ring_mul f x0 (ring_sub f (ring_pow f w 2) a)))
                b = ring_0 (f:A ring)`] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN INV_RING_TAC);;

let EC_ISOG2_DUAL_IMAGE = prove
 (`!f (a:A) b x y.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        ~(ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b) =
          ring_0 f) /\
        ec_curve (f,ring_0 f,a,ring_0 f,b,ring_0 f) (SOME(x,y))
        ==> ((?q. ec_curve
                   (f,ring_0 f,ring_neg f (ring_mul f (ring_of_num f 2) a),
                    ring_0 f,
                    ring_sub f (ring_pow f a 2)
                               (ring_mul f (ring_of_num f 4) b),
                    ring_0 f) q /\
                  ec_isog2_dual f (a,b) q = SOME(x,y)) <=>
             ?w. w IN ring_carrier f /\
                 ec_isog2_alpha f (a,b) (SOME(x,y)) = ring_pow f w 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`] EC_ISOG2_DUAL_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`;
                 `ring_neg f (ring_mul f (ring_of_num f 2) a):A`;
                 `ring_sub f (ring_pow f a 2)
                             (ring_mul f (ring_of_num f 4) b):A`;
                 `ring_add f (ring_mul f (ring_pow f (ring_of_num f 2) 2) x)
                             (ring_0 f):A`;
                 `ring_add f
                   (ring_add f (ring_mul f (ring_pow f (ring_of_num f 2) 3) y)
                     (ring_mul f (ring_0 f)
                       (ring_mul f (ring_pow f (ring_of_num f 2) 2) x)))
                   (ring_0 f):A`] EC_ISOG2_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ec_curve] THEN REPEAT CONJ_TAC THEN
    TRY RING_CARRIER_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN SPLIT_ASSUM_TAC THEN
    RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `(p <=> p') /\ (q <=> q') ==> (p' <=> q') ==> (p <=> q)`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ec_isog2_dual; o_THM] THEN AP_TERM_TAC THEN ABS_TAC THEN
    MATCH_MP_TAC(TAUT `(a ==> (b <=> c)) ==> (a /\ b <=> a /\ c)`) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`;
                   `ring_neg f (ring_mul f (ring_of_num f 2) a):A`;
                   `ring_sub f (ring_pow f a 2)
                               (ring_mul f (ring_of_num f 4) b):A`;
                   `q:(A#A)option`] EC_ISOG2_CURVE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    SPEC_TAC(`ec_isog2 f (ring_neg f (ring_mul f (ring_of_num f 2) a),
                          ring_sub f (ring_pow f a 2)
                                     (ring_mul f (ring_of_num f 4) b))
                        (q:(A#A)option)`,
             `z:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; CONJUNCT1 ec_cov_point;
                option_DISTINCT] THEN
    MAP_EVERY X_GEN_TAC [`X:A`; `Y:A`] THEN REWRITE_TAC[ec_curve] THEN
    STRIP_TAC THEN EQ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM
       `ec_uncov_point f (ring_of_num f 2,ring_0 f,ring_0 f,ring_0 f):
        (A#A)option->(A#A)option`) THEN
      MP_TAC(ISPECL [`f:A ring`; `ring_of_num f 2:A`; `ring_0 f:A`;
                     `ring_0 f:A`; `ring_0 f:A`; `X:A`; `Y:A`]
                    EC_COV_UNCOV) THEN
      ASM_REWRITE_TAC[RING_0; RING_OF_NUM] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[ec_uncov_point];
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `ring_of_num f 2:A`; `ring_0 f:A`;
                     `ring_0 f:A`; `ring_0 f:A`; `x:A`; `y:A`]
                    EC_COV_UNCOV) THEN
      ASM_REWRITE_TAC[RING_0; RING_OF_NUM] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[ec_uncov_point]];
    REWRITE_TAC[ec_isog2_alpha] THEN
    SUBGOAL_THEN
     `ring_add f (ring_mul f (ring_pow f (ring_of_num f 2) 2) x) (ring_0 f) =
      ring_mul f (ring_pow f (ring_of_num f 2) 2) (x:A)`
    SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `x:A = ring_0 f` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN
       `ring_mul f (ring_pow f (ring_of_num f 2) 2) (ring_0 f) =
        ring_0 (f:A ring)`
      SUBST1_TAC THENL [RING_TAC; REWRITE_TAC[]] THEN
      SUBGOAL_THEN
       `ring_sub f
         (ring_pow f (ring_neg f (ring_mul f (ring_of_num f 2) a)) 2)
         (ring_mul f (ring_of_num f 4)
           (ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b))) =
        ring_mul f (ring_pow f (ring_pow f (ring_of_num f 2) 2) 2) (b:A)`
      SUBST1_TAC THENL [RING_TAC; ALL_TAC];
      SUBGOAL_THEN
       `~(ring_mul f (ring_pow f (ring_of_num f 2) 2) x = ring_0 (f:A ring))`
      (fun th -> ASM_REWRITE_TAC[th]) THENL [NONZERO_TAC; ALL_TAC]] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_SQUARE_SCALE THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
    NONZERO_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The map alpha (Silverman-Tate III.5, Proposition 3.8): nonzero, and       *)
(* multiplicative modulo squares.                                            *)
(* ------------------------------------------------------------------------- *)

let EC_ISOG2_ALPHA_NONZERO = prove
 (`!f (a:A) b p.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(b = ring_0 f) /\
        ec_curve(f,ring_0 f,a,ring_0 f,b,ring_0 f) p
        ==> ec_isog2_alpha f (a,b) p IN ring_carrier f /\
            ~(ec_isog2_alpha f (a,b) p = ring_0 f)`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_isog2_alpha;
              ec_curve] THEN
  SIMP_TAC[RING_1; FIELD_NONTRIVIAL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The main case of multiplicativity: if P, Q and -(P + Q) lie on the line   *)
(* y = l x + v then x(P) x(Q) x(P + Q) = v^2, with the usual adjustments for *)
(* points with x = 0, which can only be (0,0).                               *)
(* ------------------------------------------------------------------------- *)

let EC_ISOG2_ALPHA_MUL_SOME = prove
 (`!f (a:A) b x1 y1 x2 y2.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(b = ring_0 f) /\
        ec_curve(f,ring_0 f,a,ring_0 f,b,ring_0 f) (SOME(x1,y1)) /\
        ec_curve(f,ring_0 f,a,ring_0 f,b,ring_0 f) (SOME(x2,y2)) /\
        ~(ec_add(f,ring_0 f,a,ring_0 f,b,ring_0 f) (SOME(x1,y1))
                (SOME(x2,y2)) = NONE)
        ==> ?w. w IN ring_carrier f /\
                ring_mul f
                 (ec_isog2_alpha f (a,b)
                   (ec_add(f,ring_0 f,a,ring_0 f,b,ring_0 f) (SOME(x1,y1))
                          (SOME(x2,y2))))
                 (ring_mul f (ec_isog2_alpha f (a,b) (SOME(x1,y1)))
                             (ec_isog2_alpha f (a,b) (SOME(x2,y2)))) =
                ring_pow f w 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EC_ADD_EQ_NONE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`;
                 `ring_0 f:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
        EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`;
                 `ring_0 f:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`; `l:A`]
        EC_SLOPE_PARAMETRIZE) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_cond o concl)) THEN
  REWRITE_TAC[ec_isog2_alpha] THEN
  ABBREV_TAC
   `x3 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f (ring_0 f) l))
                    (ring_add f a (ring_add f x1 (x2:A)))` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN SPLIT_ASSUM_TAC THEN
  SUBGOAL_THEN `integral_domain(f:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `(x3:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "x3" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f x3 (ring_mul f x1 x2) =
    ring_pow f (ring_sub f y1 (ring_mul f l x1)) 2 /\
    (x1 = ring_0 f ==> ring_mul f x2 x3 = b) /\
    (x2 = ring_0 f ==> ring_mul f x1 x3 = b) /\
    (x3 = ring_0 f ==> ring_mul f x1 x2 = b) /\
    (x1 = ring_0 f /\ x2 = ring_0 f ==> b = ring_0 f) /\
    (x1 = ring_0 f /\ x3 = ring_0 f ==> b = ring_0 f) /\
    (x2 = ring_0 f /\ x3 = ring_0 f ==> b = ring_0 (f:A ring))`
  MP_TAC THENL [REPEAT CONJ_TAC THEN INTEGRAL_DOMAIN_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  MAP_EVERY (fun t -> ASM_CASES_TAC t THEN ASM_REWRITE_TAC[])
   [`x1 = ring_0 f:A`; `x2 = ring_0 f:A`; `x3 = ring_0 f:A`] THEN
  STRIP_TAC THEN
  FIRST
   [EXISTS_TAC `ring_sub f y1 (ring_mul f l x1):A` THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; FIRST_ASSUM ACCEPT_TAC];
    EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[] THEN RING_TAC]);;

let EC_ISOG2_ALPHA_MUL = prove
 (`!f (a:A) b p q.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(b = ring_0 f) /\
        ~(ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b) =
          ring_0 f) /\
        ec_curve(f,ring_0 f,a,ring_0 f,b,ring_0 f) p /\
        ec_curve(f,ring_0 f,a,ring_0 f,b,ring_0 f) q
        ==> ?w. w IN ring_carrier f /\
                ring_mul f
                 (ec_isog2_alpha f (a,b)
                    (ec_add(f,ring_0 f,a,ring_0 f,b,ring_0 f) p q))
                 (ring_mul f (ec_isog2_alpha f (a,b) p)
                             (ec_isog2_alpha f (a,b) q)) =
                ring_pow f w 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `p:(A#A)option`]
    EC_ISOG2_ALPHA_NONZERO) THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `q:(A#A)option`]
    EC_ISOG2_ALPHA_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `p:(A#A)option = NONE` THENL
   [EXISTS_TAC `ec_isog2_alpha f (a,b) (q:(A#A)option)` THEN
    ASM_SIMP_TAC[ec_add; ec_isog2_alpha; RING_MUL_LID; RING_POW_2];
    ALL_TAC] THEN
  ASM_CASES_TAC `q:(A#A)option = NONE` THENL
   [EXISTS_TAC `ec_isog2_alpha f (a,b) (p:(A#A)option)` THEN
    ASM_SIMP_TAC[ec_add; ec_isog2_alpha; RING_MUL_RID; RING_POW_2];
    ALL_TAC] THEN
  MP_TAC(ISPEC `q:(A#A)option` (cases "option")) THEN
  MP_TAC(ISPEC `p:(A#A)option` (cases "option")) THEN
  ASM_REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `y1:A` SUBST_ALL_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `x2:A` (X_CHOOSE_THEN `y2:A` SUBST_ALL_TAC)) THEN
  ASM_CASES_TAC `ec_add(f,ring_0 f,a,ring_0 f,b,ring_0 f) (SOME(x1,y1))
                        (SOME(x2:A,y2)) = NONE` THENL
   [ALL_TAC; MATCH_MP_TAC EC_ISOG2_ALPHA_MUL_SOME THEN ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EC_ADD_EQ_NONE]) THEN
  DISCH_THEN(SUBST_ALL_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[CONJUNCT1 ec_isog2_alpha] THEN
  SUBGOAL_THEN `ec_isog2_alpha f (a,b) (SOME(x2,y1)) =
                ec_isog2_alpha f (a,b) (SOME(x2:A,y2))` SUBST1_TAC THENL
   [REWRITE_TAC[ec_isog2_alpha]; ALL_TAC] THEN
  EXISTS_TAC `ec_isog2_alpha f (a,b) (SOME(x2:A,y2))` THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_POW_2; RING_MUL]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecisog_iface;;
type_invention_error := ellport_ecisog_tie;;
