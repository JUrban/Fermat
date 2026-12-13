(* ========================================================================= *)
(* Automorphisms of an elliptic curve and its cyclic quotients. Over an      *)
(* algebraically closed field k let c be an automorphism of E (a change of   *)
(* variables fixing E) other than the identity and the negation, and let H   *)
(* be a cyclic subgroup of E(k) of order N l (l prime, N l nonzero in k)     *)
(* with c(H) = H. Then the Velu quotient of E by the part G of order l of H  *)
(* is isomorphic to E by a change of variables that carries the image of H   *)
(* onto l H (EC_AUT_CYCLIC_SUBGROUP_QUOTIENT_ISOMORPHISM).                   *)
(*                                                                           *)
(* The proof. (1) c satisfies c^2 - t c + 1 = 0 on the points with t in      *)
(* {0, 1, -1} (EC_AUT_QUADRATIC_RELATION, every characteristic): the point   *)
(* c(xi) of E over its function field is an endomorphism of degree 1, its    *)
(* trace t has t^2 <= 4, and t = 2 or -2 only for the identity and the       *)
(* negation (EC_AUT_CHAR_EQ). (2) c acts on G as an integer a with           *)
(* a^2 - t a + 1 = 0 modulo l, and there are integers u, v with              *)
(* u^2 + t u v + v^2 = l and u + v a = 0 modulo l                            *)
(* (INT_UNIT_NORM_FORM_REPRESENTS: reduction of binary quadratic forms of    *)
(* discriminant -3 and -4). (3) b = u + v c kills G and maps H onto l H      *)
(* (GROUP_ENDO_QUADRATIC_CYCLIC_KILL). (4) b is the quotient map of E by     *)
(* its kernel, a subgroup of l elements, followed by a change of variables   *)
(* (EC_AUT_COMBINATION_VELU); the kernel contains G and has as many          *)
(* elements, so it is G.                                                     *)
(*                                                                           *)
(* Sections: integers; words in two elements of an abelian group (with a     *)
(* small normalizer, ABELIAN_PAIR_NF); cyclic subgroups; elliptic curves.    *)
(*                                                                           *)
(* Numeral priorities: num, then int, pinned after the needs line; the       *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

let mg_ec_aut_cyclic_quotient_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Elliptic/ecautend.ml";;
type_invention_error := true;;

let mg_ec_aut_cyclic_quotient_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Integers. A positive binary quadratic form of discriminant -3 or -4       *)
(* represents 1 (reduction of forms: copies of the local lemmas of           *)
(* EXISTS_SMUL_ONE_ADD_SMUL_EQ_DIAGONAL_MUL_OF_IN_GAMMA0).                   *)
(* ------------------------------------------------------------------------- *)

let INT_FORM_DISC_3_4_REPRESENTS_1 = prove
 (`!a b c:int.
        &0 < a /\
        (b * b - &4 * a * c = -- &3 \/ b * b - &4 * a * c = -- &4)
        ==> ?p q. a * p * p + b * p * q + c * q * q = &1`,
  let lred = prove
   (`!a b c:int.
          &0 < a /\ abs b <= a /\ a <= c /\
          (b * b - &4 * a * c = -- &3 \/ b * b - &4 * a * c = -- &4)
          ==> a = &1`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_CASES_TAC `&2 <= a:int` THENL [ALL_TAC; ASM_INT_ARITH_TAC] THEN
    SUBGOAL_THEN
     `&0 <= (a - b) * (a + b:int) /\ &0 <= a * (c - a:int) /\
      &0 <= a * (a - &2)`
    MP_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC;
      ASM_INT_ARITH_TAC]) in
  SUBGOAL_THEN
   `!n a b c:int.
        a = &n /\ &0 < a /\
        (b * b - &4 * a * c = -- &3 \/ b * b - &4 * a * c = -- &4)
        ==> ?p q. a * p * p + b * p * q + c * q * q = &1`
   (fun th -> REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC th THEN
              EXISTS_TAC `num_of_int a` THEN
              ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_LT_IMP_LE]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `?k:int. abs(b - &2 * k * a) <= a` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`b:int`; `&2 * a:int`] INT_DIVISION) THEN
    ANTS_TAC THENL [ASM_INT_ARITH_TAC; STRIP_TAC] THEN
    ASM_CASES_TAC `b rem (&2 * a) <= a:int` THENL
     [EXISTS_TAC `b div (&2 * a):int`;
      EXISTS_TAC `b div (&2 * a) + &1:int`] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `a <= a * k * k - b * k + c:int` THENL
   [MP_TAC(SPECL [`a:int`; `b - &2 * k * a:int`; `a * k * k - b * k + c:int`]
      lred) THEN
    ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_TAC] THEN
    MAP_EVERY EXISTS_TAC [`&1:int`; `&0:int`] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < a * k * k - b * k + c:int` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `&0 <= (b - &2 * k * a) * (b - &2 * k * a:int) /\
      &0 <= a * --(a * k * k - b * k + c:int)`
    MP_TAC THENL
     [REWRITE_TAC[INT_LE_SQUARE] THEN MATCH_MP_TAC INT_LE_MUL THEN
      ASM_INT_ARITH_TAC;
      ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `?m. a * k * k - b * k + c:int = &m` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `num_of_int(a * k * k - b * k + c:int)` THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`a * k * k - b * k + c:int`; `&2 * k * a - b:int`; `a:int`]) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_TAC `q:int`)) THEN
  MAP_EVERY EXISTS_TAC [`--q - k * p:int`; `p:int`] THEN
  POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* For t in {0, 1, -1} and s <> 0 dividing d^2 - t d + 1 the norm form       *)
(* x^2 + t x y + y^2 represents s with s dividing x + y d.                   *)
(* ------------------------------------------------------------------------- *)

let INT_UNIT_NORM_FORM_REPRESENTS = prove
 (`!t d s. (t = &0 \/ t = &1 \/ t = -- &1) /\ ~(s = 0) /\
           (&s:int) divides (d * d - t * d + &1)
           ==> ?x y. x * x + t * x * y + y * y = &s /\
                     (&s:int) divides (x + y * d)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN
  SUBGOAL_THEN `t * t = &0 \/ t * t = &1:int` ASSUME_TAC THENL
   [UNDISCH_TAC `t = &0 \/ t = &1 \/ t = -- &1:int` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL [`&s:int`; `t - &2 * d:int`; `k:int`]
    INT_FORM_DISC_3_4_REPRESENTS_1) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_ARITH_TAC; ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int` (X_CHOOSE_TAC `q:int`)) THEN
  MAP_EVERY EXISTS_TAC [`&s * p - d * q:int`; `q:int`] THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`d * d - t * d + &1 = &s * k:int`;
      `&s * p * p + (t - &2 * d) * p * q + k * q * q = &1:int`] THEN
    CONV_TAC INT_RING;
    EXISTS_TAC `p:int` THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Words in two elements a, b of an abelian group. Every word built from     *)
(* a, b, the identity, products, inverses, integer powers and endomorphisms  *)
(* with known values at a and b equals a^m b^n; the rules by which such      *)
(* normal forms combine, split and are solved for a factor.                  *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_PAIR_WORDS = prove
 (`!G (a:A) b.
        abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G
        ==> a = group_mul G (group_zpow G a (&1)) (group_zpow G b (&0)) /\
            b = group_mul G (group_zpow G a (&0)) (group_zpow G b (&1)) /\
            group_id G =
            group_mul G (group_zpow G a (&0)) (group_zpow G b (&0)) /\
            (!w1 w2 m1 n1 m2 n2.
                w1 = group_mul G (group_zpow G a m1) (group_zpow G b n1) /\
                w2 = group_mul G (group_zpow G a m2) (group_zpow G b n2)
                ==> group_mul G w1 w2 =
                    group_mul G (group_zpow G a (m1 + m2))
                                (group_zpow G b (n1 + n2))) /\
            (!w m n k.
                w = group_mul G (group_zpow G a m) (group_zpow G b n)
                ==> group_zpow G w k =
                    group_mul G (group_zpow G a (m * k))
                                (group_zpow G b (n * k))) /\
            (!w m n.
                w = group_mul G (group_zpow G a m) (group_zpow G b n)
                ==> group_inv G w =
                    group_mul G (group_zpow G a (--m))
                                (group_zpow G b (--n))) /\
            (!f w m n m1 n1 m2 n2.
                group_homomorphism (G,G) f /\
                w = group_mul G (group_zpow G a m) (group_zpow G b n) /\
                f a = group_mul G (group_zpow G a m1) (group_zpow G b n1) /\
                f b = group_mul G (group_zpow G a m2) (group_zpow G b n2)
                ==> f w =
                    group_mul G (group_zpow G a (m1 * m + m2 * n))
                                (group_zpow G b (n1 * m + n2 * n))) /\
            (!m1 n1 m2 n2.
                group_mul G (group_zpow G a m1) (group_zpow G b n1) =
                group_mul G (group_zpow G a m2) (group_zpow G b n2)
                ==> group_zpow G b (n1 - n2) = group_zpow G a (m2 - m1)) /\
            (!z m n m' n'.
                z IN group_carrier G /\
                group_mul G z
                  (group_mul G (group_zpow G a m) (group_zpow G b n)) =
                group_mul G (group_zpow G a m') (group_zpow G b n')
                ==> z = group_mul G (group_zpow G a (m' - m))
                                    (group_zpow G b (n' - n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m1 n1 m2 n2.
        group_mul G (group_mul G (group_zpow G (a:A) m1) (group_zpow G b n1))
                    (group_mul G (group_zpow G a m2) (group_zpow G b n2)) =
        group_mul G (group_zpow G a (m1 + m2)) (group_zpow G b (n1 + n2))`
  (LABEL_TAC "mul") THENL
   [REPEAT GEN_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW_ADD] THEN
    MATCH_MP_TAC ABELIAN_GROUP_MUL_MUL_SWAP THEN ASM_SIMP_TAC[GROUP_ZPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m n k.
        group_zpow G
          (group_mul G (group_zpow G (a:A) m) (group_zpow G b n)) k =
        group_mul G (group_zpow G a (m * k)) (group_zpow G b (n * k))`
  (LABEL_TAC "pow") THENL
   [REPEAT GEN_TAC THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_ZPOW; GROUP_ZPOW; GROUP_ZPOW_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m n.
        group_inv G
          (group_mul G (group_zpow G (a:A) m) (group_zpow G b n)) =
        group_mul G (group_zpow G a (--m)) (group_zpow G b (--n))`
  (LABEL_TAC "invr") THENL
   [REPEAT GEN_TAC THEN
    ASM_SIMP_TAC[GROUP_ZPOW_NEG; GROUP_INV_MUL; GROUP_ZPOW] THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_ZPOW];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_ZPOW_0; GROUP_ZPOW_1; GROUP_MUL_RID];
    ASM_SIMP_TAC[GROUP_ZPOW_0; GROUP_ZPOW_1; GROUP_MUL_LID];
    SIMP_TAC[GROUP_ZPOW_0; GROUP_MUL_LID; GROUP_ID];
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC
      STRIP_ASSUME_TAC)) THEN
    FIRST_ASSUM(fun th ->
      ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_ZPOW th) THEN
      MP_TAC(CONJUNCT2(GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM] th))) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th; GROUP_ZPOW]);
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`G:A group`; `group_zpow G (a:A) m1`; `group_zpow G (b:A) n1`;
      `group_zpow G (a:A) m2`; `group_zpow G (b:A) n2`]
     (GROUP_RULE
       `!G p q r s:A.
           p IN group_carrier G /\ q IN group_carrier G /\
           r IN group_carrier G /\ s IN group_carrier G
           ==> (group_mul G p q = group_mul G r s <=>
                group_mul G q (group_inv G s) =
                group_mul G (group_inv G p) r)`)) THEN
    ASM_SIMP_TAC[GROUP_ZPOW] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_ZPOW_SUB; group_div] THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_ZPOW];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[INT_SUB] THEN
    USE_THEN "mul" (fun th -> REWRITE_TAC[GSYM th]) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    USE_THEN "invr" (fun th -> REWRITE_TAC[GSYM th]) THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(GROUP_RULE
     `!G x y:A.
          x IN group_carrier G /\ y IN group_carrier G
          ==> group_mul G (group_mul G x y) (group_inv G y) = x`) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW]]);;

(* ------------------------------------------------------------------------- *)
(* The normalizer. ABELIAN_PAIR_ASSUME a b asl collects, from the            *)
(* assumptions of a goal, that the group is abelian and that a and b are in  *)
(* its carrier; ABELIAN_PAIR_NF ath eqs homs maps a word to the theorem      *)
(* |- word = a^m b^n (eqs: normal forms of further subterms; homs: the       *)
(* endomorphisms f as (f, |- group_homomorphism (G,G) f, |- f a = .. ,       *)
(* |- f b = ..)); the exponents are left unsimplified and are compared by    *)
(* INT_RING.                                                                 *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_PAIR_ASSUME (a:term) (b:term) (asl:(string * thm) list) =
  let ths = map snd asl in
  let ag = find (fun th -> match concl th with
                   Comb(Const("abelian_group",_),_) -> true
                 | _ -> false) ths in
  let gtm = rand(concl ag) in
  let mem x = find (fun th -> match concl th with
        Comb(Comb(Const("IN",_),y),Comb(Const("group_carrier",_),gg)) ->
            y = x && gg = gtm
      | _ -> false) ths in
  CONJ ag (CONJ (mem a) (mem b));;

let ABELIAN_PAIR_NF (ath:thm) (eqs:thm list)
                    (homs:(term * thm * thm * thm) list) =
  let pths = CONJUNCTS(MATCH_MP ABELIAN_GROUP_PAIR_WORDS ath) in
  let tha = el 0 pths and thb = el 1 pths and thi = el 2 pths
  and thmul = el 3 pths and thpow = el 4 pths and thinv = el 5 pths
  and thhom = el 6 pths in
  let a = lhand(concl tha) and b = lhand(concl thb)
  and i = lhand(concl thi) in
  let rec nf tm =
    try find (fun th -> lhand(concl th) = tm) eqs with Failure _ ->
    if tm = a then tha else if tm = b then thb else
    if tm = i then thi else
    match tm with
      Comb(Comb(Comb(Const("group_mul",_),_),x),y) ->
        MATCH_MP thmul (CONJ (nf x) (nf y))
    | Comb(Comb(Comb(Const("group_zpow",_),_),x),k) ->
        SPEC k (MATCH_MP thpow (nf x))
    | Comb(Comb(Const("group_inv",_),_),x) ->
        MATCH_MP thinv (nf x)
    | Comb(f,x) ->
        let (_,hth,fa,fb) = find (fun (f',_,_,_) -> f' = f) homs in
        MATCH_MP thhom (CONJ hth (CONJ (nf x) (CONJ fa fb)))
    | _ -> failwith "ABELIAN_PAIR_NF" in
  nf;;

let ABELIAN_PAIR_SOLVE (ath:thm) (zmem:thm) (th:thm) =
  let nf = ABELIAN_PAIR_NF ath [] [] in
  let l,r = dest_eq(concl th) in
  let gz,w = dest_comb l in
  let th1 = TRANS (SYM(AP_TERM gz (nf w))) (TRANS th (nf r)) in
  MATCH_MP (el 8 (CONJUNCTS(MATCH_MP ABELIAN_GROUP_PAIR_WORDS ath)))
           (CONJ zmem th1);;

let (ABELIAN_PAIR_EQ_TAC:(term->thm)->tactic) =
  fun nf (asl,w) ->
    let l,r = dest_eq w in
    let thl = nf l and thr = nf r in
    (MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC (rand(concl thl)) THEN
     CONJ_TAC THENL [ACCEPT_TAC thl; ALL_TAC] THEN
     MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC (rand(concl thr)) THEN
     CONJ_TAC THENL [ALL_TAC; ACCEPT_TAC(SYM thr)] THEN
     BINOP_TAC THEN AP_TERM_TAC THEN CONV_TAC INT_RING) (asl,w);;

(* The normalizer of words in x and c x for an endomorphism c with           *)
(* c(c x) x = (c x)^t: the goal has the assumptions abelian_group G,         *)
(* x IN group_carrier G, c x IN group_carrier G and, with the labels "hom",  *)
(* "zmem", "r1": group_homomorphism (G,G) c, c (c x) IN group_carrier G,     *)
(* group_mul G (c (c x)) x = group_zpow G (c x) t.                           *)

let ENDO_QUADRATIC_NF (ctm:term) (xtm:term) (asl:(string * thm) list) =
  let ath = ABELIAN_PAIR_ASSUME xtm (mk_comb(ctm,xtm)) asl in
  let pths = CONJUNCTS(MATCH_MP ABELIAN_GROUP_PAIR_WORDS ath) in
  let zz = ABELIAN_PAIR_SOLVE ath (assoc "zmem" asl) (assoc "r1" asl) in
  ABELIAN_PAIR_NF ath [] [ctm,assoc "hom" asl,el 1 pths,zz];;

(* ------------------------------------------------------------------------- *)
(* Endomorphisms of an abelian group. A linear combination [u] + [v] c of    *)
(* the identity and an endomorphism c is an endomorphism.                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_ENDO_ZPOW_LINCOMB_HOM = prove
 (`!G (c:A->A) u v.
        abelian_group G /\ group_homomorphism (G,G) c
        ==> group_homomorphism (G,G)
             (\x. group_mul G (group_zpow G x u) (group_zpow G (c x) v))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hom")) THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier G ==> (c:A->A) y IN group_carrier G`
  ASSUME_TAC THENL
   [USE_THEN "hom" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  USE_THEN "hom" (MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  DISCH_THEN(fun th ->
    ASM_SIMP_TAC[th; ABELIAN_GROUP_MUL_ZPOW; GROUP_MUL; GROUP_ZPOW]) THEN
  MATCH_MP_TAC ABELIAN_GROUP_MUL_MUL_SWAP THEN
  ASM_SIMP_TAC[GROUP_ZPOW]);;

(* Two tactics for goals on an endomorphism c of G with the labels "hom"     *)
(* (group_homomorphism (G,G) c) and "rel" (the relation c(c x) x = (c x)^t   *)
(* for all x): the carrier is kept by c (label "cg"); at a point x of the    *)
(* carrier, the assumptions of ENDO_QUADRATIC_NF.                            *)

let (ENDO_CARRIER_TAC:tactic) =
  SUBGOAL_THEN
   `!y. y IN group_carrier G ==> (c:A->A) y IN group_carrier G`
  (LABEL_TAC "cg") THENL
   [USE_THEN "hom" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC];;

let (ENDO_QUADRATIC_POINT_TAC:tactic) =
  SUBGOAL_THEN `(c:A->A) x IN group_carrier G` ASSUME_TAC THENL
   [USE_THEN "cg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(c:A->A) (c x) IN group_carrier G` (LABEL_TAC "zmem") THENL
   [USE_THEN "cg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "rel" (MP_TAC o SPEC `x:A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "r1")];;

(* ------------------------------------------------------------------------- *)
(* Cyclic subgroups. In a cyclic subgroup H of order N l there is q of       *)
(* order l such that the elements of H killed by l are the powers of q; an   *)
(* element of H killed by N is an l-th power in H; N l kills H.              *)
(* ------------------------------------------------------------------------- *)

let CYCLIC_SUBGROUP_ORDER_PART = prove
 (`!G (H:A->bool) N l.
        H subgroup_of G /\ cyclic_group (subgroup_generated G H) /\
        H HAS_SIZE (N * l) /\ ~(N = 0) /\ ~(l = 0)
        ==> ?q. q IN H /\ group_element_order G q = l /\
                {x | x IN H /\ group_pow G x l = group_id G} =
                group_carrier (subgroup_generated G {q}) /\
                (!w. w IN H /\ group_pow G w N = group_id G
                     ==> ?z. z IN H /\ w = group_pow G z l) /\
                (!x. x IN H ==> group_pow G x (N * l) = group_id G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(LABEL_TAC "hg" o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  UNDISCH_TAC `cyclic_group (subgroup_generated G (H:A->bool))` THEN
  REWRITE_TAC[CYCLIC_GROUP] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_ZPOW_SUBGROUP_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "hr1" (GEN `x:A` (fst(EQ_IMP_RULE(SPEC `x:A` th))))) THEN
  SUBGOAL_THEN `(r:A) IN group_carrier G` ASSUME_TAC THENL
   [USE_THEN "hg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!n. group_zpow G (r:A) n IN H` (LABEL_TAC "hr2") THENL
   [GEN_TAC THEN MATCH_MP_TAC IN_SUBGROUP_ZPOW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_element_order G (r:A) = N * l` ASSUME_TAC THENL
   [SUBGOAL_THEN `group_carrier(subgroup_generated G {r:A}) = H`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_BY_SING] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV] THEN
      X_GEN_TAC `x:A` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `n:int` SUBST1_TAC) THEN
        ASM_REWRITE_TAC[];
        USE_THEN "hr1" MATCH_ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `r:A`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(H:A->bool) HAS_SIZE N * l` THEN
    REWRITE_TAC[HAS_SIZE] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `q:A = group_pow G r N` THEN
  SUBGOAL_THEN `(q:A) IN H` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN MATCH_MP_TAC IN_SUBGROUP_POW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:A) IN group_carrier G` ASSUME_TAC THENL
   [USE_THEN "hg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `group_element_order G (q:A) = l` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN
    MP_TAC(ISPECL [`G:A group`; `r:A`; `N:num`] GROUP_ELEMENT_ORDER_POW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[DIV_MULT]];
    ALL_TAC] THEN
  EXISTS_TAC `q:A` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_BY_SING] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN USE_THEN "hr1" (MP_TAC o SPEC `x:A`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:int` SUBST_ALL_TAC) THEN
      UNDISCH_TAC `group_pow G (group_zpow G (r:A) j) l = group_id G` THEN
      ASM_SIMP_TAC[GSYM GROUP_NPOW; GSYM GROUP_ZPOW_MUL;
                   GROUP_ZPOW_EQ_ID] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
      ASM_SIMP_TAC[INT_DIVIDES_RMUL2_EQ; INT_OF_NUM_EQ] THEN
      REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `i:int` SUBST1_TAC) THEN
      EXISTS_TAC `i:int` THEN EXPAND_TAC "q" THEN
      ASM_SIMP_TAC[GROUP_ZPOW_MUL; GROUP_NPOW];
      DISCH_THEN(X_CHOOSE_THEN `i:int` SUBST1_TAC) THEN
      ASM_SIMP_TAC[IN_SUBGROUP_ZPOW; GSYM GROUP_NPOW; GSYM GROUP_ZPOW_MUL;
                   GROUP_ZPOW_EQ_ID] THEN
      SPEC_TAC(`&l:int`,`ll:int`) THEN CONV_TAC INTEGER_RULE];
    X_GEN_TAC `w:A` THEN STRIP_TAC THEN
    USE_THEN "hr1" (MP_TAC o SPEC `w:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:int` SUBST_ALL_TAC) THEN
    UNDISCH_TAC `group_pow G (group_zpow G (r:A) j) N = group_id G` THEN
    ASM_SIMP_TAC[GSYM GROUP_NPOW; GSYM GROUP_ZPOW_MUL; GROUP_ZPOW_EQ_ID] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(&l:int) divides j` MP_TAC THENL
     [POP_ASSUM MP_TAC THEN
      SUBGOAL_THEN `~(&N:int = &0)` MP_TAC THENL
       [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
      SPEC_TAC(`&N:int`,`nn:int`) THEN SPEC_TAC(`&l:int`,`ll:int`) THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:int` SUBST1_TAC) THEN
    EXISTS_TAC `group_zpow G (r:A) i` THEN
    ASM_SIMP_TAC[GSYM GROUP_ZPOW_MUL] THEN
    AP_TERM_TAC THEN CONV_TAC INT_RING;
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "hr1" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:int` SUBST1_TAC) THEN
    ASM_SIMP_TAC[GSYM GROUP_NPOW; GSYM GROUP_ZPOW_MUL; GROUP_ZPOW_EQ_ID] THEN
    CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The endomorphism that kills the part of order l. Let H be a cyclic        *)
(* subgroup of order N l (l prime) kept by an endomorphism c with            *)
(* c^2 - t c + 1 = 0, t in {0, 1, -1}. Then there are integers u, v with     *)
(* u^2 + t u v + v^2 = l such that b = [u] + [v] c kills the elements of H   *)
(* of order dividing l (the powers of an element q of order l) and maps H    *)
(* onto its l-th powers; z^2 - (2 u + t v) z + l has no integer root.        *)
(* ------------------------------------------------------------------------- *)

let GROUP_ENDO_QUADRATIC_CYCLIC_KILL = prove
 (`!G (H:A->bool) (c:A->A) N l t.
        abelian_group G /\ H subgroup_of G /\
        cyclic_group (subgroup_generated G H) /\ H HAS_SIZE (N * l) /\
        ~(N = 0) /\ prime l /\
        group_homomorphism (G,G) c /\ (!x. x IN H ==> c x IN H) /\
        (t = &0 \/ t = &1 \/ t = -- &1) /\
        (!x. x IN group_carrier G
             ==> group_mul G (c (c x)) x = group_zpow G (c x) t)
        ==> ?u v q.
              u * u + t * u * v + v * v = &l /\
              (!z:int. ~(z pow 2 - (&2 * u + t * v) * z + &l = &0)) /\
              q IN H /\ group_element_order G q = l /\
              {x | x IN H /\ group_pow G x l = group_id G} =
              group_carrier (subgroup_generated G {q}) /\
              group_mul G (group_zpow G q u) (group_zpow G (c q) v) =
              group_id G /\
              IMAGE (\x. group_mul G (group_zpow G x u)
                                     (group_zpow G (c x) v)) H =
              IMAGE (\x. group_pow G x l) H`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2 (LABEL_TAC "keep")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel")))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(LABEL_TAC "hg" o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ENDO_CARRIER_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `H:A->bool`; `N:num`; `l:num`]
    CYCLIC_SUBGROUP_ORDER_PART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "gl")
   (CONJUNCTS_THEN2 (LABEL_TAC "lpow") (LABEL_TAC "tors")))))) THEN
  SUBGOAL_THEN `(q:A) IN group_carrier G` ASSUME_TAC THENL
   [USE_THEN "hg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(c:A->A) q IN H` ASSUME_TAC THENL
   [USE_THEN "keep" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(c:A->A) q IN group_carrier G` ASSUME_TAC THENL
   [USE_THEN "cg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `group_pow G (q:A) l = group_id G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW_EQ_ID; DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `?a:int. (c:A->A) q = group_zpow G q a`
  (X_CHOOSE_THEN `a:int` (LABEL_TAC "cq")) THENL
   [SUBGOAL_THEN
     `(c:A->A) q IN {x | x IN H /\ group_pow G x l = group_id G}`
    MP_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "hom" (fun th -> MP_TAC(SPECL [`q:A`; `l:num`]
        (MATCH_MP GROUP_HOMOMORPHISM_POW th))) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "hom" (ACCEPT_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID);
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_BY_SING] THEN
      REWRITE_TAC[IN_ELIM_THM; IN_UNIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&l:int) divides (a * a - t * a + &1)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_zpow G (q:A) (a * a + &1) = group_zpow G q (a * t)`
    MP_TAC THENL
     [USE_THEN "rel" (MP_TAC o SPEC `q:A`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "cq" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "hom" (fun th -> USE_THEN "cq" (fun cq ->
        ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_ZPOW th; cq;
                     GROUP_ZPOW_ADD; GROUP_ZPOW_1; GROUP_ZPOW_MUL]));
      ASM_SIMP_TAC[GROUP_ZPOW_EQ_ALT] THEN
      SPEC_TAC(`&l:int`,`ll:int`) THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t:int`; `a:int`; `l:num`] INT_UNIT_NORM_FORM_REPRESENTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `group_mul G (group_zpow G (q:A) u) (group_zpow G ((c:A->A) q) v) =
    group_id G`
  ASSUME_TAC THENL
   [USE_THEN "cq" SUBST1_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_ZPOW_MUL; GSYM GROUP_ZPOW_ADD;
                 GROUP_ZPOW_EQ_ID] THEN
    UNDISCH_TAC `(&l:int) divides (u + v * a)` THEN
    SPEC_TAC(`&l:int`,`ll:int`) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REMOVE_THEN "cq" (K ALL_TAC) THEN
  SUBGOAL_THEN `!z:int. ~(z pow 2 - (&2 * u + t * v) * z + &l = &0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?w:int. w * w + (&4 - t * t) * (v * v) = &0`
    (X_CHOOSE_TAC `w:int`) THENL
     [EXISTS_TAC `&2 * z - (&2 * u + t * v):int` THEN
      MAP_EVERY UNDISCH_TAC
       [`z pow 2 - (&2 * u + t * v) * z + &l = &0:int`;
        `u * u + t * u * v + v * v = &l:int`] THEN
      CONV_TAC INT_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `v * v = &0:int` MP_TAC THENL
     [MP_TAC(SPEC `w:int` INT_LE_SQUARE) THEN
      MP_TAC(SPEC `v:int` INT_LE_SQUARE) THEN
      UNDISCH_TAC `w * w + (&4 - t * t) * (v * v) = &0:int` THEN
      UNDISCH_TAC `t = &0 \/ t = &1 \/ t = -- &1:int` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      REWRITE_TAC[INT_ENTIRE] THEN DISCH_TAC] THEN
    UNDISCH_TAC `u * u + t * u * v + v * v = &l:int` THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO; INT_ADD_RID] THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
      (SPEC `u:int` INT_IMAGE) THEN
    REWRITE_TAC[INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG; INT_OF_NUM_MUL;
                INT_OF_NUM_EQ] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    UNDISCH_TAC `prime(m * m)` THEN
    REWRITE_TAC[GSYM EXP_2; PRIME_EXP; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (G,G)
     (\x:A. group_mul G (group_zpow G x u) (group_zpow G ((c:A->A) x) v))`
  (LABEL_TAC "homb") THENL
   [MATCH_MP_TAC GROUP_ENDO_ZPOW_LINCOMB_HOM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\x:A. group_mul G (group_zpow G x u)
                             (group_zpow G ((c:A->A) x) v)) H =
    IMAGE (\x. group_pow G x l) H`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    CONJ_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    (SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
      [USE_THEN "hg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
       ALL_TAC]) THEN
    (SUBGOAL_THEN `(c:A->A) x IN H` ASSUME_TAC THENL
      [USE_THEN "keep" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
       ALL_TAC]) THENL
     [USE_THEN "lpow" (MP_TAC o SPEC
       `group_mul G (group_zpow G (x:A) u)
                    (group_zpow G ((c:A->A) x) v)`) THEN
      ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_ZPOW]; ALL_TAC] THEN
      SUBGOAL_THEN `?i:int. group_pow G (x:A) N = group_zpow G q i`
      (X_CHOOSE_TAC `i:int`) THENL
       [SUBGOAL_THEN
         `group_pow G (x:A) N IN
          {x | x IN H /\ group_pow G x l = group_id G}`
        MP_TAC THENL
         [REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
           [MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[];
            ASM_SIMP_TAC[GSYM GROUP_POW_MUL]];
          ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_BY_SING] THEN
          REWRITE_TAC[IN_ELIM_THM; IN_UNIV]];
        ALL_TAC] THEN
      USE_THEN "homb" (MP_TAC o SPECL [`x:A`; `N:num`] o
        MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM SUBST1_TAC THEN
      USE_THEN "homb" (MP_TAC o SPECL [`q:A`; `i:int`] o
        MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[GROUP_ZPOW_ID];
      EXISTS_TAC
       `group_mul G (group_zpow G (x:A) (&2 * u + t * v))
          (group_inv G
            (group_mul G (group_zpow G x u)
                         (group_zpow G ((c:A->A) x) v)))` THEN
      CONJ_TAC THENL
       [ALL_TAC;
        MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC IN_SUBGROUP_ZPOW THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
          CONJ_TAC THEN MATCH_MP_TAC IN_SUBGROUP_ZPOW THEN
          ASM_REWRITE_TAC[]]] THEN
      REWRITE_TAC[GSYM GROUP_NPOW] THEN
      SUBST1_TAC(SYM(ASSUME `u * u + t * u * v + v * v = &l:int`)) THEN
      CONV_TAC SYM_CONV THEN ENDO_QUADRATIC_POINT_TAC THEN
      W(fun (asl,w) ->
        ABELIAN_PAIR_EQ_TAC(ENDO_QUADRATIC_NF `c:A->A` `x:A` asl))];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`u:int`; `v:int`; `q:A`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Elliptic curves. An automorphism c other than the identity and the        *)
(* negation satisfies c^2 - t c + 1 = 0 with t in {0, 1, -1}.                *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_QUADRATIC_RELATION = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 c.
        algebraically_closed_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        c IN ec_aut (k,a1,a2,a3,a4,a6) /\
        ~(c = (ring_1 k,ring_0 k,ring_0 k,ring_0 k)) /\
        ~(c = (ring_neg k (ring_1 k),ring_0 k,ring_neg k a1,ring_neg k a3))
        ==> ?t. (t = &0 \/ t = &1 \/ t = -- &1) /\
                !P. P IN ec_points (k,a1,a2,a3,a4,a6)
                    ==> ec_add (k,a1,a2,a3,a4,a6)
                          (ec_cov_point k c (ec_cov_point k c P)) P =
                        group_zpow (ec_group (k,a1,a2,a3,a4,a6))
                          (ec_cov_point k c P) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `c:A#A#A#A`] EC_AUT_CHAR_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t:int` THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  MP_TAC(ISPECL [`t:int`; `&2:int`] INT_LE_SQUARE_ABS) THEN
  CONV_TAC(LAND_CONV INT_REDUCE_CONV) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`~(t:int = &2)`; `~(t:int = -- &2)`] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The quotient by the part of order l of a cyclic subgroup kept by c.       *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_CYCLIC_SUBGROUP_QUOTIENT_ISOMORPHISM = prove
 (`!(k:A ring) N l a1 a2 a3 a4 a6 H c.
     algebraically_closed_field k /\ ~(N = 0) /\ prime l /\
     ~(ring_of_num k (N * l) = ring_0 k) /\
     a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
     a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
     ~(ec_disc (k,a1,a2,a3,a4,a6) = ring_0 k) /\
     H subgroup_of ec_group (k,a1,a2,a3,a4,a6) /\
     cyclic_group (subgroup_generated (ec_group (k,a1,a2,a3,a4,a6)) H) /\
     H HAS_SIZE (N * l) /\
     c IN ec_aut (k,a1,a2,a3,a4,a6) /\
     IMAGE (ec_cov_point k c) H = H /\
     ~(c = (ring_1 k,ring_0 k,ring_0 k,ring_0 k)) /\
     ~(c = (ring_neg k (ring_1 k),ring_0 k,ring_neg k a1,ring_neg k a3))
     ==> ?g. g IN ec_covs k /\
             ec_cov
              (ec_velu (k,a1,a2,a3,a4,a6)
                {P | P IN H /\
                     group_pow (ec_group (k,a1,a2,a3,a4,a6)) P l = NONE}) g =
             (k,a1,a2,a3,a4,a6) /\
             IMAGE (ec_cov_point k g)
              (IMAGE
                (ec_velu_map (k,a1,a2,a3,a4,a6)
                  {P | P IN H /\
                       group_pow (ec_group (k,a1,a2,a3,a4,a6)) P l = NONE})
                H) =
             IMAGE (\P. group_pow (ec_group (k,a1,a2,a3,a4,a6)) P l) H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `c:A#A#A#A`] EC_AUT_QUADRATIC_RELATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `abelian_group (ec_group(k:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABELIAN_EC_GROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ec_group(k:A ring,a1,a2,a3,a4,a6),ec_group(k,a1,a2,a3,a4,a6))
     (ec_cov_point k c)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `c:A#A#A#A`] EC_AUT_POINTS) THEN
    ASM_REWRITE_TAC[group_automorphism] THEN
    SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  UNDISCH_TAC `IMAGE (ec_cov_point (k:A ring) c) H = H` THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP (SET_RULE
   `!(f:(A#A)option->(A#A)option) s.
        IMAGE f s = s ==> !x. x IN s ==> f x IN s`)) THEN
  MP_TAC(ISPECL
   [`ec_group(k:A ring,a1,a2,a3,a4,a6)`; `H:(A#A)option->bool`;
    `ec_cov_point (k:A ring) c`; `N:num`; `l:num`; `t:int`]
   GROUP_ENDO_QUADRATIC_CYCLIC_KILL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int`
    (X_CHOOSE_THEN `q:(A#A)option` MP_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "gl") (CONJUNCTS_THEN2 (LABEL_TAC "kq")
     (LABEL_TAC "img"))))))) THEN
  SUBGOAL_THEN
   `!x. x IN H ==> x IN ec_points(k:A ring,a1,a2,a3,a4,a6)`
  (LABEL_TAC "hp") THENL
   [MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`;
                   `H:(A#A)option->bool`] SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (k:A ring) l = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(ring_of_num (k:A ring) (N * l) = ring_0 k)` THEN
    ASM_SIMP_TAC[RING_OF_NUM_MUL; RING_MUL_RZERO; RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `c:A#A#A#A`; `t:int`; `u:int`; `v:int`]
    EC_AUT_COMBINATION_VELU) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INT_OF_NUM]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:(A#A)option->bool`
   (X_CHOOSE_THEN `g:A#A#A#A`
    (CONJUNCTS_THEN2 (LABEL_TAC "kdef" o SYM)
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fac"))))))))) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(q:(A#A)option) IN K` ASSUME_TAC THENL
   [USE_THEN "kdef" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [USE_THEN "hp" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "kq" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "gl" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated (ec_group (k:A ring,a1,a2,a3,a4,a6)) {q}) = K`
  (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[SING_SUBSET];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`; `q:(A#A)option`]
        CARD_CYCLIC_SUBGROUP_ORDER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `K:(A#A)option->bool` THEN ASM_REWRITE_TAC[];
        USE_THEN "hp" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  EXISTS_TAC `g:A#A#A#A` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "img" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:(A#A)option. x IN s ==> (f:(A#A)option->(A#A)option) x = h x)
    ==> IMAGE f s = IMAGE h s`) THEN
  X_GEN_TAC `P:(A#A)option` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  USE_THEN "fac" MATCH_MP_TAC THEN USE_THEN "hp" MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ec_aut_cyclic_quotient_saved_interface;;
type_invention_error := mg_ec_aut_cyclic_quotient_saved_tie;;
