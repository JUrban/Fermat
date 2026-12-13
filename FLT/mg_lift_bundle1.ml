(* ========================================================================= *)
(* Lifting torsion line bundles on a two-chart model, part 1: the general    *)
(* algebra.                                                                  *)
(*                                                                           *)
(* The setting of parts 1 and 2 is a field f with a ring homomorphism        *)
(* h : r -> f, an element pi of r with p = h pi, and three subrings          *)
(* a1, a2 inside a12 of f with j in a1, w in a2, j w = 1 and                 *)
(* a12 = a1[1/j] = a2[1/w] (the two charts of a model of a curve over r and  *)
(* their overlap). A line bundle on the model is a pair of invertible        *)
(* submodules n1 (over a1) and n2 (over a2) of f with the same span over     *)
(* a12; it is carried with its inverse (n1',n2'). Part 2 proves: if r is     *)
(* pi-adically complete and noetherian, n is a unit of r, the charts are     *)
(* finite over r[j] and r[w], w is a nonzerodivisor on a2 / p a2 and the     *)
(* modules of sections {x in a1 | w^d x in a2} are finite over r, then every *)
(* bundle that is trivial modulo p is, up to a factor of f, the inverse of   *)
(* the n-th power of a bundle that is trivial modulo p (LIFT_BUNDLE_CORE).   *)
(*                                                                           *)
(* This file: section 1 general lemmas (spans in a ring: the determinant     *)
(* trick and Nakayama's lemma in span form, completeness of finite spans     *)
(* over a complete ring, binomial and power congruences); section 2 the      *)
(* notions (ring_submodule, ring_setpow, chart_invertible, lift_bundle,      *)
(* lift_triv); section 3 the lemmas on the two charts that use no            *)
(* completeness (vanishing of H^1 after a twist, dual gluing, the            *)
(* determinant trick over r[j], finiteness of quotients of the second        *)
(* chart).                                                                   *)
(* ========================================================================= *)

let mg_lift_bundle1_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/fieldtheory.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;

let mg_lift_bundle1_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Two proof tools. LFT_MEM_TAC proves a membership goal by backchaining     *)
(* through the assumptions (inclusions and closure rules) and the closure    *)
(* rules of ring carriers and spans, to depth 12, remembering the goals      *)
(* that failed (the rules may have cycles) and trying only the assumptions   *)
(* about the set of the goal; LFT_RING_TAC proves an equation in a           *)
(* ring from the equational assumptions of its type, treating the terms      *)
(* that are not ring operations as atoms and proving that they are in the    *)
(* carrier by LFT_MEM_TAC.                                                   *)
(* ------------------------------------------------------------------------- *)

let LFT_MEM_DEPTH =
  let t_add = MATCH_MP_TAC RING_ADD and t_mul = MATCH_MP_TAC RING_MUL
  and t_sub = MATCH_MP_TAC RING_SUB and t_neg = MATCH_MP_TAC RING_NEG
  and t_pow = MATCH_MP_TAC RING_POW
  and t_sadd = MATCH_MP_TAC RING_SPAN_ADD
  and t_smul = MATCH_MP_TAC RING_SPAN_MUL
  and a_0 = MATCH_ACCEPT_TAC RING_0 and a_1 = MATCH_ACCEPT_TAC RING_1
  and a_num = MATCH_ACCEPT_TAC RING_OF_NUM
  and a_s0 = MATCH_ACCEPT_TAC RING_SPAN_0 in
  let is_mem tm =
    is_comb tm && is_comb(rator tm) && is_const(rator(rator tm)) &&
    fst(dest_const(rator(rator tm))) = "IN" in
  fun (n0:int) ((asl0,w0) as gl) ->
    let failed = ref ([] : (term * int) list) in
    let ths = map snd asl0 in
    let facts = mapfilter (fun th ->
      let bod = snd(strip_forall(concl th)) in
      if is_mem bod
      then (term_match (frees(concl th)) (rand bod),MATCH_ACCEPT_TAC th)
      else failwith "") ths
    and rules = mapfilter (fun th ->
      let con = snd(dest_imp(snd(strip_forall(concl th)))) in
      if is_mem con
      then (term_match (frees(concl th)) (rand con),MATCH_MP_TAC th)
      else failwith "") ths in
    let rec aux n : tactic = fun (asl,w as g) ->
      if n <= 0 then failwith "LFT_MEM_DEPTH" else
      if not(is_mem w) then FIRST_ASSUM MATCH_ACCEPT_TAC g else
      if exists (fun (t,d) -> d >= n && aconv t w) !failed
      then failwith "LFT_MEM_DEPTH" else
      let s = rand w in
      try
       (try tryfind (fun (mt,tac) ->
              if can mt s then tac g else failwith "") facts
        with Failure _ ->
         (a_0 ORELSE a_1 ORELSE a_num ORELSE a_s0 ORELSE
          (t_add THEN CONJ_TAC THEN aux (n - 1)) ORELSE
          (t_mul THEN CONJ_TAC THEN aux (n - 1)) ORELSE
          (t_sub THEN CONJ_TAC THEN aux (n - 1)) ORELSE
          (t_neg THEN aux (n - 1)) ORELSE
          (t_pow THEN aux (n - 1)) ORELSE
          (t_sadd THEN CONJ_TAC THEN aux (n - 1)) ORELSE
          (t_smul THEN REPEAT CONJ_TAC THEN aux (n - 1)) ORELSE
          (fun g' -> tryfind (fun (mt,tac) ->
              if can mt s
              then (tac THEN REPEAT CONJ_TAC THEN aux (n - 1)) g'
              else failwith "") rules)) g)
      with Failure _ ->
        (failed := (w,n) :: !failed; failwith "LFT_MEM_DEPTH") in
    aux n0 gl;;

let LFT_MEM_TAC : tactic = LFT_MEM_DEPTH 12;;

let LFT_RING_WITH (eqs:thm list) : tactic = fun (asl,w as g) ->
  let ty = type_of(lhs w) in
  let ops = ["ring_add"; "ring_mul"; "ring_neg"; "ring_sub"] in
  let rec atoms tm acc =
    if type_of tm <> ty then acc else
    match strip_comb tm with
      Const(c,_),args when mem c ops -> itlist atoms args acc
    | Const("ring_0",_),[_] -> acc
    | Const("ring_1",_),[_] -> acc
    | Const("ring_pow",_),[_;x;n] when is_numeral n -> atoms x acc
    | Const("ring_of_num",_),[_;n] when is_numeral n -> acc
    | _ -> if is_var tm then acc else insert tm acc in
  let fm = itlist (fun th t -> mk_imp(concl th,t)) eqs w in
  let eqtms = w :: map concl eqs in
  let ats = itlist (fun e acc -> atoms (lhs e) (atoms (rhs e) acc))
                   eqtms [] in
  let vs = map (fun t -> genvar ty) ats in
  let th = RING_RULE (subst (zip vs ats) fm) in
  let th' = INST (zip ats vs) th in
  if aconv (concl th') fm then
    (MAP_EVERY MP_TAC (rev eqs) THEN ACCEPT_TAC th') g
  else
    let ant = lhand(concl th') in
    (SUBGOAL_THEN ant (fun cth ->
       MAP_EVERY MP_TAC (rev eqs) THEN ACCEPT_TAC (MP th' cth)) THEN
     REPEAT CONJ_TAC THEN LFT_MEM_TAC) g;;

let LFT_RING_TAC : tactic = fun (asl,w as g) ->
  let ty = type_of(lhs w) in
  let eqs = filter (fun th -> let c = concl th in
                              is_eq c && type_of(lhs c) = ty) (map snd asl) in
  (LFT_RING_WITH [] ORELSE LFT_RING_WITH eqs) g;;

(* ========================================================================= *)
(* Section 1: general lemmas.                                                *)
(* ========================================================================= *)

(* The closure rules of a subring and of a homomorphism, in the form that    *)
(* LFT_MEM_TAC uses (STRIP_ASSUME_TAC o MATCH_MP).                           *)
let SUBRING_CLOSURE_RULES = prove
 (`!(f:B ring) s.
        s subring_of f
        ==> (!x. x IN s ==> x IN ring_carrier f) /\
            ring_0 f IN s /\ ring_1 f IN s /\
            (!x. x IN s ==> ring_neg f x IN s) /\
            (!x y. x IN s /\ y IN s ==> ring_add f x y IN s) /\
            (!x y. x IN s /\ y IN s ==> ring_sub f x y IN s) /\
            (!x y. x IN s /\ y IN s ==> ring_mul f x y IN s) /\
            (!x k. x IN s ==> ring_pow f x k IN s) /\
            (!k. ring_of_num f k IN s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1; IN_SUBRING_NEG; IN_SUBRING_ADD;
               IN_SUBRING_SUB; IN_SUBRING_MUL; IN_SUBRING_POW] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_of_num; IN_SUBRING_0; IN_SUBRING_1; IN_SUBRING_ADD]);;

let RING_HOMOMORPHISM_RULES = prove
 (`!r f (h:A->B).
        ring_homomorphism (r,f) h
        ==> (!a. a IN ring_carrier r ==> h a IN ring_carrier f) /\
            h (ring_0 r) = ring_0 f /\ h (ring_1 r) = ring_1 f /\
            (!x. x IN ring_carrier r
                 ==> h (ring_neg r x) = ring_neg f (h x)) /\
            (!x y. x IN ring_carrier r /\ y IN ring_carrier r
                   ==> h (ring_add r x y) = ring_add f (h x) (h y)) /\
            (!x y. x IN ring_carrier r /\ y IN ring_carrier r
                   ==> h (ring_mul r x y) = ring_mul f (h x) (h y)) /\
            (!x m. x IN ring_carrier r
                   ==> ring_pow f (h x) m = h (ring_pow r x m))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_0;
                RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
                RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
                RING_HOMOMORPHISM_POW]);;

(* (a + b)^(n+1) = a^(n+1) + (n+1) a^n b modulo b^2, inside a subring.      *)
let RING_BINOMIAL_LINEAR_SUBRING = prove
 (`!(f:B ring) s a b n.
        s subring_of f /\ a IN s /\ b IN s
        ==> ?c. c IN s /\
                ring_pow f (ring_add f a b) (SUC n) =
                ring_add f
                 (ring_add f (ring_pow f a (SUC n))
                   (ring_mul f
                     (ring_mul f (ring_of_num f (SUC n)) (ring_pow f a n)) b))
                 (ring_mul f (ring_mul f b b) c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN MATCH_MP_TAC num_INDUCTION THEN
  REWRITE_TAC[ring_pow; ring_of_num] THEN CONJ_TAC THENL
   [EXISTS_TAC `ring_0 f:B` THEN CONJ_TAC THENL
     [LFT_MEM_TAC; LFT_RING_WITH []];
    X_GEN_TAC `n:num` THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `ring_add f
       (ring_add f (ring_mul f a c)
         (ring_mul f (ring_add f (ring_of_num f n) (ring_1 f))
                     (ring_pow f a n)))
       (ring_mul f b c):B` THEN
    CONJ_TAC THENL [LFT_MEM_TAC; LFT_RING_TAC]]);;

(* a = b modulo q s ==> a^i = b^i modulo q s, inside a subring.              *)
let RING_POW_CONG_SUBRING = prove
 (`!(f:B ring) s q a b c i.
        s subring_of f /\ q IN s /\ a IN s /\ b IN s /\ c IN s /\
        a = ring_add f b (ring_mul f q c)
        ==> ?d. d IN s /\
                ring_pow f a i =
                ring_add f (ring_pow f b i) (ring_mul f q d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  SPEC_TAC(`i:num`,`i:num`) THEN MATCH_MP_TAC num_INDUCTION THEN
  REWRITE_TAC[ring_pow] THEN CONJ_TAC THENL
   [EXISTS_TAC `ring_0 f:B` THEN CONJ_TAC THENL
     [LFT_MEM_TAC; LFT_RING_WITH []];
    X_GEN_TAC `i:num` THEN
    DISCH_THEN(X_CHOOSE_THEN `d:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `ring_add f
       (ring_add f (ring_mul f c (ring_pow f b i)) (ring_mul f b d))
       (ring_mul f q (ring_mul f c d)):B` THEN
    CONJ_TAC THENL [LFT_MEM_TAC; LFT_RING_TAC]]);;

(* 1 = a + p c ==> 1 = a u + p^k v for every k, inside a subring.            *)
let RING_COMAXIMAL_POW_SUBRING = prove
 (`!(f:B ring) s p a c k.
        s subring_of f /\ p IN s /\ a IN s /\ c IN s /\
        ring_1 f = ring_add f a (ring_mul f p c)
        ==> ?u v. u IN s /\ v IN s /\
                  ring_1 f = ring_add f (ring_mul f a u)
                                        (ring_mul f (ring_pow f p k) v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  SPEC_TAC(`k:num`,`k:num`) THEN MATCH_MP_TAC num_INDUCTION THEN
  REWRITE_TAC[ring_pow] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `ring_1 f:B`] THEN
    REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
    X_GEN_TAC `k:num` THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `v:B`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_add f u (ring_mul f (ring_pow f p k) v):B`;
      `ring_mul f v c:B`] THEN
    REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_TAC]]);;

(* The span of x INSERT t.                                                   *)
let RING_SPAN_INSERT_MEM = prove
 (`!r f (h:A->B) x t z.
        ring_homomorphism (r,f) h /\ x IN ring_carrier f
        ==> (z IN ring_span (r,f) h (x INSERT t) <=>
             ?c y. c IN ring_carrier r /\ y IN ring_span (r,f) h t /\
                   z = ring_add f (ring_mul f (h c) x) y)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
   [SET_RULE `(x:B) INSERT t = {x} UNION t`] THEN
  ASM_SIMP_TAC[RING_SPAN_UNION; RING_SPAN_SING] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Limits of pi-adic Cauchy sequences, in the elementary form used here:     *)
(* u(k+1) = u(k) + pi^(k+1) c has a limit a = u(k) + pi^(k+1) c'. A finite   *)
(* span over such a ring has the same property (RING_SPAN_ADIC_LIMIT).       *)
(* ------------------------------------------------------------------------- *)

let ring_adic_limits = new_definition
 `ring_adic_limits (r:A ring) (pu:A) <=>
        !u. (!k. u k IN ring_carrier r) /\
            (!k. ?c. c IN ring_carrier r /\
                     u (SUC k) =
                     ring_add r (u k) (ring_mul r (ring_pow r pu (SUC k)) c))
            ==> ?a. a IN ring_carrier r /\
                    !k. ?c. c IN ring_carrier r /\
                            a = ring_add r (u k)
                                  (ring_mul r (ring_pow r pu (SUC k)) c)`;;

let RING_SPAN_ADIC_LIMIT = prove
 (`!r f (h:A->B) pu t.
        ring_homomorphism (r,f) h /\ pu IN ring_carrier r /\
        ring_adic_limits r pu /\ FINITE t /\ t SUBSET ring_carrier f
        ==> !xq. (!k. xq k IN ring_span (r,f) h t) /\
                 (!k. ?y. y IN ring_span (r,f) h t /\
                          xq (SUC k) =
                          ring_add f (xq k)
                           (ring_mul f (ring_pow f (h pu) (SUC k)) y))
                 ==> ?s. s IN ring_span (r,f) h t /\
                         !k. ?y. y IN ring_span (r,f) h t /\
                                 s = ring_add f (xq k)
                                      (ring_mul f (ring_pow f (h pu) (SUC k))
                                                  y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "cpl" o REWRITE_RULE[ring_adic_limits])
       MP_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  SUBGOAL_THEN `!m. ring_pow f ((h:A->B) pu) m = h (ring_pow r pu m)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`t:B->bool`,`t:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_SPAN_EMPTY; IN_SING; EMPTY_SUBSET; UNWIND_THM2] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN LFT_RING_WITH [];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `t:B->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") (K ALL_TAC)) THEN
  STRIP_TAC THEN
  REMOVE_THEN "ih" (fun th -> FIRST_ASSUM(LABEL_TAC "ih" o MATCH_MP th)) THEN
  ASSUME_TAC(REWRITE_RULE[SUBSET]
   (ISPECL [`h:A->B`; `r:A ring`; `f:B ring`; `t:B->bool`]
           RING_SPAN_SUBSET)) THEN
  X_GEN_TAC `xq:num->B` THEN ASM_SIMP_TAC[RING_SPAN_INSERT_MEM] THEN
  DISCH_THEN(LABEL_TAC "in") THEN DISCH_THEN(LABEL_TAC "cau") THEN
  SUBGOAL_THEN
   `?d z. (!k. d k IN ring_carrier r) /\
          (!k. z k IN ring_span (r,f) (h:A->B) t) /\
          (!k. (xq:num->B) (SUC k) =
               ring_add f (xq k)
                (ring_mul f (h (ring_pow r pu (SUC k)))
                  (ring_add f (ring_mul f (h (d k)) x) (z k))))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM FORALL_AND_THM; GSYM SKOLEM_THM] THEN
    USE_THEN "cau" MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "in" (MP_TAC o SPEC `0`) THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:A` (X_CHOOSE_THEN `y0:B`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`c0:A`;
    `\(v:A) (m:num).
       ring_add r v (ring_mul r (ring_pow r pu (SUC m)) ((d:num->A) m))`]
   num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cq:num->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`y0:B`;
    `\(v:B) (m:num).
       ring_add f v
        (ring_mul f ((h:A->B) (ring_pow r pu (SUC m))) ((z:num->B) m))`]
   num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `yq:num->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!k. cq k IN ring_carrier r /\
        yq k IN ring_span (r,f) (h:A->B) t /\
        (xq:num->B) k = ring_add f (ring_mul f (h (cq k)) x) (yq k)`
  (STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM]) THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[]; POP_ASSUM STRIP_ASSUME_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN LFT_RING_WITH [];
    ALL_TAC] THEN
  REMOVE_THEN "cpl" (MP_TAC o SPEC `cq:num->A`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:num` THEN
    EXISTS_TAC `(d:num->A) k` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "alim"))) THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `yq:num->B`) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `k:num` THEN EXISTS_TAC `(z:num->B) k` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s':B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "slim"))) THEN
  EXISTS_TAC `ring_add f (ring_mul f ((h:A->B) a) x) s'` THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`a:A`; `s':B`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN
  REMOVE_THEN "alim" (MP_TAC o SPEC `k:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "slim" (MP_TAC o SPEC `k:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_add f (ring_mul f ((h:A->B) b) x) y1` THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`b:A`; `y1:B`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
  LFT_RING_WITH []);;

(* ------------------------------------------------------------------------- *)
(* The determinant trick and Nakayama's lemma for spans in a ring.           *)
(* ------------------------------------------------------------------------- *)

let RING_SPAN_DETERMINANT_TRICK = prove
 (`!r f (h:A->B) i e b.
        ring_homomorphism (r,f) h /\ ring_ideal r i /\
        FINITE e /\ e SUBSET ring_carrier f /\
        b SUBSET ring_carrier f /\ ring_0 f IN b /\
        (!x y. x IN b /\ y IN b ==> ring_add f x y IN b) /\
        (!c x. c IN ring_carrier r /\ x IN b ==> ring_mul f (h c) x IN b) /\
        (!x. x IN ring_span (r,f) h e
             ==> ?y z. y IN b /\
                       z IN ring_span (r,f) h
                             {ring_mul f (h c) v | c,v |
                              c IN i /\ v IN ring_span (r,f) h e} /\
                       x = ring_add f y z)
        ==> ?a. a IN ring_carrier r /\ ring_sub r a (ring_1 r) IN i /\
                !x. x IN ring_span (r,f) h e ==> ring_mul f (h a) x IN b`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  SUBGOAL_THEN `!x:B. x IN b ==> x IN ring_carrier f` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN b ==> ring_neg f x IN b` ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_neg f x = ring_mul f ((h:A->B) (ring_neg r (ring_1 r))) x`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_1] THEN LFT_RING_WITH [];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG; RING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. module_span r
         (ring_additive_group (f:B ring),
          (\(a:A) (x:B). ring_mul f ((h:A->B) a) x)) s =
        ring_span (r,f) h s`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM MODULE_SPAN_ALGEBRA_MODULE] THEN
    REWRITE_TAC[algebra_module];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group (f:B ring)`;
                 `\(a:A) (x:B). ring_mul f ((h:A->B) a) x`;
                 `i:A->bool`; `e:B->bool`; `b:B->bool`]
        MODULE_DETERMINANT_TRICK_RELATIVE) THEN
  ASM_REWRITE_TAC[submodule; subgroup_of; module_ideal_product;
                  group_setmul; RING_ADDITIVE_GROUP; SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`] MODULE_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[algebra_module] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[GSYM CONJ_ASSOC] THEN ASM SET_TAC[]);;

let RING_SPAN_NAKAYAMA = prove
 (`!r f (h:A->B) pu e b q.
        ring_homomorphism (r,f) h /\ pu IN ring_carrier r /\
        (!c. c IN ring_carrier r
             ==> ring_unit r (ring_add r (ring_1 r) (ring_mul r pu c))) /\
        FINITE e /\ e SUBSET ring_carrier f /\
        b SUBSET ring_carrier f /\ ring_0 f IN b /\
        (!x y. x IN b /\ y IN b ==> ring_add f x y IN b) /\
        (!c x. c IN ring_carrier r /\ x IN b ==> ring_mul f (h c) x IN b) /\
        (!x. x IN q <=> ?y z. y IN b /\ z IN ring_span (r,f) h e /\
                              x = ring_add f y z) /\
        (!x. x IN q ==> ?y z. y IN b /\ z IN q /\
                              x = ring_add f y (ring_mul f (h pu) z))
        ==> q SUBSET b`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  SUBGOAL_THEN `!x:B. x IN b ==> x IN ring_carrier f` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASSUME_TAC(REWRITE_RULE[SUBSET]
   (ISPECL [`h:A->B`; `r:A ring`; `f:B ring`; `e:B->bool`]
           RING_SPAN_SUBSET)) THEN
  MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`;
                 `ideal_generated r {pu:A}`; `e:B->bool`; `b:B->bool`]
        RING_SPAN_DETERMINANT_TRICK) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN q` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `x:B`] THEN
      ASM_REWRITE_TAC[] THEN LFT_RING_WITH [];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_exists(rand(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B` MP_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `y':B` (X_CHOOSE_THEN `z':B`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_add f y (ring_mul f ((h:A->B) pu) y'):B`;
      `ring_mul f ((h:A->B) pu) z':B`] THEN
    REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN
        MAP_EVERY EXISTS_TAC [`pu:A`; `z':B`] THEN
        ASM_SIMP_TAC[IDEAL_GENERATED_INC; SING_SUBSET; IN_SING];
        LFT_MEM_TAC];
      LFT_RING_WITH []];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_unit r (a:A)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `?c. c IN ring_carrier r /\
          ring_sub r (a:A) (ring_1 r) = ring_mul r pu c`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_sub r (a:A) (ring_1 r) IN ideal_generated r {pu}` THEN
      ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `a = ring_add r (ring_1 r) (ring_mul r pu c):A`
    SUBST1_TAC THENL [LFT_RING_TAC; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `z = ring_mul f ((h:A->B) (ring_inv r a)) (ring_mul f (h a) z)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `ring_mul f ((h:A->B) (ring_inv r a)) (h a) = ring_1 f`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_mul f ((h:A->B) (ring_inv r a)) (h a) =
        h (ring_mul r (ring_inv r a) a)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN
        FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
                              ASM_SIMP_TAC[RING_INV] THEN NO_TAC);
        ASM_SIMP_TAC[RING_MUL_LINV]];
      SUBGOAL_THEN `(h:A->B) (ring_inv r a) IN ring_carrier f /\
                    (h:A->B) a IN ring_carrier f`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
      LFT_RING_TAC];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_INV]]);;

(* ========================================================================= *)
(* Section 2: the notions.                                                   *)
(* ========================================================================= *)

(* m is a submodule of f over the subring a of f.                            *)
let ring_submodule = new_definition
 `ring_submodule (f:B ring) (a:B->bool) (m:B->bool) <=>
        m SUBSET ring_carrier f /\ ring_0 f IN m /\
        (!x y. x IN m /\ y IN m ==> ring_add f x y IN m) /\
        (!c x. c IN a /\ x IN m ==> ring_mul f c x IN m)`;;

let RING_SUBMODULE_RULES = prove
 (`!(f:B ring) a m.
        a subring_of f /\ ring_submodule f a m
        ==> (!x. x IN m ==> x IN ring_carrier f) /\
            ring_0 f IN m /\
            (!x y. x IN m /\ y IN m ==> ring_add f x y IN m) /\
            (!c x. c IN a /\ x IN m ==> ring_mul f c x IN m) /\
            (!x. x IN m ==> ring_neg f x IN m) /\
            (!x y. x IN m /\ y IN m ==> ring_sub f x y IN m)`,
  REWRITE_TAC[ring_submodule; SUBSET] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_neg f x:B = ring_mul f (ring_neg f (ring_1 f)) x`
    SUBST1_TAC THENL [LFT_RING_WITH []; LFT_MEM_TAC];
    DISCH_TAC THEN REWRITE_TAC[ring_sub] THEN REPEAT STRIP_TAC THEN
    LFT_MEM_TAC]);;

(* The set of n-fold products of elements of m; the n-th power of a module   *)
(* m is the span of ring_setpow f m n.                                       *)
let ring_setpow = new_recursive_definition num_RECURSION
 `ring_setpow (f:B ring) (m:B->bool) 0 = {ring_1 f} /\
  ring_setpow f m (SUC n) = ring_setmul f m (ring_setpow f m n)`;;

(* (m,m') is an invertible module over a with its inverse (inside f; the     *)
(* spans are taken over r through h, which a contains in all uses).          *)
let chart_invertible = new_definition
 `chart_invertible (r:A ring,f:B ring) (h:A->B) (a:B->bool)
                   (m:B->bool,m':B->bool) <=>
        ring_submodule f a m /\ ring_submodule f a m' /\
        (!x y. x IN m /\ y IN m' ==> ring_mul f x y IN a) /\
        ring_1 f IN ring_span (r,f) h (ring_setmul f m m')`;;

(* A line bundle on the two charts a1, a2 (j in a1, w = 1/j in a2): two      *)
(* invertible modules with the same span over the overlap.                   *)
let lift_bundle = new_definition
 `lift_bundle (r:A ring,f:B ring) (h:A->B) (j:B,w:B) (a1:B->bool,a2:B->bool)
              (n1:B->bool,n1':B->bool,n2:B->bool,n2':B->bool) <=>
        chart_invertible (r,f) h a1 (n1,n1') /\
        chart_invertible (r,f) h a2 (n2,n2') /\
        (!x. x IN n1 ==> ?k. ring_mul f (ring_pow f w k) x IN n2) /\
        (!x. x IN n2 ==> ?k. ring_mul f (ring_pow f j k) x IN n1)`;;

(* A trivialization of the bundle modulo p: generators g1, g2 modulo p of    *)
(* n1, n2 (with g1', g2' in the inverses, g g' = 1 modulo p) that agree      *)
(* modulo p on the overlap.                                                  *)
let lift_triv = new_definition
 `lift_triv (f:B ring) (p:B) (j:B) (a1:B->bool,a2:B->bool)
            (n1:B->bool,n1':B->bool,n2:B->bool,n2':B->bool)
            (g1:B,g1':B,g2:B,g2':B) <=>
        g1 IN n1 /\ g1' IN n1' /\ g2 IN n2 /\ g2' IN n2' /\
        (?ct1. ct1 IN a1 /\
               ring_mul f g1 g1' =
               ring_add f (ring_1 f) (ring_mul f p ct1)) /\
        (?ct2. ct2 IN a2 /\
               ring_mul f g2 g2' =
               ring_add f (ring_1 f) (ring_mul f p ct2)) /\
        (?zt kt. zt IN ring_carrier f /\
                 ring_mul f (ring_pow f j kt) zt IN n1 /\
                 ring_sub f g1 g2 = ring_mul f p zt)`;;

(* The datum: two charts a1, a2 with overlap a12 in a field f over a ring r  *)
(* with an element pi; the hypotheses under which bundles are lifted.        *)
let lift_datum = new_definition
 `lift_datum (r:A ring,f:B ring) (h:A->B) (pu:A) (j:B,w:B)
             (a1:B->bool,a2:B->bool,a12:B->bool) <=>
        field f /\ ring_homomorphism (r,f) h /\ noetherian_ring r /\
        pu IN ring_carrier r /\ ~(h pu = ring_0 f) /\
        a1 subring_of f /\ a2 subring_of f /\ a12 subring_of f /\
        (!c. c IN ring_carrier r ==> h c IN a1) /\
        (!c. c IN ring_carrier r ==> h c IN a2) /\
        (!x. x IN a1 ==> x IN a12) /\ (!x. x IN a2 ==> x IN a12) /\
        j IN a1 /\ w IN a2 /\ ring_mul f j w = ring_1 f /\
        (!y. y IN a12 ==> ?k. ring_mul f (ring_pow f j k) y IN a1) /\
        (!y. y IN a12 ==> ?k. ring_mul f (ring_pow f w k) y IN a2) /\
        (?gj. FINITE gj /\ gj SUBSET a1 /\
              ring_span (subring_generated f
                          (IMAGE h (ring_carrier r) UNION {j}),f) I gj = a1) /\
        (?gw. FINITE gw /\ gw SUBSET a2 /\
              ring_span (subring_generated f
                          (IMAGE h (ring_carrier r) UNION {w}),f) I gw = a2) /\
        ring_adic_limits r pu /\
        (!c. c IN ring_carrier r
             ==> ring_unit r (ring_add r (ring_1 r) (ring_mul r pu c))) /\
        (!x y. x IN a2 /\ y IN a2 /\ ring_mul f w x = ring_mul f (h pu) y
               ==> ?z. z IN a2 /\ x = ring_mul f (h pu) z) /\
        (!d. ?gd. FINITE gd /\ gd SUBSET ring_carrier f /\
                  ring_span (r,f) h gd =
                  {x | x IN a1 /\ ring_mul f (ring_pow f w d) x IN a2})`;;

(* Unpacking tactics: the datum, the bundles and the trivializations among   *)
(* the assumptions are replaced by their clauses and the closure rules.      *)
let LFT_SUBMODULE_TAC : tactic = fun (asl,w as g) ->
  let ths = map snd asl in
  let subs = filter (fun th ->
    can (term_match [] `(a:B->bool) subring_of (f:B ring)`) (concl th)) ths
  and mods = filter (fun th ->
    can (term_match [] `ring_submodule (f:B ring) a m`) (concl th)) ths in
  let news = mapfilter
    (fun (s,m) -> MATCH_MP RING_SUBMODULE_RULES (CONJ s m))
    (allpairs (fun s m -> (s,m)) subs mods) in
  MAP_EVERY STRIP_ASSUME_TAC news g;;

let LFT_SETUP_TAC : tactic =
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lift_datum]) THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP SUBRING_CLOSURE_RULES th)
    with Failure _ -> ALL_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `(j:B) IN ring_carrier f /\ (w:B) IN ring_carrier f /\
                (h:A->B) pu IN ring_carrier f /\
                (h:A->B) pu IN a1 /\ (h:A->B) pu IN a2 /\ h pu IN a12`
  STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ring_mul f (ring_pow f (j:B) k) (ring_pow f w k) = ring_1 f`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_ONE]; ALL_TAC];;

let LFT_BUNDLE_TAC : tactic =
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [lift_bundle])) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [chart_invertible])) THEN
  LFT_SUBMODULE_TAC;;

(* Instances of j^k w^k = 1 and x^(a+b) = x^a x^b as assumptions.            *)
let LFT_JW_TAC (k:term) : tactic =
  FIRST_ASSUM(fun th ->
    let th' = SPEC k th in
    if can (term_match []
         `ring_mul (f:B ring) (ring_pow f j a) (ring_pow f w a) = ring_1 f`)
        (concl th')
    then ASSUME_TAC th' else failwith "LFT_JW_TAC");;

let LFT_POW_ADD_TAC (x:term) (a:term) (b:term) : tactic =
  MP_TAC(ISPECL [`f:B ring`; x; a; b] RING_POW_ADD) THEN
  ANTS_TAC THENL [LFT_MEM_TAC; DISCH_TAC];;

(* ========================================================================= *)
(* Section 3: the two charts, without completeness.                          *)
(* ========================================================================= *)

(* A property that is kept when the exponent grows holds with one exponent   *)
(* on a finite set.                                                          *)
let FINITE_UNIFORM_EXPONENT = prove
 (`!(P:B->num->bool) s.
        FINITE s /\ (!x. x IN s ==> ?k. P x k) /\
        (!x k. P x k ==> P x (SUC k))
        ==> ?e. !x. x IN s ==> P x e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `(!(x:B) k d. P x k ==> P x (k + d)) /\
                (!(x:B) k d. P x k ==> P x (d + k))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
      ASM_MESON_TAC[ADD_CLAUSES];
      MESON_TAC[ADD_SYM]];
    ALL_TAC] THEN
  UNDISCH_TAC `FINITE (s:B->bool)` THEN SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `s:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") (K ALL_TAC)) THEN
  DISCH_THEN(LABEL_TAC "hy") THEN
  REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
  USE_THEN "hy" (MP_TAC o SPEC `x:B`) THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
  EXISTS_TAC `e + k:num` THEN ASM_MESON_TAC[]);;

(* The elements of r[j] act on a set that is closed under 0, +, -, the       *)
(* multiplications by h(r) and by j.                                         *)
let SUBRING_GENERATED_ACTS = prove
 (`!r f (h:A->B) j s x q.
        ring_homomorphism (r,f) h /\ j IN ring_carrier f /\
        s SUBSET ring_carrier f /\ ring_0 f IN s /\
        (!x y. x IN s /\ y IN s ==> ring_add f x y IN s) /\
        (!x. x IN s ==> ring_neg f x IN s) /\
        (!c x. c IN ring_carrier r /\ x IN s ==> ring_mul f (h c) x IN s) /\
        (!x. x IN s ==> ring_mul f j x IN s) /\
        q IN ring_carrier
              (subring_generated f (IMAGE h (ring_carrier r) UNION {j})) /\
        x IN s
        ==> ring_mul f q x IN s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  SUBGOAL_THEN `!x:B. x IN s ==> x IN ring_carrier f` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN ring_carrier
             (subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION {j}))
        ==> q IN ring_carrier f /\ !x. x IN s ==> ring_mul f q x IN s`
   (fun th -> ASM_MESON_TAC[th]) THEN
  MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE; IN_SING] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `q0:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[RING_0];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO];
    REWRITE_TAC[RING_1];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_LID];
    X_GEN_TAC `q0:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_LNEG];
    MAP_EVERY X_GEN_TAC [`q1:B`; `q2:B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD_RDISTRIB];
    MAP_EVERY X_GEN_TAC [`q1:B`; `q2:B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC]]);;

(* L1: H^1 of O(m infinity) vanishes for large m: a12 = a1 + j^m a2.         *)
let LIFT_OVERLAP_SPLIT = prove
 (`!r f (h:A->B) pu j w a1 a2 a12.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12)
        ==> ?m0. !m x. m0 <= m /\ x IN a12
                       ==> ?c d. c IN a1 /\ d IN a2 /\
                                 x = ring_add f c
                                       (ring_mul f (ring_pow f j m) d)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LFT_SETUP_TAC THEN
  SUBGOAL_THEN `!z:B. z IN gj /\ z IN ring_carrier f ==> z IN a1`
  ASSUME_TAC THENL
   [EXPAND_TAC "a1" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_SPAN_INC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(z:B) (k:num). z IN ring_carrier f /\
                     ring_mul f (ring_pow f w k) z IN a2`;
    `{z:B | z IN gj /\ z IN ring_carrier f}`] FINITE_UNIFORM_EXPONENT) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT];
      X_GEN_TAC `z:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN LFT_MEM_TAC;
      MAP_EVERY X_GEN_TAC [`z:B`; `k:num`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[ring_pow] THEN
      SUBGOAL_THEN
       `ring_mul f (ring_mul f w (ring_pow f w k)) z:B =
        ring_mul f w (ring_mul f (ring_pow f w k) z)`
      SUBST1_TAC THENL [LFT_RING_WITH []; LFT_MEM_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
  SUBGOAL_THEN
   `!z:B. z IN gj /\ z IN ring_carrier f
          ==> ring_mul f (ring_pow f w e) z IN a2`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `e:num` THEN MAP_EVERY X_GEN_TAC [`m:num`; `x0:B`] THEN
  REWRITE_TAC[LE_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `t:num` SUBST1_TAC)
    ASSUME_TAC) THEN
  ABBREV_TAC
   `p1 = {x:B | x IN a1 /\
                !i. ?c d. c IN a1 /\ d IN a2 /\
                          ring_mul f (ring_pow f w i) x =
                          ring_add f c
                            (ring_mul f (ring_pow f j (e + t)) d)}` THEN
  SUBGOAL_THEN
   `!x:B. x IN p1 <=>
          x IN a1 /\
          !i. ?c d. c IN a1 /\ d IN a2 /\
                    ring_mul f (ring_pow f w i) x =
                    ring_add f c (ring_mul f (ring_pow f j (e + t)) d)`
  (LABEL_TAC "p1") THENL
   [EXPAND_TAC "p1" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(p1:B->bool) SUBSET ring_carrier f` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN USE_THEN "p1" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT STRIP_TAC THEN LFT_MEM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 f IN (p1:B->bool)` ASSUME_TAC THENL
   [USE_THEN "p1" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN X_GEN_TAC `i:num` THEN
    MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `ring_0 f:B`] THEN
    REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y:B. x IN p1 /\ y IN p1 ==> ring_add f x y IN p1`
  ASSUME_TAC THENL
   [USE_THEN "p1" (fun th -> REWRITE_TAC[th]) THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hx"))
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hy"))) THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN X_GEN_TAC `i:num` THEN
    REMOVE_THEN "hx" (X_CHOOSE_THEN `c1:B` (X_CHOOSE_THEN `d1:B`
      STRIP_ASSUME_TAC) o SPEC `i:num`) THEN
    REMOVE_THEN "hy" (X_CHOOSE_THEN `c2:B` (X_CHOOSE_THEN `d2:B`
      STRIP_ASSUME_TAC) o SPEC `i:num`) THEN
    MAP_EVERY EXISTS_TAC [`ring_add f c1 c2:B`; `ring_add f d1 d2:B`] THEN
    REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN p1 ==> ring_neg f x IN p1` ASSUME_TAC THENL
   [USE_THEN "p1" (fun th -> REWRITE_TAC[th]) THEN GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hx")) THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN X_GEN_TAC `i:num` THEN
    REMOVE_THEN "hx" (X_CHOOSE_THEN `c1:B` (X_CHOOSE_THEN `d1:B`
      STRIP_ASSUME_TAC) o SPEC `i:num`) THEN
    MAP_EVERY EXISTS_TAC [`ring_neg f c1:B`; `ring_neg f d1:B`] THEN
    REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c x:B. c IN ring_carrier r /\ x IN p1
            ==> ring_mul f ((h:A->B) c) x IN p1`
  ASSUME_TAC THENL
   [USE_THEN "p1" (fun th -> REWRITE_TAC[th]) THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hx"))) THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN X_GEN_TAC `i:num` THEN
    REMOVE_THEN "hx" (X_CHOOSE_THEN `c1:B` (X_CHOOSE_THEN `d1:B`
      STRIP_ASSUME_TAC) o SPEC `i:num`) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul f ((h:A->B) c) c1`; `ring_mul f ((h:A->B) c) d1`] THEN
    REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN p1 ==> ring_mul f j x IN p1` ASSUME_TAC THENL
   [USE_THEN "p1" (fun th -> REWRITE_TAC[th]) THEN GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hx")) THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN X_GEN_TAC `i:num` THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `i':num` SUBST1_TAC)
     (SPEC `i:num` num_CASES)
    THENL
     [MAP_EVERY EXISTS_TAC [`ring_mul f j x:B`; `ring_0 f:B`] THEN
      REWRITE_TAC[ring_pow] THEN
      REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
      REMOVE_THEN "hx" (X_CHOOSE_THEN `c1:B` (X_CHOOSE_THEN `d1:B`
        STRIP_ASSUME_TAC) o SPEC `i':num`) THEN
      MAP_EVERY EXISTS_TAC [`c1:B`; `d1:B`] THEN
      REWRITE_TAC[ring_pow] THEN
      REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN a1 ==> x IN p1` ASSUME_TAC THENL
   [REMOVE_THEN "p1" (fun pth ->
      REWRITE_TAC[GSYM SUBSET] THEN EXPAND_TAC "a1" THEN
      MATCH_MP_TAC RING_SPAN_MINIMAL THEN ASM_REWRITE_TAC[I_THM] THEN
      CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_ACTS THEN
        MAP_EVERY EXISTS_TAC [`r:A ring`; `h:A->B`; `j:B`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `z:B` THEN STRIP_TAC THEN
      REWRITE_TAC[pth]) THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN X_GEN_TAC `i:num` THEN
    MAP_EVERY EXISTS_TAC
     [`ring_0 f:B`;
      `ring_mul f (ring_pow f w (t + i))
                  (ring_mul f (ring_pow f w e) z):B`] THEN
    REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; ALL_TAC] THEN
    LFT_POW_ADD_TAC `j:B` `e:num` `t:num` THEN
    LFT_POW_ADD_TAC `w:B` `t:num` `i:num` THEN
    LFT_JW_TAC `e:num` THEN LFT_JW_TAC `t:num` THEN LFT_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?k. ring_mul f (ring_pow f j k) x0 IN (a1:B->bool)`
  (X_CHOOSE_TAC `k:num`) THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul f (ring_pow f j k) x0 IN (p1:B->bool)` MP_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "p1" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(MP_TAC o SPEC `k:num` o CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `d:B` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`c:B`; `d:B`] THEN
  REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; ALL_TAC] THEN
  LFT_JW_TAC `k:num` THEN LFT_RING_TAC);;

(* A membership goal t IN s through a ring identity t = t'.                  *)
let LFT_MEM_AS (t':term) : tactic = fun (asl,w as gl) ->
  let t = rand(rator w) in
  (SUBGOAL_THEN (mk_eq(t,t')) SUBST1_TAC THENL
    [LFT_RING_TAC; LFT_MEM_TAC]) gl;;

(* Dual gluing: if the modules n and m have the same span over the overlap,  *)
(* so have their inverses (one direction; u v = 1, v in the chart b of n).   *)
let INVERTIBLE_DUAL_GLUE = prove
 (`!r f (h:A->B) a b ab u v m m' n n'.
        ring_homomorphism (r,f) h /\
        a subring_of f /\ b subring_of f /\ ab subring_of f /\
        (!x. x IN a ==> x IN ab) /\
        (!c. c IN ring_carrier r ==> h c IN b) /\
        u IN ring_carrier f /\ v IN b /\ ring_mul f u v = ring_1 f /\
        (!y. y IN ab ==> ?k. ring_mul f (ring_pow f v k) y IN b) /\
        m SUBSET ring_carrier f /\ m' SUBSET ring_carrier f /\
        (!x y. x IN m /\ y IN m' ==> ring_mul f x y IN a) /\
        ring_submodule f b n /\ ring_submodule f b n' /\
        ring_1 f IN ring_span (r,f) h (ring_setmul f n n') /\
        (!x. x IN n ==> ?k. ring_mul f (ring_pow f u k) x IN m)
        ==> !y. y IN m' ==> ?k. ring_mul f (ring_pow f v k) y IN n'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP SUBRING_CLOSURE_RULES th)
    with Failure _ -> ALL_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  LFT_SUBMODULE_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  SUBGOAL_THEN `(v:B) IN ring_carrier f` ASSUME_TAC THENL
   [LFT_MEM_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ring_mul f (ring_pow f (u:B) k) (ring_pow f v k) = ring_1 f`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_ONE]; ALL_TAC] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`h:A->B`; `r:A ring`; `f:B ring`; `ring_setmul f (n:B->bool) n'`;
    `{t:B | t IN ring_carrier f /\
            ?k. ring_mul f (ring_pow f v k) (ring_mul f y t) IN n'}`]
   RING_SPAN_MINIMAL) THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      EXISTS_TAC `0` THEN REWRITE_TAC[ring_pow] THEN
      LFT_MEM_AS `ring_0 f:B`;
      MAP_EVERY X_GEN_TAC [`t1:B`; `t2:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k1:num`))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k2:num`))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      EXISTS_TAC `k1 + k2:num` THEN
      LFT_POW_ADD_TAC `v:B` `k1:num` `k2:num` THEN
      LFT_MEM_AS
       `ring_add f
         (ring_mul f (ring_pow f v k2)
           (ring_mul f (ring_pow f v k1) (ring_mul f y t1)))
         (ring_mul f (ring_pow f v k1)
           (ring_mul f (ring_pow f v k2) (ring_mul f y t2))):B`;
      MAP_EVERY X_GEN_TAC [`c:A`; `t1:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k1:num`))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      EXISTS_TAC `k1:num` THEN
      LFT_MEM_AS
       `ring_mul f ((h:A->B) c)
         (ring_mul f (ring_pow f v k1) (ring_mul f y t1))`;
      X_GEN_TAC `t1:B` THEN REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `x2:B` (X_CHOOSE_THEN `y2:B` STRIP_ASSUME_TAC))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `?k1. ring_mul f (ring_pow f u k1) x2 IN (m:B->bool)`
      (X_CHOOSE_TAC `k1:num`) THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `?k2. ring_mul f (ring_pow f v k2)
               (ring_mul f (ring_mul f (ring_pow f u k1) x2) y) IN
             (b:B->bool)`
      (X_CHOOSE_TAC `k2:num`) THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
      EXISTS_TAC `k2:num` THEN LFT_JW_TAC `k1:num` THEN
      LFT_MEM_AS
       `ring_mul f
         (ring_mul f (ring_pow f v k1)
           (ring_mul f (ring_pow f v k2)
             (ring_mul f (ring_mul f (ring_pow f u k1) x2) y))) y2:B`];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_1 f:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `k:num` o CONJUNCT2) THEN EXISTS_TAC `k:num` THEN
  LFT_MEM_AS `ring_mul f (ring_pow f v k) (ring_mul f y (ring_1 f)):B`);;

(* DG, DG2: the inverses of the two modules of a bundle glue.                *)
let LIFT_BUNDLE_DUAL_GLUE = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 n1 n1' n2 n2'.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        lift_bundle (r,f) h (j,w) (a1,a2) (n1,n1',n2,n2')
        ==> (!y. y IN n1' ==> ?k. ring_mul f (ring_pow f w k) y IN n2') /\
            (!y. y IN n2' ==> ?k. ring_mul f (ring_pow f j k) y IN n1')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LFT_SETUP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lift_bundle]) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [chart_invertible])) THEN
  SUBGOAL_THEN `ring_mul f w j:B = ring_1 f` ASSUME_TAC THENL
   [LFT_RING_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INVERTIBLE_DUAL_GLUE THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `h:A->B`; `a1:B->bool`; `a2:B->bool`; `a12:B->bool`;
      `j:B`; `n1:B->bool`; `n2:B->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_submodule]) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC INVERTIBLE_DUAL_GLUE THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `h:A->B`; `a2:B->bool`; `a1:B->bool`; `a12:B->bool`;
      `w:B`; `n2:B->bool`; `n1:B->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_submodule]) THEN ASM_REWRITE_TAC[]]);;

(* An invertible module has finitely many elements x with 1 in the span of   *)
(* the products x y, y in the inverse.                                       *)
let INVERTIBLE_FINITE_GENERATORS = prove
 (`!r f (h:A->B) m m'.
        ring_1 f IN ring_span (r,f) h (ring_setmul f m m')
        ==> ?t. FINITE t /\ t SUBSET m /\
                ring_1 f IN ring_span (r,f) h (ring_setmul f t m')`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_SPAN_FINITARY) THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?fx. !z:B. z IN t0
               ==> fx z IN m /\ ?y. y IN m' /\ z = ring_mul f (fx z) y`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(z:B) IN ring_setmul f m m'` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (fx:B->B) t0` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:A->B`; `r:A ring`; `f:B ring`; `t0:B->bool`;
    `ring_setmul f (IMAGE (fx:B->B) t0) m'`] RING_SPAN_MONO) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; ring_setmul; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_MESON_TAC[];
    ASM_MESON_TAC[SUBSET]]);;

(* L2: H^1 of the bundle twisted by m infinity vanishes for large m: every   *)
(* x of the span of n1 over a12 is in n1 + j^m n2.                           *)
let LIFT_BUNDLE_SPLIT = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 n1 n1' n2 n2'.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        lift_bundle (r,f) h (j,w) (a1,a2) (n1,n1',n2,n2')
        ==> ?m0. !m x k. m0 <= m /\ x IN ring_carrier f /\
                         ring_mul f (ring_pow f j k) x IN n1
                         ==> ?c d. c IN n1 /\ d IN n2 /\
                                   x = ring_add f c
                                         (ring_mul f (ring_pow f j m) d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `ea:num` (LABEL_TAC "l1") o
    MATCH_MP LIFT_OVERLAP_SPLIT) THEN
  LFT_SETUP_TAC THEN LFT_BUNDLE_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`; `n1:B->bool`;
                 `n1':B->bool`] INVERTIBLE_FINITE_GENERATORS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!z:B. z IN t ==> z IN n1` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(z:B) (k:num). z IN ring_carrier f /\
                     ring_mul f (ring_pow f w k) z IN n2`; `t:B->bool`]
   FINITE_UNIFORM_EXPONENT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(z:B) IN ring_carrier f` ASSUME_TAC THENL
       [LFT_MEM_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`z:B`; `k:num`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[ring_pow] THEN
      LFT_MEM_AS `ring_mul f w (ring_mul f (ring_pow f w k) z):B`];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `eb:num`) THEN
  SUBGOAL_THEN `!z:B. z IN t ==> ring_mul f (ring_pow f w eb) z IN n2`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ea + eb:num` THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `x:B`; `k:num`] THEN
  REWRITE_TAC[LE_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `d0:num` SUBST1_TAC)
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`h:A->B`; `r:A ring`; `f:B ring`; `ring_setmul f (t:B->bool) n1'`;
    `{u:B | u IN ring_carrier f /\
            ?c d. c IN n1 /\ d IN n2 /\
                  ring_mul f u x =
                  ring_add f c
                   (ring_mul f (ring_pow f j ((ea + eb) + d0)) d)}`]
   RING_SPAN_MINIMAL) THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `ring_0 f:B`] THEN
      REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
      MAP_EVERY X_GEN_TAC [`u1:B`; `u2:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `c1:B` (X_CHOOSE_THEN `d1:B` STRIP_ASSUME_TAC)))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `c2:B` (X_CHOOSE_THEN `d2:B` STRIP_ASSUME_TAC)))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`ring_add f c1 c2:B`; `ring_add f d1 d2:B`] THEN
      REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_TAC];
      MAP_EVERY X_GEN_TAC [`c:A`; `u1:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `c1:B` (X_CHOOSE_THEN `d1:B` STRIP_ASSUME_TAC)))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mul f ((h:A->B) c) c1`; `ring_mul f ((h:A->B) c) d1`] THEN
      REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_TAC];
      ALL_TAC];
    DISCH_THEN(MP_TAC o SPEC `ring_1 f:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `d:B` STRIP_ASSUME_TAC) o
      CONJUNCT2) THEN
    MAP_EVERY EXISTS_TAC [`c:B`; `d:B`] THEN
    REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_TAC]] THEN
  X_GEN_TAC `u1:B` THEN REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `z:B` (X_CHOOSE_THEN `y':B` STRIP_ASSUME_TAC))) THEN
  CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
  USE_THEN "l1" (MP_TAC o SPECL
   [`ea + d0:num`;
    `ring_mul f (ring_pow f w k)
       (ring_mul f (ring_mul f (ring_pow f j k) x) y'):B`]) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [ARITH_TAC; LFT_MEM_TAC]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:B` (X_CHOOSE_THEN `d1:B`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul f c0 z:B`;
    `ring_mul f d1 (ring_mul f (ring_pow f w eb) z):B`] THEN
  REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; ALL_TAC] THEN
  LFT_POW_ADD_TAC `j:B` `ea + eb:num` `d0:num` THEN
  LFT_POW_ADD_TAC `j:B` `ea:num` `eb:num` THEN
  LFT_POW_ADD_TAC `j:B` `ea:num` `d0:num` THEN
  LFT_JW_TAC `k:num` THEN LFT_JW_TAC `eb:num` THEN LFT_RING_TAC);;

(* KEY: an ideal of a1 that is comaximal with p contains 1 + p q for some    *)
(* q in r[j] (the determinant trick over r[j]; here the first chart being    *)
(* finite over r[j] is used).                                                *)
let LIFT_CHART_COMAXIMAL_POLY = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 b.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        ring_submodule f a1 b /\
        (?y c. y IN b /\ c IN a1 /\
               y = ring_add f (ring_1 f) (ring_mul f (h pu) c))
        ==> ?q. q IN ring_carrier
                      (subring_generated f
                        (IMAGE h (ring_carrier r) UNION {j})) /\
                ring_add f (ring_1 f) (ring_mul f (h pu) q) IN b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `b0:B` (X_CHOOSE_THEN `c0:B` STRIP_ASSUME_TAC)))) THEN
  LFT_SETUP_TAC THEN LFT_SUBMODULE_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  ABBREV_TAC
   `rj = subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION {j})` THEN
  SUBGOAL_THEN `ring_homomorphism (rj,f) (I:B->B)` ASSUME_TAC THENL
   [EXPAND_TAC "rj" THEN
    REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:B. c IN ring_carrier rj ==> c IN a1` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN EXPAND_TAC "rj" THEN
    MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_SING] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) pu IN ring_carrier rj` ASSUME_TAC THENL
   [EXPAND_TAC "rj" THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_SING] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rj:B ring`; `f:B ring`; `I:B->B`; `ideal_generated rj {(h:A->B) pu}`;
    `gj:B->bool`; `b:B->bool`] RING_SPAN_DETERMINANT_TRICK) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; I_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mul f x b0:B`;
        `ring_mul f ((h:A->B) pu) (ring_neg f (ring_mul f c0 x)):B`] THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC;
        MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
         [REWRITE_TAC[IN_ELIM_THM] THEN
          MAP_EVERY EXISTS_TAC
           [`(h:A->B) pu`; `ring_neg f (ring_mul f c0 x):B`] THEN
          REPEAT CONJ_TAC THENL
           [MATCH_MP_TAC IDEAL_GENERATED_INC THEN
            ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
            LFT_MEM_TAC;
            REFL_TAC];
          LFT_MEM_TAC];
        LFT_RING_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?q. q IN ring_carrier rj /\
        ring_sub rj a (ring_1 rj) = ring_mul rj ((h:A->B) pu) q`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_sub rj a (ring_1 rj) IN ideal_generated rj {(h:A->B) pu}` THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `q:B` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ring_sub rj a (ring_1 rj) = ring_mul rj ((h:A->B) pu) q` THEN
  SUBGOAL_THEN
   `ring_1 rj = ring_1 (f:B ring) /\ ring_mul rj = ring_mul f /\
    ring_add rj = ring_add f /\ ring_neg rj = ring_neg f`
   (fun th -> REWRITE_TAC[th; ring_sub]) THENL
   [EXPAND_TAC "rj" THEN REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  DISCH_TAC THEN LFT_MEM_AS `ring_mul f a (ring_1 f):B`);;

(* TL: j is a nonzerodivisor modulo an ideal of a1 that is comaximal with p. *)
let LIFT_CHART_J_REGULAR = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 b x k.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        ring_submodule f a1 b /\
        (?y c. y IN b /\ c IN a1 /\
               y = ring_add f (ring_1 f) (ring_mul f (h pu) c)) /\
        x IN a1 /\ ring_mul f (ring_pow f j k) x IN b
        ==> x IN b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `b:B->bool`] LIFT_CHART_COMAXIMAL_POLY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:B` STRIP_ASSUME_TAC) THEN
  LFT_SETUP_TAC THEN LFT_SUBMODULE_TAC THEN
  SUBGOAL_THEN `(q:B) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c0 q'. c0 IN ring_carrier r /\ q' IN a1 /\
            q = ring_add f ((h:A->B) c0) (ring_mul f j q')`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `f:B ring`; `h:A->B`; `j:B`;
      `{y:B | y IN a1 /\
              ?c0 q'. c0 IN ring_carrier r /\ q' IN a1 /\
                      y = ring_add f ((h:A->B) c0) (ring_mul f j q')}`;
      `ring_1 f:B`; `q:B`] SUBRING_GENERATED_ACTS) THEN
    REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN LFT_MEM_TAC;
        MAP_EVERY EXISTS_TAC [`ring_0 r:A`; `ring_0 f:B`] THEN
        REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_TAC];
        MAP_EVERY X_GEN_TAC [`y1:B`; `y2:B`] THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (CONJUNCTS_THEN2 ASSUME_TAC
           (X_CHOOSE_THEN `c1:A` (X_CHOOSE_THEN `q1:B` STRIP_ASSUME_TAC)))
         (CONJUNCTS_THEN2 ASSUME_TAC
           (X_CHOOSE_THEN `c2:A` (X_CHOOSE_THEN `q2:B`
             STRIP_ASSUME_TAC)))) THEN
        CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC [`ring_add r c1 c2:A`; `ring_add f q1 q2:B`] THEN
        REPEAT CONJ_TAC THENL
         [LFT_MEM_TAC; LFT_MEM_TAC; ASM_SIMP_TAC[] THEN LFT_RING_TAC];
        X_GEN_TAC `y1:B` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `c1:A` (X_CHOOSE_THEN `q1:B` STRIP_ASSUME_TAC))) THEN
        CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC [`ring_neg r c1:A`; `ring_neg f q1:B`] THEN
        REPEAT CONJ_TAC THENL
         [LFT_MEM_TAC; LFT_MEM_TAC; ASM_SIMP_TAC[] THEN LFT_RING_TAC];
        MAP_EVERY X_GEN_TAC [`c:A`; `y1:B`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `c1:A` (X_CHOOSE_THEN `q1:B` STRIP_ASSUME_TAC)))) THEN
        CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC
         [`ring_mul r c c1:A`; `ring_mul f ((h:A->B) c) q1`] THEN
        REPEAT CONJ_TAC THENL
         [LFT_MEM_TAC; LFT_MEM_TAC; ASM_SIMP_TAC[] THEN LFT_RING_TAC];
        X_GEN_TAC `y1:B` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
        CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC [`ring_0 r:A`; `y1:B`] THEN
        REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_TAC];
        MAP_EVERY EXISTS_TAC [`ring_1 r:A`; `ring_0 f:B`] THEN
        REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_TAC]];
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[RING_MUL_RID]];
    ALL_TAC] THEN
  ABBREV_TAC `u0 = ring_add r (ring_1 r) (ring_mul r pu c0):A` THEN
  SUBGOAL_THEN `ring_unit r (u0:A)` ASSUME_TAC THENL
   [EXPAND_TAC "u0" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(u0:A) IN ring_carrier r /\ ring_inv r u0 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) u0 = ring_add f (ring_1 f) (ring_mul f (h pu) (h c0)) /\
    ring_mul f (h (ring_inv r u0)) (h u0) = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "u0" THEN ASM_SIMP_TAC[RING_MUL; RING_1];
      FIRST_ASSUM(MP_TAC o AP_TERM `h:A->B` o MATCH_MP RING_MUL_LINV) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN a1 /\ ring_mul f j y IN b ==> y IN b`
  (LABEL_TAC "one") THENL
   [X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    LFT_MEM_AS
     `ring_mul f ((h:A->B) (ring_inv r u0))
       (ring_sub f
         (ring_mul f y (ring_add f (ring_1 f) (ring_mul f (h pu) q)))
         (ring_mul f (ring_mul f (h pu) q') (ring_mul f j y)))`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n y:B. y IN a1 /\ ring_mul f (ring_pow f j n) y IN b ==> y IN b`
   (fun th -> MATCH_MP_TAC th THEN EXISTS_TAC `k:num` THEN
              ASM_REWRITE_TAC[]) THEN
  INDUCT_TAC THEN X_GEN_TAC `y:B` THEN REWRITE_TAC[ring_pow] THEN
  STRIP_TAC THENL
   [LFT_MEM_AS `ring_mul f (ring_1 f) y:B`;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "one" MATCH_MP_TAC THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
    LFT_MEM_AS `ring_mul f (ring_mul f j (ring_pow f j n)) y:B`]);;

(* DEG: for q in r[j] and n large, w^n q is a polynomial of degree at most n *)
(* in w = 1/j with coefficients in r.                                        *)
let LIFT_POLY_DEGREE = prove
 (`!r f (h:A->B) j w q.
        ring_homomorphism (r,f) h /\
        j IN ring_carrier f /\ w IN ring_carrier f /\
        ring_mul f j w = ring_1 f /\
        q IN ring_carrier
              (subring_generated f (IMAGE h (ring_carrier r) UNION {j}))
        ==> ?d. !n. d <= n
                    ==> ring_mul f (ring_pow f w n) q IN
                        ring_span (r,f) h {ring_pow f w i | i <= n}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  SUBGOAL_THEN `(q:B) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  ASSUME_TAC(GEN `n:num` (REWRITE_RULE[SUBSET]
   (ISPECL [`h:A->B`; `r:A ring`; `f:B ring`;
            `{ring_pow f (w:B) i | i <= n}`] RING_SPAN_SUBSET))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `j:B`;
    `{y:B | y IN ring_carrier f /\
            ?d. !n. d <= n
                    ==> ring_mul f (ring_pow f w n) y IN
                        ring_span (r,f) (h:A->B) {ring_pow f w i | i <= n}}`;
    `ring_1 f:B`; `q:B`] SUBRING_GENERATED_ACTS) THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_0; RING_1] THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      EXISTS_TAC `0` THEN REPEAT STRIP_TAC THEN
      LFT_MEM_AS `ring_0 f:B`;
      MAP_EVERY X_GEN_TAC [`y1:B`; `y2:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `d1:num`))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `d2:num`))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      EXISTS_TAC `d1 + d2:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `d1 <= n /\ d2 <= n` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      LFT_MEM_AS
       `ring_add f (ring_mul f (ring_pow f w n) y1)
                   (ring_mul f (ring_pow f w n) y2):B`;
      X_GEN_TAC `y1:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `d1:num`)) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      EXISTS_TAC `d1:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul f (ring_pow f w n) (ring_neg f y1):B =
        ring_neg f (ring_mul f (ring_pow f w n) y1)`
      SUBST1_TAC THENL
       [LFT_RING_WITH [];
        MATCH_MP_TAC RING_SPAN_NEG THEN ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`c:A`; `y1:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `d1:num`))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      EXISTS_TAC `d1:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      LFT_MEM_AS
       `ring_mul f ((h:A->B) c) (ring_mul f (ring_pow f w n) y1)`;
      X_GEN_TAC `y1:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `d1:num`)) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      EXISTS_TAC `SUC d1` THEN X_GEN_TAC `n:num` THEN
      DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `n':num` SUBST1_TAC)
       (SPEC `n:num` num_CASES) THEN
      REWRITE_TAC[LE_SUC; ARITH_RULE `~(SUC d1 <= 0)`] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul f (ring_pow f w (SUC n')) (ring_mul f j y1):B =
        ring_mul f (ring_pow f w n') y1`
      SUBST1_TAC THENL
       [REWRITE_TAC[ring_pow] THEN LFT_RING_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`h:A->B`; `r:A ring`; `f:B ring`; `{ring_pow f (w:B) i | i <= n'}`;
        `{ring_pow f (w:B) i | i <= SUC n'}`] RING_SPAN_MONO) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[LE];
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[]];
      EXISTS_TAC `0` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul f (ring_pow f w n) (ring_1 f):B = ring_pow f w n`
      SUBST1_TAC THENL
       [LFT_RING_WITH [];
        MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
         [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `n:num` THEN
          REWRITE_TAC[LE_REFL];
          LFT_MEM_TAC]]];
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[RING_MUL_RID]]);;

(* FINQ: if w^(e+1) is, modulo an ideal b of the second chart, a polynomial  *)
(* of degree at most e in w, then a2 / b is spanned over r by finitely many  *)
(* elements (the second chart being finite over r[w]).                       *)
let LIFT_CHART_FINITE_QUOTIENT = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 b e.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        ring_submodule f a2 b /\ b SUBSET a2 /\
        (?c y. c IN ring_span (r,f) h {ring_pow f w i | i <= e} /\ y IN b /\
               ring_pow f w (SUC e) = ring_add f c y)
        ==> ?t. FINITE t /\ t SUBSET a2 /\
                !x. x IN a2
                    ==> ?u y. u IN ring_span (r,f) h t /\ y IN b /\
                              x = ring_add f u y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `c0:B` (X_CHOOSE_THEN `y0:B` STRIP_ASSUME_TAC))))) THEN
  LFT_SETUP_TAC THEN LFT_SUBMODULE_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; ring_pow]) THEN
  ABBREV_TAC
   `t = {ring_mul f (ring_pow f w i) z:B | i <= e /\ z IN gw}` THEN
  EXISTS_TAC `t:B->bool` THEN
  SUBGOAL_THEN `FINITE (t:B->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `t = IMAGE (\p. ring_mul f (ring_pow f w (FST p)) (SND p):B)
                ({i | i <= e} CROSS gw)`
    SUBST1_TAC THENL
     [EXPAND_TAC "t" THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM;
                  IN_CROSS; FST; SND] THEN
      MESON_TAC[];
      ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; FINITE_NUMSEG_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN t ==> x IN a2` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN LFT_MEM_TAC;
    ALL_TAC] THEN
  ASSUME_TAC(REWRITE_RULE[SUBSET]
   (ISPECL [`h:A->B`; `r:A ring`; `f:B ring`; `t:B->bool`]
           RING_SPAN_SUBSET)) THEN
  ASSUME_TAC(REWRITE_RULE[SUBSET]
   (ISPECL [`h:A->B`; `r:A ring`; `f:B ring`;
            `{ring_pow f (w:B) i | i <= e}`] RING_SPAN_SUBSET)) THEN
  SUBGOAL_THEN
   `!z c:B. z IN gw /\
            c IN ring_span (r,f) (h:A->B) {ring_pow f w i | i <= e}
            ==> ring_mul f c z IN ring_span (r,f) h t`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:B` THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`h:A->B`; `r:A ring`; `f:B ring`; `{ring_pow f (w:B) i | i <= e}`;
      `{c:B | c IN ring_carrier f /\
              ring_mul f c z IN ring_span (r,f) (h:A->B) t}`]
     RING_SPAN_MINIMAL) THEN
    REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC;
        LFT_MEM_AS `ring_0 f:B`;
        MAP_EVERY X_GEN_TAC [`c1:B`; `c2:B`] THEN STRIP_TAC THEN
        CONJ_TAC THENL
         [LFT_MEM_TAC;
          LFT_MEM_AS
           `ring_add f (ring_mul f c1 z) (ring_mul f c2 z):B`];
        MAP_EVERY X_GEN_TAC [`c:A`; `c1:B`] THEN STRIP_TAC THEN
        CONJ_TAC THENL
         [LFT_MEM_TAC;
          LFT_MEM_AS `ring_mul f ((h:A->B) c) (ring_mul f c1 z)`];
        X_GEN_TAC `c1:B` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)) THEN
        ASM_REWRITE_TAC[] THEN
        TRY(CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC]) THEN
        MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
         [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN
          MAP_EVERY EXISTS_TAC [`i:num`; `z:B`] THEN ASM_REWRITE_TAC[];
          LFT_MEM_TAC]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `tq = {x:B | ?u y. u IN ring_span (r,f) (h:A->B) t /\ y IN b /\
                      x = ring_add f u y}` THEN
  SUBGOAL_THEN
   `!x:B. x IN tq <=>
          ?u y. u IN ring_span (r,f) (h:A->B) t /\ y IN b /\
                x = ring_add f u y`
  (LABEL_TAC "tq") THENL
   [EXPAND_TAC "tq" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN tq ==> x IN ring_carrier f` ASSUME_TAC THENL
   [USE_THEN "tq" (fun th -> REWRITE_TAC[th]) THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN LFT_MEM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 f IN (tq:B->bool)` ASSUME_TAC THENL
   [USE_THEN "tq" (fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `ring_0 f:B`] THEN
    REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y:B. x IN tq /\ y IN tq ==> ring_add f x y IN tq`
  ASSUME_TAC THENL
   [USE_THEN "tq" (fun th -> REWRITE_TAC[th]) THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `u1:B` (X_CHOOSE_THEN `y1:B`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
     (X_CHOOSE_THEN `u2:B` (X_CHOOSE_THEN `y2:B`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
    MAP_EVERY EXISTS_TAC [`ring_add f u1 u2:B`; `ring_add f y1 y2:B`] THEN
    REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN tq ==> ring_neg f x IN tq` ASSUME_TAC THENL
   [USE_THEN "tq" (fun th -> REWRITE_TAC[th]) THEN GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `u1:B` (X_CHOOSE_THEN `y1:B`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`ring_neg f u1:B`; `ring_neg f y1:B`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_SPAN_NEG THEN ASM_REWRITE_TAC[];
      LFT_MEM_TAC; LFT_RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c x:B. c IN ring_carrier r /\ x IN tq
            ==> ring_mul f ((h:A->B) c) x IN tq`
  ASSUME_TAC THENL
   [USE_THEN "tq" (fun th -> REWRITE_TAC[th]) THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `u1:B` (X_CHOOSE_THEN `y1:B`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul f ((h:A->B) c) u1`; `ring_mul f ((h:A->B) c) y1`] THEN
    REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:B. u IN ring_span (r,f) (h:A->B) t ==> ring_mul f w u IN tq`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`h:A->B`; `r:A ring`; `f:B ring`; `t:B->bool`;
      `{u:B | u IN ring_carrier f /\ ring_mul f w u IN tq}`]
     RING_SPAN_MINIMAL) THEN
    REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC;
        LFT_MEM_AS `ring_0 f:B`;
        MAP_EVERY X_GEN_TAC [`u1:B`; `u2:B`] THEN STRIP_TAC THEN
        CONJ_TAC THENL
         [LFT_MEM_TAC;
          LFT_MEM_AS `ring_add f (ring_mul f w u1) (ring_mul f w u2):B`];
        MAP_EVERY X_GEN_TAC [`c:A`; `u1:B`] THEN STRIP_TAC THEN
        CONJ_TAC THENL
         [LFT_MEM_TAC;
          LFT_MEM_AS `ring_mul f ((h:A->B) c) (ring_mul f w u1)`];
        ALL_TAC];
      SIMP_TAC[]] THEN
    X_GEN_TAC `u1:B` THEN EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN TRY(CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC]) THEN
    USE_THEN "tq" (fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC o MATCH_MP
     (ARITH_RULE `i <= e ==> i = e \/ SUC i <= e`)) THENL
     [MAP_EVERY EXISTS_TAC [`ring_mul f c0 z:B`; `ring_mul f z y0:B`] THEN
      REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_TAC];
      MAP_EVERY EXISTS_TAC
       [`ring_mul f (ring_pow f w (SUC i)) z:B`; `ring_0 f:B`] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
         [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN
          MAP_EVERY EXISTS_TAC [`SUC i`; `z:B`] THEN ASM_REWRITE_TAC[];
          LFT_MEM_TAC];
        LFT_MEM_TAC;
        REWRITE_TAC[ring_pow] THEN LFT_RING_WITH []]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN tq ==> ring_mul f w x IN tq` ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN
    USE_THEN "tq" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `u1:B` (X_CHOOSE_THEN `y1:B`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    SUBGOAL_THEN `ring_mul f w u1 IN (tq:B->bool)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "tq" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `u2:B` (X_CHOOSE_THEN `y2:B`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`u2:B`; `ring_add f y2 (ring_mul f w y1):B`] THEN
    REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN a2 ==> x IN tq` ASSUME_TAC THENL
   [REMOVE_THEN "tq" (fun pth ->
      REWRITE_TAC[GSYM SUBSET] THEN EXPAND_TAC "a2" THEN
      MATCH_MP_TAC RING_SPAN_MINIMAL THEN ASM_REWRITE_TAC[I_THM] THEN
      CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_ACTS THEN
        MAP_EVERY EXISTS_TAC [`r:A ring`; `h:A->B`; `w:B`] THEN
        ASM_REWRITE_TAC[SUBSET];
        ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `z:B` THEN STRIP_TAC THEN
      REWRITE_TAC[pth]) THEN
    MAP_EVERY EXISTS_TAC [`ring_mul f (ring_1 f) z:B`; `ring_0 f:B`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_SPAN_INC THEN REWRITE_TAC[RING_1; IN_ELIM_THM] THEN
      EXISTS_TAC `0` THEN REWRITE_TAC[LE_0; ring_pow];
      LFT_MEM_TAC;
      LFT_RING_WITH []];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:B) IN tq` MP_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "tq" (fun th -> REWRITE_TAC[th])]);;

the_interface := mg_lift_bundle1_saved_interface;;
type_invention_error := mg_lift_bundle1_saved_tie;;
