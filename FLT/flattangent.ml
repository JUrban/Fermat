(* ========================================================================= *)
(* The flat tangent bound at p. It is the clause flat_tangent_bound qb (v,m) *)
(* k rb pl of twpresentationflat.ml for p odd, k finite of characteristic p  *)
(* and rb flat at v. FLAT_TANGENT_BOUND_QBAR (FLT/unipotentflat.ml)          *)
(* proves it from U and det rb = chi_p on the decomposition group (A5-det),  *)
(* by the lemmas of this file. U is the theorem                              *)
(* PADIC_UNIPOTENT_FLAT_TANGENT_CLASSES_BOUND of FLT/unipotentflat.ml,       *)
(* polymorphic in C; it is used with c at the concrete type that             *)
(* PADIC_EMBEDDING_OVER_PLACE gives.                                         *)
(*                                                                           *)
(* - The det pairing D(x,y) = x0 y1 - x1 y0 on k^2 composed with an additive *)
(*   character ch of k is a perfect pairing of V = k^2 with itself, and it   *)
(*   is Galois-equivariant when the action has determinant chi_p.            *)
(* - Models of V (A4', A5'): if V is flat and some inertia element acts on   *)
(*   the p-th roots of unity by a power n0 with n0 =/= 1 mod p, then V has a *)
(*   unipotent model (a local Cartier dual), or a connected model, or an     *)
(*   ordinary line (FLAT_GALOIS_MODULE_PADIC_CASES_2); with det = chi_p the  *)
(*   Cartier dual of a connected model of V is a unipotent model of V        *)
(*   (FLAT_GALOIS_MODULE_PADIC_CONNECTED_DUAL_2).                            *)
(* - The ordinary case (B3): the classes of the continuous crossed           *)
(*   homomorphisms of ad with a flat tangent lift lie in a finite subspace   *)
(*   of H^1(G,ad) of dimension at most h^0(G,ad) + 1                         *)
(*   (PADIC_ORDINARY_FLAT_TANGENT_CLASSES_BOUND, from hopfkummer.ml's        *)
(*   FLAT_EXTENSION_PADIC_ORDINARY_UNIT (B1), ordinaryunit.ml's              *)
(*   PADIC_ORDINARY_UNIT_CLASSES_BOUND (B2) and localfield_twistkummer.ml's  *)
(*   twisted line bound).                                                    *)
(* - The scalar class (A6): a nonzero continuous additive a: G -> k whose    *)
(*   scalar cocycle a.1 has a flat tangent lift                              *)
(*   (FLAT_GALOIS_MODULE_PADIC_SCALAR_EXTENSION), from the Frobenius orbit   *)
(*   of a root of unity and the module induced from it.                      *)
(* - From ad to ad^0: for p odd, H^1(G,ad^0) -> H^1(G,ad) is injective and   *)
(*   the class of a.1 is not in its image, so the preimage of a bound for ad *)
(*   is a bound for ad^0 (TRACE_ZERO_COHOMOLOGY_1_PREIMAGE_BOUND).           *)
(* - The bridge from a place (v,m) of qb to the p-adic side (A7): an         *)
(*   embedding of qb into an algebraic closure of Q_p over the place,        *)
(*   flatness and the determinant moved along local_galois_to_global, and    *)
(*   the transport of a trace-zero bound on the p-adic side to               *)
(*   flat_tangent_bound (FLAT_TANGENT_BOUND_OF_PADIC).                       *)
(* - The assembly stands behind U in FLT/unipotentflat.ml: U and the         *)
(*   three cases give the bound for ad (PADIC_FLAT_TANGENT_CLASSES_BOUND),   *)
(*   A6 and the preimage give it for the trace-zero condition cocycles       *)
(*   (PADIC_FLAT_TRACE_ZERO_CLASSES_BOUND), and A7 gives the bound           *)
(*   (FLAT_TANGENT_BOUND_QBAR).                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 35 theorems of this file are kept.  *)

needs "FLT/hopfkummer.ml";;
needs "FLT/twpresentationflat.ml";;
needs "FLT/localfield_twistkummer.ml";;
needs "FLT/flatcoords.ml";;
needs "FLT/finite_field_characters.ml";;

(* ------------------------------------------------------------------------- *)
(* The det pairing on k^2 and additive characters. D(u x,u y) = det(u)       *)
(* D(x,y) for an endomorphism u (FREE_MODULE_2_DET_PAIRING). A finite field  *)
(* of characteristic p has an additive character ch = z^Tr with values in    *)
(* the p-th roots of unity of c, nontrivial for z of order p                 *)
(* (FINITE_FIELD_NONTRIVIAL_ADDITIVE_CHARACTER), and ch(N a) = ch(a)^N       *)
(* (ADDITIVE_CHARACTER_SCALAR), both of FLT/finite_field_characters.ml. The  *)
(* pairing ch(D(n,x)) separates points                                       *)
(* (FREE_MODULE_2_DET_CHARACTER_SEPARATES), is bimultiplicative              *)
(* (FREE_MODULE_2_DET_CHARACTER_PAIRING), and for t acting on the p-th roots *)
(* of unity by chi(t), ch(D(u n,u x)) = t(ch(D(n,x))) when det u = chi(t)    *)
(* (FREE_MODULE_2_DET_CHARACTER_GALOIS). These are the hypotheses of         *)
(* flatcases.ml's FLAT_GALOIS_MODULE_CARTIER_DUAL_PAIRING for V with itself. *)
(*                                                                           *)
(* FINITE_FIELD_NONTRIVIAL_ADDITIVE_CHARACTER and ADDITIVE_CHARACTER_SCALAR  *)
(* are in FLT/finite_field_characters.ml.                                    *)
(* ------------------------------------------------------------------------- *)

let FREE_MODULE_2_DET_PAIRING = prove
 (`!(k:K ring) u x y.
        ~(ring_1 k = ring_0 k) /\
        module_homomorphism k
          (free_module k {i:num | i < 2},free_module k {i | i < 2}) u /\
        x IN group_carrier(FST(free_module k {i:num | i < 2})) /\
        y IN group_carrier(FST(free_module k {i:num | i < 2}))
        ==> ring_sub k (ring_mul k (u x 0) (u y 1))
                       (ring_mul k (u x 1) (u y 0)) =
            ring_mul k (module_det k (free_module k {i | i < 2}) u)
                       (ring_sub k (ring_mul k (x 0) (y 1))
                                   (ring_mul k (x 1) (y 0)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_DET_FREE_MODULE; FINITE_NUMSEG_LT] THEN
  MP_TAC(ISPECL [`k:K ring`; `x:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:K ring`; `y:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY (fun (i,j) ->
    MP_TAC(ISPECL [`k:K ring`; `u:(num->K)->num->K`; i; j]
      FREE_MODULE_2_ENDOMORPHISM_ENTRIES) THEN
    ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC)
   [`0`,`0`; `0`,`1`; `1`,`0`; `1`,`1`] THEN
  ASM_SIMP_TAC[RING_DET_LT_2] THEN
  MAP_EVERY (fun (v,j) ->
    MP_TAC(ISPECL [`k:K ring`; `u:(num->K)->num->K`; v; j]
      FREE_MODULE_2_ENDOMORPHISM_APPLY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH];
                    DISCH_THEN(fun th -> REWRITE_TAC[last(CONJUNCTS th)])])
   [`x:num->K`,`0`; `x:num->K`,`1`; `y:num->K`,`0`; `y:num->K`,`1`] THEN
  RING_ATOMS_TAC THEN ASM_REWRITE_TAC[]);;

let FREE_MODULE_2_DET_CHARACTER_SEPARATES =
  let lemma0 = prove
   (`!(f:K ring) a u0 u1 v0 v1.
       field f /\ a IN ring_carrier f /\ u0 IN ring_carrier f /\
       u1 IN ring_carrier f /\ v0 IN ring_carrier f /\ v1 IN ring_carrier f /\
       ~(u0 = v0)
       ==> ring_sub f
            (ring_mul f u0 (ring_mul f (ring_inv f (ring_sub f u0 v0)) a))
            (ring_mul f u1 (ring_0 f)) =
           ring_add f a
            (ring_sub f
              (ring_mul f v0 (ring_mul f (ring_inv f (ring_sub f u0 v0)) a))
              (ring_mul f v1 (ring_0 f)))`,
    FIELD_TAC)
  and lemma1 = prove
   (`!(f:K ring) a u0 u1 v0 v1.
       field f /\ a IN ring_carrier f /\ u0 IN ring_carrier f /\
       u1 IN ring_carrier f /\ v0 IN ring_carrier f /\ v1 IN ring_carrier f /\
       ~(u1 = v1)
       ==> ring_sub f (ring_mul f u0 (ring_0 f))
            (ring_mul f u1 (ring_mul f (ring_inv f (ring_sub f v1 u1)) a)) =
           ring_add f a
            (ring_sub f (ring_mul f v0 (ring_0 f))
              (ring_mul f v1 (ring_mul f (ring_inv f (ring_sub f v1 u1)) a)))`,
    FIELD_TAC) in
  prove
 (`!(k:K ring) (c:C ring) ch u v.
        field k /\ field c /\
        (!a. a IN ring_carrier k ==> ch a IN ring_carrier c) /\
        (!a b. a IN ring_carrier k /\ b IN ring_carrier k
               ==> ch(ring_add k a b) = ring_mul c (ch a) (ch b)) /\
        ch(ring_0 k) = ring_1 c /\
        (?a. a IN ring_carrier k /\ ~(ch a = ring_1 c)) /\
        u IN group_carrier(FST(free_module k {j:num | j < 2})) /\
        v IN group_carrier(FST(free_module k {j:num | j < 2})) /\
        (!y. y IN group_carrier(FST(free_module k {j:num | j < 2}))
             ==> ch(ring_sub k (ring_mul k (u 0) (y 1))
                                (ring_mul k (u 1) (y 0))) =
                 ch(ring_sub k (ring_mul k (v 0) (y 1))
                                (ring_mul k (v 1) (y 0))))
        ==> u = v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a. a IN ring_carrier k ==> ~((ch:K->C) a = ring_0 c)`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:K` THEN DISCH_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`b:K`; `ring_neg k b:K`] o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_add")) (concl th))) THEN
    ASM_SIMP_TAC[RING_NEG; RING_ADD_RNEG; RING_MUL_LZERO] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y b. y IN group_carrier(FST(free_module k {j:num | j < 2})) /\
          b IN ring_carrier k /\
          ring_sub k (ring_mul k ((u:num->K) 0) (y 1))
                     (ring_mul k (u 1) (y 0)) =
          ring_add k b (ring_sub k (ring_mul k ((v:num->K) 0) (y 1))
                                   (ring_mul k (v 1) (y 0)))
          ==> (ch:K->C) b = ring_1 c`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `y:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
    MP_TAC(ISPECL [`k:K ring`; `v:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ABBREV_TAC `dv = ring_sub k (ring_mul k ((v:num->K) 0) (y 1))
                                (ring_mul k (v 1) (y 0))` THEN
    SUBGOAL_THEN `(dv:K) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "dv" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    EXISTS_TAC `c:C ring` THEN EXISTS_TAC `(ch:K->C) dv` THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_1; RING_MUL_LID] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:num->K` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `u:num->K`)) (concl th) &&
        is_imp(snd(strip_forall(concl th))))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `u:num->K`; `v:num->K`] FREE_MODULE_2_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `u:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:K ring`; `v:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  CONJ_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  UNDISCH_TAC `~((ch:K->C) a = ring_1 c)` THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `~((u:num->K) 0 = v 0)` then
      EXISTS_TAC `RESTRICTION {j:num | j < 2}
        (\j. if j = 0 then ring_0 k
             else ring_mul k (ring_inv k (ring_sub k ((u:num->K) 0) (v 0))) a)`
    else if concl th = `~((u:num->K) 1 = v 1)` then
      EXISTS_TAC `RESTRICTION {j:num | j < 2}
        (\j. if j = 0
             then ring_mul k (ring_inv k (ring_sub k ((v:num->K) 1) (u 1))) a
             else ring_0 k)`
    else NO_TAC) THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
     REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
     REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
     ASM_SIMP_TAC[RING_0; RING_MUL; RING_INV; RING_SUB];
     ALL_TAC]) THEN
  REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN CONV_TAC NUM_REDUCE_CONV THEN
  FIRST_ASSUM(fun th ->
    if concl th = `~((u:num->K) 0 = v 0)` then MATCH_MP_TAC lemma0
    else if concl th = `~((u:num->K) 1 = v 1)` then MATCH_MP_TAC lemma1
    else NO_TAC) THEN
  ASM_REWRITE_TAC[]);;

let FREE_MODULE_2_DET_CHARACTER_PAIRING = prove
 (`!(k:K ring) (c:C ring) ch bp.
        field k /\ field c /\
        (!a. a IN ring_carrier k ==> ch a IN ring_carrier c) /\
        (!a b. a IN ring_carrier k /\ b IN ring_carrier k
               ==> ch(ring_add k a b) = ring_mul c (ch a) (ch b)) /\
        ch(ring_0 k) = ring_1 c /\
        (?a. a IN ring_carrier k /\ ~(ch a = ring_1 c)) /\
        (!n x. bp n x =
               ch(ring_sub k (ring_mul k (n 0) (x 1))
                              (ring_mul k (n 1) (x 0))))
        ==> (!n x. n IN group_carrier(FST(free_module k {j:num | j < 2})) /\
                   x IN group_carrier(FST(free_module k {j:num | j < 2}))
                   ==> bp n x IN ring_carrier c) /\
            (!n. n IN group_carrier(FST(free_module k {j:num | j < 2}))
                 ==> bp n (group_id(FST(free_module k {j:num | j < 2}))) =
                     ring_1 c) /\
            (!n x y. n IN group_carrier(FST(free_module k {j:num | j < 2})) /\
                     x IN group_carrier(FST(free_module k {j:num | j < 2})) /\
                     y IN group_carrier(FST(free_module k {j:num | j < 2}))
                     ==> bp n (group_mul (FST(free_module k {j:num | j < 2}))
                                x y) =
                         ring_mul c (bp n x) (bp n y)) /\
            (!n n' x. n IN group_carrier(FST(free_module k {j:num | j < 2})) /\
                      n' IN group_carrier(FST(free_module k {j:num | j < 2})) /\
                      x IN group_carrier(FST(free_module k {j:num | j < 2}))
                      ==> bp (group_mul (FST(free_module k {j:num | j < 2}))
                               n n') x =
                          ring_mul c (bp n x) (bp n' x)) /\
            (!n n'. n IN group_carrier(FST(free_module k {j:num | j < 2})) /\
                    n' IN group_carrier(FST(free_module k {j:num | j < 2})) /\
                    (!x. x IN group_carrier(FST(free_module k {j:num | j < 2}))
                         ==> bp n x = bp n' x)
                    ==> n = n')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUM_LIST(MAP_EVERY (fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP FREE_MODULE_2_IN_CARRIER th)
    with Failure _ -> ALL_TAC)) THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      is_imp(snd(strip_forall(concl th))) &&
      (let c = rand(snd(strip_forall(concl th))) in
       is_comb c && is_comb(rator c) &&
       rand c = `ring_carrier(c:C ring)`))) THEN
    RING_CARRIER_TAC;
    REWRITE_TAC[FREE_MODULE_OPERATIONS; RESTRICTION; IN_ELIM_THM; ARITH] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_REFL; RING_0; RING_MUL];
    W(fun (asl,w) ->
      let r = rand w in
      let b = rand(lhand r) and d = rand(rand r) in
      TRANS_TAC EQ_TRANS
       (mk_comb(`ch:K->C`, list_mk_comb(`ring_add (k:K ring)`, [b; d])))) THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
      RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN RING_CARRIER_TAC];
    W(fun (asl,w) ->
      let r = rand w in
      let b = rand(lhand r) and d = rand(rand r) in
      TRANS_TAC EQ_TRANS
       (mk_comb(`ch:K->C`, list_mk_comb(`ring_add (k:K ring)`, [b; d])))) THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
      RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN RING_CARRIER_TAC];
    MATCH_MP_TAC FREE_MODULE_2_DET_CHARACTER_SEPARATES THEN
    MAP_EVERY EXISTS_TAC [`k:K ring`; `c:C ring`; `ch:K->C`] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `a:K` THEN ASM_REWRITE_TAC[]]);;

let FREE_MODULE_2_DET_CHARACTER_GALOIS = prove
 (`!(k:K ring) (c:C ring) ch z t u n x.
        field k /\ integral_domain c /\
        z IN ring_carrier c /\ ring_order c z = ring_char k /\
        ~(ring_char k = 0) /\ ring_automorphism c t /\
        (!a. a IN ring_carrier k
             ==> ch a IN ring_carrier c /\
                 ring_pow c (ch a) (ring_char k) = ring_1 c) /\
        (!a b. a IN ring_carrier k /\ b IN ring_carrier k
               ==> ch(ring_add k a b) = ring_mul c (ch a) (ch b)) /\
        ch(ring_0 k) = ring_1 c /\
        module_homomorphism k
          (free_module k {j:num | j < 2},free_module k {j | j < 2}) u /\
        module_det k (free_module k {j:num | j < 2}) u =
        ring_of_int k (cyclotomic_character c (ring_char k) t) /\
        n IN group_carrier(FST(free_module k {j:num | j < 2})) /\
        x IN group_carrier(FST(free_module k {j:num | j < 2}))
        ==> ch(ring_sub k (ring_mul k (u n 0) (u x 1))
                           (ring_mul k (u n 1) (u x 0))) =
            t(ch(ring_sub k (ring_mul k (n 0) (x 1))
                             (ring_mul k (n 1) (x 0))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `p = ring_char(k:K ring)` THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`; `z:C`; `t:C->C`]
    CYCLOTOMIC_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_int k (cyclotomic_character c p (t:C->C)) =
    ring_of_num (k:K ring) (num_of_int(cyclotomic_character c p t))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM NUM_OF_INT] THEN
    UNDISCH_TAC `cyclotomic_character c p (t:C->C) IN
                 group_carrier(unit_group(integer_mod_ring p))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_SIMP_TAC[INTEGER_MOD_RING; LE_1; IN_ELIM_THM] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 k:K = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `u:(num->K)->num->K`; `n:num->K`; `x:num->K`]
    FREE_MODULE_2_DET_PAIRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MAP_EVERY (fun v ->
    MP_TAC(ISPECL [`k:K ring`; v] FREE_MODULE_2_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [`n:num->K`; `x:num->K`] THEN
  ABBREV_TAC `N = num_of_int(cyclotomic_character c p (t:C->C))` THEN
  ABBREV_TAC
   `be = ring_sub k (ring_mul k ((n:num->K) 0) ((x:num->K) 1))
                    (ring_mul k (n 1) (x 0))` THEN
  SUBGOAL_THEN `(be:K) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "be" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `c:C ring`; `ch:K->C`; `N:num`; `be:K`]
    ADDITIVE_CHARACTER_SCALAR) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Models of V. FLAT_GALOIS_MODULE_PADIC_CASES_2 is flatcases.ml's           *)
(* FLAT_GALOIS_MODULE_PADIC_CASES for V itself instead of V x V: if no line  *)
(* of V is acted on by inertia through the cyclotomic character, V has a     *)
(* unipotent model (FLAT_GALOIS_MODULE_PADIC_UNIPOTENT); if the inertia      *)
(* displacements generate V, it has a connected model                        *)
(* (FLAT_GALOIS_MODULE_PADIC_CONNECTED); otherwise there is an ordinary line *)
(* k u. FLAT_GALOIS_MODULE_PADIC_CONNECTED_DUAL_2 takes the Cartier dual of  *)
(* a connected model of V: with det = chi_p it is a model of V by the        *)
(* pairing ch(D(n,x)), and it is unipotent because the bidual is the         *)
(* connected model (CARTIER_BIDUAL_ALGEBRA_ISOMORPHISM).                     *)
(* ------------------------------------------------------------------------- *)

let FLAT_GALOIS_MODULE_PADIC_CASES_2 = prove
 (`!p (c:C ring) h g (k:K ring) act t0 n0.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        field k /\ ring_char k = p /\
        group_action (galois_group(padic_integer_ring p,c)
                       (h o padic_integer_inclusion p))
         (group_carrier(FST(free_module k {j:num | j < 2}))) act /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))
             ==> module_homomorphism k (free_module k {j:num | j < 2},
                                        free_module k {j | j < 2}) (act t)) /\
        flat_galois_module (padic_integer_ring p,c)
         (h o padic_integer_inclusion p)
         (FST(free_module k {j:num | j < 2})) act /\
        t0 IN group_carrier(galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t0 y) y) < &1) /\
        (!z. z IN ring_carrier c /\ ring_pow c z p = ring_1 c
             ==> t0 z = ring_pow c z n0) /\
        ~((n0 == 1) (mod p))
        ==> (?(s:(num->num->int->bool)ring) hs d e i f.
               hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
               hopf_cocommutative (padic_integer_ring p,s) hs d /\
               finite_algebra (padic_integer_ring p,s) hs /\
               flat_algebra (padic_integer_ring p,s) hs /\
               local_ring(cartier_ring (padic_integer_ring p,s) hs (d,e)) /\
               group_isomorphism
                (hopf_point_group (padic_integer_ring p,s,c)
                  (hs,h o padic_integer_inclusion p) (d,e,i),
                 FST(free_module k {j:num | j < 2})) f /\
               !t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p)) /\
                     q IN hopf_points (padic_integer_ring p,s,c)
                           (hs,h o padic_integer_inclusion p)
                     ==> f(hopf_point_action s t q) = act t (f q)) \/
            (?(s:(num->num->int->bool)ring) hs d e i f.
               hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
               hopf_cocommutative (padic_integer_ring p,s) hs d /\
               finite_algebra (padic_integer_ring p,s) hs /\
               flat_algebra (padic_integer_ring p,s) hs /\
               local_ring s /\
               group_isomorphism
                (hopf_point_group (padic_integer_ring p,s,c)
                  (hs,h o padic_integer_inclusion p) (d,e,i),
                 FST(free_module k {j:num | j < 2})) f /\
               !t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p)) /\
                     q IN hopf_points (padic_integer_ring p,s,c)
                           (hs,h o padic_integer_inclusion p)
                     ==> f(hopf_point_action s t q) = act t (f q)) \/
            (?u. u IN group_carrier(FST(free_module k {j:num | j < 2})) /\
                 ~(u = group_id(FST(free_module k {j:num | j < 2}))) /\
                 (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                          (h o padic_integer_inclusion p))
                      ==> ?a. a IN ring_carrier k /\
                              act t u =
                              SND(free_module k {j:num | j < 2}) a u) /\
                 (!t v. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                            (h o padic_integer_inclusion p)) /\
                        (!y. y IN ring_carrier c /\ g y <= &1
                             ==> g(ring_sub c (t y) y) < &1) /\
                        v IN group_carrier(FST(free_module k {j:num | j < 2}))
                        ==> ?a. a IN ring_carrier k /\
                                act t v =
                                group_mul (FST(free_module k {j:num | j < 2})) v
                                 (SND(free_module k {j:num | j < 2}) a u)) /\
                 (!t n. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                            (h o padic_integer_inclusion p)) /\
                        (!y. y IN ring_carrier c /\ g y <= &1
                             ==> g(ring_sub c (t y) y) < &1) /\
                        (!z. z IN ring_carrier c /\ ring_pow c z p = ring_1 c
                             ==> t z = ring_pow c z n)
                        ==> act t u =
                            SND(free_module k {j:num | j < 2})
                              (ring_of_num k n) u))`,
  let lemma = prove
   (`!f n x:A.
          field f /\ n IN ring_carrier f /\ x IN ring_carrier f /\
          ~(n = ring_1 f)
          ==> x = ring_sub f
                   (ring_mul f (ring_inv f (ring_sub f n (ring_1 f)))
                               (ring_mul f n x))
                   (ring_mul f (ring_inv f (ring_sub f n (ring_1 f))) x)`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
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
  ASSUME_TAC(ISPECL [`k:K ring`; `{j:num | j < 2}`] MODULE_FREE_MODULE) THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                            (h o padic_integer_inclusion p))
        ==> group_homomorphism(FST(free_module k {j:num | j < 2}),
                               FST(free_module k {j:num | j < 2}))
                              ((act:(C->C)->(num->K)->num->K) t) /\
            !a x. a IN ring_carrier k /\
                  x IN group_carrier(FST(free_module k {j:num | j < 2}))
                  ==> act t (SND(free_module k {j:num | j < 2}) a x) =
                      SND(free_module k {j:num | j < 2}) a (act t x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM MODULE_HOMOMORPHISM_GEN] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action] o
    check (fun th -> is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "group_action")) THEN
  ASM_CASES_TAC
   `?u. u IN group_carrier(FST(free_module k {j:num | j < 2})) /\
        ~(u = group_id(FST(free_module k {j:num | j < 2}))) /\
        !t n. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                  (h o padic_integer_inclusion p)) /\
              (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                   ==> g(ring_sub c (t y) y) < &1) /\
              (!z. z IN ring_carrier c /\ ring_pow c z p = ring_1 c
                   ==> t z = ring_pow c z n)
              ==> (act:(C->C)->(num->K)->num->K) t u =
                  group_pow (FST(free_module k {j:num | j < 2})) u n`
  THENL
   [ALL_TAC;
    DISJ1_TAC THEN
    MP_TAC(ISPECL
     [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
      `g:C->real`; `FST(free_module (k:K ring) {j:num | j < 2})`;
      `act:(C->C)->(num->K)->num->K`]
     FLAT_GALOIS_MODULE_PADIC_UNIPOTENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_GROUP_POW_RING_CHAR; FST]; ALL_TAC] THEN
    X_GEN_TAC `x:num->K` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:num->K` o
      REWRITE_RULE[NOT_EXISTS_THM] o check (fun th ->
        is_neg(concl th) && is_exists(rand(concl th)))) THEN
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `u0:num->K` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(ring_of_num k n0 = ring_1(k:K ring))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM RING_OF_NUM_1; RING_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module (k:K ring) (FST(free_module k {j:num | j < 2}),
                       SND(free_module k {j:num | j < 2}))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
   [MODULE_SMUL; MODULE_OF_NUM_SMUL; MODULE_SMUL_DIV]) THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(free_module k {j:num | j < 2})) /\
        (!t n. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               (!z. z IN ring_carrier c /\ ring_pow c z p = ring_1 c
                    ==> t z = ring_pow c z n)
               ==> (act:(C->C)->(num->K)->num->K) t w =
                   group_pow (FST(free_module k {j:num | j < 2})) w n)
        ==> ?x. x IN group_carrier(FST(free_module k {j:num | j < 2})) /\
                w = group_div (FST(free_module k {j:num | j < 2}))
                      (act t0 x) x`
  (LABEL_TAC "cyc") THENL
   [X_GEN_TAC `w:num->K` THEN STRIP_TAC THEN
    ABBREV_TAC
     `ia = ring_inv (k:K ring) (ring_sub k (ring_of_num k n0) (ring_1 k))` THEN
    SUBGOAL_THEN `(ia:K) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "ia" THEN SIMP_TAC[RING_INV; RING_SUB; RING_OF_NUM; RING_1];
      ALL_TAC] THEN
    EXISTS_TAC `SND(free_module k {j:num | j < 2}) ia (w:num->K)` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
     (ASSUME `(t0:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p))`) o
     check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "group_homomorphism")) (concl th))) THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t0:C->C`; `n0:num`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `w:num->K`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`n0:num`; `w:num->K`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_of_num")) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    UNDISCH_TAC
     `(w:num->K) IN group_carrier(FST(free_module k {j:num | j < 2}))` THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; FREE_MODULE_INV_DIV;
                FREE_MODULE_OPERATIONS; IN_ELIM_THM] THEN
    REWRITE_TAC[RESTRICTION_UNIQUE_ALT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "ia" THEN
    MATCH_MP_TAC lemma THEN ASM_SIMP_TAC[RING_OF_NUM; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `SV = {group_div (FST(free_module k {j:num | j < 2}))
           ((act:(C->C)->(num->K)->num->K) t x) x | t,x |
          t IN group_carrier(galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\
          (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
               ==> g(ring_sub c (t y) y) < &1) /\
          x IN group_carrier(FST(free_module k {j:num | j < 2}))}` THEN
  ASM_CASES_TAC
   `group_carrier(subgroup_generated
                   (FST(free_module (k:K ring) {j:num | j < 2})) SV) =
    group_carrier(FST(free_module k {j:num | j < 2}))`
  THENL
   [DISJ2_TAC THEN DISJ1_TAC THEN
    MP_TAC(ISPECL
     [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
      `g:C->real`; `FST(free_module (k:K ring) {j:num | j < 2})`;
      `act:(C->C)->(num->K)->num->K`]
     FLAT_GALOIS_MODULE_PADIC_CONNECTED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN EXISTS_TAC `u0:num->K` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                            (h o padic_integer_inclusion p))
        ==> group_homomorphism(FST(free_module k {j:num | j < 2}),
                               FST(free_module k {j:num | j < 2}))
                              ((act:(C->C)->(num->K)->num->K) t)`
  (LABEL_TAC "hom") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b d. b IN ring_carrier (k:K ring) /\ d IN SV
          ==> SND(free_module k {j:num | j < 2}) b (d:num->K) IN SV`
  (LABEL_TAC "smul") THENL
   [MAP_EVERY X_GEN_TAC [`b:K`; `d:num->K`] THEN EXPAND_TAC "SV" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `t:C->C` (X_CHOOSE_THEN `x:num->K` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`t:C->C`; `SND(free_module k {j:num | j < 2}) b (x:num->K)`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u0:num->K) IN SV` ASSUME_TAC THENL
   [USE_THEN "cyc" (MP_TAC o SPEC `u0:num->K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:num->K` STRIP_ASSUME_TAC) THEN
    EXPAND_TAC "SV" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`t0:C->C`; `x:num->K`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN SV
        ==> (d:num->K) IN group_carrier(FST(free_module k {j:num | j < 2}))`
  (LABEL_TAC "sv") THENL
   [EXPAND_TAC "SV" THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_DIV THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN SV
        ==> ?a. a IN ring_carrier k /\
                d = SND(free_module k {j:num | j < 2}) a (u0:num->K)`
  (LABEL_TAC "line") THENL
   [X_GEN_TAC `d:num->K` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
      is_eq(rand(concl th)) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "subgroup_generated")) (concl th))) THEN
    REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ;
                GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `w:num->K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `u0:num->K`; `d:num->K`; `w:num->K`]
      FREE_MODULE_2_INDEPENDENT_SPAN) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:K` (X_CHOOSE_THEN `b:K` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
    CONJ_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET; IN_INTER]
      SUBGROUP_GENERATED_SUBSET_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP o check (fun th ->
    is_comb(concl th) && is_pair(rand(concl th)) &&
    fst(dest_const(fst(strip_comb(concl th)))) = "module")) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t1:C->C` THEN DISCH_TAC THEN USE_THEN "line" MATCH_MP_TAC THEN
    USE_THEN "cyc" (MP_TAC o SPEC `(act:(C->C)->(num->K)->num->K) t1 u0`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`t:C->C`; `n:num`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
        `g:C->real`; `t1:C->C`; `t:C->C`; `n:num`]
       PADIC_INERTIA_CONJUGATE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ABBREV_TAC
       `t' = group_mul (galois_group(padic_integer_ring p,c)
                         (h o padic_integer_inclusion p))
              (group_inv (galois_group(padic_integer_ring p,c)
                           (h o padic_integer_inclusion p)) t1)
              (group_mul (galois_group(padic_integer_ring p,c)
                           (h o padic_integer_inclusion p)) (t:C->C) t1)` THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `(t':C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) /\
        group_mul (galois_group(padic_integer_ring p,c)
                    (h o padic_integer_inclusion p)) (t:C->C) t1 =
        group_mul (galois_group(padic_integer_ring p,c)
                    (h o padic_integer_inclusion p)) t1 t'`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "t'" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
        MP_TAC(ISPECL
         [`galois_group(padic_integer_ring p,c)
            ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
             padic_integer_inclusion p)`; `t1:C->C`; `t:C->C`]
         (GROUP_RULE
           `!G x y:A. x IN group_carrier G /\ y IN group_carrier G
                      ==> group_mul G y x =
                          group_mul G x (group_mul G (group_inv G x)
                                                     (group_mul G y x))`)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(act:(C->C)->(num->K)->num->K) t (act t1 u0) = act t1 (act t' u0)`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `(act:(C->C)->(num->K)->num->K)
          (group_mul (galois_group(padic_integer_ring p,c)
                       (h o padic_integer_inclusion p)) t t1) u0` THEN
        CONJ_TAC THENL [CONV_TAC SYM_CONV; ASM_REWRITE_TAC[]] THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`t':C->C`; `n:num`] o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `u0:num->K`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "hom" (fun th -> MP_TAC(MATCH_MP th (ASSUME
       `(t1:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                     (h o padic_integer_inclusion p))`))) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th]);
      DISCH_THEN(X_CHOOSE_THEN `x:num->K` STRIP_ASSUME_TAC) THEN
      EXPAND_TAC "SV" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`t0:C->C`; `x:num->K`] THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`t:C->C`; `v:num->K`] THEN STRIP_TAC THEN
    USE_THEN "line" (MP_TAC o SPEC
     `group_div (FST(free_module k {j:num | j < 2}))
        ((act:(C->C)->(num->K)->num->K) t v) v`) THEN
    ANTS_TAC THENL
     [EXPAND_TAC "SV" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`t:C->C`; `v:num->K`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:K` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(act:(C->C)->(num->K)->num->K) t v IN
      group_carrier(FST(free_module k {j:num | j < 2}))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "abelian_group")) THEN
    REWRITE_TAC[abelian_group] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`v:num->K`;
      `group_div (FST(free_module k {j:num | j < 2}))
         ((act:(C->C)->(num->K)->num->K) t v) v`]) THEN
    ASM_SIMP_TAC[GROUP_DIV] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID];
    MAP_EVERY X_GEN_TAC [`t:C->C`; `n:num`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`n:num`; `u0:num->K`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_of_num")) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t:C->C`; `n:num`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `u0:num->K`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

let FLAT_GALOIS_MODULE_PADIC_CONNECTED_DUAL_2 = prove
 (`!p (c:C ring) h (k:K ring) act.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))
             ==> module_homomorphism k (free_module k {j:num | j < 2},
                                        free_module k {j | j < 2}) (act t) /\
                 module_det k (free_module k {j:num | j < 2}) (act t) =
                 ring_of_int k (cyclotomic_character c p t)) /\
        (?(s:(num->num->int->bool)ring) hs d e i f.
               hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
               hopf_cocommutative (padic_integer_ring p,s) hs d /\
               finite_algebra (padic_integer_ring p,s) hs /\
               flat_algebra (padic_integer_ring p,s) hs /\
               local_ring s /\
               group_isomorphism
                (hopf_point_group (padic_integer_ring p,s,c)
                  (hs,h o padic_integer_inclusion p) (d,e,i),
                 FST(free_module k {j:num | j < 2})) f /\
               !t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p)) /\
                     q IN hopf_points (padic_integer_ring p,s,c)
                           (hs,h o padic_integer_inclusion p)
                     ==> f(hopf_point_action s t q) = act t (f q))
        ==> (?(s:(num->num->int->bool)ring) hs d e i f.
               hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
               hopf_cocommutative (padic_integer_ring p,s) hs d /\
               finite_algebra (padic_integer_ring p,s) hs /\
               flat_algebra (padic_integer_ring p,s) hs /\
               local_ring(cartier_ring (padic_integer_ring p,s) hs (d,e)) /\
               group_isomorphism
                (hopf_point_group (padic_integer_ring p,s,c)
                  (hs,h o padic_integer_inclusion p) (d,e,i),
                 FST(free_module k {j:num | j < 2})) f /\
               !t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p)) /\
                     q IN hopf_points (padic_integer_ring p,s,c)
                           (hs,h o padic_integer_inclusion p)
                     ==> f(hopf_point_action s t q) = act t (f q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  SUBGOAL_THEN `PID(padic_integer_ring p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR]; ALL_TAC] THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th =
      `ring_monomorphism(padic_integer_ring p,c:C ring) u`)) THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:K ring`; `c:C ring`; `z:C`]
    FINITE_FIELD_NONTRIVIAL_ADDITIVE_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ch:K->C` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:(num->num->int->bool)ring`;
                 `hs:(num->int->bool)->num->num->int->bool`]
    FINITE_FLAT_ALGEBRA_PID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(num->num->int->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `bp = \n x:num->K. (ch:K->C)
         (ring_sub k (ring_mul k ((n:num->K) 0) (x 1))
                     (ring_mul k (n 1) (x 0)))` THEN
  MP_TAC(ISPECL [`k:K ring`; `c:C ring`; `ch:K->C`;
                 `bp:(num->K)->(num->K)->C`]
    FREE_MODULE_2_DET_CHARACTER_PAIRING) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `a:K` THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "bp" THEN REWRITE_TAC[]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `s:(num->num->int->bool)ring`; `c:C ring`;
    `hs:(num->int->bool)->num->num->int->bool`; `u:(num->int->bool)->C`;
    `d:(num->num->int->bool)->
       ((num->num->int->bool)#(num->num->int->bool)->(num->int->bool))->bool`;
    `e:(num->num->int->bool)->(num->int->bool)`;
    `i:(num->num->int->bool)->num->num->int->bool`;
    `b:(num->num->int->bool)->bool`;
    `FST(free_module (k:K ring) {j:num | j < 2})`;
    `act:(C->C)->(num->K)->num->K`;
    `FST(free_module (k:K ring) {j:num | j < 2})`;
    `act:(C->C)->(num->K)->num->K`;
    `f:((num->num->int->bool)->C)->num->K`;
    `bp:(num->K)->(num->K)->C`]
   FLAT_GALOIS_MODULE_CARTIER_DUAL_PAIRING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`padic_integer_ring p`; `s:(num->num->int->bool)ring`;
                     `c:C ring`; `hs:(num->int->bool)->num->num->int->bool`;
                     `u:(num->int->bool)->C`;
                     `d:(num->num->int->bool)->
                        ((num->num->int->bool)#(num->num->int->bool)->
                         (num->int->bool))->bool`;
                     `e:(num->num->int->bool)->(num->int->bool)`;
                     `i:(num->num->int->bool)->num->num->int->bool`;
                     `b:(num->num->int->bool)->bool`]
        HOPF_POINTS_CARD_CHAR_0) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
        check (fun th -> is_comb(concl th) &&
          (try fst(dest_const(fst(strip_comb(concl th)))) =
               "group_isomorphism" with Failure _ -> false))) THEN
      MP_TAC(ISPECL [`padic_integer_ring p`; `s:(num->num->int->bool)ring`;
                     `c:C ring`; `hs:(num->int->bool)->num->num->int->bool`;
                     `u:(num->int->bool)->C`;
                     `d:(num->num->int->bool)->
                        ((num->num->int->bool)#(num->num->int->bool)->
                         (num->int->bool))->bool`;
                     `e:(num->num->int->bool)->(num->int->bool)`;
                     `i:(num->num->int->bool)->num->num->int->bool`]
        HOPF_POINT_GROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "IMAGE")) (lhs(concl th)))) THEN
      MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM((fun th ->
        let th1 = SPEC `t:C->C` th in
        let th2 = MP th1 (ASSUME (lhand(concl th1))) in
        MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (CONJUNCT1 th2))) o
      check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `act:(C->C)->(num->K)->num->K`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "module_det")) (concl th))) THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN EXPAND_TAC "bp" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC FREE_MODULE_2_DET_CHARACTER_GALOIS THEN
      MAP_EVERY EXISTS_TAC [`c:C ring`; `z:C`] THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
      REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[PRIME_0];
        UNDISCH_TAC `(t:C->C) IN group_carrier
                      (galois_group (padic_integer_ring p,c) u)` THEN
        SIMP_TAC[IN_GALOIS_GROUP]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `f':(((num->num->int->bool)->num->int->bool)->C)->num->K`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:(num->num->int->bool)ring`;
                 `hs:(num->int->bool)->num->num->int->bool`;
                 `d:(num->num->int->bool)->
                    ((num->num->int->bool)#(num->num->int->bool)->
                     (num->int->bool))->bool`;
                 `e:(num->num->int->bool)->(num->int->bool)`;
                 `i:(num->num->int->bool)->num->num->int->bool`;
                 `b:(num->num->int->bool)->bool`]
    CARTIER_DUAL_HOPF_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `bd:((num->num->int->bool)->num->int->bool)->bool`
      STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:(num->num->int->bool)ring`;
                 `hs:(num->int->bool)->num->num->int->bool`;
                 `d:(num->num->int->bool)->
                    ((num->num->int->bool)#(num->num->int->bool)->
                     (num->int->bool))->bool`;
                 `e:(num->num->int->bool)->(num->int->bool)`;
                 `i:(num->num->int->bool)->num->num->int->bool`]
    RING_HOMOMORPHISM_CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`;
                 `cartier_ring
                    (padic_integer_ring p,s:(num->num->int->bool)ring)
                    (hs:(num->int->bool)->num->num->int->bool)
                    (d:(num->num->int->bool)->
                       ((num->num->int->bool)#(num->num->int->bool)->
                        (num->int->bool))->bool,
                     e:(num->num->int->bool)->(num->int->bool))`;
                 `\a. RESTRICTION (ring_carrier(s:(num->num->int->bool)ring))
                        (\x. ring_mul (padic_integer_ring p) a
                              ((e:(num->num->int->bool)->(num->int->bool)) x))`;
                 `bd:((num->num->int->bool)->num->int->bool)->bool`]
    FINITE_FLAT_ALGEBRA_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:(num->num->int->bool)ring`;
                 `hs:(num->int->bool)->num->num->int->bool`;
                 `d:(num->num->int->bool)->
                    ((num->num->int->bool)#(num->num->int->bool)->
                     (num->int->bool))->bool`;
                 `e:(num->num->int->bool)->(num->int->bool)`;
                 `i:(num->num->int->bool)->num->num->int->bool`;
                 `b:(num->num->int->bool)->bool`]
    CARTIER_BIDUAL_ALGEBRA_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_ISOMORPHIC o
    CONJUNCT1 o GEN_REWRITE_RULE I [algebra_isomorphism]) THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_RING_LOCALITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `c:C ring`; `u:(num->int->bool)->C`;
    `FST(free_module (k:K ring) {j:num | j < 2})`;
    `act:(C->C)->(num->K)->num->K`;
    `cartier_ring (padic_integer_ring p,s:(num->num->int->bool)ring)
       (hs:(num->int->bool)->num->num->int->bool)
       (d:(num->num->int->bool)->
          ((num->num->int->bool)#(num->num->int->bool)->
           (num->int->bool))->bool,
        e:(num->num->int->bool)->(num->int->bool))`;
    `\a. RESTRICTION (ring_carrier(s:(num->num->int->bool)ring))
           (\x. ring_mul (padic_integer_ring p) a
                 ((e:(num->num->int->bool)->(num->int->bool)) x))`;
    `cartier_comul (padic_integer_ring p,s:(num->num->int->bool)ring)
       (hs:(num->int->bool)->num->num->int->bool)`;
    `\ph:(num->num->int->bool)->num->int->bool.
       ph (ring_1(s:(num->num->int->bool)ring))`;
    `dual_module_map
       (algebra_module (padic_integer_ring p,s:(num->num->int->bool)ring)
         (hs:(num->int->bool)->num->num->int->bool))
       (i:(num->num->int->bool)->num->num->int->bool)`;
    `f':(((num->num->int->bool)->num->int->bool)->C)->num->K`]
   HOPF_MODEL_UNIPOTENT_ANY_TYPE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The ordinary case (B3). FLAT_GALOIS_MODULE_TANGENT_LIFT_PROD moves        *)
(* flatness from the tangent lift E_z = (FST(free_module (dual_numbers_ring  *)
(* k) {i | i < n}), tangent_lift n k act z) to the product form V x V with   *)
(* (x,y) |-> (act t x, act t y + z t (act t x)) used by flatordinary.ml and  *)
(* hopfkummer.ml, and FLAT_GALOIS_MODULE_PROD_TANGENT_LIFT moves it back.    *)
(* PADIC_ORDINARY_FLAT_TANGENT_CLASSES_BOUND is the ordinary case of U: in   *)
(* ordinaryunit.ml's setting, with an inertia element t0 acting on the p-th  *)
(* roots of unity by n0 =/= 1 mod p, the classes of the continuous crossed   *)
(* homomorphisms of ad with a flat tangent lift lie in a finite submodule of *)
(* H^1(G,ad) of dimension at most h^0(G,ad) + 1. If no lift is flat, the     *)
(* submodule is 0. Otherwise FLAT_EXTENSION_PADIC_ORDINARY_UNIT (B1) for one *)
(* flat lift gives B2's hypothesis that the unit-root inertia acts           *)
(* trivially, PADIC_ORDINARY_UNIT_CLASSES_BOUND (B2) bounds the span of the  *)
(* ordinary unit classes, and B1 for each flat z gives a coboundary dX with  *)
(* z + dX an ordinary unit cocycle in the class of z. B2 uses the twisted    *)
(* line bound, which localfield_twistkummer.ml proves                        *)
(* (PADIC_TWISTED_CYCLOTOMIC_LINE_COHOMOLOGY_1).                             *)
(* ------------------------------------------------------------------------- *)

let FLAT_GALOIS_MODULE_TANGENT_LIFT_PROD = prove
 (`!(r:R ring) (w:W ring) (u:R->W) (k:K ring) (n:num) act z.
        ring_homomorphism(r,w) u /\
        (!t x. t IN group_carrier(galois_group(r,w) u) /\
               x IN group_carrier(FST(free_module k {i:num | i < n}))
               ==> act t x IN
                   group_carrier(FST(free_module k {i:num | i < n})) /\
                   z t x IN
                   group_carrier(FST(free_module k {i:num | i < n}))) /\
        flat_galois_module (r,w) u
         (FST(free_module (dual_numbers_ring k) {i:num | i < n}))
         (tangent_lift n k act z)
        ==> flat_galois_module (r,w) u
             (prod_group (FST(free_module k {i:num | i < n}))
                         (FST(free_module k {i:num | i < n})))
             (\t (x,y). act t x,
                        group_mul (FST(free_module k {i:num | i < n})) (act t y)
                          (z t (act t x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!v w. v IN group_carrier(FST(free_module (k:K ring) {i:num | i < n})) /\
          w IN group_carrier(FST(free_module k {i:num | i < n}))
          ==> RESTRICTION {i:num | i < n} (FST o dual_vector n v w) = v /\
              RESTRICTION {i:num | i < n} (SND o dual_vector n v w) = w`
  (LABEL_TAC "dvc") THENL [MESON_TAC[DUAL_VECTOR_COMPONENTS]; ALL_TAC] THEN
  W(fun (asl,w) ->
    MP_TAC(ISPECL [`r:R ring`; `w:W ring`; `u:R->W`;
      `FST(free_module (dual_numbers_ring (k:K ring)) {i:num | i < n})`;
      `tangent_lift n (k:K ring) (act:(W->W)->(num->K)->num->K)
         (z:(W->W)->(num->K)->num->K)`;
      rand(rator w); rand w;
      `\y:num->K#K. RESTRICTION {i:num | i < n} (FST o y),
                    RESTRICTION {i:num | i < n} (SND o y)`]
     FLAT_GALOIS_MODULE_ISOMORPHIC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM; PROD_GROUP; SUBSET;
                    FORALL_IN_IMAGE] THEN
        REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_DUAL_VECTOR;
                    DUAL_VECTOR_OPERATIONS; IN_CROSS] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
            USE_THEN "dvc" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
              (ASSUME `(v:num->K) IN group_carrier(FST(free_module (k:K ring)
                          {i:num | i < n}))`)
              (ASSUME `(w':num->K) IN group_carrier(FST(free_module (k:K ring)
                          {i:num | i < n}))`))]) THEN
            ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
            USE_THEN "dvc" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
              (ASSUME `(v:num->K) IN group_carrier(FST(free_module (k:K ring)
                          {i:num | i < n}))`)
              (ASSUME `(w':num->K) IN group_carrier(FST(free_module (k:K ring)
                          {i:num | i < n}))`))]) THEN
            USE_THEN "dvc" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
              (ASSUME `(v':num->K) IN group_carrier(FST(free_module (k:K ring)
                          {i:num | i < n}))`)
              (ASSUME `(w'':num->K) IN group_carrier(FST(free_module (k:K ring)
                          {i:num | i < n}))`))]) THEN
            USE_THEN "dvc" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
              (MATCH_MP GROUP_MUL (CONJ
                (ASSUME `(v:num->K) IN group_carrier(FST(free_module (k:K ring)
                            {i:num | i < n}))`)
                (ASSUME `(v':num->K) IN group_carrier(FST(free_module (k:K ring)
                            {i:num | i < n}))`)))
              (MATCH_MP GROUP_MUL (CONJ
                (ASSUME `(w':num->K) IN group_carrier(FST(free_module (k:K ring)
                            {i:num | i < n}))`)
                (ASSUME `(w'':num->K) IN
                   group_carrier(FST(free_module (k:K ring)
                            {i:num | i < n}))`))))]) THEN
            CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
      REWRITE_TAC[EXTENSION; IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
        MAP_EVERY X_GEN_TAC [`v:num->K`; `w':num->K`] THEN EQ_TAC THENL
         [DISCH_THEN(X_CHOOSE_THEN `y:num->K#K` STRIP_ASSUME_TAC) THEN
          FIRST_X_ASSUM(MP_TAC o MATCH_MP DUAL_VECTOR_PARTS) THEN
          ASM_REWRITE_TAC[] THEN MESON_TAC[];
          STRIP_TAC THEN EXISTS_TAC `dual_vector n (v:num->K) (w':num->K)` THEN
          ASM_SIMP_TAC[DUAL_VECTOR_IN_FREE_MODULE] THEN
          USE_THEN "dvc" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
            (ASSUME `(v:num->K) IN group_carrier(FST(free_module (k:K ring)
                        {i:num | i < n}))`)
            (ASSUME `(w':num->K) IN group_carrier(FST(free_module (k:K ring)
                        {i:num | i < n}))`))])];
      REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`k:K ring`; `n:num`; `v:num->K`; `w':num->K`;
                       `v':num->K`;
                       `w'':num->K`] DUAL_VECTOR_EQ) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
          can (find_term (fun x -> is_const x &&
            fst(dest_const x) = "dual_vector")) (concl th))) THEN
        USE_THEN "dvc" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
          (ASSUME `(v:num->K) IN group_carrier(FST(free_module (k:K ring)
                      {i:num | i < n}))`)
          (ASSUME `(w':num->K) IN group_carrier(FST(free_module (k:K ring)
                      {i:num | i < n}))`))]) THEN
        USE_THEN "dvc" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
          (ASSUME `(v':num->K) IN group_carrier(FST(free_module (k:K ring)
                      {i:num | i < n}))`)
          (ASSUME `(w'':num->K) IN group_carrier(FST(free_module (k:K ring)
                      {i:num | i < n}))`))]) THEN
        REWRITE_TAC[PAIR_EQ]];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN X_GEN_TAC `t:W->W` THEN
      DISCH_TAC THEN REWRITE_TAC[FORALL_DUAL_VECTOR] THEN
      MAP_EVERY X_GEN_TAC [`v:num->K`; `y:num->K`] THEN STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (CONJ
        (ASSUME `(t:W->W) IN group_carrier(galois_group(r,w) (u:R->W))`)
        (ASSUME `(v:num->K) IN group_carrier(FST(free_module (k:K ring)
                    {i:num | i < n}))`)) o
        SPECL [`t:W->W`; `v:num->K`] o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `act:(W->W)->(num->K)->num->K`)) (concl th))) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (CONJ
        (ASSUME `(t:W->W) IN group_carrier(galois_group(r,w) (u:R->W))`)
        (ASSUME `(y:num->K) IN group_carrier(FST(free_module (k:K ring)
                    {i:num | i < n}))`)) o
        SPECL [`t:W->W`; `y:num->K`] o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `act:(W->W)->(num->K)->num->K`)) (concl th))) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (CONJ
        (ASSUME `(t:W->W) IN group_carrier(galois_group(r,w) (u:R->W))`)
        (ASSUME `(act:(W->W)->(num->K)->num->K) t v IN
                 group_carrier(FST(free_module (k:K ring) {i:num | i < n}))`)) o
        SPECL [`t:W->W`; `(act:(W->W)->(num->K)->num->K) t v`] o
        check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `act:(W->W)->(num->K)->num->K`)) (concl th))) THEN
      REWRITE_TAC[MATCH_MP TANGENT_LIFT_DUAL_VECTOR (CONJ
        (ASSUME `(v:num->K) IN group_carrier(FST(free_module (k:K ring)
                    {i:num | i < n}))`)
        (ASSUME `(y:num->K) IN group_carrier(FST(free_module (k:K ring)
                    {i:num | i < n}))`))] THEN
      USE_THEN "dvc" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
        (ASSUME `(v:num->K) IN group_carrier(FST(free_module (k:K ring)
                    {i:num | i < n}))`)
        (ASSUME `(y:num->K) IN group_carrier(FST(free_module (k:K ring)
                    {i:num | i < n}))`))]) THEN
      USE_THEN "dvc" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
        (ASSUME `(act:(W->W)->(num->K)->num->K) t v IN
                 group_carrier(FST(free_module (k:K ring) {i:num | i < n}))`)
        (MATCH_MP GROUP_MUL (CONJ
          (ASSUME `(act:(W->W)->(num->K)->num->K) t y IN
                   group_carrier(FST(free_module (k:K ring) {i:num | i < n}))`)
          (ASSUME `(z:(W->W)->(num->K)->num->K) t
                     ((act:(W->W)->(num->K)->num->K) t (v:num->K)) IN
                   group_carrier(FST(free_module (k:K ring)
                     {i:num | i < n}))`))))])]);;

let FLAT_GALOIS_MODULE_PROD_TANGENT_LIFT = prove
 (`!(r:R ring) (w:W ring) (u:R->W) (k:K ring) (n:num) act z.
        ring_homomorphism(r,w) u /\
        (!t x. t IN group_carrier(galois_group(r,w) u) /\
               x IN group_carrier(FST(free_module k {i:num | i < n}))
               ==> act t x IN
                   group_carrier(FST(free_module k {i:num | i < n})) /\
                   z t x IN
                   group_carrier(FST(free_module k {i:num | i < n}))) /\
        flat_galois_module (r,w) u
         (prod_group (FST(free_module k {i:num | i < n}))
                     (FST(free_module k {i:num | i < n})))
         (\t (x,y). act t x,
                    group_mul (FST(free_module k {i:num | i < n})) (act t y)
                      (z t (act t x)))
        ==> flat_galois_module (r,w) u
             (FST(free_module (dual_numbers_ring k) {i:num | i < n}))
             (tangent_lift n k act z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`r:R ring`; `w:W ring`; `u:R->W`;
    `prod_group (FST(free_module (k:K ring) {i:num | i < n}))
                (FST(free_module (k:K ring) {i:num | i < n}))`;
    `\t (x,y). (act:(W->W)->(num->K)->num->K) t x,
               group_mul (FST(free_module (k:K ring) {i:num | i < n}))
                 (act t y) ((z:(W->W)->(num->K)->num->K) t (act t x))`;
    `FST(free_module (dual_numbers_ring (k:K ring)) {i:num | i < n})`;
    `tangent_lift n (k:K ring) (act:(W->W)->(num->K)->num->K)
       (z:(W->W)->(num->K)->num->K)`;
    `\p:(num->K)#(num->K). dual_vector n (FST p) (SND p)`]
   FLAT_GALOIS_MODULE_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM; PROD_GROUP; SUBSET;
                FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[DUAL_VECTOR_IN_FREE_MODULE];
      REWRITE_TAC[CONJUNCT1 DUAL_VECTOR_OPERATIONS];
      REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
      MESON_TAC[DUAL_VECTOR_PARTS; DUAL_VECTOR_IN_FREE_MODULE];
      REWRITE_TAC[PAIR_EQ] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `n:num`] DUAL_VECTOR_EQ) THEN
      ASM_SMT_TAC[]];
    REWRITE_TAC[PROD_GROUP; FORALL_PAIR_THM; IN_CROSS] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TANGENT_LIFT_DUAL_VECTOR]]);;

let PADIC_ORDINARY_FLAT_TANGENT_CLASSES_BOUND = prove
 (`!p (c:C ring) h g (k:K ring) act u t0 n0.
        prime p /\ ~(p = 2) /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        discrete_group_module k (galois_group(padic_number_field p,c) h)
          (krull_topology(padic_number_field p,c) h)
          (free_module k {j:num | j < 2}) act /\
        u IN group_carrier(FST(free_module k {j:num | j < 2})) /\
        ~(u = group_id(FST(free_module k {j:num | j < 2}))) /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> ?a. a IN ring_carrier k /\
                     act t u = SND(free_module k {j:num | j < 2}) a u) /\
        (!t v. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               v IN group_carrier(FST(free_module k {j:num | j < 2}))
               ==> ?a. a IN ring_carrier k /\
                       act t v =
                       group_mul (FST(free_module k {j:num | j < 2})) v
                         (SND(free_module k {j:num | j < 2}) a u)) /\
        (!t n. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                    ==> t y = ring_pow c y n)
               ==> act t u =
                   SND(free_module k {j:num | j < 2}) (ring_of_num k n) u) /\
        t0 IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t0 y) y) < &1) /\
        (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
             ==> t0 y = ring_pow c y n0) /\
        ~((n0 == 1) (mod p))
        ==> ?Lt. submodule k
                   (group_continuous_cohomology
                      (galois_group(padic_number_field p,c) h)
                      (krull_topology(padic_number_field p,c) h)
                      (hom_module k (free_module k {j:num | j < 2},
                                    free_module k {j | j < 2}))
                      (hom_module_action
                           (galois_group(padic_number_field p,c) h)
                         (free_module k {j:num | j < 2}) act act) 1) Lt /\
                 FINITE Lt /\
                 module_dimension k
                  (subgroup_generated
                     (FST(group_continuous_cohomology
                        (galois_group(padic_number_field p,c) h)
                        (krull_topology(padic_number_field p,c) h)
                        (hom_module k (free_module k {j:num | j < 2},
                                      free_module k {j | j < 2}))
                        (hom_module_action (galois_group(padic_number_field p,c)
                           h) (free_module k {j:num | j < 2}) act act) 1)) Lt,
                   SND(group_continuous_cohomology
                        (galois_group(padic_number_field p,c) h)
                        (krull_topology(padic_number_field p,c) h)
                        (hom_module k (free_module k {j:num | j < 2},
                                      free_module k {j | j < 2}))
                        (hom_module_action (galois_group(padic_number_field p,c)
                           h) (free_module k {j:num | j < 2}) act act) 1)) <=
                 module_dimension k
                  (group_continuous_cohomology
                     (galois_group(padic_number_field p,c) h)
                     (krull_topology(padic_number_field p,c) h)
                     (hom_module k (free_module k {j:num | j < 2},
                                   free_module k {j | j < 2}))
                     (hom_module_action (galois_group(padic_number_field p,c) h)
                        (free_module k {j:num | j < 2}) act act) 0) + 1 /\
                 {right_coset
                    (subgroup_generated
                      (FST(group_cochains (galois_group(padic_number_field p,c)
                          h)
                        (hom_module k (free_module k {j:num | j < 2},
                                      free_module k {j | j < 2})) 1))
                      (group_continuous_cocycles
                         (galois_group(padic_number_field p,c) h)
                         (krull_topology(padic_number_field p,c) h)
                         (hom_module k (free_module k {j:num | j < 2},
                                       free_module k {j | j < 2}))
                         (hom_module_action (galois_group(padic_number_field
                             p,c) h) (free_module k {j:num | j < 2}) act act)
                         1))
                    (group_continuous_coboundaries
                       (galois_group(padic_number_field p,c) h)
                       (krull_topology(padic_number_field p,c) h)
                       (hom_module k (free_module k {j:num | j < 2},
                                     free_module k {j | j < 2}))
                       (hom_module_action (galois_group(padic_number_field p,c)
                          h) (free_module k {j:num | j < 2}) act act) 1)
                    (RESTRICTION
                      (group_tuples (galois_group(padic_number_field p,c) h) 1)
                      (\t. z(t 0))) | z |
                  z IN continuous_crossed_homomorphisms
                         (galois_group(padic_number_field p,c) h)
                         (krull_topology(padic_number_field p,c) h)
                         (hom_module k (free_module k {j:num | j < 2},
                                       free_module k {j | j < 2}))
                         (hom_module_action (galois_group(padic_number_field
                             p,c) h) (free_module k {j:num | j < 2}) act act) /\
                  flat_galois_module (padic_integer_ring p,c)
                    (h o padic_integer_inclusion p)
                    (FST(free_module (dual_numbers_ring k) {i:num | i < 2}))
                    (tangent_lift 2 k act z)} SUBSET Lt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    ring_homomorphism(padic_number_field p,c) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION);
      SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) =
    galois_group(padic_number_field p,c) h`
  (LABEL_TAC "GQ") THENL
   [MATCH_MP_TAC GALOIS_GROUP_FIELD_OF_FRACTIONS THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      PADIC_INTEGER_RING_EMBEDDED) THEN
    ASM_REWRITE_TAC[] THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `3 <= p` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(p = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(p = 0) /\
    module (k:K ring) (free_module k {j:num | j < 2}) /\
    module k
        (hom_module k
         (free_module k {j:num | j < 2},free_module k {j | j < 2})) /\
    module k
        (product_module
         (group_carrier(galois_group(padic_number_field p,(c:C ring)) h))
         (\g. hom_module k
          (free_module k {j:num | j < 2},free_module k {j | j < 2}))) /\
    FINITE(group_carrier(FST(free_module k {j:num | j < 2}))) /\
    profinite_group (galois_group(padic_number_field p,c) h)
        (krull_topology(padic_number_field p,c) h) /\
    topological_group (galois_group(padic_number_field p,c) h)
        (krull_topology(padic_number_field p,c) h)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ;
                 MODULE_FREE_MODULE; MODULE_HOM_MODULE; FINITE_FREE_MODULE;
                 FINITE_NUMSEG_LT; TOPOLOGICAL_GROUP_KRULL_TOPOLOGY] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN
      SIMP_TAC[MODULE_HOM_MODULE; MODULE_FREE_MODULE];
      MATCH_MP_TAC PROFINITE_GALOIS_GROUP THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module (k:K ring)
       (galois_group(padic_number_field p,(c:C ring)) h)
       (krull_topology(padic_number_field p,c) h)
       (hom_module k (free_module k {j:num | j < 2},free_module k {j | j < 2}))
       (hom_module_action (galois_group(padic_number_field p,c) h)
        (free_module k {j:num | j < 2}) act act)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_ADJOINT THEN
    ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module (k:K ring) (galois_group(padic_number_field p,(c:C ring)) h)
       (free_module k {j:num | j < 2}) act /\
    group_module k (galois_group(padic_number_field p,c) h)
        (hom_module k
         (free_module k {j:num | j < 2},free_module k {j | j < 2}))
        (hom_module_action (galois_group(padic_number_field p,c) h)
         (free_module k {j:num | j < 2}) act act)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [discrete_group_module] o check (fun th ->
        try fst(dest_const(repeat rator (concl th))) =
            "discrete_group_module"
        with Failure _ -> false));
    ALL_TAC] THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "actmh")) o GEN_REWRITE_RULE I [group_module] o
    check (fun th -> aconv (concl th)
      `group_module (k:K ring)
          (galois_group(padic_number_field p,(c:C ring)) h)
          (free_module k {j:num | j < 2}) act`)) THEN
  FIRST_ASSUM(LABEL_TAC "actin" o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> aconv (concl th)
      `group_module (k:K ring)
          (galois_group(padic_number_field p,(c:C ring)) h)
          (free_module k {j:num | j < 2}) act`)) THEN
  SUBGOAL_THEN
   `module (k:K ring)
       (group_continuous_cohomology
        (galois_group(padic_number_field p,(c:C ring)) h)
        (krull_topology(padic_number_field p,c) h)
        (hom_module k
         (free_module k {j:num | j < 2},free_module k {j | j < 2}))
        (hom_module_action (galois_group(padic_number_field p,c) h)
         (free_module k {j:num | j < 2}) act act) 1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[SUBMODULE_GEN; subgroup_of; SUBSET; GSYM CONJ_ASSOC]
   (ISPECL
        [`k:K ring`; `galois_group(padic_number_field p,(c:C ring)) h`;
         `krull_topology(padic_number_field p,(c:C ring)) h`; `hom_module
         (k:K ring) (free_module k {j:num | j < 2},free_module k {j | j < 2})`;
         `hom_module_action (galois_group(padic_number_field p,(c:C ring)) h)
         (free_module (k:K ring) {j:num | j < 2}) act act`]
     SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ccsub") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ccmul")
      ASSUME_TAC)))) THEN
  MP_TAC(ISPECL
       [`k:K ring`;
        `FST(product_module
         (group_carrier(galois_group(padic_number_field p,(c:C ring)) h))
         (\g. hom_module (k:K ring)
          (free_module k {j:num | j < 2},free_module k {j | j < 2})))`;
        `SND(product_module
         (group_carrier(galois_group(padic_number_field p,(c:C ring)) h))
         (\g. hom_module (k:K ring)
          (free_module k {j:num | j < 2},free_module k {j | j < 2})))`]
    MODULE_IMP_ABELIAN_GROUP) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
       [`k:K ring`; `galois_group(padic_number_field p,(c:C ring)) h`;
        `krull_topology(padic_number_field p,(c:C ring)) h`; `hom_module
        (k:K ring) (free_module k {j:num | j < 2},free_module k {j | j < 2})`;
        `hom_module_action (galois_group(padic_number_field p,(c:C ring)) h)
        (free_module (k:K ring) {j:num | j < 2}) act act`]
     PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pcc" o REWRITE_RULE[SUBSET]) THEN
  SUBGOAL_THEN
   `!z. z IN continuous_crossed_homomorphisms
       (galois_group(padic_number_field p,(c:C ring)) h)
       (krull_topology(padic_number_field p,c) h)
       (hom_module (k:K ring)
        (free_module k {j:num | j < 2},free_module k {j | j < 2}))
       (hom_module_action (galois_group(padic_number_field p,c) h)
        (free_module k {j:num | j < 2}) act act) /\
        flat_galois_module (padic_integer_ring p,c)
          (h o padic_integer_inclusion p)
          (FST(free_module (dual_numbers_ring k) {i:num | i < 2}))
          (tangent_lift 2 k act z)
        ==> (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
                 ==> module_homomorphism k
                     (free_module k {j:num | j < 2},free_module k
                      {j:num | j < 2}) (act t) /\
                     module_homomorphism k
                         (free_module k {j:num | j < 2},free_module k
                          {j:num | j < 2}) (z t)) /\
            flat_galois_module (padic_integer_ring p,c)
              (h o padic_integer_inclusion p)
              (prod_group (FST(free_module k {j:num | j < 2}))
                   (FST(free_module k {j:num | j < 2})))
              (\t (x,y). act t x,
                         group_mul (FST(free_module k {j:num | j < 2}))
                             (act t y) (z t (act t x)))`
  (LABEL_TAC "A") THENL
   [X_GEN_TAC `z:(C->C)->(num->K)->num->K` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!t. t IN group_carrier(galois_group(padic_number_field p,(c:C ring)) h)
          ==> module_homomorphism k
              (free_module (k:K ring) {j:num | j < 2},free_module k
               {j:num | j < 2})
               ((z:(C->C)->(num->K)->num->K) t)`
    (LABEL_TAC "ztmh") THENL
     [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      UNDISCH_TAC `(z:(C->C)->(num->K)->num->K) IN
          continuous_crossed_homomorphisms
          (galois_group(padic_number_field p,(c:C ring)) h)
          (krull_topology(padic_number_field p,c) h)
          (hom_module (k:K ring)
           (free_module k {j:num | j < 2},free_module k {j | j < 2}))
          (hom_module_action (galois_group(padic_number_field p,c) h)
           (free_module k {j:num | j < 2}) act act)` THEN
      REWRITE_TAC[continuous_crossed_homomorphisms; crossed_homomorphisms;
                  IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `t:C->C` o CONJUNCT1 o CONJUNCT2 o
                 CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
           [`k:K ring`; `free_module (k:K ring) {j:num | j < 2}`; `free_module
            (k:K ring) {j:num | j < 2}`] HOM_MODULE_GEN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t x. t IN group_carrier(galois_group(padic_number_field p,(c:C ring)) h)
         /\ x IN group_carrier(FST(free_module (k:K ring) {j:num | j < 2}))
            ==> (z:(C->C)->(num->K)->num->K) t x IN
                group_carrier(FST(free_module k {j:num | j < 2}))`
    (LABEL_TAC "ztin") THENL
     [MAP_EVERY X_GEN_TAC [`t:C->C`; `x:num->K`] THEN STRIP_TAC THEN
      USE_THEN "ztmh" (MP_TAC o C MP
        (ASSUME `(t:C->C) IN
             group_carrier(galois_group(padic_number_field p,(c:C ring)) h)`) o
            SPEC `t:C->C`) THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `c:C ring`;
                   `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
                    padic_integer_inclusion p`;
                   `k:K ring`; `2`; `act:(C->C)->(num->K)->num->K`;
                   `z:(C->C)->(num->K)->num->K`]
      FLAT_GALOIS_MODULE_TANGENT_LIFT_PROD) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`t:C->C`; `x:num->K`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [USE_THEN "actin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "ztin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN CONJ_TAC THENL
       [USE_THEN "actmh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "ztmh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?z0. z0 IN continuous_crossed_homomorphisms
       (galois_group(padic_number_field p,(c:C ring)) h)
       (krull_topology(padic_number_field p,c) h)
       (hom_module (k:K ring)
        (free_module k {j:num | j < 2},free_module k {j | j < 2}))
       (hom_module_action (galois_group(padic_number_field p,c) h)
        (free_module k {j:num | j < 2}) act act) /\
         flat_galois_module (padic_integer_ring p,c)
           (h o padic_integer_inclusion p)
           (FST(free_module (dual_numbers_ring k) {i:num | i < 2}))
           (tangent_lift 2 k act z0)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `z0:(C->C)->(num->K)->num->K` STRIP_ASSUME_TAC)
        THEN
    USE_THEN "A" (MP_TAC o SPEC `z0:(C->C)->(num->K)->num->K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
       `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
       `k:K ring`; `act:(C->C)->(num->K)->num->K`;
       `z0:(C->C)->(num->K)->num->K`; `u:num->K`; `t0:C->C`; `n0:num`]
      FLAT_EXTENSION_PADIC_ORDINARY_UNIT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "GQ" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `X0:(num->K)->num->K`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (LABEL_TAC "d0")))))) THEN
    SUBGOAL_THEN
     `!t v. t IN group_carrier(galois_group(padic_number_field p,(c:C ring)) h)
            /\ (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                 ==> g(ring_sub c (t y) y) < &1) /\
            (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                 ==> t y = y) /\
            (!b. b IN ring_carrier c /\ g b = &1 /\
                 (!s. s IN group_carrier(galois_group(padic_number_field p,c)
                                          h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (s y) y) < &1)
                      ==> s(ring_pow c b p) = ring_pow c b p)
                 ==> t b = b) /\
            v IN group_carrier(FST(free_module (k:K ring) {j:num | j < 2}))
            ==> act t v = v`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "d0" (MP_TAC o SPECL [`t:C->C`; `v:num->K`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
       `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
       `k:K ring`; `act:(C->C)->(num->K)->num->K`; `u:num->K`]
      PADIC_ORDINARY_UNIT_CLASSES_BOUND) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> EXISTS_TAC(rand(lhand(concl th))) THEN
                         STRIP_ASSUME_TAC th) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `z:(C->C)->(num->K)->num->K`
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
    USE_THEN "A" (MP_TAC o SPEC `z:(C->C)->(num->K)->num->K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
       `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
       `k:K ring`; `act:(C->C)->(num->K)->num->K`;
       `z:(C->C)->(num->K)->num->K`; `u:num->K`; `t0:C->C`; `n0:num`]
      FLAT_EXTENSION_PADIC_ORDINARY_UNIT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "GQ" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `X:(num->K)->num->K`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "a")
        (CONJUNCTS_THEN2 (LABEL_TAC "b") (CONJUNCTS_THEN2 (LABEL_TAC "c")
          (LABEL_TAC "d")))))) THEN
    SUBGOAL_THEN
     `RESTRICTION (group_carrier(FST(free_module (k:K ring) {j:num | j < 2})))
         (X:(num->K)->num->K) IN
      group_carrier(FST(hom_module k
            (free_module k {j:num | j < 2},free_module k {j | j < 2})))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
           [`k:K ring`; `free_module (k:K ring) {j:num | j < 2}`; `free_module
            (k:K ring) {j:num | j < 2}`] HOM_MODULE_GEN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
      MP_TAC(ISPECL
           [`k:K ring`; `free_module (k:K ring) {j:num | j < 2}`; `free_module
            (k:K ring) {j:num | j < 2}`; `X:(num->K)->num->K`]
        MODULE_HOMOMORPHISM_RESTRICTION_GEN) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `pX = RESTRICTION
         (group_carrier(galois_group(padic_number_field p,(c:C ring)) h))
            (\g. group_mul
                 (FST(hom_module (k:K ring)
                   (free_module k {j:num | j < 2},free_module k {j | j < 2})))
                   (hom_module_action (galois_group(padic_number_field p,c) h)
                        (free_module k {j:num | j < 2}) act act g
                     (RESTRICTION
                          (group_carrier(FST(free_module k {j:num | j < 2})))
                       (X:(num->K)->num->K)))
                   (group_inv
                        (FST(hom_module k
                          (free_module k {j:num | j < 2},free_module k
                           {j | j < 2})))
                     (RESTRICTION
                          (group_carrier(FST(free_module k {j:num | j < 2})))
                          X)))` THEN
    ABBREV_TAC
     `z' = group_mul
         (FST(product_module
           (group_carrier(galois_group(padic_number_field p,(c:C ring)) h))
           (\g. hom_module (k:K ring)
            (free_module k {j:num | j < 2},free_module k {j | j < 2}))))
         (z:(C->C)->(num->K)->num->K) pX` THEN
    SUBGOAL_THEN
     `(pX:(C->C)->(num->K)->num->K) IN
      principal_crossed_homomorphisms
          (galois_group(padic_number_field p,(c:C ring)) h)
          (hom_module (k:K ring)
           (free_module k {j:num | j < 2},free_module k {j | j < 2}))
          (hom_module_action (galois_group(padic_number_field p,c) h)
           (free_module k {j:num | j < 2}) act act)`
    ASSUME_TAC THENL
     [EXPAND_TAC "pX" THEN
      REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
      EXISTS_TAC `RESTRICTION
          (group_carrier(FST(free_module (k:K ring) {j:num | j < 2})))
                   (X:(num->K)->num->K)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(pX:(C->C)->(num->K)->num->K) IN continuous_crossed_homomorphisms
         (galois_group(padic_number_field p,(c:C ring)) h)
         (krull_topology(padic_number_field p,c) h)
         (hom_module (k:K ring)
          (free_module k {j:num | j < 2},free_module k {j | j < 2}))
         (hom_module_action (galois_group(padic_number_field p,c) h)
          (free_module k {j:num | j < 2}) act act) /\
      (z':(C->C)->(num->K)->num->K) IN continuous_crossed_homomorphisms
          (galois_group(padic_number_field p,c) h)
          (krull_topology(padic_number_field p,c) h)
          (hom_module k
           (free_module k {j:num | j < 2},free_module k {j | j < 2}))
          (hom_module_action (galois_group(padic_number_field p,c) h)
           (free_module k {j:num | j < 2}) act act)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [USE_THEN "pcc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN EXPAND_TAC "z'" THEN
        USE_THEN "ccmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(z:(C->C)->(num->K)->num->K) IN
         group_carrier(FST(product_module
           (group_carrier(galois_group(padic_number_field p,(c:C ring)) h))
           (\g. hom_module (k:K ring)
            (free_module k {j:num | j < 2},free_module k {j | j < 2})))) /\
      (pX:(C->C)->(num->K)->num->K) IN
          group_carrier(FST(product_module
            (group_carrier(galois_group(padic_number_field p,c) h))
            (\g. hom_module k
             (free_module k {j:num | j < 2},free_module k {j | j < 2})))) /\
      (z':(C->C)->(num->K)->num->K) IN
          group_carrier(FST(product_module
            (group_carrier(galois_group(padic_number_field p,c) h))
            (\g. hom_module k
             (free_module k {j:num | j < 2},free_module k {j | j < 2}))))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN USE_THEN "ccsub" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_div
         (FST(product_module
           (group_carrier(galois_group(padic_number_field p,(c:C ring)) h))
           (\g. hom_module (k:K ring)
            (free_module k {j:num | j < 2},free_module k {j | j < 2}))))
         (z':(C->C)->(num->K)->num->K) z =
      (pX:(C->C)->(num->K)->num->K)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
           [`FST(product_module
             (group_carrier(galois_group(padic_number_field p,(c:C ring)) h))
             (\g. hom_module (k:K ring)
              (free_module k {j:num | j < 2},free_module k {j | j < 2})))`;
            `z':(C->C)->(num->K)->num->K`;
                     `z:(C->C)->(num->K)->num->K`;
                     `pX:(C->C)->(num->K)->num->K`] ABELIAN_GROUP_DIV_EQ) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t v. t IN group_carrier(galois_group(padic_number_field p,(c:C ring)) h)
         /\ v IN group_carrier(FST(free_module (k:K ring) {j:num | j < 2}))
            ==> (z':(C->C)->(num->K)->num->K) t v =
                group_mul (FST(free_module k {j:num | j < 2}))
                    ((z:(C->C)->(num->K)->num->K) t v)
                  (group_div (FST(free_module k {j:num | j < 2}))
                    (act t ((X:(num->K)->num->K)
                      (act (group_inv (galois_group(padic_number_field p,c) h)
                            t) v)))
                    (X v))`
    (LABEL_TAC "zq") THENL
     [MAP_EVERY X_GEN_TAC [`t:C->C`; `v:num->K`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `act (group_inv (galois_group(padic_number_field p,(c:C ring)) h) t)
           (v:num->K) IN
           group_carrier(FST(free_module (k:K ring) {j:num | j < 2}))`
      ASSUME_TAC THENL
       [USE_THEN "actin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        rhs(concl th) = `z':(C->C)->(num->K)->num->K` &&
        is_comb(lhs(concl th)) &&
        (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "group_mul"
         with Failure _ -> false))) THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        rhs(concl th) = `pX:(C->C)->(num->K)->num->K` &&
        is_comb(lhs(concl th)) &&
        (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "RESTRICTION"
         with Failure _ -> false))) THEN
      REWRITE_TAC[product_module; FST; PRODUCT_GROUP; RESTRICTION] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
           [`k:K ring`; `free_module (k:K ring) {j:num | j < 2}`; `free_module
            (k:K ring) {j:num | j < 2}`] HOM_MODULE_GEN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[HOM_MODULE_INV; hom_module_action; RESTRICTION;
                  group_div] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
       [`k:K ring`; `galois_group(padic_number_field p,(c:C ring)) h`;
        `krull_topology(padic_number_field p,(c:C ring)) h`; `hom_module
        (k:K ring) (free_module k {j:num | j < 2},free_module k {j | j < 2})`;
        `hom_module_action (galois_group(padic_number_field p,(c:C ring)) h)
        (free_module (k:K ring) {j:num | j < 2}) act act`;
                   `z':(C->C)->(num->K)->num->K`]
      CONTINUOUS_CROSSED_HOMOMORPHISM_COCYCLE_1) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
         [`k:K ring`; `galois_group(padic_number_field p,(c:C ring)) h`;
          `krull_topology(padic_number_field p,(c:C ring)) h`; `hom_module
          (k:K ring)
          (free_module k {j:num | j < 2},free_module k {j | j < 2})`;
          `hom_module_action (galois_group(padic_number_field p,(c:C ring)) h)
          (free_module (k:K ring) {j:num | j < 2}) act act`;
                   `z:(C->C)->(num->K)->num->K`]
      CONTINUOUS_CROSSED_HOMOMORPHISM_COCYCLE_1) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
         [`k:K ring`; `galois_group(padic_number_field p,(c:C ring)) h`;
          `krull_topology(padic_number_field p,(c:C ring)) h`; `hom_module
          (k:K ring)
          (free_module k {j:num | j < 2},free_module k {j | j < 2})`;
          `hom_module_action (galois_group(padic_number_field p,(c:C ring)) h)
          (free_module (k:K ring) {j:num | j < 2}) act act`;
                   `RESTRICTION
                       (group_tuples
                        (galois_group(padic_number_field p,(c:C ring)) h) 1)
                      (\t. (z':(C->C)->(num->K)->num->K) (t 0))`;
                   `RESTRICTION
                       (group_tuples
                        (galois_group(padic_number_field p,(c:C ring)) h) 1)
                      (\t. (z:(C->C)->(num->K)->num->K) (t 0))`]
      GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    W(fun (asl,w) ->
      let _,l = strip_comb(rand w) in
      let h1 = el 1 l and ou = el 2 l in
      MP_TAC(ISPECL [`k:K ring`; mk_icomb(`FST:A#B->A`,h1);
                     mk_icomb(`SND:A#B->B`,h1); ou]
        MODULE_SPAN_SUPERSET_GEN)) THEN
    REWRITE_TAC[PAIR; SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
           [`k:K ring`; `galois_group(padic_number_field p,(c:C ring)) h`;
            `krull_topology(padic_number_field p,(c:C ring)) h`; `hom_module
            (k:K ring)
            (free_module k {j:num | j < 2},free_module k {j | j < 2})`;
            `hom_module_action
            (galois_group(padic_number_field p,(c:C ring)) h)
            (free_module (k:K ring) {j:num | j < 2}) act act`; `1`]
        CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `RESTRICTION
          (group_tuples (galois_group(padic_number_field p,(c:C ring)) h) 1)
                    (\t. (z':(C->C)->(num->K)->num->K) (t 0))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `z':(C->C)->(num->K)->num->K` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      USE_THEN "zq" (MP_TAC o SPECL [`t:C->C`; `u:num->K`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "a" (MP_TAC o SPEC `t:C->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
        USE_THEN "zq" (MP_TAC o SPECL [`t:C->C`; `v:num->K`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "b" (MP_TAC o SPECL [`t:C->C`; `v:num->K`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        USE_THEN "zq" (MP_TAC o SPECL [`t:C->C`; `u:num->K`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "c" (MP_TAC o SPEC `t:C->C`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
      REPEAT STRIP_TAC THEN
      USE_THEN "zq" (MP_TAC o SPECL [`t:C->C`; `v:num->K`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "d" (MP_TAC o SPECL [`t:C->C`; `v:num->K`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    W(fun (asl,w) ->
      let h1 = rand(rator(lhand(snd(dest_exists w)))) in
      let fh1 = mk_icomb(`FST:A#B->A`,h1) and sh1 = mk_icomb(`SND:A#B->B`,h1) in
      let gid = mk_icomb(`group_id:A group->A`,fh1) in
      let s0 = mk_setenum([gid],type_of gid) in
      let sg =
          mk_comb(mk_icomb(`subgroup_generated:A group->(A->bool)->A group`,
                                fh1),s0) in
      EXISTS_TAC s0 THEN
      MP_TAC(ISPECL [`k:K ring`; fh1; sh1] SUBMODULE_TRIVIAL) THEN
      REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; fh1; sh1; s0] MODULE_SUBMODULE) THEN
      REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; mk_pair(sg,sh1)] MODULE_DIMENSION_TRIVIAL))
          THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FST] THEN
      MATCH_MP_TAC TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL THEN
      REWRITE_TAC[SUBSET_REFL];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    REWRITE_TAC[LE_0; FINITE_SING; SUBSET; IN_ELIM_THM] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_neg(concl th) && is_exists(dest_neg(concl th)))) THEN
    SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The scalar class (A6). Generic sums: for x, y n-th roots of               *)
(* unity in a field, sum_{l<n} x^l y^(n-l) = n if x = y and 0 otherwise      *)
(* (RING_SUM_ROOTS_OF_UNITY_ORTHOGONAL), so with 1/n the values of c on a    *)
(* finite set X of n-th roots of unity are recovered from the sums sum_{x in *)
(* X} x^l c(x) (RING_SUM_ROOTS_OF_UNITY_PROJECTION), and sum_x x^j g(x) h(x) *)
(* is a combination of products of such sums                                 *)
(* (RING_SUM_ROOTS_OF_UNITY_COMULTIPLICATION). The comultiplication of a     *)
(* subring generated by functions with that property has it too (in         *)
(* flatcoords.ml, FUNCTION_ALGEBRA_COMULTIPLICATION_SUBRING_GENERATED), and  *)
(* integrality in a product ring is pointwise (flatcoords.ml's               *)
(* INTEGRAL_ELEMENT_PRODUCT_RING_POINTWISE).                                 *)
(* With flatrep.ml's FLAT_GALOIS_MODULE_FUNCTION_ALGEBRA this makes the      *)
(* induced module Ind_X M = (X -> M), (t F)(x) = t(F(t^-1 x)), flat for any  *)
(* finite G-stable set X of m-th roots of unity with 1/m in r                *)
(* (FLAT_GALOIS_MODULE_INDUCED_ROOTS_OF_UNITY).                              *)
(* For Q_p: with Q the order of the residue field of Z_p, the Frobenius      *)
(* orbit X = {z^(Q^i)} of a primitive (Q^p - 1)-th root of unity z has p     *)
(* elements, every t in G permutes it by a Frobenius power, and some t moves *)
(* z; so lambda(z^(Q^i)) = i in k and a(t) = lambda(t z) satisfy lambda(t x) *)
(* = lambda(x) + a(t), with a additive, locally constant and nonzero         *)
(* (PADIC_FROBENIUS_ORBIT_CHARACTER). The product form of E_{a.1} embeds in  *)
(* Ind_X V by (x,y) |-> (w |-> y - lambda(w) x), so it is flat               *)
(* (FLAT_GALOIS_MODULE_PADIC_SCALAR_EXTENSION_PROD, by finflat.ml's          *)
(* FLAT_GALOIS_MODULE_MONOMORPHIC_PREIMAGE), and so is the tangent lift of   *)
(* a.1 (FLAT_GALOIS_MODULE_PADIC_SCALAR_EXTENSION).                          *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_ROOTS_OF_UNITY_ORTHOGONAL = prove
 (`!(w:W ring) n x y.
        field w /\ x IN ring_carrier w /\ y IN ring_carrier w /\
        ring_pow w x n = ring_1 w /\ ring_pow w y n = ring_1 w
        ==> ring_sum w {l | l < n}
              (\l. ring_mul w (ring_pow w x l) (ring_pow w y (n - l))) =
            if x = y then ring_of_num w n else ring_0 w`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS `ring_sum w {l | l < n} (\l:num. ring_1(w:W ring))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GSYM RING_POW_ADD; ARITH_RULE
                   `(l:num) < n ==> l + (n - l) = n`];
      ASM_SIMP_TAC[RING_SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; RING_1;
                   RING_MUL_RID; RING_OF_NUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j <= n
        ==> ring_mul w (ring_sub (w:W ring) x y)
             (ring_sum w {l | l < j}
               (\l. ring_mul w (ring_pow w x l) (ring_pow w y (n - l)))) =
            ring_sub w (ring_mul w (ring_pow w x j) (ring_pow w y (n - j + 1)))
                       (ring_pow w y (n + 1))`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[NUMSEG_CLAUSES_LT; RING_SUM_CLAUSES; SUB_0] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB; RING_POW_0; RING_MUL_LID;
                   RING_POW; RING_SUB_REFL];
      ALL_TAC] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NUMSEG_CLAUSES_LT; RING_SUM_CLAUSES; FINITE_NUMSEG_LT;
                 IN_ELIM_THM; LT_REFL; RING_MUL; RING_POW] THEN
    SUBGOAL_THEN
     `?e. n - j = e + 1 /\ n - SUC j + 1 = e + 1 /\
          n - j + 1 = (e + 1) + 1`
    (X_CHOOSE_THEN `e:num` (fun th -> REWRITE_TAC[th])) THENL
     [EXISTS_TAC `n - SUC j` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`w:W ring`; `{l:num | l < j}`;
      `\l. ring_mul w (ring_pow w x l) (ring_pow w (y:W) (n - l))`]
      RING_SUM) THEN
    SPEC_TAC(`ring_sum w {l | l < j}
      (\l. ring_mul w (ring_pow w x l) (ring_pow w (y:W) (n - l)))`,
      `s:W`) THEN
    GEN_TAC THEN REWRITE_TAC[ring_pow] THEN
    ASM_SIMP_TAC[ISPECL [`w:W ring`; `y:W`; `(e:num) + 1`; `1`] RING_POW_ADD;
                 RING_POW_1] THEN
    MP_TAC(ISPECL [`w:W ring`; `x:W`; `j:num`] RING_POW) THEN
    MP_TAC(ISPECL [`w:W ring`; `y:W`; `(e:num) + 1`] RING_POW) THEN
    MP_TAC(ISPECL [`w:W ring`; `y:W`; `(n:num) + 1`] RING_POW) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_pow w x j:W`,`a:W`) THEN
    SPEC_TAC(`ring_pow w y ((e:num) + 1):W`,`b:W`) THEN
    SPEC_TAC(`ring_pow w y ((n:num) + 1):W`,`c:W`) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      free_in `n:num` (concl th)))) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN RING_TAC;
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[LE_REFL; SUB_REFL] THEN
    ASM_SIMP_TAC[RING_POW_1; ADD_CLAUSES; GSYM ADD1; ring_pow;
                 RING_MUL_LID; RING_MUL_RID; RING_SUB_REFL] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_SUB; RING_SUM; RING_SUB_EQ_0]]);;

let RING_SUM_ROOTS_OF_UNITY_PROJECTION = prove
 (`!(w:W ring) n (X:W->bool) (c:W->W) y a.
        field w /\ FINITE X /\ X SUBSET ring_carrier w /\
        (!x. x IN X ==> ring_pow w x n = ring_1 w) /\
        (!x. x IN X ==> c x IN ring_carrier w) /\ y IN X /\
        a IN ring_carrier w /\ ring_mul w a (ring_of_num w n) = ring_1 w
        ==> ring_mul w a
             (ring_sum w {l | l < n}
               (\l. ring_mul w (ring_pow w y (n - l))
                     (ring_sum w X (\x. ring_mul w (ring_pow w x l) (c x))))) =
            c y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x:W. x IN X ==> x IN ring_carrier w` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:W) IN ring_carrier w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul w a
     (ring_sum w X
       (\x. ring_mul w
             (ring_sum w {l | l < n}
               (\l. ring_mul w (ring_pow w x l) (ring_pow w (y:W) (n - l))))
             ((c:W->W) x)))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w {l | l < n}
       (\l. ring_sum w X
             (\x. ring_mul w (ring_pow w (y:W) (n - l))
                   (ring_mul w (ring_pow w x l) ((c:W->W) x))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      BETA_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
      ASM_SIMP_TAC[RING_POW; RING_MUL];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT] THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN
      REPEAT(FIRST[MATCH_MP_TAC RING_MUL; MATCH_MP_TAC RING_POW] THEN
             REPEAT CONJ_TAC) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC]
    THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:W` THEN DISCH_TAC THEN
    BETA_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w {l | l < n}
       (\l. ring_mul w
             (ring_mul w (ring_pow w x l) (ring_pow w (y:W) (n - l)))
             ((c:W->W) x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      BETA_TAC THEN
      SUBGOAL_THEN
       `ring_pow w (x:W) l IN ring_carrier w /\
        ring_pow w (y:W) (n - l) IN ring_carrier w /\
        (c:W->W) x IN ring_carrier w`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
      W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w) THEN ASM_SIMP_TAC[]);
      MATCH_MP_TAC RING_SUM_RMUL THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_POW; RING_MUL]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul w a
     (ring_sum w X
       (\x. if x = y then ring_mul w (ring_of_num w n) ((c:W->W) y)
            else ring_0 w))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:W` THEN
    DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL [`w:W ring`; `n:num`; `x:W`; `y:W`]
      RING_SUM_ROOTS_OF_UNITY_ORTHOGONAL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_DELTA] THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_MUL_ASSOC; RING_MUL_LID]);;

let RING_SUM_ROOTS_OF_UNITY_COMULTIPLICATION = prove
 (`!(w:W ring) n (X:W->bool) (g:W->W) (h:W->W) a j.
        field w /\ FINITE X /\ X SUBSET ring_carrier w /\
        (!x. x IN X ==> ring_pow w x n = ring_1 w) /\
        (!x. x IN X ==> g x IN ring_carrier w /\ h x IN ring_carrier w) /\
        a IN ring_carrier w /\ ring_mul w a (ring_of_num w n) = ring_1 w
        ==> ring_sum w X
              (\x. ring_mul w (ring_pow w x j) (ring_mul w (g x) (h x))) =
            ring_sum w {l | l < n}
              (\l. ring_mul w
                    (ring_mul w a
                      (ring_sum w X
                        (\x. ring_mul w (ring_pow w x (j + l)) (g x))))
                    (ring_sum w X
                      (\y. ring_mul w (ring_pow w y (n - l)) (h y))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x:W. x IN X ==> x IN ring_carrier w` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. ring_sum w X
          (\x. ring_mul w (ring_pow w x (j + l)) ((g:W->W) x)) =
        ring_sum w X
          (\x. ring_mul w (ring_pow w x l) (ring_mul w (ring_pow w x j) (g x)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:W` THEN
    DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `(x:W) IN ring_carrier w /\ (g:W->W) x IN ring_carrier w`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_ADD] THEN
    SUBGOAL_THEN
     `ring_pow w (x:W) j IN ring_carrier w /\
      ring_pow w (x:W) l IN ring_carrier w`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w) THEN ASM_SIMP_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. ring_sum w X
          (\x. ring_mul w (ring_pow w x l)
                (ring_mul w (ring_pow w x j) ((g:W->W) x))) IN ring_carrier w`
  ASSUME_TAC THENL [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w {l | l < n}
     (\l. ring_sum w X
       (\y. ring_mul w
             (ring_mul w a
               (ring_sum w X
                 (\x. ring_mul w (ring_pow w x l)
                       (ring_mul w (ring_pow w x j) ((g:W->W) x)))))
             (ring_mul w (ring_pow w y (n - l)) ((h:W->W) y))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    BETA_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
    ASM_SIMP_TAC[RING_MUL] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_MUL] THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:W` THEN DISCH_TAC THEN
  BETA_TAC THEN
  SUBGOAL_THEN
   `(y:W) IN ring_carrier w /\ (g:W->W) y IN ring_carrier w /\
    (h:W->W) y IN ring_carrier w /\ ring_pow w y j IN ring_carrier w`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`w:W ring`; `n:num`; `X:W->bool`;
    `\x:W. ring_mul w (ring_pow w x j) ((g:W->W) x)`; `y:W`; `a:W`]
    RING_SUM_ROOTS_OF_UNITY_PROJECTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW];
    BETA_TAC THEN DISCH_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul w ((h:W->W) y)
     (ring_mul w a
       (ring_sum w {l | l < n}
         (\l. ring_mul w (ring_pow w y (n - l))
               (ring_sum w X
                 (\x. ring_mul w (ring_pow w x l)
                       (ring_mul w (ring_pow w x j) ((g:W->W) x)))))))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN
    W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w) THEN ASM_SIMP_TAC[])] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w {l | l < n}
     (\l. ring_mul w (ring_mul w ((h:W->W) y) a)
           (ring_mul w (ring_pow w y (n - l))
             (ring_sum w X
               (\x. ring_mul w (ring_pow w x l)
                     (ring_mul w (ring_pow w x j) ((g:W->W) x))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    BETA_TAC THEN
    SUBGOAL_THEN
     `ring_pow w (y:W) (n - l) IN ring_carrier w /\
      ring_sum w X
       (\x. ring_mul w (ring_pow w x l)
             (ring_mul w (ring_pow w x j) ((g:W->W) x))) IN ring_carrier w`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_SUM]; ALL_TAC] THEN
    W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w) THEN ASM_SIMP_TAC[]);
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; FINITE_NUMSEG_LT] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_SUM]);;

let RING_SUM_NUMSEG_PAIRS = prove
 (`!(r:A ring) m n (g:num#num->A).
        (!a l. a < m /\ l < n ==> g(a,l) IN ring_carrier r)
        ==> ring_sum r {a,l | a IN {i | i < m} /\ l IN {j | j < n}} g =
            ring_sum r {a | a < m} (\a. ring_sum r {l | l < n} (\l. g(a,l)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `{a:num | a < m}`; `\a:num. {l:num | l < n}`;
                 `\a:num l:num. (g:num#num->A)(a,l)`] RING_SUM_SUM_PRODUCT) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let FLAT_GALOIS_MODULE_INDUCED_ROOTS_OF_UNITY = prove
 (`!r w (u:A->W) (M:V group) m (X:W->bool) n mi.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r:A ring,w:W ring)
                                     u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        abelian_group M /\ FINITE(group_carrier M) /\
        (!g. g IN group_carrier(galois_group(r:A ring,w:W ring) u)
             ==> group_homomorphism(M,M) (m g)) /\
        flat_galois_module (r,w) u M m /\
        FINITE X /\ X SUBSET ring_carrier w /\
        (!g x. g IN group_carrier(galois_group(r:A ring,w:W ring) u) /\ x IN X
               ==> g x IN X) /\
        (!x. x IN X ==> ring_pow w x n = ring_1 w) /\
        mi IN ring_carrier r /\ ring_mul w (u mi) (ring_of_num w n) = ring_1 w
        ==> flat_galois_module (r,w) u (product_group X (\x. M))
              (\g z. RESTRICTION X (\x. m g (z (inverse g x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC `MX = product_group (X:W->bool) (\x. (M:V group))` THEN
  SUBGOAL_THEN `!x:W. x IN X ==> x IN ring_carrier w` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(r:A ring,w:W ring) u)
        ==> inverse g IN group_carrier(galois_group(r:A ring,w:W ring) u) /\
            ring_homomorphism(w,w) g /\
            g permutes ring_carrier w /\
            (!a. a IN ring_carrier r ==> g((u:A->W) a) = u a)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
                REWRITE_TAC[MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM th;
                                      MATCH_MP GALOIS_GROUP_PERMUTES th]) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`galois_group(r:A ring,w:W ring) u`; `g:W->W`]
        GROUP_INV) THEN
      ASM_REWRITE_TAC[GALOIS_GROUP];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GALOIS_GROUP_FIXES THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `w:W ring`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier(galois_group(r:A ring,w:W ring) u) /\ x IN X
          ==> g x IN X /\ inverse g x IN X /\ g(inverse g x) = x /\
              inverse g (g x) = x`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `g:W->W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `inverse:(W->W)->W->W`)) (concl th) &&
      not(can (find_term ((=) `X:W->bool`)) (concl th)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (u:A->W) a IN ring_carrier w`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(r:A ring,w:W ring) u` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_mul w ((u:A->W) mi) (ring_of_num w 0) = ring_1 w` THEN
    ASM_SIMP_TAC[RING_OF_NUM_0; RING_MUL_RZERO] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`] FLAT_GALOIS_MODULE_IMP_FUNCTION_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `BM:(V->W)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier M /\ y IN group_carrier M /\ ~(x = y)
          ==> ?f. f IN BM /\ ~((f:V->W) x = f y)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> aconv (concl th)
   `!x y. x IN group_carrier M /\ y IN group_carrier M /\
          (!f. f IN BM ==> (f:V->W) x = f y)
          ==> x = y`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `group_carrier(M:V group)`;
                 `BM:(V->W)->bool`] FUNCTION_ALGEBRA_BASIS_PID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(V->W)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `!f v. f IN BM /\ v IN group_carrier M ==> (f:V->W) v IN ring_carrier w`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `BM subring_of product_ring (group_carrier(M:V group)) (\x. (w:W ring))`
    THEN REWRITE_TAC[subring_of; SUBSET; PRODUCT_RING; IN_CARTESIAN_PRODUCT]
    THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z x. z IN group_carrier MX /\ x IN X ==> (z:W->V) x IN group_carrier M`
  ASSUME_TAC THENL
   [EXPAND_TAC "MX" THEN REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `P = product_ring (group_carrier MX) (\z:W->V. (w:W ring))` THEN
  ABBREV_TAC
   `phf = \(f:V->W) j. RESTRICTION (group_carrier MX)
            (\z:W->V. ring_sum w X
              (\x. ring_mul w (ring_pow w x j) (f(z x))))` THEN
  SUBGOAL_THEN
   `(!f j z. z IN group_carrier MX
             ==> (phf:(V->W)->num->(W->V)->W) f j z =
                 ring_sum w X (\x. ring_mul w (ring_pow w x j) (f(z x)))) /\
    (!f j. (!v. v IN group_carrier M ==> f v IN ring_carrier w)
           ==> phf f j IN
               ring_carrier(P:((W->V)->W) ring))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "phf" THEN EXPAND_TAC "P" THEN CONJ_TAC THENL
     [SIMP_TAC[RESTRICTION];
      REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      SIMP_TAC[RESTRICTION; RING_SUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f j z. z IN group_carrier MX
            ==> (phf:(V->W)->num->(W->V)->W) f (j MOD n) z = phf f j z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:W` THEN
    DISCH_TAC THEN BETA_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`j:num`; `n:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
      [CONJUNCT1 th]) THEN
    SUBGOAL_THEN `(x:W) IN ring_carrier w` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow w (x:W) (j DIV n * n) = ring_1 w` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_MUL_LID; RING_POW];
    ALL_TAC] THEN
  ABBREV_TAC `cst = \a:A. RESTRICTION (group_carrier MX) (\z:W->V. u a:W)` THEN
  ABBREV_TAC
   `BX = ring_carrier(subring_generated (P:((W->V)->W) ring)
          ({(phf:(V->W)->num->(W->V)->W) f j | f IN b /\ j < n} UNION
           IMAGE (cst:A->(W->V)->W) (ring_carrier r)))` THEN
  SUBGOAL_THEN
   `(!a z. a IN ring_carrier r /\ z IN group_carrier MX
           ==> (cst:A->(W->V)->W) a z = u a) /\
    (!a. a IN ring_carrier r ==> cst a IN ring_carrier P)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "cst" THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[RESTRICTION; PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `BX subring_of (P:((W->V)->W) ring) /\
    (!a. a IN ring_carrier r ==> (cst:A->(W->V)->W) a IN BX) /\
    (!f j. f IN b /\ j < n ==> (phf:(V->W)->num->(W->V)->W) f j IN BX)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "BX" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED] THEN
    SUBGOAL_THEN
     `{(phf:(V->W)->num->(W->V)->W) f j | f IN b /\ j < n} UNION
      IMAGE (cst:A->(W->V)->W) (ring_carrier r) SUBSET ring_carrier P`
    ASSUME_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
      ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THENL
     [DISJ2_TAC THEN EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[];
      DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`f:V->W`; `j:num`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN BX ==> (h:(W->V)->W) IN ring_carrier P`
  ASSUME_TAC THENL
   [EXPAND_TAC "BX" THEN
    REWRITE_TAC[GSYM SUBSET; RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!h h' z. z IN group_carrier MX
              ==> ring_add P h h' z = ring_add w ((h:(W->V)->W) z) (h' z)) /\
    (!h h' z. z IN group_carrier MX
              ==> ring_mul P h h' z = ring_mul w ((h:(W->V)->W) z) (h' z)) /\
    (!h z. z IN group_carrier MX
           ==> ring_neg P h z = ring_neg w ((h:(W->V)->W) z)) /\
    (!z. z IN group_carrier MX ==> ring_0 P z = ring_0 w) /\
    (!z. z IN group_carrier MX ==> ring_1 P z = ring_1 w) /\
    (!h z. h IN ring_carrier P /\ z IN group_carrier MX
           ==> (h:(W->V)->W) z IN ring_carrier w)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    SIMP_TAC[PRODUCT_RING; RESTRICTION; IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f j. f IN BM ==> (phf:(V->W)->num->(W->V)->W) f j IN BX`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!g:V->W. g IN b ==> g IN BM` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:V->W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `b:(V->W)->bool`)) (concl th) &&
      is_imp(snd(dest_forall(concl th))) &&
      is_exists(rand(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(V->W)->A` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC
     `H = \g:V->W. ring_mul P ((cst:A->(W->V)->W) (c g))
                              ((phf:(V->W)->num->(W->V)->W) g (j MOD n))` THEN
    SUBGOAL_THEN `!g:V->W. g IN b ==> (H:(V->W)->(W->V)->W) g IN BX`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:V->W` THEN DISCH_TAC THEN EXPAND_TAC "H" THEN
      FIRST_ASSUM(MATCH_MP_TAC o last o CONJUNCTS o
        GEN_REWRITE_RULE I [subring_of] o
        check (fun th -> try fst(dest_const(rator(rator(concl th)))) =
                             "subring_of" with Failure _ -> false)) THEN
      CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[MOD_LT_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(phf:(V->W)->num->(W->V)->W) f j = ring_sum P b (H:(V->W)->(W->V)->W)`
    SUBST1_TAC THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`P:((W->V)->W) ring`;
        `{(phf:(V->W)->num->(W->V)->W) f j | f IN b /\ j < n} UNION
         IMAGE (cst:A->(W->V)->W) (ring_carrier r)`;
        `b:(V->W)->bool`; `H:(V->W)->(W->V)->W`]
        RING_SUM_SUBRING_GENERATED_GEN) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `{g | g IN b /\ (H:(V->W)->(W->V)->W) g IN BX} = b`
      SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN EXPAND_TAC "BX" THEN
      REWRITE_TAC[RING_SUM]] THEN
    MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    MAP_EVERY EXISTS_TAC
     [`group_carrier MX:(W->V)->bool`; `\z:W->V. ring_carrier(w:W ring)`] THEN
    SUBGOAL_THEN
     `ring_carrier(P:((W->V)->W) ring) =
      cartesian_product (group_carrier MX) (\z:W->V. ring_carrier(w:W ring))`
    (fun th -> REWRITE_TAC[GSYM th]) THENL
     [EXPAND_TAC "P" THEN REWRITE_TAC[PRODUCT_RING]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(ASSUME
       `!f j. (!v. v IN group_carrier M ==> (f:V->W) v IN ring_carrier w)
              ==> (phf:(V->W)->num->(W->V)->W) f j IN ring_carrier P`) THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(ASSUME
       `!f v. f IN BM /\ v IN group_carrier M
              ==> (f:V->W) v IN ring_carrier w`) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_SUM];
      ALL_TAC] THEN
    X_GEN_TAC `z:W->V` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(!x. x IN X ==> (z:W->V) x IN group_carrier M) /\
      (!g x. g IN b /\ x IN X ==> (g:V->W)((z:W->V) x) IN ring_carrier w) /\
      (!g:V->W. g IN b ==> (u:A->W)(c g) IN ring_carrier w) /\
      (!x. x IN X ==> (f:V->W)((z:W->V) x) IN ring_carrier w) /\
      (!x j. x IN X ==> ring_pow w (x:W) j IN ring_carrier w)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          concl th = `!f v. f IN BM /\ v IN group_carrier M
                            ==> (f:V->W) v IN ring_carrier w`)) THEN
        CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          concl th = `!f v. f IN BM /\ v IN group_carrier M
                            ==> (f:V->W) v IN ring_carrier w`)) THEN
        ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_POW THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!g:V->W. g IN b ==> (H:(V->W)->(W->V)->W) g IN ring_carrier P`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`group_carrier MX:(W->V)->bool`; `\z:W->V. (w:W ring)`;
                   `b:(V->W)->bool`; `H:(V->W)->(W->V)->W`]
      RING_SUM_PRODUCT_RING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN EXPAND_TAC "H" THEN
    SUBGOAL_THEN
     `!g:V->W. g IN b
               ==> ring_mul P ((cst:A->(W->V)->W) (c g))
                     ((phf:(V->W)->num->(W->V)->W) g (j MOD n)) z =
                   ring_mul w (u(c g))
                     (ring_sum w X
                       (\x. ring_mul w (ring_pow w x j) (g((z:W->V) x))))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w X
       (\x. ring_mul w (ring_pow w x j) ((f:V->W)((z:W->V) x)))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w b
       (\g:V->W. ring_mul w (u((c:(V->W)->A) g))
         (ring_sum w X
           (\x. ring_mul w (ring_pow w x j) (g((z:W->V) x)))))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_EQ THEN
      X_GEN_TAC `g:V->W` THEN DISCH_TAC THEN BETA_TAC THEN
      ASM_SIMP_TAC[]] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w X
       (\x. ring_sum w b
         (\g:V->W. ring_mul w (ring_pow w x j)
           (ring_mul w (u((c:(V->W)->A) g)) (g((z:W->V) x)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:W` THEN DISCH_TAC THEN
      BETA_TAC THEN
      SUBGOAL_THEN `(z:W->V) x IN group_carrier M` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
        `(z:W->V) x IN group_carrier M`)]) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:V->W` THEN DISCH_TAC THEN
    BETA_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w X
       (\x. ring_mul w (u((c:(V->W)->A) g))
         (ring_mul w (ring_pow w x j) ((g:V->W)((z:W->V) x))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:W` THEN DISCH_TAC THEN
      BETA_TAC THEN
      SUBGOAL_THEN
       `(u:A->W)(c(g:V->W)) IN ring_carrier w /\
        ring_pow w (x:W) j IN ring_carrier w /\
        g((z:W->V) x) IN ring_carrier w`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w) THEN ASM_SIMP_TAC[]);
      MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f:V->W. f IN b ==> f IN BM` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g v. g IN group_carrier(galois_group(r:A ring,w:W ring) u) /\
           v IN group_carrier M
           ==> (m:(W->W)->V->V) g v IN group_carrier M) /\
    (!g v v'. g IN group_carrier(galois_group(r:A ring,w:W ring) u) /\
              v IN group_carrier M /\ v' IN group_carrier M
              ==> (m:(W->W)->V->V) g (group_mul M v v') =
                  group_mul M (m g v) (m g v'))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:W->W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "group_homomorphism")) (concl th))) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier MX) /\
    (!z x. z IN group_carrier MX /\ x IN X
           ==> (z:W->V) x IN group_carrier M) /\
    (!z. EXTENSIONAL X z /\ (!x. x IN X ==> (z:W->V) x IN group_carrier M)
         ==> z IN group_carrier MX) /\
    (!z z' x. x IN X
              ==> group_mul MX z z' x = group_mul M ((z:W->V) x) (z' x)) /\
    (!z x. x IN X ==> group_inv MX z x = group_inv M ((z:W->V) x)) /\
    (!z. z IN group_carrier MX ==> (z:W->V) IN EXTENSIONAL X)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "MX" THEN
    REWRITE_TAC[FINITE_PRODUCT_GROUP; PRODUCT_GROUP; IN_CARTESIAN_PRODUCT] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_RESTRICT THEN FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MESON_TAC[];
      SIMP_TAC[RESTRICTION];
      SIMP_TAC[RESTRICTION];
      MESON_TAC[IN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g z. g IN group_carrier(galois_group(r:A ring,w:W ring) u) /\
          z IN group_carrier MX
          ==> RESTRICTION X (\x. (m:(W->W)->V->V) g (z (inverse g x))) IN
              group_carrier MX`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `x:W` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`g:W->W`; `x:W`] (ASSUME
     `!g x. g IN group_carrier(galois_group(r:A ring,w:W ring) u) /\ x IN X
            ==> g x IN X /\ inverse g x IN X /\ g(inverse g x) = x /\
                inverse g (g x) = x`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FLAT_GALOIS_MODULE_FUNCTION_ALGEBRA THEN
  EXISTS_TAC `BX:((W->V)->W)->bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [(* abelian *)
    EXPAND_TAC "MX" THEN ASM_REWRITE_TAC[ABELIAN_PRODUCT_GROUP];
    (* homomorphisms *)
    X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `z:W->V` THEN DISCH_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`z:W->V`; `z':W->V`] THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `X:W->bool` THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:W` THEN DISCH_TAC THEN
    SUBGOAL_THEN `inverse (g:W->W) x IN X` ASSUME_TAC THENL
     [MP_TAC(SPECL [`g:W->W`; `x:W`] (ASSUME
       `!g x. g IN group_carrier(galois_group(r:A ring,w:W ring) u) /\ x IN X
              ==> g x IN X /\ inverse g x IN X /\ g(inverse g x) = x /\
                  inverse g (g x) = x`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    TRY(FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);
    (* constants *)
    SUBGOAL_THEN
     `!a:A. RESTRICTION (group_carrier MX) (\z:W->V. (u:A->W) a) = cst a`
    (fun th -> REWRITE_TAC[th]) THENL
     [EXPAND_TAC "cst" THEN REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    (* finite *)
    EXPAND_TAC "BX" THEN
    REWRITE_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
    MATCH_MP_TAC FINITE_ALGEBRA_SUBRING_GENERATED_INTEGRAL THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "P" THEN EXPAND_TAC "cst" THEN
      REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `z:W->V` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; ETA_AX];
      SUBGOAL_THEN
       `{(phf:(V->W)->num->(W->V)->W) f j | f IN b /\ j < n} =
        {phf f j | f IN b /\ j IN {j:num | j < n}}`
      SUBST1_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM];
        MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG_LT]];
      REWRITE_TAC[FORALL_IN_GSPEC] THEN
      MAP_EVERY X_GEN_TAC [`f:V->W`; `j:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(phf:(V->W)->num->(W->V)->W) f j IN ring_carrier P`
      MP_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "cst" THEN EXPAND_TAC "P" THEN DISCH_TAC THEN
      MATCH_MP_TAC INTEGRAL_ELEMENT_PRODUCT_RING_POINTWISE THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:W->V` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC INTEGRAL_ELEMENT_SUM THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:W` THEN DISCH_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC INTEGRAL_ELEMENT_ROOT_OF_UNITY THEN
        EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[RING_POW; RING_POW_POW] THEN
        ONCE_REWRITE_TAC[MULT_SYM] THEN
        ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
        MATCH_MP_TAC FUNCTION_ALGEBRA_VALUES_INTEGRAL THEN
        MAP_EVERY EXISTS_TAC [`group_carrier(M:V group)`; `BM:(V->W)->bool`]
        THEN ASM_SIMP_TAC[]]];
    (* equivariance *)
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC
      (BINDER_CONV o LAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> rand(concl th) = `BX:((W->V)->W)->bool`)) THEN
    MATCH_MP_TAC SUBRING_GENERATED_INDUCT_STRONG THEN BETA_TAC THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `h:(W->V)->W` THEN
      REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN MP_TAC)) THENL
       [DISCH_THEN(X_CHOOSE_THEN `f:V->W` (X_CHOOSE_THEN `j:num`
          STRIP_ASSUME_TAC)) THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
      X_GEN_TAC `z:W->V` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `RESTRICTION X (\x. (m:(W->W)->V->V) g (z (inverse g x))) IN
        group_carrier MX`
      ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(SPEC `g:W->W`
             (ASSUME `!g. g IN group_carrier(galois_group(r:A ring,w:W ring) u)
        ==> inverse g IN group_carrier(galois_group(r:A ring,w:W ring) u) /\
            ring_homomorphism(w,w) g /\
            g permutes ring_carrier w /\
            (!a. a IN ring_carrier r ==> g((u:A->W) a) = u a)`)) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
        ASM_SIMP_TAC[] THEN
        MP_TAC(ISPECL
         [`\y. ring_mul w (ring_pow w y j) ((f:V->W)((z:W->V) y))`;
          `X:W->bool`]
         (MATCH_MP RING_HOMOMORPHISM_SUM
           (ASSUME `ring_homomorphism(w:W ring,w) g`))) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
          MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW] THEN
          MATCH_MP_TAC(ASSUME
           `!f v. f IN BM /\ v IN group_carrier M
                  ==> (f:V->W) v IN ring_carrier w`) THEN
          ASM_SIMP_TAC[];
          DISCH_THEN SUBST1_TAC] THEN
        SUBGOAL_THEN `IMAGE (g:W->W) X = X` ASSUME_TAC THENL
         [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `x:W` THEN
          EQ_TAC THENL
           [DISCH_THEN(X_CHOOSE_THEN `y:W` STRIP_ASSUME_TAC) THEN
            ASM_REWRITE_TAC[] THEN
            MP_TAC(SPECL [`g:W->W`; `y:W`]
                   (ASSUME `!g x. g IN
                            group_carrier(galois_group(r:A ring,w:W ring)
                                          u) /\ x IN X
          ==> g x IN X /\ inverse g x IN X /\ g(inverse g x) = x /\
              inverse g (g x) = x`)) THEN
            ASM_SIMP_TAC[];
            DISCH_TAC THEN EXISTS_TAC `inverse (g:W->W) x` THEN
            MP_TAC(SPECL [`g:W->W`; `x:W`]
                   (ASSUME `!g x. g IN
                            group_carrier(galois_group(r:A ring,w:W ring)
                                          u) /\ x IN X
          ==> g x IN X /\ inverse g x IN X /\ g(inverse g x) = x /\
              inverse g (g x) = x`)) THEN
            ASM_SIMP_TAC[]];
          ALL_TAC] THEN
        GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
         [SYM(ASSUME `IMAGE (g:W->W) X = X`)] THEN
        W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd)
        THEN ANTS_TAC THENL
         [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INJECTIVE th])
          THEN MESON_TAC[];
          DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:W` THEN DISCH_TAC THEN
        REWRITE_TAC[o_THM] THEN
        MP_TAC(SPECL [`g:W->W`; `y:W`]
               (ASSUME `!g x. g IN
                        group_carrier(galois_group(r:A ring,w:W ring)
                                      u) /\ x IN X
          ==> g x IN X /\ inverse g x IN X /\ g(inverse g x) = x /\
              inverse g (g x) = x`)) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        SUBGOAL_THEN
         `(y:W) IN ring_carrier w /\ (z:W->V) y IN group_carrier M /\
          (f:V->W)(z y) IN ring_carrier w`
        STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[] THEN
          MATCH_MP_TAC(ASSUME
           `!f v. f IN BM /\ v IN group_carrier M
                  ==> (f:V->W) v IN ring_carrier w`) THEN
          ASM_SIMP_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[RESTRICTION; RING_POW;
          MATCH_MP RING_HOMOMORPHISM_MUL
           (ASSUME `ring_homomorphism(w:W ring,w) g`);
          MATCH_MP RING_HOMOMORPHISM_POW
           (ASSUME `ring_homomorphism(w:W ring,w) g`)];
        DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
      X_GEN_TAC `z:W->V` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `RESTRICTION X (\x. (m:(W->W)->V->V) g (z (inverse g x))) IN
        group_carrier MX`
      ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(SPEC `g:W->W`
             (ASSUME `!g. g IN group_carrier(galois_group(r:A ring,w:W ring) u)
        ==> inverse g IN group_carrier(galois_group(r:A ring,w:W ring) u) /\
            ring_homomorphism(w,w) g /\
            g permutes ring_carrier w /\
            (!a. a IN ring_carrier r ==> g((u:A->W) a) = u a)`)) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
        ASM_SIMP_TAC[]];
      X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
      X_GEN_TAC `z:W->V` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `RESTRICTION X (\x. (m:(W->W)->V->V) g (z (inverse g x))) IN
        group_carrier MX`
      ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(SPEC `g:W->W`
             (ASSUME `!g. g IN group_carrier(galois_group(r:A ring,w:W ring) u)
        ==> inverse g IN group_carrier(galois_group(r:A ring,w:W ring) u) /\
            ring_homomorphism(w,w) g /\
            g permutes ring_carrier w /\
            (!a. a IN ring_carrier r ==> g((u:A->W) a) = u a)`)) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
        (ASSUME `ring_homomorphism(w:W ring,w) g`)];
      X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
      X_GEN_TAC `z:W->V` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `RESTRICTION X (\x. (m:(W->W)->V->V) g (z (inverse g x))) IN
        group_carrier MX`
      ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(SPEC `g:W->W`
             (ASSUME `!g. g IN group_carrier(galois_group(r:A ring,w:W ring) u)
        ==> inverse g IN group_carrier(galois_group(r:A ring,w:W ring) u) /\
            ring_homomorphism(w,w) g /\
            g permutes ring_carrier w /\
            (!a. a IN ring_carrier r ==> g((u:A->W) a) = u a)`)) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism(w:W ring,w) g`)];
      X_GEN_TAC `h:(W->V)->W` THEN STRIP_TAC THEN X_GEN_TAC `g:W->W` THEN
      DISCH_TAC THEN
      X_GEN_TAC `z:W->V` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `RESTRICTION X (\x. (m:(W->W)->V->V) g (z (inverse g x))) IN
        group_carrier MX`
      ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(SPEC `g:W->W`
             (ASSUME `!g. g IN group_carrier(galois_group(r:A ring,w:W ring) u)
        ==> inverse g IN group_carrier(galois_group(r:A ring,w:W ring) u) /\
            ring_homomorphism(w,w) g /\
            g permutes ring_carrier w /\
            (!a. a IN ring_carrier r ==> g((u:A->W) a) = u a)`)) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG
        (ASSUME `ring_homomorphism(w:W ring,w) g`)];
      MAP_EVERY X_GEN_TAC [`h:(W->V)->W`; `h':(W->V)->W`] THEN STRIP_TAC THEN
      X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
      X_GEN_TAC `z:W->V` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `RESTRICTION X (\x. (m:(W->W)->V->V) g (z (inverse g x))) IN
        group_carrier MX`
      ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(SPEC `g:W->W`
             (ASSUME `!g. g IN group_carrier(galois_group(r:A ring,w:W ring) u)
        ==> inverse g IN group_carrier(galois_group(r:A ring,w:W ring) u) /\
            ring_homomorphism(w,w) g /\
            g permutes ring_carrier w /\
            (!a. a IN ring_carrier r ==> g((u:A->W) a) = u a)`)) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
        (ASSUME `ring_homomorphism(w:W ring,w) g`)];
      MAP_EVERY X_GEN_TAC [`h:(W->V)->W`; `h':(W->V)->W`] THEN STRIP_TAC THEN
      X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
      X_GEN_TAC `z:W->V` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `RESTRICTION X (\x. (m:(W->W)->V->V) g (z (inverse g x))) IN
        group_carrier MX`
      ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(SPEC `g:W->W`
             (ASSUME `!g. g IN group_carrier(galois_group(r:A ring,w:W ring) u)
        ==> inverse g IN group_carrier(galois_group(r:A ring,w:W ring) u) /\
            ring_homomorphism(w,w) g /\
            g permutes ring_carrier w /\
            (!a. a IN ring_carrier r ==> g((u:A->W) a) = u a)`)) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(w:W ring,w) g`)]];
    (* comultiplication *)
    EXPAND_TAC "BX" THEN EXPAND_TAC "P" THEN
    MATCH_MP_TAC(INST_TYPE [`:num#num`,`:J`]
      FUNCTION_ALGEBRA_COMULTIPLICATION_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:(W->V)->W` THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN MP_TAC) ASSUME_TAC) THENL
     [DISCH_THEN(X_CHOOSE_THEN `f:V->W` (X_CHOOSE_THEN `j:num`
        STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPEC `f:V->W` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `BM:(V->W)->bool`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "group_mul")) (concl th))) THEN
      (ANTS_TAC THENL
        [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      DISCH_THEN(X_CHOOSE_THEN `nf:num` (X_CHOOSE_THEN `f1:num->V->W`
        (X_CHOOSE_THEN `f2:num->V->W` STRIP_ASSUME_TAC))) THEN
      MAP_EVERY EXISTS_TAC
       [`{a,l | a IN {a:num | a < nf} /\ l IN {l:num | l < n}}`;
        `\p:num#num. ring_mul (P:((W->V)->W) ring) ((cst:A->(W->V)->W) mi)
           ((phf:(V->W)->num->(W->V)->W) ((f1:num->V->W) (FST p))
              (j + SND p))`;
        `\p:num#num. (phf:(V->W)->num->(W->V)->W) ((f2:num->V->W) (FST p))
           (n - SND p)`] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
        REWRITE_TAC[FINITE_NUMSEG_LT];
        REWRITE_TAC[FORALL_IN_GSPEC; IN_ELIM_THM] THEN
        MAP_EVERY X_GEN_TAC [`a:num`; `l:num`] THEN STRIP_TAC THEN
        REWRITE_TAC[] THEN CONJ_TAC THENL
         [FIRST_ASSUM(MATCH_MP_TAC o el 5 o CONJUNCTS o
          GEN_REWRITE_RULE I [subring_of] o
          check (fun th -> aconv (concl th)
            `BX subring_of (P:((W->V)->W) ring)`)) THEN CONJ_TAC THENL
           [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
          FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`z:W->V`; `z':W->V`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(!a x. a < nf /\ x IN X
               ==> (f1:num->V->W) a ((z:W->V) x) IN ring_carrier w /\
                   (f2:num->V->W) a ((z':W->V) x) IN ring_carrier w) /\
        (!x. x IN X ==> (z:W->V) x IN group_carrier M /\
                        (z':W->V) x IN group_carrier M)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC (ASSUME
           `!f v. f IN BM /\ v IN group_carrier M
                  ==> (f:V->W) v IN ring_carrier w`) THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum w {a | a < nf}
         (\a. ring_sum w X
           (\x. ring_mul w (ring_pow w x j)
                 (ring_mul w ((f1:num->V->W) a ((z:W->V) x))
                             ((f2:num->V->W) a ((z':W->V) x)))))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL] THEN
        TRANS_TAC EQ_TRANS
         `ring_sum w X
           (\x. ring_sum w {a | a < nf}
             (\a. ring_mul w (ring_pow w x j)
                   (ring_mul w ((f1:num->V->W) a ((z:W->V) x))
                               ((f2:num->V->W) a ((z':W->V) x)))))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:W` THEN DISCH_TAC THEN
          BETA_TAC THEN ASM_SIMP_TAC[] THEN
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
          ASM_SIMP_TAC[RING_POW; FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
          W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd)
          THEN ANTS_TAC THENL
           [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_POW];
            DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]];
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_NUMSEG_PAIRS o
        rand o snd) THEN
      ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL THEN
        CONJ_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> aconv (concl th)
          `!h z. h IN ring_carrier P /\ z IN group_carrier MX
                 ==> (h:(W->V)->W) z IN ring_carrier w`)) THEN
        ASM_REWRITE_TAC[] THEN
        TRY(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN BETA_TAC THEN
      MP_TAC(ISPECL [`w:W ring`; `n:num`; `X:W->bool`;
        `\x:W. (f1:num->V->W) a ((z:W->V) x)`;
        `\x:W. (f2:num->V->W) a ((z':W->V) x)`; `(u:A->W) mi`; `j:num`]
        RING_SUM_ROOTS_OF_UNITY_COMULTIPLICATION) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC
       [`{(0,0)}:num#num->bool`; `\p:num#num. (cst:A->(W->V)->W) a`;
        `\p:num#num. ring_1(P:((W->V)->W) ring)`] THEN
      REWRITE_TAC[FINITE_SING; IN_SING] THEN CONJ_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM(ACCEPT_TAC o el 2 o CONJUNCTS o
            GEN_REWRITE_RULE I [subring_of] o
            check (fun th -> aconv (concl th)
              `BX subring_of (P:((W->V)->W) ring)`))];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`z:W->V`; `z':W->V`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_SUM_SING; GROUP_MUL; RING_MUL_RID; RING_MUL; RING_1]];
    (* inverse *)
    SUBGOAL_THEN
     `(!z. z IN group_carrier MX ==> group_inv MX (z:W->V) IN
       group_carrier MX) /\
      (!h. RESTRICTION (group_carrier MX) (\z:W->V. (h:(W->V)->W) z) IN
           EXTENSIONAL (group_carrier MX)) /\
      (!h:(W->V)->W. h IN ring_carrier P ==> h IN EXTENSIONAL
       (group_carrier MX)) /\
      (!h h'. ring_add P h h' IN EXTENSIONAL (group_carrier MX) /\
              ring_mul P h h' IN EXTENSIONAL (group_carrier MX) /\
              ring_neg P h IN EXTENSIONAL (group_carrier MX))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GROUP_INV; RESTRICTION_IN_EXTENSIONAL] THEN
      EXPAND_TAC "P" THEN
      REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                  RESTRICTION_IN_EXTENSIONAL] THEN
      SIMP_TAC[IN];
      ALL_TAC] THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC
      (BINDER_CONV o LAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> rand(concl th) = `BX:((W->V)->W)->bool`)) THEN
    MATCH_MP_TAC SUBRING_GENERATED_INDUCT_STRONG THEN BETA_TAC THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `h:(W->V)->W` THEN
      REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN MP_TAC)) THENL
       [DISCH_THEN(X_CHOOSE_THEN `f:V->W` (X_CHOOSE_THEN `j:num`
          STRIP_ASSUME_TAC)) THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `RESTRICTION (group_carrier MX)
            (\z. (phf:(V->W)->num->(W->V)->W) f j (group_inv MX z)) =
          phf (RESTRICTION (group_carrier M) (\v. f(group_inv M v))) j`
        SUBST1_TAC THENL
         [MATCH_MP_TAC EXTENSIONAL_EQ THEN
          EXISTS_TAC `group_carrier MX:(W->V)->bool` THEN
          REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
           [EXPAND_TAC "phf" THEN REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
            ALL_TAC] THEN
          X_GEN_TAC `z:W->V` THEN DISCH_TAC THEN
          ASM_SIMP_TAC[RESTRICTION] THEN
          MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:W` THEN DISCH_TAC THEN
          BETA_TAC THEN ASM_SIMP_TAC[RESTRICTION];
          FIRST_ASSUM MATCH_MP_TAC THEN
          MATCH_MP_TAC(ASSUME
           `!f. f IN BM
                ==> RESTRICTION (group_carrier M) (\x. (f:V->W)(group_inv M x))
                    IN BM`) THEN
          FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `RESTRICTION (group_carrier MX)
            (\z. (cst:A->(W->V)->W) a (group_inv MX z)) = cst a`
        SUBST1_TAC THENL
         [MATCH_MP_TAC EXTENSIONAL_EQ THEN
          EXISTS_TAC `group_carrier MX:(W->V)->bool` THEN
          REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
           [EXPAND_TAC "cst" THEN REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
            ASM_SIMP_TAC[RESTRICTION]];
          FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
      SUBGOAL_THEN
       `RESTRICTION (group_carrier MX)
          (\z. ring_0 (P:((W->V)->W) ring) (group_inv MX (z:W->V))) = ring_0 P`
      SUBST1_TAC THENL
       [MATCH_MP_TAC EXTENSIONAL_EQ THEN
        EXISTS_TAC `group_carrier MX:(W->V)->bool` THEN
        ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RING_0; RESTRICTION];
        FIRST_ASSUM(ACCEPT_TAC o el 1 o CONJUNCTS o
          GEN_REWRITE_RULE I [subring_of] o
          check (fun th -> aconv (concl th)
            `BX subring_of (P:((W->V)->W) ring)`))];
      SUBGOAL_THEN
       `RESTRICTION (group_carrier MX)
          (\z. ring_1 (P:((W->V)->W) ring) (group_inv MX (z:W->V))) = ring_1 P`
      SUBST1_TAC THENL
       [MATCH_MP_TAC EXTENSIONAL_EQ THEN
        EXISTS_TAC `group_carrier MX:(W->V)->bool` THEN
        ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RING_1; RESTRICTION];
        FIRST_ASSUM(ACCEPT_TAC o el 2 o CONJUNCTS o
          GEN_REWRITE_RULE I [subring_of] o
          check (fun th -> aconv (concl th)
            `BX subring_of (P:((W->V)->W) ring)`))];
      X_GEN_TAC `h:(W->V)->W` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `RESTRICTION (group_carrier MX)
          (\z. ring_neg (P:((W->V)->W) ring) (h:(W->V)->W) (group_inv MX z)) =
        ring_neg P (RESTRICTION (group_carrier MX) (\z. h(group_inv MX z)))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC EXTENSIONAL_EQ THEN
        EXISTS_TAC `group_carrier MX:(W->V)->bool` THEN
        ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
        FIRST_ASSUM(MATCH_MP_TAC o el 3 o CONJUNCTS o
          GEN_REWRITE_RULE I [subring_of] o
          check (fun th -> aconv (concl th)
            `BX subring_of (P:((W->V)->W) ring)`)) THEN FIRST_ASSUM ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC [`h:(W->V)->W`; `h':(W->V)->W`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `RESTRICTION (group_carrier MX)
          (\z. ring_add (P:((W->V)->W) ring) (h:(W->V)->W) h'
           (group_inv MX z)) =
        ring_add P (RESTRICTION (group_carrier MX) (\z. h(group_inv MX z)))
                   (RESTRICTION (group_carrier MX) (\z. h'(group_inv MX z)))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC EXTENSIONAL_EQ THEN
        EXISTS_TAC `group_carrier MX:(W->V)->bool` THEN
        ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
        FIRST_ASSUM(MATCH_MP_TAC o el 4 o CONJUNCTS o
          GEN_REWRITE_RULE I [subring_of] o
          check (fun th -> aconv (concl th)
            `BX subring_of (P:((W->V)->W) ring)`)) THEN CONJ_TAC THEN
            FIRST_ASSUM ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC [`h:(W->V)->W`; `h':(W->V)->W`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `RESTRICTION (group_carrier MX)
          (\z. ring_mul (P:((W->V)->W) ring) (h:(W->V)->W) h'
           (group_inv MX z)) =
        ring_mul P (RESTRICTION (group_carrier MX) (\z. h(group_inv MX z)))
                   (RESTRICTION (group_carrier MX) (\z. h'(group_inv MX z)))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC EXTENSIONAL_EQ THEN
        EXISTS_TAC `group_carrier MX:(W->V)->bool` THEN
        ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
        FIRST_ASSUM(MATCH_MP_TAC o el 5 o CONJUNCTS o
          GEN_REWRITE_RULE I [subring_of] o
          check (fun th -> aconv (concl th)
            `BX subring_of (P:((W->V)->W) ring)`)) THEN CONJ_TAC THEN
            FIRST_ASSUM ACCEPT_TAC]];
    (* separation *)
    MAP_EVERY X_GEN_TAC [`z:W->V`; `z':W->V`] THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `X:W->bool` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `y:W` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`(z:W->V) y`; `(z':W->V) y`] o check
     (fun th -> is_forall(concl th) &&
                can (find_term ((=) `BM:(V->W)->bool`)) (concl th) &&
                is_exists(rand(snd(strip_forall(concl th)))))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:V->W` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `~((g:V->W)((z:W->V) y) = g((z':W->V) y))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!x. x IN X ==> (g:V->W)((z:W->V) x) IN ring_carrier w /\
                     g((z':W->V) x) IN ring_carrier w`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(ASSUME
       `!f v. f IN BM /\ v IN group_carrier M
              ==> (f:V->W) v IN ring_carrier w`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!l. ring_sum w X
            (\x. ring_mul w (ring_pow w x l) ((g:V->W)((z:W->V) x))) =
          ring_sum w X (\x. ring_mul w (ring_pow w x l) (g((z':W->V) x)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `l:num` THEN
      MP_TAC(MATCH_MP (ISPECL [`g:V->W`; `l:num`; `z:W->V`] (ASSUME
       `!f j z. z IN group_carrier MX
                ==> (phf:(V->W)->num->(W->V)->W) f j z =
                    ring_sum w X
                     (\x. ring_mul w (ring_pow w x j) (f((z:W->V) x)))`))
       (ASSUME `(z:W->V) IN group_carrier MX`)) THEN
      MP_TAC(MATCH_MP (ISPECL [`g:V->W`; `l:num`; `z':W->V`] (ASSUME
       `!f j z. z IN group_carrier MX
                ==> (phf:(V->W)->num->(W->V)->W) f j z =
                    ring_sum w X
                     (\x. ring_mul w (ring_pow w x j) (f((z:W->V) x)))`))
       (ASSUME `(z':W->V) IN group_carrier MX`)) THEN
      REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`w:W ring`; `n:num`; `X:W->bool`;
      `\x:W. (g:V->W)((z:W->V) x)`; `y:W`; `(u:A->W) mi`]
      RING_SUM_ROOTS_OF_UNITY_PROJECTION) THEN
    MP_TAC(ISPECL [`w:W ring`; `n:num`; `X:W->bool`;
      `\x:W. (g:V->W)((z':W->V) x)`; `y:W`; `(u:A->W) mi`]
      RING_SUM_ROOTS_OF_UNITY_PROJECTION) THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN MESON_TAC[]]);;

let RING_POW_FROBENIUS_ORBIT_EQ = prove
 (`!(c:C ring) (k:K ring) z q p i j.
        field c /\ z IN ring_carrier c /\ ring_order c z = q EXP p - 1 /\
        1 < q /\ prime p /\ ring_char k = p
        ==> (ring_pow c z (q EXP i) = ring_pow c z (q EXP j) <=>
             ring_of_num k i = ring_of_num k j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ 0 < p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_NZ) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `1 < q EXP p` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `!q x. 1 < q /\ q <= x ==> 1 < x`) THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
    REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_regular c (z:C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_REGULAR] THEN DISCH_TAC THEN
    UNDISCH_TAC `ring_order c (z:C) = q EXP p - 1` THEN
    ASM_REWRITE_TAC[RING_ORDER_0] THEN
    COND_CASES_TAC THENL
     [ASM_MESON_TAC[TRIVIAL_RING_10; FIELD_NONTRIVIAL]; ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_EQ; RING_OF_NUM_EQ] THEN
  MP_TAC(SPECL [`q:num`; `q EXP p - 1`; `i:num`; `j:num`]
    ORDER_DIVIDES_EXPDIFF) THEN
  ASM_SIMP_TAC[ORDER_EXP_SUB_1] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC(NUMBER_RULE
   `!a b c:num. a + 1 = b /\ c divides b ==> coprime(a,c)`) THEN
  EXISTS_TAC `q EXP p` THEN CONJ_TAC THENL
   [ASM_ARITH_TAC;
    MATCH_MP_TAC DIVIDES_REXP THEN REWRITE_TAC[DIVIDES_REFL] THEN
    ASM_REWRITE_TAC[]]);;

let PADIC_GALOIS_ROOT_OF_UNITY_FROBENIUS_POWER = prove
 (`!p (c:C ring) h M m z t.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        maximal_ideal
         (subring_generated (padic_number_field p)
           {x | integral_element (padic_integer_ring p,padic_number_field p)
                 (I o padic_integer_inclusion p) x}) M /\
        ~(p divides m) /\ z IN ring_carrier c /\ ring_pow c z m = ring_1 c /\
        t IN group_carrier(galois_group(padic_number_field p,c) h)
        ==> ?e. t z =
                ring_pow c z
                 (CARD(ring_carrier
                   (quotient_ring
                     (subring_generated (padic_number_field p)
                       {x | integral_element
                             (padic_integer_ring p,padic_number_field p)
                             (I o padic_integer_inclusion p) x}) M)) EXP e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    field(padic_number_field p) /\
    finite_extension(padic_number_field p,padic_number_field p) I`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    REWRITE_TAC[RING_ISOMORPHISM_I] THEN
    ASM_SMT_TAC[algebraic_extension; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_over(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) z`
  ASSUME_TAC THENL [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `padic_number_field p`; `c:C ring`;
    `I:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `M:((num->int->bool)#(num->int->bool)->bool)->bool`;
    `m:num`; `z:C`; `(t:C->C) z`]
   PADIC_MINIMAL_POLYNOMIAL_ROOTS_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`h:((num->int->bool)#(num->int->bool)->bool)->C`; `t:C->C`;
      `padic_number_field p`] GALOIS_GROUP_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:((num->int->bool)#(num->int->bool)->bool)->C`; `t:C->C`;
    `padic_number_field p`; `c:C ring`;
    `minimal_polynomial(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) z`; `z:C`]
   GALOIS_GROUP_POLY_EVAL) THEN
  ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_IN_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `padic_number_field p`; `c:C ring`; `z:C`]
   MINIMAL_POLYNOMIAL_VANISHES) THEN
  ASM_SIMP_TAC[POLY_EXTEND_EVALUATE] THEN REWRITE_TAC[GSYM poly_eval] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
  MATCH_MP_TAC(ISPECL
   [`h:((num->int->bool)#(num->int->bool)->bool)->C`; `t:C->C`;
    `padic_number_field p`] GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[]);;

let PADIC_GALOIS_MOVES_ROOT_OF_UNITY = prove
 (`!p (c:C ring) h M z.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        maximal_ideal
         (subring_generated (padic_number_field p)
           {x | integral_element (padic_integer_ring p,padic_number_field p)
                 (I o padic_integer_inclusion p) x}) M /\
        z IN ring_carrier c /\
        ring_order c z =
        CARD(ring_carrier
          (quotient_ring
            (subring_generated (padic_number_field p)
              {x | integral_element (padic_integer_ring p,padic_number_field p)
                    (I o padic_integer_inclusion p) x}) M)) EXP p - 1
        ==> ?t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
                ~(t z = z)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `Q = CARD(ring_carrier
          (quotient_ring
            (subring_generated (padic_number_field p)
              {x | integral_element (padic_integer_ring p,padic_number_field p)
                    (I o padic_integer_inclusion p) x}) M))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ field(padic_number_field p) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    galois_extension(padic_number_field p,c) h /\
    finite_extension(padic_number_field p,padic_number_field p) I`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[galois_extension] THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                   SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
      MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
      REWRITE_TAC[RING_ISOMORPHISM_I] THEN
      ASM_SMT_TAC[algebraic_extension; field_extension]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `padic_number_field p`;
    `I:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)`;
    `M:((num->int->bool)#(num->int->bool)->bool)->bool`]
   PADIC_FINITE_EXTENSION_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:num` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `2 <= p /\ 2 <= Q /\ (p:num) divides Q` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `!p x. 2 <= p /\ p <= x ==> 2 <= x`) THEN
      EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
      REWRITE_TAC[LE_EXP] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
      MATCH_MP_TAC DIVIDES_REXP THEN REWRITE_TAC[DIVIDES_REFL] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = `Q = p EXP f0`)) THEN
  SUBGOAL_THEN `Q < Q EXP p` ASSUME_TAC THENL
   [TRANS_TAC LTE_TRANS `Q EXP 2` THEN CONJ_TAC THENL
     [REWRITE_TAC[EXP_2] THEN
      MATCH_MP_TAC(ARITH_RULE `!q x. 2 <= q /\ 2 * q <= x ==> q < x`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC;
      REWRITE_TAC[LE_EXP] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((p:num) divides (Q EXP p - 1))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(p:num) divides Q EXP p` ASSUME_TAC THENL
     [MATCH_MP_TAC DIVIDES_REXP THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:num) divides 1` MP_TAC THENL
     [MATCH_MP_TAC(NUMBER_RULE
       `!a b p:num. a + 1 = b /\ p divides a /\ p divides b ==> p divides 1`)
      THEN MAP_EVERY EXISTS_TAC [`Q EXP p - 1`; `Q EXP p`] THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      REWRITE_TAC[DIVIDES_ONE] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow c (z:C) (Q EXP p - 1) = ring_1 c` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      (try fst(dest_const(rator(rator(lhs(concl th))))) = "ring_order"
       with Failure _ -> false))) THEN
    ASM_SIMP_TAC[RING_POW_RING_ORDER];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        ~((t:C->C) z = z)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `padic_number_field p`; `c:C ring`;
    `padic_integer_inclusion p`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`; `z:C`]
   FIELD_OF_FRACTIONS_GALOIS_DESCENT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PADIC_NUMBER_FIELD] THEN
    SUBGOAL_THEN
     `galois_group(padic_integer_ring p,c)
        ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
         padic_integer_inclusion p) =
      galois_group(padic_number_field p,c) h`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_FIELD_OF_FRACTIONS THEN
      ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
      ASM_SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `a:num->int->bool` (X_CHOOSE_THEN
      `b:num->int->bool` STRIP_ASSUME_TAC))] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `padic_number_field p`; `c:C ring`;
    `I:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `M:((num->int->bool)#(num->int->bool)->bool)->bool`;
    `Q EXP p - 1`] PADIC_ROOTS_OF_UNITY_FROBENIUS_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:C->C` (X_CHOOSE_THEN `a':num`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    concl th = `Q = p EXP a'`)) THEN
  ABBREV_TAC
   `K' = subfield_generated (c:C ring)
          (IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
                 (ring_carrier(padic_number_field p)) UNION
           {x | x IN ring_carrier c /\ ring_pow c x (Q EXP p - 1) = ring_1 c})`
  THEN
  SUBGOAL_THEN
   `(f:C->C) z = ring_pow c z Q`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `z:C` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "EXP"))
        (concl th) &&
      can (find_term ((=) `f:C->C`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(padic_integer_ring p)
        ==> ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
             padic_integer_inclusion p) y IN ring_carrier K' /\
            (f:C->C)((h o padic_integer_inclusion p) y) =
            (h o padic_integer_inclusion p) y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:num->int->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `padic_integer_inclusion p (y:num->int->bool) IN
      ring_carrier(padic_number_field p)`
    ASSUME_TAC THENL
     [MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[field_of_fractions; ring_monomorphism; ring_homomorphism;
                  SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [EXPAND_TAC "K'" THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[field_extension; ring_monomorphism; ring_homomorphism;
                      SUBSET; FUN_IN_IMAGE];
        DISJ1_TAC THEN EXISTS_TAC
          `padic_integer_inclusion p (y:num->int->bool)` THEN
        ASM_REWRITE_TAC[]];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:C) IN ring_carrier K'` ASSUME_TAC THENL
   [EXPAND_TAC "K'" THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((h:((num->int->bool)#(num->int->bool)->bool)->C) o padic_integer_inclusion
     p) b IN ring_carrier c /\
    ~(((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) b = ring_0 c) /\
    (f:C->C)(((h:((num->int->bool)#(num->int->bool)->bool)->C) o
              padic_integer_inclusion p) a) =
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) a /\
    (f:C->C)(((h:((num->int->bool)#(num->int->bool)->bool)->C) o
              padic_integer_inclusion p) b) =
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) b /\
    ((h:((num->int->bool)#(num->int->bool)->bool)->C) o padic_integer_inclusion
     p) b IN ring_carrier K'`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                    FUN_IN_IMAGE];
      ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow c (z:C) Q = z` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[ring_endomorphism] o
      MATCH_MP RING_AUTOMORPHISM_IMP_ENDOMORPHISM o
      check (fun th -> can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ring_automorphism")) (concl th))) THEN
    REWRITE_TAC[ring_homomorphism] THEN
    DISCH_THEN(MP_TAC o SPECL
               [`((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                  padic_integer_inclusion p) b`; `z:C`] o
      last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "K'" THEN
    REWRITE_TAC[SUBFIELD_GENERATED] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL
                 [`c:C ring`;
                  `((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                    padic_integer_inclusion p) b`]
      INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_regular c (z:C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_REGULAR] THEN DISCH_TAC THEN
    UNDISCH_TAC `ring_order c (z:C) = Q EXP p - 1` THEN
    ASM_REWRITE_TAC[RING_ORDER_0] THEN
    COND_CASES_TAC THENL
     [ASM_SMT_TAC[TRIVIAL_RING_10; FIELD_NONTRIVIAL]; ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `z:C`; `Q:num`; `1`] RING_POW_EQ) THEN
  ASM_SIMP_TAC[RING_POW_1; CONG_SUB_CASES; CONG_0_DIVIDES] THEN
  COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC);;

let PADIC_FROBENIUS_ORBIT_CHARACTER = prove
 (`!p (c:C ring) h (k:K ring).
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        field k /\ ring_char k = p
        ==> ?(X:C->bool) m (lam:C->K) (a:(C->C)->K).
              FINITE X /\ X SUBSET ring_carrier c /\ ~(p divides m) /\
              (!x. x IN X ==> ring_pow c x m = ring_1 c) /\
              (!x. x IN X ==> lam x IN ring_carrier k) /\
              (?x0 x1. x0 IN X /\ x1 IN X /\
                       lam x0 = ring_0 k /\ lam x1 = ring_1 k) /\
              (!t x. t IN group_carrier(galois_group(padic_number_field p,c)
                                        h) /\
                     x IN X
                     ==> t x IN X /\ lam(t x) = ring_add k (lam x) (a t)) /\
              (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
                   ==> a t IN ring_carrier k) /\
              (!t s. t IN group_carrier(galois_group(padic_number_field p,c)
                                        h) /\
                     s IN group_carrier(galois_group(padic_number_field p,c) h)
                     ==> a(group_mul (galois_group(padic_number_field p,c) h)
                            t s) =
                         ring_add k (a t) (a s)) /\
              (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
                   ==> ?v. open_in (krull_topology(padic_number_field
                                                   p,c) h) v /\
                           t IN v /\ !s. s IN v ==> a s = a t) /\
              (?t0. t0 IN group_carrier(galois_group(padic_number_field p,c)
                                        h) /\
                    ~(a t0 = ring_0 k))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `O = subring_generated (padic_number_field p)
         {x | integral_element (padic_integer_ring p,padic_number_field p)
               (I o padic_integer_inclusion p) x}` THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ field(padic_number_field p) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    finite_extension(padic_number_field p,padic_number_field p) I`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[algebraic_extension]; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    REWRITE_TAC[RING_ISOMORPHISM_I] THEN
    ASM_SMT_TAC[algebraic_extension; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?M. maximal_ideal O (M:((num->int->bool)#(num->int->bool)->bool)->bool)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MAXIMAL_IDEAL_EXISTS; TRIVIAL_RING_10] THEN
    EXPAND_TAC "O" THEN REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ABBREV_TAC `Q = CARD(ring_carrier(quotient_ring O
                    (M:((num->int->bool)#(num->int->bool)->bool)->bool)))` THEN
  MP_TAC(ISPECL
   [`p:num`; `padic_number_field p`;
    `I:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)`;
    `M:((num->int->bool)#(num->int->bool)->bool)->bool`]
   PADIC_FINITE_EXTENSION_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:num` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `2 <= p /\ 2 <= Q /\ (p:num) divides Q` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `!p x. 2 <= p /\ p <= x ==> 2 <= x`) THEN
      EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
      REWRITE_TAC[LE_EXP] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
      MATCH_MP_TAC DIVIDES_REXP THEN REWRITE_TAC[DIVIDES_REFL] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = `Q = p EXP f0`)) THEN
  SUBGOAL_THEN `Q < Q EXP p` ASSUME_TAC THENL
   [TRANS_TAC LTE_TRANS `Q EXP 2` THEN CONJ_TAC THENL
     [REWRITE_TAC[EXP_2] THEN
      MATCH_MP_TAC(ARITH_RULE `!q x. 2 <= q /\ 2 * q <= x ==> q < x`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC;
      REWRITE_TAC[LE_EXP] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((p:num) divides (Q EXP p - 1))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(p:num) divides Q EXP p` ASSUME_TAC THENL
     [MATCH_MP_TAC DIVIDES_REXP THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:num) divides 1` MP_TAC THENL
     [MATCH_MP_TAC(NUMBER_RULE
       `!a b p:num. a + 1 = b /\ p divides a /\ p divides b ==> p divides 1`)
      THEN MAP_EVERY EXISTS_TAC [`Q EXP p - 1`; `Q EXP p`] THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      REWRITE_TAC[DIVIDES_ONE] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `Q EXP p - 1`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_pow c (z:C) (Q EXP p - 1) = ring_1 c` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      (try fst(dest_const(rator(rator(lhs(concl th))))) = "ring_order"
       with Failure _ -> false))) THEN
    ASM_SIMP_TAC[RING_POW_RING_ORDER];
    ALL_TAC] THEN
  ABBREV_TAC
   `lam = \x:C. ring_of_num (k:K ring)
                 (@i. x = ring_pow c (z:C) (Q EXP i))` THEN
  SUBGOAL_THEN `!i. (lam:C->K) (ring_pow c z (Q EXP i)) = ring_of_num k i`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN EXPAND_TAC "lam" THEN REWRITE_TAC[] THEN
    ABBREV_TAC `i' = @i'. ring_pow c (z:C) (Q EXP i) = ring_pow c z (Q EXP i')`
    THEN
    SUBGOAL_THEN `ring_pow c (z:C) (Q EXP i) = ring_pow c z (Q EXP i')`
    MP_TAC THENL
     [EXPAND_TAC "i'" THEN CONV_TAC SELECT_CONV THEN
      EXISTS_TAC `i:num` THEN REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `k:K ring`; `z:C`; `Q:num`; `p:num`;
                   `i:num`; `i':num`] RING_POW_FROBENIUS_ORBIT_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. (lam:C->K) x IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "lam" THEN REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
        ==> ?e. (t:C->C) z = ring_pow c z (Q EXP e)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `M:((num->int->bool)#(num->int->bool)->bool)->bool`;
                   `Q EXP p - 1`; `z:C`; `t:C->C`]
      PADIC_GALOIS_ROOT_OF_UNITY_FROBENIUS_POWER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
          x IN IMAGE (\i. ring_pow c (z:C) (Q EXP i)) (:num)
          ==> (t:C->C) x IN IMAGE (\i. ring_pow c (z:C) (Q EXP i)) (:num) /\
              (lam:C->K) (t x) = ring_add k (lam x) (lam (t z))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:C->C`; `x:C`] THEN
    REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `i:num` SUBST1_TAC)) THEN
    FIRST_ASSUM(MP_TAC o SPEC `t:C->C` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_exists(rand(snd(dest_forall(concl th)))))) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
    SUBGOAL_THEN
     `(t:C->C)(ring_pow c z (Q EXP i)) = ring_pow c z (Q EXP (e + i))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
        RING_HOMOMORPHISM_POW) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC(ISPECL
         [`h:((num->int->bool)#(num->int->bool)->bool)->C`; `t:C->C`;
          `padic_number_field p`] GALOIS_GROUP_RING_HOMOMORPHISM) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(fun th -> ASM_SIMP_TAC[th])] THEN
      ASM_SIMP_TAC[RING_POW_POW; EXP_ADD];
      ALL_TAC] THEN
    CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_ADD] THEN
    ASM_SIMP_TAC[RING_ADD_SYM; RING_OF_NUM];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`IMAGE (\i. ring_pow c (z:C) (Q EXP i)) (:num)`; `Q EXP p - 1`;
    `lam:C->K`; `\t:C->C. (lam:C->K) (t z)`] THEN
  REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `z:C`; `Q EXP p - 1`; `Q:num`]
      RING_ORDER_EXP_ORBIT_HAS_SIZE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(NUMBER_RULE
       `!a b c:num. a + 1 = b /\ c divides b ==> coprime(a,c)`) THEN
      EXISTS_TAC `Q EXP p` THEN CONJ_TAC THENL
       [ASM_ARITH_TAC;
        MATCH_MP_TAC DIVIDES_REXP THEN REWRITE_TAC[DIVIDES_REFL] THEN
        ASM_ARITH_TAC];
      SIMP_TAC[HAS_SIZE]];
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; RING_POW];
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[FORALL_IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `i:num` THEN
    ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
    REWRITE_TAC[FORALL_IN_IMAGE; IN_UNIV] THEN ASM_REWRITE_TAC[RING_OF_NUM];
    MAP_EVERY EXISTS_TAC
     [`ring_pow c (z:C) (Q EXP 0)`; `ring_pow c (z:C) (Q EXP 1)`] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_0; RING_OF_NUM_1; IN_IMAGE; IN_UNIV] THEN
    MESON_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `t:C->C` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_exists(rand(snd(dest_forall(concl th)))))) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST1_TAC) THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    MAP_EVERY X_GEN_TAC [`t:C->C`; `s:C->C`] THEN STRIP_TAC THEN
    REWRITE_TAC[GALOIS_GROUP; o_THM] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`t:C->C`; `(s:C->C) z`] o check (fun th ->
      is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 2 &&
      can (find_term ((=) `lam:C->K`)) (concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
      FIRST_ASSUM(MP_TAC o SPEC `s:C->C` o check (fun th ->
        is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
        is_exists(rand(snd(dest_forall(concl th)))))) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_ADD_SYM];
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    EXISTS_TAC
     `{s | s IN group_carrier(galois_group(padic_number_field p,c) h) /\
           !x. x IN {z:C} ==> s x = (t:C->C) x}` THEN
    REWRITE_TAC[krull_topology] THEN
    SIMP_TAC[OPEN_IN_POINTWISE_TOPOLOGY_AGREE; FINITE_SING] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING; FORALL_UNWIND_THM2] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `M:((num->int->bool)#(num->int->bool)->bool)->bool`;
                   `z:C`] PADIC_GALOIS_MOVES_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t0:C->C` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t0:C->C` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `t0:C->C` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_exists(rand(snd(dest_forall(concl th)))))) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
    UNDISCH_TAC `~((t0:C->C) z = z)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM RING_OF_NUM_0] THEN
    MP_TAC(ISPECL [`c:C ring`; `k:K ring`; `z:C`; `Q:num`; `p:num`;
                   `e:num`; `0`] RING_POW_FROBENIUS_ORBIT_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[EXP; RING_POW_1]]);;

let PADIC_INTEGER_RING_OF_NUM_UNIT = prove
 (`!p n. prime p /\ ~(p divides n)
         ==> ring_unit (padic_integer_ring p)
              (ring_of_num (padic_integer_ring p) n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `coprime(n:num,p)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `1`; `p:num`] CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `x:num`) THEN
  SUBGOAL_THEN `?c. n * x = 1 + p * c` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(n * x == 1) (mod p)` THEN REWRITE_TAC[CONG_TO_1] THEN
    STRIP_TAC THENL
     [UNDISCH_TAC `prime p` THEN ASM_REWRITE_TAC[PRIME_1];
      EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `c:num`] PADIC_INTEGER_RING_UNIT_ONE_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_OF_NUM_MUL] THEN
  SIMP_TAC[RING_UNIT_MUL_EQ; RING_OF_NUM]);;

let FLAT_GALOIS_MODULE_PADIC_SCALAR_EXTENSION_PROD = prove
 (`!p (c:C ring) h (k:K ring) n act (X:C->bool) m (lam:C->K) (a:(C->C)->K).
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        field k /\ FINITE(ring_carrier k) /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> module_homomorphism k
                  (free_module k {i:num | i < n},free_module k {i | i < n})
                  (act t)) /\
        flat_galois_module (padic_integer_ring p,c)
          (h o padic_integer_inclusion p)
          (FST(free_module k {i:num | i < n})) act /\
        FINITE X /\ X SUBSET ring_carrier c /\ ~(p divides m) /\
        (!x. x IN X ==> ring_pow c x m = ring_1 c) /\
        (!x. x IN X ==> lam x IN ring_carrier k) /\
        (?x0 x1. x0 IN X /\ x1 IN X /\
                 lam x0 = ring_0 k /\ lam x1 = ring_1 k) /\
        (!t x. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               x IN X
               ==> t x IN X /\ lam(t x) = ring_add k (lam x) (a t)) /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> a t IN ring_carrier k)
        ==> flat_galois_module (padic_integer_ring p,c)
              (h o padic_integer_inclusion p)
              (prod_group (FST(free_module k {i:num | i < n}))
                          (FST(free_module k {i:num | i < n})))
              (\t (x,y). act t x,
                         group_mul (FST(free_module k {i:num | i < n}))
                           (act t y)
                           (SND(free_module k {i:num | i < n}) (a t)
                              (act t x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ field(padic_number_field p) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    galois_extension(padic_number_field p,c) h`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
    REWRITE_TAC[galois_extension] THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) =
    galois_group(padic_number_field p,c) h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_FIELD_OF_FRACTIONS THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `PID(padic_integer_ring p)` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN
    ASM_SIMP_TAC[DVR];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier c /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c) u)
             ==> t y = y)
        ==> ?a b. a IN ring_carrier(padic_integer_ring p) /\
                  b IN ring_carrier(padic_integer_ring p) /\
                  ~(b = ring_0(padic_integer_ring p)) /\
                  ring_mul c (u b) y = (u:(num->int->bool)->C) a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "u" THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `padic_number_field p`;
                   `c:C ring`; `padic_integer_inclusion p`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`; `y:C`]
      FIELD_OF_FRACTIONS_GALOIS_DESCENT) THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC
     `!t. t IN group_carrier(galois_group(padic_integer_ring p,c) u)
          ==> t (y:C) = y` THEN
    EXPAND_TAC "u" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?mi. mi IN ring_carrier(padic_integer_ring p) /\
         ring_mul c ((u:(num->int->bool)->C) mi) (ring_of_num c m) =
         ring_1 c`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `m:num`] PADIC_INTEGER_RING_OF_NUM_UNIT) THEN
    ASM_REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(X_CHOOSE_THEN `mi:num->int->bool` STRIP_ASSUME_TAC o
      CONJUNCT2) THEN
    EXISTS_TAC `mi:num->int->bool` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `u:(num->int->bool)->C` o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_of_num")) (concl th))) THEN
    FIRST_ASSUM((fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                                    MATCH_MP RING_HOMOMORPHISM_1 th;
                                    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
                                    RING_OF_NUM;
                                    ASSUME `mi IN ring_carrier
                                              (padic_integer_ring p)`]) o
      check (fun th -> concl th =
        `ring_homomorphism(padic_integer_ring p,c) (u:(num->int->bool)->C)`))
    THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u:(num->int->bool)->C) mi IN ring_carrier c` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `(u:(num->int->bool)->C) mi`;
                   `ring_of_num (c:C ring) m`] RING_MUL_SYM) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_0"))
      (concl th) &&
    can (find_term ((=) `u:(num->int->bool)->C`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!t x. t IN group_carrier(galois_group(padic_number_field p,c:C ring)
                 (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
          x IN X ==> (t:C->C) x IN X`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `abelian_group(FST(free_module (k:K ring) {i:num | i < n})) /\
    FINITE(group_carrier(FST(free_module (k:K ring) {i:num | i < n}))) /\
    module k (FST(free_module (k:K ring) {i:num | i < n}),
              SND(free_module (k:K ring) {i:num | i < n})) /\
    (!t. t IN group_carrier(galois_group(padic_number_field p,c:C ring)
                            (h:((num->int->bool)#(num->int->bool)->bool)->C))
         ==> group_homomorphism(FST(free_module (k:K ring) {i:num | i < n}),
                                FST(free_module (k:K ring) {i:num | i < n}))
           ((act:(C->C)->(num->K)->num->K) t))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `module k
                  (FST(free_module (k:K ring) {i:num | i < n}),
                   SND(free_module (k:K ring) {i:num | i < n}))`
    ASSUME_TAC THENL
     [REWRITE_TAC[PAIR; MODULE_FREE_MODULE]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP];
      MATCH_MP_TAC FINITE_FREE_MODULE THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL
                   [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < n})`;
                    `SND(free_module (k:K ring) {i:num | i < n})`;
                           `FST(free_module (k:K ring) {i:num | i < n})`;
                           `SND(free_module (k:K ring) {i:num | i < n})`]
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
      REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `c:C ring`; `u:(num->int->bool)->C`;
                 `FST(free_module (k:K ring) {i:num | i < n})`;
                 `act:(C->C)->(num->K)->num->K`; `X:C->bool`;
                 `m:num`; `mi:num->int->bool`]
    FLAT_GALOIS_MODULE_INDUCED_ROOTS_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `G0 = FST(free_module (k:K ring) {i:num | i < n})` THEN
  ABBREV_TAC `sm = SND(free_module (k:K ring) {i:num | i < n})` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_def] o
    check (fun th -> try fst(dest_const(rator(rator(concl th)))) = "module"
                     with Failure _ -> false)) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G0 ==> (sm:K->(num->K)->num->K) (ring_0 k) x =
                                   group_id G0) /\
    (!t a x. t IN group_carrier(galois_group(padic_number_field p,c:C ring)
                 (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
             a IN ring_carrier k /\ x IN group_carrier G0
             ==> (act:(C->C)->(num->K)->num->K) t (sm a x) = sm a (act t x)) /\
    (!t x. t IN group_carrier(galois_group(padic_number_field p,c:C ring)
                 (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
           x IN group_carrier G0
           ==> (act:(C->C)->(num->K)->num->K) t x IN group_carrier G0) /\
    (!t x y. t IN group_carrier(galois_group(padic_number_field p,c:C ring)
                 (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
             x IN group_carrier G0 /\
             y IN group_carrier G0
             ==> (act:(C->C)->(num->K)->num->K) t (group_mul G0 x y) =
                 group_mul G0 (act t x) (act t y))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k:K ring`; `G0:(num->K) group`;
                           `sm:K->(num->K)->num->K`] MODULE_0_SMUL) THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `G0:(num->K) group`;
                     `sm:K->(num->K)->num->K`; `G0:(num->K) group`;
                     `sm:K->(num->K)->num->K`;
                     `(act:(C->C)->(num->K)->num->K) t`]
        MODULE_HOMOMORPHISM_SMUL) THEN
      ANTS_TAC THENL
       [MAP_EVERY EXPAND_TAC ["G0"; "sm"] THEN REWRITE_TAC[PAIR] THEN
        ASM_SIMP_TAC[];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:C->C` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "group_homomorphism")) (concl th))) THEN
      ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:C->C` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "group_homomorphism")) (concl th))) THEN
      ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `c:C ring`; `u:(num->int->bool)->C`;
    `product_group (X:C->bool) (\x. G0:(num->K) group)`;
    `\g (z:C->num->K). RESTRICTION X (\x. (act:(C->C)->(num->K)->num->K) g
                                             (z (inverse g x)))`;
    `prod_group (G0:(num->K) group) G0`;
    `\t (x,y). (act:(C->C)->(num->K)->num->K) t x,
               group_mul G0 (act t y)
                 ((sm:K->(num->K)->num->K) (a t) (act t x))`;
    `(\q:(num->K)#(num->K). RESTRICTION X
      (\w. group_mul G0 (SND q)
       ((sm:K->(num->K)->num->K) (ring_neg k ((lam:C->K) w)) (FST q))))`]
      FLAT_GALOIS_MODULE_MONOMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(product_group (X:C->bool) (\x. G0:(num->K) group))
        <=> z IN EXTENSIONAL X /\ !x. x IN X ==> z x IN group_carrier G0`
  ASSUME_TAC THENL
   [REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT] THEN REWRITE_TAC[IN];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[group_monomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE; PROD_GROUP; FORALL_PAIR_THM; IN_CROSS;
                PAIR_EQ] THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG];
      MAP_EVERY X_GEN_TAC [`x1:num->K`; `y1:num->K`; `x2:num->K`; `y2:num->K`]
      THEN STRIP_TAC THEN
      REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `w:C` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; RING_NEG] THEN
      SUBGOAL_THEN
       `(sm:K->(num->K)->num->K) (ring_neg k ((lam:C->K) w)) x1 IN
        group_carrier G0 /\
        sm (ring_neg k (lam w)) x2 IN group_carrier G0`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC] o
        check (fun th -> concl th = `abelian_group(G0:(num->K) group)`)) THEN
      ASM_SIMP_TAC[GROUP_MUL; RING_NEG] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL];
      MAP_EVERY X_GEN_TAC [`x1:num->K`; `y1:num->K`; `x2:num->K`; `y2:num->K`]
      THEN STRIP_TAC THEN
      FIRST_X_ASSUM((fun th ->
        MP_TAC(AP_THM th `x0:C`) THEN MP_TAC(AP_THM th `x1:C`)) o
        check (fun th -> is_eq(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "RESTRICTION")) (concl th))) THEN
      ASM_REWRITE_TAC[RESTRICTION; RING_NEG_0] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID] THEN DISCH_TAC THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `group_mul G0 y1 ((sm:K->(num->K)->num->K) (ring_neg k (ring_1 k)) x1) =
        group_mul G0 y2 (sm (ring_neg k (ring_1 k)) x2)` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GROUP_MUL_LCANCEL; RING_NEG; RING_1] THEN
      SUBGOAL_THEN
       `!x. x IN group_carrier G0
            ==> (sm:K->(num->K)->num->K) (ring_neg k (ring_1 k)) x =
                group_inv G0 x`
      (fun th -> ASM_SIMP_TAC[th; GROUP_INV_EQ]) THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `G0:(num->K) group`;
                     `sm:K->(num->K)->num->K`] MODULE_NEG_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_1])];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`g:C->C`; `x:num->K`; `y:num->K`] THEN STRIP_TAC THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND] THEN
  SUBGOAL_THEN
   `(act:(C->C)->(num->K)->num->K) g x IN group_carrier G0 /\
    act g y IN group_carrier G0 /\ (a:(C->C)->K) g IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `w:C` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `inverse (g:C->C) w IN X /\ g (inverse g w) = w`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(g:C->C) permutes ring_carrier c /\
                  inverse g IN group_carrier(galois_group(padic_number_field p,
                                                          c:C ring)
                   (h:((num->int->bool)#(num->int->bool)->bool)->C))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC(ISPECL
         [`h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->C`;
          `padic_number_field p`] GALOIS_GROUP_PERMUTES) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`galois_group(padic_number_field p,c:C ring)
            (h:((num->int->bool)#(num->int->bool)->bool)->C)`; `g:C->C`]
          GROUP_INV) THEN
        ASM_REWRITE_TAC[GALOIS_GROUP]];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
    ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(lam:C->K) w = ring_add k (lam (inverse (g:C->C) w)) (a g)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`g:C->C`; `inverse (g:C->C) w`] o
      check (fun th -> is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        can (find_term ((=) `a:(C->C)->K`)) (concl th))) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(lam:C->K) w IN ring_carrier k /\
    lam (inverse (g:C->C) w) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(sm:K->(num->K)->num->K) (ring_neg k (lam (inverse (g:C->C) w))) x IN
    group_carrier G0 /\
    sm (ring_neg k (lam w)) (act g x) IN group_carrier G0 /\
    sm (a g) (act g x) IN group_carrier G0`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_NEG];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `(act:(C->C)->(num->K)->num->K) g
      ((sm:K->(num->K)->num->K)
       (ring_neg k ((lam:C->K) (inverse (g:C->C) w))) x) =
    sm (ring_neg k ((lam:C->K) (inverse (g:C->C) w))) (act g x)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 3 &&
      can (find_term ((=) `act:(C->C)->(num->K)->num->K`)) (concl th) &&
      can (find_term ((=) `sm:K->(num->K)->num->K`)) (concl th))) THEN
    ASM_SIMP_TAC[RING_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_neg k ((lam:C->K) (inverse (g:C->C) w)) =
    ring_add k ((a:(C->C)->K) g)
     (ring_neg k (ring_add k ((lam:C->K) (inverse (g:C->C) w)) (a g)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `(lam:C->K) (inverse (g:C->C) w)`;
                   `(a:(C->C)->K) g`]
      (RING_RULE `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                   ==> ring_neg r x =
                       ring_add r y (ring_neg r (ring_add r x y))`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sm:K->(num->K)->num->K)
      (ring_add k ((a:(C->C)->K) g)
        (ring_neg k (ring_add k ((lam:C->K) (inverse (g:C->C) w)) (a g))))
      ((act:(C->C)->(num->K)->num->K) g x) =
    group_mul G0 (sm (a g) (act g x))
      (sm (ring_neg k (ring_add k ((lam:C->K) (inverse (g:C->C) w))
                       (a g))) (act g x))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_add"))
        (concl th) &&
      can (find_term ((=) `sm:K->(num->K)->num->K`)) (concl th) &&
      not(can (find_term ((=) `act:(C->C)->(num->K)->num->K`)) (concl th))))
    THEN ASM_SIMP_TAC[RING_NEG; RING_ADD];
    ALL_TAC] THEN
  MATCH_MP_TAC(GSYM GROUP_MUL_ASSOC) THEN
  ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_NEG; RING_ADD]);;

let FLAT_GALOIS_MODULE_PADIC_SCALAR_EXTENSION = prove
 (`!p (c:C ring) h (k:K ring) n act.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> module_homomorphism k
                  (free_module k {i:num | i < n},free_module k {i | i < n})
                  (act t)) /\
        flat_galois_module (padic_integer_ring p,c)
          (h o padic_integer_inclusion p)
          (FST(free_module k {i:num | i < n})) act
        ==> ?a:(C->C)->K.
              (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
                   ==> a t IN ring_carrier k) /\
              (!t s. t IN group_carrier(galois_group(padic_number_field p,c)
                                        h) /\
                     s IN group_carrier(galois_group(padic_number_field p,c) h)
                     ==> a(group_mul (galois_group(padic_number_field p,c) h)
                            t s) =
                         ring_add k (a t) (a s)) /\
              (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
                   ==> ?v. open_in (krull_topology(padic_number_field
                                                   p,c) h) v /\
                           t IN v /\ !s. s IN v ==> a s = a t) /\
              (?t0. t0 IN group_carrier(galois_group(padic_number_field p,c)
                                        h) /\
                    ~(a t0 = ring_0 k)) /\
              flat_galois_module (padic_integer_ring p,c)
                (h o padic_integer_inclusion p)
                (FST(free_module (dual_numbers_ring k) {i:num | i < n}))
                (tangent_lift n k act
                  (RESTRICTION
                    (group_carrier(galois_group(padic_number_field p,c) h))
                    (\t. RESTRICTION
                           (group_carrier(FST(free_module k {i:num | i < n})))
                           (SND(free_module k {i:num | i < n}) (a t)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `k:K ring`] PADIC_FROBENIUS_ORBIT_CHARACTER) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`X:C->bool`; `m:num`; `lam:C->K`; `a:(C->C)->K`] THEN
  STRIP_TAC THEN EXISTS_TAC `a:(C->C)->K` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `k:K ring`; `n:num`; `act:(C->C)->(num->K)->num->K`;
                 `X:C->bool`; `m:num`; `lam:C->K`; `a:(C->C)->K`]
    FLAT_GALOIS_MODULE_PADIC_SCALAR_EXTENSION_PROD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) =
    galois_group(padic_number_field p,c) h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_FIELD_OF_FRACTIONS THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!t x. t IN group_carrier(galois_group(padic_number_field p,c)
                (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
          x IN group_carrier(FST(free_module (k:K ring) {i:num | i < n}))
          ==> (act:(C->C)->(num->K)->num->K) t x IN
              group_carrier(FST(free_module k {i:num | i < n})) /\
              SND(free_module k {i:num | i < n}) ((a:(C->C)->K) t) x IN
              group_carrier(FST(free_module k {i:num | i < n}))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `group_homomorphism(FST(free_module (k:K ring) {i:num | i < n}),
                           FST(free_module k {i:num | i < n}))
          ((act:(C->C)->(num->K)->num->K) t)`
      MP_TAC THENL
       [MATCH_MP_TAC(ISPECL
         [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < n})`;
          `SND(free_module (k:K ring) {i:num | i < n})`;
          `FST(free_module (k:K ring) {i:num | i < n})`;
          `SND(free_module (k:K ring) {i:num | i < n})`]
         MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
        REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[];
        REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SMT_TAC[]];
      MP_TAC(ISPECL [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < n})`;
                     `SND(free_module (k:K ring) {i:num | i < n})`]
        MODULE_SMUL) THEN
      REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC FLAT_GALOIS_MODULE_PROD_TANGENT_LIFT THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`padic_integer_ring p`; `c:C ring`;
    `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p`;
    `prod_group (FST(free_module (k:K ring) {i:num | i < n}))
                (FST(free_module (k:K ring) {i:num | i < n}))`;
    `\t (x,y). (act:(C->C)->(num->K)->num->K) t x,
               group_mul (FST(free_module (k:K ring) {i:num | i < n}))
                 (act t y)
                 (SND(free_module k {i:num | i < n}) ((a:(C->C)->K) t)
                    (act t x))`;
    `prod_group (FST(free_module (k:K ring) {i:num | i < n}))
                (FST(free_module (k:K ring) {i:num | i < n}))`]
   FLAT_GALOIS_MODULE_ISOMORPHIC) THEN
  EXISTS_TAC `\x:(num->K)#(num->K). x` THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM_ID] THEN
  REWRITE_TAC[PROD_GROUP; FORALL_PAIR_THM; IN_CROSS] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* From ad to ad^0. The trace is invariant under the adjoint action          *)
(* (MODULE_TRACE_HOM_MODULE_ACTION), H^0 of a finite module is its module of *)
(* invariants (GROUP_CONTINUOUS_COHOMOLOGY_0_DIMENSION_FINITE), and for char *)
(* k not dividing n, ad = ad^0 (+) k.1 gives h^0(G,ad) = h^0(G,ad^0) + 1     *)
(* (TRACE_ZERO_COHOMOLOGY_0_DIMENSION) and an injective map H^1(G,ad^0) ->   *)
(* H^1(G,ad) (TRACE_ZERO_COHOMOLOGY_1_MAP_INJECTIVE) taking the class of a   *)
(* cocycle to its class (TRACE_ZERO_COHOMOLOGY_1_MAP_CLASS). For a nonzero   *)
(* continuous additive a, the scalar cocycle a.1 is a continuous crossed     *)
(* homomorphism whose class is not in the image                              *)
(* (TRACE_ZERO_COHOMOLOGY_1_SCALAR_CLASS: coboundaries have trace 0, and a.1 *)
(* has trace n a). So if Lt bounds the classes for ad and contains such a    *)
(* class, its preimage is a bound for ad^0                                   *)
(* (TRACE_ZERO_COHOMOLOGY_1_PREIMAGE_BOUND).                                 *)
(* ------------------------------------------------------------------------- *)

let MODULE_TRACE_HOM_MODULE_ACTION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) b g f.
        group_module r G M act /\ FINITE b /\ module_basis r M b /\
        g IN group_carrier G /\ module_homomorphism r (M,M) f
        ==> module_trace r M (hom_module_action G M act act g f) =
            module_trace r M f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier (G:K group)
        ==> module_homomorphism (r:A ring) (M:B group#(A->B->B),M)
              ((act:K->B->B) h)`
  ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `module_trace (r:A ring) (M:B group#(A->B->B))
      ((act:K->B->B) g o ((f:B->B) o act (group_inv (G:K group) g)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_TRACE_EQ THEN
    SIMP_TAC[hom_module_action; RESTRICTION; o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `(act:K->B->B) g`;
                 `(f:B->B) o (act:K->B->B) (group_inv (G:K group) g)`;
                 `b:B->bool`]
    MODULE_TRACE_COMPOSE_SYM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `M:B group#(A->B->B)` THEN ASM_SIMP_TAC[GROUP_INV];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[o_THM] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`group_inv (G:K group) g`; `g:K`; `x:B`] o
    check (fun th -> is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 3 &&
      can (find_term (fun t -> is_comb t && is_const(rator t) &&
        fst(dest_const(rator t)) = "group_mul")) (concl th) &&
      not(can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "SND")) (concl th)))) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV] THEN MESON_TAC[]);;

let TRACE_ZERO_COHOMOLOGY_0_DIMENSION = prove
 (`!(G:H group) (top:H topology) n (k:K ring) rb.
        field k /\ FINITE(ring_carrier k) /\ ~(ring_char k divides n) /\
        group_module k G (free_module k {i:num | i < n}) rb
        ==> module_dimension k
              (group_continuous_cohomology G top
                 (hom_module k
                   (free_module k {i:num | i < n},free_module k {i | i < n}))
                 (hom_module_action G (free_module k {i:num | i < n})
                    (rb:H->(num->K)->num->K) rb) 0) =
            module_dimension k
              (group_continuous_cohomology G top
                 (trace_zero_module k (free_module k {i:num | i < n}))
                 (hom_module_action G (free_module k {i:num | i < n}) rb rb)
                 0) +
            1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module (k:K ring) (free_module k {i:num | i < n}) /\
       FINITE(group_carrier(FST(free_module k {i:num | i < n}))) /\
    finitely_generated_module k (free_module k {i:num | i < n}) /\
        module_dimension k (free_module k {i:num | i < n}) = n`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITE_FREE_MODULE; FINITE_NUMSEG_LT;
                 FINITELY_GENERATED_FREE_MODULE; MODULE_DIMENSION_FREE_MODULE;
                 CARD_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module (k:K ring) G
       (hom_module k (free_module k {i:num | i < n},free_module k {i | i < n}))
       (hom_module_action (G:H group) (free_module k {i:num | i < n})
        (rb:H->(num->K)->num->K) rb) /\
    group_module k G (trace_zero_module k (free_module k {i:num | i < n}))
        (hom_module_action G (free_module k {i:num | i < n}) rb rb)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_HOM_MODULE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_MODULE_TRACE_ZERO_MODULE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(FST(hom_module (k:K ring)
          (free_module k {i:num | i < n},free_module k {i | i < n})))) /\
       FINITE(group_carrier(FST(trace_zero_module k
          (free_module k {i:num | i < n}))))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_HOM_MODULE THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN REWRITE_TAC[trace_zero_module] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
          `group_carrier(FST(hom_module (k:K ring)
            (free_module k {i:num | i < n},free_module k {i | i < n})))` THEN
      ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:K ring`; `G:H group`; `top:H topology`;
                                     t; `hom_module_action (G:H group)
                                         (free_module (k:K ring)
                                          {i:num | i < n})
                                         (rb:H->(num->K)->num->K) rb`]
                        GROUP_CONTINUOUS_COHOMOLOGY_0_DIMENSION_FINITE))
   [`trace_zero_module (k:K ring) (free_module k {i:num | i < n})`; `hom_module
        (k:K ring) (free_module k {i:num | i < n},free_module k {i | i < n})`]
       THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `FINITE(IMAGE (free_module_basis (k:K ring) {i:num | i < n})
        {i:num | i < n}) /\ module_basis k (free_module k {i:num | i < n})
       (IMAGE (free_module_basis k {i:num | i < n}) {i:num | i < n}) /\
       CARD(IMAGE (free_module_basis k {i:num | i < n}) {i:num | i < n}) = n`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_BASIS_FREE_MODULE] THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    TRANS_TAC EQ_TRANS `CARD {i:num | i < n}` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[CARD_NUMSEG_LT]] THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `{i:num | i < n}`; `x:num`; `y:num`]
      FREE_MODULE_BASIS_INJECTIVE) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `module (k:K ring)
      (hom_module k
       (free_module k {i:num | i < n},free_module k {i | i < n}))` ASSUME_TAC
      THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL
       [`k:K ring`; `subgroup_generated
        (FST(hom_module (k:K ring)
          (free_module k {i:num | i < n},free_module k {i | i < n})))
        (group_invariants (G:H group)
         (hom_module k
          (free_module k {i:num | i < n},free_module k {i | i < n}))
         (hom_module_action G (free_module k {i:num | i < n})
          (rb:H->(num->K)->num->K) rb))`;
                 `SND(hom_module (k:K ring)
                      (free_module k {i:num | i < n},free_module k
                       {i | i < n}))`; `ring_additive_group (k:K ring)`;
                 `ring_mul (k:K ring)`;
                   `module_trace (k:K ring) (free_module k {i:num | i < n})`]
    MODULE_DIMENSION_KERNEL_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
           [`k:K ring`;
            `FST(hom_module (k:K ring)
             (free_module k {i:num | i < n},free_module k {i | i < n}))`;
            `SND(hom_module (k:K ring)
             (free_module k {i:num | i < n},free_module k {i | i < n}))`;
            `group_invariants (G:H group)
            (hom_module (k:K ring)
             (free_module k {i:num | i < n},free_module k {i | i < n}))
            (hom_module_action G (free_module k {i:num | i < n})
             (rb:H->(num->K)->num->K) rb)`]
        MODULE_SUBMODULE) THEN
      REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[SUBMODULE_GROUP_INVARIANTS];
      MP_TAC(ISPECL
           [`k:K ring`; `hom_module (k:K ring)
            (free_module k {i:num | i < n},free_module k {i | i < n})`;
            `ring_module (k:K ring)`; `group_invariants (G:H group)
            (hom_module (k:K ring)
             (free_module k {i:num | i < n},free_module k {i | i < n}))
            (hom_module_action G (free_module k {i:num | i < n})
             (rb:H->(num->K)->num->K) rb)`;
                     `module_trace (k:K ring) (free_module k {i:num | i < n})`]
        MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      REWRITE_TAC[ring_module] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[GSYM ring_module] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_MODULE_TRACE THEN
      EXISTS_TAC `IMAGE (free_module_basis (k:K ring) {i:num | i < n})
          {i:num | i < n}` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL
             [`k:K ring`;
              `FST(hom_module (k:K ring)
               (free_module k {i:num | i < n},free_module k {i | i < n}))`;
              `SND(hom_module (k:K ring)
               (free_module k {i:num | i < n},free_module k {i | i < n}))`;
              `group_invariants (G:H group)
              (hom_module (k:K ring)
               (free_module k {i:num | i < n},free_module k {i | i < n}))
              (hom_module_action G (free_module k {i:num | i < n})
               (rb:H->(num->K)->num->K) rb)`]
          MODULE_SUBMODULE) THEN
        REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[SUBMODULE_GROUP_INVARIANTS];
        REWRITE_TAC[FST] THEN MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC
            `group_carrier(FST(hom_module (k:K ring)
              (free_module k {i:num | i < n},free_module k {i | i < n})))` THEN
        ASM_REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))] THEN
  SUBGOAL_THEN
   `(group_invariants (G:H group)
        (hom_module (k:K ring)
         (free_module k {i:num | i < n},free_module k {i | i < n}))
        (hom_module_action G (free_module k {i:num | i < n})
         (rb:H->(num->K)->num->K) rb)) subgroup_of
       FST(hom_module k
        (free_module k {i:num | i < n},free_module k {i | i < n})) /\
       ({f | f IN
         group_carrier(FST(hom_module k
           (free_module k {i:num | i < n},free_module k {i | i < n}))) /\
         module_trace k (free_module k {i:num | i < n}) f = ring_0 k})
       subgroup_of
       FST(hom_module k
        (free_module k {i:num | i < n},free_module k {i | i < n}))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
           [`k:K ring`; `G:H group`; `hom_module (k:K ring)
            (free_module k {i:num | i < n},free_module k {i | i < n})`;
            `hom_module_action (G:H group)
            (free_module (k:K ring) {i:num | i < n}) (rb:H->(num->K)->num->K)
            rb`]
        SUBMODULE_GROUP_INVARIANTS) THEN
      ASM_REWRITE_TAC[SUBMODULE_GEN] THEN SIMP_TAC[];
      MP_TAC(ISPECL
           [`k:K ring`; `G:H group`; `free_module (k:K ring) {i:num | i < n}`;
                     `rb:H->(num->K)->num->K`] GROUP_SUBMODULE_TRACE_ZERO) THEN
      ASM_REWRITE_TAC[group_submodule; SUBMODULE_GEN] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel
       (subgroup_generated
        (FST(hom_module (k:K ring)
          (free_module k {i:num | i < n},free_module k {i | i < n})))
        (group_invariants (G:H group)
         (hom_module k
          (free_module k {i:num | i < n},free_module k {i | i < n}))
         (hom_module_action G (free_module k {i:num | i < n})
          (rb:H->(num->K)->num->K) rb)),
                  ring_additive_group k)
      (module_trace k (free_module k {i:num | i < n})) = group_invariants G
          (trace_zero_module k (free_module k {i:num | i < n}))
          (hom_module_action G (free_module k {i:num | i < n}) rb rb)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[group_kernel; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[group_invariants; trace_zero_module; FST] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN SMT_TAC[];
    ALL_TAC] THEN
  BINOP_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[trace_zero_module; PAIR_EQ] THEN
    W(fun (asl,w) -> TRANS_TAC EQ_TRANS
      (mk_comb(mk_comb(`subgroup_generated:((num->K)->num->K) group->
                          (((num->K)->num->K)->bool)->((num->K)->num->K) group`,
                       `FST(hom_module (k:K ring)
                            (free_module k {i:num | i < n},free_module k
                             {i | i < n}))`), rand(lhs w)))) THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN
    REWRITE_TAC[group_invariants; SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[trace_zero_module; FST; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (k:K ring) n = ring_0 k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k ==>
       (RESTRICTION
        (group_carrier(FST(free_module (k:K ring) {i:num | i < n})))
        (SND(free_module k {i:num | i < n})
         (ring_mul k c (ring_inv k (ring_of_num k n))))) IN group_invariants
       (G:H group)
       (hom_module k (free_module k {i:num | i < n},free_module k {i | i < n}))
       (hom_module_action G (free_module k {i:num | i < n})
        (rb:H->(num->K)->num->K) rb) /\
        module_trace k (free_module k {i:num | i < n})
            (RESTRICTION (group_carrier(FST(free_module k {i:num | i < n})))
             (SND(free_module k {i:num | i < n})
              (ring_mul k c (ring_inv k (ring_of_num k n))))) = c`
  (LABEL_TAC "scal") THENL
   [X_GEN_TAC `c:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(ring_mul (k:K ring) c (ring_inv k (ring_of_num k n))) IN
        ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_INV; RING_OF_NUM]; ALL_TAC] THEN
    MP_TAC(ISPECL
         [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
          `free_module (k:K ring) {i:num | i < n}`] HOM_MODULE_GEN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[group_invariants; IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
        MP_TAC(ISPECL
             [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
              `free_module (k:K ring) {i:num | i < n}`;
                       `SND(free_module (k:K ring) {i:num | i < n})
                           (ring_mul k c (ring_inv k (ring_of_num k n)))`]
          MODULE_HOMOMORPHISM_RESTRICTION_GEN) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR_GEN THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `g:H` THEN DISCH_TAC THEN
        REWRITE_TAC[hom_module_action; RESTRICTION_EXTENSION] THEN
        X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
          check (fun th -> aconv (concl th)
            `group_module (k:K ring) (G:H group) (free_module k {i:num | i < n})
               (rb:H->(num->K)->num->K)`)) THEN
        SUBGOAL_THEN
         `(rb:H->(num->K)->num->K) (group_inv G g) x IN
          group_carrier(FST(free_module (k:K ring) {i:num | i < n})) /\
          rb g (rb (group_inv G g) x) = x`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
          FIRST_X_ASSUM(MP_TAC o SPECL [`g:H`; `group_inv G g:H`; `x:num->K`] o
            check (fun th -> is_forall(concl th) &&
              length(fst(strip_forall(concl th))) = 3 &&
              can (find_term (fun t -> is_comb t && is_const(rator t) &&
                fst(dest_const(rator t)) = "group_mul")) (concl th) &&
              not(can (find_term (fun t -> is_const t &&
                fst(dest_const t) = "SND")) (concl th)))) THEN
          ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV] THEN MESON_TAC[];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[RESTRICTION] THEN ASM_SIMP_TAC[]];
      TRANS_TAC EQ_TRANS
       `module_trace (k:K ring) (free_module k {i:num | i < n})
          (\x. SND(free_module k {i:num | i < n})
               (ring_mul k c (ring_inv k (ring_of_num k n)))
               ((\x:num->K. x) x))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_TRACE_EQ THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`; `\x:num->K. x`;
        `ring_mul (k:K ring) c (ring_inv k (ring_of_num k n))`;
        `IMAGE (free_module_basis (k:K ring) {i:num | i < n}) {i:num | i < n}`]
        MODULE_TRACE_SMUL) THEN
      ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
           [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`; `IMAGE
            (free_module_basis (k:K ring) {i:num | i < n}) {i:num | i < n}`]
           MODULE_TRACE_ID) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_OF_NUM;
                   FIELD_MUL_LINV; RING_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_image
       (subgroup_generated
        (FST(hom_module (k:K ring)
          (free_module k {i:num | i < n},free_module k {i | i < n})))
        (group_invariants (G:H group)
         (hom_module k
          (free_module k {i:num | i < n},free_module k {i | i < n}))
         (hom_module_action G (free_module k {i:num | i < n})
          (rb:H->(num->K)->num->K) rb)),
                 ring_additive_group k)
      (module_trace k (free_module k {i:num | i < n})) = ring_carrier k`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[group_image; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `c:K` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `f:(num->K)->num->K`
        (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
      REWRITE_TAC[group_invariants; IN_ELIM_THM] THEN STRIP_TAC THEN
      MATCH_MP_TAC MODULE_TRACE THEN EXISTS_TAC `IMAGE
          (free_module_basis (k:K ring) {i:num | i < n}) {i:num | i < n}` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(f:(num->K)->num->K) IN
          group_carrier(FST(hom_module (k:K ring)
            (free_module k {i:num | i < n},free_module k {i | i < n})))` THEN
      MP_TAC(ISPECL
           [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
            `free_module (k:K ring) {i:num | i < n}`] HOM_MODULE_GEN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      DISCH_TAC THEN EXISTS_TAC `RESTRICTION
          (group_carrier(FST(free_module (k:K ring) {i:num | i < n})))
          (SND(free_module k {i:num | i < n})
           (ring_mul k c (ring_inv k (ring_of_num k n))))` THEN
      USE_THEN "scal" (MP_TAC o SPEC `c:K`) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `ring_additive_group (k:K ring)`
    SUBGROUP_GENERATED_GROUP_CARRIER) THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM ring_module] THEN
  ASM_SIMP_TAC[MODULE_DIMENSION_RING_MODULE]);;

let TRACE_ZERO_COHOMOLOGY_1_MAP_INJECTIVE = prove
 (`!(G:H group) (top:H topology) n (k:K ring) rb x y.
        field k /\ profinite_group G top /\ ~(ring_char k divides n) /\
        discrete_group_module k G top (free_module k {i:num | i < n}) rb /\
        x IN group_carrier(FST(group_continuous_cohomology G top
              (trace_zero_module k (free_module k {i:num | i < n}))
              (hom_module_action G (free_module k {i:num | i < n})
               (rb:H->(num->K)->num->K) rb) 1)) /\
        y IN group_carrier(FST(group_continuous_cohomology G top
              (trace_zero_module k (free_module k {i:num | i < n}))
              (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1)) /\
        group_continuous_cohomology_map G top
          (hom_module k (free_module k {i:num | i < n},
                         free_module k {i | i < n}))
          (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1
          (\f:(num->K)->num->K. f) x =
        group_continuous_cohomology_map G top
          (hom_module k (free_module k {i:num | i < n},
                         free_module k {i | i < n}))
          (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1
          (\f:(num->K)->num->K. f) y
        ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topological_group G (top:H topology)` ASSUME_TAC THENL
   [ASM_SMT_TAC[profinite_group]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                 `rb:H->(num->K)->num->K`] TRACE_ZERO_ADJOINT_FREE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module_homomorphism k G
       (trace_zero_module (k:K ring) (free_module k {i:num | i < n}),hom_module
        k (free_module k {i:num | i < n},free_module k {i | i < n}))
       (hom_module_action (G:H group) (free_module k {i:num | i < n})
        (rb:H->(num->K)->num->K) rb,hom_module_action G
        (free_module k {i:num | i < n}) rb rb)
      (\f:(num->K)->num->K. f)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
                trace_zero_module; FST; SND; GROUP_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
       [`k:K ring`; `G:H group`; `top:H topology`;
        `trace_zero_module (k:K ring) (free_module k {i:num | i < n})`;
                 `hom_module_action (G:H group)
                     (free_module (k:K ring) {i:num | i < n})
                     (rb:H->(num->K)->num->K) rb`; `hom_module (k:K ring)
                     (free_module k {i:num | i < n},free_module k
                      {i | i < n})`; `hom_module_action (G:H group)
                     (free_module (k:K ring) {i:num | i < n})
                     (rb:H->(num->K)->num->K) rb`; `\f:(num->K)->num->K. f`;
                     `1`]
    GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "imap" o CONJUNCT2) THEN
  MP_TAC(ISPECL
       [`k:K ring`; `G:H group`; `top:H topology`;
        `trace_zero_module (k:K ring) (free_module k {i:num | i < n})`;
                 `hom_module_action (G:H group)
                     (free_module (k:K ring) {i:num | i < n})
                     (rb:H->(num->K)->num->K) rb`; `1`]
                     CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; IN_ELIM_THM])) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c':(num->H)->(num->K)->num->K`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) o check (fun th ->
      is_exists(concl th) &&
      free_in `y:((num->H)->(num->K)->num->K)->bool` (concl th))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:(num->H)->(num->K)->num->K`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) o check (fun th ->
      is_exists(concl th) &&
      free_in `x:((num->H)->(num->K)->num->K)->bool` (concl th))) THEN
  SUBGOAL_THEN `module (k:K ring)
      (trace_zero_module k (free_module k {i:num | i < n})) /\ module k
      (hom_module k (free_module k {i:num | i < n},free_module k {i | i < n}))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:(num->H)->(num->K)->num->K) IN
      group_carrier(FST(group_cochains G
            (trace_zero_module (k:K ring) (free_module k {i:num | i < n})) 1))
          /\
    (c':(num->H)->(num->K)->num->K) IN
      group_carrier(FST(group_cochains G
            (trace_zero_module k (free_module k {i:num | i < n})) 1))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
         [`k:K ring`; `G:H group`; `top:H topology`;
          `trace_zero_module (k:K ring) (free_module k {i:num | i < n})`;
                   `hom_module_action (G:H group)
                       (free_module (k:K ring) {i:num | i < n})
                       (rb:H->(num->K)->num->K) rb`; `1`]
                       SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES_COCYCLES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[SUBMODULE_GEN; subgroup_of; SUBSET] THEN
    STRIP_TAC THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) =
         "group_continuous_cohomology_map" with Failure _ -> false))) THEN
  USE_THEN "imap" (fun th -> REWRITE_TAC[MATCH_MP th
    (ASSUME `(c:(num->H)->(num->K)->num->K) IN group_continuous_cocycles G
         (top:H topology)
         (trace_zero_module (k:K ring) (free_module k {i:num | i < n}))
         (hom_module_action (G:H group) (free_module k {i:num | i < n})
          (rb:H->(num->K)->num->K) rb) 1`);
    MATCH_MP th
        (ASSUME `(c':(num->H)->(num->K)->num->K) IN group_continuous_cocycles G
         (top:H topology)
         (trace_zero_module (k:K ring) (free_module k {i:num | i < n}))
         (hom_module_action (G:H group) (free_module k {i:num | i < n})
          (rb:H->(num->K)->num->K) rb) 1`)]) THEN
  MP_TAC(ISPECL
       [`k:K ring`; `G:H group`;
        `trace_zero_module (k:K ring) (free_module k {i:num | i < n})`; `1`;
                 `c:(num->H)->(num->K)->num->K`] GROUP_COCHAIN_MAP_ID) THEN
  MP_TAC(ISPECL
       [`k:K ring`; `G:H group`;
        `trace_zero_module (k:K ring) (free_module k {i:num | i < n})`; `1`;
                 `c':(num->H)->(num->K)->num->K`] GROUP_COCHAIN_MAP_ID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
       [`k:K ring`; `G:H group`; `top:H topology`;
        `trace_zero_module (k:K ring) (free_module k {i:num | i < n})`;
                 `hom_module_action (G:H group)
                     (free_module (k:K ring) {i:num | i < n})
                     (rb:H->(num->K)->num->K) rb`;
                     `c:(num->H)->(num->K)->num->K`;
                 `c':(num->H)->(num->K)->num->K`]
    GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(c:(num->H)->(num->K)->num->K) IN group_continuous_cocycles G
       (top:H topology)
       (hom_module (k:K ring)
        (free_module k {i:num | i < n},free_module k {i | i < n}))
       (hom_module_action (G:H group) (free_module k {i:num | i < n})
        (rb:H->(num->K)->num->K) rb) 1 /\
    (c':(num->H)->(num->K)->num->K) IN group_continuous_cocycles G top
        (hom_module k
         (free_module k {i:num | i < n},free_module k {i | i < n}))
        (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`; `c:(num->H)->(num->K)->num->K`]
      GROUP_CONTINUOUS_COCYCLES_1_TRACE_ZERO) THEN
    MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`; `c':(num->H)->(num->K)->num->K`]
      GROUP_CONTINUOUS_COCYCLES_1_TRACE_ZERO) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
       [`k:K ring`; `G:H group`; `top:H topology`; `hom_module (k:K ring)
        (free_module k {i:num | i < n},free_module k {i | i < n})`;
                 `hom_module_action (G:H group)
                     (free_module (k:K ring) {i:num | i < n})
                     (rb:H->(num->K)->num->K) rb`;
                     `c:(num->H)->(num->K)->num->K`;
                 `c':(num->H)->(num->K)->num->K`]
    GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[] `(a:A) = b ==> (a IN s ==> b IN s)`) THEN
  REWRITE_TAC[product_module; trace_zero_module; FST; group_div;
              PRODUCT_GROUP; SUBGROUP_GENERATED]);;

let TRACE_ZERO_COHOMOLOGY_1_MAP_CLASS = prove
 (`!(G:H group) (top:H topology) n (k:K ring) rb c.
        field k /\ profinite_group G top /\ ~(ring_char k divides n) /\
        discrete_group_module k G top (free_module k {i:num | i < n}) rb /\
        c IN group_continuous_cocycles G top
               (trace_zero_module k (free_module k {i:num | i < n}))
               (hom_module_action G (free_module k {i:num | i < n})
                  (rb:H->(num->K)->num->K) rb) 1
        ==> c IN group_continuous_cocycles G top
                   (hom_module k
                     (free_module k {i:num | i < n},free_module k {i | i < n}))
                   (hom_module_action G (free_module k {i:num | i < n}) rb rb)
                   1 /\
            group_continuous_cohomology_map G top
              (hom_module k
                (free_module k {i:num | i < n},free_module k {i | i < n}))
              (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1
              (\f:(num->K)->num->K. f)
              (right_coset
                 (subgroup_generated
                    (FST(group_cochains G
                       (trace_zero_module k (free_module k {i:num | i < n}))
                       1))
                    (group_continuous_cocycles G top
                       (trace_zero_module k (free_module k {i:num | i < n}))
                       (hom_module_action G (free_module k {i:num | i < n})
                          rb rb)
                       1))
                 (group_continuous_coboundaries G top
                    (trace_zero_module k (free_module k {i:num | i < n}))
                    (hom_module_action G (free_module k {i:num | i < n})
                       rb rb)
                    1) c) =
            right_coset
              (subgroup_generated
                 (FST(group_cochains G
                    (hom_module k
                      (free_module k {i:num | i < n},free_module k {i | i < n}))
                    1))
                 (group_continuous_cocycles G top
                    (hom_module k
                      (free_module k {i:num | i < n},free_module k {i | i < n}))
                    (hom_module_action G (free_module k {i:num | i < n}) rb rb)
                    1))
              (group_continuous_coboundaries G top
                 (hom_module k
                   (free_module k {i:num | i < n},free_module k {i | i < n}))
                 (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1)
              c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topological_group G (top:H topology)` ASSUME_TAC THENL
   [ASM_SMT_TAC[profinite_group]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                 `rb:H->(num->K)->num->K`] TRACE_ZERO_ADJOINT_FREE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`;
                   `c:(num->H)->(num->K)->num->K`]
      GROUP_CONTINUOUS_COCYCLES_1_TRACE_ZERO) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism k G
       (trace_zero_module (k:K ring) (free_module k {i:num | i < n}),hom_module
        k (free_module k {i:num | i < n},free_module k {i | i < n}))
       (hom_module_action (G:H group) (free_module k {i:num | i < n})
        (rb:H->(num->K)->num->K) rb,hom_module_action G
        (free_module k {i:num | i < n}) rb rb)
      (\f:(num->K)->num->K. f)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
                trace_zero_module; FST; SND; GROUP_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
       [`k:K ring`; `G:H group`; `top:H topology`;
        `trace_zero_module (k:K ring) (free_module k {i:num | i < n})`;
                 `hom_module_action (G:H group)
                     (free_module (k:K ring) {i:num | i < n})
                     (rb:H->(num->K)->num->K) rb`; `hom_module (k:K ring)
                     (free_module k {i:num | i < n},free_module k
                      {i | i < n})`; `hom_module_action (G:H group)
                     (free_module (k:K ring) {i:num | i < n})
                     (rb:H->(num->K)->num->K) rb`; `\f:(num->K)->num->K. f`;
                     `1`]
    GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c:(num->H)->(num->K)->num->K` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
       [`k:K ring`; `G:H group`;
        `trace_zero_module (k:K ring) (free_module k {i:num | i < n})`; `1`;
                 `c:(num->H)->(num->K)->num->K`] GROUP_COCHAIN_MAP_ID) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[discrete_group_module; group_module];
                  ALL_TAC] THEN
  MP_TAC(ISPECL
       [`k:K ring`; `G:H group`; `top:H topology`;
        `trace_zero_module (k:K ring) (free_module k {i:num | i < n})`;
                 `hom_module_action (G:H group)
                     (free_module (k:K ring) {i:num | i < n})
                     (rb:H->(num->K)->num->K) rb`; `1`]
                     SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[SUBMODULE_GEN; subgroup_of; SUBSET] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let TRACE_ZERO_COHOMOLOGY_1_SCALAR_CLASS = prove
 (`!(G:H group) (top:H topology) n (k:K ring) rb a.
        field k /\ profinite_group G top /\ ~(ring_char k divides n) /\
        discrete_group_module k G top (free_module k {i:num | i < n}) rb /\
        (!g. g IN group_carrier G ==> (a:H->K) g IN ring_carrier k) /\
        (!g h. g IN group_carrier G /\ h IN group_carrier G
               ==> a(group_mul G g h) = ring_add k (a g) (a h)) /\
        (!g. g IN group_carrier G
             ==> ?v. open_in top v /\ g IN v /\ !h. h IN v ==> a h = a g) /\
        (?g0. g0 IN group_carrier G /\ ~(a g0 = ring_0 k))
        ==> RESTRICTION (group_carrier G)
              (\g. RESTRICTION
                     (group_carrier(FST(free_module k {i:num | i < n})))
                     (SND(free_module k {i:num | i < n}) ((a:H->K) g))) IN
            continuous_crossed_homomorphisms G top
              (hom_module k
                (free_module k {i:num | i < n},free_module k {i | i < n}))
              (hom_module_action G (free_module k {i:num | i < n})
                 (rb:H->(num->K)->num->K) rb) /\
            ~(right_coset
                (subgroup_generated
                   (FST(group_cochains G
                      (hom_module k
                        (free_module k {i:num | i < n},
                         free_module k {i | i < n}))
                      1))
                   (group_continuous_cocycles G top
                      (hom_module k
                        (free_module k {i:num | i < n},
                         free_module k {i | i < n}))
                      (hom_module_action G (free_module k {i:num | i < n})
                         rb rb)
                      1))
                (group_continuous_coboundaries G top
                   (hom_module k
                     (free_module k {i:num | i < n},free_module k {i | i < n}))
                   (hom_module_action G (free_module k {i:num | i < n}) rb rb)
                   1)
                (RESTRICTION (group_tuples G 1)
                   (\t. (RESTRICTION (group_carrier G)
                           (\g. RESTRICTION
                                  (group_carrier(FST(free_module k
                                                      {i:num | i < n})))
                                  (SND(free_module k {i:num | i < n})
                                     ((a:H->K) g))))
                        (t 0))) IN
              IMAGE
                (group_continuous_cohomology_map G top
                   (hom_module k
                     (free_module k {i:num | i < n},free_module k {i | i < n}))
                   (hom_module_action G (free_module k {i:num | i < n}) rb rb)
                   1 (\f:(num->K)->num->K. f))
                (group_carrier(FST(group_continuous_cohomology G top
                   (trace_zero_module k (free_module k {i:num | i < n}))
                   (hom_module_action G (free_module k {i:num | i < n}) rb
                    rb) 1))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topological_group G (top:H topology)` ASSUME_TAC THENL
   [ASM_SMT_TAC[profinite_group]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                 `rb:H->(num->K)->num->K`] TRACE_ZERO_ADJOINT_FREE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module (k:K ring) (G:H group) (free_module k {i:num | i < n})
       (rb:H->(num->K)->num->K)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `module (k:K ring)
       (FST(free_module k {i:num | i < n}),SND(free_module k {i:num | i < n}))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
   [MODULE_SMUL; MODULE_ADD_SMUL]) THEN
  MP_TAC(ISPECL
       [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
        `free_module (k:K ring) {i:num | i < n}`] HOM_MODULE_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier (G:H group)
        ==> (RESTRICTION (group_carrier G)
             (\g. RESTRICTION
              (group_carrier(FST(free_module (k:K ring) {i:num | i < n})))
              (SND(free_module k {i:num | i < n}) ((a:H->K) g)))) g IN
            group_carrier(FST(hom_module k
              (free_module k {i:num | i < n},free_module k {i | i < n})))`
  (LABEL_TAC "Sin") THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
    MP_TAC(ISPECL
         [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
          `free_module (k:K ring) {i:num | i < n}`;
                   `SND(free_module (k:K ring) {i:num | i < n}) ((a:H->K) g)`]
      MODULE_HOMOMORPHISM_RESTRICTION_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR_GEN THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier (G:H group) /\ x IN
       group_carrier(FST(free_module (k:K ring) {i:num | i < n}))
          ==> (rb:H->(num->K)->num->K) (group_inv G g) x IN
              group_carrier(FST(free_module k {i:num | i < n})) /\
              rb g (rb (group_inv G g) x) = x`
  (LABEL_TAC "rbinv") THENL
   [MAP_EVERY X_GEN_TAC [`g:H`; `x:num->K`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        (let c = rand(snd(strip_forall(concl th))) in
         is_comb c && is_comb(rator c) &&
         aconv (rand c)
             `group_carrier(FST(free_module (k:K ring) {i:num | i < n}))`)))
             THEN
      ASM_SIMP_TAC[GROUP_INV];
      DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`g:H`; `group_inv G g:H`; `x:num->K`] o
      check (fun th -> is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 3 &&
        can (find_term (fun t -> is_comb t && is_const(rator t) &&
          fst(dest_const(rator t)) = "group_mul")) (concl th) &&
        not(can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "SND")) (concl th)))) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g h. g IN group_carrier (G:H group) /\ h IN group_carrier G
          ==> hom_module_action G (free_module (k:K ring) {i:num | i < n})
              (rb:H->(num->K)->num->K) rb g
              ((RESTRICTION (group_carrier G)
                (\g. RESTRICTION
                 (group_carrier(FST(free_module k {i:num | i < n})))
                 (SND(free_module k {i:num | i < n}) ((a:H->K) g)))) h) =
              (RESTRICTION (group_carrier G)
               (\g. RESTRICTION
                (group_carrier(FST(free_module k {i:num | i < n})))
                (SND(free_module k {i:num | i < n}) ((a:H->K) g)))) h`
  (LABEL_TAC "Sfix") THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    REWRITE_TAC[hom_module_action; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
    USE_THEN "rbinv" (MP_TAC o SPECL [`g:H`; `x:num->K`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    TRANS_TAC EQ_TRANS
     `SND(free_module (k:K ring) {i:num | i < n}) ((a:H->K) h)
        ((rb:H->(num->K)->num->K) g (rb (group_inv G g) x))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 3 &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "SND")) (concl th) &&
      can (find_term ((=) `rb:H->(num->K)->num->K`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_CONTINUOUS_CROSSED_HOMOMORPHISMS] THEN CONJ_TAC THENL
     [REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
                  RESTRICTION_IN_EXTENSIONAL] THEN
      CONJ_TAC THENL [USE_THEN "Sin" ACCEPT_TAC; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`g:H`; `h:H`] THEN STRIP_TAC THEN
      USE_THEN "Sfix" (MP_TAC o SPECL [`g:H`; `h:H`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN `group_mul G g h IN group_carrier (G:H group)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:num->K` THEN
        DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
          (CONJ (ASSUME `(g:H) IN group_carrier G`)
                (ASSUME `(h:H) IN group_carrier G`))]) o check (fun th ->
            is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
            can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "ring_add")) (concl th))) THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
          length(fst(strip_forall(concl th))) = 3 &&
          can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "ring_add")) (concl th))) THEN
        REPEAT CONJ_TAC THEN
        (FIRST_ASSUM ACCEPT_TAC ORELSE
         (FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]));
      X_GEN_TAC `g:H` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `g:H` o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "open_in")) (concl th) &&
          can (find_term ((=) `a:H->K`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
        X_GEN_TAC `w:H->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `h':H` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(h':H) IN group_carrier G` ASSUME_TAC THENL
         [UNDISCH_TAC `open_in (top:H topology) w` THEN
          DISCH_THEN(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
          FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
            GEN_REWRITE_RULE I [topological_group]) THEN
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[RESTRICTION] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE; NOT_EXISTS_THM] THEN
      X_GEN_TAC `x:((num->H)->(num->K)->num->K)->bool` THEN
      MP_TAC(ISPECL
           [`k:K ring`; `G:H group`; `top:H topology`;
            `trace_zero_module (k:K ring) (free_module k {i:num | i < n})`;
                     `hom_module_action (G:H group)
                         (free_module (k:K ring) {i:num | i < n})
                         (rb:H->(num->K)->num->K) rb`; `1`]
                         CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `x:((num->H)->(num->K)->num->K)->bool`)) THEN
      MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                     `rb:H->(num->K)->num->K`; `c:(num->H)->(num->K)->num->K`]
        TRACE_ZERO_COHOMOLOGY_1_MAP_CLASS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
        (try fst(dest_const(fst(strip_comb(lhs(concl th))))) =
             "group_continuous_cohomology_map" with Failure _ -> false))) THEN
      SUBGOAL_THEN `group_module (k:K ring) (G:H group)
          (hom_module k
           (free_module k {i:num | i < n},free_module k {i | i < n}))
          (hom_module_action G (free_module k {i:num | i < n})
           (rb:H->(num->K)->num->K) rb)`
      ASSUME_TAC THENL [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
      MP_TAC(ISPECL
           [`k:K ring`; `G:H group`; `top:H topology`; `hom_module (k:K ring)
            (free_module k {i:num | i < n},free_module k {i | i < n})`;
                     `hom_module_action (G:H group)
                         (free_module (k:K ring) {i:num | i < n})
                         (rb:H->(num->K)->num->K) rb`; `RESTRICTION
                         (group_carrier G)
                         (\g. RESTRICTION
                          (group_carrier(FST(free_module (k:K ring)
                             {i:num | i < n})))
                          (SND(free_module k {i:num | i < n}) ((a:H->K) g)))`]
                         CONTINUOUS_CROSSED_HOMOMORPHISM_COCYCLE_1) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
         [`k:K ring`; `G:H group`; `top:H topology`; `hom_module (k:K ring)
          (free_module k {i:num | i < n},free_module k {i | i < n})`;
                     `hom_module_action (G:H group)
                         (free_module (k:K ring) {i:num | i < n})
                         (rb:H->(num->K)->num->K) rb`;
                     `RESTRICTION (group_tuples G 1)
                         (\t. (RESTRICTION (group_carrier G)
                           (\g. RESTRICTION
                            (group_carrier(FST(free_module (k:K ring)
                               {i:num | i < n})))
                            (SND(free_module k {i:num | i < n}) ((a:H->K) g))))
                          (t 0))`;
                     `c:(num->H)->(num->K)->num->K`]
        GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_EQ) THEN
      ASM_REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `X:(num->K)->num->K` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
       `FINITE(IMAGE (free_module_basis (k:K ring) {i:num | i < n})
            {i:num | i < n}) /\ module_basis k (free_module k {i:num | i < n})
           (IMAGE (free_module_basis k {i:num | i < n}) {i:num | i < n}) /\
           CARD(IMAGE (free_module_basis k {i:num | i < n}) {i:num | i < n}) =
           n`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[MODULE_BASIS_FREE_MODULE] THEN
        SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
        TRANS_TAC EQ_TRANS `CARD {i:num | i < n}` THEN
        CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[CARD_NUMSEG_LT]] THEN
        MATCH_MP_TAC CARD_IMAGE_INJ THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
        MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`k:K ring`; `{i:num | i < n}`; `x:num`; `y:num`]
          FREE_MODULE_BASIS_INJECTIVE) THEN
        ASM_SIMP_TAC[FIELD_NONTRIVIAL];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!A B. A IN
           group_carrier(FST(hom_module (k:K ring)
             (free_module k {i:num | i < n},free_module k {i | i < n}))) /\ B
           IN group_carrier(FST(hom_module k
             (free_module k {i:num | i < n},free_module k {i | i < n})))
              ==> module_trace k (free_module k {i:num | i < n})
                   (group_mul
                        (FST(hom_module k
                          (free_module k {i:num | i < n},free_module k
                           {i | i < n}))) A
                        (group_inv
                         (FST(hom_module k
                           (free_module k {i:num | i < n},free_module k
                            {i | i < n}))) B)) =
                  ring_sub k (module_trace k (free_module k {i:num | i < n}) A)
                      (module_trace k (free_module k {i:num | i < n}) B)`
      (LABEL_TAC "trdiv") THENL
       [MAP_EVERY X_GEN_TAC [`A:(num->K)->num->K`; `B:(num->K)->num->K`] THEN
        STRIP_TAC THEN
        MP_TAC(ISPECL
             [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`; `IMAGE
              (free_module_basis (k:K ring) {i:num | i < n}) {i:num | i < n}`]
          MODULE_HOMOMORPHISM_MODULE_TRACE) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; ring_module; FST] THEN
        DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV o CONJUNCT1) THEN
        DISCH_THEN(MP_TAC o SPECL [`A:(num->K)->num->K`; `B:(num->K)->num->K`])
            THEN
        REWRITE_TAC[ASSUME `(A:(num->K)->num->K) IN
             group_carrier(FST(hom_module (k:K ring)
               (free_module k {i:num | i < n},free_module k {i | i < n})))`;
                    ASSUME `(B:(num->K)->num->K) IN
                        group_carrier(FST(hom_module (k:K ring)
                          (free_module k {i:num | i < n},free_module k
                           {i | i < n})))`] THEN
        REWRITE_TAC[group_div; RING_ADDITIVE_GROUP; ring_sub];
        ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `g0:H` o check (fun th ->
        is_eq(concl th) &&
        (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "group_div"
         with Failure _ -> false))) THEN
      REWRITE_TAC[product_module; FST; group_div; PRODUCT_GROUP] THEN
      REWRITE_TAC[RESTRICTION; ASSUME `(g0:H) IN group_carrier G`] THEN
      DISCH_THEN(MP_TAC o AP_TERM
        `module_trace (k:K ring) (free_module k {i:num | i < n})`) THEN
      SUBGOAL_THEN
       `(c:(num->H)->(num->K)->num->K) (\i. g0) IN
           group_carrier(FST(hom_module (k:K ring)
             (free_module k {i:num | i < n},free_module k {i | i < n}))) /\
        module_trace k (free_module k {i:num | i < n}) (c (\i. g0)) = ring_0 k`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                       `rb:H->(num->K)->num->K`; `c:(num->H)->(num->K)->num->K`]
          GROUP_CONTINUOUS_COCYCLES_1_TRACE_ZERO) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPEC `g0:H`) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        MP_TAC(ISPECL
             [`k:K ring`; `G:H group`; `top:H topology`; `hom_module (k:K ring)
              (free_module k {i:num | i < n},free_module k {i | i < n})`;
                       `hom_module_action (G:H group)
                           (free_module (k:K ring) {i:num | i < n})
                           (rb:H->(num->K)->num->K) rb`;
                           `c:(num->H)->(num->K)->num->K`]
          GROUP_CONTINUOUS_COCYCLE_1_CROSSED) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        REWRITE_TAC[continuous_crossed_homomorphisms; crossed_homomorphisms;
                    IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `g0:H` o CONJUNCT1 o CONJUNCT2 o CONJUNCT1)
            THEN
        ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(X:(num->K)->num->K) IN
           group_carrier(FST(hom_module (k:K ring)
             (free_module k {i:num | i < n},free_module k {i | i < n}))) /\
        hom_module_action (G:H group) (free_module k {i:num | i < n})
            (rb:H->(num->K)->num->K) rb g0 X IN
            group_carrier(FST(hom_module k
              (free_module k {i:num | i < n},free_module k {i | i < n})))`
      STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
        FIRST_ASSUM(MATCH_MP_TAC o el 1 o CONJUNCTS o MATCH_MP
             GROUP_MODULE_ACTION o
          check (fun th -> aconv (concl th)
            `group_module (k:K ring) (G:H group)
                (hom_module k
                 (free_module k {i:num | i < n},free_module k {i | i < n}))
                (hom_module_action G (free_module k {i:num | i < n})
                 (rb:H->(num->K)->num->K) rb)`)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "trdiv" (fun th -> REWRITE_TAC[MATCH_MP th
         (CONJ (UNDISCH(SPEC `g0:H` (ASSUME
           `!g. g IN group_carrier (G:H group)
                ==> (RESTRICTION (group_carrier G)
                     (\g. RESTRICTION
                      (group_carrier(FST(free_module (k:K ring)
                         {i:num | i < n})))
                      (SND(free_module k {i:num | i < n}) ((a:H->K) g)))) g IN
                    group_carrier(FST(hom_module k
                      (free_module k {i:num | i < n},free_module k
                       {i | i < n})))`))
           |> REWRITE_RULE[RESTRICTION; ASSUME `(g0:H) IN group_carrier G`])
           (ASSUME `(c:(num->H)->(num->K)->num->K) (\i. g0) IN
                    group_carrier(FST(hom_module (k:K ring)
                          (free_module k {i:num | i < n},free_module k
                           {i | i < n})))`))]) THEN
    SUBGOAL_THEN
       `RESTRICTION (group_carrier(FST(free_module (k:K ring) {i:num | i < n})))
          (\x. group_mul (FST(free_module k {i:num | i < n}))
               (hom_module_action (G:H group) (free_module k {i:num | i < n})
                (rb:H->(num->K)->num->K) rb g0 X x)
                 (group_inv
                      (FST(hom_module k
                        (free_module k {i:num | i < n},free_module k
                         {i | i < n}))) X x)) =
        group_mul
            (FST(hom_module k
              (free_module k {i:num | i < n},free_module k {i | i < n})))
            (hom_module_action G (free_module k {i:num | i < n}) rb rb g0 X)
            (group_inv
             (FST(hom_module k
               (free_module k {i:num | i < n},free_module k {i | i < n}))) X)`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "trdiv" (fun th -> REWRITE_TAC[MATCH_MP th
        (CONJ
             (ASSUME `hom_module_action (G:H group)
              (free_module (k:K ring) {i:num | i < n}) (rb:H->(num->K)->num->K)
              rb g0 X IN
              group_carrier(FST(hom_module k
                (free_module k {i:num | i < n},free_module k {i | i < n})))`)
              (ASSUME `(X:(num->K)->num->K) IN
                   group_carrier(FST(hom_module (k:K ring)
                     (free_module k {i:num | i < n},free_module k
                      {i | i < n})))`))]) THEN
      SUBGOAL_THEN
       `module_homomorphism (k:K ring)
           (free_module k {i:num | i < n},free_module k {i:num | i < n}) X /\
        module_trace k (free_module k {i:num | i < n}) X IN ring_carrier k`
      STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
         [FIRST_ASSUM(MP_TAC o check (fun th ->
            is_comb(concl th) && is_comb(rator(concl th)) &&
            rand(rator(concl th)) = `X:(num->K)->num->K` &&
            (try fst(dest_const(rator(rand(concl th)))) = "GSPEC"
             with Failure _ -> false))) THEN
          REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
          DISCH_TAC THEN MATCH_MP_TAC MODULE_TRACE THEN EXISTS_TAC `IMAGE
              (free_module_basis (k:K ring) {i:num | i < n})
              {i:num | i < n}` THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL
           [`k:K ring`; `G:H group`; `free_module (k:K ring) {i:num | i < n}`;
            `rb:H->(num->K)->num->K`;
                     `IMAGE (free_module_basis (k:K ring) {i:num | i < n})
                         {i:num | i < n}`; `g0:H`; `X:(num->K)->num->K`]
        MODULE_TRACE_HOM_MODULE_ACTION) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_SUB_RZERO; MODULE_TRACE] THEN
      SUBGOAL_THEN
       `module_trace (k:K ring) (free_module k {i:num | i < n})
          (RESTRICTION (group_carrier(FST(free_module k {i:num | i < n})))
            (SND(free_module k {i:num | i < n}) ((a:H->K) g0))) =
        ring_mul k (a g0) (ring_of_num k n)`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `module_trace (k:K ring) (free_module k {i:num | i < n})
            (\x. SND(free_module k {i:num | i < n}) ((a:H->K) g0)
                   ((\x:num->K. x) x))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC MODULE_TRACE_EQ THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
        MP_TAC(ISPECL
             [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
              `\x:num->K. x`; `(a:H->K) g0`; `IMAGE
              (free_module_basis (k:K ring) {i:num | i < n}) {i:num | i < n}`]
          MODULE_TRACE_SMUL) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
          FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          DISCH_THEN SUBST1_TAC] THEN
        MP_TAC(ISPECL
             [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`; `IMAGE
              (free_module_basis (k:K ring) {i:num | i < n}) {i:num | i < n}`]
             MODULE_TRACE_ID) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `(a:H->K) g0 IN ring_carrier k` ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB_RZERO; RING_MUL; RING_OF_NUM; FIELD_MUL_EQ_0;
                   RING_OF_NUM_EQ_0]]);;

let TRACE_ZERO_COHOMOLOGY_1_PREIMAGE_BOUND = prove
 (`!(G:H group) (top:H topology) n (k:K ring) rb Lt u.
        field k /\ FINITE(ring_carrier k) /\ profinite_group G top /\
        ~(ring_char k divides n) /\
        discrete_group_module k G top (free_module k {i:num | i < n}) rb /\
        submodule k
          (group_continuous_cohomology G top
             (hom_module k
               (free_module k {i:num | i < n},free_module k {i | i < n}))
             (hom_module_action G (free_module k {i:num | i < n})
                (rb:H->(num->K)->num->K) rb) 1) Lt /\
        FINITE Lt /\
        module_dimension k
          (subgroup_generated
             (FST(group_continuous_cohomology G top
                (hom_module k
                  (free_module k {i:num | i < n},free_module k {i | i < n}))
                (hom_module_action G (free_module k {i:num | i < n}) rb rb)
                1))
             Lt,
           SND(group_continuous_cohomology G top
                (hom_module k
                  (free_module k {i:num | i < n},free_module k {i | i < n}))
                (hom_module_action G (free_module k {i:num | i < n}) rb rb)
                1)) <=
        module_dimension k
          (group_continuous_cohomology G top
             (hom_module k
               (free_module k {i:num | i < n},free_module k {i | i < n}))
             (hom_module_action G (free_module k {i:num | i < n}) rb rb) 0) +
        1 /\
        u IN Lt /\
        ~(u IN IMAGE
                 (group_continuous_cohomology_map G top
                    (hom_module k
                      (free_module k {i:num | i < n},
                       free_module k {i | i < n}))
                    (hom_module_action G (free_module k {i:num | i < n})
                       rb rb)
                    1 (\f:(num->K)->num->K. f))
                 (group_carrier(FST(group_continuous_cohomology G top
                    (trace_zero_module k (free_module k {i:num | i < n}))
                    (hom_module_action G (free_module k {i:num | i < n})
                       rb rb)
                    1))))
        ==> ?Lt0. submodule k
                    (group_continuous_cohomology G top
                       (trace_zero_module k (free_module k {i:num | i < n}))
                       (hom_module_action G (free_module k {i:num | i < n})
                          rb rb)
                       1) Lt0 /\
                  FINITE Lt0 /\
                  module_dimension k
                    (subgroup_generated
                       (FST(group_continuous_cohomology G top
                          (trace_zero_module k (free_module k {i:num | i < n}))
                          (hom_module_action G (free_module k {i:num | i < n})
                             rb rb)
                          1))
                       Lt0,
                     SND(group_continuous_cohomology G top
                          (trace_zero_module k (free_module k {i:num | i < n}))
                          (hom_module_action G (free_module k {i:num | i < n})
                             rb rb)
                          1)) <=
                  module_dimension k
                    (group_continuous_cohomology G top
                       (trace_zero_module k (free_module k {i:num | i < n}))
                       (hom_module_action G (free_module k {i:num | i < n})
                          rb rb)
                       0) + 1 /\
                  !x. x IN
                      group_carrier(FST(group_continuous_cohomology G top
                        (trace_zero_module k (free_module k {i:num | i < n}))
                        (hom_module_action G (free_module k {i:num | i < n})
                           rb rb)
                        1)) /\
                      (group_continuous_cohomology_map G top
                         (hom_module k
                           (free_module k {i:num | i < n},
                            free_module k {i | i < n}))
                         (hom_module_action G (free_module k {i:num | i < n})
                            rb rb)
                         1 (\f:(num->K)->num->K. f)) x IN Lt
                      ==> x IN Lt0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topological_group G (top:H topology)` ASSUME_TAC THENL
   [ASM_SMT_TAC[profinite_group]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                 `rb:H->(num->K)->num->K`] TRACE_ZERO_ADJOINT_FREE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module (k:K ring) (G:H group) (free_module k {i:num | i < n})
       (rb:H->(num->K)->num->K)`
  ASSUME_TAC THENL [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module (k:K ring)
       (group_continuous_cohomology G (top:H topology)
        (hom_module k
         (free_module k {i:num | i < n},free_module k {i | i < n}))
        (hom_module_action (G:H group) (free_module k {i:num | i < n})
         (rb:H->(num->K)->num->K) rb) 1) /\ module k
       (group_continuous_cohomology G top
        (trace_zero_module k (free_module k {i:num | i < n}))
        (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism (k:K ring)
       (group_continuous_cohomology G (top:H topology)
        (trace_zero_module k (free_module k {i:num | i < n}))
        (hom_module_action (G:H group) (free_module k {i:num | i < n})
         (rb:H->(num->K)->num->K) rb) 1,group_continuous_cohomology G top
        (hom_module k
         (free_module k {i:num | i < n},free_module k {i | i < n}))
        (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1)
       (group_continuous_cohomology_map G top
        (hom_module k
         (free_module k {i:num | i < n},free_module k {i | i < n}))
        (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1
        (\f:(num->K)->num->K. f))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
         [`k:K ring`; `G:H group`; `top:H topology`;
          `trace_zero_module (k:K ring) (free_module k {i:num | i < n})`;
                   `hom_module_action (G:H group)
                       (free_module (k:K ring) {i:num | i < n})
                       (rb:H->(num->K)->num->K) rb`; `hom_module (k:K ring)
                       (free_module k {i:num | i < n},free_module k
                        {i | i < n})`; `hom_module_action (G:H group)
                       (free_module (k:K ring) {i:num | i < n})
                       (rb:H->(num->K)->num->K) rb`; `\f:(num->K)->num->K. f`;
                       `1`]
      GROUP_CONTINUOUS_COHOMOLOGY_MAP) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
                trace_zero_module; FST; SND; GROUP_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  EXISTS_TAC
      `{x | x IN
       group_carrier(FST(group_continuous_cohomology G (top:H topology)
         (trace_zero_module (k:K ring) (free_module k {i:num | i < n}))
         (hom_module_action (G:H group) (free_module k {i:num | i < n})
          (rb:H->(num->K)->num->K) rb) 1)) /\
       (group_continuous_cohomology_map G top
        (hom_module k
         (free_module k {i:num | i < n},free_module k {i | i < n}))
        (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1
        (\f:(num->K)->num->K. f)) x IN Lt}` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
         [`k:K ring`;
          `FST(group_continuous_cohomology G (top:H topology)
           (trace_zero_module (k:K ring) (free_module k {i:num | i < n}))
           (hom_module_action (G:H group) (free_module k {i:num | i < n})
            (rb:H->(num->K)->num->K) rb) 1)`;
          `SND(group_continuous_cohomology G (top:H topology)
           (trace_zero_module (k:K ring) (free_module k {i:num | i < n}))
           (hom_module_action (G:H group) (free_module k {i:num | i < n})
            (rb:H->(num->K)->num->K) rb) 1)`;
                   `FST(group_continuous_cohomology G (top:H topology)
                        (hom_module (k:K ring)
                         (free_module k {i:num | i < n},free_module k
                          {i | i < n}))
                        (hom_module_action (G:H group)
                         (free_module k {i:num | i < n})
                         (rb:H->(num->K)->num->K) rb) 1)`;
                       `SND(group_continuous_cohomology G (top:H topology)
                        (hom_module (k:K ring)
                         (free_module k {i:num | i < n},free_module k
                          {i | i < n}))
                        (hom_module_action (G:H group)
                         (free_module k {i:num | i < n})
                         (rb:H->(num->K)->num->K) rb) 1)`;
                       `group_continuous_cohomology_map G (top:H topology)
                       (hom_module (k:K ring)
                        (free_module k {i:num | i < n},free_module k
                         {i | i < n}))
                       (hom_module_action (G:H group)
                        (free_module k {i:num | i < n})
                        (rb:H->(num->K)->num->K) rb) 1
                       (\f:(num->K)->num->K. f)`;
                       `Lt:(((num->H)->(num->K)->num->K)->bool)->bool`]
      SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[PAIR];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN
       group_carrier(FST(group_continuous_cohomology G (top:H topology)
         (trace_zero_module (k:K ring) (free_module k {i:num | i < n}))
         (hom_module_action (G:H group) (free_module k {i:num | i < n})
          (rb:H->(num->K)->num->K) rb) 1)) /\
          y IN group_carrier(FST(group_continuous_cohomology G top
                (trace_zero_module k (free_module k {i:num | i < n}))
                (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1))
              /\
          (group_continuous_cohomology_map G top
               (hom_module k
                (free_module k {i:num | i < n},free_module k {i | i < n}))
               (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1
               (\f:(num->K)->num->K. f)) x =
              (group_continuous_cohomology_map G top
               (hom_module k
                (free_module k {i:num | i < n},free_module k {i | i < n}))
               (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1
               (\f:(num->K)->num->K. f)) y
          ==> x = y`
  (LABEL_TAC "inj") THENL
   [MAP_EVERY X_GEN_TAC [`x:((num->H)->(num->K)->num->K)->bool`;
                         `y:((num->H)->(num->K)->num->K)->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`;
                   `x:((num->H)->(num->K)->num->K)->bool`;
                   `y:((num->H)->(num->K)->num->K)->bool`]
      TRACE_ZERO_COHOMOLOGY_1_MAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE
       (group_continuous_cohomology_map G (top:H topology)
        (hom_module (k:K ring)
         (free_module k {i:num | i < n},free_module k {i | i < n}))
        (hom_module_action (G:H group) (free_module k {i:num | i < n})
         (rb:H->(num->K)->num->K) rb) 1 (\f:(num->K)->num->K. f))
       ({x | x IN
         group_carrier(FST(group_continuous_cohomology G top
           (trace_zero_module k (free_module k {i:num | i < n}))
           (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1)) /\
         (group_continuous_cohomology_map G top
          (hom_module k
           (free_module k {i:num | i < n},free_module k {i | i < n}))
          (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1
          (\f:(num->K)->num->K. f)) x IN Lt}) SUBSET Lt /\
    ~((u:((num->H)->(num->K)->num->K)->bool) IN IMAGE
         (group_continuous_cohomology_map G top
          (hom_module k
           (free_module k {i:num | i < n},free_module k {i | i < n}))
          (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1
          (\f:(num->K)->num->K. f))
         ({x | x IN
           group_carrier(FST(group_continuous_cohomology G top
             (trace_zero_module k (free_module k {i:num | i < n}))
             (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1)) /\
           (group_continuous_cohomology_map G top
            (hom_module k
             (free_module k {i:num | i < n},free_module k {i | i < n}))
            (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1
            (\f:(num->K)->num->K. f)) x IN Lt}))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `~((u:((num->H)->(num->K)->num->K)->bool) IN
        IMAGE
            (group_continuous_cohomology_map G (top:H topology)
             (hom_module (k:K ring)
              (free_module k {i:num | i < n},free_module k {i | i < n}))
             (hom_module_action (G:H group) (free_module k {i:num | i < n})
              (rb:H->(num->K)->num->K) rb) 1 (\f:(num->K)->num->K. f))
            (group_carrier(FST(group_continuous_cohomology G top
               (trace_zero_module k (free_module k {i:num | i < n}))
               (hom_module_action G (free_module k {i:num | i < n}) rb rb)
               1))))` THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
      `FINITE({x | x IN
        group_carrier(FST(group_continuous_cohomology G (top:H topology)
          (trace_zero_module (k:K ring) (free_module k {i:num | i < n}))
          (hom_module_action (G:H group) (free_module k {i:num | i < n})
           (rb:H->(num->K)->num->K) rb) 1)) /\
        (group_continuous_cohomology_map G top
         (hom_module k
          (free_module k {i:num | i < n},free_module k {i | i < n}))
         (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1
         (\f:(num->K)->num->K. f)) x IN Lt})` ASSUME_TAC THENL
   [MP_TAC(ISPECL
         [`group_continuous_cohomology_map G (top:H topology)
          (hom_module (k:K ring)
           (free_module k {i:num | i < n},free_module k {i | i < n}))
          (hom_module_action (G:H group) (free_module k {i:num | i < n})
           (rb:H->(num->K)->num->K) rb) 1 (\f:(num->K)->num->K. f)`;
          `{x | x IN
           group_carrier(FST(group_continuous_cohomology G (top:H topology)
             (trace_zero_module (k:K ring) (free_module k {i:num | i < n}))
             (hom_module_action (G:H group) (free_module k {i:num | i < n})
             (rb:H->(num->K)->num->K) rb) 1)) /\
           (group_continuous_cohomology_map G top
            (hom_module k
             (free_module k {i:num | i < n},free_module k {i | i < n}))
            (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1
            (\f:(num->K)->num->K. f)) x IN Lt}`] FINITE_IMAGE_INJ_EQ) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `Lt:(((num->H)->(num->K)->num->K)->bool)->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[] THEN
  SUBGOAL_THEN
   `!(M:(((num->H)->(num->K)->num->K)->bool) group#
        (K->(((num->H)->(num->K)->num->K)->bool)->
            ((num->H)->(num->K)->num->K)->bool)) L.
      module (k:K ring) M /\ submodule k M L /\ FINITE L
      ==> CARD L = CARD(ring_carrier k) EXP
                   module_dimension k (subgroup_generated (FST M) L,SND M)`
  (LABEL_TAC "card") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(L:(((num->H)->(num->K)->num->K)->bool)->bool) subgroup_of
                  FST(M:(((num->H)->(num->K)->num->K)->bool) group#
                        (K->(((num->H)->(num->K)->num->K)->bool)->
                            ((num->H)->(num->K)->num->K)->bool))`
    ASSUME_TAC THENL [ASM_SMT_TAC[SUBMODULE_GEN]; ALL_TAC] THEN
    SUBGOAL_THEN
     `module (k:K ring)
        (subgroup_generated
           (FST(M:(((num->H)->(num->K)->num->K)->bool) group#
                  (K->(((num->H)->(num->K)->num->K)->bool)->
                      ((num->H)->(num->K)->num->K)->bool)))
           (L:(((num->H)->(num->K)->num->K)->bool)->bool),SND M)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`;
        `FST(M:(((num->H)->(num->K)->num->K)->bool) group#
               (K->(((num->H)->(num->K)->num->K)->bool)->
                   ((num->H)->(num->K)->num->K)->bool))`;
        `SND(M:(((num->H)->(num->K)->num->K)->bool) group#
               (K->(((num->H)->(num->K)->num->K)->bool)->
                   ((num->H)->(num->K)->num->K)->bool))`;
        `L:(((num->H)->(num->K)->num->K)->bool)->bool`] MODULE_SUBMODULE) THEN
      ASM_REWRITE_TAC[PAIR];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`;
      `(subgroup_generated
          (FST(M:(((num->H)->(num->K)->num->K)->bool) group#
                 (K->(((num->H)->(num->K)->num->K)->bool)->
                     ((num->H)->(num->K)->num->K)->bool)))
          (L:(((num->H)->(num->K)->num->K)->bool)->bool),SND M)`]
      CARD_MODULE_DIMENSION) THEN
    ASM_SIMP_TAC[FST; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
    ASM_SIMP_TAC[FST; CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= CARD(ring_carrier(k:K ring))` ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
    TRANS_TAC LE_TRANS `CARD {ring_0 k:K,ring_1 k}` THEN CONJ_TAC THENL
     [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY] THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC CARD_SUBSET THEN
      ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD({x | x IN
         group_carrier(FST(group_continuous_cohomology G (top:H topology)
           (trace_zero_module (k:K ring) (free_module k {i:num | i < n}))
           (hom_module_action (G:H group) (free_module k {i:num | i < n})
            (rb:H->(num->K)->num->K) rb) 1)) /\
         (group_continuous_cohomology_map G top
          (hom_module k
           (free_module k {i:num | i < n},free_module k {i | i < n}))
          (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1
          (\f:(num->K)->num->K. f)) x IN Lt}) =
    CARD(IMAGE
         (group_continuous_cohomology_map G top
          (hom_module k
           (free_module k {i:num | i < n},free_module k {i | i < n}))
          (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1
          (\f:(num->K)->num->K. f))
         ({x | x IN
           group_carrier(FST(group_continuous_cohomology G top
             (trace_zero_module k (free_module k {i:num | i < n}))
             (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1)) /\
           (group_continuous_cohomology_map G top
            (hom_module k
             (free_module k {i:num | i < n},free_module k {i | i < n}))
            (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1
            (\f:(num->K)->num->K. f)) x IN Lt}))`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(IMAGE
        (group_continuous_cohomology_map G (top:H topology)
         (hom_module (k:K ring)
          (free_module k {i:num | i < n},free_module k {i | i < n}))
         (hom_module_action (G:H group) (free_module k {i:num | i < n})
          (rb:H->(num->K)->num->K) rb) 1 (\f:(num->K)->num->K. f))
        ({x | x IN
          group_carrier(FST(group_continuous_cohomology G top
            (trace_zero_module k (free_module k {i:num | i < n}))
            (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1)) /\
          (group_continuous_cohomology_map G top
           (hom_module k
            (free_module k {i:num | i < n},free_module k {i | i < n}))
           (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1
           (\f:(num->K)->num->K. f)) x IN Lt})) <
    CARD(Lt:(((num->H)->(num->K)->num->K)->bool)->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_PSUBSET THEN ASM_REWRITE_TAC[PSUBSET] THEN
    DISCH_THEN(MP_TAC o SYM) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  USE_THEN "card"
      (MP_TAC o SPECL
       [`group_continuous_cohomology G (top:H topology)
        (trace_zero_module (k:K ring) (free_module k {i:num | i < n}))
        (hom_module_action (G:H group) (free_module k {i:num | i < n})
         (rb:H->(num->K)->num->K) rb) 1`;
        `{x | x IN
         group_carrier(FST(group_continuous_cohomology G (top:H topology)
           (trace_zero_module (k:K ring) (free_module k {i:num | i < n}))
           (hom_module_action (G:H group) (free_module k {i:num | i < n})
            (rb:H->(num->K)->num->K) rb) 1)) /\
         (group_continuous_cohomology_map G top
          (hom_module k
           (free_module k {i:num | i < n},free_module k {i | i < n}))
          (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1
          (\f:(num->K)->num->K. f)) x IN Lt}`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "card"
      (MP_TAC o SPECL
       [`group_continuous_cohomology G (top:H topology)
        (hom_module (k:K ring)
         (free_module k {i:num | i < n},free_module k {i | i < n}))
        (hom_module_action (G:H group) (free_module k {i:num | i < n})
         (rb:H->(num->K)->num->K) rb) 1`;
    `Lt:(((num->H)->(num->K)->num->K)->bool)->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `CARD(ring_carrier(k:K ring)) EXP
      module_dimension k
          (subgroup_generated
           (FST(group_continuous_cohomology G (top:H topology)
             (trace_zero_module k (free_module k {i:num | i < n}))
             (hom_module_action (G:H group) (free_module k {i:num | i < n})
              (rb:H->(num->K)->num->K) rb) 1))
           ({x | x IN
             group_carrier(FST(group_continuous_cohomology G top
               (trace_zero_module k (free_module k {i:num | i < n}))
               (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1))
             /\ (group_continuous_cohomology_map G top
              (hom_module k
               (free_module k {i:num | i < n},free_module k {i | i < n}))
              (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1
              (\f:(num->K)->num->K. f)) x IN Lt}),
                          SND(group_continuous_cohomology G top
                               (trace_zero_module k
                                (free_module k {i:num | i < n}))
                               (hom_module_action G
                                (free_module k {i:num | i < n}) rb rb) 1)) <
    CARD(ring_carrier k) EXP
      module_dimension k
          (subgroup_generated
           (FST(group_continuous_cohomology G top
             (hom_module k
              (free_module k {i:num | i < n},free_module k {i | i < n}))
             (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1))
           Lt,SND(group_continuous_cohomology G top
            (hom_module k
             (free_module k {i:num | i < n},free_module k {i | i < n}))
            (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1))`
  MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LT_EXP] THEN
  MP_TAC(ISPECL [`G:H group`; `top:H topology`; `n:num`; `k:K ring`;
                 `rb:H->(num->K)->num->K`] TRACE_ZERO_COHOMOLOGY_0_DIMENSION)
                     THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `module_dimension k
      (subgroup_generated
           (FST(group_continuous_cohomology G (top:H topology)
             (hom_module (k:K ring)
              (free_module k {i:num | i < n},free_module k {i | i < n}))
             (hom_module_action (G:H group) (free_module k {i:num | i < n})
              (rb:H->(num->K)->num->K) rb) 1))
           Lt,SND(group_continuous_cohomology G top
            (hom_module k
             (free_module k {i:num | i < n},free_module k {i | i < n}))
            (hom_module_action G (free_module k {i:num | i < n}) rb rb) 1)) <=
    module_dimension k
        (group_continuous_cohomology G top
         (hom_module k
          (free_module k {i:num | i < n},free_module k {i | i < n}))
         (hom_module_action G (free_module k {i:num | i < n}) rb rb) 0) +
        1` THEN
  UNDISCH_TAC `2 <= CARD(ring_carrier(k:K ring))` THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* From a place of qb to the p-adic side (A7). For a place (v,m) of qb over  *)
(* p there are an algebraic closure c of Q_p with its absolute value and an  *)
(* embedding e: qb -> c with v = {x | e x integral over Z_p}                 *)
(* (PADIC_EMBEDDING_OVER_PLACE). e maps the decomposition-fixed elements of  *)
(* v into the image of Z_p (PADIC_EMBEDDING_DECOMPOSITION_FIELD_IMAGE), so a *)
(* module flat at v is flat over Z_p for the action through                  *)
(* local_galois_to_global (FLAT_GALOIS_MODULE_PADIC_OF_DECOMPOSITION). There *)
(* is an inertia element acting on the p-th roots of unity as z |-> z^2      *)
(* (PADIC_INERTIA_ROOTS_OF_UNITY_SQUARE), and det = chi_p on the             *)
(* decomposition group gives det = chi_p on the p-adic side                  *)
(* (PADIC_DECOMPOSITION_DET_CYCLOTOMIC).                                     *)
(* ------------------------------------------------------------------------- *)

let PADIC_EMBEDDING_OVER_PLACE = prove
 (`!(qb:A ring) p v m.
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime p /\ valuation_lies_over qb (v,m) p
        ==> ?(c:(((num->int->bool)#(num->int->bool)->bool)#num) ring) h g e.
              algebraically_closed_field c /\
              algebraic_extension(padic_number_field p,c) h /\
              nonarchimedean_absolute_value c g /\
              (!x. x IN ring_carrier c
                   ==> (g x <= &1 <=>
                        integral_element (padic_integer_ring p,c)
                         (h o padic_integer_inclusion p) x)) /\
              ring_monomorphism(qb,c) e /\
              {x | x IN ring_carrier qb /\
                   integral_element (padic_integer_ring p,c)
                    (h o padic_integer_inclusion p) (e x)} = v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [MATCH_MP VALUATION_LIES_OVER_PRIME (ASSUME `prime p`)] o
    check (fun th -> concl th = `valuation_lies_over (qb:A ring) (v,m) p`)) THEN
  SUBGOAL_THEN `field(padic_number_field p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PADIC_NUMBER_FIELD; field_of_fractions]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`
   (X_CHOOSE_THEN
     `h:((num->int->bool)#(num->int->bool)->bool)->
        ((num->int->bool)#(num->int->bool)->bool)#num`
     STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`p:num`; `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)#num`]
   PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `g:(((num->int->bool)#(num->int->bool)->bool)#num)->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))) THEN
  MP_TAC(ISPECL
   [`p:num`; `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)#num`; `qb:A ring`]
   PADIC_EMBEDDING_EXISTS) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `e:A->((num->int->bool)#(num->int->bool)->bool)#num`) THEN
  MP_TAC(ISPECL
   [`p:num`; `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)#num`; `qb:A ring`;
    `e:A->((num->int->bool)#(num->int->bool)->bool)#num`]
   PADIC_EMBEDDING_PLACE) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
  ABBREV_TAC
   `ve = {x | x IN ring_carrier qb /\
              integral_element (padic_integer_ring p,c)
               (h o padic_integer_inclusion p)
               ((e:A->((num->int->bool)#(num->int->bool)->bool)#num) x)}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `me:A->bool`) ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `ve:A->bool`; `me:A->bool`]
    QBAR_VALUATION_SUBRING_TRANSITIVE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)#num`;
    `g:(((num->int->bool)#(num->int->bool)->bool)#num)->real`;
    `(e:A->((num->int->bool)#(num->int->bool)->bool)#num) o (f:A->A)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN EXISTS_TAC `qb:A ring` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_ISOMORPHISM_IMP_MONOMORPHISM THEN
    REWRITE_TAC[GSYM ring_automorphism] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o check
     (fun th -> can (term_match [] `(f:A->A) IN group_carrier G`) (concl th)))
    THEN SIMP_TAC[];
    REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(f:A->A) permutes ring_carrier qb /\ v SUBSET ring_carrier qb`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o check
         (fun th -> can (term_match [] `(f:A->A) IN group_carrier G`)
                        (concl th))) THEN SIMP_TAC[];
        UNDISCH_TAC `valuation_subring (qb:A ring) v` THEN
        SIMP_TAC[valuation_subring; subring_of]];
      ALL_TAC] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    TRANS_TAC EQ_TRANS `(x:A) IN ring_carrier qb /\ (f:A->A) x IN ve` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `ve:A->bool` &&
        is_comb(lhand(concl th)) && is_const(rator(lhand(concl th))) &&
        fst(dest_const(rator(lhand(concl th)))) = "GSPEC")) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`f:A->A`; `ring_carrier(qb:A ring)`; `x:A`]
        PERMUTES_IN_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC TAUT;
      UNDISCH_THEN `IMAGE (f:A->A) v = ve` (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      MP_TAC(ISPECL [`f:A->A`; `ring_carrier(qb:A ring)`]
        PERMUTES_INJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[UNWIND_THM1] THEN
      UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier qb` THEN SET_TAC[]]]);;

let PADIC_EMBEDDING_DECOMPOSITION_FIELD_IMAGE = prove
 (`!p (c:C ring) h (k:A ring) e m x.
        ring_char k = 0 /\ algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ algebraic_extension(padic_number_field p,c) h /\
        algebraically_closed_field c /\ ring_monomorphism(k,c) e /\
        maximal_ideal
         (subring_generated k
           {y | y IN ring_carrier k /\
                integral_element (padic_integer_ring p,c)
                 (h o padic_integer_inclusion p) (e y)}) m /\
        integral_element (padic_integer_ring p,c)
         (h o padic_integer_inclusion p) (e x) /\
        x IN fixed_field k
              (group_carrier
                (decomposition_group(subfield_generated k {},k) I
                  (m INTER ring_carrier(ring_of_integers k))))
        ==> e x IN IMAGE (h o padic_integer_inclusion p)
                         (ring_carrier(padic_integer_ring p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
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
  MP_TAC(ISPECL [`padic_integer_ring p`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `(e:A->C) x`] INTEGRALLY_CLOSED_INTEGRAL_IMAGE) THEN
  REWRITE_TAC[GSYM padic_number_field; GSYM padic_integer_inclusion] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[INTEGER_ADIC_COMPLETION; DVR; PID_IMP_INTEGRALLY_CLOSED];
    ASM_SMT_TAC[field_extension];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP FIXED_FIELD_GALOIS_GROUP o
    check (fun th -> concl th = `galois_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`)) THEN
  REWRITE_TAC[IN_FIXED_FIELD] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_FIXED_FIELD]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `k:A ring`; `e:A->C`; `m:A->bool`]
    LOCAL_GALOIS_TO_GLOBAL_DECOMPOSITION_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC
   `local_galois_to_global (k:A ring,c:C ring) e t`) THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (q <=> p) ==> r`) THEN CONJ_TAC THENL
   [EXISTS_TAC `t:C->C` THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `t:C->C`]
    LOCAL_GALOIS_TO_GLOBAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    ASM_SMT_TAC[IN_GALOIS_GROUP];
    DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[]);;

let FLAT_GALOIS_MODULE_PADIC_OF_DECOMPOSITION = prove
 (`!p (c:C ring) h (k:A ring) e m (M:V group) act.
        ring_char k = 0 /\ algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ algebraic_extension(padic_number_field p,c) h /\
        algebraically_closed_field c /\ ring_monomorphism(k,c) e /\
        maximal_ideal
         (subring_generated k
           {x | x IN ring_carrier k /\
                integral_element (padic_integer_ring p,c)
                 (h o padic_integer_inclusion p) (e x)}) m /\
        flat_galois_module
         (subring_generated k
           ({x | x IN ring_carrier k /\
                 integral_element (padic_integer_ring p,c)
                  (h o padic_integer_inclusion p) (e x)} INTER
            fixed_field k
             (group_carrier
               (decomposition_group(subfield_generated k {},k) I
                 (m INTER ring_carrier(ring_of_integers k))))),k) I M act
        ==> flat_galois_module (padic_integer_ring p,c)
             (h o padic_integer_inclusion p) M
             (\t. act(local_galois_to_global (k,c) e t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th = `ring_monomorphism(k:A ring,c:C ring) e`)) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `k:A ring`; `e:A->C`] PADIC_EMBEDDING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `v = {x | x IN ring_carrier k /\
             integral_element (padic_integer_ring p,c)
              ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
               padic_integer_inclusion p) ((e:A->C) x)}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (MP_TAC o SPEC `m:A->bool`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_FIELD_DVR) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_FIELD_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN STRIP_TAC THEN
  ABBREV_TAC
   `ov = v INTER
        fixed_field k
         (group_carrier
           (decomposition_group(subfield_generated k {},k) I
             (m INTER ring_carrier(ring_of_integers (k:A ring)))))` THEN
  MP_TAC(ISPECL [`subring_generated k (ov:A->bool)`; `k:A ring`; `c:C ring`;
                 `I:A->A`; `e:A->C`;
                 `local_galois_to_global (k:A ring,c:C ring) e`;
                 `M:V group`; `act:(A->A)->V->V`]
    FLAT_GALOIS_MODULE_CHANGE_FIELD) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
    MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `t:C->C`]
      LOCAL_GALOIS_TO_GLOBAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o
      check (fun th ->
        can (find_term ((=) `subfield_generated (k:A ring) {}`))
            (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "local_galois_to_global")) (concl th))) THEN
    ASM_REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o check (fun th ->
      concl th = `ring_monomorphism(k:A ring,c:C ring) e`)) THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`e:A->C`;
                 `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
                  padic_integer_inclusion p`;
                 `subring_generated k (ov:A->bool)`; `padic_integer_ring p`;
                 `c:C ring`] RING_HOMOMORPHISM_MONOMORPHISM_FACTOR) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
               CARRIER_SUBRING_GENERATED_SUBRING] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A` THEN
    DISCH_TAC THEN
    MATCH_MP_TAC PADIC_EMBEDDING_DECOMPOSITION_FIELD_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `k:A ring`; `m:A->bool`] THEN
    UNDISCH_TAC `(x:A) IN ov` THEN EXPAND_TAC "ov" THEN EXPAND_TAC "v" THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `f:A->num->int->bool` STRIP_ASSUME_TAC)] THEN
  MATCH_MP_TAC FLAT_GALOIS_MODULE_BASE_CHANGE THEN
  MAP_EVERY EXISTS_TAC
   [`subring_generated k (ov:A->bool)`; `f:A->num->int->bool`; `e:A->C`] THEN
  ASM_SIMP_TAC[o_THM; CARRIER_SUBRING_GENERATED_SUBRING;
               RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let PADIC_INERTIA_ROOTS_OF_UNITY_SQUARE = prove
 (`!p (c:C ring) h g (k:A ring) e.
        ring_char k = 0 /\ algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\
        algebraic_extension(padic_number_field p,c) h /\
        algebraically_closed_field c /\ ring_monomorphism(k,c) e /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x))
        ==> ?t0. t0 IN group_carrier(galois_group(padic_integer_ring p,c)
                                      (h o padic_integer_inclusion p)) /\
                 (!y. y IN ring_carrier c /\ g y <= &1
                      ==> g(ring_sub c (t0 y) y) < &1) /\
                 (!z. z IN ring_carrier c /\ ring_pow c z p = ring_1 c
                      ==> t0 z = ring_pow c z 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `k:A ring`; `e:A->C`] PADIC_EMBEDDING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `v = {x | x IN ring_carrier k /\
             integral_element (padic_integer_ring p,c)
              ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
               padic_integer_inclusion p) ((e:A->C) x)}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:A->bool`) MP_TAC)) THEN
  DISCH_THEN(MP_TAC o SPEC `m:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `&2:int`]
    QBAR_INERTIA_ROOTS_OF_UNITY_POW) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    REWRITE_TAC[INTEGER_MOD_RING_CARRIER_REM_EQ; INT_OF_NUM_REM;
                INT_OF_NUM_EQ] THEN
    CONJ_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM num_coprime] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
    ASM_SMT_TAC[PRIME_2; DIVIDES_PRIME_PRIME];
    ALL_TAC] THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `k:A ring`; `e:A->C`; `g:C->real`; `m:A->bool`; `s:A->A`]
    LOCAL_GALOIS_TO_GLOBAL_INERTIA_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:C->C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t:C->C` THEN
  SUBGOAL_THEN
   `field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(padic_integer_ring p,c)
     ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
      padic_integer_inclusion p) =
    galois_group(padic_number_field p,c) h`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_FIELD_OF_FRACTIONS THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `z:C` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_ROOTS_OF_UNITY_IMAGE) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `z:C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `t:C->C`]
    LOCAL_GALOIS_TO_GLOBAL) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[IN_GALOIS_GROUP]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A` o CONJUNCT2) THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW
   (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
     (ASSUME `ring_monomorphism(k:A ring,c:C ring) e`))) THEN
  ASM_REWRITE_TAC[]);;

let PADIC_DECOMPOSITION_DET_CYCLOTOMIC = prove
 (`!p (c:C ring) h (k:A ring) e m (kk:K ring) rb.
        ring_char k = 0 /\ algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ algebraic_extension(padic_number_field p,c) h /\
        algebraically_closed_field c /\ ring_monomorphism(k,c) e /\
        maximal_ideal
         (subring_generated k
           {x | x IN ring_carrier k /\
                integral_element (padic_integer_ring p,c)
                 (h o padic_integer_inclusion p) (e x)}) m /\
        (!g. g IN group_carrier
                   (galois_group
                     (subring_generated k
                       ({x | x IN ring_carrier k /\
                             integral_element (padic_integer_ring p,c)
                              (h o padic_integer_inclusion p) (e x)} INTER
                        fixed_field k
                         (group_carrier
                           (decomposition_group
                             (subfield_generated k {},k) I
                             (m INTER ring_carrier(ring_of_integers k))))),
                      k) I)
             ==> module_det kk (free_module kk {j:num | j < 2}) (rb g) =
                 ring_of_int kk (cyclotomic_character k p g))
        ==> !t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p))
                ==> module_det kk (free_module kk {j:num | j < 2})
                      (rb(local_galois_to_global (k,c) e t)) =
                    ring_of_int kk (cyclotomic_character c p t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th = `ring_monomorphism(k:A ring,c:C ring) e`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o
    check (fun th -> concl th =
      `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                  (h o padic_integer_inclusion p))`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `t:C->C`]
    LOCAL_GALOIS_TO_GLOBAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `t:C->C`; `p:num`]
    LOCAL_GALOIS_TO_GLOBAL_CYCLOTOMIC_CHARACTER) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[PRIME_0]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `k:A ring`; `e:A->C`] PADIC_EMBEDDING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `v = {x | x IN ring_carrier k /\
             integral_element (padic_integer_ring p,c)
              ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
               padic_integer_inclusion p) ((e:A->C) x)}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (MP_TAC o SPEC `m:A->bool`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_FIELD_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o
    check (fun th ->
      can (find_term ((=) `subfield_generated (k:A ring) {}`))
          (concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "local_galois_to_global")) (concl th))) THEN
  ASM_REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o check (fun th ->
    concl th = `ring_monomorphism(k:A ring,c:C ring) e`)) THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `k:A ring`; `e:A->C`; `m:A->bool`; `x:A`]
    PADIC_EMBEDDING_DECOMPOSITION_FIELD_IMAGE) THEN
  UNDISCH_TAC
   `(x:A) IN v INTER
     fixed_field k
      (group_carrier
        (decomposition_group(subfield_generated k {},k) I
          (m INTER ring_carrier(ring_of_integers (k:A ring)))))` THEN
  EXPAND_TAC "v" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->int->bool` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Transport of the trace-zero bound. Isomorphic modules have the same       *)
(* module_dimension (MODULE_DIMENSION_ISOMORPHISM, no finiteness needed). A  *)
(* bound of the shape of flat_tangent_bound on a profinite group transports  *)
(* along a topological isomorphism under which the condition cocycles        *)
(* correspond (LOCAL_TRACE_ZERO_BOUND_TRANSPORT), and                        *)
(* FLAT_TANGENT_BOUND_OF_PADIC applies it to local_galois_to_global: a       *)
(* trace-zero bound on the p-adic side gives flat_tangent_bound qb (v,m) k   *)
(* rb pl.                                                                    *)
(* ------------------------------------------------------------------------- *)

let LOCAL_TRACE_ZERO_BOUND_TRANSPORT = prove
 (`!(G:H group) (top:H topology) (G':E group) (top':E topology) iv
    (k:K ring) rb (pl:L->K)
    (Q:(K#K)ring#(L->K#K)#(K#K->K)->(H->(num->K#K)->num->K#K)->bool)
    (Q':(K#K)ring#(L->K#K)#(K#K->K)->(E->(num->K#K)->num->K#K)->bool).
        field k /\ ~(ring_char k divides 2) /\
        profinite_group G top /\ profinite_group G' top' /\
        group_isomorphism (G',G) iv /\ homeomorphic_map (top',top) iv /\
        discrete_group_module k G top (free_module k {i:num | i < 2}) rb /\
        condition_cocycles G 2 k rb pl Q SUBSET
        continuous_crossed_homomorphisms G top
          (hom_module k (free_module k {i | i < 2},
                         free_module k {i | i < 2}))
          (hom_module_action G (free_module k {i | i < 2}) rb rb) /\
        (!d. d IN condition_cocycles G 2 k rb pl Q
             ==> RESTRICTION (group_carrier G') (\g. d(iv g)) IN
                 condition_cocycles G' 2 k (\g. rb(iv g)) pl Q') /\
        (?Lt'. submodule k
                 (group_continuous_cohomology G' top'
                   (trace_zero_module k (free_module k {i | i < 2}))
                   (hom_module_action G' (free_module k {i | i < 2})
                      (\g. rb(iv g)) (\g. rb(iv g))) 1) Lt' /\
               module_dimension k
                 (subgroup_generated
                   (FST(group_continuous_cohomology G' top'
                     (trace_zero_module k (free_module k {i | i < 2}))
                     (hom_module_action G' (free_module k {i | i < 2})
                        (\g. rb(iv g)) (\g. rb(iv g))) 1)) Lt',
                  SND(group_continuous_cohomology G' top'
                    (trace_zero_module k (free_module k {i | i < 2}))
                    (hom_module_action G' (free_module k {i | i < 2})
                       (\g. rb(iv g)) (\g. rb(iv g))) 1)) <=
               module_dimension k
                 (group_continuous_cohomology G' top'
                   (trace_zero_module k (free_module k {i | i < 2}))
                   (hom_module_action G' (free_module k {i | i < 2})
                      (\g. rb(iv g)) (\g. rb(iv g))) 0) + 1 /\
               {right_coset
                 (subgroup_generated
                   (FST(group_cochains G'
                     (trace_zero_module k (free_module k {i | i < 2})) 1))
                   (group_continuous_cocycles G' top'
                     (trace_zero_module k (free_module k {i | i < 2}))
                     (hom_module_action G' (free_module k {i | i < 2})
                        (\g. rb(iv g)) (\g. rb(iv g))) 1))
                 (group_continuous_coboundaries G' top'
                   (trace_zero_module k (free_module k {i | i < 2}))
                   (hom_module_action G' (free_module k {i | i < 2})
                      (\g. rb(iv g)) (\g. rb(iv g))) 1)
                 (RESTRICTION (group_tuples G' 1) (\t. c(t 0))) | c |
                c IN {d | d IN condition_cocycles G' 2 k (\g. rb(iv g)) pl Q' /\
                          !g. g IN group_carrier G'
                              ==> module_trace k (free_module k {i | i < 2})
                                    (d g) = ring_0 k}}
               SUBSET Lt')
        ==> ?Lt. submodule k
                   (group_continuous_cohomology G top
                     (trace_zero_module k (free_module k {i | i < 2}))
                     (hom_module_action G (free_module k {i | i < 2}) rb rb)
                     1) Lt /\
                 module_dimension k
                   (subgroup_generated
                     (FST(group_continuous_cohomology G top
                       (trace_zero_module k (free_module k {i | i < 2}))
                       (hom_module_action G (free_module k {i | i < 2})
                          rb rb) 1)) Lt,
                    SND(group_continuous_cohomology G top
                      (trace_zero_module k (free_module k {i | i < 2}))
                      (hom_module_action G (free_module k {i | i < 2})
                         rb rb) 1)) <=
                 module_dimension k
                   (group_continuous_cohomology G top
                     (trace_zero_module k (free_module k {i | i < 2}))
                     (hom_module_action G (free_module k {i | i < 2}) rb rb)
                     0) + 1 /\
                 {right_coset
                   (subgroup_generated
                     (FST(group_cochains G
                       (trace_zero_module k (free_module k {i | i < 2})) 1))
                     (group_continuous_cocycles G top
                       (trace_zero_module k (free_module k {i | i < 2}))
                       (hom_module_action G (free_module k {i | i < 2}) rb rb)
                       1))
                   (group_continuous_coboundaries G top
                     (trace_zero_module k (free_module k {i | i < 2}))
                     (hom_module_action G (free_module k {i | i < 2}) rb rb)
                     1)
                   (RESTRICTION (group_tuples G 1) (\t. c(t 0))) | c |
                  c IN {d | d IN condition_cocycles G 2 k rb pl Q /\
                            !g. g IN group_carrier G
                                ==> module_trace k (free_module k {i | i < 2})
                                      (d g) = ring_0 k}}
                 SUBSET Lt`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `Lt':(((num->E)->((num->K)->num->K))->bool)->bool`
        STRIP_ASSUME_TAC)))))))))) THEN
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
  DISCH_THEN(X_CHOOSE_TAC `jv:H->E`) THEN
  SUBGOAL_THEN
   `group_isomorphism (G:H group,G':E group) jv /\
    continuous_map (top:H topology,top':E topology) jv /\
    continuous_map (top',top) (iv:E->H) /\
    (!x. x IN group_carrier G' ==> jv(iv x) = x) /\
    (!y. y IN group_carrier G ==> iv(jv y) = y)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [homeomorphic_maps])
    THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `topspace top' = group_carrier(G':E group) /\
                  topspace top = group_carrier(G:H group)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[profinite_group; topological_group]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_ISOMORPHISM_INVERSE THEN
      EXISTS_TAC `iv:E->H` THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(G':E group,G:H group) iv /\
    group_homomorphism(G,G') jv /\
    topological_group G top /\ topological_group G' top'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[group_isomorphism; group_isomorphisms; profinite_group];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module k G' top' (free_module k {i:num | i < 2})
      (\g. (rb:H->(num->K)->num->K) (iv g)) /\
    discrete_group_module k G top
      (trace_zero_module k (free_module k {i:num | i < 2}))
      (hom_module_action G (free_module k {i:num | i < 2}) rb rb) /\
    discrete_group_module k (G':E group) (top':E topology)
      (trace_zero_module k (free_module k {i:num | i < 2}))
      (hom_module_action G' (free_module k {i:num | i < 2})
         (\g. rb((iv:E->H) g)) (\g. rb(iv g)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b /\ c) ==> a /\ b /\ c`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
      MAP_EVERY EXISTS_TAC [`G:H group`; `top:H topology`] THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN CONJ_TAC THEN
      MATCH_MP_TAC DISCRETE_GROUP_MODULE_TRACE_ZERO_MODULE THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. module_isomorphism (k:K ring)
         (group_continuous_cohomology (G:H group) top
            (trace_zero_module k (free_module k {i:num | i < 2}))
            (hom_module_action G (free_module k {i:num | i < 2})
               (rb:H->(num->K)->num->K) rb) n,
          group_continuous_cohomology (G':E group) top'
            (trace_zero_module k (free_module k {i:num | i < 2}))
            (hom_module_action G' (free_module k {i:num | i < 2})
               (\g. rb((iv:E->H) g)) (\g. rb(iv g))) n)
         (group_continuous_compatible_cohomology_map G' top'
            (trace_zero_module k (free_module k {i:num | i < 2}))
            (hom_module_action G' (free_module k {i:num | i < 2})
               (\g. rb(iv g)) (\g. rb(iv g))) n iv
            (\x:(num->K)->num->K. x))`
  (LABEL_TAC "iso") THENL
   [GEN_TAC THEN MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_ISOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`jv:H->E`; `\x:(num->K)->num->K. x`] THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
    MAP_EVERY X_GEN_TAC [`g:E`; `x:(num->K)->num->K`] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC HOM_MODULE_ACTION_PULLBACK THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "iso" (MP_TAC o SPEC `1`) THEN
  USE_THEN "iso" (MP_TAC o SPEC `0`) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_var t && fst(dest_var t) = "Lt'")) (concl th))))
  THEN
  ABBREV_TAC
   `H1 = group_continuous_cohomology (G:H group) top
          (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
          (hom_module_action G (free_module k {i:num | i < 2})
             (rb:H->(num->K)->num->K) rb) 1` THEN
  ABBREV_TAC
   `H0 = group_continuous_cohomology (G:H group) top
          (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
          (hom_module_action G (free_module k {i:num | i < 2})
             (rb:H->(num->K)->num->K) rb) 0` THEN
  ABBREV_TAC
   `H1' = group_continuous_cohomology (G':E group) top'
          (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
          (hom_module_action G' (free_module k {i:num | i < 2})
             (\g. (rb:H->(num->K)->num->K)((iv:E->H) g)) (\g. rb(iv g))) 1` THEN
  ABBREV_TAC
   `H0' = group_continuous_cohomology (G':E group) top'
          (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
          (hom_module_action G' (free_module k {i:num | i < 2})
             (\g. (rb:H->(num->K)->num->K)((iv:E->H) g)) (\g. rb(iv g))) 0` THEN
  REPEAT DISCH_TAC THEN
  ABBREV_TAC
   `ph1 = group_continuous_compatible_cohomology_map (G':E group)
          (top':E topology)
          (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
          (hom_module_action G' (free_module k {i:num | i < 2})
             (\g. (rb:H->(num->K)->num->K)((iv:E->H) g)) (\g. rb(iv g))) 1
          iv (\x:(num->K)->num->K. x)` THEN
  SUBGOAL_THEN
   `module (k:K ring) (H1:((((num->H)->(num->K)->num->K)->bool))group#
                  (K->(((num->H)->(num->K)->num->K)->bool)->
                      (((num->H)->(num->K)->num->K)->bool))) /\
    module k (H1':((((num->E)->(num->K)->num->K)->bool))group#
                  (K->(((num->E)->(num->K)->num->K)->bool)->
                      (((num->E)->(num->K)->num->K)->bool))) /\
    module k (H0:((((num->H)->(num->K)->num->K)->bool))group#
                  (K->(((num->H)->(num->K)->num->K)->bool)->
                      (((num->H)->(num->K)->num->K)->bool))) /\
    module k (H0':((((num->E)->(num->K)->num->K)->bool))group#
                  (K->(((num->E)->(num->K)->num->K)->bool)->
                      (((num->E)->(num->K)->num->K)->bool)))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["H1"; "H1'"; "H0"; "H0'"] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism (k:K ring)
     (H1:((((num->H)->(num->K)->num->K)->bool))group#
         (K->(((num->H)->(num->K)->num->K)->bool)->
             (((num->H)->(num->K)->num->K)->bool)),
      H1':((((num->E)->(num->K)->num->K)->bool))group#
         (K->(((num->E)->(num->K)->num->K)->bool)->
             (((num->E)->(num->K)->num->K)->bool))) ph1 /\
    group_isomorphism (FST H1,FST H1') ph1`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_ISOMORPHISM_GEN]; ALL_TAC] THEN
  EXISTS_TAC
   `{x | x IN group_carrier(FST(H1:((((num->H)->(num->K)->num->K)->bool))group#
         (K->(((num->H)->(num->K)->num->K)->bool)->
             (((num->H)->(num->K)->num->K)->bool)))) /\
         (ph1:(((num->H)->(num->K)->num->K)->bool)->
              (((num->E)->(num->K)->num->K)->bool)) x IN Lt'}` THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b /\ c) ==> a /\ b /\ c`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`;
      `FST(H1:((((num->H)->(num->K)->num->K)->bool))group#
         (K->(((num->H)->(num->K)->num->K)->bool)->
             (((num->H)->(num->K)->num->K)->bool)))`;
      `SND(H1:((((num->H)->(num->K)->num->K)->bool))group#
         (K->(((num->H)->(num->K)->num->K)->bool)->
             (((num->H)->(num->K)->num->K)->bool)))`;
      `FST(H1':((((num->E)->(num->K)->num->K)->bool))group#
         (K->(((num->E)->(num->K)->num->K)->bool)->
             (((num->E)->(num->K)->num->K)->bool)))`;
      `SND(H1':((((num->E)->(num->K)->num->K)->bool))group#
         (K->(((num->E)->(num->K)->num->K)->bool)->
             (((num->E)->(num->K)->num->K)->bool)))`;
      `ph1:(((num->H)->(num->K)->num->K)->bool)->
           (((num->E)->(num->K)->num->K)->bool)`;
      `Lt':((((num->E)->(num->K)->num->K)->bool))->bool`]
     SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[PAIR];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ph1:(((num->H)->(num->K)->num->K)->bool)->
              (((num->E)->(num->K)->num->K)->bool))
      {x | x IN group_carrier
                 (FST(H1:((((num->H)->(num->K)->num->K)->bool))group#
         (K->(((num->H)->(num->K)->num->K)->bool)->
             (((num->H)->(num->K)->num->K)->bool)))) /\ ph1 x IN Lt'} = Lt'`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT1 o
      GEN_REWRITE_RULE I [SUBMODULE_GEN] o check (fun th ->
        is_comb(concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "submodule" &&
        is_var(rand(concl th)) && fst(dest_var(rand(concl th))) = "Lt'")) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o check (fun th ->
        is_comb(concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "group_isomorphism" &&
        is_var(rand(concl th)) && fst(dest_var(rand(concl th))) = "ph1")) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_dimension (k:K ring)
     (subgroup_generated
       (FST(H1:((((num->H)->(num->K)->num->K)->bool))group#
         (K->(((num->H)->(num->K)->num->K)->bool)->
             (((num->H)->(num->K)->num->K)->bool))))
       {x | x IN group_carrier (FST H1) /\
            (ph1:(((num->H)->(num->K)->num->K)->bool)->
                 (((num->E)->(num->K)->num->K)->bool)) x IN Lt'},
      SND H1) =
    module_dimension k (subgroup_generated (FST H1') Lt',SND H1')`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC MODULE_DIMENSION_ISOMORPHISM THEN
    EXISTS_TAC `ph1:(((num->H)->(num->K)->num->K)->bool)->
                    (((num->E)->(num->K)->num->K)->bool)` THEN
    MP_TAC(ISPECL
     [`k:K ring`;
      `FST(H1:((((num->H)->(num->K)->num->K)->bool))group#
         (K->(((num->H)->(num->K)->num->K)->bool)->
             (((num->H)->(num->K)->num->K)->bool)))`;
      `SND(H1:((((num->H)->(num->K)->num->K)->bool))group#
         (K->(((num->H)->(num->K)->num->K)->bool)->
             (((num->H)->(num->K)->num->K)->bool)))`;
      `FST(H1':((((num->E)->(num->K)->num->K)->bool))group#
         (K->(((num->E)->(num->K)->num->K)->bool)->
             (((num->E)->(num->K)->num->K)->bool)))`;
      `SND(H1':((((num->E)->(num->K)->num->K)->bool))group#
         (K->(((num->E)->(num->K)->num->K)->bool)->
             (((num->E)->(num->K)->num->K)->bool)))`;
      `ph1:(((num->H)->(num->K)->num->K)->bool)->
           (((num->E)->(num->K)->num->K)->bool)`;
      `{x | x IN group_carrier (FST(H1:((((num->H)->(num->K)->num->K)->bool))
              group#(K->(((num->H)->(num->K)->num->K)->bool)->
                     (((num->H)->(num->K)->num->K)->bool)))) /\
            (ph1:(((num->H)->(num->K)->num->K)->bool)->
                 (((num->E)->(num->K)->num->K)->bool)) x IN Lt'}`;
      `Lt':((((num->E)->(num->K)->num->K)->bool))->bool`]
     MODULE_ISOMORPHISM_BETWEEN_SUBMODULES) THEN
    MP_TAC(ISPECL
     [`k:K ring`;
      `FST(H1':((((num->E)->(num->K)->num->K)->bool))group#
         (K->(((num->E)->(num->K)->num->K)->bool)->
             (((num->E)->(num->K)->num->K)->bool)))`;
      `SND(H1':((((num->E)->(num->K)->num->K)->bool))group#
         (K->(((num->E)->(num->K)->num->K)->bool)->
             (((num->E)->(num->K)->num->K)->bool)))`;
      `Lt':((((num->E)->(num->K)->num->K)->bool))->bool`]
     MODULE_SUBMODULE) THEN
    MP_TAC(ISPECL
     [`k:K ring`;
      `FST(H1:((((num->H)->(num->K)->num->K)->bool))group#
         (K->(((num->H)->(num->K)->num->K)->bool)->
             (((num->H)->(num->K)->num->K)->bool)))`;
      `SND(H1:((((num->H)->(num->K)->num->K)->bool))group#
         (K->(((num->H)->(num->K)->num->K)->bool)->
             (((num->H)->(num->K)->num->K)->bool)))`;
      `{x | x IN group_carrier (FST(H1:((((num->H)->(num->K)->num->K)->bool))
              group#(K->(((num->H)->(num->K)->num->K)->bool)->
                     (((num->H)->(num->K)->num->K)->bool)))) /\
            (ph1:(((num->H)->(num->K)->num->K)->bool)->
                 (((num->E)->(num->K)->num->K)->bool)) x IN Lt'}`]
     MODULE_SUBMODULE) THEN
    ASM_REWRITE_TAC[PAIR] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_dimension (k:K ring)
      (H0':((((num->E)->(num->K)->num->K)->bool))group#
         (K->(((num->E)->(num->K)->num->K)->bool)->
             (((num->E)->(num->K)->num->K)->bool))) =
    module_dimension k (H0:((((num->H)->(num->K)->num->K)->bool))group#
         (K->(((num->H)->(num->K)->num->K)->bool)->
             (((num->H)->(num->K)->num->K)->bool)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_DIMENSION_ISOMORPHISM THEN
    EXISTS_TAC
     `group_continuous_compatible_cohomology_map (G':E group)
        (top':E topology)
        (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
        (hom_module_action G' (free_module k {i:num | i < 2})
           (\g. (rb:H->(num->K)->num->K)((iv:E->H) g)) (\g. rb(iv g))) 0
        iv (\x:(num->K)->num->K. x)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_const(rator(rator(concl th)))) = "<="
      with Failure _ -> false))
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
  X_GEN_TAC `d:H->(num->K)->num->K` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module (k:K ring) (G:H group)
      (hom_module k (free_module k {i:num | i < 2},free_module k {i | i < 2}))
      (hom_module_action G (free_module k {i | i < 2})
         (rb:H->(num->K)->num->K) rb)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_HOM_MODULE THEN
    ASM_SMT_TAC[discrete_group_module];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(d:H->(num->K)->num->K) IN
    continuous_crossed_homomorphisms G top
      (hom_module k (free_module k {i:num | i < 2},free_module k {i | i < 2}))
      (hom_module_action G (free_module k {i | i < 2}) rb rb)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `G:H group`; `top:H topology`;
    `hom_module k (free_module (k:K ring) {i:num | i < 2},
                   free_module k {i | i < 2})`;
    `hom_module_action G (free_module (k:K ring) {i:num | i < 2})
       (rb:H->(num->K)->num->K) rb`;
    `d:H->(num->K)->num->K`] CONTINUOUS_CROSSED_HOMOMORPHISM_COCYCLE_1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (group_tuples (G:H group) 1) (\t. (d:H->(num->K)->num->K)(t 0))
    IN group_continuous_cocycles G top
         (trace_zero_module k (free_module k {i:num | i < 2}))
         (hom_module_action G (free_module k {i | i < 2}) rb rb) 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`G:H group`; `top:H topology`; `2`; `k:K ring`;
      `rb:H->(num->K)->num->K`;
      `RESTRICTION (group_tuples (G:H group) 1)
         (\t. (d:H->(num->K)->num->K)(t 0))`]
     GROUP_CONTINUOUS_COCYCLES_1_TRACE_ZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; IN_GROUP_TUPLES];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "H1" THEN
    MP_TAC(ISPECL
     [`k:K ring`; `G:H group`; `top:H topology`;
      `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
      `hom_module_action G (free_module (k:K ring) {i:num | i < 2})
         (rb:H->(num->K)->num->K) rb`; `1`]
     CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC
     `RESTRICTION (group_tuples (G:H group) 1)
        (\t. (d:H->(num->K)->num->K)(t 0))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "ph1" THEN
  MP_TAC(ISPECL
   [`k:K ring`; `G:H group`; `top:H topology`; `G':E group`;
    `top':E topology`;
    `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
    `hom_module_action G (free_module (k:K ring) {i:num | i < 2})
       (rb:H->(num->K)->num->K) rb`;
    `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`;
    `hom_module_action G' (free_module (k:K ring) {i:num | i < 2})
       (\g. (rb:H->(num->K)->num->K)((iv:E->H) g)) (\g. rb(iv g))`;
    `iv:E->H`; `\x:(num->K)->num->K. x`; `1`]
   GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
    MAP_EVERY X_GEN_TAC [`g:E`; `x:(num->K)->num->K`] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC HOM_MODULE_ACTION_PULLBACK THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC
     `RESTRICTION (group_tuples (G:H group) 1)
        (\t. (d:H->(num->K)->num->K)(t 0))` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `group_compatible_cochain_map (G':E group) 1 (iv:E->H)
      (\x:(num->K)->num->K. x)
      (RESTRICTION (group_tuples (G:H group) 1)
        (\t. (d:H->(num->K)->num->K)(t 0))) =
    RESTRICTION (group_tuples G' 1)
      (\t. RESTRICTION (group_carrier G') (\g. d(iv g)) (t 0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_compatible_cochain_map; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `t:num->E` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(iv:E->H) o (t:num->E) IN group_tuples G 1 /\
                  (t:num->E) 0 IN group_carrier G'`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_TUPLES_COMPOSE THEN EXISTS_TAC `G':E group` THEN
        ASM_REWRITE_TAC[];
        UNDISCH_TAC `(t:num->E) IN group_tuples G' 1` THEN
        REWRITE_TAC[IN_GROUP_TUPLES] THEN DISCH_THEN MATCH_MP_TAC THEN
        ARITH_TAC];
      ASM_REWRITE_TAC[RESTRICTION; o_THM]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
    is_comb(concl th) && is_comb(rator(concl th)) &&
    (try fst(dest_const(rator(rator(concl th)))) = "SUBSET"
     with Failure _ -> false) &&
    is_var(rand(concl th)) && fst(dest_var(rand(concl th))) = "Lt'")) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC `RESTRICTION (group_carrier (G':E group))
                (\g. (d:H->(num->K)->num->K)((iv:E->H) g))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `g:E` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]]);;

let FLAT_TANGENT_BOUND_OF_PADIC = prove
 (`!(qb:A ring) p v m (k:K ring) rb (l:L ring) (pl:L->K) (c:C ring) h e.
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime p /\ algebraic_extension(padic_number_field p,c) h /\
        algebraically_closed_field c /\ ring_monomorphism(qb,c) e /\
        {x | x IN ring_carrier qb /\
             integral_element (padic_integer_ring p,c)
              (h o padic_integer_inclusion p) (e x)} = v /\
        maximal_ideal (subring_generated qb v) m /\
        field k /\ FINITE(ring_carrier k) /\ ~(ring_char k divides 2) /\
        discrete_group_module k
          (decomposition_group(subfield_generated qb {},qb) I
             (m INTER ring_carrier(ring_of_integers qb)))
          (subtopology (krull_topology(subfield_generated qb {},qb) I)
             (group_carrier
               (decomposition_group(subfield_generated qb {},qb) I
                  (m INTER ring_carrier(ring_of_integers qb)))))
          (free_module k {i:num | i < 2}) rb /\
        residue_map (l,k) pl /\
        flat_galois_module
          (subring_generated qb
            (v INTER
             fixed_field qb
              (group_carrier
                (decomposition_group(subfield_generated qb {},qb) I
                   (m INTER ring_carrier(ring_of_integers qb))))),qb) I
          (FST(free_module k {i | i < 2})) rb /\
        (?Lt. submodule k
                (group_continuous_cohomology
                  (galois_group(padic_number_field p,c) h)
                  (krull_topology(padic_number_field p,c) h)
                  (trace_zero_module k (free_module k {i | i < 2}))
                  (hom_module_action (galois_group(padic_number_field p,c) h)
                     (free_module k {i | i < 2})
                     (\g. rb(local_galois_to_global (qb,c) e g))
                     (\g. rb(local_galois_to_global (qb,c) e g))) 1) Lt /\
              module_dimension k
                (subgroup_generated
                  (FST(group_continuous_cohomology
                    (galois_group(padic_number_field p,c) h)
                    (krull_topology(padic_number_field p,c) h)
                    (trace_zero_module k (free_module k {i | i < 2}))
                    (hom_module_action (galois_group(padic_number_field p,c) h)
                       (free_module k {i | i < 2})
                       (\g. rb(local_galois_to_global (qb,c) e g))
                       (\g. rb(local_galois_to_global (qb,c) e g))) 1)) Lt,
                 SND(group_continuous_cohomology
                   (galois_group(padic_number_field p,c) h)
                   (krull_topology(padic_number_field p,c) h)
                   (trace_zero_module k (free_module k {i | i < 2}))
                   (hom_module_action (galois_group(padic_number_field p,c) h)
                      (free_module k {i | i < 2})
                      (\g. rb(local_galois_to_global (qb,c) e g))
                      (\g. rb(local_galois_to_global (qb,c) e g))) 1)) <=
              module_dimension k
                (group_continuous_cohomology
                  (galois_group(padic_number_field p,c) h)
                  (krull_topology(padic_number_field p,c) h)
                  (trace_zero_module k (free_module k {i | i < 2}))
                  (hom_module_action (galois_group(padic_number_field p,c) h)
                     (free_module k {i | i < 2})
                     (\g. rb(local_galois_to_global (qb,c) e g))
                     (\g. rb(local_galois_to_global (qb,c) e g))) 0) + 1 /\
              {right_coset
                (subgroup_generated
                  (FST(group_cochains (galois_group(padic_number_field p,c) h)
                    (trace_zero_module k (free_module k {i | i < 2})) 1))
                  (group_continuous_cocycles
                    (galois_group(padic_number_field p,c) h)
                    (krull_topology(padic_number_field p,c) h)
                    (trace_zero_module k (free_module k {i | i < 2}))
                    (hom_module_action (galois_group(padic_number_field p,c) h)
                       (free_module k {i | i < 2})
                       (\g. rb(local_galois_to_global (qb,c) e g))
                       (\g. rb(local_galois_to_global (qb,c) e g))) 1))
                (group_continuous_coboundaries
                  (galois_group(padic_number_field p,c) h)
                  (krull_topology(padic_number_field p,c) h)
                  (trace_zero_module k (free_module k {i | i < 2}))
                  (hom_module_action (galois_group(padic_number_field p,c) h)
                     (free_module k {i | i < 2})
                     (\g. rb(local_galois_to_global (qb,c) e g))
                     (\g. rb(local_galois_to_global (qb,c) e g))) 1)
                (RESTRICTION
                  (group_tuples (galois_group(padic_number_field p,c) h) 1)
                  (\t. z(t 0))) | z |
               z IN {d | d IN condition_cocycles
                               (galois_group(padic_number_field p,c) h) 2 k
                               (\g. rb(local_galois_to_global (qb,c) e g)) pl
                               (\(x:(K#K)ring#(L->K#K)#(K#K->K))
                                 (rho:(C->C)->(num->K#K)->num->K#K).
                                  flat_condition (padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p) 2 x rho /\
                                  kernel_condition
                                    (galois_group(padic_number_field p,c) h) 2
                                    {w | w subgroup_of
                                         galois_group
                                           (padic_number_field p,c) h /\
                                         open_in
                                          (krull_topology
                                            (padic_number_field p,c) h) w}
                                    x rho) /\
                         !g. g IN group_carrier
                                   (galois_group(padic_number_field p,c) h)
                             ==> module_trace k (free_module k {i | i < 2})
                                   (d g) = ring_0 k}}
              SUBSET Lt)
        ==> flat_tangent_bound qb (v,m) k rb pl`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring) /\ field(c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `qb:A ring`; `e:A->C`] PADIC_EMBEDDING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (MP_TAC o SPEC `m:A->bool`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_FIELD_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_FIELD_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_DECOMPOSITION_FIELD_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `D = decomposition_group(subfield_generated qb {},qb) I
          (m INTER ring_carrier(ring_of_integers (qb:A ring)))` THEN
  SUBGOAL_THEN
   `group_carrier (D:(A->A)group) SUBSET
    group_carrier(galois_group(subfield_generated qb {},qb) (I:A->A))`
  ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[DECOMPOSITION_GROUP] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `krull_topology(subring_generated qb
      (v INTER fixed_field (qb:A ring) (group_carrier (D:(A->A)group))),qb) I =
    subtopology (krull_topology(subfield_generated qb {},qb) I)
      (group_carrier D)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[krull_topology] THEN
    REWRITE_TAC[pointwise_topology; SUBTOPOLOGY_SUBTOPOLOGY] THEN
    AP_TERM_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[flat_tangent_bound] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(INST_TYPE [`:C->C`,`:E`] LOCAL_TRACE_ZERO_BOUND_TRANSPORT) THEN
  MAP_EVERY EXISTS_TAC
   [`galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
    `krull_topology(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
    `local_galois_to_global (qb:A ring,c:C ring) e`;
    `\(x:(K#K)ring#(L->K#K)#(K#K->K))
      (rho:(C->C)->(num->K#K)->num->K#K).
       flat_condition (padic_integer_ring p,c:C ring)
         ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
          padic_integer_inclusion p) 2 x rho /\
       kernel_condition (galois_group(padic_number_field p,c) h) 2
         {w | w subgroup_of galois_group(padic_number_field p,c) h /\
              open_in (krull_topology(padic_number_field p,c) h) w}
         x rho`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `qb:A ring`; `e:A->C`; `m:A->bool`]
    LOCAL_GALOIS_TO_GLOBAL_DECOMPOSITION_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `profinite_group (galois_group(padic_number_field p,c:C ring)
                      (h:((num->int->bool)#(num->int->bool)->bool)->C))
      (krull_topology(padic_number_field p,c) h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROFINITE_GALOIS_GROUP THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [HOMEOMORPHIC_MAP_MAPS] o
      check (fun th -> can (term_match []
        `homeomorphic_map (a,b) (f:X->Y)`) (concl th))) THEN
    DISCH_THEN(X_CHOOSE_TAC `q:(A->A)->C->C`) THEN
    MATCH_MP_TAC(INST_TYPE [`:C->C`,`:B`]
      PROFINITE_GROUP_HOMEOMORPHIC_ISOMORPHISM) THEN
    MAP_EVERY EXISTS_TAC
     [`galois_group(padic_number_field p,c:C ring)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
      `krull_topology(padic_number_field p,c:C ring)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
      `q:(A->A)->C->C`] THEN
    ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; krull_topology;
                    TOPSPACE_POINTWISE_TOPOLOGY] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_ISOMORPHISM_INVERSE THEN
      EXISTS_TAC `local_galois_to_global (qb,c) (e:A->C)` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [homeomorphic_maps] o check (fun th ->
          can (term_match [] `homeomorphic_maps (a,b) (f:X->Y,g)`)
              (concl th))) THEN
      REWRITE_TAC[krull_topology; TOPSPACE_POINTWISE_TOPOLOGY];
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [HOMEOMORPHIC_MAPS_MAP] o
        check (fun th -> can (term_match []
          `homeomorphic_maps (a,b) (f:X->Y,g)`) (concl th))) THEN
      REWRITE_TAC[krull_topology] THEN SIMP_TAC[]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated qb
      (v INTER fixed_field (qb:A ring) (group_carrier (D:(A->A)group)))`;
    `qb:A ring`; `I:A->A`; `2`; `k:K ring`; `rb:(A->A)->(num->K)->num->K`;
    `l:L ring`; `pl:L->K`] FLAT_CONDITION_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    EXISTS_TAC `Lt:(((num->C->C)->(num->K)->num->K)->bool)->bool` THEN
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `group_homomorphism(galois_group(padic_number_field p,c:C ring)
       (h:((num->int->bool)#(num->int->bool)->bool)->C),D:(A->A)group)
      (local_galois_to_global (qb,c) e)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[group_isomorphism; group_isomorphisms]; ALL_TAC] THEN
  X_GEN_TAC `d:(A->A)->(num->K)->num->K` THEN
  REWRITE_TAC[condition_cocycles; IN_ELIM_THM] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`galois_group(padic_number_field p,c:C ring)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
      `hom_module k (free_module (k:K ring) {i:num | i < 2},
                     free_module k {i | i < 2})`;
      `hom_module_action (galois_group(padic_number_field p,c:C ring)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))
         (free_module (k:K ring) {i:num | i < 2})
         (\g. (rb:(A->A)->(num->K)->num->K)
                (local_galois_to_global (qb,c) e g))
         (\g. rb(local_galois_to_global (qb,c) e g))`;
      `\g. hom_module_action (D:(A->A)group)
             (free_module (k:K ring) {i:num | i < 2})
             (rb:(A->A)->(num->K)->num->K) rb
             (local_galois_to_global (qb,c:C ring) e g)`]
      CROSSED_HOMOMORPHISMS_ACTION_EQ) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC HOM_MODULE_ACTION_PULLBACK THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`D:(A->A)group`;
      `galois_group(padic_number_field p,c:C ring)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
      `hom_module k (free_module (k:K ring) {i:num | i < 2},
                     free_module k {i | i < 2})`;
      `hom_module_action (D:(A->A)group)
         (free_module (k:K ring) {i:num | i < 2})
         (rb:(A->A)->(num->K)->num->K) rb`;
      `local_galois_to_global (qb:A ring,c:C ring) e`;
      `d:(A->A)->(num->K)->num->K`] CROSSED_HOMOMORPHISMS_PULLBACK) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(padic_integer_ring p,c:C ring)
     ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
      padic_integer_inclusion p) =
    galois_group(padic_number_field p,c) h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_FIELD_OF_FRACTIONS THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD; ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  REWRITE_TAC[flat_condition; kernel_condition] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[flat_condition; kernel_condition]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:num->K#K`,`:V`]
      FLAT_GALOIS_MODULE_ISOMORPHIC) THEN
    MAP_EVERY EXISTS_TAC
     [`FST(free_module (dual_numbers_ring (k:K ring)) {i:num | i < 2})`;
      `\t. tangent_lift 2 (k:K ring) (rb:(A->A)->(num->K)->num->K)
             (d:(A->A)->(num->K)->num->K)
             (local_galois_to_global (qb:A ring,c:C ring) e t)`;
      `\x:num->K#K. x`] THEN
    REWRITE_TAC[GROUP_ISOMORPHISM_ID] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                     `h:((num->int->bool)#(num->int->bool)->bool)->C`]
        PADIC_INTEGER_RING_EMBEDDED) THEN
      ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                   RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      MATCH_MP_TAC FLAT_GALOIS_MODULE_PADIC_OF_DECOMPOSITION THEN
      MAP_EVERY EXISTS_TAC [`m:A->bool`] THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`g:C->C`; `x:num->K#K`] THEN
      STRIP_TAC THEN MP_TAC(ISPECL
       [`2`; `k:K ring`; `rb:(A->A)->(num->K)->num->K`;
        `d:(A->A)->(num->K)->num->K`;
        `galois_group(padic_number_field p,c:C ring)
           (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
        `local_galois_to_global (qb:A ring,c:C ring) e`; `g:C->C`]
       TANGENT_LIFT_PULLBACK) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `lift_kernel (galois_group(padic_number_field p,c:C ring)
                  (h:((num->int->bool)#(num->int->bool)->bool)->C)) 2
      (dual_numbers_ring (k:K ring))
      (tangent_lift 2 k
        (\g. (rb:(A->A)->(num->K)->num->K)(local_galois_to_global (qb,c) e g))
        (RESTRICTION (group_carrier (galois_group(padic_number_field p,c) h))
           (\g. (d:(A->A)->(num->K)->num->K)
                  (local_galois_to_global (qb,c) e g)))) =
    {t | t IN group_carrier (galois_group(padic_number_field p,c) h) /\
         local_galois_to_global (qb,c) e t IN
         lift_kernel (D:(A->A)group) 2 (dual_numbers_ring k)
           (tangent_lift 2 k rb d)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[lift_kernel; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `t:C->C` THEN
    ASM_CASES_TAC
     `(t:C->C) IN group_carrier (galois_group(padic_number_field p,c)
                     (h:((num->int->bool)#(num->int->bool)->bool)->C))` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `local_galois_to_global (qb,c) e (t:C->C) IN
                  group_carrier (D:(A->A)group)`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`2`; `k:K ring`; `rb:(A->A)->(num->K)->num->K`;
      `d:(A->A)->(num->K)->num->K`;
      `galois_group(padic_number_field p,c:C ring)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
      `local_galois_to_global (qb:A ring,c:C ring) e`; `t:C->C`]
     TANGENT_LIFT_PULLBACK) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t && fst(dest_const t) = "lift_kernel"))
        (concl th))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `D:(A->A)group` THEN REWRITE_TAC[ETA_AX] THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `{t | t IN group_carrier (galois_group(padic_number_field p,c:C ring)
                 (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
           local_galois_to_global (qb,c) e t IN
           lift_kernel (D:(A->A)group) 2 (dual_numbers_ring (k:K ring))
             (tangent_lift 2 k (rb:(A->A)->(num->K)->num->K)
               (d:(A->A)->(num->K)->num->K))} =
      {t | t IN topspace(krull_topology(padic_number_field p,c) h) /\
           local_galois_to_global (qb,c) e t IN
           lift_kernel D 2 (dual_numbers_ring k) (tangent_lift 2 k rb d)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[krull_topology; TOPSPACE_POINTWISE_TOPOLOGY]; ALL_TAC] THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC
     `subtopology (krull_topology(subfield_generated qb {},qb) I)
        (group_carrier (D:(A->A)group))` THEN
    REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP]]);;
