(* ========================================================================= *)
(* Lifting crossed homomorphisms of SL2(Z) and of its subgroups along a      *)
(* surjective module map: coinduction from h <= G keeps a surjective module  *)
(* map surjective, and when -I lies in h and acts trivially and no conjugate *)
(* of S, ST or (ST)^2 lies in h, a crossed homomorphism with value 0 at -I   *)
(* lifts.                                                                    *)
(* ========================================================================= *)

needs "FLT/sl2crossedlift.ml";;

(* ------------------------------------------------------------------------- *)
(* Coinduction from h <= G takes a surjective h-module map M2 -> M3 to a     *)
(* surjective G-module map between the coinduced modules.                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_COINDUCED_MAP_SURJECTIVE = prove
 (`!r G h (M2:C group#(A->C->C)) (act2:K->C->C) (M3:D group#(A->D->D))
     (act3:K->D->D) v.
        h subgroup_of G /\
        group_module r (subgroup_generated G h) M2 act2 /\
        group_module r (subgroup_generated G h) M3 act3 /\
        group_module_homomorphism r (subgroup_generated G h) (M2,M3)
          (act2,act3) v /\
        IMAGE v (group_carrier(FST M2)) = group_carrier(FST M3)
        ==> group_module_homomorphism r G
             (group_coinduced G h M2 act2,group_coinduced G h M3 act3)
             (group_coinduced_action G,group_coinduced_action G)
             (\f. RESTRICTION (group_carrier G) (\x. v(f x))) /\
            IMAGE (\f. RESTRICTION (group_carrier G) (\x. v(f x)))
                  (group_carrier(FST(group_coinduced G h M2 act2))) =
            group_carrier(FST(group_coinduced G h M3 act3))`,
  let mentions s tm =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s)) tm in
  let head s tm =
    try fst(dest_const(fst(strip_comb tm))) = s with Failure _ -> false in
  let homco = prove
   (`!r G h (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C)) act' u.
          h subgroup_of G /\
          group_module r (subgroup_generated G h) M act /\
          group_module r (subgroup_generated G h) N act' /\
          group_module_homomorphism r (subgroup_generated G h) (M,N) (act,act')
              u
          ==> group_module_homomorphism r G
               (group_coinduced G h M act,group_coinduced G h N act')
               (group_coinduced_action G,group_coinduced_action G)
               (\f. RESTRICTION (group_carrier G) (\x. u(f x)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `h:K->bool`] GROUP_COINDUCED) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                   `act':K->C->C`; `h:K->bool`] GROUP_COINDUCED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC
     `group_module_homomorphism r (subgroup_generated G h)
        (M:B group#(A->B->B),N:C group#(A->C->C)) (act:K->B->B,act':K->C->C)
        (u:B->C)` THEN
    REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
                GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                    group_coinduced_action] THEN
    SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION; GROUP_MUL; GROUP_ID;
                 GROUP_INV] THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[GROUP_MUL; SUBGROUP_OF_IMP_SUBSET; SUBSET]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `h:K->bool`;
                 `M2:C group#(A->C->C)`; `act2:K->C->C`;
                 `M3:D group#(A->D->D)`; `act3:K->D->D`; `v:C->D`] homco) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_module_homomorphism]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                 `act2:K->C->C`; `h:K->bool`] GROUP_COINDUCED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M3:D group#(A->D->D)`;
                 `act3:K->D->D`; `h:K->bool`] GROUP_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> head "module_homomorphism" (concl th) &&
        can (find_term ((=) `v:C->D`)) (concl th) &&
        mentions "group_coinduced" (concl th))) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `f3:K->D` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT; EXTENSIONAL] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o check (fun th ->
    head "subgroup_of" (concl th) && lhand(concl th) = `h:K->bool`)) THEN
  SUBGOAL_THEN
   `!x:K. x IN group_carrier G
          ==> (@t. t IN right_coset G h x) IN group_carrier G /\
              group_mul G x (group_inv G (@t. t IN right_coset G h x)) IN h`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(@t:K. t IN right_coset G h x) IN right_coset G h x`
    ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:K` THEN
      ASM_SIMP_TAC[IN_RIGHT_COSET_SELF];
      ALL_TAC] THEN
    SUBGOAL_THEN `(@t:K. t IN right_coset G h x) IN group_carrier G`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(@t:K. t IN right_coset G h x) IN right_coset G h x` THEN
      REWRITE_TAC[RIGHT_COSET_AS_IMAGE; IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `y0:K` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        is_binary "SUBSET" (concl th) && lhand(concl th) = `h:K->bool`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(@t:K. t IN right_coset G h x) IN right_coset G h x` THEN
    ASM_SIMP_TAC[IN_RIGHT_COSET] THEN
    DISCH_THEN(MP_TAC o MATCH_MP IN_SUBGROUP_INV o
      CONJ (ASSUME `(h:K->bool) subgroup_of G`)) THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y x:K. y IN h /\ x IN group_carrier G
            ==> right_coset G h (group_mul G y x) = right_coset G h x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        is_binary "SUBSET" (concl th) && lhand(concl th) = `h:K->bool`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL; group_div; GSYM GROUP_MUL_ASSOC;
                 GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:K. t IN group_carrier G
          ==> (@m. m IN group_carrier(FST(M2:C group#(A->C->C))) /\
                   (v:C->D) m = (f3:K->D) t) IN group_carrier(FST M2) /\
              v(@m. m IN group_carrier(FST M2) /\ v m = f3 t) = f3 t`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
    UNDISCH_TAC
     `IMAGE (v:C->D) (group_carrier(FST(M2:C group#(A->C->C)))) =
      group_carrier(FST(M3:D group#(A->D->D)))` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `(f3:K->D) t`) THEN ASM_SIMP_TAC[] THEN
    MESON_TAC[];
    ALL_TAC] THEN
    UNDISCH_TAC `group_module_homomorphism r (subgroup_generated G h)
      (M2:C group#(A->C->C),M3:D group#(A->D->D)) (act2:K->C->C,act3:K->D->D)
      (v:C->D)` THEN
  REWRITE_TAC[group_module_homomorphism] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (h:K->bool)`;
                 `M2:C group#(A->C->C)`; `act2:K->C->C`]
                   GROUP_MODULE_ACTION) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONJUNCT2
               SUBGROUP_GENERATED] THEN
  STRIP_TAC THEN
  EXISTS_TAC
   `RESTRICTION (group_carrier G)
     (\x:K. (act2:K->C->C)
             (group_mul G x (group_inv G (@t. t IN right_coset G h x)))
             (@m. m IN group_carrier(FST(M2:C group#(A->C->C))) /\
                  (v:C->D) m = (f3:K->D) (@t. t IN right_coset G h x)))` THEN
  REWRITE_TAC[RESTRICTION] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `z:K` THEN
  ASM_CASES_TAC `(z:K) IN group_carrier G` THEN ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(z:K) IN group_carrier G`) o check (fun th ->
    is_forall(concl th) &&
    (let _,bd = dest_forall(concl th) in
     is_imp bd && is_conj(rand bd) &&
     mentions "group_inv" (rand bd) &&
     mentions "right_coset" (rand bd)))) THEN
  ABBREV_TAC `t = @t:K. t IN right_coset G h z` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(t:K) IN group_carrier G`) o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `v:C->D`)) (concl th) &&
    mentions "@" (concl th))) THEN
  TRANS_TAC EQ_TRANS
   `(act3:K->D->D) (group_mul G z (group_inv G t)) ((f3:K->D) t)` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `z:K = group_mul G (group_mul G z (group_inv G t)) t`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        let c = concl th in is_forall c &&
        length(fst(strip_forall c)) = 2 &&
        can (find_term ((=) `f3:K->D`)) c)) THEN
      ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[]];
      SIMP_TAC[];
      X_GEN_TAC `z:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(z:K) IN group_carrier G`) o check (fun th ->
    is_forall(concl th) &&
    (let _,bd = dest_forall(concl th) in
     is_imp bd && is_conj(rand bd) &&
     mentions "group_inv" (rand bd) &&
     mentions "right_coset" (rand bd)))) THEN
  ABBREV_TAC `t = @t:K. t IN right_coset G h z` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(t:K) IN group_carrier G`) o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `v:C->D`)) (concl th) &&
    mentions "@" (concl th))) THEN
  ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`y:K`; `z:K`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:K) IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      is_binary "SUBSET" (concl th) && lhand(concl th) = `h:K->bool`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G y z IN group_carrier (G:K group)` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
    (CONJ (ASSUME `(y:K) IN h`) (ASSUME `(z:K) IN group_carrier G`))]) o
    check (fun th -> is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 2 &&
      (let bd = snd(strip_forall(concl th)) in
       is_imp bd && is_eq(rand bd) &&
       head "right_coset" (lhs(rand bd))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(z:K) IN group_carrier G`) o check (fun th ->
    is_forall(concl th) &&
    (let _,bd = dest_forall(concl th) in
     is_imp bd && is_conj(rand bd) &&
     mentions "group_inv" (rand bd) &&
     mentions "right_coset" (rand bd)))) THEN
  ABBREV_TAC `t = @t:K. t IN right_coset G h z` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(t:K) IN group_carrier G`) o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `v:C->D`)) (concl th) &&
    mentions "@" (concl th))) THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV]]);;

(* ------------------------------------------------------------------------- *)
(* SL2(Z), with -I in h acting trivially on M2 and M3 and no conjugate of    *)
(* S, ST or (ST)^2 in h: a crossed homomorphism into the module coinduced    *)
(* from M3 with value 0 at -I lifts along a surjective module map            *)
(* v : M2 -> M3 to one into the module coinduced from M2, again 0 at -I.     *)
(* ------------------------------------------------------------------------- *)

let SL2_INTEGER_COINDUCED_CROSSED_HOMOMORPHISM_LIFT = prove
 (`!r h (M2:B group#(A->B->B)) (act2:int^2^2->B->B)
     (M3:C group#(A->C->C)) (act3:int^2^2->C->C) v c.
     h subgroup_of special_linear_group integer_ring /\
     group_module r (subgroup_generated (special_linear_group integer_ring) h)
       M2 act2 /\
     group_module r (subgroup_generated (special_linear_group integer_ring) h)
       M3 act3 /\
     group_module_homomorphism r
       (subgroup_generated (special_linear_group integer_ring) h) (M2,M3)
       (act2,act3) v /\
     IMAGE v (group_carrier(FST M2)) = group_carrier(FST M3) /\
     (ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2) IN h /\
     (!x. x IN group_carrier(FST M2)
          ==> act2 (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) x = x) /\
     (!x. x IN group_carrier(FST M3)
          ==> act3 (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) x = x) /\
     (!x. x IN group_carrier(special_linear_group integer_ring)
          ==> ~(group_mul (special_linear_group integer_ring)
                 (group_mul (special_linear_group integer_ring) x sl2_s)
                 (group_inv (special_linear_group integer_ring) x) IN h)) /\
     (!x. x IN group_carrier(special_linear_group integer_ring)
          ==> ~(group_mul (special_linear_group integer_ring)
                 (group_mul (special_linear_group integer_ring) x
                   (group_mul (special_linear_group integer_ring)
                     sl2_s sl2_t))
                 (group_inv (special_linear_group integer_ring) x) IN h)) /\
     (!x. x IN group_carrier(special_linear_group integer_ring)
          ==> ~(group_mul (special_linear_group integer_ring)
                 (group_mul (special_linear_group integer_ring) x
                   (group_mul (special_linear_group integer_ring)
                     (group_mul (special_linear_group integer_ring)
                       sl2_s sl2_t)
                     (group_mul (special_linear_group integer_ring)
                       sl2_s sl2_t)))
                 (group_inv (special_linear_group integer_ring) x) IN h)) /\
     c IN crossed_homomorphisms (special_linear_group integer_ring)
            (group_coinduced (special_linear_group integer_ring) h M3 act3)
            (group_coinduced_action (special_linear_group integer_ring)) /\
     c (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) =
     group_id(FST(group_coinduced (special_linear_group integer_ring) h
                    M3 act3))
     ==> ?c'. c' IN crossed_homomorphisms (special_linear_group integer_ring)
                (group_coinduced (special_linear_group integer_ring) h
                   M2 act2)
                (group_coinduced_action (special_linear_group integer_ring)) /\
              c' (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) =
              group_id(FST(group_coinduced (special_linear_group integer_ring)
                             h M2 act2)) /\
              !g. g IN group_carrier(special_linear_group integer_ring)
                  ==> c g =
                      RESTRICTION (group_carrier
                                    (special_linear_group integer_ring))
                        (\x. v(c' g x))`,
  let pow3 = prove
   (`!G x:A. x IN group_carrier G
            ==> group_pow G x 3 = group_mul G x (group_mul G x x)`,
    SIMP_TAC[num_CONV `3`; group_pow; GROUP_POW_2]) in
  let negcen =
 let forall2 = prove
  (`!P. (!i. 1 <= i /\ i <= 2 ==> P i) <=> P 1 /\ P 2`,
   MESON_TAC[ARITH_RULE `1 <= i /\ i <= 2 <=> i = 1 \/ i = 2`]) in
 prove
 (`!a:int^2^2.
     a IN group_carrier (special_linear_group integer_ring)
     ==> group_mul (special_linear_group integer_ring)
           (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) a =
         group_mul (special_linear_group integer_ring)
           a (ring_mat2 (--(&1)) (&0) (&0) (--(&1)))`,
  SUBGOAL_THEN `(ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2) =
                ring_matrix_scalar integer_ring (--(&1))`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; forall2; ARITH;
             ring_mat2; ring_matrix_scalar; INTEGER_RING];
    ALL_TAC] THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV]) in
  let isc th = is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
  can (find_term ((=) `c:int^2^2->int^2^2->C`)) (concl th) in
  let gw1 = prove
 (`!H:K group a b.
     a IN group_carrier H /\ b IN group_carrier H
     ==> group_mul H (group_mul H a (group_inv H b))
                     (group_mul H b (group_inv H a)) = group_id H`,
  GROUP_TAC) in
  let gw2 = prove
 (`!H:K group a b c.
     a IN group_carrier H /\ b IN group_carrier H /\ c IN group_carrier H
     ==> group_mul H (group_mul H a (group_inv H b))
          (group_mul H (group_mul H b (group_inv H c))
                       (group_mul H c (group_inv H a))) = group_id H`,
  GROUP_TAC) in
  let c2 = `FST(group_coinduced (G:(int^2^2)group) (h:int^2^2->bool)
                (M2:B group#(A->B->B)) (act2:int^2^2->B->B))` in
  let ta =
      mk_comb(mk_comb(mk_comb(`group_mul:((int^2^2->B)group)->(int^2^2->B)->
          (int^2^2->B)->(int^2^2->B)`,
   c2), `x':int^2^2->B`),
       mk_comb(mk_comb(`group_inv:((int^2^2->B)group)->(int^2^2->B)->(int^2^2->
           B)`,
   c2), `group_coinduced_action (G:(int^2^2)group) sl2_s (x':int^2^2->B)`)) in
  let tb =
      mk_comb(mk_comb(mk_comb(`group_mul:((int^2^2->B)group)->(int^2^2->B)->
          (int^2^2->B)->(int^2^2->B)`,
   c2), `y':int^2^2->B`),
       mk_comb(mk_comb(`group_inv:((int^2^2->B)group)->(int^2^2->B)->(int^2^2->
           B)`,
   c2), `group_coinduced_action (G:(int^2^2)group) u (y':int^2^2->B)`)) in
  let nt = `(A0:int^2^2->B) IN group_carrier(FST(group_coinduced
      (G:(int^2^2)group)
      (h:int^2^2->bool) (M2:B group#(A->B->B)) (act2:int^2^2->B->B))) /\
    (B0:int^2^2->B) IN group_carrier(FST(group_coinduced G h M2 act2)) /\
    group_mul (FST(group_coinduced G h M2 act2)) A0
      (group_coinduced_action G sl2_s A0) =
    group_id(FST(group_coinduced G h M2 act2)) /\
    group_mul (FST(group_coinduced G h M2 act2)) B0
     (group_mul (FST(group_coinduced G h M2 act2))
       (group_coinduced_action G (u:int^2^2) B0)
       (group_coinduced_action G u (group_coinduced_action G u B0))) =
    group_id(FST(group_coinduced G h M2 act2))` in
  REPEAT GEN_TAC THEN
  ABBREV_TAC `G:(int^2^2)group = special_linear_group integer_ring` THEN
  ABBREV_TAC `z = (ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2)` THEN
  ABBREV_TAC `u = group_mul G sl2_s sl2_t` THEN STRIP_TAC THEN
  SUBGOAL_THEN `sl2_s IN group_carrier G /\ sl2_t IN group_carrier
      (G:(int^2^2)group)`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "G" THEN REWRITE_TAC[SL2_S_T]; ALL_TAC]
      THEN
  SUBGOAL_THEN `(u:int^2^2) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G sl2_s sl2_s = (z:int^2^2) /\
                group_mul G u (group_mul G u u) = z` STRIP_ASSUME_TAC THENL
   [MP_TAC SL2_S_ST_RELATIONS THEN ASM_SIMP_TAC[GROUP_POW_2; pow3];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:int^2^2) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_THEN `group_mul G sl2_s sl2_s = (z:int^2^2)` (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN group_carrier G
                    ==> group_mul G x z = group_mul G (z:int^2^2) x`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    UNDISCH_THEN `(ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2) = z`
     (SUBST1_TAC o SYM) THEN SIMP_TAC[negcen];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:(int^2^2)group`; `M2:B group#(A->B->B)`;
                 `act2:int^2^2->B->B`; `h:int^2^2->bool`]
                     GROUP_MODULE_COINDUCED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:(int^2^2)group`; `M3:C group#(A->C->C)`;
                 `act3:int^2^2->C->C`; `h:int^2^2->bool`]
                     GROUP_MODULE_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:(int^2^2)group`; `h:int^2^2->bool`;
                 `M2:B group#(A->B->B)`; `act2:int^2^2->B->B`;
                 `M3:C group#(A->C->C)`; `act3:int^2^2->C->C`; `v:B->C`]
    GROUP_COINDUCED_MAP_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(FST(group_coinduced G h (M2:B group#(A->B->B)) act2))
        ==> group_coinduced_action G (z:int^2^2) f = f`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:int^2^2->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:(int^2^2)group`; `M2:B group#(A->B->B)`;
                   `act2:int^2^2->B->B`; `h:int^2^2->bool`; `f:int^2^2->B`]
      GROUP_COINDUCED_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[group_coinduced_action; FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `x:int^2^2` THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[]; ASM_MESON_TAC[IN_EXTENSIONAL_UNDEFINED; IN]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE
    [crossed_homomorphisms; IN_ELIM_THM] o check (fun th ->
      can (find_term ((=) `c:int^2^2->int^2^2->C`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "crossed_homomorphisms")) (concl th))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:(int^2^2)group`;
    `group_coinduced (G:(int^2^2)group) (h:int^2^2->bool)
       (M3:C group#(A->C->C)) (act3:int^2^2->C->C)`;
    `group_coinduced_action (G:(int^2^2)group)
       :int^2^2->(int^2^2->C)->(int^2^2->C)`] GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul (FST(group_coinduced (G:(int^2^2)group) (h:int^2^2->bool)
                     (M3:C group#(A->C->C)) (act3:int^2^2->C->C)))
      (c sl2_s) (group_coinduced_action G sl2_s (c sl2_s)) =
    group_id(FST(group_coinduced G h M3 act3)) /\
    group_mul (FST(group_coinduced G h M3 act3)) (c u)
     (group_mul (FST(group_coinduced G h M3 act3))
       (group_coinduced_action G u (c u))
       (group_coinduced_action G u (group_coinduced_action G u (c u)))) =
    group_id(FST(group_coinduced G h M3 act3))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> MP_TAC(MP (SPECL [`sl2_s`; `sl2_s`] (check isc th))
        (CONJ (ASSUME `sl2_s IN group_carrier (G:(int^2^2)group)`)
              (ASSUME `sl2_s IN group_carrier (G:(int^2^2)group)`)))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      SUBGOAL_THEN `group_mul G u (u:int^2^2) IN group_carrier G` ASSUME_TAC
          THENL
       [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> MP_TAC(MP (SPECL [`u:int^2^2`; `group_mul G u
          (u:int^2^2)`]
        (check isc th)) (CONJ (ASSUME `(u:int^2^2) IN group_carrier G`)
          (ASSUME `group_mul G u (u:int^2^2) IN group_carrier G`)))) THEN
      FIRST_ASSUM(fun th -> MP_TAC(MP (SPECL [`u:int^2^2`; `u:int^2^2`] (check
          isc th))
        (CONJ (ASSUME `(u:int^2^2) IN group_carrier G`)
              (ASSUME `(u:int^2^2) IN group_carrier G`)))) THEN
      (DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(c:int^2^2->int^2^2->C) u IN group_carrier (FST (group_coinduced
      (G:(int^2^2)group) (h:int^2^2->bool) (M3:C group#(A->C->C))
          (act3:int^2^2->C->C))) /\
    group_coinduced_action G u (c u) IN group_carrier (FST (group_coinduced G h
        M3 act3))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_coinduced_action (G:(int^2^2)group) u
    (group_mul (FST (group_coinduced G h M3 act3)) (c u) (group_coinduced_action
        G u (c u))) =
    group_mul (FST (group_coinduced G (h:int^2^2->bool) (M3:C group#(A->C->C))
        (act3:int^2^2->C->C)))
     (group_coinduced_action G u ((c:int^2^2->int^2^2->C) u))
     (group_coinduced_action G u (group_coinduced_action G u (c u)))` SUBST1_TAC
         THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ASSUME `group_mul G u (group_mul G u u) = (z:int^2^2)`] THEN
  FIRST_ASSUM ACCEPT_TAC)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:(int^2^2)group`; `h:int^2^2->bool`;
    `M3:C group#(A->C->C)`; `act3:int^2^2->C->C`; `sl2_s`;
    `(c:int^2^2->int^2^2->C) sl2_s`]
    (CONJUNCT1 GROUP_COINDUCED_NORM_KERNEL_LIFT)) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x:int^2^2->C` STRIP_ASSUME_TAC)
      THEN
  MP_TAC(ISPECL [`r:A ring`; `G:(int^2^2)group`; `h:int^2^2->bool`;
    `M3:C group#(A->C->C)`; `act3:int^2^2->C->C`; `u:int^2^2`;
    `(c:int^2^2->int^2^2->C) u`]
    (CONJUNCT2 GROUP_COINDUCED_NORM_KERNEL_LIFT)) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `y:int^2^2->C` STRIP_ASSUME_TAC)
      THEN
  FIRST_ASSUM(MP_TAC o check (fun th -> let t = concl th in
      is_eq t && (try is_abs(rand(rator(lhs t))) with Failure _ -> false))) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `y:int^2^2->C` th) THEN
                       MP_TAC(SPEC `x:int^2^2->C` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x':int^2^2->B`
    (CONJUNCTS_THEN2 (ASSUME_TAC o BETA_RULE) ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `y':int^2^2->B`
    (CONJUNCTS_THEN2 (ASSUME_TAC o BETA_RULE) ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:(int^2^2)group`;
    `group_coinduced (G:(int^2^2)group) (h:int^2^2->bool)
       (M2:B group#(A->B->B)) (act2:int^2^2->B->B)`;
    `group_coinduced_action (G:(int^2^2)group)
       :int^2^2->(int^2^2->B)->(int^2^2->B)`] GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_coinduced_action (G:(int^2^2)group) sl2_s
      (group_coinduced_action G sl2_s (x':int^2^2->B)) = x'` ASSUME_TAC THENL
  [FIRST_ASSUM(MP_TAC o SPECL [`sl2_s`; `sl2_s`; `x':int^2^2->B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ASSUME `group_mul G sl2_s sl2_s = (z:int^2^2)`] THEN
  ASM_SIMP_TAC[];
  ALL_TAC] THEN
  SUBGOAL_THEN `group_coinduced_action (G:(int^2^2)group) u
     (group_coinduced_action G u (group_coinduced_action G u (y':int^2^2->B))) =
         y'`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`u:int^2^2`; `u:int^2^2`; `y':int^2^2->B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`u:int^2^2`; `group_mul G u (u:int^2^2)`;
                                `y':int^2^2->B`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ASSUME `group_mul G u (group_mul G u u) = (z:int^2^2)`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (vsubst [ta,`A0:int^2^2->B`; tb,`B0:int^2^2->B`] nt)
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_coinduced_action (G:(int^2^2)group) sl2_s (x':int^2^2->B) IN
        group_carrier(FST(group_coinduced G (h:int^2^2->bool)
          (M2:B group#(A->B->B)) (act2:int^2^2->B->B))) /\
      group_coinduced_action G u (y':int^2^2->B) IN
        group_carrier(FST(group_coinduced G h M2 act2)) /\
      group_coinduced_action G u (group_coinduced_action G u (y':int^2^2->B)) IN
        group_carrier(FST(group_coinduced G h M2 act2))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN CONJ_TAC THENL
     [MATCH_MP_TAC gw1 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC gw2 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `group_coinduced (G:(int^2^2)group)
      (h:int^2^2->bool)
       (M2:B group#(A->B->B)) (act2:int^2^2->B->B)`;
    `group_coinduced_action (G:(int^2^2)group)
       :int^2^2->(int^2^2->B)->(int^2^2->B)`; ta; tb]
    SL2_INTEGER_CROSSED_HOMOMORPHISM_EXISTS_S_ST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':int^2^2->int^2^2->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c':int^2^2->int^2^2->B` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[crossed_homomorphisms;
      IN_ELIM_THM] o
    check (fun th -> can (find_term ((=) `c':int^2^2->int^2^2->B`)) (concl th)
        &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "crossed_homomorphisms")) (concl th))) THEN
  CONJ_TAC THENL
   [SUBST1_TAC(SYM(ASSUME `group_mul G sl2_s sl2_s = (z:int^2^2)`)) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`sl2_s`; `sl2_s`] o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      can (find_term ((=) `c':int^2^2->int^2^2->B`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o BETA_RULE o
      REWRITE_RULE[group_module_homomorphism] o
    check (fun th -> let t = concl th in
      (try fst(dest_const(fst(strip_comb t))) = "group_module_homomorphism" &&
           is_abs(rand t) with Failure _ -> false))) THEN
  MP_TAC(ISPECL [`r:A ring`;
    `FST(group_coinduced (G:(int^2^2)group) (h:int^2^2->bool)
           (M2:B group#(A->B->B)) (act2:int^2^2->B->B))`;
    `SND(group_coinduced (G:(int^2^2)group) (h:int^2^2->bool)
           (M2:B group#(A->B->B)) (act2:int^2^2->B->B))`;
    `FST(group_coinduced (G:(int^2^2)group) (h:int^2^2->bool)
           (M3:C group#(A->C->C)) (act3:int^2^2->C->C))`;
    `SND(group_coinduced (G:(int^2^2)group) (h:int^2^2->bool)
           (M3:C group#(A->C->C)) (act3:int^2^2->C->C))`;
    `\f:int^2^2->B. RESTRICTION (group_carrier (G:(int^2^2)group))
                      (\x. (v:B->C) (f x))`]
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  BETA_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier G)
      (\g. RESTRICTION (group_carrier G) (\x. (v:B->C) (c' g x))) IN
    crossed_homomorphisms (G:(int^2^2)group)
      (group_coinduced G (h:int^2^2->bool) (M3:C group#(A->C->C))
         (act3:int^2^2->C->C))
      (group_coinduced_action G)`
  ASSUME_TAC THENL
   [REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL]
       THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION; GROUP_MUL]
        THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN REWRITE_TAC[ETA_AX] THEN
      ASM_SIMP_TAC[] THEN NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated G {sl2_s, u}) =
                group_carrier (G:(int^2^2)group)` ASSUME_TAC THENL
   [MP_TAC SL2_INTEGER_GENERATED_S_ST THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:(int^2^2)group`;
    `group_coinduced (G:(int^2^2)group) (h:int^2^2->bool)
       (M3:C group#(A->C->C)) (act3:int^2^2->C->C)`;
    `group_coinduced_action (G:(int^2^2)group)
       :int^2^2->(int^2^2->C)->(int^2^2->C)`;
    `{sl2_s, u:int^2^2}`; `c:int^2^2->int^2^2->C`;
    `RESTRICTION (group_carrier (G:(int^2^2)group))
      (\g. RESTRICTION (group_carrier G)
             (\x. (v:B->C) ((c':int^2^2->int^2^2->B) g x)))`]
    CROSSED_HOMOMORPHISMS_EQ_GENERATED) THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION; GROUP_INV]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN SIMP_TAC[RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* The same lift for crossed homomorphisms of h itself: one into M3 with     *)
(* value 0 at -I is v composed with one into M2 with value 0 at -I           *)
(* (Shapiro in degree 1 and the lift above).                                 *)
(* ------------------------------------------------------------------------- *)

let SL2_INTEGER_SUBGROUP_CROSSED_HOMOMORPHISM_LIFT = prove
 (`!r h (M2:B group#(A->B->B)) (act2:int^2^2->B->B)
     (M3:C group#(A->C->C)) (act3:int^2^2->C->C) v f.
     h subgroup_of special_linear_group integer_ring /\
     group_module r (subgroup_generated (special_linear_group integer_ring) h)
       M2 act2 /\
     group_module r (subgroup_generated (special_linear_group integer_ring) h)
       M3 act3 /\
     group_module_homomorphism r
       (subgroup_generated (special_linear_group integer_ring) h) (M2,M3)
       (act2,act3) v /\
     IMAGE v (group_carrier(FST M2)) = group_carrier(FST M3) /\
     (ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2) IN h /\
     (!x. x IN group_carrier(FST M2)
          ==> act2 (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) x = x) /\
     (!x. x IN group_carrier(FST M3)
          ==> act3 (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) x = x) /\
     (!x. x IN group_carrier(special_linear_group integer_ring)
          ==> ~(group_mul (special_linear_group integer_ring)
                 (group_mul (special_linear_group integer_ring) x sl2_s)
                 (group_inv (special_linear_group integer_ring) x) IN h)) /\
     (!x. x IN group_carrier(special_linear_group integer_ring)
          ==> ~(group_mul (special_linear_group integer_ring)
                 (group_mul (special_linear_group integer_ring) x
                   (group_mul (special_linear_group integer_ring)
                     sl2_s sl2_t))
                 (group_inv (special_linear_group integer_ring) x) IN h)) /\
     (!x. x IN group_carrier(special_linear_group integer_ring)
          ==> ~(group_mul (special_linear_group integer_ring)
                 (group_mul (special_linear_group integer_ring) x
                   (group_mul (special_linear_group integer_ring)
                     (group_mul (special_linear_group integer_ring)
                       sl2_s sl2_t)
                     (group_mul (special_linear_group integer_ring)
                       sl2_s sl2_t)))
                 (group_inv (special_linear_group integer_ring) x) IN h)) /\
     f IN crossed_homomorphisms
            (subgroup_generated (special_linear_group integer_ring) h) M3 act3
                /\
     f (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) = group_id(FST M3)
     ==> ?f'. f' IN crossed_homomorphisms
                 (subgroup_generated (special_linear_group integer_ring) h)
                 M2 act2 /\
              f' (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) = group_id(FST M2) /\
              !g. g IN h ==> f g = v(f' g)`,
  let negcen =
 let forall2 = prove
  (`!P. (!i. 1 <= i /\ i <= 2 ==> P i) <=> P 1 /\ P 2`,
   MESON_TAC[ARITH_RULE `1 <= i /\ i <= 2 <=> i = 1 \/ i = 2`]) in
 prove
 (`!a:int^2^2.
     a IN group_carrier (special_linear_group integer_ring)
     ==> group_mul (special_linear_group integer_ring)
           (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) a =
         group_mul (special_linear_group integer_ring)
           a (ring_mat2 (--(&1)) (&0) (&0) (--(&1)))`,
  SUBGOAL_THEN `(ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2) =
                ring_matrix_scalar integer_ring (--(&1))`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; forall2; ARITH;
             ring_mat2; ring_matrix_scalar; INTEGER_RING];
    ALL_TAC] THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV]) in
  let cy = `RESTRICTION (group_tuples (subgroup_generated (G:(int^2^2)group) h)
      1)
      (\t:num->int^2^2. (f:int^2^2->C) (t 0))` in
  let gw3 = prove
 (`!H:K group a b.
     a IN group_carrier H /\ b IN group_carrier H
     ==> group_mul H (group_mul H (group_mul H a b) (group_inv H b))
                     (group_inv H a) = group_id H`,
  GROUP_TAC) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC `G:(int^2^2)group = special_linear_group integer_ring` THEN
  ABBREV_TAC `z = (ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated G h) = (h:int^2^2->bool)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC]
      THEN
  SUBGOAL_THEN `(z:int^2^2) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier(subgroup_generated G h))
      (\g. RESTRICTION (group_tuples (subgroup_generated G h) 1)
             (\t:num->int^2^2. (f:int^2^2->C) (t 0)) (\i:num. g)) = f`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[crossed_homomorphisms;
       IN_ELIM_THM] o
      check (fun th -> can (find_term ((=) `f:int^2^2->C`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "crossed_homomorphisms")) (concl th))) THEN
    ASM_REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; FUN_EQ_THM; RESTRICTION;
        IN_GROUP_TUPLES;
                    ARITH_RULE `i < 1 <=> i = 0`; FORALL_UNWIND_THM2] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[crossed_homomorphisms;
      IN_ELIM_THM] o
    check (fun th -> can (find_term ((=) `f:int^2^2->C`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "crossed_homomorphisms")) (concl th))) THEN
  SUBGOAL_THEN
      (mk_comb(mk_comb(`(IN):((num->int^2^2)->C)->(((num->int^2^2)->C)->bool)->
          bool`,
      cy), `group_cocycles (subgroup_generated (G:(int^2^2)group) h)
        (M3:C group#(A->C->C)) (act3:int^2^2->C->C) 1`)) ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:(int^2^2)group) h`;
      `M3:C group#(A->C->C)`; `act3:int^2^2->C->C`; cy] GROUP_COCYCLES_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_GROUP_COCHAINS] THEN
    (SUBGOAL_THEN `module (r:A ring) (M3:C group#(A->C->C))` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_GROUP_COCHAINS; RESTRICTION_IN_EXTENSIONAL] THEN
  REWRITE_TAC[RESTRICTION; IN_GROUP_TUPLES; ARITH_RULE `i < 1 <=> i = 0`;
              FORALL_UNWIND_THM2] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]) THEN
    (MP_TAC(ISPECL [`r:A ring`; `subgroup_generated (G:(int^2^2)group) h`;
      `M3:C group#(A->C->C)`; `1`; cy] IN_GROUP_COCHAINS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  REWRITE_TAC[RESTRICTION; IN_GROUP_TUPLES; ARITH_RULE `i < 1 <=> i = 0`;
              FORALL_UNWIND_THM2] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:(int^2^2)group`; `M3:C group#(A->C->C)`;
      `act3:int^2^2->C->C`; `h:int^2^2->bool`; cy] GROUP_SHAPIRO_1_PREIMAGE)
          THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cc:(num->int^2^2)->int^2^2->C` STRIP_ASSUME_TAC)
      THEN
  MP_TAC(ISPECL [`r:A ring`; `G:(int^2^2)group`; `M3:C group#(A->C->C)`;
                 `act3:int^2^2->C->C`; `h:int^2^2->bool`]
                     GROUP_MODULE_COINDUCED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:(int^2^2)group`;
    `group_coinduced (G:(int^2^2)group) (h:int^2^2->bool)
       (M3:C group#(A->C->C)) (act3:int^2^2->C->C)`;
    `group_coinduced_action (G:(int^2^2)group)
       :int^2^2->(int^2^2->C)->(int^2^2->C)`;
    `cc:(num->int^2^2)->int^2^2->C`] GROUP_COCYCLES_1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k. k IN h
      ==> RESTRICTION (group_carrier G) (\g. cc (\i:num. g)) k (group_id G) =
          (f:int^2^2->C) k`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:int^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(k:int^2^2) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o C AP_THM `\i:num. (k:int^2^2)` o check (fun th ->
      let t = concl th in is_eq t &&
        free_in `cc:(num->int^2^2)->int^2^2->C` (lhs t) &&
        free_in `f:int^2^2->C` (rhs t))) THEN
    ASM_SIMP_TAC[RESTRICTION; IN_GROUP_TUPLES; ARITH_RULE `i < 1 <=> i = 0`;
                 FORALL_UNWIND_THM2];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN group_carrier G
                    ==> group_mul G x z = group_mul G (z:int^2^2) x`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    UNDISCH_THEN `(ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2) = z`
     (SUBST1_TAC o SYM) THEN SIMP_TAC[negcen];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(group_coinduced G h (M3:C group#(A->C->C)) act3))
        ==> group_coinduced_action G (z:int^2^2) w = w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:int^2^2->C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:(int^2^2)group`; `M3:C group#(A->C->C)`;
                   `act3:int^2^2->C->C`; `h:int^2^2->bool`; `w:int^2^2->C`]
      GROUP_COINDUCED_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[group_coinduced_action; FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `x:int^2^2` THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[]; ASM_MESON_TAC[IN_EXTENSIONAL_UNDEFINED; IN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier (G:(int^2^2)group))
      (\g. (cc:(num->int^2^2)->int^2^2->C) (\i:num. g)) z IN
    group_invariants G (group_coinduced G (h:int^2^2->bool)
      (M3:C group#(A->C->C)) (act3:int^2^2->C->C)) (group_coinduced_action G)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CROSSED_HOMOMORPHISM_COMMUTATOR_INVARIANT THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_mul G g (group_mul G z (group_mul G (group_inv G g)
                    (group_inv G z))) = group_id (G:(int^2^2)group)`
    SUBST1_TAC THENL
     [MP_TAC(MP (SPEC `g:int^2^2` (ASSUME `!x. x IN group_carrier G
                    ==> group_mul G x z = group_mul G (z:int^2^2) x`))
                (ASSUME `(g:int^2^2) IN group_carrier G`)) THEN
      SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL;
               ASSUME `(g:int^2^2) IN group_carrier G`;
               ASSUME `(z:int^2^2) IN group_carrier G`] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN MATCH_MP_TAC gw3 THEN
          ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CROSSED_HOMOMORPHISM_ID THEN EXISTS_TAC `r:A ring` THEN
      EXISTS_TAC `group_coinduced_action (G:(int^2^2)group)
                    :int^2^2->(int^2^2->C)->(int^2^2->C)` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `G:(int^2^2)group`;
        `group_coinduced (G:(int^2^2)group) (h:int^2^2->bool)
           (M3:C group#(A->C->C)) (act3:int^2^2->C->C)`;
        `group_coinduced_action (G:(int^2^2)group)
           :int^2^2->(int^2^2->C)->(int^2^2->C)`] GROUP_MODULE_ACTION) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier (G:(int^2^2)group))
      (\g. (cc:(num->int^2^2)->int^2^2->C) (\i:num. g)) z =
    group_id(FST(group_coinduced G (h:int^2^2->bool)
      (M3:C group#(A->C->C)) (act3:int^2^2->C->C)))`
  ASSUME_TAC THENL
   [MP_TAC(MP (ISPECL [`r:A ring`; `G:(int^2^2)group`;
       `M3:C group#(A->C->C)`; `act3:int^2^2->C->C`; `h:int^2^2->bool`;
       `RESTRICTION (group_carrier (G:(int^2^2)group))
          (\g. (cc:(num->int^2^2)->int^2^2->C) (\i:num. g)) z`]
       GROUP_INVARIANTS_COINDUCED)
     (CONJ (ASSUME `(h:int^2^2->bool) subgroup_of G`)
       (ASSUME `group_module (r:A ring) (subgroup_generated G
          (h:int^2^2->bool)) (M3:C group#(A->C->C))
          (act3:int^2^2->C->C)`))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2(MP (ISPECL [`r:A ring`;
       `G:(int^2^2)group`; `M3:C group#(A->C->C)`; `act3:int^2^2->C->C`;
       `h:int^2^2->bool`] GROUP_COINDUCED)
     (CONJ (ASSUME `(h:int^2^2->bool) subgroup_of G`)
       (ASSUME `group_module (r:A ring) (subgroup_generated G
          (h:int^2^2->bool)) (M3:C group#(A->C->C))
          (act3:int^2^2->C->C)`)))))] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `h:int^2^2->bool`; `M2:B group#(A->B->B)`;
    `act2:int^2^2->B->B`; `M3:C group#(A->C->C)`; `act3:int^2^2->C->C`;
    `v:B->C`;
    `RESTRICTION (group_carrier (G:(int^2^2)group))
       (\g. (cc:(num->int^2^2)->int^2^2->C) (\i:num. g))`]
    SL2_INTEGER_COINDUCED_CROSSED_HOMOMORPHISM_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':int^2^2->int^2^2->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `RESTRICTION (h:int^2^2->bool)
     (\k. (c':int^2^2->int^2^2->B) k (group_id G))` THEN
  SUBGOAL_THEN `!g:int^2^2. g IN h ==> g IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] (ASSUME
    `(c':int^2^2->int^2^2->B) IN crossed_homomorphisms (G:(int^2^2)group)
       (group_coinduced G (h:int^2^2->bool) (M2:B group#(A->B->B))
         (act2:int^2^2->B->B)) (group_coinduced_action G)`)) THEN
  STRIP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
     [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      SUBGOAL_THEN `(c':int^2^2->int^2^2->B) g IN group_carrier
         (FST (group_coinduced (G:(int^2^2)group) h (M2:B group#(A->B->B))
           (act2:int^2^2->B->B)))` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(MP (ISPECL [`r:A ring`; `G:(int^2^2)group`;
          `M2:B group#(A->B->B)`; `act2:int^2^2->B->B`; `h:int^2^2->bool`]
          GROUP_COINDUCED)
        (CONJ (ASSUME `(h:int^2^2->bool) subgroup_of G`)
          (ASSUME `group_module (r:A ring) (subgroup_generated G
             (h:int^2^2->bool)) (M2:B group#(A->B->B))
             (act2:int^2^2->B->B)`))) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
      REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
      DISCH_THEN(MP_TAC o SPEC `group_id (G:(int^2^2)group)` o
        CONJUNCT2 o CONJUNCT1) THEN
      REWRITE_TAC[GROUP_ID];
      MAP_EVERY X_GEN_TAC [`g:int^2^2`; `k:int^2^2`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `group_mul G g k IN (h:int^2^2->bool)` ASSUME_TAC THENL
       [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      SUBGOAL_THEN `(c':int^2^2->int^2^2->B) (group_mul G g k) =
         group_mul (FST (group_coinduced (G:(int^2^2)group) h
           (M2:B group#(A->B->B)) (act2:int^2^2->B->B))) (c' g)
           (group_coinduced_action G g (c' k))` SUBST1_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(MP (ISPECL [`r:A ring`; `G:(int^2^2)group`;
          `M2:B group#(A->B->B)`; `act2:int^2^2->B->B`; `h:int^2^2->bool`]
          GROUP_COINDUCED)
        (CONJ (ASSUME `(h:int^2^2->bool) subgroup_of G`)
          (ASSUME `group_module (r:A ring) (subgroup_generated G
             (h:int^2^2->bool)) (M2:B group#(A->B->B))
             (act2:int^2^2->B->B)`))) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[el 4 (CONJUNCTS th)]) THEN
      REWRITE_TAC[RESTRICTION; GROUP_ID] THEN
      MP_TAC(MP (ISPECL [`r:A ring`; `G:(int^2^2)group`;
          `M2:B group#(A->B->B)`; `act2:int^2^2->B->B`; `h:int^2^2->bool`]
          MODULE_HOMOMORPHISM_COINDUCED_EVAL)
        (CONJ (ASSUME `(h:int^2^2->bool) subgroup_of G`)
          (ASSUME `group_module (r:A ring) (subgroup_generated G
             (h:int^2^2->bool)) (M2:B group#(A->B->B))
             (act2:int^2^2->B->B)`))) THEN
      DISCH_THEN(MP_TAC o SPECL [`g:int^2^2`;
        `(c':int^2^2->int^2^2->B) k`] o CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC THEN REFL_TAC]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[RESTRICTION] THEN
    MP_TAC(MP (ISPECL [`r:A ring`; `G:(int^2^2)group`;
        `M2:B group#(A->B->B)`; `act2:int^2^2->B->B`; `h:int^2^2->bool`]
        GROUP_COINDUCED)
      (CONJ (ASSUME `(h:int^2^2->bool) subgroup_of G`)
        (ASSUME `group_module (r:A ring) (subgroup_generated G
           (h:int^2^2->bool)) (M2:B group#(A->B->B))
           (act2:int^2^2->B->B)`))) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[el 2 (CONJUNCTS th)]) THEN
    REWRITE_TAC[RESTRICTION; GROUP_ID];
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(MP (SPEC `g:int^2^2` (ASSUME `!k. k IN h ==>
        RESTRICTION (group_carrier (G:(int^2^2)group))
          (\g. (cc:(num->int^2^2)->int^2^2->C) (\i:num. g)) k (group_id G) =
        (f:int^2^2->C) k`)) (ASSUME `(g:int^2^2) IN h`)) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(MP (SPEC `g:int^2^2` (ASSUME `!g. g IN group_carrier G ==>
        RESTRICTION (group_carrier (G:(int^2^2)group))
          (\g. (cc:(num->int^2^2)->int^2^2->C) (\i:num. g)) g =
        RESTRICTION (group_carrier G)
          (\x. (v:B->C) ((c':int^2^2->int^2^2->B) g x))`))
      (MP (SPEC `g:int^2^2` (ASSUME `!g:int^2^2. g IN h ==>
             g IN group_carrier G`)) (ASSUME `(g:int^2^2) IN h`))) THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; GROUP_ID]]);;
