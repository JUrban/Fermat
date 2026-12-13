(* ========================================================================= *)
(* The unipotent local condition at a place q different from p. For a        *)
(* profinite local group Gv with a closed normal inertia subgroup Iv, Gv/Iv  *)
(* procyclic, the tame structure at q (tamecohomology.ml's                   *)
(* tame_local_structure) and a discrete representation rb of Gv on k^2 that  *)
(* is unipotent and ramified on Iv (k finite, char k odd and prime to q),    *)
(* the condition "unipotent on Iv" of unipotent.ml, together with the        *)
(* open-kernel condition, satisfies the local clause of twtangent.ml's       *)
(* TAYLOR_WILES_TANGENT_SPACE_Q at q: invariance under strict equivalence,   *)
(* tangent cocycles a k-submodule between the principal and the continuous   *)
(* crossed homomorphisms, and a local bound. The bound is the unramified     *)
(* subspace Lt = H^1_ur(Gv, ad^0) of procyclic.ml, of dimension h^0          *)
(* (unramified.ml's MODULE_DIMENSION_GROUP_UNRAMIFIED_COHOMOLOGY), which     *)
(* contains the classes of the trace-zero tangent cocycles                   *)
(* (UNIPOTENT_LOCAL_CONDITION).                                              *)
(*                                                                           *)
(* The containment is UNIPOTENT_CROSSED_HOMOMORPHISM_INERTIA: a continuous   *)
(* crossed homomorphism c with tr c(g) = 0 and tr(c(g) rb(g)) = 0 on Iv      *)
(* agrees on Iv with the coboundary of some trace-zero m.                    *)
(* - At an open normal level U where c vanishes and rb is trivial            *)
(*   (CONTINUOUS_CROSSED_HOMOMORPHISM_LEVEL), tame_local_structure gives t   *)
(*   in Iv and W with Iv inside <t> W.                                       *)
(* - rb is trivial on W: each element of <Iv u U> acts as an element of Iv   *)
(*   (GROUP_MODULE_SUBGROUP_GENERATED_UNION_FIXED), so as a unipotent u with *)
(*   u^2 = 2u - 1 (FREE_MODULE_2_CAYLEY_HAMILTON), and u^(q^a) = 1 forces    *)
(*   u = 1 (GROUP_MODULE_2_UNIPOTENT_POW_FIXED, through the principal        *)
(*   crossed homomorphism g |-> g x - x and                                  *)
(*   CROSSED_HOMOMORPHISM_POW_FIXED_VALUE). So c vanishes on W, and rb(t) is *)
(*   not 1 since rb is ramified.                                             *)
(* - c(t) is a coboundary by the 2 x 2 algebra of                            *)
(*   FREE_MODULE_2_UNIPOTENT_COBOUNDARY: for u <> 1 unipotent, the image of  *)
(*   m |-> u m u^-1 - m on ad^0 is {X | tr X = 0, tr(X u) = 0} (char k odd). *)
(* - c and the coboundary agree on t and on W, hence on the subgroup they    *)
(*   generate (CROSSED_HOMOMORPHISMS_EQ_SUBGROUP_GENERATED), which contains  *)
(*   Iv.                                                                     *)
(* ========================================================================= *)

needs "FLT/ordinary.ml";;
needs "FLT/tamecohomology.ml";;
needs "FLT/unramified.ml";;
needs "FLT/detlocal.ml";;

(* ------------------------------------------------------------------------- *)
(* Rank 2. The determinant of a 2 x 2 matrix (RING_DET_LT_2), the            *)
(* Cayley-Hamilton identity u^2 = tr(u) u - det(u) on k^2                    *)
(* (FREE_MODULE_2_CAYLEY_HAMILTON), and the coboundary lemma: if u <> 1 has  *)
(* trace 2 and determinant 1 and X has tr X = 0 and tr(X u) = 0, then X = u  *)
(* m u^-1 - m for some trace-zero m, with u^-1 x = 2x - u x                  *)
(* (FREE_MODULE_2_UNIPOTENT_COBOUNDARY). Its proof splits on u01 = u(e1) 0;  *)
(* the scalar identities are local FIELD_TAC lemmas, whose characteristic    *)
(* side conditions ~(char k | 2^j) follow from char k <> 2                   *)
(* (FIELD_CHAR_NOT_DIVIDES_POW2).                                            *)
(* ------------------------------------------------------------------------- *)

let RING_DET_LT_2 = prove
 (`!r (f:num->num->A).
        f 0 0 IN ring_carrier r /\ f 0 1 IN ring_carrier r /\
        f 1 0 IN ring_carrier r /\ f 1 1 IN ring_carrier r
        ==> ring_det r {i | i < 2} f =
            ring_sub r (ring_mul r (f 0 0) (f 1 1))
                       (ring_mul r (f 0 1) (f 1 0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{i:num | i < 2} = IMAGE (\i. i - 1) (1..2)` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG] THEN
    X_GEN_TAC `n:num` THEN EQ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `n + 1` THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_REINDEX o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_NUMSEG_2 o lhand o snd) THEN
  REWRITE_TAC[ARITH] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REFL_TAC);;

let FIELD_CHAR_NOT_DIVIDES_POW2 = prove
 (`!(f:A ring) k.
        field f /\ ~(ring_char f divides 2) ==>
          ~(ring_char f divides (2 EXP k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` INTEGRAL_DOMAIN_CHAR) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_ZERO; EXP_EQ_0] THEN ARITH_TAC;
    ASM_MESON_TAC[PRIME_DIVEXP]]);;

let FREE_MODULE_2_CAYLEY_HAMILTON = prove
 (`!(k:A ring) u x.
        ~(ring_1 k = ring_0 k) /\
        module_homomorphism k
          (free_module k {i:num | i < 2},free_module k {i | i < 2}) u /\
        x IN group_carrier(FST(free_module k {i | i < 2}))
        ==> u (u x) =
            group_div (FST(free_module k {i | i < 2}))
              (SND(free_module k {i | i < 2})
                 (module_trace k (free_module k {i | i < 2}) u) (u x))
              (SND(free_module k {i | i < 2})
                 (module_det k (free_module k {i | i < 2}) u) x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[FREE_MODULE_TRACE; MODULE_DET_FREE_MODULE; FINITE_NUMSEG_LT] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:num->A`] FREE_MODULE_2_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun (i,j) ->
    MP_TAC(ISPECL [`k:A ring`; `u:(num->A)->num->A`; i; j]
      FREE_MODULE_2_ENDOMORPHISM_ENTRIES) THEN
    ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC)
   [`0`,`0`; `0`,`1`; `1`,`0`; `1`,`1`] THEN
  ASM_SIMP_TAC[RING_SUM_LT_2; RING_DET_LT_2] THEN
  SUBGOAL_THEN
   `(u:(num->A)->num->A) x IN group_carrier(FST(free_module k {i:num | i < 2}))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[FST] o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:(num->A)->num->A) (u x) IN
    group_carrier(FST(free_module k {i:num | i < 2}))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[FST] o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let l,r = dest_eq w in
    MP_TAC(ISPECL [`k:A ring`; l; r] FREE_MODULE_2_EQ)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FREE_MODULE_2_CARRIER_TAC; DISCH_THEN
    SUBST1_TAC] THEN
  MAP_EVERY (fun (v,j) ->
    MP_TAC(ISPECL [`k:A ring`; `u:(num->A)->num->A`; v; j]
      FREE_MODULE_2_ENDOMORPHISM_APPLY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH];
                    DISCH_THEN(fun th -> REWRITE_TAC[last(CONJUNCTS th)])])
   [`(u:(num->A)->num->A) x`,`0`; `(u:(num->A)->num->A) x`,`1`] THEN
  REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
  MAP_EVERY (fun j ->
    MP_TAC(ISPECL [`k:A ring`; `u:(num->A)->num->A`; `x:num->A`; j]
      FREE_MODULE_2_ENDOMORPHISM_APPLY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH];
                    DISCH_THEN(fun th -> REWRITE_TAC[last(CONJUNCTS th)])])
   [`0`; `1`] THEN
  RING_ATOMS_TAC THEN ASM_REWRITE_TAC[]);;

let FREE_MODULE_2_UNIPOTENT_COBOUNDARY = prove
 (`!(k:K ring) u X.
        field k /\ ~(ring_char k divides 2) /\
        module_homomorphism k
          (free_module k {i:num | i < 2},free_module k {i | i < 2}) u /\
        module_homomorphism k
          (free_module k {i:num | i < 2},free_module k {i | i < 2}) X /\
        module_trace k (free_module k {i | i < 2}) u = ring_of_num k 2 /\
        module_det k (free_module k {i | i < 2}) u = ring_1 k /\
        ~(!x. x IN group_carrier(FST(free_module k {i | i < 2})) ==> u x = x) /\
        module_trace k (free_module k {i | i < 2}) X = ring_0 k /\
        module_trace k (free_module k {i | i < 2}) (X o u) = ring_0 k
        ==> ?m. module_homomorphism k
                  (free_module k {i:num | i < 2},free_module k {i | i < 2}) m /\
                module_trace k (free_module k {i | i < 2}) m = ring_0 k /\
                !x. x IN group_carrier(FST(free_module k {i | i < 2}))
                    ==> X x =
                        group_div (FST(free_module k {i | i < 2}))
                          (u (m (group_div (FST(free_module k {i | i < 2}))
                                   (SND(free_module k {i | i < 2})
                                      (ring_of_num k 2) x)
                                   (u x))))
                          (m x)`,
  (* The scalar identities, with U = [1+a,b;c,1-a], X = [x,y;z,-x] and the *)
  (* coboundary matrix M = [M00,M01;M10,M11] of each case: X = 2UM - UMU - *)
  (* M, given a^2 + bc = 0 and 2ax + cy + bz = 0.                           *)
  let ODD_CHAR_TAC : tactic =
    fun (asl,w) ->
      let n = dest_small_numeral(rand(rand w)) in
      let rec lg m e = if m <= 1 then e else lg (m / 2) (e + 1) in
      let eq = NUM_REDUCE_CONV
        (mk_comb(mk_comb(`(EXP)`,`2`),mk_small_numeral(lg n 0))) in
      (SUBST1_TAC(SYM eq) THEN MATCH_MP_TAC FIELD_CHAR_NOT_DIVIDES_POW2 THEN
       ASM_REWRITE_TAC[]) (asl,w) in
  let scalar_lemma (case_b:bool) =
    let add a b = list_mk_comb(`ring_add (f:A ring)`,[a;b])
    and sub a b = list_mk_comb(`ring_sub (f:A ring)`,[a;b])
    and mul a b = list_mk_comb(`ring_mul (f:A ring)`,[a;b])
    and dv a b = list_mk_comb(`ring_div (f:A ring)`,[a;b])
    and neg a = mk_comb(`ring_neg (f:A ring)`,a)
    and two = `ring_of_num (f:A ring) 2` and one = `ring_1 (f:A ring)`
    and zero = `ring_0 (f:A ring)` in
    let a = `a:A` and b = `b:A` and c = `c:A`
    and x = `x:A` and y = `y:A` and z = `z:A` in
    let uu = [[add one a; b]; [c; sub one a]] and xx = [[x; y]; [z; neg x]] in
    let mm,hyps =
      if case_b then
        let beta = sub x (dv (mul a y) b) and alpha = dv y b in
        let s = dv (add alpha beta) two in
        [[neg s; zero]; [dv (add beta (mul two (mul s a))) b; s]],
        [`~(b:A = ring_0 f)`]
      else
        let p = dv (sub z (mul c x)) (mul two c) in
        [[p; neg (dv x c)]; [zero; neg p]],
        [`b:A = ring_0 f`; `a:A = ring_0 f`; `~(c:A = ring_0 f)`] in
    let ent mat i j = el j (el i mat) in
    let um i j = add (mul (ent uu i 0) (ent mm 0 j))
      (mul (ent uu i 1) (ent mm 1 j)) in
    let umu i j = add (mul (um i 0) (ent uu 0 j)) (mul (um i 1) (ent uu 1 j)) in
    let eqs = map (fun (i,j) ->
      mk_eq(ent xx i j, sub (sub (mul two (um i j)) (umu i j)) (ent mm i j)))
      [0,0; 0,1; 1,0; 1,1] in
    let carr t = mk_comb(mk_comb(`(IN):A->(A->bool)->bool`,t),
                         `ring_carrier (f:A ring)`) in
    let ants =
      [`field (f:A ring)`] @ map carr [a;b;c;x;y;z] @
      [`~(ring_char (f:A ring) divides 2)`] @ hyps @
      [mk_eq(add (mul a a) (mul b c),zero);
       mk_eq(add (add (mul two (mul a x)) (mul c y)) (mul b z),zero)] in
    prove(list_mk_forall([`f:A ring`;a;b;c;x;y;z],
                         mk_imp(list_mk_conj ants,list_mk_conj eqs)),
          FIELD_TAC THEN ODD_CHAR_TAC) in
  let SCALAR_B = scalar_lemma true and SCALAR_C = scalar_lemma false in
  (* Terms and tactics for k^2 = free_module k {i | i < 2}.                 *)
  let ent f j i = parse_term
   ("(" ^ f ^ ":(num->K)->num->K) (free_module_basis (k:K ring) " ^
    "{i:num | i < 2} " ^ string_of_int j ^ ") " ^ string_of_int i) in
  let vec p q =
    mk_comb(mk_comb(`group_mul (FST(free_module (k:K ring) {i:num | i < 2}))`,
      mk_comb(mk_comb(`SND(free_module (k:K ring) {i:num | i < 2})`, p),
              `free_module_basis (k:K ring) {i:num | i < 2} 0`)),
      mk_comb(mk_comb(`SND(free_module (k:K ring) {i:num | i < 2})`, q),
              `free_module_basis (k:K ring) {i:num | i < 2} 1`)) in
  let inc t = mk_comb(mk_comb(`(IN):(num->K)->((num->K)->bool)->bool`, t),
                 `group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`)
  and rinc t = mk_comb(mk_comb(`(IN):K->(K->bool)->bool`, t),
                       `ring_carrier (k:K ring)`) in
  let w = `group_div (FST(free_module (k:K ring) {i:num | i < 2}))
             (SND(free_module k {i | i < 2}) (ring_of_num k 2) (x:num->K))
             ((u:(num->K)->num->K) x)` in
  let mw = mk_comb(`m:(num->K)->num->K`, w) in
  let umw = mk_comb(`u:(num->K)->num->K`, mw) in
  let CARRIER_TAC : tactic =
    FIRST_ASSUM ACCEPT_TAC ORELSE
    (FIRST_ASSUM(fun th -> MATCH_MP_TAC(REWRITE_RULE[FST]
        (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th))) THEN
     (FIRST_ASSUM ACCEPT_TAC ORELSE FREE_MODULE_2_CARRIER_TAC)) ORELSE
    FREE_MODULE_2_CARRIER_TAC in
  let APP_TAC f v j : tactic =
    MP_TAC(ISPECL [`k:K ring`; f; v; j] FREE_MODULE_2_ENDOMORPHISM_APPLY) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN (CARRIER_TAC ORELSE ARITH_TAC);
      DISCH_THEN(fun th ->
        REWRITE_TAC[last(CONJUNCTS th); FREE_MODULE_2_OPERATIONS])] in
  let is_entry tm =
    match tm with
      Comb(Comb(f,e),i) ->
        is_var f && is_numeral i &&
        (try fst(dest_const(fst(strip_comb e))) = "free_module_basis"
         with Failure _ -> false)
    | _ -> false in
  (* m with entries m(e_j) i = Mij, by the universal property of k^2.      *)
  let CONSTRUCT_TAC (m00,m10,m01,m11) : tactic =
    let v = mk_abs(`i:num`, mk_cond(`i = 0`, vec m00 m10, vec m01 m11)) in
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`k:K ring`; `{i:num | i < 2}`;
      `FST(free_module (k:K ring) {i:num | i < 2})`;
      `SND(free_module (k:K ring) {i:num | i < 2})`; v]
     FREE_MODULE_UNIVERSAL)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[MODULE_FREE_MODULE; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      COND_CASES_TAC THEN FREE_MODULE_2_CARRIER_TAC;
      DISCH_THEN(X_CHOOSE_THEN `m:(num->K)->num->K` (CONJUNCTS_THEN2
        ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC)))) THEN
      DISCH_THEN(fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th)) THEN
      REWRITE_TAC[IN_ELIM_THM; ARITH] THEN REPEAT DISCH_TAC THEN
      EXISTS_TAC `m:(num->K)->num->K` THEN ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN (list_mk_conj
      [mk_eq(ent "m" 0 0, m00); mk_eq(ent "m" 0 1, m10);
       mk_eq(ent "m" 1 0, m01); mk_eq(ent "m" 1 1, m11)])
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN SIMP_TAC[FREE_MODULE_2_OPERATIONS] THEN
      REPEAT CONJ_TAC THEN RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FREE_MODULE_TRACE; FINITE_NUMSEG_LT] THEN
      ASM_SIMP_TAC[RING_SUM_LT_2; RING_DIV; RING_ADD; RING_MUL; RING_SUB;
                   RING_NEG; RING_OF_NUM; RING_1; RING_0] THEN
      RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] in
  (* The identity X x = u(m(2x - u x)) - m x in coordinates: the left-hand *)
  (* entries are replaced by the scalar identities, then a ring identity.  *)
  let IDENTITY_TAC : tactic =
    X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
    MAP_EVERY (fun t -> SUBGOAL_THEN (inc t) ASSUME_TAC THENL
                          [CARRIER_TAC; ALL_TAC])
     [`(u:(num->K)->num->K) x`; `(m:(num->K)->num->K) x`;
      `(X:(num->K)->num->K) x`; w; mw; umw] THEN
    W(fun (asl,w) ->
      let l,r = dest_eq w in
      MP_TAC(ISPECL [`k:K ring`; l; r] FREE_MODULE_2_EQ)) THEN
    ANTS_TAC THENL [CONJ_TAC THEN CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
    MAP_EVERY (fun (f,v) -> APP_TAC f v `0` THEN APP_TAC f v `1`)
     [`X:(num->K)->num->K`, `x:num->K`; `u:(num->K)->num->K`, mw;
      `m:(num->K)->num->K`, w; `u:(num->K)->num->K`, `x:num->K`;
      `m:(num->K)->num->K`, `x:num->K`] THEN
    W(fun (asl,w) ->
      REWRITE_TAC(filter (fun th -> let c = concl th in
                           is_eq c && is_entry (lhs c)) (map snd asl))) THEN
    MP_TAC(ISPECL [`k:K ring`; `x:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    W(fun (asl,w) ->
      let fnd l = find (fun th -> let c = concl th in
                                  is_eq c && aconv (lhs c) l) (map snd asl) in
      let h00 = fnd `x00:K` and h01 = fnd `x01:K` and h10 = fnd `x10:K`
      and h11 = fnd `x11:K` and hn = fnd `ring_neg (k:K ring) x00`
      and hu = fnd `u11:K` in
      CONJ_TAC THENL
       [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [h00] THEN
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [h01];
        GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [h10] THEN
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [h11] THEN
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [hn]] THEN
      REWRITE_TAC[hu] THEN RING_ATOMS_TAC THEN ASM_REWRITE_TAC[]) in
  let SCALAR_TAC th : tactic =
    MP_TAC(ISPECL [`k:K ring`; `ring_sub (k:K ring) u00 (ring_1 k)`;
                   `u01:K`; `u10:K`; `x00:K`; `x01:K`; `x10:K`] th) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE ASM_SIMP_TAC[RING_SUB; RING_1]);
      STRIP_TAC] in
  let CARRIERS_TAC tms : tactic =
    SUBGOAL_THEN (list_mk_conj (map rinc tms)) STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  MAP_EVERY (fun (v,f,i,j) -> ABBREV_TAC (mk_eq(mk_var(v,`:K`), ent f j i)))
   [("u00","u",0,0); ("u10","u",1,0); ("u01","u",0,1); ("u11","u",1,1);
    ("x00","X",0,0); ("x10","X",1,0); ("x01","X",0,1); ("x11","X",1,1)] THEN
  SUBGOAL_THEN
   `u00 IN ring_carrier k /\ u10 IN ring_carrier k /\ u01 IN ring_carrier k /\
    u11 IN ring_carrier (k:K ring) /\ x00 IN ring_carrier k /\
    x10 IN ring_carrier k /\ x01 IN ring_carrier k /\ x11 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u00";"u10";"u01";"u11";"x00";"x10";"x01";"x11"] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC FREE_MODULE_2_ENDOMORPHISM_ENTRIES THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  (* The trace and determinant conditions in the entries.                  *)
  SUBGOAL_THEN `module_homomorphism (k:K ring)
       (free_module k {i:num | i < 2},free_module k {i | i < 2})
       ((X:(num->K)->num->K) o (u:(num->K)->num->K))` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `free_module (k:K ring) {i:num | i < 2}` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < 2 ==> (u:(num->K)->num->K)
       (free_module_basis k {i:num | i < 2} j) IN
       group_carrier(FST(free_module k {i | i < 2}))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> rand(concl th) = `u:(num->K)->num->K`)) THEN
    ASM_SIMP_TAC[FREE_MODULE_2_CLOSED];
    ALL_TAC] THEN
  MAP_EVERY (fun j ->
    MP_TAC(ISPECL [`k:K ring`; `X:(num->K)->num->K`;
      mk_comb(`u:(num->K)->num->K`,
              mk_comb(`free_module_basis (k:K ring) {i:num | i < 2}`, j)); j]
      FREE_MODULE_2_ENDOMORPHISM_APPLY) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[ARITH];
                    DISCH_THEN(ASSUME_TAC o last o CONJUNCTS)]) [`0`; `1`] THEN
  SUBGOAL_THEN
   `ring_add k u00 u11 = ring_of_num k 2 /\
    ring_sub k (ring_mul k u00 u11) (ring_mul k u10 u01) = ring_1 (k:K ring) /\
    ring_add k x00 x11 = ring_0 k /\
    ring_add k (ring_add k (ring_mul k u00 x00) (ring_mul k u10 x01))
               (ring_add k (ring_mul k u01 x10)
                (ring_mul k u11 x11)) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `module_trace k (free_module k {i:num | i < 2})
                   (u:(num->K)->num->K) = ring_of_num k 2` THEN
    UNDISCH_TAC `module_det k (free_module k {i:num | i < 2})
                   (u:(num->K)->num->K) = ring_1 k` THEN
    UNDISCH_TAC `module_trace k (free_module k {i:num | i < 2})
                   (X:(num->K)->num->K) = ring_0 k` THEN
    UNDISCH_TAC `module_trace k (free_module k {i:num | i < 2})
                   ((X:(num->K)->num->K) o (u:(num->K)->num->K)) =
                     ring_0 k` THEN
    ASM_SIMP_TAC[FREE_MODULE_TRACE; MODULE_DET_FREE_MODULE; FINITE_NUMSEG_LT;
                 o_THM] THEN
    ASM_SIMP_TAC[RING_SUM_LT_2; RING_DET_LT_2] THEN
    ASM_SIMP_TAC[RING_SUM_LT_2; RING_ADD; RING_MUL];
    ALL_TAC] THEN
  (* With a = u00 - 1: a^2 + u01 u10 = 0, 2 a x00 + u10 x01 + u01 x10 = 0. *)
  SUBGOAL_THEN
   `ring_add k (ring_mul k (ring_sub k u00 (ring_1 k))
                (ring_sub k u00 (ring_1 k)))
               (ring_mul k u01 u10) = ring_0 (k:K ring) /\
    ring_add k (ring_add k (ring_mul k (ring_of_num k 2)
                 (ring_mul k (ring_sub k u00 (ring_1 k)) x00))
                 (ring_mul k u10 x01)) (ring_mul k u01 x10) = ring_0 k /\
    u11 = ring_sub k (ring_1 k) (ring_sub k u00 (ring_1 k)) /\
    x11 = ring_neg k x00`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun t -> UNDISCH_TAC t)
     [`ring_add k u00 u11 = ring_of_num (k:K ring) 2`;
      `ring_sub k (ring_mul k u00 u11) (ring_mul k u10 u01) = ring_1
       (k:K ring)`;
      `ring_add k x00 x11 = ring_0 (k:K ring)`;
      `ring_add k (ring_add k (ring_mul k u00 x00) (ring_mul k u10 x01))
         (ring_add k (ring_mul k u01 x10) (ring_mul k u11 x11)) = ring_0
           (k:K ring)`] THEN
    RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `u01 = ring_0 (k:K ring)` THENL
   [(* u01 = 0: then a = 0 and u10 <> 0, since u is not the identity.     *)
    SUBGOAL_THEN `ring_sub k u00 (ring_1 k) = ring_0 (k:K ring)`
      ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_mul k (ring_sub k u00 (ring_1 k))
                      (ring_sub k u00 (ring_1 k)) = ring_0 (k:K ring)`
      MP_TAC THENL
       [UNDISCH_TAC
         `ring_add k (ring_mul k (ring_sub k u00 (ring_1 k))
                        (ring_sub k u00 (ring_1 k)))
                     (ring_mul k u01 u10) = ring_0 (k:K ring)` THEN
        UNDISCH_TAC `u01 = ring_0 (k:K ring)` THEN
        RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                     RING_SUB; RING_1]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(u10 = ring_0 (k:K ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
                                              is_forall(rand(concl th)))) THEN
      REWRITE_TAC[] THEN X_GEN_TAC `y:num->K` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `y:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `(u:(num->K)->num->K) y`; `y:num->K`]
        FREE_MODULE_2_EQ) THEN
      ANTS_TAC THENL [CONJ_TAC THEN CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
      APP_TAC `u:(num->K)->num->K` `y:num->K` `0` THEN
      APP_TAC `u:(num->K)->num->K` `y:num->K` `1` THEN
      W(fun (asl,w) ->
        REWRITE_TAC(filter (fun th -> let c = concl th in
                             is_eq c && is_entry (lhs c)) (map snd asl))) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ring_sub k u00 (ring_1 k) = ring_0 (k:K ring)` THEN
      UNDISCH_TAC
        `u11 = ring_sub k (ring_1 k) (ring_sub k u00 (ring_1 (k:K ring)))` THEN
      UNDISCH_TAC `u01 = ring_0 (k:K ring)` THEN
      UNDISCH_TAC `u10 = ring_0 (k:K ring)` THEN
      RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SCALAR_TAC SCALAR_C THEN
    (let p = `ring_div (k:K ring) (ring_sub k x10 (ring_mul k u10 x00))
                                  (ring_mul k (ring_of_num k 2) u10)` in
     let q = `ring_div (k:K ring) x00 u10` in
     CARRIERS_TAC [p; q; mk_comb(`ring_neg (k:K ring)`, q);
                   mk_comb(`ring_neg (k:K ring)`, p);
                   `ring_0 (k:K ring)`; `ring_of_num (k:K ring) 2`] THEN
     CONSTRUCT_TAC (p, `ring_0 (k:K ring)`, mk_comb(`ring_neg (k:K ring)`, q),
                    mk_comb(`ring_neg (k:K ring)`, p))) THEN
    IDENTITY_TAC;
    (* u01 <> 0.                                                           *)
    SCALAR_TAC SCALAR_B THEN
    (let beta = `ring_sub (k:K ring) x00
                   (ring_div k (ring_mul k
                                (ring_sub k u00 (ring_1 k)) x01) u01)`
     and alpha = `ring_div (k:K ring) x01 u01` in
     let s = mk_comb(mk_comb(`ring_div (k:K ring)`,
               mk_comb(mk_comb(`ring_add (k:K ring)`, alpha), beta)),
               `ring_of_num (k:K ring) 2`) in
     let m10 = mk_comb(mk_comb(`ring_div (k:K ring)`,
       mk_comb(mk_comb(`ring_add (k:K ring)`, beta),
         mk_comb(mk_comb(`ring_mul (k:K ring)`, `ring_of_num (k:K ring) 2`),
           mk_comb(mk_comb(`ring_mul (k:K ring)`, s),
                   `ring_sub (k:K ring) u00 (ring_1 k)`)))), `u01:K`) in
     let m00 = mk_comb(`ring_neg (k:K ring)`, s) in
     CARRIERS_TAC [m00; m10; s; `ring_0 (k:K ring)`;
                   `ring_of_num (k:K ring) 2`] THEN
     CONSTRUCT_TAC (m00, m10, `ring_0 (k:K ring)`, s)) THEN
    IDENTITY_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Crossed homomorphisms and unipotent actions. If t fixes c(t) then c(t^n)  *)
(* = n c(t) (CROSSED_HOMOMORPHISM_POW_FIXED_VALUE). Two crossed              *)
(* homomorphisms that agree on s agree on <s>                                *)
(* (CROSSED_HOMOMORPHISMS_EQ_SUBGROUP_GENERATED). If N is a subgroup and U   *)
(* acts trivially, every element of <N u U> acts as an element of N          *)
(* (GROUP_MODULE_SUBGROUP_GENERATED_UNION_FIXED). On k^2, an element w with  *)
(* (rb w)^2 = 2 rb w - 1 and w^(q^a) acting trivially acts trivially when q  *)
(* is a unit (GROUP_MODULE_2_UNIPOTENT_POW_FIXED). A continuous crossed      *)
(* homomorphism into a discrete module vanishes on an open normal subgroup   *)
(* that also acts trivially on a given finite discrete module                *)
(* (CONTINUOUS_CROSSED_HOMOMORPHISM_LEVEL).                                  *)
(* ------------------------------------------------------------------------- *)

let CROSSED_HOMOMORPHISM_POW_FIXED_VALUE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) f t n.
        group_module r G M act /\ f IN crossed_homomorphisms G M act /\
        t IN group_carrier G /\ act t (f t) = f t
        ==> f(group_pow G t n) = group_pow (FST M) (f t) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] o
    check (fun th -> concl th =
      `(f:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act`)) THEN
  SUBGOAL_THEN
   `group_homomorphism (FST(M:B group#(A->B->B)),FST M) ((act:K->B->B) t)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
    EXISTS_TAC `r:A ring` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_module]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN REWRITE_TAC[group_pow] THENL
   [ASM_MESON_TAC[CROSSED_HOMOMORPHISM_ID]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t:K`; `group_pow G (t:K) n`] o check
   (fun th -> let vs,bod = strip_forall(concl th) in
              length vs = 2 && is_imp bod)) THEN
  ASM_SIMP_TAC[GROUP_POW] THEN DISCH_THEN(K ALL_TAC) THEN
  AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
     (MATCH_MP GROUP_HOMOMORPHISM_POW
       (ASSUME `group_homomorphism (FST(M:B group#(A->B->B)),FST M)
                  ((act:K->B->B) t)`)) o lhand o snd) THEN
  ASM_SIMP_TAC[]);;

let CROSSED_HOMOMORPHISMS_EQ_SUBGROUP_GENERATED = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) c d s.
        group_module r G M act /\
        c IN crossed_homomorphisms G M act /\
        d IN crossed_homomorphisms G M act /\
        (!g. g IN s /\ g IN group_carrier G ==> c g = d g)
        ==> !g. g IN group_carrier(subgroup_generated G s) ==> c g = d g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `c:K->B`] CROSSED_HOMOMORPHISM_ID) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `d:K->B`] CROSSED_HOMOMORPHISM_ID) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!f. f IN crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)
        ==> !g. g IN group_carrier G
                ==> (f:K->B)(group_inv G g) =
                    group_inv (FST M) (act (group_inv G g) (f g))`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `f:K->B`] CROSSED_HOMOMORPHISM_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `(f:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B))
                   (act:K->B->B)` THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN STRIP_TAC THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_RINV_UNIQUE THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    SUBGOAL_THEN
     `(f:K->B)(group_mul G (group_inv G g) g) =
      group_mul (FST(M:B group#(A->B->B))) (f (group_inv G g))
        ((act:K->B->B) (group_inv G g) (f g))`
    MP_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_LINV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`; `\g. g IN group_carrier G /\ (c:K->B) g = d g`;
    `s:K->bool`] SUBGROUP_GENERATED_INDUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:K` THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV];
    MAP_EVERY X_GEN_TAC [`g:K`; `h:K`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[]]);;

let GROUP_MODULE_SUBGROUP_GENERATED_UNION_FIXED = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N U.
        group_module r G M act /\ N subgroup_of G /\
        (!g x. g IN U /\ x IN group_carrier(FST M) ==> act g x = x)
        ==> !g. g IN group_carrier(subgroup_generated G (N UNION U))
                ==> ?i. i IN N /\
                        !x. x IN group_carrier(FST M) ==> act g x = act i x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  SUBGOAL_THEN
   `!h z. h IN group_carrier G /\ z IN group_carrier(FST(M:B group#(A->B->B)))
          ==> (act:K->B->B) (group_inv G h) (act h z) = z /\
              act h (act (group_inv G h) z) = z`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `(act:K->B->B) (group_mul G (group_inv G h) h) z`;
      TRANS_TAC EQ_TRANS
       `(act:K->B->B) (group_mul G h (group_inv G h)) z`] THEN
    (CONJ_TAC THENL
      [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
       ASM_SIMP_TAC[GROUP_INV];
       ASM_SIMP_TAC[GROUP_MUL_LINV; GROUP_MUL_RINV]]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`;
    `\g. g IN group_carrier G /\
         ?i. i IN N /\
             !x. x IN group_carrier(FST(M:B group#(A->B->B)))
                 ==> (act:K->B->B) g x = act i x`;
    `N UNION U:K->bool`] SUBGROUP_GENERATED_INDUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:K` THEN REWRITE_TAC[IN_UNION] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `g:K` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `group_id G:K` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUP_ID] THEN EXISTS_TAC `group_id G:K` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:K` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `i:K`
      STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN EXISTS_TAC `group_inv G i:K` THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(i:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(act:K->B->B) (group_inv G g) y IN
                  group_carrier(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(act:K->B->B) (group_inv G i) (act i (act (group_inv G g) y))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; AP_TERM_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(act:K->B->B) (group_inv G g) y` o check
     (fun th -> let vs,bod = strip_forall(concl th) in
                length vs = 1 && is_imp bod &&
                can (find_term ((=) `i:K`)) bod)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`g:K`; `h:K`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `i:K` STRIP_ASSUME_TAC))
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `j:K` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `(i:K) IN group_carrier G /\ (j:K) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN EXISTS_TAC `group_mul G i j:K` THEN
    ASM_SIMP_TAC[]]);;

let GROUP_MODULE_2_UNIPOTENT_POW_FIXED = prove
 (`!(k:K ring) (G:E group) rb w q a.
        field k /\ ~(ring_char k divides q) /\
        group_module k G (free_module k {i:num | i < 2}) rb /\
        w IN group_carrier G /\
        (!x. x IN group_carrier(FST(free_module k {i | i < 2}))
             ==> rb w (rb w x) =
                 group_div (FST(free_module k {i | i < 2}))
                   (SND(free_module k {i | i < 2}) (ring_of_num k 2) (rb w x))
                   x) /\
        (!x. x IN group_carrier(FST(free_module k {i | i < 2}))
             ==> rb (group_pow G w (q EXP a)) x = x)
        ==> !x. x IN group_carrier(FST(free_module k {i | i < 2}))
                ==> rb w x = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  ABBREV_TAC
   `f = RESTRICTION (group_carrier G)
          (\g. group_mul (FST(free_module (k:K ring) {i:num | i < 2}))
                 ((rb:E->(num->K)->num->K) g x)
                 (group_inv (FST(free_module k {i | i < 2})) x))` THEN
  SUBGOAL_THEN
   `(f:E->num->K) IN crossed_homomorphisms G (free_module (k:K ring)
      {i:num | i < 2}) (rb:E->(num->K)->num->K)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `G:E group`;
                   `free_module (k:K ring) {i:num | i < 2}`;
                   `rb:E->(num->K)->num->K`]
      PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET; principal_crossed_homomorphisms;
                    FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:num->K`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:E->num->K) w =
    group_div (FST(free_module (k:K ring) {i:num | i < 2}))
      ((rb:E->(num->K)->num->K) w x) x`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN ASM_REWRITE_TAC[RESTRICTION; group_div]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(rb:E->(num->K)->num->K) w x IN
    group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(rb:E->(num->K)->num->K) w ((f:E->num->K) w) = f w`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[group_div; GROUP_INV] THEN
    REWRITE_TAC[GSYM group_div] THEN
    SUBGOAL_THEN `ring_of_num (k:K ring) 2 IN ring_carrier k` ASSUME_TAC THENL
     [REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
    W(fun (asl,w) ->
      let l,r = dest_eq w in
      MP_TAC(ISPECL [`k:K ring`; l; r] FREE_MODULE_2_EQ)) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
    MP_TAC(ISPECL [`k:K ring`; `x:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
    MP_TAC(ISPECL [`k:K ring`; `(rb:E->(num->K)->num->K) w x`]
      FREE_MODULE_2_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `G:E group`;
                 `free_module (k:K ring) {i:num | i < 2}`;
                 `rb:E->(num->K)->num->K`; `f:E->num->K`; `w:E`;
                 `q EXP a`] CROSSED_HOMOMORPHISM_POW_FIXED_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(f:E->num->K) (group_pow G w (q EXP a)) =
    group_id(FST(free_module (k:K ring) {i:num | i < 2}))`
  SUBST1_TAC THENL
   [EXPAND_TAC "f" THEN ASM_SIMP_TAC[RESTRICTION; GROUP_POW; GROUP_MUL_RINV];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SYM) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_div (FST(free_module (k:K ring) {i:num | i < 2}))
      ((rb:E->(num->K)->num->K) w x) x =
    group_id(FST(free_module k {i | i < 2}))` MP_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[PAIR]
      (ISPECL [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < 2})`;
               `SND(free_module (k:K ring) {i:num | i < 2})`]
         FIELD_MODULE_POW_EXP_EQ_ID)) THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `a:num`] THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN FREE_MODULE_2_CARRIER_TAC;
    ASM_SIMP_TAC[GROUP_DIV_EQ_ID]]);;

let CONTINUOUS_CROSSED_HOMOMORPHISM_LEVEL = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B)
    (N:C group#(A->C->C)) (actn:K->C->C) c.
        profinite_group G top /\ discrete_group_module r G top N actn /\
        FINITE(group_carrier(FST N)) /\ group_module r G M act /\
        c IN continuous_crossed_homomorphisms G top M act
        ==> ?U. U normal_subgroup_of G /\ open_in top U /\
                (!g x. g IN U /\ x IN group_carrier(FST N) ==> actn g x = x) /\
                (!g. g IN U ==> c g = group_id(FST M))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [profinite_group]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
              [topological_group]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
              [discrete_group_module]) THEN
  FIRST_ASSUM(MP_TAC o last o CONJUNCTS o GEN_REWRITE_RULE I
              [profinite_group]) THEN
  DISCH_THEN(MP_TAC o SPEC
   `{g | g IN group_carrier G /\
         (c:K->B) g = group_id(FST(M:B group#(A->B->B)))} INTER
    INTERS (IMAGE (\x. group_stabilizer G (actn:K->C->C) x)
                  (group_carrier(FST(N:C group#(A->C->C)))))`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`c:K->B`; `top:K topology`;
                       `discrete_topology
                          (group_carrier(FST(M:B group#(A->B->B))))`;
                       `{group_id(FST(M:B group#(A->B->B)))}`]
          OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[OPEN_IN_DISCRETE_TOPOLOGY; SING_SUBSET; GROUP_ID] THEN
          ASM_MESON_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM];
          ASM_REWRITE_TAC[IN_SING]];
        MATCH_MP_TAC OPEN_IN_INTERS THEN
        ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE] THEN
        REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
        EXISTS_TAC `group_id(FST(N:C group#(A->C->C)))` THEN
        REWRITE_TAC[GROUP_ID]];
      REWRITE_TAC[IN_INTER; IN_INTERS; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      REWRITE_TAC[group_stabilizer; IN_ELIM_THM; GROUP_ID] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CROSSED_HOMOMORPHISM_ID THEN
        MAP_EVERY EXISTS_TAC [`r:A ring`; `act:K->B->B`] THEN
        ASM_MESON_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM];
        FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
        ASM_SIMP_TAC[]]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `U:K->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; IN_INTER; IN_INTERS; FORALL_IN_IMAGE;
                                group_stabilizer; IN_ELIM_THM]) THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Unipotent tangent cocycles are coboundaries on inertia.                   *)
(* ------------------------------------------------------------------------- *)

let UNIPOTENT_CROSSED_HOMOMORPHISM_INERTIA = prove
 (`!(k:K ring) (Gv:E group) topv rb Iv frob q c.
        field k /\ FINITE(ring_carrier k) /\ ~(ring_char k divides 2) /\
        ~(ring_char k divides q) /\
        profinite_group Gv topv /\
        discrete_group_module k Gv topv (free_module k {i:num | i < 2}) rb /\
        Iv subgroup_of Gv /\
        tame_local_structure (Gv,topv) Iv frob q /\
        (!g. g IN Iv
             ==> module_trace k (free_module k {i | i < 2}) (rb g) =
                 ring_of_num k 2 /\
                 module_det k (free_module k {i | i < 2}) (rb g) = ring_1 k) /\
        ~(!g x. g IN Iv /\ x IN group_carrier(FST(free_module k {i | i < 2}))
                ==> rb g x = x) /\
        c IN continuous_crossed_homomorphisms Gv topv
               (hom_module k (free_module k {i | i < 2},
                              free_module k {i | i < 2}))
               (hom_module_action Gv (free_module k {i | i < 2}) rb rb) /\
        (!g. g IN Iv
             ==> module_trace k (free_module k {i | i < 2}) (c g) =
                 ring_0 k /\
                 module_trace k (free_module k {i | i < 2}) (c g o rb g) =
                 ring_0 k)
        ==> ?m. m IN group_carrier(FST(hom_module k
                       (free_module k {i | i < 2},free_module k
                        {i | i < 2}))) /\
                module_trace k (free_module k {i | i < 2}) m = ring_0 k /\
                !g. g IN Iv
                    ==> c g =
                        group_mul (FST(hom_module k
                          (free_module k {i | i < 2},free_module k
                           {i | i < 2})))
                          (hom_module_action Gv (free_module k {i | i < 2})
                             rb rb g m)
                          (group_inv (FST(hom_module k
                             (free_module k {i | i < 2},
                              free_module k {i | i < 2}))) m)`,
  let FM_1_SMUL = prove
   (`!(k:K ring) x.
          x IN group_carrier(FST(free_module k {i:num | i < 2}))
          ==> SND(free_module k {i | i < 2}) (ring_1 k) x = x`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < 2})`;
                   `SND(free_module (k:K ring) {i:num | i < 2})`]
      MODULE_1_SMUL) THEN
    REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[])
  and HM_GEN = REWRITE_RULE[MODULE_FREE_MODULE] (ISPECL
    [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
     `free_module (k:K ring) {i:num | i < 2}`] HOM_MODULE_GEN)
  and fm_t = `free_module (k:K ring) {i:num | i < 2}`
  and hm_t = `hom_module (k:K ring)
                (free_module k {i:num | i < 2},free_module k {i | i < 2})`
  and act_t = `hom_module_action (Gv:E group) (free_module (k:K ring)
                 {i:num | i < 2}) (rb:E->(num->K)->num->K) rb` in
  let is_rbmod th = aconv (concl th) `group_module (k:K ring) (Gv:E group)
                      (free_module k {i:num | i < 2})
                        (rb:E->(num->K)->num->K)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [discrete_group_module]) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                [profinite_group]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_HOM_MODULE o W CONJ o
      check is_rbmod) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_module] o check is_rbmod) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_module] o check is_rbmod) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
      check is_rbmod) THEN
    ASSUME_TAC(CONJUNCT1 HM_GEN) THEN
    SUBGOAL_THEN
     `(c:E->(num->K)->num->K) IN crossed_homomorphisms Gv
        (hom_module k (free_module k {i:num | i < 2},free_module k {i | i < 2}))
        (hom_module_action Gv (free_module (k:K ring) {i | i < 2}) rb rb)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(c:E->(num->K)->num->K) IN continuous_crossed_homomorphisms Gv topv
          (hom_module k (free_module k {i:num | i < 2},
                         free_module k {i | i < 2}))
          (hom_module_action Gv (free_module (k:K ring) {i | i < 2})
           rb rb)` THEN
      SIMP_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(Iv:E->bool) SUBSET group_carrier Gv` ASSUME_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `Gv:E group`; `topv:E topology`; hm_t; act_t;
                   fm_t; `rb:E->(num->K)->num->K`; `c:E->(num->K)->num->K`]
      CONTINUOUS_CROSSED_HOMOMORPHISM_LEVEL) THEN
    ASM_SIMP_TAC[FINITE_FREE_MODULE; FINITE_NUMSEG_LT] THEN
    DISCH_THEN(X_CHOOSE_THEN `U:E->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `U:E->bool` o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [tame_local_structure]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:E` (X_CHOOSE_THEN `W:E->bool`
      STRIP_ASSUME_TAC) o CONJUNCT2) THEN
  SUBGOAL_THEN `(t:E) IN group_carrier Gv /\ (W:E->bool) SUBSET
                group_carrier Gv`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `(Iv:E->bool) SUBSET group_carrier Gv` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
        MATCH_MP_TAC NORMAL_SUBGROUP_IMP_SUBGROUP THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `!w x. w IN W /\
            x IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
            ==> (rb:E->(num->K)->num->K) w x = x`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`w:E`; `x:num->K`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(w:E) IN group_carrier Gv` ASSUME_TAC THENL
       [UNDISCH_TAC `(W:E->bool) SUBSET group_carrier Gv` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:K ring`; `Gv:E group`; fm_t; `rb:E->(num->K)->num->K`;
                     `Iv:E->bool`; `U:E->bool`]
        GROUP_MODULE_SUBGROUP_GENERATED_UNION_FIXED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `w:E`) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `(W:E->bool) SUBSET
                     group_carrier(subgroup_generated Gv (Iv UNION U))` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `i:E` STRIP_ASSUME_TAC)] THEN
      FIRST_ASSUM(MP_TAC o SPEC `w:E` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `q EXP a`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `a:num`)] THEN
      MP_TAC(ISPECL [`k:K ring`; `Gv:E group`; `rb:E->(num->K)->num->K`;
                     `w:E`; `q:num`; `a:num`]
        GROUP_MODULE_2_UNIPOTENT_POW_FIXED) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [X_GEN_TAC `y:num->K` THEN DISCH_TAC THEN
          SUBGOAL_THEN `(i:E) IN group_carrier Gv` ASSUME_TAC THENL
           [UNDISCH_TAC `(Iv:E->bool) SUBSET group_carrier Gv` THEN
            REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `(rb:E->(num->K)->num->K) w y IN
            group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
          ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
          ASM_SIMP_TAC[] THEN
          MP_TAC(ISPECL [`k:K ring`; `(rb:E->(num->K)->num->K) i`; `y:num->K`]
            FREE_MODULE_2_CAYLEY_HAMILTON) THEN
          ASM_SIMP_TAC[FM_1_SMUL];
          REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `!w f. w IN W /\
            f IN group_carrier(FST(hom_module (k:K ring)
                   (free_module k {i:num | i < 2},free_module k {i | i < 2})))
            ==> hom_module_action Gv (free_module k {i | i < 2})
                  (rb:E->(num->K)->num->K) rb w f = f`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`w:E`; `f:(num->K)->num->K`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(w:E) IN group_carrier Gv` ASSUME_TAC THENL
       [UNDISCH_TAC `(W:E->bool) SUBSET group_carrier Gv` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:K ring`; `Gv:E group`; fm_t; `rb:E->(num->K)->num->K`;
                     `w:E`; `f:(num->K)->num->K`] HOM_MODULE_ACTION_FIXED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(f:(num->K)->num->K) x IN
        group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `(f:(num->K)->num->K) IN group_carrier(FST(hom_module (k:K ring)
            (free_module k {i:num | i < 2},free_module k {i | i < 2})))` THEN
        REWRITE_TAC[CONJUNCT1(CONJUNCT2 HM_GEN); IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
          CONJUNCT2) THEN
        REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `!w. w IN W
          ==> (c:E->(num->K)->num->K) w =
              group_id(FST(hom_module (k:K ring)
                (free_module k {i:num | i < 2},free_module k {i | i < 2})))`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:E` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(w:E) IN group_carrier Gv` ASSUME_TAC THENL
       [UNDISCH_TAC `(W:E->bool) SUBSET group_carrier Gv` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC `w:E` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `q EXP a`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `a:num`)] THEN
      MP_TAC(ISPECL [`k:K ring`; `Gv:E group`; hm_t; act_t;
                     `c:E->(num->K)->num->K`; `w:E`; `q EXP a`]
        CROSSED_HOMOMORPHISM_POW_FIXED) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
      SUBGOAL_THEN
       `group_pow (FST(hom_module (k:K ring)
          (free_module k {i:num | i < 2},free_module k {i | i < 2})))
          ((c:E->(num->K)->num->K) w) (q EXP a) =
        group_id(FST(hom_module (k:K ring)
          (free_module k {i:num | i < 2},free_module k {i | i < 2})))`
      ASSUME_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC(REWRITE_RULE[PAIR]
        (ISPECL [`k:K ring`; `FST(hom_module (k:K ring)
                    (free_module k {i:num | i < 2},free_module k {i | i < 2}))`;
                 `SND(hom_module (k:K ring)
                    (free_module k {i:num | i < 2},free_module k {i | i < 2}))`]
           FIELD_MODULE_POW_EXP_EQ_ID)) THEN
      MAP_EVERY EXISTS_TAC [`q:num`; `a:num`] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
        REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] o check (fun th ->
          aconv (concl th) `(c:E->(num->K)->num->K) IN crossed_homomorphisms Gv
            (hom_module k (free_module k {i:num | i < 2},
                           free_module k {i | i < 2}))
            (hom_module_action Gv (free_module (k:K ring) {i | i < 2})
               rb rb)`)) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `~(!x. x IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
            ==> (rb:E->(num->K)->num->K) t x = x)`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN
       `!n x. x IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
              ==> (rb:E->(num->K)->num->K) (group_pow Gv t n) x = x`
      ASSUME_TAC THENL
       [INDUCT_TAC THEN REWRITE_TAC[group_pow] THEN ASM_SIMP_TAC[GROUP_POW];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_neg(concl th) && is_forall(rand(concl th)) &&
        can (find_term ((=) `Iv:E->bool`)) (concl th))) THEN
      REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`j:E`; `x:num->K`] THEN
      STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `j:E` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `group_pow (Gv:E group) t a`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `a:num`)] THEN
      SUBGOAL_THEN `(j:E) IN group_carrier Gv` ASSUME_TAC THENL
       [UNDISCH_TAC `(Iv:E->bool) SUBSET group_carrier Gv` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `j = group_mul Gv (group_pow Gv t a)
              (group_mul Gv (group_inv Gv (group_pow Gv t a)) (j:E))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_POW; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_LID];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul Gv (group_inv Gv (group_pow Gv t a)) (j:E) IN
        group_carrier Gv`
      ASSUME_TAC THENL
      [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_POW];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `!x. x IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))
          ==> (rb:E->(num->K)->num->K) (group_inv Gv t) x =
              group_div (FST(free_module k {i | i < 2}))
                (SND(free_module k {i | i < 2}) (ring_of_num k 2) x) (rb t x)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
      ABBREV_TAC `y = (rb:E->(num->K)->num->K) (group_inv Gv t) x` THEN
      SUBGOAL_THEN
       `(y:num->K) IN group_carrier(FST(free_module (k:K ring)
                                        {i:num | i < 2}))`
      ASSUME_TAC THENL
      [EXPAND_TAC "y" THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      SUBGOAL_THEN `(rb:E->(num->K)->num->K) t y = x` ASSUME_TAC THENL
       [EXPAND_TAC "y" THEN MATCH_MP_TAC GROUP_ACTION_RINV THEN
        EXISTS_TAC `group_carrier(FST(free_module (k:K ring)
                                      {i:num | i < 2}))` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(rb:E->(num->K)->num->K) t x IN
        group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:K ring`; `(rb:E->(num->K)->num->K) t`; `y:num->K`]
        FREE_MODULE_2_CAYLEY_HAMILTON) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FM_1_SMUL] THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_of_num (k:K ring) 2 IN ring_carrier k` ASSUME_TAC THENL
       [REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
      W(fun (asl,w) ->
        let l,r = dest_eq w in
        MP_TAC(ISPECL [`k:K ring`; l; r] FREE_MODULE_2_EQ)) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
      MP_TAC(ISPECL [`k:K ring`; `x:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
      MP_TAC(ISPECL [`k:K ring`; `y:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `(c:E->(num->K)->num->K) t IN
      group_carrier(FST(hom_module (k:K ring)
        (free_module k {i:num | i < 2},free_module k {i | i < 2})))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
        REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] o check (fun th ->
          aconv (concl th) `(c:E->(num->K)->num->K) IN crossed_homomorphisms Gv
            (hom_module k (free_module k {i:num | i < 2},
                           free_module k {i | i < 2}))
            (hom_module_action Gv (free_module (k:K ring) {i | i < 2})
               rb rb)`)) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `(rb:E->(num->K)->num->K) t`;
                   `(c:E->(num->K)->num->K) t`]
      FREE_MODULE_2_UNIPOTENT_COBOUNDARY) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      UNDISCH_TAC
       `(c:E->(num->K)->num->K) t IN
        group_carrier(FST(hom_module (k:K ring)
          (free_module k {i:num | i < 2},free_module k {i | i < 2})))` THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 HM_GEN); IN_ELIM_THM] THEN SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `m0:(num->K)->num->K` STRIP_ASSUME_TAC)] THEN
  ABBREV_TAC
     `m = RESTRICTION
      (group_carrier(FST(free_module (k:K ring) {i:num | i < 2})))
            (m0:(num->K)->num->K)` THEN
  SUBGOAL_THEN
     `(m:(num->K)->num->K) IN group_carrier(FST(hom_module (k:K ring)
        (free_module k {i:num | i < 2},free_module k {i | i < 2})))`
    ASSUME_TAC THENL
     [REWRITE_TAC[CONJUNCT1(CONJUNCT2 HM_GEN); IN_ELIM_THM] THEN
      EXPAND_TAC "m" THEN REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_RESTRICTION_GEN; MODULE_FREE_MODULE];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `module_trace (k:K ring) (free_module k {i:num | i < 2}) m = ring_0 k`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `module_homomorphism (k:K ring)
          (free_module k {i:num | i < 2},free_module k {i | i < 2}) m`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `(m:(num->K)->num->K) IN group_carrier(FST(hom_module (k:K ring)
            (free_module k {i:num | i < 2},free_module k {i | i < 2})))` THEN
        REWRITE_TAC[CONJUNCT1(CONJUNCT2 HM_GEN); IN_ELIM_THM] THEN SIMP_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(fun th ->
        if aconv (concl th) `module_trace (k:K ring)
             (free_module k {i:num | i < 2}) m0 = ring_0 k`
        then SUBST1_TAC(SYM th) else NO_TAC) THEN
      ASM_SIMP_TAC[FREE_MODULE_TRACE; FINITE_NUMSEG_LT] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN EXPAND_TAC "m" THEN
      ASM_SIMP_TAC[RESTRICTION; FREE_MODULE_2_CLOSED];
      ALL_TAC] THEN
  ABBREV_TAC
     `d = RESTRICTION (group_carrier Gv)
            (\g. group_mul (FST(hom_module (k:K ring)
                   (free_module k {i:num | i < 2},free_module k {i | i < 2})))
                 (hom_module_action Gv (free_module k {i | i < 2})
                    (rb:E->(num->K)->num->K) rb g m)
                 (group_inv (FST(hom_module k
                   (free_module k {i | i < 2},free_module k
                    {i | i < 2}))) m))` THEN
  SUBGOAL_THEN
     `(d:E->(num->K)->num->K) IN crossed_homomorphisms Gv
        (hom_module k (free_module k {i:num | i < 2},free_module k {i | i < 2}))
        (hom_module_action Gv (free_module (k:K ring) {i | i < 2}) rb rb)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; `Gv:E group`; hm_t; act_t]
        PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET; principal_crossed_homomorphisms;
                      FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `m:(num->K)->num->K`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN `(c:E->(num->K)->num->K) t = d t` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      MATCH_MP_TAC EXTENSIONAL_EQ THEN
      EXISTS_TAC `group_carrier(FST(free_module (k:K ring)
                                    {i:num | i < 2}))` THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 HM_GEN)); HOM_MODULE_INV] THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
       [UNDISCH_TAC
         `(c:E->(num->K)->num->K) t IN
          group_carrier(FST(hom_module (k:K ring)
            (free_module k {i:num | i < 2},free_module k {i | i < 2})))` THEN
        REWRITE_TAC[CONJUNCT1(CONJUNCT2 HM_GEN); IN_ELIM_THM] THEN SIMP_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; hom_module_action] THEN
      SUBGOAL_THEN
       `(rb:E->(num->K)->num->K) (group_inv Gv t) x IN
        group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
      ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      EXPAND_TAC "m" THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[group_div];
      ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `Gv:E group`; hm_t; act_t;
                   `c:E->(num->K)->num->K`; `d:E->(num->K)->num->K`;
                   `(t:E) INSERT W`]
      CROSSED_HOMOMORPHISMS_EQ_SUBGROUP_GENERATED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_INSERT] THEN X_GEN_TAC `g:E` THEN
      DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "d" THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GROUP_MUL_RINV THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
  EXISTS_TAC `m:(num->K)->num->K` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:E` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(j:E) IN group_carrier Gv` ASSUME_TAC THENL
     [UNDISCH_TAC `(Iv:E->bool) SUBSET group_carrier Gv` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(c:E->(num->K)->num->K) j = d j` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `j:E` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `group_pow (Gv:E group) t a`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `a:num`)] THEN
      SUBGOAL_THEN
       `j = group_mul Gv (group_pow Gv t a)
              (group_mul Gv (group_inv Gv (group_pow Gv t a)) (j:E))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_POW; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_LID];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`Gv:E group`; `(t:E) INSERT W`]
        SUBGROUP_SUBGROUP_GENERATED) THEN
      REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_POW THEN
        REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED];
        ALL_TAC] THEN
      MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
      ASM_REWRITE_TAC[INSERT_SUBSET; IN_INSERT];
      EXPAND_TAC "d" THEN ASM_REWRITE_TAC[RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* The unipotent local condition at q, in the clause form of                 *)
(* TAYLOR_WILES_TANGENT_SPACE_Q, with Lt = H^1_ur(Gv, ad^0).                 *)
(* ------------------------------------------------------------------------- *)

let UNIPOTENT_LOCAL_CONDITION = prove
 (`!(k:K ring) (Gv:E group) topv rb (l:L ring) (pl:L->K) Iv frob q s p.
        field k /\ FINITE(ring_carrier k) /\ ~(ring_char k divides 2) /\
        ~(ring_char k divides q) /\
        profinite_group Gv topv /\
        discrete_group_module k Gv topv (free_module k {i:num | i < 2}) rb /\
        residue_map (l,k) pl /\
        Iv normal_subgroup_of Gv /\ closed_in topv Iv /\
        procyclic_presentation (quotient_group Gv Iv)
          (quotient_topology (topv,right_coset Gv Iv)) s p /\
        tame_local_structure (Gv,topv) Iv frob q /\
        (!g. g IN Iv
             ==> module_charpoly k (free_module k {i | i < 2}) (rb g) =
                 poly_pow k (poly_sub k (poly_var k one)
                                        (poly_const k (ring_1 k))) 2) /\
        ~(!g x. g IN Iv /\ x IN group_carrier(FST(free_module k {i | i < 2}))
                ==> rb g x = x)
        ==> lift_condition_strict Gv 2 k rb (l,pl)
              (\(x:(K#K)ring#(L->K#K)#(K#K->K)) (rho:E->(num->K#K)->num->K#K).
                 unipotent_condition 2 Iv x rho /\
                 kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
                   x rho) /\
            submodule k
              (product_module (group_carrier Gv)
                 (\g. hom_module k (free_module k {i | i < 2},
                                    free_module k {i | i < 2})))
              (condition_cocycles Gv 2 k rb pl
                 (\(x:(K#K)ring#(L->K#K)#(K#K->K))
                   (rho:E->(num->K#K)->num->K#K).
                    unipotent_condition 2 Iv x rho /\
                    kernel_condition Gv 2
                      {h | h subgroup_of Gv /\ open_in topv h} x rho)) /\
            principal_crossed_homomorphisms Gv
              (hom_module k (free_module k {i | i < 2},
                             free_module k {i | i < 2}))
              (hom_module_action Gv (free_module k {i | i < 2}) rb rb)
            SUBSET
            condition_cocycles Gv 2 k rb pl
              (\(x:(K#K)ring#(L->K#K)#(K#K->K))
                (rho:E->(num->K#K)->num->K#K).
                 unipotent_condition 2 Iv x rho /\
                 kernel_condition Gv 2
                   {h | h subgroup_of Gv /\ open_in topv h} x rho) /\
            condition_cocycles Gv 2 k rb pl
              (\(x:(K#K)ring#(L->K#K)#(K#K->K))
                (rho:E->(num->K#K)->num->K#K).
                 unipotent_condition 2 Iv x rho /\
                 kernel_condition Gv 2
                   {h | h subgroup_of Gv /\ open_in topv h} x rho)
            SUBSET
            continuous_crossed_homomorphisms Gv topv
              (hom_module k (free_module k {i | i < 2},
                             free_module k {i | i < 2}))
              (hom_module_action Gv (free_module k {i | i < 2}) rb rb) /\
            ?Lt. submodule k (group_continuous_cohomology Gv topv
                   (trace_zero_module k (free_module k {i | i < 2}))
                   (hom_module_action Gv (free_module k {i | i < 2}) rb rb) 1)
                   Lt /\
                 module_dimension k
                   (subgroup_generated
                      (FST(group_continuous_cohomology Gv topv
                        (trace_zero_module k (free_module k {i | i < 2}))
                        (hom_module_action Gv (free_module k {i | i < 2})
                           rb rb) 1)) Lt,
                    SND(group_continuous_cohomology Gv topv
                        (trace_zero_module k (free_module k {i | i < 2}))
                        (hom_module_action Gv (free_module k {i | i < 2})
                           rb rb) 1)) <=
                 module_dimension k
                   (group_continuous_cohomology Gv topv
                     (trace_zero_module k (free_module k {i | i < 2}))
                     (hom_module_action Gv (free_module k {i | i < 2}) rb rb)
                     0) /\
                 {right_coset
                   (subgroup_generated
                    (FST(group_cochains Gv
                         (trace_zero_module k (free_module k {i | i < 2})) 1))
                      (group_continuous_cocycles Gv topv
                       (trace_zero_module k (free_module k {i | i < 2}))
                         (hom_module_action Gv (free_module k {i | i < 2})
                            rb rb) 1))
                   (group_continuous_coboundaries Gv topv
                    (trace_zero_module k (free_module k {i | i < 2}))
                      (hom_module_action Gv (free_module k {i | i < 2})
                         rb rb) 1)
                   (RESTRICTION (group_tuples Gv 1) (\t. c(t 0))) |c|
                  c IN {d | d IN condition_cocycles Gv 2 k rb pl
                              (\(x:(K#K)ring#(L->K#K)#(K#K->K))
                                (rho:E->(num->K#K)->num->K#K).
                                 unipotent_condition 2 Iv x rho /\
                                 kernel_condition Gv 2
                                   {h | h subgroup_of Gv /\ open_in topv h}
                                   x rho) /\
                            !g. g IN group_carrier Gv
                                ==> module_trace k
                                      (free_module k {i | i < 2}) (d g) =
                                    ring_0 k}}
                 SUBSET Lt`,
  let uKK = `unipotent_condition 2 (Iv:E->bool):
             (K#K)ring#(L->K#K)#(K#K->K)->(E->(num->K#K)->num->K#K)->bool`
  and uKN = `unipotent_condition 2 (Iv:E->bool):
             (K#(num->K))ring#(L->K#(num->K))#(K#(num->K)->K)->
             (E->(num->K#(num->K))->num->K#(num->K))->bool`
  and kKK = `kernel_condition (Gv:E group) 2
               {h | h subgroup_of Gv /\ open_in (topv:E topology) h}:
             (K#K)ring#(L->K#K)#(K#K->K)->(E->(num->K#K)->num->K#K)->bool`
  and kKN = `kernel_condition (Gv:E group) 2
               {h | h subgroup_of Gv /\ open_in (topv:E topology) h}:
             (K#(num->K))ring#(L->K#(num->K))#(K#(num->K)->K)->
             (E->(num->K#(num->K))->num->K#(num->K))->bool`
  and ad_t = `trace_zero_module (k:K ring) (free_module k {i:num | i < 2})`
  and act_t = `hom_module_action (Gv:E group) (free_module (k:K ring)
                 {i:num | i < 2}) (rb:E->(num->K)->num->K) rb` in
  let conjc q1 q2 =
    let x,rho = match dest_type(type_of q1) with
        "fun",[a;b] -> mk_var("x",a), mk_var("rho",fst(dest_fun_ty b))
      | _ -> failwith "conjc" in
    list_mk_abs([x;rho], mk_conj(list_mk_comb(q1,[x;rho]),
                                 list_mk_comb(q2,[x;rho]))) in
  let UNIP_AXIOM_TAC : tactic =
    FIRST [MATCH_MP_TAC UNIPOTENT_CONDITION_STRICT;
           MATCH_MP_TAC UNIPOTENT_CONDITION_RESIDUE_FIELD;
           MATCH_MP_TAC UNIPOTENT_CONDITION_JOINT;
           MATCH_MP_TAC UNIPOTENT_CONDITION_PUSHFORWARD] THEN
    ASM_REWRITE_TAC[]
  and KERNEL_AXIOM_TAC : tactic =
    FIRST [MATCH_ACCEPT_TAC KERNEL_CONDITION_STRICT;
           MATCH_MP_TAC KERNEL_CONDITION_JOINT;
           MATCH_MP_TAC KERNEL_CONDITION_RESIDUE_FIELD;
           MATCH_MP_TAC KERNEL_CONDITION_PUSHFORWARD] THEN
    ASM_REWRITE_TAC[] in
  let ABEL_DIV_DIV = prove
   (`!G x y:A. abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
               ==> group_div G x (group_div G x y) = y`,
    REWRITE_TAC[abelian_group] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[group_div; GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`y:A`; `group_inv G x:A`]) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID]) in
  let is_ad_gmod th =
    (try fst(dest_const(fst(strip_comb(concl th)))) = "discrete_group_module"
     with Failure _ -> false) &&
    can (find_term (fun t -> try fst(dest_const t) = "trace_zero_module"
                              with Failure _ -> false)) (concl th) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [discrete_group_module]) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
                [profinite_group]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
    SUBGOAL_THEN `(Iv:E->bool) SUBSET group_carrier Gv` ASSUME_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_module] o check (fun th ->
        aconv (concl th) `group_module (k:K ring) (Gv:E group)
                      (free_module k {i:num | i < 2})
                        (rb:E->(num->K)->num->K)`)) THEN
  SUBGOAL_THEN
     `!g. g IN Iv
          ==> module_trace (k:K ring) (free_module k {i:num | i < 2})
                ((rb:E->(num->K)->num->K) g) = ring_of_num k 2 /\
              module_det k (free_module k {i | i < 2}) (rb g) = ring_1 k`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:E` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `(rb:E->(num->K)->num->K) g`]
        MODULE_CHARPOLY_UNIPOTENT_2) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
        UNDISCH_TAC `(Iv:E->bool) SUBSET group_carrier Gv` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `kernel_filter (Gv:E group) {h | h subgroup_of Gv /\ open_in topv h} /\
      lift_kernel Gv 2 (k:K ring) (rb:E->(num->K)->num->K) IN
      {h | h subgroup_of Gv /\ open_in topv h}`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[KERNEL_FILTER_OPEN_SUBGROUPS] THEN
      MP_TAC(ISPECL [`Gv:E group`; `topv:E topology`; `2`; `k:K ring`;
                     `rb:E->(num->K)->num->K`; `{}:num->bool`;
                     `(\v g. ARB):num->E->(num->K)->num->K`]
        CONTINUOUS_DEFORMATIONS_HULL_HYPOTHESES) THEN
      ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN SIMP_TAC[];
      ALL_TAC] THEN
  MP_TAC(ISPECL [`Gv:E group`; `topv:E topology`; `2`; `k:K ring`;
                   `rb:E->(num->K)->num->K`; `l:L ring`; `pl:L->K`; uKK; uKN]
      CONDITION_COCYCLES_CONTINUOUS_SUBGROUP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN UNIP_AXIOM_TAC;
      STRIP_TAC] THEN
  MP_TAC(ISPECL [`Gv:E group`; `2`; `k:K ring`;
                   `rb:E->(num->K)->num->K`; `l:L ring`; `pl:L->K`;
                   conjc uKK kKK; conjc uKN kKN]
      DEFORMATION_CONDITION_TANGENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      (FIRST [MATCH_MP_TAC LIFT_CONDITION_STRICT_CONJ;
              MATCH_MP_TAC LIFT_CONDITION_JOINT_CONJ;
              MATCH_MP_TAC LIFT_CONDITION_RESIDUE_FIELD_CONJ;
              MATCH_MP_TAC LIFT_CONDITION_PUSHFORWARD_CONJ] THEN
       REWRITE_TAC[ETA_AX] THEN
       CONJ_TAC THENL [UNIP_AXIOM_TAC; KERNEL_AXIOM_TAC]);
      STRIP_TAC] THEN
  CONJ_TAC THENL
     [MATCH_MP_TAC LIFT_CONDITION_STRICT_CONJ THEN REWRITE_TAC[ETA_AX] THEN
      CONJ_TAC THENL [UNIP_AXIOM_TAC; KERNEL_AXIOM_TAC];
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`Gv:E group`; `topv:E topology`; `2`; `k:K ring`;
                   `rb:E->(num->K)->num->K`] TRACE_ZERO_ADJOINT_FREE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
     `group_carrier(FST(trace_zero_module (k:K ring)
                          (free_module k {i:num | i < 2}))) =
      {f | f IN group_carrier(FST(hom_module k (free_module k {i | i < 2},
                                               free_module k {i | i < 2}))) /\
           module_trace k (free_module k {i | i < 2}) f = ring_0 k}`
    ASSUME_TAC THENL
     [REWRITE_TAC[trace_zero_module] THEN
      MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
      UNDISCH_TAC
       `group_submodule (k:K ring) (Gv:E group)
          (hom_module k (free_module k {i:num | i < 2},
                         free_module k {i | i < 2}))
          (hom_module_action Gv (free_module k {i | i < 2})
             (rb:E->(num->K)->num->K) rb)
          {f | f IN group_carrier(FST(hom_module k
                      (free_module k {i | i < 2},free_module k {i | i < 2}))) /\
               module_trace k (free_module k {i | i < 2}) f = ring_0 k}` THEN
      REWRITE_TAC[group_submodule] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[PAIR] (ISPECL
       [`k:K ring`;
        `FST(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                    free_module k {i | i < 2}))`;
        `SND(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                    free_module k {i | i < 2}))`]
       SUBMODULE_IMP_SUBGROUP))) THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `FINITE(group_carrier(FST(trace_zero_module (k:K ring)
                                  (free_module k {i:num | i < 2}))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(FST(hom_module (k:K ring)
                    (free_module k {i:num | i < 2},free_module k {i | i < 2})))`
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_HOM_MODULE THEN
        ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITE_FREE_MODULE; FINITE_NUMSEG_LT];
        ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
      ALL_TAC] THEN
  EXISTS_TAC
     `group_unramified_cohomology Gv topv Iv
        (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
        (hom_module_action Gv (free_module k {i | i < 2})
           (rb:E->(num->K)->num->K) rb)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_GROUP_UNRAMIFIED_COHOMOLOGY THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; `Gv:E group`; `topv:E topology`; `Iv:E->bool`;
                     `s:E->bool`; `p:num->(E->bool)->int`;
                     `trace_zero_module (k:K ring)
                      (free_module k {i:num | i < 2})`;
                     `hom_module_action Gv (free_module (k:K ring)
                        {i:num | i < 2}) (rb:E->(num->K)->num->K) rb`]
        MODULE_DIMENSION_GROUP_UNRAMIFIED_COHOMOLOGY) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[LE_REFL];
      ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `Gv:E group`; `topv:E topology`;
                   `trace_zero_module (k:K ring)
                    (free_module k {i:num | i < 2})`;
                   `hom_module_action Gv (free_module (k:K ring)
                      {i:num | i < 2}) (rb:E->(num->K)->num->K) rb`;
                   `Iv:E->bool`] GROUP_UNRAMIFIED_COHOMOLOGY_1_CLASSES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `c:E->(num->K)->num->K` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN
  SUBGOAL_THEN
     `(c:E->(num->K)->num->K) IN continuous_crossed_homomorphisms Gv topv
        (hom_module k (free_module k {i:num | i < 2},free_module k {i | i < 2}))
        (hom_module_action Gv (free_module (k:K ring) {i | i < 2}) rb rb)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        let c = concl th in
        is_comb c && is_comb(rator c) &&
        (try fst(dest_const(rator(rator c))) = "SUBSET" with Failure
         _ -> false) &&
        can (find_term (fun t -> try fst(dest_const t) =
              "continuous_crossed_homomorphisms" with Failure _ -> false))
            (rand c) &&
        can (find_term (fun t -> try fst(dest_const t) = "kernel_condition"
              with Failure _ -> false)) (lhand c))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `!g. g IN Iv
          ==> module_trace (k:K ring) (free_module k {i:num | i < 2})
                ((c:E->(num->K)->num->K) g) = ring_0 k /\
              module_trace k (free_module k {i | i < 2})
                (c g o (rb:E->(num->K)->num->K) g) = ring_0 k`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`Gv:E group`; `k:K ring`; `rb:E->(num->K)->num->K`;
                     `pl:L->K`; `Iv:E->bool`] UNIPOTENT_CONDITION_COCYCLES) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o AP_TERM `(IN) (c:E->(num->K)->num->K)`) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MATCH_MP_TAC(TAUT `p ==> (p <=> q /\ r) ==> r`) THEN
      UNDISCH_TAC
       `(c:E->(num->K)->num->K) IN condition_cocycles Gv 2 k rb (pl:L->K)
          (\(x:(K#K)ring#(L->K#K)#(K#K->K)) (rho:E->(num->K#K)->num->K#K).
             unipotent_condition 2 Iv x rho /\
             kernel_condition Gv 2 {h | h subgroup_of Gv /\ open_in topv h}
               x rho)` THEN
      REWRITE_TAC[condition_cocycles; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `Gv:E group`; `topv:E topology`;
                   `rb:E->(num->K)->num->K`; `Iv:E->bool`; `frob:E`; `q:num`;
                   `c:E->(num->K)->num->K`]
      UNIPOTENT_CROSSED_HOMOMORPHISM_INERTIA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:(num->K)->num->K` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
     `d = RESTRICTION (group_carrier Gv)
            (\g. group_mul (FST(trace_zero_module (k:K ring)
                                  (free_module k {i:num | i < 2})))
                   (hom_module_action Gv (free_module k {i | i < 2})
                      (rb:E->(num->K)->num->K) rb g m)
                   (group_inv (FST(trace_zero_module k
                                     (free_module k {i | i < 2}))) m))` THEN
  SUBGOAL_THEN
     `(m:(num->K)->num->K) IN group_carrier(FST(trace_zero_module (k:K ring)
                                  (free_module k {i:num | i < 2})))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
     `(d:E->(num->K)->num->K) IN principal_crossed_homomorphisms Gv
        (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
        (hom_module_action Gv (free_module k {i | i < 2}) rb rb)`
    ASSUME_TAC THENL
     [REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
      EXISTS_TAC `m:(num->K)->num->K` THEN EXPAND_TAC "d" THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `(c:E->(num->K)->num->K) IN continuous_crossed_homomorphisms Gv topv
        (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
        (hom_module_action Gv (free_module k {i | i < 2}) rb rb) /\
      (d:E->(num->K)->num->K) IN continuous_crossed_homomorphisms Gv topv
        (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
        (hom_module_action Gv (free_module k {i | i < 2}) rb rb)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(fun th ->
          let vs,bod = strip_forall(concl th) in
          if length vs = 1 && is_iff bod &&
             can (find_term (fun t -> try fst(dest_const t) =
                             "trace_zero_module"
                                       with Failure _ -> false)) (lhand bod)
          then REWRITE_TAC[th] else NO_TAC) THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MP_TAC(ISPECL [`k:K ring`; `Gv:E group`; `topv:E topology`; ad_t;
                       act_t] PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS) THEN
        ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
  ABBREV_TAC
     `c' = group_div (FST(product_module (group_carrier (Gv:E group))
                      (\g. trace_zero_module (k:K ring)
                             (free_module k {i:num | i < 2}))))
             (c:E->(num->K)->num->K) d` THEN
  SUBGOAL_THEN
     `(c':E->(num->K)->num->K) IN continuous_crossed_homomorphisms Gv topv
        (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
        (hom_module_action Gv (free_module k {i | i < 2}) rb rb)`
    ASSUME_TAC THENL
     [EXPAND_TAC "c'" THEN MATCH_MP_TAC IN_SUBGROUP_DIV THEN
      CONJ_TAC THENL [ALL_TAC; CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
      MP_TAC(ISPECL [`k:K ring`; `Gv:E group`; `topv:E topology`; ad_t;
                     act_t] SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
        FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
          GEN_REWRITE_RULE I [discrete_group_module] o check (fun th ->
            can (find_term (fun t -> try fst(dest_const t) = "trace_zero_module"
                                      with Failure _ -> false)) (concl th) &&
            (try fst(dest_const(fst(strip_comb(concl th)))) =
                 "discrete_group_module" with Failure _ -> false)));
        DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
                   ONCE_REWRITE_RULE[GSYM PAIR]) THEN
        REWRITE_TAC[PAIR]];
      ALL_TAC] THEN
  SUBGOAL_THEN `!g. g IN Iv ==> (c:E->(num->K)->num->K) g = d g`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:E` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(g:E) IN group_carrier Gv` ASSUME_TAC THENL
       [UNDISCH_TAC `(Iv:E->bool) SUBSET group_carrier Gv` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      EXPAND_TAC "d" THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      REWRITE_TAC[trace_zero_module; SUBGROUP_GENERATED] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        let vs,bod = strip_forall(concl th) in
        length vs = 1 && is_imp bod &&
        can (find_term ((=) `Iv:E->bool`)) (lhand bod) &&
        can (find_term (fun t -> try fst(dest_const t) = "hom_module_action"
                                  with Failure _ -> false)) (rand bod))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `!g. g IN group_carrier Gv
          ==> (c':E->(num->K)->num->K) g =
              group_div (FST(trace_zero_module (k:K ring)
                               (free_module k {i:num | i < 2})))
                ((c:E->(num->K)->num->K) g) (d g)`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:E` THEN DISCH_TAC THEN EXPAND_TAC "c'" THEN
      REWRITE_TAC[product_module; FST; group_div; PRODUCT_GROUP;
                  RESTRICTION] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `group_module (k:K ring) (Gv:E group)
        (trace_zero_module k (free_module k {i:num | i < 2}))
        (hom_module_action Gv (free_module k {i | i < 2})
           (rb:E->(num->K)->num->K) rb)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [discrete_group_module] o check is_ad_gmod);
      ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `Gv:E group`; `topv:E topology`; ad_t; act_t;
                   `c':E->(num->K)->num->K`]
      CONTINUOUS_CROSSED_HOMOMORPHISM_COCYCLE_1) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `Gv:E group`; `topv:E topology`; ad_t; act_t;
                   `c:E->(num->K)->num->K`]
      CONTINUOUS_CROSSED_HOMOMORPHISM_COCYCLE_1) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  EXISTS_TAC `RESTRICTION (group_tuples Gv 1)
                  (\t:num->E. (c':E->(num->K)->num->K)(t 0))` THEN
    CONJ_TAC THENL
    [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `t:num->E` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      SUBGOAL_THEN `(t:num->E) 0 IN group_carrier Gv` ASSUME_TAC THENL
       [UNDISCH_TAC `(Iv:E->bool) SUBSET group_carrier Gv` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        let vs,bod = strip_forall(concl th) in
        if length vs = 1 && is_imp bod &&
           can (find_term ((=) `c':E->(num->K)->num->K`)) bod
        then MP_TAC(SPEC `(t:num->E) 0` th) else NO_TAC) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      FIRST_ASSUM(fun th ->
        let vs,bod = strip_forall(concl th) in
        if length vs = 1 && is_imp bod &&
           can (find_term ((=) `d:E->(num->K)->num->K`)) bod &&
           can (find_term ((=) `Iv:E->bool`)) bod &&
           not(can (find_term ((=) `c':E->(num->K)->num->K`)) bod)
        then MP_TAC(SPEC `(t:num->E) 0` th) else NO_TAC) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC GROUP_DIV_REFL THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT1 o
        REWRITE_RULE[continuous_crossed_homomorphisms; crossed_homomorphisms;
                     IN_ELIM_THM] o check (fun th ->
          aconv (concl th) `(d:E->(num->K)->num->K) IN
            continuous_crossed_homomorphisms Gv topv
              (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
              (hom_module_action Gv (free_module k {i | i < 2}) rb rb)`)) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `Gv:E group`; `topv:E topology`; ad_t; act_t;
                   `RESTRICTION (group_tuples Gv 1)
                      (\t:num->E. (c:E->(num->K)->num->K)(t 0))`;
                   `RESTRICTION (group_tuples Gv 1)
                      (\t:num->E. (c':E->(num->K)->num->K)(t 0))`]
      GROUP_CONTINUOUS_COHOMOLOGY_1_CLASS_EQ) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                    DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
     `continuous_crossed_homomorphisms Gv topv
        (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
        (hom_module_action Gv (free_module k {i | i < 2})
           (rb:E->(num->K)->num->K) rb) subgroup_of
      FST(product_module (group_carrier Gv)
            (\g. trace_zero_module k (free_module k {i | i < 2})))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; `Gv:E group`; `topv:E topology`; ad_t;
                     act_t] SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
                 ONCE_REWRITE_RULE[GSYM PAIR]) THEN
      REWRITE_TAC[PAIR];
      ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
      let c = concl th in
      if is_eq c && rhs c = `c':E->(num->K)->num->K` &&
         (try fst(dest_const(fst(strip_comb(lhs c)))) = "group_div"
          with Failure _ -> false)
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
  W(fun (asl,w) ->
    MP_TAC(PART_MATCH (lhand o rand) ABEL_DIV_DIV (lhand w))) THEN
  ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[product_module; FST; ABELIAN_PRODUCT_GROUP] THEN
        REPEAT STRIP_TAC THEN
        MATCH_MP_TAC(ISPECL [`k:K ring`; `Gv:E group`; ad_t; act_t]
          GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC; ALL_TAC] THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
        MATCH_MP SUBGROUP_OF_IMP_SUBSET o check (fun th ->
          (try fst(dest_const(rator(rator(concl th)))) = "subgroup_of"
           with Failure _ -> false) &&
          can (find_term (fun t -> try fst(dest_const t) =
                "continuous_crossed_homomorphisms" with Failure _ -> false))
              (concl th))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
  UNDISCH_TAC
     `(d:E->(num->K)->num->K) IN principal_crossed_homomorphisms Gv
        (trace_zero_module (k:K ring) (free_module k {i:num | i < 2}))
        (hom_module_action Gv (free_module k {i | i < 2}) rb rb)` THEN
    ASM_REWRITE_TAC[]);;
