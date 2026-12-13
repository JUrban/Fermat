(* ========================================================================= *)
(* Boston-Lenstra-Ribet embedding, diagonal case. For a field k with 2 <> 0  *)
(* and a nonzero k[G]-module (V,sm) on which every g satisfies g^2 -         *)
(* trace(rho g) g + det(rho g) = 0 for a multiplicative 2x2 matrix           *)
(* representation rho with rho c = diag(1,-1) and nonzero entries (1,2) of   *)
(* rho t0 and (2,1) of rho u0, k^2 embeds into V as a k[G]-module            *)
(* (BLR_EMBEDDING_OF_DIAGONAL_INVOLUTION; the general case is in             *)
(* FLT/blrembedding.ml). General lemmas: GROUP_MODULE_QUADRATIC_POLARIZE,    *)
(* MODULE_SMUL_COLLECT; ML tactics MODLIN_TAC (linear identities in a        *)
(* module) and ACTRULES_TAC.                                                 *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: num, pinned     *)
(* after the needs; prioritize_real at the end and the interface is          *)
(* restored as the last line.                                                *)
(* ========================================================================= *)

let blrdiagonal_saved_interface = !the_interface;;

type_invention_error := false;;
needs "Library/matrix_groups.ml";;
needs "Library/group_cohomology.ml";;
type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Polarization of the quadratic relation x^2 - t(x) x + d(x) = 0 of a       *)
(* group acting on a module: s(t w) + t(s w) is the combination given by     *)
(* the trace of s t and the traces and determinants of s and t.              *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_QUADRATIC_POLARIZE = prove
 (`!(k:A ring) (G:K group) (V:B group) (sm:A->B->B) (act:K->B->B)
    (rho:K->A^2^2).
     group_module k G (V,sm) act /\
     (!g. g IN group_carrier G ==> ring_matrix k (rho g)) /\
     (!s t. s IN group_carrier G /\ t IN group_carrier G
            ==> rho(group_mul G s t) = ring_matrix_mul k (rho s) (rho t)) /\
     (!g w. g IN group_carrier G /\ w IN group_carrier V
            ==> group_mul V (act g (act g w))
                            (sm (ring_matrix_det k (rho g)) w) =
                sm (ring_matrix_trace k (rho g)) (act g w))
     ==> !s t w. s IN group_carrier G /\ t IN group_carrier G /\
                 w IN group_carrier V
                 ==> group_mul V
                      (group_mul V (act s (act t w)) (act t (act s w)))
                      (sm (ring_mul k (ring_matrix_trace k (rho s))
                                      (ring_matrix_trace k (rho t))) w) =
                     group_mul V
                      (group_mul V
                        (sm (ring_matrix_trace k (rho s)) (act t w))
                        (sm (ring_matrix_trace k (rho t)) (act s w)))
                      (sm (ring_matrix_trace k
                            (ring_matrix_mul k (rho s) (rho t))) w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_module; group_action] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "modk") (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "cl")
       (CONJUNCTS_THEN2 (LABEL_TAC "id") (LABEL_TAC "mul")))
     (LABEL_TAC "hom")))
   (CONJUNCTS_THEN2 (LABEL_TAC "mat")
     (CONJUNCTS_THEN2 (LABEL_TAC "rmul") (LABEL_TAC "ch")))) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!m:A^2^2. ring_matrix_trace k m IN ring_carrier k`
  ASSUME_TAC THENL [REWRITE_TAC[ring_matrix_trace; RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier G /\ x IN group_carrier V
          ==> (act:K->B->B) g (act (group_inv G g) x) = x /\
              act (group_inv G g) (act g x) = x`
  (LABEL_TAC "inv") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "mul" (MP_TAC o SPECL [`g:K`; `group_inv G (g:K)`; `x:B`]);
      USE_THEN "mul" (MP_TAC o SPECL [`group_inv G (g:K)`; `g:K`; `x:B`])] THEN
    (ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN(SUBST1_TAC o SYM)])
      THEN
    SIMP_TAC[GROUP_MUL_LINV; GROUP_MUL_RINV;
             ASSUME `(g:K) IN group_carrier G`] THEN
    USE_THEN "id" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g x y. g IN group_carrier G /\ x IN group_carrier V /\
             y IN group_carrier V
             ==> (act:K->B->B) g (group_mul V x y) =
                 group_mul V (act g x) (act g y)) /\
    (!g a x. g IN group_carrier G /\ a IN ring_carrier (k:A ring) /\
             x IN group_carrier V
             ==> act g ((sm:A->B->B) a x) = sm a (act g x))`
  (CONJUNCTS_THEN2 (LABEL_TAC "lin1") (LABEL_TAC "lin2")) THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "hom" (fun hom ->
      MP_TAC(MATCH_MP hom (ASSUME `(g:K) IN group_carrier G`))) THEN
    DISCH_THEN(fun th -> let th' = REWRITE_RULE[module_homomorphism] th in
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL (CONJUNCT1 th');
                   CONJUNCT2 th']);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:K->B->B) (group_inv G s) w IN group_carrier V /\
    act (group_inv G t) w IN group_carrier V /\
    act s w IN group_carrier V /\ act t w IN group_carrier V /\
    act (group_inv G t) (act (group_inv G s) w) IN group_carrier V /\
    act (group_inv G t) (act s w) IN group_carrier V`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul V ((act:K->B->B) s (act t w))
     (sm (ring_mul k (ring_matrix_det k ((rho:K->A^2^2) s))
                     (ring_matrix_det k (rho t)))
         (act (group_inv G t) (act (group_inv G s) w))) =
    sm (ring_matrix_trace k (ring_matrix_mul k (rho s) (rho t))) w`
  (LABEL_TAC "e1") THENL
   [USE_THEN "ch" (MP_TAC o SPECL
     [`group_mul G s t:K`; `(act:K->B->B) (group_inv G t) (act (group_inv G s)
       w)`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    USE_THEN "mul" (fun mul -> USE_THEN "inv" (fun inv ->
      USE_THEN "rmul" (fun rmul -> USE_THEN "mat" (fun mat ->
      USE_THEN "cl" (fun cl -> SIMP_TAC[mul; inv; rmul; mat; cl;
        RING_MATRIX_DET_MUL; GROUP_INV; GROUP_MUL;
        ASSUME `(s:K) IN group_carrier G`; ASSUME `(t:K) IN group_carrier G`;
        ASSUME `(w:B) IN group_carrier V`;
        ASSUME `(act:K->B->B) (group_inv G s) w IN group_carrier V`;
        ASSUME `(act:K->B->B) (group_inv G t) w IN group_carrier V`;
        ASSUME `(act:K->B->B) (group_inv G t) (act (group_inv G s) w) IN
                group_carrier V`;
        ASSUME `(act:K->B->B) (group_inv G t) (act s w) IN group_carrier
          V`])))));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul V ((act:K->B->B) (group_inv G t) (act s w))
     (sm (ring_matrix_det k ((rho:K->A^2^2) s)) (act (group_inv G t) (act
       (group_inv G s) w))) =
    sm (ring_matrix_trace k (rho s)) (act (group_inv G t) w)`
  (LABEL_TAC "e2") THENL
   [USE_THEN "ch" (MP_TAC o SPECL [`s:K`; `(act:K->B->B) (group_inv G s) w`])
     THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    USE_THEN "mul" (fun mul -> USE_THEN "inv" (fun inv ->
      USE_THEN "rmul" (fun rmul -> USE_THEN "mat" (fun mat ->
      USE_THEN "cl" (fun cl -> SIMP_TAC[mul; inv; rmul; mat; cl;
        RING_MATRIX_DET_MUL; GROUP_INV; GROUP_MUL;
        ASSUME `(s:K) IN group_carrier G`; ASSUME `(t:K) IN group_carrier G`;
        ASSUME `(w:B) IN group_carrier V`;
        ASSUME `(act:K->B->B) (group_inv G s) w IN group_carrier V`;
        ASSUME `(act:K->B->B) (group_inv G t) w IN group_carrier V`;
        ASSUME `(act:K->B->B) (group_inv G t) (act (group_inv G s) w) IN
                group_carrier V`;
        ASSUME `(act:K->B->B) (group_inv G t) (act s w) IN group_carrier
          V`]))))) THEN
    DISCH_THEN(MP_TAC o AP_TERM `(act:K->B->B) (group_inv G t)`) THEN
    USE_THEN "lin1" (fun l1 -> USE_THEN "lin2" (fun l2 ->
      USE_THEN "modk" (fun mk -> ASM_SIMP_TAC[l1; l2; RING_MATRIX_DET;
        GROUP_INV;
        MATCH_MP MODULE_SMUL mk])));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul V ((act:K->B->B) t (act s w))
     (sm (ring_matrix_det k ((rho:K->A^2^2) t)) (act (group_inv G t) (act s
       w))) =
    sm (ring_matrix_trace k (rho t)) (act s w)`
  (LABEL_TAC "e6") THENL
   [USE_THEN "ch" (MP_TAC o SPECL [`t:K`; `(act:K->B->B) (group_inv G t) (act
     s w)`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    USE_THEN "mul" (fun mul -> USE_THEN "inv" (fun inv ->
      USE_THEN "rmul" (fun rmul -> USE_THEN "mat" (fun mat ->
      USE_THEN "cl" (fun cl -> SIMP_TAC[mul; inv; rmul; mat; cl;
        RING_MATRIX_DET_MUL; GROUP_INV; GROUP_MUL;
        ASSUME `(s:K) IN group_carrier G`; ASSUME `(t:K) IN group_carrier G`;
        ASSUME `(w:B) IN group_carrier V`;
        ASSUME `(act:K->B->B) (group_inv G s) w IN group_carrier V`;
        ASSUME `(act:K->B->B) (group_inv G t) w IN group_carrier V`;
        ASSUME `(act:K->B->B) (group_inv G t) (act (group_inv G s) w) IN
                group_carrier V`;
        ASSUME `(act:K->B->B) (group_inv G t) (act s w) IN group_carrier
          V`])))));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul V ((act:K->B->B) t w)
     (sm (ring_matrix_det k ((rho:K->A^2^2) t)) (act (group_inv G t) w)) =
    sm (ring_matrix_trace k (rho t)) w`
  (LABEL_TAC "e7") THENL
   [USE_THEN "ch" (MP_TAC o SPECL [`t:K`; `(act:K->B->B) (group_inv G t) w`])
     THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    USE_THEN "mul" (fun mul -> USE_THEN "inv" (fun inv ->
      USE_THEN "rmul" (fun rmul -> USE_THEN "mat" (fun mat ->
      USE_THEN "cl" (fun cl -> SIMP_TAC[mul; inv; rmul; mat; cl;
        RING_MATRIX_DET_MUL; GROUP_INV; GROUP_MUL;
        ASSUME `(s:K) IN group_carrier G`; ASSUME `(t:K) IN group_carrier G`;
        ASSUME `(w:B) IN group_carrier V`;
        ASSUME `(act:K->B->B) (group_inv G s) w IN group_carrier V`;
        ASSUME `(act:K->B->B) (group_inv G t) w IN group_carrier V`;
        ASSUME `(act:K->B->B) (group_inv G t) (act (group_inv G s) w) IN
                group_carrier V`;
        ASSUME `(act:K->B->B) (group_inv G t) (act s w) IN group_carrier
          V`])))));
    ALL_TAC] THEN
  USE_THEN "modk" (fun mk -> ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL mk]) THEN
  REMOVE_THEN "e7" (fun th -> REWRITE_TAC[GSYM th]) THEN
  REMOVE_THEN "e6" (fun th -> REWRITE_TAC[GSYM th]) THEN
  REMOVE_THEN "e1" (fun th -> REWRITE_TAC[GSYM th]) THEN
  USE_THEN "modk" (fun mk -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_MUL mk;
    MATCH_MP MODULE_SMUL mk; RING_MATRIX_DET; GROUP_INV]) THEN
  SUBGOAL_THEN
   `(sm:A->B->B) (ring_matrix_trace k ((rho:K->A^2^2) s))
      (sm (ring_matrix_det k (rho t)) ((act:K->B->B) (group_inv G t) w)) =
    sm (ring_matrix_det k (rho t))
      (sm (ring_matrix_trace k (rho s)) (act (group_inv G t) w))`
  SUBST1_TAC THENL
   [USE_THEN "modk" (fun mk -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_SMUL_SYM mk;
      RING_MATRIX_DET]);
    ALL_TAC] THEN
  REMOVE_THEN "e2" (fun th -> REWRITE_TAC[GSYM th]) THEN
  USE_THEN "modk" (fun mk -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_MUL mk;
    MATCH_MP MODULE_SMUL mk; RING_MATRIX_DET; GROUP_INV]) THEN
  MODULE_NORM_TAC[RING_MATRIX_DET]);;

(* ------------------------------------------------------------------------- *)
(* Collecting scalar multiples in a module (G,e) over r: sums of e p x,      *)
(* x and e q x (with an optional right summand y) and the inverse of x as    *)
(* single scalar multiples of x.                                             *)
(* ------------------------------------------------------------------------- *)

let MODULE_SMUL_COLLECT = prove
 (`!r G (e:A->B->B).
     module r (G,e)
     ==> (!p q x y. p IN ring_carrier r /\ q IN ring_carrier r /\
                    x IN group_carrier G /\ y IN group_carrier G
                    ==> group_mul G (e p x) (group_mul G (e q x) y) =
                        group_mul G (e (ring_add r p q) x) y) /\
         (!p q x. p IN ring_carrier r /\ q IN ring_carrier r /\
                  x IN group_carrier G
                  ==> group_mul G (e p x) (e q x) = e (ring_add r p q) x) /\
         (!q x y. q IN ring_carrier r /\
                  x IN group_carrier G /\ y IN group_carrier G
                  ==> group_mul G x (group_mul G (e q x) y) =
                      group_mul G (e (ring_add r (ring_1 r) q) x) y) /\
         (!q x. q IN ring_carrier r /\ x IN group_carrier G
                ==> group_mul G x (e q x) = e (ring_add r (ring_1 r) q) x) /\
         (!p x y. p IN ring_carrier r /\
                  x IN group_carrier G /\ y IN group_carrier G
                  ==> group_mul G (e p x) (group_mul G x y) =
                      group_mul G (e (ring_add r p (ring_1 r)) x) y) /\
         (!p x. p IN ring_carrier r /\ x IN group_carrier G
                ==> group_mul G (e p x) x = e (ring_add r p (ring_1 r)) x) /\
         (!x y. x IN group_carrier G /\ y IN group_carrier G
                ==> group_mul G x (group_mul G x y) =
                    group_mul G (e (ring_add r (ring_1 r) (ring_1 r)) x) y) /\
         (!x. x IN group_carrier G
              ==> group_mul G x x = e (ring_add r (ring_1 r) (ring_1 r)) x) /\
         (!x. x IN group_carrier G
              ==> group_inv G x = e (ring_neg r (ring_1 r)) x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    SIMP_TAC[MATCH_MP MODULE_ADD_SMUL th; MATCH_MP MODULE_1_SMUL th;
             MATCH_MP MODULE_SMUL th; MATCH_MP MODULE_NEG_SMUL th;
             GROUP_MUL_ASSOC; RING_1]));;

(* ------------------------------------------------------------------------- *)
(* MODLIN_TAC sfacts ths: proves an identity of module elements linear in    *)
(* the assumptions (normalization by MODULE_SMUL_COLLECT and RING_RULE       *)
(* with the scalar facts sfacts; extra rewrites ths). ACTRULES_TAC: applies  *)
(* a tactic to the action rules of the group module in the assumptions.      *)
(* ------------------------------------------------------------------------- *)

let MODLIN_TAC =
  let blr_eqrule = GROUP_RULE
 `!G x y:X. x IN group_carrier G /\ y IN group_carrier G
            ==> (x = y <=> group_mul G x (group_inv G y) = group_id G)` in
  fun (sfacts:thm list) (ths:thm list) -> ((
  let is_module th =
    try fst(dest_const(fst(strip_comb(concl th)))) = "module"
    with Failure _ -> false in
  let is_mem th =
    let c = snd(strip_forall(concl th)) in
    let c = if is_imp c then snd(dest_imp c) else c in
    let isin t = try fst(dest_const(fst(strip_comb t))) = "IN"
                 with Failure _ -> false in
    forall isin (conjuncts c) in
  fun (asl,w as gl) ->
    let mth = snd(find (is_module o snd) asl) in
    let r = rand(rator(concl mth)) in
    let vg,smt = dest_pair(rand(concl mth)) in
    let gm = mk_icomb(`group_mul:X group->X->X->X`,vg) in
    let ins rule = MATCH_MP (ISPECL [r; vg; smt] rule) mth in
    let combs = CONJUNCTS(ins MODULE_SMUL_COLLECT) in
    let invsm = last combs in
    let mems = filter is_mem (map snd asl) in
    let crules = [GROUP_MUL; GROUP_INV; GROUP_ID; ins MODULE_SMUL; RING_ADD;
                  RING_MUL; RING_NEG; RING_SUB; RING_0; RING_1; RING_OF_NUM]
                 @ ths @ mems in
    let SIMPS rules = CONV_TAC(GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV
                                 (basic_ss []) 12 rules) in
    let erules = [ins MODULE_SMUL_MUL; GSYM(ins MODULE_MUL_SMUL);
                  ins MODULE_SMUL_ID; invsm; GROUP_MUL_ASSOC;
                  GROUP_MUL_LID; GROUP_MUL_RID] in
    let acth = REWRITE_RULE[ABELIAN_GROUP_MUL_AC]
       (MATCH_MP (ISPECL [r; vg; smt] MODULE_IMP_ABELIAN_GROUP) mth) in
    let l,rr = dest_eq w in
    let rec strip t =
      try let a,b = dest_binop gm t in strip a @ strip b
      with Failure _ -> [t] in
    let atom t =
      try let f,x = dest_comb t in let f2,_ = dest_comb f in
          if f2 = smt then x else t
      with Failure _ -> t in
    let group_tac (asl,w as gl) =
      let prod = try lhs w with Failure _ ->
        (print_term w; print_newline(); failwith "MODLIN group: not eq") in
      let lvs = strip prod in
      let rec grp l = match l with
          [] -> []
        | h::t -> let a = atom h in
                  let s,rest = partition (fun u -> aconv (atom u) a) t in
                  (h::s) @ grp rest in
      let tt = end_itlist (fun a b -> mk_binop gm a b) (grp lvs) in
      if tt = prod then ALL_TAC gl else
      (SUBGOAL_THEN (mk_eq(prod,tt)) SUBST1_TAC THENL
        [SIMPS (CONJUNCTS acth @ crules); ALL_TAC]) gl in
    let zero_tac (asl,w as gl) =
      let prod = try lhs w with Failure _ ->
        (print_term w; print_newline(); failwith "MODLIN zero: not eq") in
      let coef t =
        try let f,x = dest_comb t in let f2,p = dest_comb f in
            if f2 = smt then p else failwith ""
        with Failure _ -> failwith "MODLIN: bare atom left" in
      let ps = map coef (strip prod) in
      let z = mk_icomb(`ring_0:Z ring->Z`,r) in
      let one p =
        let eq = mk_eq(p,z) in
        let tm = if sfacts = [] then eq
                 else mk_imp(list_mk_conj(map concl sfacts),eq) in
        SUBGOAL_THEN eq SUBST1_TAC THENL
         [MP_TAC(RING_RULE tm) THEN SIMPS (sfacts @ crules); ALL_TAC] in
      EVERY (map one ps) gl in
    (MP_TAC(ISPECL [vg; l; rr] blr_eqrule) THEN
     ANTS_TAC THENL [SIMPS crules; DISCH_THEN SUBST1_TAC] THEN
     SIMPS (erules @ crules) THEN
     group_tac THEN SIMPS (combs @ crules) THEN zero_tac THEN
     SIMPS ([ins MODULE_0_SMUL; GROUP_MUL_LID; GROUP_MUL_RID] @ crules)) gl)
       : tactic);;

let ACTRULES_TAC (tac:thm list -> tactic) : tactic =
  ASSUM_LIST(fun asl ->
    tac (filter (fun th ->
      try let c = snd(strip_forall(concl th)) in
          let c = if is_imp c then snd(dest_imp c) else c in
          let f = fst(strip_comb(lhs c)) in
          is_var f && fst(dest_var f) = "act"
      with Failure _ -> false) asl));;

(* ------------------------------------------------------------------------- *)
(* The diagonal case: rho(c) = diag(1,-1), (rho t0) 1 2 and (rho u0) 2 1     *)
(* nonzero. The +1 and -1 eigenspaces of c on V give m1, m2 with             *)
(* s m1 = a(s) m1 + c(s) m2 and s m2 = b(s) m1 + d(s) m2; the embedding is   *)
(* x |-> x1 m1 + x2 m2.                                                      *)
(* ------------------------------------------------------------------------- *)

let BLR_EMBEDDING_OF_DIAGONAL_INVOLUTION =
  let blr_eqrule = GROUP_RULE
 `!G x y:X. x IN group_carrier G /\ y IN group_carrier G
            ==> (x = y <=> group_mul G x (group_inv G y) = group_id G)` in
  let blr_cinv = prove
 (`!(k:A ring) (G:K group) (V:B group) (sm:A->B->B) (act:K->B->B)
    (rho:K->A^2^2) c.
     field k /\ group_module k G (V,sm) act /\
     (!g w. g IN group_carrier G /\ w IN group_carrier V
            ==> group_mul V (act g (act g w))
                            (sm (ring_matrix_det k (rho g)) w) =
                sm (ring_matrix_trace k (rho g)) (act g w)) /\
     c IN group_carrier G /\
     rho c = ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
                       (ring_neg k (ring_1 k))
     ==> !w. w IN group_carrier V ==> act c (act c w) = w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fk") (CONJUNCTS_THEN2
    (LABEL_TAC "gm") (CONJUNCTS_THEN2 (LABEL_TAC "ch") STRIP_ASSUME_TAC))) THEN
  X_GEN_TAC `w:B` THEN DISCH_TAC THEN
  USE_THEN "gm" (STRIP_ASSUME_TAC o REWRITE_RULE[group_module; group_action])
    THEN
  SUBGOAL_THEN `(act:K->B->B) c (act c w) IN group_carrier V` ASSUME_TAC
  THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "ch" (MP_TAC o SPECL [`c:K`; `w:B`]) THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MATRIX_TRACE_MAT2; RING_0; RING_1;
               RING_NEG; RING_MUL_LID; RING_MUL_LZERO; RING_SUB_RZERO;
               RING_ADD_RNEG] THEN
  USE_THEN "gm" (fun th ->
    let mk = CONJUNCT1(REWRITE_RULE[group_module] th) in
    ASM_SIMP_TAC[MATCH_MP MODULE_NEG_SMUL mk; MATCH_MP MODULE_1_SMUL mk;
                 MATCH_MP MODULE_0_SMUL mk; RING_1]) THEN
  DISCH_TAC THEN TRANS_TAC EQ_TRANS
   `group_mul V (group_mul V ((act:K->B->B) c (act c w)) (group_inv V w)) w`
  THEN CONJ_TAC THENL
   [SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RID;
             ASSUME `(w:B) IN group_carrier V`;
             ASSUME `(act:K->B->B) c (act c w) IN group_carrier V`];
    ASM_SIMP_TAC[GROUP_MUL_LID]]) in
  let blr_polc = prove
 (`!(k:A ring) (G:K group) (V:B group) (sm:A->B->B) (act:K->B->B)
    (rho:K->A^2^2) c.
     group_module k G (V,sm) act /\
     (!g. g IN group_carrier G ==> ring_matrix k (rho g)) /\
     (!s t. s IN group_carrier G /\ t IN group_carrier G
            ==> rho(group_mul G s t) = ring_matrix_mul k (rho s) (rho t)) /\
     (!g w. g IN group_carrier G /\ w IN group_carrier V
            ==> group_mul V (act g (act g w))
                            (sm (ring_matrix_det k (rho g)) w) =
                sm (ring_matrix_trace k (rho g)) (act g w)) /\
     c IN group_carrier G /\
     rho c = ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
                       (ring_neg k (ring_1 k))
     ==> !t w. t IN group_carrier G /\ w IN group_carrier V
               ==> group_mul V (act c (act t w)) (act t (act c w)) =
                   group_mul V
                    (sm (ring_add k ((rho t)$1$1) ((rho t)$2$2)) (act c w))
                    (sm (ring_sub k ((rho t)$1$1) ((rho t)$2$2)) w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[group_module; group_action]
                       (CONJUNCT1 th))) THEN
  MAP_EVERY X_GEN_TAC [`t:K`; `w:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `V:B group`; `sm:A->B->B`;
                 `act:K->B->B`; `rho:K->A^2^2`]
         GROUP_MODULE_QUADRATIC_POLARIZE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`c:K`; `t:K`; `w:B`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?a b cc d. (rho:K->A^2^2) t = ring_mat2 a b cc d`
   (REPEAT_TCL CHOOSE_THEN (LABEL_TAC "rt"))
  THENL [MESON_TAC[RING_MAT2_EXPAND]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\
                cc IN ring_carrier k /\ d IN ring_carrier k`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_MATRIX_MAT2] THEN USE_THEN "rt" (SUBST1_TAC o SYM)
    THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "rt" SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_trace k (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
                                   (ring_neg k (ring_1 k))) = ring_0 k /\
    ring_matrix_trace k (ring_mat2 (a:A) b cc d) = ring_add k a d /\
    ring_matrix_trace k (ring_matrix_mul k
      (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_neg k (ring_1 k)))
      (ring_mat2 a b cc d)) = ring_sub k a d`
  (fun th -> REWRITE_TAC[th; RING_MAT2_COMPONENT]) THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_ADD_RZERO; RING_ADD_LZERO;
                 RING_MUL_LNEG; RING_0; RING_1; RING_NEG] THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_NEG; RING_1; RING_ADD_RNEG] THEN
    REPEAT CONJ_TAC THEN
    W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `(act:K->B->B) t w IN group_carrier V /\
                act c w IN group_carrier V /\
                act c (act t w) IN group_carrier V /\
                act t (act c w) IN group_carrier V` STRIP_ASSUME_TAC
  THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let mk = MATCH_MP MODULE_0_SMUL th and ms = MATCH_MP MODULE_SMUL th in
    ASM_SIMP_TAC[mk; ms; RING_MUL_LZERO; RING_ADD; RING_SUB; GROUP_MUL_RID;
                 GROUP_MUL_LID; GROUP_MUL])) in
  let blr_ef = prove
 (`!(k:A ring) (G:K group) (V:B group) (sm:A->B->B) (act:K->B->B)
    (rho:K->A^2^2) c (e:B->B) (f:B->B).
     field k /\ ~(ring_of_num k 2 = ring_0 k) /\
     group_module k G (V,sm) act /\
     (!g w. g IN group_carrier G /\ w IN group_carrier V
            ==> group_mul V (act g (act g w))
                            (sm (ring_matrix_det k (rho g)) w) =
                sm (ring_matrix_trace k (rho g)) (act g w)) /\
     c IN group_carrier G /\
     rho c = ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
                       (ring_neg k (ring_1 k)) /\
     (!x. e x = sm (ring_inv k (ring_of_num k 2)) (group_mul V x (act c x))) /\
     (!x. f x = sm (ring_inv k (ring_of_num k 2))
                   (group_mul V x (group_inv V (act c x))))
     ==> (!x. x IN group_carrier V
              ==> e x IN group_carrier V /\ f x IN group_carrier V /\
                  group_mul V (e x) (f x) = x /\
                  act c (e x) = e x /\ act c (f x) = group_inv V (f x)) /\
         (!w. w IN group_carrier V /\ act c w = w
              ==> e w = w /\ f w = group_id V) /\
         (!w. w IN group_carrier V /\ act c w = group_inv V w
              ==> e w = group_id V /\ f w = w) /\
         (!x y. x IN group_carrier V /\ y IN group_carrier V
                ==> e (group_mul V x y) = group_mul V (e x) (e y) /\
                    f (group_mul V x y) = group_mul V (f x) (f y)) /\
         (!a x. a IN ring_carrier k /\ x IN group_carrier V
                ==> e (sm a x) = sm a (e x) /\ f (sm a x) = sm a (f x))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `h = ring_inv k (ring_of_num k 2:A)` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `V:B group`; `sm:A->B->B`;
                 `act:K->B->B`; `rho:K->A^2^2`; `c:K`] blr_cinv) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ASSUME `group_module (k:A ring) (G:K group) (V:B group,sm:A->B->B)
                              (act:K->B->B)`) THEN
  REWRITE_TAC[group_module; group_action] THEN STRIP_TAC THEN
  SUBGOAL_THEN `module_homomorphism (k:A ring) ((V:B group,sm:A->B->B),(V,sm))
                                     ((act:K->B->B) c)`
   MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[module_homomorphism] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  SUBGOAL_THEN `(h:A) IN ring_carrier k /\
                ring_mul k h (ring_of_num k 2) = ring_1 k`
   STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV; RING_OF_NUM];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRY(ACTRULES_TAC(fun ths -> MODLIN_TAC
        [ASSUME `ring_mul k h (ring_of_num k 2) = ring_1 (k:A ring)`] ths)) THEN
  TRY(FIRST_ASSUM(fun th ->
    DEEP_ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th; GROUP_MUL; GROUP_INV]))) in
  let blr_solve = GROUP_RULE
 `!G x y z:X. x IN group_carrier G /\ y IN group_carrier G /\
              z IN group_carrier G
              ==> (group_mul G x y = z <=> x = group_mul G z (group_inv G
                y))` in
  let blr_s12 = prove
 (`!(k:A ring) (G:K group) (V:B group) (sm:A->B->B) (act:K->B->B)
    (rho:K->A^2^2) c (e:B->B) (f:B->B).
     field k /\ ~(ring_of_num k 2 = ring_0 k) /\
     group_module k G (V,sm) act /\
     (!g. g IN group_carrier G ==> ring_matrix k (rho g)) /\
     (!s t. s IN group_carrier G /\ t IN group_carrier G
            ==> rho(group_mul G s t) = ring_matrix_mul k (rho s) (rho t)) /\
     (!g w. g IN group_carrier G /\ w IN group_carrier V
            ==> group_mul V (act g (act g w))
                            (sm (ring_matrix_det k (rho g)) w) =
                sm (ring_matrix_trace k (rho g)) (act g w)) /\
     c IN group_carrier G /\
     rho c = ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
                       (ring_neg k (ring_1 k)) /\
     (!x. e x = sm (ring_inv k (ring_of_num k 2)) (group_mul V x (act c x))) /\
     (!x. f x = sm (ring_inv k (ring_of_num k 2))
                   (group_mul V x (group_inv V (act c x))))
     ==> (!t w. t IN group_carrier G /\ w IN group_carrier V /\ act c w = w
                ==> e (act t w) = sm ((rho t)$1$1) w) /\
         (!t w. t IN group_carrier G /\ w IN group_carrier V /\
                act c w = group_inv V w
                ==> f (act t w) = sm ((rho t)$2$2) w)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `h = ring_inv k (ring_of_num k 2:A)` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `V:B group`; `sm:A->B->B`;
                 `act:K->B->B`; `rho:K->A^2^2`; `c:K`] blr_polc) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pc") THEN
  MP_TAC(ASSUME `group_module (k:A ring) (G:K group) (V:B group,sm:A->B->B)
                              (act:K->B->B)`) THEN
  REWRITE_TAC[group_module; group_action] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A) IN ring_carrier k /\
                ring_mul k h (ring_of_num k 2) = ring_1 k`
   STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g x. g IN group_carrier G /\ x IN group_carrier V
                      ==> (act:K->B->B) g (group_inv V x) =
                          group_inv V (act g x)`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `group_homomorphism (V,V) ((act:K->B->B) g)` MP_TAC THENL
     [ASM_SMT_TAC[module_homomorphism]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a x. a IN ring_carrier (k:A ring) /\ x IN group_carrier V
                      ==> (act:K->B->B) c ((sm:A->B->B) a x) = sm a (act c x)`
   ASSUME_TAC THENL
   [ASM_SMT_TAC[module_homomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `!g. g IN group_carrier G ==>
                    (rho:K->A^2^2) g$1$1 IN ring_carrier k /\
                    rho g$2$2 IN ring_carrier k`
   ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix (k:A ring) ((rho:K->A^2^2) g)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ring_matrix] THEN
    DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN
    REWRITE_TAC[DIMINDEX_2] THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`t:K`; `w:B`] THEN STRIP_TAC THEN
  REMOVE_THEN "pc" (MP_TAC o SPECL [`t:K`; `w:B`]) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GROUP_INV] THEN
  W(fun (_,w) -> let l,r = dest_eq(lhand w) in
    let x,y = dest_binop (rator(rator l)) l in
    MP_TAC(ISPECL [`V:B group`; x; y; r] blr_solve)) THEN
  (ANTS_TAC THENL
   [FIRST_ASSUM(fun th -> DEEP_ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th;
      GROUP_MUL; GROUP_INV; RING_ADD; RING_SUB]); ALL_TAC]) THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  ACTRULES_TAC(fun ths -> MODLIN_TAC
    [ASSUME `ring_mul k h (ring_of_num k 2) = ring_1 (k:A ring)`] ths)) in
  let blr_fsplit = prove
 (`!(k:A ring) (V:B group) (sm:A->B->B) a b x.
     module k (V,sm) /\ a IN group_carrier V /\ b IN group_carrier V /\
     group_mul V a b = x
     ==> b = group_mul V x (group_inv V a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MODLIN_TAC [] []) in
  let blr_smcancel = prove
 (`!(k:A ring) (V:B group) (sm:A->B->B) a b m.
     field k /\ module k (V,sm) /\ a IN ring_carrier k /\ b IN ring_carrier k /\
     m IN group_carrier V /\ ~(m = group_id V) /\ sm a m = sm b m
     ==> a = b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_TAC THEN UNDISCH_TAC `~(m:B = group_id V)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC FIELD_MODULE_SMUL_EQ_ID THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `sm:A->B->B`; `ring_sub k a (b:A)`] THEN
  FIRST_ASSUM(fun mth -> ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0;
    MATCH_MP MODULE_SUB_SMUL mth; MATCH_MP MODULE_SMUL mth; GROUP_DIV_REFL])) in
  let blr_mv2 = prove
 (`!f (m:A^2^2) (v:A^2).
        ring_matrix f m /\ ring_vector f v
        ==> (ring_matrix_vector_mul f m v)$1 =
            ring_add f (ring_mul f (m$1$1) (v$1)) (ring_mul f (m$1$2) (v$2)) /\
            (ring_matrix_vector_mul f m v)$2 =
            ring_add f (ring_mul f (m$2$1) (v$1)) (ring_mul f (m$2$2) (v$2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH] THEN
  SUBGOAL_THEN `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                      ==> (m:A^2^2)$i$j IN ring_carrier f` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_matrix; DIMINDEX_2]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. 1 <= i /\ i <= 2 ==> (v:A^2)$i IN ring_carrier f`
   ASSUME_TAC THENL [ASM_MESON_TAC[ring_vector; DIMINDEX_2]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; ARITH]) in
  prove
   (`!(k:A ring) (G:K group) (V:B group) (sm:A->B->B) (act:K->B->B)
      (rho:K->A^2^2) c t0 u0.
       field k /\ ~(ring_of_num k 2 = ring_0 k) /\
       group_module k G (V,sm) act /\
       (!g. g IN group_carrier G ==> ring_matrix k (rho g)) /\
       (!s t. s IN group_carrier G /\ t IN group_carrier G
              ==> rho(group_mul G s t) = ring_matrix_mul k (rho s) (rho t)) /\
       (!g w. g IN group_carrier G /\ w IN group_carrier V
              ==> group_mul V (act g (act g w))
                              (sm (ring_matrix_det k (rho g)) w) =
                  sm (ring_matrix_trace k (rho g)) (act g w)) /\
       c IN group_carrier G /\
       rho c = ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_neg k (ring_1
         k)) /\
       t0 IN group_carrier G /\ ~((rho t0)$1$2 = ring_0 k) /\
       u0 IN group_carrier G /\ ~((rho u0)$2$1 = ring_0 k) /\
       (?v. v IN group_carrier V /\ ~(v = group_id V))
       ==> ?phi. module_homomorphism k
                   ((ring_vector_module k:(A^2)group#(A->A^2->A^2)),(V,sm))
                     phi /\
                 (!x y. ring_vector k x /\ ring_vector k y /\ phi x = phi y
                        ==> x = y) /\
                 (!g x. g IN group_carrier G /\ ring_vector k x
                        ==> phi(ring_matrix_vector_mul k (rho g) x) =
                            act g (phi x))`,
  (REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `p /\ q /\ r ==> s <=> p ==> q ==> r ==> s`] THEN
  REPEAT DISCH_TAC THEN
  ABBREV_TAC `e = \x. (sm:A->B->B) (ring_inv k (ring_of_num k 2))
                         (group_mul V x ((act:K->B->B) c x))` THEN
  ABBREV_TAC `f = \x. (sm:A->B->B) (ring_inv k (ring_of_num k 2))
                         (group_mul V x (group_inv V ((act:K->B->B) c x)))` THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `V:B group`; `sm:A->B->B`;
                 `act:K->B->B`; `rho:K->A^2^2`; `c:K`; `e:B->B`; `f:B->B`]
                blr_ef) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["e"; "f"] THEN REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ef1") (CONJUNCTS_THEN2
      (LABEL_TAC "ef2") (CONJUNCTS_THEN2 (LABEL_TAC "ef3") (CONJUNCTS_THEN2
      (LABEL_TAC "ef4") (LABEL_TAC "ef5")))))] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `V:B group`; `sm:A->B->B`;
                 `act:K->B->B`; `rho:K->A^2^2`; `c:K`; `e:B->B`; `f:B->B`]
                blr_s12) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["e"; "f"] THEN REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s1") (LABEL_TAC "s2"))] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    let l = lhs(concl th) in is_abs l)))) THEN
  (MP_TAC(ASSUME `group_module (k:A ring) (G:K group) (V:B group,sm:A->B->B)
                              (act:K->B->B)`) THEN
  REWRITE_TAC[group_module; group_action] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!g x y. g IN group_carrier G /\ x IN group_carrier V /\
             y IN group_carrier V
             ==> (act:K->B->B) g (group_mul V x y) =
                 group_mul V (act g x) (act g y)) /\
    (!g a x. g IN group_carrier G /\ a IN ring_carrier (k:A ring) /\
             x IN group_carrier V
             ==> act g ((sm:A->B->B) a x) = sm a (act g x))`
   (CONJUNCTS_THEN2 (LABEL_TAC "lmul") (LABEL_TAC "lsm")) THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:K` o check (fun th ->
      can (find_term ((=) `module_homomorphism:A ring->(B group#(A->B->B))#
          (B group#(A->B->B))->(B->B)->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[module_homomorphism] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL)
                               ASSUME_TAC) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> (rho:K->A^2^2) g$1$1 IN ring_carrier k /\
            rho g$1$2 IN ring_carrier k /\
            rho g$2$1 IN ring_carrier k /\ rho g$2$2 IN ring_carrier k`
   (LABEL_TAC "ent") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix (k:A ring) ((rho:K->A^2^2) g)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ring_matrix] THEN
    DISCH_THEN(fun th -> REPEAT CONJ_TAC THEN MATCH_MP_TAC th) THEN
    REWRITE_TAC[DIMINDEX_2] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t u. t IN group_carrier G /\ u IN group_carrier G
          ==> (rho:K->A^2^2) (group_mul G t u)$1$1 =
              ring_add k (ring_mul k (rho t$1$1) (rho u$1$1))
                         (ring_mul k (rho t$1$2) (rho u$2$1)) /\
              rho (group_mul G t u)$1$2 =
              ring_add k (ring_mul k (rho t$1$1) (rho u$1$2))
                         (ring_mul k (rho t$1$2) (rho u$2$2)) /\
              rho (group_mul G t u)$2$1 =
              ring_add k (ring_mul k (rho t$2$1) (rho u$1$1))
                         (ring_mul k (rho t$2$2) (rho u$2$1)) /\
              rho (group_mul G t u)$2$2 =
              ring_add k (ring_mul k (rho t$2$1) (rho u$1$2))
                         (ring_mul k (rho t$2$2) (rho u$2$2))`
   (LABEL_TAC "rmul") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    SUBST1_TAC(ISPEC `(rho:K->A^2^2) t` RING_MAT2_EXPAND) THEN
    SUBST1_TAC(ISPEC `(rho:K->A^2^2) u` RING_MAT2_EXPAND) THEN
    USE_THEN "ent" (fun th -> MP_TAC(SPEC `t:K` th) THEN MP_TAC(SPEC `u:K` th))
    THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!t u w. t IN group_carrier G /\ u IN group_carrier G /\
            w IN group_carrier V /\ (act:K->B->B) c w = w
            ==> (e:B->B) (act t (group_mul V (act u w)
                   (group_inv V ((sm:A->B->B) ((rho:K->A^2^2) u$1$1) w)))) =
                sm (ring_mul (k:A ring) (rho t$1$2) (rho u$2$1)) w`
   (LABEL_TAC "s3") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "rmul" (fun rmul -> USE_THEN "ef4" (fun ef4 ->
    USE_THEN "ef5" (fun ef5 -> USE_THEN "s1" (fun s1 ->
    USE_THEN "lmul" (fun lmul -> USE_THEN "lsm" (fun lsm ->
    MODLIN_TAC [CONJUNCT1(MP (SPECL [`t:K`; `u:K`] rmul)
                  (CONJ (ASSUME `(t:K) IN group_carrier G`)
                        (ASSUME `(u:K) IN group_carrier G`)))]
     [ef4; ef5; s1; lmul; lsm; ASSUME `(act:K->B->B) c w = w`;
      GSYM(ASSUME `!g h x. g IN group_carrier G /\ h IN group_carrier G /\
         x IN group_carrier V
         ==> (act:K->B->B) (group_mul G g h) x = act g (act h x)`)]))))));
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!t u y. t IN group_carrier G /\ u IN group_carrier G /\
            y IN group_carrier V /\ (act:K->B->B) c y = group_inv V y
            ==> (f:B->B) (act u (group_mul V (act t y)
                   (group_inv V ((sm:A->B->B) ((rho:K->A^2^2) t$2$2) y)))) =
                sm (ring_mul (k:A ring) (rho u$2$1) (rho t$1$2)) y`
   (LABEL_TAC "s4") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "rmul" (fun rmul -> USE_THEN "ef4" (fun ef4 ->
    USE_THEN "ef5" (fun ef5 -> USE_THEN "s2" (fun s2 ->
    USE_THEN "lmul" (fun lmul -> USE_THEN "lsm" (fun lsm ->
    MODLIN_TAC [CONJUNCT2(CONJUNCT2(CONJUNCT2(MP (SPECL [`u:K`; `t:K`] rmul)
                  (CONJ (ASSUME `(u:K) IN group_carrier G`)
                        (ASSUME `(t:K) IN group_carrier G`)))))]
     [ef4; ef5; s2; lmul; lsm;
      ASSUME `(act:K->B->B) c y = group_inv V y`;
      GSYM(ASSUME `!g h x. g IN group_carrier G /\ h IN group_carrier G /\
         x IN group_carrier V
         ==> (act:K->B->B) (group_mul G g h) x = act g (act h x)`)]))))));
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!g. g IN group_carrier G
                    ==> (act:K->B->B) g (group_id V) = group_id V`
   (LABEL_TAC "aid") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:K` o check (fun th ->
      can (find_term ((=) `module_homomorphism:A ring->(B group#(A->B->B))#
          (B group#(A->B->B))->(B->B)->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[module_homomorphism; group_homomorphism] THEN
    MESON_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `?m1. m1 IN group_carrier V /\ ~(m1 = group_id V) /\
                     (act:K->B->B) c m1 = m1`
   STRIP_ASSUME_TAC THENL
 [(ASM_CASES_TAC `?x. x IN group_carrier V /\ ~((e:B->B) x = group_id V)`) THENL
  [(FIRST_X_ASSUM(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(e:B->B) x` THEN
  USE_THEN "ef1" (MP_TAC o SPEC `x:B`) THEN ASM_SIMP_TAC[]);
   (FIRST_X_ASSUM(LABEL_TAC "ez" o REWRITE_RULE[NOT_EXISTS_THM;
      TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `v:B` STRIP_ASSUME_TAC o
                check (is_exists o concl))) THEN
  (SUBGOAL_THEN `(act:K->B->B) t0 v IN group_carrier V` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC]) THEN
  (USE_THEN "ef1" (fun th ->
    MP_TAC(MP (SPEC `v:B` th) (ASSUME `(v:B) IN group_carrier V`)) THEN
    MP_TAC(MP (SPEC `(act:K->B->B) t0 v` th)
              (ASSUME `(act:K->B->B) t0 v IN group_carrier V`))) THEN
  USE_THEN "ez" (fun ez -> SIMP_TAC[ez; ASSUME `(v:B) IN group_carrier V`;
    ASSUME `(act:K->B->B) t0 v IN group_carrier V`; GROUP_MUL_LID;
    GROUP_ID]) THEN
  REPEAT STRIP_TAC) THEN
  (RULE_ASSUM_TAC(SIMP_RULE[GROUP_MUL_LID;
    ASSUME `(f:B->B) v IN group_carrier V`;
    ASSUME `(f:B->B) ((act:K->B->B) t0 v) IN group_carrier V`])) THEN
  (UNDISCH_TAC `(act:K->B->B) c ((f:B->B) v) = group_inv V (f v)` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
  (USE_THEN "s2" (fun th -> ASSUME_TAC(MP (SPECL [`t0:K`; `v:B`] th)
    (CONJ (ASSUME `(t0:K) IN group_carrier G`)
      (CONJ (ASSUME `(v:B) IN group_carrier V`)
            (ASSUME `(act:K->B->B) c v = group_inv V v`)))))) THEN
  (SUBGOAL_THEN `(act:K->B->B) t0 v = (sm:A->B->B) ((rho:K->A^2^2) t0$2$2) v`
   ASSUME_TAC THENL
   [ACCEPT_TAC(TRANS
     (SYM(ASSUME `(f:B->B) ((act:K->B->B) t0 v) = act t0 v`))
     (ASSUME `(f:B->B) ((act:K->B->B) t0 v) =
              (sm:A->B->B) ((rho:K->A^2^2) t0$2$2) v`));
    ALL_TAC]) THEN
  (USE_THEN "s4" (fun th -> MP_TAC(MP (SPECL [`t0:K`; `u0:K`; `v:B`] th)
    (CONJ (ASSUME `(t0:K) IN group_carrier G`)
      (CONJ (ASSUME `(u0:K) IN group_carrier G`)
        (CONJ (ASSUME `(v:B) IN group_carrier V`)
              (ASSUME `(act:K->B->B) c v = group_inv V v`)))))) THEN
  USE_THEN "ef2" (fun ef2 -> USE_THEN "aid" (fun aid -> USE_THEN "ent"
   (fun ent ->
    let cid = MP (SPEC `c:K` aid) (ASSUME `(c:K) IN group_carrier G`) in
    let fid = CONJUNCT2(MP (SPEC `group_id V:B` ef2)
                (CONJ (ISPEC `V:B group` GROUP_ID) cid)) in
    let u0id = MP (SPEC `u0:K` aid) (ASSUME `(u0:K) IN group_carrier G`) in
    let dm = CONJUNCT2(CONJUNCT2(CONJUNCT2(MP (SPEC `t0:K` ent)
               (ASSUME `(t0:K) IN group_carrier G`)))) in
    FIRST_ASSUM(fun mth ->
      let smv = MP (SPECL [`(rho:K->A^2^2) t0$2$2`; `v:B`]
                     (MATCH_MP MODULE_SMUL mth))
                   (CONJ dm (ASSUME `(v:B) IN group_carrier V`)) in
      REWRITE_TAC[ASSUME `(act:K->B->B) t0 v =
                     (sm:A->B->B) ((rho:K->A^2^2) t0$2$2) v`] THEN
      SIMP_TAC[GROUP_MUL_RINV; smv; u0id; fid])))) THEN
  DISCH_THEN(ASSUME_TAC o SYM)) THEN
  (MATCH_MP_TAC(TAUT `F ==> p`) THEN UNDISCH_TAC `~(v:B = group_id V)` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC FIELD_MODULE_SMUL_EQ_ID THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `sm:A->B->B`;
    `ring_mul (k:A ring) ((rho:K->A^2^2) u0$2$1) (rho t0$1$2)`] THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_IMP_INTEGRAL_DOMAIN;
               INTEGRAL_DOMAIN_MUL_EQ_0])];
  ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!s. s IN group_carrier G
        ==> (f:B->B) ((act:K->B->B) s m1) =
            group_mul V (act s m1)
              (group_inv V ((sm:A->B->B) ((rho:K->A^2^2) s$1$1) m1))`
   (LABEL_TAC "n0") THENL
   [X_GEN_TAC `s:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(act:K->B->B) s m1 IN group_carrier V` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "ef1" (fun ef1 -> USE_THEN "s1" (fun s1 ->
      let th1 = MP (SPEC `(act:K->B->B) s m1` ef1)
                   (ASSUME `(act:K->B->B) s m1 IN group_carrier V`) in
      let th2 = MP (SPECL [`s:K`; `m1:B`] s1)
                   (CONJ (ASSUME `(s:K) IN group_carrier G`)
                     (CONJ (ASSUME `(m1:B) IN group_carrier V`)
                           (ASSUME `(act:K->B->B) c m1 = m1`))) in
      FIRST_ASSUM(fun mth ->
        let th3 = MATCH_MP blr_fsplit (CONJ mth (CONJ (CONJUNCT1 th1)
          (CONJ (CONJUNCT1(CONJUNCT2 th1))
                (CONJUNCT1(CONJUNCT2(CONJUNCT2 th1)))))) in
        ACCEPT_TAC(REWRITE_RULE[th2] th3))));
    ALL_TAC]) THEN
  (ABBREV_TAC `m2 = (sm:A->B->B) (ring_inv (k:A ring) ((rho:K->A^2^2) u0$2$1))
                     ((f:B->B) ((act:K->B->B) u0 m1))` THEN
  SUBGOAL_THEN `(act:K->B->B) u0 m1 IN group_carrier V` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "ef1" (fun ef1 -> STRIP_ASSUME_TAC(MP (SPEC
    `(act:K->B->B) u0 m1` ef1)
    (ASSUME `(act:K->B->B) u0 m1 IN group_carrier V`)))) THEN
  (SUBGOAL_THEN `(m2:B) IN group_carrier V /\
                (act:K->B->B) c m2 = group_inv V m2`
   STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m2" THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun mth -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL mth)) THEN
      ASM_REWRITE_TAC[RING_INV] THEN (USE_THEN "ent" (fun ent -> MP_TAC(MP
        (SPEC `u0:K` ent)
    (ASSUME `(u0:K) IN group_carrier G`))) THEN SIMP_TAC[RING_INV]);
      USE_THEN "lsm" (fun lsm -> MODLIN_TAC [] [lsm; RING_INV;
        ASSUME `(act:K->B->B) c ((f:B->B) (act u0 m1)) =
                group_inv V (f (act u0 m1))`])];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!t u. t IN group_carrier G /\ u IN group_carrier G
          ==> (e:B->B) ((act:K->B->B) t ((f:B->B) (act u m1))) =
              (sm:A->B->B) (ring_mul (k:A ring) ((rho:K->A^2^2) t$1$2)
                                     (rho u$2$1)) m1`
   (LABEL_TAC "s3p") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "n0" (fun n0 -> REWRITE_TAC[MP (SPEC `u:K` n0)
      (ASSUME `(u:K) IN group_carrier G`)]) THEN
    USE_THEN "s3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!s. s IN group_carrier G
        ==> (f:B->B) ((act:K->B->B) s m1) =
            (sm:A->B->B) ((rho:K->A^2^2) s$2$1) m2`
   (LABEL_TAC "g2") THENL
 [(X_GEN_TAC `s:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(act:K->B->B) s m1 IN group_carrier V` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "ef1" (fun ef1 -> STRIP_ASSUME_TAC(MP (SPEC
    `(act:K->B->B) s m1` ef1)
    (ASSUME `(act:K->B->B) s m1 IN group_carrier V`))) THEN
  USE_THEN "ent" (fun ent ->
    STRIP_ASSUME_TAC(MP (SPEC `u0:K` ent) (ASSUME `(u0:K) IN group_carrier G`))
    THEN STRIP_ASSUME_TAC(MP (SPEC `s:K` ent) (ASSUME `(s:K) IN group_carrier
      G`))
    THEN STRIP_ASSUME_TAC(MP (SPEC `t0:K` ent)
      (ASSUME `(t0:K) IN group_carrier G`))) THEN
  ABBREV_TAC `x = group_mul V
    ((sm:A->B->B) ((rho:K->A^2^2) u0$2$1) ((f:B->B) ((act:K->B->B) s m1)))
    (group_inv V (sm (rho s$2$1) (f (act u0 m1))))` THEN
  SUBGOAL_THEN `(x:B) IN group_carrier V /\
                (act:K->B->B) c x = group_inv V x`
   STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun mth -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL mth;
        GROUP_MUL; GROUP_INV]);
      USE_THEN "lsm" (fun lsm -> USE_THEN "lmul" (fun lmul ->
        MODLIN_TAC [] [lsm; lmul;
        ASSUME `(act:K->B->B) c ((f:B->B) (act u0 m1)) =
                group_inv V (f (act u0 m1))`;
        ASSUME `(act:K->B->B) c ((f:B->B) (act s m1)) =
                group_inv V (f (act s m1))`]))];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `(e:B->B) ((act:K->B->B) t0 x) = group_id V` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN
    USE_THEN "ef4" (fun ef4 -> USE_THEN "ef5" (fun ef5 ->
    USE_THEN "lmul" (fun lmul -> USE_THEN "lsm" (fun lsm ->
    USE_THEN "s3p" (fun s3p ->
    MODLIN_TAC [] [ef4; ef5; lmul; lsm; s3p])))));
    ALL_TAC]) THEN
  (SUBGOAL_THEN `(act:K->B->B) t0 x IN group_carrier V` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(act:K->B->B) t0 x = (sm:A->B->B) ((rho:K->A^2^2) t0$2$2) x`
   ASSUME_TAC THENL
   [USE_THEN "ef1" (fun ef1 -> USE_THEN "s2" (fun s2 ->
      let th1 = CONJUNCT1(CONJUNCT2(CONJUNCT2(MP (SPEC `(act:K->B->B) t0 x` ef1)
                  (ASSUME `(act:K->B->B) t0 x IN group_carrier V`)))) in
      let th2 = MP (SPECL [`t0:K`; `x:B`] s2)
                  (CONJ (ASSUME `(t0:K) IN group_carrier G`)
                    (CONJ (ASSUME `(x:B) IN group_carrier V`)
                          (ASSUME `(act:K->B->B) c x = group_inv V x`))) in
      FIRST_ASSUM(fun mth ->
        let smx = MP (SPECL [`(rho:K->A^2^2) t0$2$2`; `x:B`]
                       (MATCH_MP MODULE_SMUL mth))
                     (CONJ (ASSUME `(rho:K->A^2^2) t0$2$2 IN ring_carrier k`)
                           (ASSUME `(x:B) IN group_carrier V`)) in
        ACCEPT_TAC(SYM(SIMP_RULE[ASSUME `(e:B->B) ((act:K->B->B) t0 x) =
            group_id V`; th2; GROUP_MUL_LID; smx] th1)))));
    ALL_TAC]) THEN
  (USE_THEN "s4" (fun th -> MP_TAC(MP (SPECL [`t0:K`; `u0:K`; `x:B`] th)
    (CONJ (ASSUME `(t0:K) IN group_carrier G`)
      (CONJ (ASSUME `(u0:K) IN group_carrier G`)
        (CONJ (ASSUME `(x:B) IN group_carrier V`)
              (ASSUME `(act:K->B->B) c x = group_inv V x`)))))) THEN
  USE_THEN "ef2" (fun ef2 -> USE_THEN "aid" (fun aid ->
    let cid = MP (SPEC `c:K` aid) (ASSUME `(c:K) IN group_carrier G`) in
    let fid = CONJUNCT2(MP (SPEC `group_id V:B` ef2)
                (CONJ (ISPEC `V:B group` GROUP_ID) cid)) in
    let u0id = MP (SPEC `u0:K` aid) (ASSUME `(u0:K) IN group_carrier G`) in
    FIRST_ASSUM(fun mth ->
      let smx = MP (SPECL [`(rho:K->A^2^2) t0$2$2`; `x:B`]
                     (MATCH_MP MODULE_SMUL mth))
                   (CONJ (ASSUME `(rho:K->A^2^2) t0$2$2 IN ring_carrier k`)
                         (ASSUME `(x:B) IN group_carrier V`)) in
      REWRITE_TAC[ASSUME `(act:K->B->B) t0 x =
                     (sm:A->B->B) ((rho:K->A^2^2) t0$2$2) x`] THEN
      SIMP_TAC[GROUP_MUL_RINV; smx; u0id; fid]))) THEN
  DISCH_THEN(ASSUME_TAC o SYM)) THEN
  (SUBGOAL_THEN `x:B = group_id V` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_MODULE_SMUL_EQ_ID THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `sm:A->B->B`;
      `ring_mul (k:A ring) ((rho:K->A^2^2) u0$2$1) (rho t0$1$2)`] THEN
    ASM_SIMP_TAC[RING_MUL; FIELD_IMP_INTEGRAL_DOMAIN;
                 INTEGRAL_DOMAIN_MUL_EQ_0];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(sm:A->B->B) ((rho:K->A^2^2) u0$2$1) ((f:B->B) ((act:K->B->B) s m1)) =
    sm (rho s$2$1) (f (act u0 m1))` ASSUME_TAC THENL
   [FIRST_ASSUM(fun mth ->
     let sms = MATCH_MP MODULE_SMUL mth in
     MP_TAC(ISPECL [`V:B group`;
      `(sm:A->B->B) ((rho:K->A^2^2) u0$2$1) ((f:B->B) ((act:K->B->B) s m1))`;
      `(sm:A->B->B) ((rho:K->A^2^2) s$2$1) ((f:B->B) ((act:K->B->B) u0 m1))`]
      blr_eqrule) THEN
     ANTS_TAC THENL [ASM_SIMP_TAC[sms]; DISCH_THEN SUBST1_TAC]) THEN
    ACCEPT_TAC(TRANS (ASSUME `group_mul V
      ((sm:A->B->B) ((rho:K->A^2^2) u0$2$1) ((f:B->B) ((act:K->B->B) s m1)))
      (group_inv V (sm (rho s$2$1) (f (act u0 m1)))) = x`)
      (ASSUME `x:B = group_id V`));
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(f:B->B) ((act:K->B->B) s m1) =
    (sm:A->B->B) (ring_inv (k:A ring) ((rho:K->A^2^2) u0$2$1))
       (sm (rho u0$2$1) (f (act s m1)))` SUBST1_TAC THENL
   [MODLIN_TAC [MP (ISPECL [`k:A ring`; `(rho:K->A^2^2) u0$2$1`]
                      FIELD_MUL_LINV)
                (CONJ (ASSUME `field (k:A ring)`)
                  (CONJ (ASSUME `(rho:K->A^2^2) u0$2$1 IN ring_carrier k`)
                        (ASSUME `~((rho:K->A^2^2) u0$2$1 = ring_0 k)`)))]
     [RING_INV];
    ALL_TAC]) THEN
  (REWRITE_TAC[ASSUME
   `(sm:A->B->B) ((rho:K->A^2^2) u0$2$1) ((f:B->B) ((act:K->B->B) s m1)) =
    sm (rho s$2$1) (f (act u0 m1))`] THEN
  EXPAND_TAC "m2" THEN MODLIN_TAC [] [RING_INV]);
  ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!s. s IN group_carrier G
        ==> (act:K->B->B) s m1 =
            group_mul V ((sm:A->B->B) ((rho:K->A^2^2) s$1$1) m1)
                        (sm (rho s$2$1) m2) /\
            act s m2 = group_mul V (sm (rho s$1$2) m1) (sm (rho s$2$2) m2)`
   (LABEL_TAC "g3") THENL
 [(X_GEN_TAC `s:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(act:K->B->B) s m1 IN group_carrier V /\
                (act:K->B->B) s m2 IN group_carrier V`
   STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "ent" (fun ent ->
    STRIP_ASSUME_TAC(MP (SPEC `u0:K` ent) (ASSUME `(u0:K) IN group_carrier G`))
    THEN STRIP_ASSUME_TAC(MP (SPEC `s:K` ent)
      (ASSUME `(s:K) IN group_carrier G`))) THEN
  SUBGOAL_THEN `(e:B->B) ((act:K->B->B) s m2) =
                (sm:A->B->B) ((rho:K->A^2^2) s$1$2) m1` ASSUME_TAC THENL
   [EXPAND_TAC "m2" THEN
    USE_THEN "ef4" (fun ef4 -> USE_THEN "ef5" (fun ef5 ->
    USE_THEN "lmul" (fun lmul -> USE_THEN "lsm" (fun lsm ->
    USE_THEN "s3p" (fun s3p ->
    MODLIN_TAC [MP (ISPECL [`k:A ring`; `(rho:K->A^2^2) u0$2$1`]
                      FIELD_MUL_LINV)
                (CONJ (ASSUME `field (k:A ring)`)
                  (CONJ (ASSUME `(rho:K->A^2^2) u0$2$1 IN ring_carrier k`)
                        (ASSUME `~((rho:K->A^2^2) u0$2$1 = ring_0 k)`)))]
     [ef4; ef5; lmul; lsm; s3p; RING_INV])))));
    ALL_TAC] THEN
  USE_THEN "ef1" (fun ef1 -> USE_THEN "s1" (fun s1 ->
  USE_THEN "s2" (fun s2 -> USE_THEN "g2" (fun g2 ->
    let d1 = CONJUNCT1(CONJUNCT2(CONJUNCT2(MP (SPEC `(act:K->B->B) s m1` ef1)
               (ASSUME `(act:K->B->B) s m1 IN group_carrier V`)))) in
    let d2 = CONJUNCT1(CONJUNCT2(CONJUNCT2(MP (SPEC `(act:K->B->B) s m2` ef1)
               (ASSUME `(act:K->B->B) s m2 IN group_carrier V`)))) in
    let e1 = MP (SPECL [`s:K`; `m1:B`] s1)
               (CONJ (ASSUME `(s:K) IN group_carrier G`)
                 (CONJ (ASSUME `(m1:B) IN group_carrier V`)
                       (ASSUME `(act:K->B->B) c m1 = m1`))) in
    let f2 = MP (SPECL [`s:K`; `m2:B`] s2)
               (CONJ (ASSUME `(s:K) IN group_carrier G`)
                 (CONJ (ASSUME `(m2:B) IN group_carrier V`)
                       (ASSUME `(act:K->B->B) c m2 = group_inv V m2`))) in
    let f1 = MP (SPEC `s:K` g2) (ASSUME `(s:K) IN group_carrier G`) in
    CONJ_TAC THENL
     [ACCEPT_TAC(SYM(REWRITE_RULE[e1; f1] d1));
      ACCEPT_TAC(SYM(REWRITE_RULE[ASSUME `(e:B->B) ((act:K->B->B) s m2) =
        (sm:A->B->B) ((rho:K->A^2^2) s$1$2) m1`; f2] d2))])))));
  ALL_TAC]) THEN
  (SUBGOAL_THEN `~(m2:B = group_id V)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(m1:B = group_id V)` THEN REWRITE_TAC[] THEN
    USE_THEN "g3" (MP_TAC o CONJUNCT2 o C MP (ASSUME `(t0:K) IN group_carrier
      G`)
      o SPEC `t0:K`) THEN
    USE_THEN "ent" (MP_TAC o C MP (ASSUME `(t0:K) IN group_carrier G`)
      o SPEC `t0:K`) THEN
    FIRST_ASSUM(fun mth -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_ID mth;
      GROUP_MUL_RID; MATCH_MP MODULE_SMUL mth]) THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FIELD_MODULE_SMUL_EQ_ID THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `sm:A->B->B`;
                          `(rho:K->A^2^2) t0$1$2`] THEN
    ASM_REWRITE_TAC[] THEN
    (CONJ_TAC THENL
   [ASM_SMT_TAC[];
    USE_THEN "g3" (fun g3 -> USE_THEN "aid" (fun aid -> USE_THEN "ent"
     (fun ent ->
      let t0g = ASSUME `(t0:K) IN group_carrier G` in
      let th = REWRITE_RULE[ASSUME `m2:B = group_id V`]
                 (CONJUNCT2(MP (SPEC `t0:K` g3) t0g)) in
      let en = MP (SPEC `t0:K` ent) t0g in
      FIRST_ASSUM(fun mth ->
        ACCEPT_TAC(SYM(SIMP_RULE[MP (SPEC `t0:K` aid) t0g;
          MATCH_MP MODULE_SMUL_ID mth; MATCH_MP MODULE_SMUL mth;
          GROUP_MUL_RID; en; ASSUME `(m1:B) IN group_carrier V`] th))))))]);
    ALL_TAC]) THEN
  (EXISTS_TAC `\x:A^2. group_mul V ((sm:A->B->B) (x$1) m1) (sm (x$2) m2)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
 [(REWRITE_TAC[module_homomorphism; group_homomorphism; ring_vector_module;
              RING_VECTOR_GROUP; IN_ELIM_THM; SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN REPEAT STRIP_TAC THEN
  TRY(FIRST_ASSUM(fun mth -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL mth;
        GROUP_MUL] THEN NO_TAC)) THEN
  MODLIN_TAC [] []);
  (MAP_EVERY X_GEN_TAC [`x:A^2`; `y:A^2`] THEN
  REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
  REPEAT DISCH_TAC THEN FIRST_X_ASSUM(fun pe ->
    MP_TAC(AP_TERM `e:B->B` pe) THEN MP_TAC(AP_TERM `f:B->B` pe)) THEN
  USE_THEN "ef2" (fun ef2 -> USE_THEN "ef3" (fun ef3 ->
  USE_THEN "ef4" (fun ef4 -> USE_THEN "ef5" (fun ef5 ->
    let p1 = MP (SPEC `m1:B` ef2) (CONJ (ASSUME `(m1:B) IN group_carrier V`)
               (ASSUME `(act:K->B->B) c m1 = m1`)) in
    let p2 = MP (SPEC `m2:B` ef3) (CONJ (ASSUME `(m2:B) IN group_carrier V`)
               (ASSUME `(act:K->B->B) c m2 = group_inv V m2`)) in
    FIRST_ASSUM(fun mth ->
      ASM_SIMP_TAC[ef4; ef5; p1; p2; MATCH_MP MODULE_SMUL_ID mth;
                   MATCH_MP MODULE_SMUL mth; GROUP_MUL_RID; GROUP_MUL_LID;
                   GROUP_ID]))))) THEN
  REPEAT DISCH_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  CONJ_TAC THEN MATCH_MP_TAC blr_smcancel THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `V:B group`; `sm:A->B->B`] THENL
   [EXISTS_TAC `m1:B`; EXISTS_TAC `m2:B`] THEN
  ASM_REWRITE_TAC[]);
  (MAP_EVERY X_GEN_TAC [`g:K`; `x:A^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix (k:A ring) ((rho:K->A^2^2) g)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(rho:K->A^2^2) g`; `x:A^2`]
         blr_mv2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  UNDISCH_TAC `ring_vector (k:A ring) (x:A^2)` THEN
  REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN STRIP_TAC THEN
  USE_THEN "ent" (fun ent -> STRIP_ASSUME_TAC(MP (SPEC `g:K` ent)
    (ASSUME `(g:K) IN group_carrier G`))) THEN
  USE_THEN "lmul" (fun lmul -> USE_THEN "lsm" (fun lsm ->
  USE_THEN "g3" (fun g3 -> MODLIN_TAC [] [lmul; lsm; g3]))))]));;

prioritize_real();;

the_interface := blrdiagonal_saved_interface;;
