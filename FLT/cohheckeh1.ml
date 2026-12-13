(* ========================================================================= *)
(* Hecke operators on the first cohomology module: their computation from an *)
(* arbitrary section of the right cosets, their naturality in the module and *)
(* their compatibility with the connecting map from the invariants of a      *)
(* short exact sequence.                                                     *)
(* The first cohomology module (the quotient of the crossed homomorphisms by *)
(* the principal ones) and the Hecke operators hcoh_h1 and hcoh_inv are      *)
(* those of FLT/cohtransferhecke.ml; the induced map hcoh_h1_map and the     *)
(* connecting map hcoh_delta0 are defined on that quotient model (the maps   *)
(* of Library/group_cohomology.ml work on the cochain-tuple model). The file *)
(* needs FLT/cohtransferhecke.ml.                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 5 theorems of this file are kept.    *)

needs "FLT/cohtransferhecke.ml";;

(* ------------------------------------------------------------------------- *)
(* The Hecke operator on the first cohomology module from an arbitrary       *)
(* section.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* For a section rr of the right cosets of s2 with slip sg (sg q y = rr(q)   *)
(* y rr(q y)^-1, in s2) and a cocycle fc on s2, the sum over the cosets q    *)
(* of rr(q)^-1 . fc(sg q y) is the corestriction function of fc at y times   *)
(* a principal term, for every y in G.                                       *)
let HCOH_SECTION_SUM_COR_FUN = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s2 (rr:(K->bool)->K)
    (sg:(K->bool)->K->K) (fc:K->B) y.
        group_module r G M act /\ s2 subgroup_of G /\
        FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
        (!q. q IN {right_coset G s2 x | x | x IN group_carrier G}
             ==> rr q IN group_carrier G) /\
        (!q y. q IN {right_coset G s2 x | x | x IN group_carrier G} /\
               y IN group_carrier G
               ==> sg q y IN s2 /\
                   sg q y =
                   group_mul G (group_mul G (rr q) y)
                    (group_inv G (rr (hcoh_cls G s2 (group_mul G (rr q) y)))))
                        /\
        (!s. s IN s2 ==> fc s IN group_carrier(FST M)) /\
        (!s t. s IN s2 /\ t IN s2
               ==> fc(group_mul G s t) = group_mul (FST M) (act s (fc t))
                   (fc s)) /\
        y IN group_carrier G
        ==> group_sum (FST M) {right_coset G s2 x | x | x IN group_carrier G}
              (\q. act (group_inv G (rr q)) (fc (sg q y))) =
            group_mul (FST M)
             (group_mul (FST M) (hcoh_cor_fun G s2 M act fc y)
               (group_sum (FST M) {right_coset G s2 x | x | x IN group_carrier
                   G}
                 (\q. act (group_inv G (rr q))
                       (fc (group_mul G (rr q) (group_inv G (hcoh_rep q)))))))
             (group_inv (FST M)
               (act y (group_sum (FST M)
                        {right_coset G s2 x | x | x IN group_carrier G}
                        (\q. act (group_inv G (rr q))
                              (fc (group_mul G (rr q)
                                    (group_inv G (hcoh_rep q))))))))`,
  let th_coc3 = prove
   (`!r G (M:B group#(A->B->B)) (act:K->B->B) s2 (fc:K->B) t u v.
          group_module r G M act /\ s2 subgroup_of G /\
          (!s. s IN s2 ==> fc s IN group_carrier(FST M)) /\
          (!s t. s IN s2 /\ t IN s2
                 ==> fc(group_mul G s t) = group_mul (FST M) (act s (fc t))
                     (fc s)) /\
          t IN s2 /\ u IN s2 /\ v IN s2
          ==> fc(group_mul G (group_mul G t u) (group_inv G v)) =
              group_mul (FST M) (group_mul (FST M) (act t (fc u)) (fc t))
               (group_inv (FST M)
                 (act (group_mul G (group_mul G t u) (group_inv G v)) (fc v)))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "coc")
       STRIP_ASSUME_TAC)))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
    SUBGOAL_THEN `abelian_group(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
     [UNDISCH_TAC `module (r:A ring) (M:B group#(A->B->B))` THEN
      SPEC_TAC(`M:B group#(A->B->B)`,`M:B group#(A->B->B)`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; module_def] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:K. x IN s2 ==> x IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    ABBREV_TAC `w = group_mul G (group_mul G t u) (group_inv G (v:K))` THEN
    SUBGOAL_THEN `(w:K) IN s2` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[subgroup_of] o
                  check (fun th -> is_binary "subgroup_of" (concl th))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G (w:K) v = group_mul G t u` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN
      SUBGOAL_THEN `(t:K) IN group_carrier G /\ u IN group_carrier G /\
                    v IN group_carrier G` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (FST M) ((act:K->B->B) w (fc v)) (fc w) =
      group_mul (FST(M:B group#(A->B->B))) (act t (fc u)) ((fc:K->B) t)`
    MP_TAC THENL
     [USE_THEN "coc" (fun th ->
        MP_TAC(MP (SPECL [`w:K`; `v:K`] th)
                  (CONJ (ASSUME `(w:K) IN s2`) (ASSUME `(v:K) IN s2`))) THEN
        MP_TAC(MP (SPECL [`t:K`; `u:K`] th)
                  (CONJ (ASSUME `(t:K) IN s2`) (ASSUME `(u:K) IN s2`)))) THEN
      REWRITE_TAC[ASSUME `group_mul G (w:K) v = group_mul G t u`] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(act:K->B->B) w (fc v) IN group_carrier(FST(M:B group#(A->B->B))) /\
      (fc:K->B) w IN group_carrier(FST M)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (FST M) ((act:K->B->B) w (fc v)) (fc w) =
      group_mul (FST(M:B group#(A->B->B))) (fc w) (act w (fc v))`
    SUBST1_TAC THENL
     [UNDISCH_TAC `abelian_group(FST(M:B group#(A->B->B)))` THEN
      REWRITE_TAC[abelian_group] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
        GROUP_MUL_RID]) in
  let th_sec = prove
   (`!G s2 (rr:(K->bool)->K) (sg:(K->bool)->K->K) q y.
          s2 subgroup_of G /\
          (!q. q IN {right_coset G s2 x | x | x IN group_carrier G}
               ==> rr q IN group_carrier G) /\
          (!q y. q IN {right_coset G s2 x | x | x IN group_carrier G} /\
                 y IN group_carrier G
                 ==> sg q y IN s2 /\
                     sg q y =
                     group_mul G (group_mul G (rr q) y)
                      (group_inv G (rr (hcoh_cls G s2 (group_mul G (rr q) y)))))
                          /\
          q IN {right_coset G s2 x | x | x IN group_carrier G} /\
          y IN group_carrier G
          ==> group_mul G (rr q) (group_inv G (hcoh_rep q)) IN s2 /\
              hcoh_cls G s2 (group_mul G (rr q) y) = hcoh_mul_right G y q`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "sig") STRIP_ASSUME_TAC))) THEN
    MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `q:K->bool`] HCOH_REP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(rr:(K->bool)->K) q IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G (rr q) (group_inv G (hcoh_rep q)) IN (s2:K->bool)`
    ASSUME_TAC THENL
     [REMOVE_THEN "sig" (MP_TAC o SPECL
        [`q:K->bool`; `group_mul G (group_inv G ((rr:(K->bool)->K) q))
                                   (hcoh_rep q)`]) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
      SUBGOAL_THEN `group_mul G ((rr:(K->bool)->K) q)
                     (group_mul G (group_inv G (rr q)) (hcoh_rep q)) =
                    hcoh_rep q` SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[hcoh_cls] THEN
      DISCH_THEN(fun th -> MP_TAC(CONJUNCT1 th) THEN
          REWRITE_TAC[CONJUNCT2 th]) THEN
      DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[subgroup_of] (ASSUME
        `(s2:K->bool) subgroup_of G`) |> CONJUNCT2 |> CONJUNCT2 |> CONJUNCT1))
            THEN
      ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[HCOH_MUL_RIGHT_APPLY; hcoh_cls; RIGHT_COSET_EQ; GROUP_MUL;
                 group_div] THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL] THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; GROUP_RULE
     `!G a y b:K. a IN group_carrier G /\ y IN group_carrier G /\
                  b IN group_carrier G
                  ==> group_mul G (group_mul G (group_mul G a y)
                      (group_inv G y)) b =
                      group_mul G a b`]) in
  let th_term = prove
   (`!r G (M:B group#(A->B->B)) (act:K->B->B) s2 (rr:(K->bool)->K)
      (sg:(K->bool)->K->K) (fc:K->B) q y.
          group_module r G M act /\ s2 subgroup_of G /\
          (!q. q IN {right_coset G s2 x | x | x IN group_carrier G}
               ==> rr q IN group_carrier G) /\
          (!q y. q IN {right_coset G s2 x | x | x IN group_carrier G} /\
                 y IN group_carrier G
                 ==> sg q y IN s2 /\
                     sg q y =
                     group_mul G (group_mul G (rr q) y)
                      (group_inv G (rr (hcoh_cls G s2 (group_mul G (rr q) y)))))
                          /\
          (!s. s IN s2 ==> fc s IN group_carrier(FST M)) /\
          (!s t. s IN s2 /\ t IN s2
                 ==> fc(group_mul G s t) = group_mul (FST M) (act s (fc t))
                     (fc s)) /\
          q IN {right_coset G s2 x | x | x IN group_carrier G} /\
          y IN group_carrier G
          ==> act (group_inv G (rr q)) (fc (sg q y)) =
              group_mul (FST M)
               (group_mul (FST M)
                 (act (group_inv G (hcoh_rep q)) (fc (hcoh_slip G s2 q y)))
                 (act (group_inv G (rr q))
                   (fc (group_mul G (rr q) (group_inv G (hcoh_rep q))))))
               (group_inv (FST M)
                 (act y (act (group_inv G (rr (hcoh_mul_right G y q)))
                          (fc (group_mul G (rr (hcoh_mul_right G y q))
                                (group_inv G (hcoh_rep
                                    (hcoh_mul_right G y q))))))))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sig")
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "coc")
         STRIP_ASSUME_TAC)))))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
    SUBGOAL_THEN `!x:K. x IN s2 ==> x IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `hcoh_mul_right G (y:K) q IN
      {right_coset G s2 x | x | x IN group_carrier (G:K group)}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `y:K`] HCOH_MUL_RIGHT_BIJ) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM(CONJUNCT1 th)]) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `rr:(K->bool)->K`;
      `sg:(K->bool)->K->K`; `q:K->bool`; `y:K`] th_sec) THEN
    MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `rr:(K->bool)->K`;
      `sg:(K->bool)->K->K`; `hcoh_mul_right G (y:K) q`; `y:K`] th_sec) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `q:K->bool`] HCOH_REP) THEN
    MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `hcoh_mul_right G (y:K) q`]
      HCOH_REP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(rr:(K->bool)->K) q IN group_carrier G /\
                  rr (hcoh_mul_right G y q) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `hcoh_slip G s2 q (y:K) IN s2` ASSUME_TAC THENL
     [MATCH_MP_TAC HCOH_SLIP_IN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(sg:(K->bool)->K->K) q y =
      group_mul G (group_mul G (group_mul G (rr q) (group_inv G (hcoh_rep q)))
                               (hcoh_slip G s2 q y))
       (group_inv G (group_mul G (rr (hcoh_mul_right G y q))
                     (group_inv G (hcoh_rep (hcoh_mul_right G y q)))))`
    SUBST1_TAC THENL
     [REMOVE_THEN "sig" (MP_TAC o SPECL [`q:K->bool`; `y:K`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      REWRITE_TAC[hcoh_slip] THEN ASM_SIMP_TAC[GSYM HCOH_MUL_RIGHT_APPLY] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; HCOH_REP; GROUP_RULE
       `!G a b y c d:K.
          a IN group_carrier G /\ b IN group_carrier G /\ y IN group_carrier G
              /\
          c IN group_carrier G /\ d IN group_carrier G
          ==> group_mul G (group_mul G (group_mul G a (group_inv G b))
                            (group_mul G (group_mul G b y) (group_inv G c)))
               (group_inv G (group_mul G d (group_inv G c))) =
              group_mul G (group_mul G a y) (group_inv G d)`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
      `act:K->B->B`; `s2:K->bool`; `fc:K->B`;
      `group_mul G ((rr:(K->bool)->K) q) (group_inv G (hcoh_rep q))`;
      `hcoh_slip G s2 q (y:K)`;
      `group_mul G ((rr:(K->bool)->K) (hcoh_mul_right G y q))
                   (group_inv G (hcoh_rep (hcoh_mul_right G y q)))`]
     th_coc3) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G ((rr:(K->bool)->K) q))
       (group_mul G (group_mul G (group_mul G (rr q) (group_inv G (hcoh_rep q)))
                                 (hcoh_slip G s2 q y))
         (group_inv G (group_mul G (rr (hcoh_mul_right G y q))
                       (group_inv G (hcoh_rep (hcoh_mul_right G y q)))))) =
      group_mul G y (group_inv G (rr (hcoh_mul_right G y q)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[hcoh_slip] THEN ASM_SIMP_TAC[GSYM HCOH_MUL_RIGHT_APPLY] THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; HCOH_REP; GROUP_RULE
       `!G a b y c d:K.
          a IN group_carrier G /\ b IN group_carrier G /\ y IN group_carrier G
              /\
          c IN group_carrier G /\ d IN group_carrier G
          ==> group_mul G (group_inv G a)
               (group_mul G (group_mul G (group_mul G a (group_inv G b))
                            (group_mul G (group_mul G b y) (group_inv G c)))
               (group_inv G (group_mul G d (group_inv G c)))) =
              group_mul G y (group_inv G d)`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G ((rr:(K->bool)->K) q))
       (group_mul G (rr q) (group_inv G (hcoh_rep q))) =
      group_inv G (hcoh_rep q)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(group_mul G ((rr:(K->bool)->K) q) (group_inv G (hcoh_rep q)))
         IN group_carrier G /\ (group_mul G ((rr:(K->bool)->K)
         (hcoh_mul_right G y q)) (group_inv G (hcoh_rep
         (hcoh_mul_right G y q)))) IN group_carrier G /\
      (group_mul G (group_mul G (group_mul G ((rr:(K->bool)->K) q) (group_inv G
          (hcoh_rep q))) (hcoh_slip G s2 q y)) (group_inv G (group_mul G
          ((rr:(K->bool)->K) (hcoh_mul_right G y q)) (group_inv G (hcoh_rep
          (hcoh_mul_right G y q)))))) IN group_carrier G
          /\ group_inv G (rr q) IN group_carrier G /\
      (fc:K->B) (hcoh_slip G s2 q y) IN group_carrier (FST(M:B group#(A->B->B)))
          /\
      fc (group_mul G ((rr:(K->bool)->K) q) (group_inv G (hcoh_rep q)))
          IN group_carrier (FST M) /\ fc (group_mul G ((rr:(K->bool)->K)
          (hcoh_mul_right G y q)) (group_inv G (hcoh_rep
          (hcoh_mul_right G y q)))) IN group_carrier (FST M)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (FST(M:B group#(A->B->B)))
       ((act:K->B->B) (group_mul G ((rr:(K->bool)->K) q) (group_inv G
           (hcoh_rep q))) ((fc:K->B) (hcoh_slip G s2 q y))) (fc (group_mul G
           ((rr:(K->bool)->K) q) (group_inv G (hcoh_rep q))))
      IN group_carrier (FST M) /\
      act (group_mul G (group_mul G (group_mul G ((rr:(K->bool)->K) q)
          (group_inv G (hcoh_rep q))) (hcoh_slip G s2 q y)) (group_inv G
          (group_mul G ((rr:(K->bool)->K) (hcoh_mul_right G y q)) (group_inv G
          (hcoh_rep (hcoh_mul_right G y q)))))) (fc (group_mul G
          ((rr:(K->bool)->K) (hcoh_mul_right G y q)) (group_inv G (hcoh_rep
          (hcoh_mul_right G y q))))) IN group_carrier (FST M) /\
      act (group_mul G ((rr:(K->bool)->K) q) (group_inv G (hcoh_rep q))) (fc
          (hcoh_slip G s2 q y)) IN group_carrier (FST M) /\
      fc (hcoh_slip G s2 q y) IN group_carrier (FST M) /\
      fc (group_mul G ((rr:(K->bool)->K) q) (group_inv G (hcoh_rep q)))
          IN group_carrier (FST M) /\
      fc (group_mul G ((rr:(K->bool)->K) (hcoh_mul_right G y q)) (group_inv G
          (hcoh_rep (hcoh_mul_right G y q)))) IN group_carrier (FST M) /\
      (group_mul G ((rr:(K->bool)->K) q) (group_inv G (hcoh_rep q)))
          IN group_carrier G /\ (group_mul G ((rr:(K->bool)->K)
          (hcoh_mul_right G y q)) (group_inv G (hcoh_rep
          (hcoh_mul_right G y q)))) IN group_carrier G /\
      (group_mul G (group_mul G (group_mul G ((rr:(K->bool)->K) q) (group_inv G
          (hcoh_rep q))) (hcoh_slip G s2 q y)) (group_inv G (group_mul G
          ((rr:(K->bool)->K) (hcoh_mul_right G y q)) (group_inv G (hcoh_rep
          (hcoh_mul_right G y q)))))) IN group_carrier G
          /\ group_inv G (rr q) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    UNDISCH_TAC
     `!g h x. g IN group_carrier G /\ h IN group_carrier G /\
              x IN group_carrier (FST(M:B group#(A->B->B)))
              ==> (act:K->B->B) (group_mul G g h) x = act g (act h x)` THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; GROUP_MUL; GROUP_INV])) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN `abelian_group(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [UNDISCH_TAC `module (r:A ring) (M:B group#(A->B->B))` THEN
    SPEC_TAC(`M:B group#(A->B->B)`,`M:B group#(A->B->B)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; module_def] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:K. x IN s2 ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN {right_coset G s2 x | x | x IN group_carrier (G:K group)}
        ==> hcoh_mul_right G (y:K) q IN
              {right_coset G s2 x | x | x IN group_carrier G} /\
            (act:K->B->B) (group_inv G (hcoh_rep q))
              (fc (hcoh_slip G s2 q y)) IN
              group_carrier(FST(M:B group#(A->B->B))) /\
            act (group_inv G (rr q))
              (fc (group_mul G (rr q) (group_inv G (hcoh_rep q)))) IN
              group_carrier(FST M)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `hcoh_mul_right G (y:K) q IN
      {right_coset G s2 x | x | x IN group_carrier (G:K group)}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:K group`; `s2:K->bool`;
         `y:K`] HCOH_MUL_RIGHT_BIJ) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM(CONJUNCT1 th)])
          THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `rr:(K->bool)->K`;
      `sg:(K->bool)->K->K`; `q:K->bool`; `y:K`] th_sec) THEN
    MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `q:K->bool`] HCOH_REP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `hcoh_slip G s2 q (y:K) IN s2` ASSUME_TAC THENL
     [MATCH_MP_TAC HCOH_SLIP_IN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(rr:(K->bool)->K) q IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `group_sum (FST(M:B group#(A->B->B)))
     {right_coset G s2 x | x | x IN group_carrier (G:K group)}
     (\q. group_mul (FST M)
           (group_mul (FST M)
             ((act:K->B->B) (group_inv G (hcoh_rep q))
               (fc (hcoh_slip G s2 q y)))
             (act (group_inv G (rr q))
               (fc (group_mul G (rr q) (group_inv G (hcoh_rep q))))))
           (group_inv (FST M)
             (act y (act (group_inv G (rr (hcoh_mul_right G y q)))
                      (fc (group_mul G (rr (hcoh_mul_right G y q))
                            (group_inv G (hcoh_rep
                                (hcoh_mul_right G y q)))))))))`
  THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC th_term THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[hcoh_cor_fun; RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(act:K->B->B) y
     (group_sum (FST(M:B group#(A->B->B)))
       {right_coset G s2 x | x | x IN group_carrier (G:K group)}
       (\q. act (group_inv G (rr q))
             (fc (group_mul G (rr q) (group_inv G (hcoh_rep q)))))) =
    group_sum (FST M) {right_coset G s2 x | x | x IN group_carrier G}
     (\q. act y (act (group_inv G (rr (hcoh_mul_right G y q)))
                  (fc (group_mul G (rr (hcoh_mul_right G y q))
                        (group_inv G (hcoh_rep (hcoh_mul_right G y q)))))))`
   SUBST1_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `FST(M:B group#(A->B->B))`;
                   `y:K`;
                   `\q. (act:K->B->B) (group_inv G ((rr:(K->bool)->K) q))
                         (fc (group_mul G (rr q) (group_inv G
                             (hcoh_rep q))))`]
                  HCOH_SUM_MUL_RIGHT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`;
                   `(act:K->B->B) y`;
                   `{right_coset G s2 x | x | x IN group_carrier
                       (G:K group)}`;
                   `\q. (act:K->B->B)
                         (group_inv G ((rr:(K->bool)->K)
                             (hcoh_mul_right G y q)))
                         (fc (group_mul G (rr (hcoh_mul_right G y q))
                               (group_inv G (hcoh_rep
                                   (hcoh_mul_right G y q)))))`]
                  GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[FINITE_RESTRICT];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN {right_coset G s2 x | x | x IN group_carrier (G:K group)}
        ==> (act:K->B->B) y
             (act (group_inv G ((rr:(K->bool)->K) (hcoh_mul_right G y q)))
               (fc (group_mul G (rr (hcoh_mul_right G y q))
                     (group_inv G (hcoh_rep (hcoh_mul_right G y q)))))) IN
            group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv (FST(M:B group#(A->B->B)))
     (group_sum (FST M)
       {right_coset G s2 x | x | x IN group_carrier (G:K group)}
       (\q. (act:K->B->B) y
             (act (group_inv G ((rr:(K->bool)->K) (hcoh_mul_right G y q)))
               (fc (group_mul G (rr (hcoh_mul_right G y q))
                     (group_inv G (hcoh_rep (hcoh_mul_right G y q)))))))) =
    group_sum (FST M) {right_coset G s2 x | x | x IN group_carrier G}
     (\q. group_inv (FST M)
           (act y (act (group_inv G (rr (hcoh_mul_right G y q)))
                    (fc (group_mul G (rr (hcoh_mul_right G y q))
                          (group_inv G (hcoh_rep
                              (hcoh_mul_right G y q))))))))`
   SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_INV THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    REWRITE_TAC[pairwise] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ASSUME `abelian_group(FST(M:B group#(A->B->B)))`) THEN
    REWRITE_TAC[abelian_group] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let s1 = rand(lhand(lhand(rand w))) and s2' = rand(rand(lhand(rand w))) in
    MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`;
       `{right_coset G s2 x | x | x IN group_carrier (G:K group)}`;
       s1; s2'] GROUP_SUM_MUL)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    REWRITE_TAC[pairwise] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ASSUME `abelian_group(FST(M:B group#(A->B->B)))`) THEN
    REWRITE_TAC[abelian_group] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]] THEN
  MATCH_MP_TAC GROUP_SUM_MUL THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_INV; GROUP_MUL] THEN
  REWRITE_TAC[pairwise] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `abelian_group(FST(M:B group#(A->B->B)))`) THEN
  REWRITE_TAC[abelian_group] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]);;

(* The Hecke operator on the first cohomology module may be computed with an *)
(* arbitrary section rr of the right cosets of s2 and its slip sg (sg q y =  *)
(* rr(q) y rr(q y)^-1, in s2): if g is the crossed homomorphism y |-> the    *)
(* sum over the cosets q of rr(q)^-1 . tphi(f(c(sg q y))), the class of g is *)
(* the image of the class of f under the Hecke operator.                     *)
let HCOH_H1_EQ_OF_SECTION = prove
 (`!r G s1 s2 (c:K->K) (M:B group#(A->B->B)) act tphi (rr:(K->bool)->K)
    (sg:(K->bool)->K->K) f g.
        group_module r G M act /\ s1 subgroup_of G /\ s2 subgroup_of G /\
        FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
        group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                           c /\
        module_homomorphism r (M,M) tphi /\
        hcoh_is_twist s2 c M act tphi /\
        (!q. q IN {right_coset G s2 x | x | x IN group_carrier G}
             ==> rr q IN group_carrier G) /\
        (!q y. q IN {right_coset G s2 x | x | x IN group_carrier G} /\
               y IN group_carrier G
               ==> sg q y IN s2 /\
                   sg q y =
                   group_mul G (group_mul G (rr q) y)
                    (group_inv G (rr (hcoh_cls G s2 (group_mul G (rr q) y)))))
                        /\
        f IN crossed_homomorphisms G M act /\
        g IN crossed_homomorphisms G M act /\
        (!y. y IN group_carrier G
             ==> g y =
                 group_sum (FST M)
                  {right_coset G s2 x | x | x IN group_carrier G}
                  (\q. act (group_inv G (rr q)) (tphi (f (c (sg q y))))))
        ==> hcoh_h1pi G M act g =
            hcoh_h1 G s2 c M act tphi (hcoh_h1pi G M act f)`,
  let th_abel = prove
   (`!G z u v:B.
          abelian_group G /\ z IN group_carrier G /\ u IN group_carrier G /\
          v IN group_carrier G
          ==> group_mul G (group_mul G (group_mul G z u) v) (group_inv G z) =
              group_mul G v u`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul G (group_mul G z u) v = group_mul G z (group_mul G v (u:B))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC] THEN AP_TERM_TAC THEN
      ASM_MESON_TAC[abelian_group];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G z (group_mul G v u) = group_mul G (group_mul G v u) (z:B)`
    SUBST1_TAC THENL
     [ASM_MESON_TAC[abelian_group; GROUP_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> LABEL_TAC "gdef" (last(CONJUNCTS th)) THEN
                       STRIP_ASSUME_TAC th) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`;
                 `c:K->K`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `tphi:B->B`; `f:K->B`] HCOH_H1_H1PI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`;
                 `c:K->K`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `tphi:B->B`; `f:K->B`] HCOH_Z1_IN_CROSSED_HOMOMORPHISMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN `abelian_group(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [UNDISCH_TAC `module (r:A ring) (M:B group#(A->B->B))` THEN
    SPEC_TAC(`M:B group#(A->B->B)`,`M:B group#(A->B->B)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; module_def] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN s2
        ==> (tphi:B->B) (f ((c:K->K) s)) IN
            group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:K->K) s IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                           (c:K->K)` THEN
      ASM_SIMP_TAC[group_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[subgroup_of; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:K->B) (c(s:K)) IN group_carrier(FST(M:B group#(A->B->B)))`
    MP_TAC THENL
     [UNDISCH_TAC
       `(f:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act` THEN
      REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `module_homomorphism r (M:B group#(A->B->B),M) tphi` THEN
    SPEC_TAC(`M:B group#(A->B->B)`,`M:B group#(A->B->B)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; module_homomorphism; group_homomorphism;
                SUBSET; FORALL_IN_IMAGE; FST] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t. s IN s2 /\ t IN s2
          ==> (tphi:B->B) (f ((c:K->K) (group_mul G s t))) =
              group_mul (FST(M:B group#(A->B->B))) (act s (tphi (f (c t))))
                        (tphi (f (c s)))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:K`; `t:K`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`;
                   `c:K->K`; `M:B group#(A->B->B)`; `act:K->B->B`;
                   `tphi:B->B`; `f:K->B`; `s:K`; `t:K`]
                  HCOH_TRANSPORT_COCYCLE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`r:A ring`;
      `FST(product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))`;
      `SND(product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))`; t]
     SUBMODULE_IMP_SUBGROUP) THEN
    REWRITE_TAC[PAIR] THEN
    ASM_SIMP_TAC[SUBMODULE_CROSSED_HOMOMORPHISMS;
                 SUBMODULE_PRINCIPAL_CROSSED_HOMOMORPHISMS] THEN
    DISCH_TAC)
   [`crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`;
    `principal_crossed_homomorphisms G (M:B group#(A->B->B))
        (act:K->B->B)`] THEN
  SUBGOAL_THEN
   `principal_crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)
       subgroup_of
    subgroup_generated
     (FST(product_module (group_carrier G) (\g:K. M:B group#(A->B->B))))
     (crossed_homomorphisms G M act)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_SMT_TAC[PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[hcoh_h1pi] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[GROUP_DIV_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[group_div;
              principal_crossed_homomorphisms; IN_IMAGE; product_module;
              PRODUCT_GROUP; FST] THEN
  EXISTS_TAC
   `group_inv (FST(M:B group#(A->B->B)))
     (group_sum (FST M) {right_coset G s2 x | x | x IN group_carrier
         (G:K group)}
       (\q. (act:K->B->B) (group_inv G ((rr:(K->bool)->K) q))
             ((tphi:B->B) (f ((c:K->K)
                (group_mul G (rr q) (group_inv G (hcoh_rep q))))))))` THEN
  SIMP_TAC[GROUP_SUM; GROUP_INV] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `y:K` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "gdef" (fun th ->
    REWRITE_TAC[MATCH_MP th (ASSUME `(y:K) IN group_carrier G`)]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `s2:K->bool`; `rr:(K->bool)->K`;
                 `sg:(K->bool)->K->K`; `\s:K. (tphi:B->B) (f ((c:K->K) s))`;
                 `y:K`] HCOH_SECTION_SUM_COR_FUN) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM hcoh_z1] THEN
  SUBGOAL_THEN
   `hcoh_z1 G s2 c M act tphi (f:K->B) (y:K) IN
    group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `hcoh_z1 G s2 c M act tphi (f:K->B) IN
      crossed_homomorphisms G (M:B group#(A->B->B)) act` THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV_INV; GROUP_SUM] THEN
  MATCH_MP_TAC th_abel THEN ASM_SIMP_TAC[GROUP_SUM; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* Naturality in the module.                                                 *)
(* ------------------------------------------------------------------------- *)

(* A homomorphism of G-modules maps the carrier into the carrier and         *)
(* preserves the group operation, the inverse and the action of G.           *)
let GROUP_MODULE_HOMOMORPHISM_PRESERVES = prove
 (`!(r:A ring) (G:K group) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (act:K->B->B) (act':K->C->C) (u:B->C).
     group_module_homomorphism r G (M,N) (act,act') u
     ==> (!x. x IN group_carrier(FST M) ==> u x IN group_carrier(FST N)) /\
         (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
                ==> u(group_mul (FST M) x y) = group_mul (FST N) (u x) (u y)) /\
         (!x. x IN group_carrier(FST M)
              ==> u(group_inv (FST M) x) = group_inv (FST N) (u x)) /\
         (!g x. g IN group_carrier G /\ x IN group_carrier(FST M)
                ==> u(act g x) = act' g (u x))`,
  REWRITE_TAC[FORALL_PAIR_THM; group_module_homomorphism;
              module_homomorphism; FST] THEN
  SMT_TAC[GROUP_HOMOMORPHISM_MUL; GROUP_HOMOMORPHISM_INV;
            group_homomorphism; SUBSET; FUN_IN_IMAGE]);;

(* The map of first cohomology modules induced by a homomorphism u of        *)
(* G-modules from M to N: the class of u o f for a chosen crossed            *)
(* homomorphism f of the class (the functorial map of the first group        *)
(* cohomology along the identity of G).                                      *)
let hcoh_h1_map = new_definition
 `hcoh_h1_map (G:K group) (N:C group#(A->C->C)) (act':K->C->C) (u:B->C)
              (x:(K->B)->bool) =
        hcoh_h1pi G N act'
         (RESTRICTION (group_carrier G) (\g. u ((@f. f IN x) g)))`;;

(* The Hecke operator on the first cohomology module is natural in the       *)
(* module: for a homomorphism u of G-modules with u o tphiA = tphiB o u it   *)
(* commutes with the induced map.                                            *)
let HCOH_H1_NATURAL = prove
 (`!(r:A ring) (G:K group) s1 s2 (c:K->K) (M:B group#(A->B->B))
    (N:C group#(A->C->C)) (act:K->B->B) (act':K->C->C) (u:B->C) tphiA tphiB
    (w:(K->B)->bool).
        group_module r G M act /\ group_module r G N act' /\
        s1 subgroup_of G /\ s2 subgroup_of G /\
        FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
        group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                           c /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        module_homomorphism r (M,M) tphiA /\ hcoh_is_twist s2 c M act tphiA /\
        module_homomorphism r (N,N) tphiB /\ hcoh_is_twist s2 c N act' tphiB /\
        (!a. a IN group_carrier(FST M) ==> u(tphiA a) = tphiB(u a)) /\
        w IN group_carrier(FST(hcoh_h1_space G M act))
        ==> hcoh_h1 G s2 c N act' tphiB (hcoh_h1_map G N act' u w) =
            hcoh_h1_map G N act' u (hcoh_h1 G s2 c M act tphiA w)`,
  let th_comp = prove
   (`!(r:A ring) (G:K group) (M:B group#(A->B->B)) (N:C group#(A->C->C))
      (act:K->B->B) (act':K->C->C) (u:B->C) (f:K->B).
          group_module r G M act /\
          group_module_homomorphism r G (M,N) (act,act') u /\
          f IN crossed_homomorphisms G M act
          ==> RESTRICTION (group_carrier G) (\g. u (f g)) IN
              crossed_homomorphisms G N act'`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_HOMOMORPHISM_PRESERVES)
        THEN
    UNDISCH_TAC
     `(f:K->B) IN crossed_homomorphisms (G:K group) (M:B group#(A->B->B))
                                       (act:K->B->B)` THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
                RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]) in
  let th_desc = prove
   (`!(r:A ring) (G:K group) (M:B group#(A->B->B)) (N:C group#(A->C->C))
      (act:K->B->B) (act':K->C->C) (u:B->C) (f:K->B) f'.
          group_module r G M act /\ group_module r G N act' /\
          group_module_homomorphism r G (M,N) (act,act') u /\
          f IN crossed_homomorphisms G M act /\
          f' IN crossed_homomorphisms G M act /\
          hcoh_h1pi G M act f = hcoh_h1pi G M act f'
          ==> hcoh_h1pi G N act' (RESTRICTION (group_carrier G) (\g. u (f g))) =
              hcoh_h1pi G N act' (RESTRICTION (group_carrier G) (\g. u
                  (f' g)))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_HOMOMORPHISM_PRESERVES)
        THEN
    SUBGOAL_THEN
     `RESTRICTION (group_carrier G) (\g. (u:B->C) (f g)) IN
        crossed_homomorphisms G (N:C group#(A->C->C)) (act':K->C->C) /\
      RESTRICTION (group_carrier G) (\g. u ((f':K->B) g)) IN
        crossed_homomorphisms G N act'`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC th_comp THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `M:B group#(A->B->B)`; `act:K->B->B`]
      THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`] GROUP_MODULE_ACTION) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                   `act':K->C->C`] GROUP_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    MAP_EVERY (fun t ->
      MP_TAC(ISPECL [`r:A ring`;
        `FST(product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))`;
        `SND(product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))`; t]
       SUBMODULE_IMP_SUBGROUP) THEN
      REWRITE_TAC[PAIR] THEN
      ASM_SIMP_TAC[SUBMODULE_CROSSED_HOMOMORPHISMS;
                   SUBMODULE_PRINCIPAL_CROSSED_HOMOMORPHISMS] THEN
      DISCH_TAC)
     [`crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`;
      `principal_crossed_homomorphisms G (M:B group#(A->B->B))
          (act:K->B->B)`] THEN
    MAP_EVERY (fun t ->
      MP_TAC(ISPECL [`r:A ring`;
        `FST(product_module (group_carrier G) (\g:K. N:C group#(A->C->C)))`;
        `SND(product_module (group_carrier G) (\g:K. N:C group#(A->C->C)))`; t]
       SUBMODULE_IMP_SUBGROUP) THEN
      REWRITE_TAC[PAIR] THEN
      ASM_SIMP_TAC[SUBMODULE_CROSSED_HOMOMORPHISMS;
                   SUBMODULE_PRINCIPAL_CROSSED_HOMOMORPHISMS] THEN
      DISCH_TAC)
     [`crossed_homomorphisms G (N:C group#(A->C->C)) (act':K->C->C)`;
      `principal_crossed_homomorphisms G (N:C group#(A->C->C))
          (act':K->C->C)`] THEN
    SUBGOAL_THEN
     `principal_crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)
         subgroup_of
      subgroup_generated
       (FST(product_module (group_carrier G) (\g:K. M:B group#(A->B->B))))
       (crossed_homomorphisms G M act) /\
      principal_crossed_homomorphisms G (N:C group#(A->C->C)) (act':K->C->C)
         subgroup_of
      subgroup_generated
       (FST(product_module (group_carrier G) (\g:K. N:C group#(A->C->C))))
       (crossed_homomorphisms G N act')`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
      ASM_SMT_TAC[PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[hcoh_h1pi] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[GROUP_DIV_SUBGROUP_GENERATED] THEN
    REWRITE_TAC[group_div; principal_crossed_homomorphisms; IN_IMAGE;
                product_module; PRODUCT_GROUP; FST] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN DISCH_THEN(LABEL_TAC "pt") THEN
    EXISTS_TAC `(u:B->C) a` THEN CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `g:K` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "pt" (MP_TAC o SPEC `g:K`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:K->B) g IN group_carrier(FST(M:B group#(A->B->B))) /\
      (f':K->B) g IN group_carrier(FST M)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(f:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B))
                                  (act:K->B->B)` THEN
      UNDISCH_TAC `(f':K->B) IN crossed_homomorphisms G (M:B group#(A->B->B))
                                  (act:K->B->B)` THEN
      REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (FST(N:C group#(A->C->C))) ((u:B->C) ((f:K->B) g))
        (group_inv (FST N) (u ((f':K->B) g))) =
      u (group_mul (FST(M:B group#(A->B->B))) (f g) (group_inv (FST M) (f' g)))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_INV]) in
  let th_maph1pi = prove
   (`!(r:A ring) (G:K group) (M:B group#(A->B->B)) (N:C group#(A->C->C))
      (act:K->B->B) (act':K->C->C) (u:B->C) (f:K->B).
          group_module r G M act /\ group_module r G N act' /\
          group_module_homomorphism r G (M,N) (act,act') u /\
          f IN crossed_homomorphisms G M act
          ==> hcoh_h1_map G N act' u (hcoh_h1pi G M act f) =
              hcoh_h1pi G N act' (RESTRICTION (group_carrier G) (\g. u (f g)))`,
    REPEAT STRIP_TAC THEN
    MAP_EVERY (fun t ->
      MP_TAC(ISPECL [`r:A ring`;
        `FST(product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))`;
        `SND(product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))`; t]
       SUBMODULE_IMP_SUBGROUP) THEN
      REWRITE_TAC[PAIR] THEN
      ASM_SIMP_TAC[SUBMODULE_CROSSED_HOMOMORPHISMS;
                   SUBMODULE_PRINCIPAL_CROSSED_HOMOMORPHISMS] THEN
      DISCH_TAC)
     [`crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`;
      `principal_crossed_homomorphisms G (M:B group#(A->B->B))
          (act:K->B->B)`] THEN
    SUBGOAL_THEN
     `principal_crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)
         subgroup_of
      subgroup_generated
       (FST(product_module (group_carrier G) (\g:K. M:B group#(A->B->B))))
       (crossed_homomorphisms G M act)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
      ASM_MESON_TAC[PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[hcoh_h1_map] THEN
    ABBREV_TAC `y = @g:K->B. g IN hcoh_h1pi G (M:B group#(A->B->B))
        (act:K->B->B)
        f` THEN
    SUBGOAL_THEN `(y:K->B) IN hcoh_h1pi G (M:B group#(A->B->B)) (act:K->B->B) f`
    (MP_TAC o REWRITE_RULE[hcoh_h1pi; RIGHT_COSET_AS_IMAGE; IN_IMAGE]) THENL
     [EXPAND_TAC "y" THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `f:K->B` THEN
      REWRITE_TAC[hcoh_h1pi; RIGHT_COSET_AS_IMAGE; IN_IMAGE] THEN
      EXISTS_TAC
       `group_id(subgroup_generated
         (FST(product_module (group_carrier G) (\g:K. M:B group#(A->B->B))))
         (crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)))` THEN
      ASM_SMT_TAC[subgroup_of; GROUP_MUL_LID;
                    CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:K->B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(p:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B))
        (act:K->B->B)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET; SUBSET];
         ALL_TAC] THEN
    MATCH_MP_TAC th_desc THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `M:B group#(A->B->B)`; `act:K->B->B`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_mul
       (subgroup_generated
        (FST(product_module (group_carrier G) (\g:K. M:B group#(A->B->B))))
        (crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B))) p f IN
      crossed_homomorphisms G M act`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_MUL; CARRIER_SUBGROUP_GENERATED_SUBGROUP];
         ALL_TAC] THEN
    ASM_REWRITE_TAC[hcoh_h1pi] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID; CARRIER_SUBGROUP_GENERATED_SUBGROUP]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
    `FST(product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))`;
    `SND(product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))`;
    `crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`]
   SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[SUBMODULE_CROSSED_HOMOMORPHISMS] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?f:K->B. f IN crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)
             /\ w = hcoh_h1pi G M act f`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`] HCOH_H1PI_SURJECTIVE) THEN
    UNDISCH_TAC
     `(w:(K->B)->bool) IN
      group_carrier(FST(hcoh_h1_space G (M:B group#(A->B->B))
                                       (act:K->B->B)))` THEN
    REWRITE_TAC[hcoh_h1_space; QUOTIENT_MODULE_ALT] THEN
    ASM_REWRITE_TAC[module_epimorphism; group_epimorphism; FST] THEN
    DISCH_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_IMAGE]) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier G) (\g. (u:B->C) ((f:K->B) g)) IN
      crossed_homomorphisms G (N:C group#(A->C->C)) (act':K->C->C) /\
    hcoh_z1 G s2 c (M:B group#(A->B->B)) act tphiA (f:K->B) IN
      crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC th_comp THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `M:B group#(A->B->B)`; `act:K->B->B`]
      THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HCOH_Z1_IN_CROSSED_HOMOMORPHISMS THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `s1:K->bool`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
    `N:C group#(A->C->C)`; `act:K->B->B`; `act':K->C->C`; `u:B->C`;
    `f:K->B`] th_maph1pi) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`;
                 `c:K->K`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `tphiA:B->B`; `f:K->B`] HCOH_H1_H1PI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
    `N:C group#(A->C->C)`; `act:K->B->B`; `act':K->C->C`; `u:B->C`;
    `hcoh_z1 G s2 c (M:B group#(A->B->B)) act tphiA (f:K->B)`]
    th_maph1pi) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`;
                 `c:K->K`; `N:C group#(A->C->C)`; `act':K->C->C`;
                 `tphiB:C->C`;
                 `RESTRICTION (group_carrier G) (\g. (u:B->C) ((f:K->B) g))`]
                HCOH_H1_H1PI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_HOMOMORPHISM_PRESERVES)
      THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`;
                 `act':K->C->C`] GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abelian_group(FST(M:B group#(A->B->B))) /\
    abelian_group(FST(N:C group#(A->C->C))) /\
    group_homomorphism (FST M,FST N) (u:B->C)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `module (r:A ring) (M:B group#(A->B->B))` THEN
      SPEC_TAC(`M:B group#(A->B->B)`,`M:B group#(A->B->B)`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; module_def] THEN SIMP_TAC[];
      UNDISCH_TAC `module (r:A ring) (N:C group#(A->C->C))` THEN
      SPEC_TAC(`N:C group#(A->C->C)`,`N:C group#(A->C->C)`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; module_def] THEN SIMP_TAC[];
      UNDISCH_TAC
       `group_module_homomorphism r G (M:B group#(A->B->B),N:C group#(A->C->C))
          (act:K->B->B,act':K->C->C) (u:B->C)` THEN
      REWRITE_TAC[group_module_homomorphism] THEN
      SPEC_TAC(`N:C group#(A->C->C)`,`N:C group#(A->C->C)`) THEN
      SPEC_TAC(`M:B group#(A->B->B)`,`M:B group#(A->B->B)`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; module_homomorphism; FST] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; hcoh_z1; hcoh_cor_fun; RESTRICTION] THEN
  X_GEN_TAC `y:K` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!q. q IN {right_coset G s2 x | x | x IN group_carrier (G:K group)}
        ==> (c:K->K) (hcoh_slip G s2 q y) IN group_carrier G /\
            group_inv G (hcoh_rep q) IN group_carrier G /\
            (f:K->B) (c (hcoh_slip G s2 q y)) IN
              group_carrier(FST(M:B group#(A->B->B))) /\
            (tphiA:B->B) (f (c (hcoh_slip G s2 q y))) IN group_carrier(FST M)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `hcoh_slip G s2 q (y:K) IN s2` ASSUME_TAC THENL
     [MATCH_MP_TAC HCOH_SLIP_IN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `q:K->bool`] HCOH_REP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(c:K->K) (hcoh_slip G s2 q y) IN group_carrier G`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                           (c:K->K)` THEN
      ASM_SIMP_TAC[group_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[subgroup_of; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:K->B) (c(hcoh_slip G s2 q (y:K))) IN
      group_carrier(FST(M:B group#(A->B->B)))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(f:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act` THEN
      REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    UNDISCH_TAC
     `(f:K->B) (c(hcoh_slip G s2 q (y:K))) IN
      group_carrier(FST(M:B group#(A->B->B)))` THEN
    UNDISCH_TAC `module_homomorphism r (M:B group#(A->B->B),M) tphiA` THEN
    SPEC_TAC(`M:B group#(A->B->B)`,`M:B group#(A->B->B)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; module_homomorphism; group_homomorphism;
                SUBSET; FORALL_IN_IMAGE; FST] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL
    [`FST(M:B group#(A->B->B))`; `FST(N:C group#(A->C->C))`; `u:B->C`;
     `{right_coset G s2 x | x | x IN group_carrier (G:K group)}`;
     rand(rand(rand w))] GROUP_SUM_HOMOMORPHIC_IMAGE)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K->bool`) THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:K->bool`) THEN ASM_REWRITE_TAC[o_DEF] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

