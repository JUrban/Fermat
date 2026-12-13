(* ========================================================================= *)
(* Modularity lifting, the automorphic side: SHAPIRO'S LEMMA WITH THE HECKE  *)
(* OPERATORS for the functions on the projective line over F_q and on the    *)
(* ordered pairs of distinct lines of F_q^2, at a level group Gamma_H(N),    *)
(* any subgroup H of the units modulo N (q a prime not dividing N).          *)
(*                                                                           *)
(*   ML_COEFF_SHAPIRO_P1     a system of eigenvalues occurs in               *)
(*                           H^1(Gamma_H(N), k[P^1(F_q)]) iff it occurs in   *)
(*                           Hom(Gamma_H'(N q), k), H' the preimage of H     *)
(*                           modulo N q                                      *)
(*   ML_COEFF_SHAPIRO_TORUS  it occurs in H^1(Gamma_H(N), k[X]), X the       *)
(*                           ordered pairs of distinct lines, iff it occurs  *)
(*                           in Hom(Gamma_H''(N q^2), k), H'' the preimage   *)
(*                           of H modulo N q^2                               *)
(*                                                                           *)
(* The systems and their occurrence are ml_coeff_eigen and ml_h1_eigen of    *)
(* the file ml_aut_defs.ml; on the left the Hecke operator T_l is twisted by *)
(* diag(l,1). Both statements come with the isomorphisms behind them         *)
(* (MLSHAP_P1_SHAPIRO, MLSHAP_TORUS_SHAPIRO: they carry the Hecke operator   *)
(* of every l prime to q to T_l, over every ring k) and with their forms at  *)
(* the full unit group, the level groups Gamma_0                             *)
(* (MLSHAP_COEFF_SHAPIRO_P1_TOP, MLSHAP_COEFF_SHAPIRO_TORUS_TOP).            *)
(*                                                                           *)
(* HOW THE PROOFS GO. Sections 1 and 2 are general. For a group G that acts  *)
(* transitively on a set xs with a point x0, the class of a crossed          *)
(* homomorphism f goes to gg |-> f gg x0 on the stabilizer of x0: a module   *)
(* isomorphism from H^1 of the functions on xs onto the homomorphisms from   *)
(* the stabilizer to k (MLSHAP_PERM_SHAPIRO). Under it the Hecke operator of *)
(* a pair (s2,c), s2 transitive on xs and the twist not changing the value   *)
(* at x0, becomes the transfer from the stabilizer in s2 to the stabilizer,  *)
(* composed with c (MLSHAP_PERM_HECKE, MLSHAP_PERM_SHAPIRO_HECKE: a section  *)
(* of the right cosets of s2 is taken inside the stabilizer). Many lemmas of *)
(* sections 1 to 3 are local lemmas of the proofs of the files               *)
(* cohshapiroind.ml, cohshapirohecke.ml, cohfricke.ml and cohheckeeig.ml     *)
(* (the case H = 1 of the projective line), stated here as theorems. Section *)
(* 3: the projective line; the stabilizer of the first line in Gamma_H(N) is *)
(* Gamma_H'(N q); Gamma_H(N) INTER Gamma^0(l) is transitive; the twist by    *)
(* diag(l,1) holds for every module of GL2(Z/m) (MLSHAP_RED_TWIST). Section  *)
(* 5: the pairs of lines; the stabilizer of the pair (line of e1, line of    *)
(* e2) is Gamma_H'(N q) INTER Gamma^0(q), which cohcarrier_conj_lower q      *)
(* identifies with Gamma_H''(N q^2); the transfer sums correspond under a    *)
(* group isomorphism (MLSHAP_TRANSFER_SUM_ISOMORPHISM) and the composition   *)
(* with it is an isomorphism of the modules of homomorphisms                 *)
(* (MLSHAP_HOM_PRECOMPOSE_ISOMORPHISM). Sections 4 and 6: the two            *)
(* statements, by MLSHAP_EIGEN_TRANSPORT.                                    *)
(*                                                                           *)
(* New constants: ml_line_pairs, ml_line_pairs_ind, ml_line_pairs_base.      *)
(*                                                                           *)
(* NEEDS LINES. ml_aut_defs.ml: ml_coeff_eigen, ml_h1_eigen, ml_h1_coeff,    *)
(* ml_hecke_coeff, ml_red_act. cohshapiroind.ml: cuspidal_projline,          *)
(* cuspidal_ind, cuspidal_diag_elem. cohdclasscomm.ml:                       *)
(* HCOH_H1_SPACE_REPRESENTATIVE,                                             *)
(* COHCARRIER_GAMMA_H_UPPER_RIGHT_COSETS_FINITE, and through it the files of *)
(* hcoh_h1 and of the level groups (cohtransferhecke.ml, cohheckeh1.ml,      *)
(* cohheckedclass.ml, cohindex.ml, cohlevelmaps.ml, cohcarrier.ml,           *)
(* cohlevel.ml). cohlowersym.ml: GROUP_TRANSFER_SUM_SECTION.                 *)
(* ========================================================================= *)
(* Pruned for this repository: 88 of the 99 theorems of this file are kept.  *)

let ml_aut_shapiro_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_defs.ml";;
type_invention_error := false;;
needs "FLT/cohshapiroind.ml";;
type_invention_error := false;;
needs "FLT/cohdclasscomm.ml";;
type_invention_error := false;;
needs "FLT/cohcarrier_base.ml";;
needs "FLT/cohcarrier_calculus.ml";;
type_invention_error := true;;

let ml_aut_shapiro_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* 1. Cosets, sections of the right cosets and the transfer.                 *)
(* ========================================================================= *)

(* Cancellation of an element against its inverse on the left.               *)
let MLSHAP_MUL_INV_CANCEL = prove
 (`!G a c:B. a IN group_carrier G /\ c IN group_carrier G
       ==> group_mul G (group_inv G a) (group_mul G a c) = c /\
           group_mul G a (group_mul G (group_inv G a) c) = c`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RINV; GROUP_MUL_LID;
               GROUP_INV]);;

(* A rearrangement in an abelian group: (a b m) / p = ((a m) / n) ((b n) /   *)
(* p).                                                                       *)
let MLSHAP_ABELIAN_SWAP = prove
 (`!G a b m n p:B.
        abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G /\
        m IN group_carrier G /\ n IN group_carrier G /\ p IN group_carrier G
        ==> group_mul G (group_mul G (group_mul G a b) m) (group_inv G p) =
            group_mul G (group_mul G (group_mul G a m) (group_inv G n))
             (group_mul G (group_mul G b n) (group_inv G p))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC]) THEN
  DISCH_THEN(fun lc ->
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G n)
       (group_mul G (b:B) (group_mul G n (group_inv G p))) =
      group_mul G b (group_inv G p)` SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `group_mul G (b:B)
         (group_mul G (group_inv G n) (group_mul G n (group_inv G p)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC lc THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
        AP_TERM_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID;
                     GROUP_INV]];
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC lc THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]]));;

(* For a section rr of the right cosets of s2 (rr q IN q), the element rr(q) *)
(* y rr(q y)^-1 lies in s2.                                                  *)
let MLSHAP_SECTION_SLIP = prove
 (`!(G:K group) s2 (rr:(K->bool)->K) q y.
     s2 subgroup_of G /\
     (!q. q IN {right_coset G s2 x | x | x IN group_carrier G}
          ==> rr q IN q /\ rr q IN group_carrier G) /\
     q IN {right_coset G s2 x | x | x IN group_carrier G} /\
     y IN group_carrier G
     ==> group_mul G (group_mul G (rr q) y)
          (group_inv G (rr (hcoh_cls G s2 (group_mul G (rr q) y)))) IN s2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hcoh_cls] THEN
  SUBGOAL_THEN `group_mul G ((rr:(K->bool)->K) q) (y:K)
      IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_MUL]; ALL_TAC] THEN
  ABBREV_TAC `z = group_mul G ((rr:(K->bool)->K) q) (y:K)` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `right_coset G s2 (z:K)`) THEN
  ANTS_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2 SUBSET group_carrier (G:K group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  ASM_SIMP_TAC[IN_RIGHT_COSET] THEN DISCH_TAC THEN
  ABBREV_TAC `w = (rr:(K->bool)->K) (right_coset G s2 z)` THEN
  SUBGOAL_THEN
   `group_mul G z (group_inv G w) =
    group_inv G (group_mul G (w:K) (group_inv G z))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV]; ALL_TAC] THEN
  ASM_SMT_TAC[subgroup_of]);;

(* Let Gp and s2 be subgroups of a subgroup gb of G such that every element  *)
(* of gb is carried into Gp by left multiplication with an element of s2.    *)
(* Then the right cosets of s2 in gb have a section rr with values in Gp     *)
(* that takes the coset of the inverse of the chosen element of a left coset *)
(* xc of Gp INTER s2 in Gp to that inverse.                                  *)
let MLSHAP_COSET_SECTION = prove
 (`!(G:B group) gb Gp s2 gk.
     gb subgroup_of G /\ Gp subgroup_of G /\ s2 subgroup_of G /\
     Gp SUBSET gb /\ s2 SUBSET gb /\ gk = Gp INTER s2 /\
     (!x. x IN gb ==> ?y. y IN s2 /\ group_mul G y x IN Gp)
     ==> ?rr. (!q. q IN {right_coset G s2 x | x | x IN gb}
                   ==> rr q IN q /\ rr q IN Gp) /\
              (!xc. xc IN {left_coset G x gk | x | x IN Gp}
                   ==> rr(right_coset G s2 (group_inv G (@y. y IN xc))) =
                       group_inv G (@y. y IN xc))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `(Gp INTER s2:B->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_INTER]; ALL_TAC] THEN
  SUBGOAL_THEN `!h:B->bool. h subgroup_of G
      ==> (!a. a IN h ==> a IN group_carrier G /\ group_inv G a IN h) /\
          (!a b. a IN h /\ b IN h ==> group_mul G a b IN h)` ASSUME_TAC THENL
   [REWRITE_TAC[subgroup_of; SUBSET] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN Gp ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x m:B. x IN Gp /\ m IN Gp INTER s2
      ==> group_mul G x m IN Gp /\
          left_coset G x (Gp INTER s2) =
          left_coset G (group_mul G x m) (Gp INTER s2)` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(m:B) IN Gp /\ m IN group_carrier G /\ x IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[IN_INTER]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:B group`; `Gp INTER s2:B->bool`; `x:B`;
                   `group_mul G x m:B`] LEFT_COSET_EQ) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID;
                 GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!xc:B->bool. xc IN {left_coset G x (Gp INTER s2) | x | x IN Gp}
      ==> (@y. y IN xc) IN Gp /\ xc = left_coset G (@y. y IN xc) (Gp INTER s2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?y:B. y IN left_coset G x (Gp INTER s2)` MP_TAC THENL
     [EXISTS_TAC `x:B` THEN MATCH_MP_TAC IN_LEFT_COSET_SELF THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o SELECT_RULE)] THEN
    SPEC_TAC(`@y:B. y IN left_coset G x (Gp INTER s2)`,`r:B`) THEN
    GEN_TAC THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[left_coset; group_setmul; IN_ELIM_THM;
                                     IN_SING]) THEN
    STRIP_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!xc1 xc2:B->bool. xc1 IN {left_coset G x (Gp INTER s2) | x | x IN Gp} /\
       xc2 IN {left_coset G x (Gp INTER s2) | x | x IN Gp} /\
       right_coset G s2 (group_inv G (@y. y IN xc1)) =
       right_coset G s2 (group_inv G (@y. y IN xc2)) ==> xc1 = xc2`
  (ASSUME_TAC o EQT_INTRO) THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(@y:B. y IN xc1) IN Gp /\
                  xc1 = left_coset G (@y. y IN xc1) (Gp INTER s2) /\
                  (@y:B. y IN xc2) IN Gp /\
                  xc2 = left_coset G (@y. y IN xc2) (Gp INTER s2)` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `right_coset G s2 (group_inv G (@y:B. y IN xc1)) =
                 right_coset G s2 (group_inv G (@y. y IN xc2))` THEN
    SPEC_TAC(`@y:B. y IN xc2`,`r2:B`) THEN SPEC_TAC(`@y:B. y IN xc1`,`r1:B`)
        THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ONCE_ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:B group`; `Gp INTER s2:B->bool`; `r1:B`; `r2:B`]
      LEFT_COSET_EQ) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`G:B group`; `s2:B->bool`; `group_inv G (r1:B)`;
                   `group_inv G (r2:B)`] RIGHT_COSET_EQ) THEN
    ASM_SIMP_TAC[GROUP_INV; group_div; GROUP_INV_INV; IN_INTER] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN {right_coset G s2 x | x | x IN gb}
        ==> ?xc:B->bool. xc IN {left_coset G x (Gp INTER s2) | x | x IN Gp} /\
                right_coset G s2 (group_inv G (@y. y IN xc)) = q`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    UNDISCH_TAC `!x:B. x IN gb ==> ?y. y IN s2 /\ group_mul G y x IN Gp` THEN
    DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G /\ y IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `left_coset G (group_inv G (group_mul G (y:B) x))
        (Gp INTER s2)
       IN {left_coset G x (Gp INTER s2) | x | x IN Gp}` ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `group_inv G (group_mul G y x):B` THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `left_coset G (group_inv G (group_mul G y x)) (Gp INTER s2)
                :B->bool` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
     `left_coset G (group_inv G (group_mul G (y:B) x)) (Gp INTER s2)
       IN {left_coset G x (Gp INTER s2) | x | x IN Gp}`)) THEN
    SPEC_TAC(`@z:B. z IN left_coset G (group_inv G (group_mul G y x))
                         (Gp INTER s2)`,`r:B`) THEN
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(r:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:B group`; `Gp INTER s2:B->bool`;
      `group_inv G (group_mul G y x):B`; `r:B`] LEFT_COSET_EQ) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; GROUP_INV_INV] THEN
    REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:B group`; `s2:B->bool`; `group_inv G r:B`; `x:B`]
      RIGHT_COSET_EQ) THEN
    ASM_SIMP_TAC[GROUP_INV; group_div] THEN DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G r) (group_inv G x) =
      group_inv G (group_mul G (group_inv G y)
                    (group_mul G (group_mul G y x) (r:B)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID;
                   GROUP_INV_MUL; GROUP_MUL; GROUP_INV] THEN
      ASM_SIMP_TAC[GROUP_INV_INV; GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                   GROUP_MUL_RID; GROUP_INV; GROUP_MUL];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `\q. group_inv G (@y:B. y IN
     (@xc. xc IN {left_coset G x (Gp INTER s2) | x | x IN Gp} /\
          right_coset G s2 (group_inv G (@y. y IN xc)) = q))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SELECT_RULE o C MATCH_MP (ASSUME
      `(q:B->bool) IN {right_coset G s2 x | x | x IN (gb:B->bool)}`)) THEN
    SPEC_TAC(`@xc:B->bool. xc IN {left_coset G x (Gp INTER s2) | x | x IN Gp}
        /\
                 right_coset G s2 (group_inv G (@y. y IN xc)) = q`,
             `xc:B->bool`) THEN
    GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `(@y:B. y IN xc) IN Gp` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  X_GEN_TAC `xc:B->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC(MESON[]
   `(zc:B->bool) = xc ==> group_inv G (@y:B. y IN zc) = group_inv G
       (@y. y IN xc)`) THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `yc:B->bool` THEN
  REWRITE_TAC[] THEN EQ_TAC THENL
   [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

(* For such a section rr and gg in Gp, the sum over the right cosets q of s2 *)
(* in gb of a function of rr(q) gg rr(q gg)^-1 is the sum over the left      *)
(* cosets xc of Gp INTER s2 in Gp of the function at the transfer element    *)
(* r(gg xc)^-1 gg r(xc), r the chosen element of a coset.                    *)
let MLSHAP_COSET_SECTION_SUM = prove
 (`!(G:B group) gb Gp s2 gk (rr:(B->bool)->B) (M:C group) (fv:B->C) gg.
     gb subgroup_of G /\ Gp subgroup_of G /\ s2 subgroup_of G /\
     Gp SUBSET gb /\ s2 SUBSET gb /\ gk = Gp INTER s2
     ==> abelian_group M /\ gg IN Gp
     ==> (!q. q IN {right_coset G s2 x | x | x IN gb} ==> rr q IN q
         /\ rr q IN Gp) /\
         (!xc. xc IN {left_coset G x gk | x | x IN Gp}
              ==> rr(right_coset G s2 (group_inv G (@y. y IN xc))) =
                  group_inv G (@y. y IN xc))
     ==> group_sum M {right_coset G s2 x | x | x IN gb}
          (\q. fv(group_mul G (group_mul G (rr q) gg)
                  (group_inv G (rr (right_coset G s2 (group_mul G (rr q)
                      gg)))))) =
         group_sum M {left_coset G x gk | x | x IN Gp}
          (\xc. fv(group_mul G (group_inv G (@y. y IN left_coset G gg xc))
                  (group_mul G gg (@y. y IN xc))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `(Gp INTER s2:B->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_INTER]; ALL_TAC] THEN
  SUBGOAL_THEN `!h:B->bool. h subgroup_of G
      ==> (!a. a IN h ==> a IN group_carrier G /\ group_inv G a IN h) /\
          (!a b. a IN h /\ b IN h ==> group_mul G a b IN h)` ASSUME_TAC THENL
   [REWRITE_TAC[subgroup_of; SUBSET] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN Gp ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x m:B. x IN Gp /\ m IN Gp INTER s2
      ==> group_mul G x m IN Gp /\
          left_coset G (group_mul G x m) (Gp INTER s2) =
          left_coset G x (Gp INTER s2)` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(m:B) IN Gp /\ m IN group_carrier G /\ x IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[IN_INTER]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; CONV_TAC SYM_CONV] THEN
    MP_TAC(ISPECL [`G:B group`; `Gp INTER s2:B->bool`; `x:B`;
                   `group_mul G x m:B`] LEFT_COSET_EQ) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID;
                 GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!xc:B->bool. xc IN {left_coset G x (Gp INTER s2) | x | x IN Gp}
      ==> (@y. y IN xc) IN Gp /\ left_coset G (@y. y IN xc) (Gp INTER s2) = xc`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?y:B. y IN left_coset G x (Gp INTER s2)` MP_TAC THENL
     [EXISTS_TAC `x:B` THEN MATCH_MP_TAC IN_LEFT_COSET_SELF THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o SELECT_RULE)] THEN
    SPEC_TAC(`@y:B. y IN left_coset G x (Gp INTER s2)`,`r:B`) THEN
    GEN_TAC THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[left_coset; group_setmul; IN_ELIM_THM;
                                     IN_SING]) THEN
    STRIP_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!xc1 xc2:B->bool. xc1 IN {left_coset G x (Gp INTER s2) | x | x IN Gp} /\
       xc2 IN {left_coset G x (Gp INTER s2) | x | x IN Gp} /\
       right_coset G s2 (group_inv G (@y. y IN xc1)) =
       right_coset G s2 (group_inv G (@y. y IN xc2)) ==> xc1 = xc2`
  (ASSUME_TAC o EQT_INTRO) THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(@y:B. y IN xc1) IN Gp /\
                  xc1 = left_coset G (@y. y IN xc1) (Gp INTER s2) /\
                  (@y:B. y IN xc2) IN Gp /\
                  xc2 = left_coset G (@y. y IN xc2) (Gp INTER s2)` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `right_coset G s2 (group_inv G (@y:B. y IN xc1)) =
                 right_coset G s2 (group_inv G (@y. y IN xc2))` THEN
    SPEC_TAC(`@y:B. y IN xc2`,`r2:B`) THEN SPEC_TAC(`@y:B. y IN xc1`,`r1:B`)
        THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ONCE_ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:B group`; `Gp INTER s2:B->bool`; `r1:B`; `r2:B`]
      LEFT_COSET_EQ) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`G:B group`; `s2:B->bool`; `group_inv G (r1:B)`;
                   `group_inv G (r2:B)`] RIGHT_COSET_EQ) THEN
    ASM_SIMP_TAC[GROUP_INV; group_div; GROUP_INV_INV; IN_INTER] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  DISCH_THEN(fun rrth -> let rrq = CONJUNCT1 rrth and rrx = CONJUNCT2 rrth in
  SUBGOAL_THEN `!a c:B. a IN group_carrier G /\ c IN group_carrier G
      ==> group_mul G (group_inv G a) (group_mul G a c) = c /\
          group_mul G a (group_mul G (group_inv G a) c) = c`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RINV;
                 GROUP_MUL_LID; GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(gg:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(!a b:B. a IN Gp /\ b IN Gp ==> group_mul G a b IN Gp) /\
                (!a:B. a IN Gp ==> group_inv G a IN Gp)` STRIP_ASSUME_TAC
                    THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x r:B. x IN Gp /\ r IN Gp
      ==> left_coset G x (left_coset G r (Gp INTER s2)) =
          left_coset G (group_mul G x r) (Gp INTER s2)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LEFT_COSET_LEFT_COSET THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[subgroup_of];
    ALL_TAC] THEN
  SUBGOAL_THEN `!xc:B->bool. xc IN {left_coset G x (Gp INTER s2) | x | x IN Gp}
      ==> left_coset G gg xc =
          left_coset G (group_mul G gg (@y. y IN xc)) (Gp INTER s2) /\
          left_coset G gg xc IN {left_coset G x (Gp INTER s2) | x | x IN Gp}`
  ASSUME_TAC THENL
   [X_GEN_TAC `xc:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(@y:B. y IN xc) IN Gp /\
                  left_coset G (@y. y IN xc) (Gp INTER s2) = xc` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`@y:B. y IN xc`,`r:B`) THEN GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{right_coset G s2 x | x | x IN gb} =
    IMAGE (\xc. right_coset G s2 (group_inv G (@y:B. y IN left_coset G gg xc)))
          {left_coset G x (Gp INTER s2) | x | x IN Gp}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `xc:B->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `group_inv G (@y:B. y IN left_coset G gg xc)` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `left_coset G gg xc IN
                    {left_coset G x (Gp INTER s2) | x | x IN (Gp:B->bool)}`
      ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(@y:B. y IN left_coset G gg xc) IN Gp` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_MESON_TAC[SUBSET]] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `x:B` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `right_coset G s2 x IN {right_coset G s2 x | x | x IN
        (gb:B->bool)}`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(rr:(B->bool)->B)(right_coset G s2 x) IN right_coset G s2 x
        /\
                  rr(right_coset G s2 x) IN Gp` MP_TAC THENL
     [ASM_MESON_TAC[rrq]; ALL_TAC] THEN
    SPEC_TAC(`(rr:(B->bool)->B)(right_coset G s2 x)`,`z:B`) THEN
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G /\ z IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `left_coset G (group_mul G (group_inv G gg) (group_inv G z))
                 (Gp INTER s2):B->bool` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `group_mul G (group_inv G gg) (group_inv G z):B` THEN
      ASM_SIMP_TAC[]] THEN
    SUBGOAL_THEN `left_coset G (gg:B) (left_coset G (group_mul G
        (group_inv G gg)
                    (group_inv G z)) (Gp INTER s2)) =
                  left_coset G (group_inv G z) (Gp INTER s2)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(@y:B. y IN left_coset G (group_inv G z) (Gp INTER s2)) IN Gp /\
      left_coset G (group_inv G z) (Gp INTER s2) =
      left_coset G (@y. y IN left_coset G (group_inv G z) (Gp INTER s2))
       (Gp INTER s2)` MP_TAC THENL
     [SUBGOAL_THEN `left_coset G (group_inv G z) (Gp INTER s2) IN
                  {left_coset G x (Gp INTER s2) | x | x IN (Gp:B->bool)}`
      MP_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `group_inv G z:B` THEN
        ASM_SIMP_TAC[];
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    SPEC_TAC(`@y:B. y IN left_coset G (group_inv G z) (Gp INTER s2)`,`r:B`)
        THEN
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(r:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G z (r:B) IN Gp INTER s2` MP_TAC THENL
     [MP_TAC(ISPECL [`G:B group`; `Gp INTER s2:B->bool`;
        `group_inv G z:B`; `r:B`] LEFT_COSET_EQ) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[GROUP_INV]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`G:B group`; `z:B`] GROUP_INV_INV) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[];
      REWRITE_TAC[IN_INTER] THEN STRIP_TAC] THEN
    SUBGOAL_THEN `right_coset G s2 (z:B) = right_coset G s2 x`
    (SUBST1_TAC o SYM) THENL
     [MP_TAC(ISPECL [`G:B group`; `s2:B->bool`; `z:B`;
         `x:B`] RIGHT_COSET_EQ) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN
           SUBST1_TAC] THEN
      REWRITE_TAC[group_div] THEN
      MP_TAC(ISPECL [`G:B group`; `s2:B->bool`; `z:B`;
          `x:B`] IN_RIGHT_COSET) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:B group`; `s2:B->bool`; `z:B`; `group_inv G r:B`]
      RIGHT_COSET_EQ) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[group_div] THEN
    MP_TAC(ISPECL [`G:B group`; `r:B`] GROUP_INV_INV) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand)
     (ISPEC `M:C group` GROUP_SUM_IMAGE) (lhand w))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`xc1:B->bool`; `xc2:B->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `left_coset G gg xc1 = left_coset G gg
        (xc2:B->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(@y:B. y IN xc1) IN Gp /\ xc1 = left_coset G (@y. y IN xc1) (Gp INTER s2)
         /\
      (@y:B. y IN xc2) IN Gp /\ xc2 = left_coset G (@y. y IN xc2) (Gp INTER s2)
          /\
      left_coset G (group_mul G gg (@y. y IN xc1)) (Gp INTER s2) =
      left_coset G (group_mul G gg (@y. y IN xc2)) (Gp INTER s2)` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`@y:B. y IN xc2`,`r2:B`) THEN SPEC_TAC(`@y:B. y IN xc1`,`r1:B`)
        THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(r1:B) IN group_carrier G /\ r2 IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G (group_inv G r1) (r2:B) IN Gp INTER s2`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:B group`; `Gp INTER s2:B->bool`; `group_mul G gg r1:B`;
                     `group_mul G gg r2:B`] LEFT_COSET_EQ) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[GROUP_MUL]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SIMP_TAC[GROUP_INV_MUL; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL;
               MLSHAP_MUL_INV_CANCEL; ASSUME `(gg:B) IN group_carrier G`;
               ASSUME `(r1:B) IN group_carrier G`;
               ASSUME `(r2:B) IN group_carrier G`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:B group`; `Gp INTER s2:B->bool`; `r1:B`; `r2:B`]
      LEFT_COSET_EQ) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `xc:B->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(@y:B. y IN xc) IN Gp /\
    (@y:B. y IN left_coset G gg xc) IN Gp /\
    left_coset G (group_mul G gg (@y:B. y IN xc)) (Gp INTER s2) =
    left_coset G (@y. y IN left_coset G gg xc) (Gp INTER s2) /\
    rr(right_coset G s2 (group_inv G (@y. y IN xc))) = group_inv G
        (@y:B. y IN xc) /\
    rr(right_coset G s2 (group_inv G (@y. y IN left_coset G gg xc))) =
    group_inv G (@y:B. y IN left_coset G gg xc)`
  MP_TAC THENL
   [SUBGOAL_THEN
     `left_coset G gg xc IN {left_coset G x (Gp INTER s2) | x | x IN Gp} /\
      left_coset G gg xc = left_coset G (group_mul G gg (@y:B. y IN xc))
          (Gp INTER s2)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ASM_MESON_TAC[];
      MATCH_MP_TAC rrx THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC rrx THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SPEC_TAC(`@y:B. y IN left_coset G gg xc`,`rY:B`) THEN
  SPEC_TAC(`@y:B. y IN xc`,`rX:B`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(rX:B) IN group_carrier G /\ rY IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G (group_mul G gg rX)) (rY:B) IN Gp INTER s2`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:B group`; `Gp INTER s2:B->bool`; `group_mul G gg rX:B`;
                   `rY:B`] LEFT_COSET_EQ) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[GROUP_MUL]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G (group_inv G (rY:B)) (group_mul G gg rX)
      IN Gp INTER s2`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `group_mul G (group_inv G rY) (group_mul G gg rX) =
      group_inv G (group_mul G (group_inv G (group_mul G gg rX)) (rY:B))`
    SUBST1_TAC THENL
     [SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV; GROUP_MUL;
             ASSUME `(gg:B) IN group_carrier G`;
                 ASSUME `(rX:B) IN group_carrier G`;
             ASSUME `(rY:B) IN group_carrier G`];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `right_coset G s2 (group_mul G (group_inv G rY) gg) =
                right_coset G s2 (group_inv G (rX:B))` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`G:B group`; `s2:B->bool`;
                   `group_mul G (group_inv G rY) gg:B`; `group_inv G rX:B`]
      RIGHT_COSET_EQ) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[GROUP_INV; GROUP_MUL]; DISCH_THEN
        SUBST1_TAC] THEN
    SIMP_TAC[group_div; GROUP_INV_INV; GSYM GROUP_MUL_ASSOC; GROUP_INV;
             GROUP_MUL; ASSUME `(gg:B) IN group_carrier G`;
                 ASSUME `(rX:B) IN group_carrier G`;
             ASSUME `(rY:B) IN group_carrier G`] THEN
    ASM_MESON_TAC[IN_INTER];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[GROUP_INV_INV; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL;
           ASSUME `(gg:B) IN group_carrier G`;
               ASSUME `(rX:B) IN group_carrier G`;
             ASSUME `(rY:B) IN group_carrier G`]));;

(* The image of a left coset under a group homomorphism.                     *)
let MLSHAP_IMAGE_LEFT_COSET = prove
 (`!(G:K group) (G':L group) w x h.
        group_homomorphism(G,G') w /\ x IN group_carrier G /\
        h SUBSET group_carrier G
        ==> IMAGE w (left_coset G x h) = left_coset G' (w x) (IMAGE w h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_homomorphism; LEFT_COSET_AS_IMAGE] THEN
  STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  X_GEN_TAC `y:L` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `u:K` (CONJUNCTS_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `z:K` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `(w:K->L) z` THEN ASM_MESON_TAC[SUBSET];
    DISCH_THEN(X_CHOOSE_THEN `v:L` (CONJUNCTS_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `z:K` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `group_mul G x (z:K)` THEN ASM_MESON_TAC[SUBSET]]);;

(* A group isomorphism w carries the left cosets of a subgroup h bijectively *)
(* to the left cosets of its image.                                          *)
let MLSHAP_COSETS_ISOMORPHISM = prove
 (`!(G:K group) (G':L group) w h k.
        group_isomorphism(G,G') w /\ h subgroup_of G /\ IMAGE w h = k
        ==> IMAGE (IMAGE w) {left_coset G x h |x| x IN group_carrier G} =
            {left_coset G' y k |y| y IN group_carrier G'} /\
            (!xc1 xc2. xc1 IN {left_coset G x h |x| x IN group_carrier G} /\
                     xc2 IN {left_coset G x h |x| x IN group_carrier G} /\
                     IMAGE w xc1 = IMAGE w xc2 ==> xc1 = xc2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_isomorphism; group_isomorphisms] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `w':L->K` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!z:K. z IN h ==> z IN group_carrier G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `h:K->bool`] SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:K. x IN group_carrier G ==> (w:K->L) x IN group_carrier G'`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G:K group,G':L group) w` THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:L. y IN group_carrier G' ==> (w':L->K) y IN group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G':L group,G:K group) w'` THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `!x z:K. x IN group_carrier G /\ z IN left_coset G x h
                        ==> z IN group_carrier G`
  ASSUME_TAC THENL
   [REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:K. x IN group_carrier G
                ==> IMAGE (w:K->L) (left_coset G x h) = left_coset G' (w x) k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `G':L group`; `w:K->L`; `x:K`; `h:K->bool`]
      MLSHAP_IMAGE_LEFT_COSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o; o_DEF] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `IMAGE (\y. left_coset G' y (k:L->bool))
                      (IMAGE (w:K->L) (group_carrier G))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
      MATCH_MP_TAC(SET_RULE
       `(!x:A. x IN s ==> (f:A->B) x = gg x) ==> IMAGE f s = IMAGE gg s`) THEN
      ASM_SIMP_TAC[];
      AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      X_GEN_TAC `y:L` THEN EQ_TAC THENL
       [STRIP_TAC THEN ASM_SIMP_TAC[];
        DISCH_TAC THEN EXISTS_TAC `(w':L->K) y` THEN ASM_SIMP_TAC[]]];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x1:K` THEN DISCH_TAC THEN X_GEN_TAC `x2:K` THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `IMAGE (w':L->K)`) THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN xc ==> (w':B->A)((w:A->B) x) = x)
      ==> IMAGE w' (IMAGE w xc) = xc`) THEN
    X_GEN_TAC `z:K` THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[]]);;

(* The transfer sum of a homomorphism f on the image k of a subgroup h of    *)
(* finite index under a group isomorphism w: the sum of f(w(t(gg,xc))) over  *)
(* the left cosets xc of h is the sum of f(t(w gg,yc)) over the left cosets  *)
(* yc of k (t the transfer element). By the independence of the transfer sum *)
(* of the section (GROUP_TRANSFER_SUM_SECTION).                              *)
let MLSHAP_TRANSFER_SUM_ISOMORPHISM = prove
 (`!(G:K group) (G':L group) (ab:B group) w h k f gg.
        group_isomorphism(G,G') w /\ h subgroup_of G /\ k subgroup_of G' /\
        IMAGE w h = k /\
        FINITE {left_coset G x h |x| x IN group_carrier G} /\
        abelian_group ab /\ group_homomorphism(subgroup_generated G' k,ab) f /\
        gg IN group_carrier G
        ==> group_sum ab {left_coset G x h |x| x IN group_carrier G}
              (\xc. f(w(group_transfer_element G gg xc))) =
            group_sum ab {left_coset G' y k |y| y IN group_carrier G'}
              (\yc. f(group_transfer_element G' (w gg) yc))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `G':L group`; `w:K->L`; `h:K->bool`;
                 `k:L->bool`] MLSHAP_COSETS_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `w':L->K` STRIP_ASSUME_TAC o
    REWRITE_RULE[group_isomorphism; group_isomorphisms]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[group_homomorphism] o
    check (fun th ->
      concl th = `group_homomorphism(G:K group,G':L group) w`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN `!z:K. z IN h ==> z IN group_carrier G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `h:K->bool`] SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!xc. xc IN {left_coset G x h |x| x IN group_carrier G}
        ==> xc SUBSET group_carrier G /\ (@y:K. y IN xc) IN xc /\
            IMAGE (w':L->K) (IMAGE (w:K->L) xc) = xc`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `left_coset G (x:K) h SUBSET group_carrier G` ASSUME_TAC THENL
     [REWRITE_TAC[LEFT_COSET_AS_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(MESON[] `(?y:A. y IN s) ==> (@y. y IN s) IN s`) THEN
      EXISTS_TAC `x:K` THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
      EXISTS_TAC `group_id G:K` THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[subgroup_of] o
        check (fun th -> concl th = `(h:K->bool) subgroup_of G`)) THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      MATCH_MP_TAC(SET_RULE
       `(!x:A. x IN xc ==> (w':B->A)((w:A->B) x) = x)
        ==> IMAGE w' (IMAGE w xc) = xc`) THEN
      X_GEN_TAC `z:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(z:K) IN group_carrier G` (fun th -> ASM_SIMP_TAC[th]) THEN
      ASM_MESON_TAC[SUBSET]]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G':L group`; `k:L->bool`; `ab:B group`; `f:L->B`;
                 `\yc:L->bool. (w:K->L)(@y:K. y IN IMAGE (w':L->K) yc)`;
                 `(w:K->L) gg`] GROUP_TRANSFER_SUM_SECTION) THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    try rator(lhs(concl th)) = `IMAGE (IMAGE (w:K->L))`
    with Failure _ -> false)) THEN
  ANTS_TAC THENL
   [UNDISCH_THEN
     `!xc1 xc2. xc1 IN {left_coset G x h |x| x IN group_carrier G} /\
                xc2 IN {left_coset G x h |x| x IN group_carrier G} /\
                IMAGE (w:K->L) xc1 = IMAGE w xc2
                ==> xc1 = xc2` (K ALL_TAC) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `xc:K->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `IMAGE (w':L->K) (IMAGE (w:K->L) xc) = xc /\ (@y:K. y IN xc)
        IN xc`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `xc:K->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `h:K->bool`; `gg:K`; `xc:K->bool`]
    GROUP_TRANSFER_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(xc:K->bool) SUBSET group_carrier G /\
    IMAGE (w':L->K) (IMAGE (w:K->L) xc) = xc /\
    IMAGE w' (IMAGE w (left_coset G gg xc)) = left_coset G gg xc`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `G':L group`; `w:K->L`; `gg:K`; `xc:K->bool`]
    MLSHAP_IMAGE_LEFT_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[group_transfer_element] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

(* The diagonal action of a group on the ordered pairs of distinct points of *)
(* a set on which it acts.                                                   *)
let MLSHAP_GROUP_ACTION_PAIRS = prove
 (`!(G:K group) (xs:Y->bool) (a:K->Y->Y).
        group_action G xs a
        ==> group_action G
              {p | FST p IN xs /\ SND p IN xs /\ ~(FST p = SND p)}
              (\gg p. a gg (FST p),a gg (SND p))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  REWRITE_TAC[group_action; IN_ELIM_THM; FORALL_PAIR_THM; FST; SND;
              PAIR_EQ] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`gg:K`; `y1:Y`; `y2:Y`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `xs:Y->bool`; `a:K->Y->Y`; `gg:K`; `y1:Y`]
      GROUP_ACTION_LINV) THEN
    MP_TAC(ISPECL [`G:K group`; `xs:Y->bool`; `a:K->Y->Y`; `gg:K`; `y2:Y`]
      GROUP_ACTION_LINV) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* 2. The first cohomology of the functions on a transitive G-set (Shapiro's *)
(* lemma in degree 1) and its compatibility with a Hecke operator, in the    *)
(* notions of the files cohtransferhecke.ml and cohheckeh1.ml                *)
(* (hcoh_h1_space, hcoh_h1pi, hcoh_h1). G acts on the set xs by a, on the    *)
(* functions on xs by act gg f = (y |-> f(a gg^-1 y)); x0 is a point of xs.  *)
(* ========================================================================= *)

(* The functions on a G-set with values in a ring k form a G-module.         *)
let MLSHAP_PERM_GROUP_MODULE = prove
 (`!(k:A ring) (G:K group) (xs:Y->bool) (a:K->Y->Y) (act:K->(Y->A)->(Y->A)).
        group_action G xs a /\
        (!gg f. gg IN group_carrier G
               ==> act gg f = RESTRICTION xs (\y. f (a (group_inv G gg) y)))
        ==> group_module k G (product_module xs (\y:Y. ring_module k)) act`,
  let contr = REPEAT(FIRST_ASSUM(fun th -> FIRST_ASSUM(fun th' ->
     if concl th' = mk_neg(concl th) then CONTR_TAC(MP (NOT_ELIM th') th)
     else NO_TAC))) in
  REPEAT GEN_TAC THEN REWRITE_TAC[group_action] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!gg y. gg IN group_carrier G /\ y IN xs
                      ==> (a:K->Y->Y) (group_inv G gg) y IN xs` ASSUME_TAC
                          THENL
   [ASM_MESON_TAC[GROUP_INV]; ALL_TAC] THEN
  REWRITE_TAC[group_module; group_action] THEN
  SIMP_TAC[MODULE_PRODUCT_MODULE; MODULE_RING_MODULE] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism] THEN
  REWRITE_TAC[product_module; PRODUCT_GROUP; ring_module; RING_ADDITIVE_GROUP;
              SUBSET; FORALL_IN_IMAGE; IN_CARTESIAN_PRODUCT] THEN
  SIMP_TAC[GROUP_ID; GROUP_MUL; GROUP_INV] THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL] THEN
  REWRITE_TAC[GEN_REWRITE_RULE LAND_CONV [IN] (SPEC_ALL IN_EXTENSIONAL);
              FUN_EQ_THM; RESTRICTION] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV_ID; GROUP_INV_MUL; GROUP_INV; GROUP_MUL;
      GROUP_ID] THEN
  REPEAT COND_CASES_TAC THEN contr THEN
  ASM_SIMP_TAC[GROUP_INV_ID; GROUP_INV_MUL; GROUP_INV; GROUP_MUL; GROUP_ID;
               RING_0; RING_NEG; RING_ADD; RING_MUL]);;

(* For a crossed homomorphism f that vanishes at x0 on the stabilizer of x0, *)
(* the value f t (a t x0) depends only on the point a t x0.                  *)
let MLSHAP_PERM_COCYCLE_WD = prove
 (`!(k:A ring) (G:K group) (xs:Y->bool) (a:K->Y->Y) x0
    (act:K->(Y->A)->(Y->A)) f t1 t2.
        group_action G xs a /\ x0 IN xs /\
        (!gg f. gg IN group_carrier G
               ==> act gg f = RESTRICTION xs (\y. f (a (group_inv G gg) y))) /\
        f IN crossed_homomorphisms G (product_module xs (\y:Y. ring_module k))
                                   act /\
        (!s. s IN group_carrier G /\ a s x0 = x0 ==> f s x0 = ring_0 k) /\
        t1 IN group_carrier G /\ t2 IN group_carrier G /\ a t1 x0 = a t2 x0
        ==> f t2 (a t1 x0) = f t1 (a t1 x0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; group_action] THEN
  REWRITE_TAC[product_module; PRODUCT_GROUP; ring_module; RING_ADDITIVE_GROUP;
              IN_CARTESIAN_PRODUCT] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(a:K->Y->Y) (group_inv G t1) (a t1 x0) = x0` ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_INV; GROUP_MUL_LINV]; ALL_TAC] THEN
  ABBREV_TAC `s = group_mul G (group_inv G t1) (t2:K)` THEN
  SUBGOAL_THEN `s IN group_carrier G /\ t2 = group_mul G t1 s /\
                (a:K->Y->Y) s x0 = x0` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                 GROUP_MUL_LID] THEN
    ASM_SIMP_TAC[GROUP_INV] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) = `t2:K`)) THEN
  FIRST_X_ASSUM(K ALL_TAC o
    check (fun th -> concl th = `(a:K->Y->Y) t1 x0 = a t2 x0`)) THEN
  ASM_SIMP_TAC[RESTRICTION] THEN ASM_SIMP_TAC[RING_ADD_RZERO]);;

(* If G is transitive on xs, such a crossed homomorphism is principal.       *)
let MLSHAP_PERM_COCYCLE_PRINCIPAL = prove
 (`!(k:A ring) (G:K group) (xs:Y->bool) (a:K->Y->Y) x0
    (act:K->(Y->A)->(Y->A)) f.
        group_action G xs a /\ x0 IN xs /\
        (!y. y IN xs ==> ?t. t IN group_carrier G /\ a t x0 = y) /\
        (!gg f. gg IN group_carrier G
               ==> act gg f = RESTRICTION xs (\y. f (a (group_inv G gg) y))) /\
        f IN crossed_homomorphisms G (product_module xs (\y:Y. ring_module k))
                                   act /\
        (!s. s IN group_carrier G /\ a s x0 = x0 ==> f s x0 = ring_0 k)
        ==> f IN principal_crossed_homomorphisms G
                   (product_module xs (\y:Y. ring_module k)) act`,
  let rf = RING_RULE
   `ring_add (k:A ring) x y = z
    ==> x = ring_add k (ring_neg k y) (ring_neg k (ring_neg k z))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?t:Y->K. !y. y IN xs ==> t y IN group_carrier G /\
                                       (a:K->Y->Y) (t y) x0 = y`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `xs:Y->bool`; `a:K->Y->Y`; `x0:Y`;
                 `act:K->(Y->A)->(Y->A)`; `f:K->Y->A`] MLSHAP_PERM_COCYCLE_WD)
                     THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[group_action] o
    check (fun th -> concl th = `group_action G (xs:Y->bool) (a:K->Y->Y)`))
        THEN
  UNDISCH_TAC `(f:K->Y->A) IN crossed_homomorphisms (G:K group)
     (product_module (xs:Y->bool) (\y:Y. ring_module (k:A ring)))
     (act:K->(Y->A)->(Y->A))` THEN
  REWRITE_TAC[principal_crossed_homomorphisms; crossed_homomorphisms;
      IN_IMAGE; IN_ELIM_THM] THEN
  REWRITE_TAC[product_module; PRODUCT_GROUP; ring_module; RING_ADDITIVE_GROUP;
              IN_CARTESIAN_PRODUCT] THEN
  STRIP_TAC THEN
  EXISTS_TAC `RESTRICTION xs (\y. ring_neg k ((f:K->Y->A) (t y) y))` THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  ASM_SIMP_TAC[RESTRICTION; RING_NEG] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `gg:K` THEN
  COND_CASES_TAC THENL [ALL_TAC; ASM_SMT_TAC[IN_EXTENSIONAL]] THEN
  X_GEN_TAC `y:Y` THEN REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[GEN_REWRITE_RULE LAND_CONV [IN]
        (SPEC_ALL IN_EXTENSIONAL)]] THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_INV] THEN
  ABBREV_TAC `y' = (a:K->Y->Y) (group_inv G gg) y` THEN
  SUBGOAL_THEN `(y':Y) IN xs /\ (a:K->Y->Y) gg y' = y` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y'" THEN ASM_SIMP_TAC[GROUP_INV] THEN
    ASM_SMT_TAC[GROUP_INV; GROUP_MUL_RINV];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] rf) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(t:Y->K) y`; `group_mul G gg ((t:Y->K) y')`] o
    check (fun th -> is_forall(concl th) &&
                     fst(dest_var(fst(dest_forall(concl th)))) = "t1")) THEN
  ASM_SIMP_TAC[GROUP_MUL; RESTRICTION; GROUP_INV]);;

(* If G is transitive on xs, every homomorphism c from the stabilizer of x0  *)
(* to the additive group of k is of the form gg |-> f gg x0 for a crossed    *)
(* homomorphism f.                                                           *)
let MLSHAP_PERM_COCYCLE_EXISTS = prove
 (`!(k:A ring) (G:K group) (xs:Y->bool) (a:K->Y->Y) x0
    (act:K->(Y->A)->(Y->A)) c.
        group_action G xs a /\ x0 IN xs /\
        (!y. y IN xs ==> ?t. t IN group_carrier G /\ a t x0 = y) /\
        (!gg f. gg IN group_carrier G
               ==> act gg f = RESTRICTION xs (\y. f (a (group_inv G gg) y))) /\
        (!gg. gg IN group_carrier G /\ a gg x0 = x0 ==> c gg IN ring_carrier k)
            /\
        (!gg h. gg IN group_carrier G /\ a gg x0 = x0 /\
               h IN group_carrier G /\ a h x0 = x0
               ==> c (group_mul G gg h) = ring_add k (c gg) (c h))
        ==> ?f. f IN crossed_homomorphisms G
                       (product_module xs (\y:Y. ring_module k)) act /\
                !gg. gg IN group_carrier G /\ a gg x0 = x0 ==> f gg x0 = c gg`,
  let grp = prove
 (`!G a b c d e:K.
     a IN group_carrier G /\ b IN group_carrier G /\ c IN group_carrier G /\
     d IN group_carrier G /\ e IN group_carrier G
     ==> group_mul G (group_mul G (group_inv G a) (group_mul G b c))
                     (group_mul G (group_inv G c) (group_mul G d e)) =
         group_mul G (group_inv G a) (group_mul G (group_mul G b d) e)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL;
      GROUP_INV] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID; GROUP_INV;
      GROUP_MUL]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[group_action] o
    check (fun th -> concl th = `group_action G (xs:Y->bool) (a:K->Y->Y)`))
        THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cl")
    (CONJUNCTS_THEN2 (LABEL_TAC "id") (LABEL_TAC "cmp"))) THEN
  SUBGOAL_THEN `!gg y. gg IN group_carrier G /\ y IN xs
                      ==> (a:K->Y->Y) gg (a (group_inv G gg) y) = y`
   (LABEL_TAC "ginv1") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "cmp" (MP_TAC o SPECL [`gg:K`; `group_inv G gg:K`; `y:Y`]) THEN
    (ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV];
        DISCH_THEN(SUBST1_TAC o SYM)]) THEN
    ASM_SIMP_TAC[GROUP_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!gg y. gg IN group_carrier G /\ y IN xs
                      ==> (a:K->Y->Y) (group_inv G gg) (a gg y) = y`
   (LABEL_TAC "ginv2") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "cmp" (MP_TAC o SPECL [`group_inv G gg:K`; `gg:K`; `y:Y`]) THEN
    (ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV];
        DISCH_THEN(SUBST1_TAC o SYM)]) THEN
    ASM_SIMP_TAC[GROUP_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN `?t:Y->K. (!y. y IN xs ==> t y IN group_carrier G /\
                                        (a:K->Y->Y) (t y) x0 = y) /\
                         t x0 = group_id G`
   (X_CHOOSE_THEN `t:Y->K` (CONJUNCTS_THEN2 (LABEL_TAC "tsec") ASSUME_TAC))
  THENL
   [EXISTS_TAC `\y:Y. if y = x0 then group_id G
                      else @t:K. t IN group_carrier G
                          /\ (a:K->Y->Y) t x0 = y` THEN
    REWRITE_TAC[] THEN X_GEN_TAC `y:Y` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_ID] THEN CONV_TAC SELECT_CONV THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN xs ==> (a:K->Y->Y) (group_inv G ((t:Y->K) y)) y = x0`
   (LABEL_TAC "tinv") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "tsec" (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [SYM(CONJUNCT2(MP (SPEC `y:Y` th) (ASSUME `(y:Y) IN xs`)))]) THEN
    USE_THEN "ginv2" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!gg y. gg IN group_carrier G /\ y IN xs
     ==> group_mul G (group_inv G ((t:Y->K) y))
                     (group_mul G gg (t ((a:K->Y->Y) (group_inv G gg) y)))
         IN group_carrier G /\
         a (group_mul G (group_inv G (t y))
                        (group_mul G gg (t (a (group_inv G gg) y)))) x0 = x0`
   (LABEL_TAC "stab") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:K->Y->Y) (group_inv G gg) y IN xs` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  EXISTS_TAC `RESTRICTION (group_carrier G) (\gg. RESTRICTION xs (\y.
     (c:K->A) (group_mul G (group_inv G ((t:Y->K) y))
                   (group_mul G gg (t ((a:K->Y->Y) (group_inv G gg)
                       y))))))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `gg:K` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:K->Y->Y) (group_inv G gg) x0 = x0` ASSUME_TAC THENL
   [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> concl th = `(a:K->Y->Y) gg x0 = x0`)) THEN
    USE_THEN "ginv2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[RESTRICTION] THEN
    SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID;
             ASSUME `(gg:K) IN group_carrier G`]]] THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; product_module;
              PRODUCT_GROUP; ring_module; RING_ADDITIVE_GROUP;
              IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`gg:K`; `h:K`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `y:Y` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `y' = (a:K->Y->Y) (group_inv G gg) y` THEN
  SUBGOAL_THEN `(y':Y) IN xs` ASSUME_TAC THENL
   [EXPAND_TAC "y'" THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(a:K->Y->Y) (group_inv G (group_mul G gg h)) y =
                a (group_inv G h) y'` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV]; ALL_TAC] THEN
  USE_THEN "stab" (MP_TAC o SPECL [`gg:K`; `y:Y`]) THEN
  USE_THEN "stab" (MP_TAC o SPECL [`h:K`; `y':Y`]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`group_mul G (group_inv G ((t:Y->K) y)) (group_mul G gg (t (y':Y)))`;
    `group_mul G (group_inv G ((t:Y->K) y'))
       (group_mul G h (t ((a:K->Y->Y) (group_inv G h) y')))`] o
   check (fun th -> is_forall(concl th) &&
     can (find_term (fun t -> try fst(dest_const t) = "ring_add"
                              with _ -> false)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [USE_THEN "stab" (fun th ->
      let th1 = REWRITE_RULE[ASSUME `(a:K->Y->Y) (group_inv G gg) y = y'`]
        (MP (SPECL [`gg:K`; `y:Y`] th)
            (CONJ (ASSUME `(gg:K) IN group_carrier G`) (ASSUME `(y:Y) IN xs`)))
      and th2 = MP (SPECL [`h:K`; `y':Y`] th)
            (CONJ (ASSUME `(h:K) IN group_carrier G`) (ASSUME `(y':Y) IN xs`))
                in
      REWRITE_TAC[th1; th2]);
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC grp THEN
    ASM_SIMP_TAC[GROUP_INV]]);;

(* The homomorphisms from a subgroup s of G to the additive group of k,      *)
(* extensional on s, are a submodule of the functions on s; their module.    *)
let MLSHAP_HOM_MODULE = prove
 (`!(k:A ring) (G:K group) (s:K->bool).
        s subgroup_of G
        ==> group_carrier
             (subgroup_generated (FST(product_module s (\gg:K. ring_module k)))
               {f | f IN EXTENSIONAL s /\
                    group_homomorphism (subgroup_generated G s,
                                        FST(ring_module k)) f}) =
            {f | f IN EXTENSIONAL s /\
                 group_homomorphism (subgroup_generated G s,
                                     FST(ring_module k)) f} /\
            submodule k (product_module s (\gg:K. ring_module k))
             {f | f IN EXTENSIONAL s /\
                  group_homomorphism (subgroup_generated G s,
                                      FST(ring_module k)) f} /\
            module k
             (subgroup_generated (FST(product_module s (\gg:K. ring_module k)))
               {f | f IN EXTENSIONAL s /\
                    group_homomorphism (subgroup_generated G s,
                                        FST(ring_module k)) f},
              SND(product_module s (\gg:K. ring_module k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subgroup_generated G (s:K->bool)`;
    `ring_module (k:A ring)`; `\gg:K x:A. x`]
   SUBMODULE_CROSSED_HOMOMORPHISMS) THEN
  ASM_SIMP_TAC[GROUP_MODULE_TRIVIAL; CROSSED_HOMOMORPHISMS_TRIVIAL;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP; MODULE_RING_MODULE] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
      REWRITE_RULE[product_module]) THEN
    REWRITE_TAC[product_module] THEN SIMP_TAC[];
    MATCH_MP_TAC MODULE_SUBMODULE THEN REWRITE_TAC[PAIR] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN
    REWRITE_TAC[MODULE_RING_MODULE]]);;

(* Evaluation at x0 of a crossed homomorphism is additive in the first       *)
(* argument when that argument fixes x0.                                     *)
let MLSHAP_PERM_COCYCLE_EVAL = prove
 (`!(k:A ring) (G:K group) (xs:Y->bool) (a:K->Y->Y) x0
    (act:K->(Y->A)->(Y->A)) f gg h.
        group_action G xs a /\ x0 IN xs /\
        (!gg f. gg IN group_carrier G
               ==> act gg f = RESTRICTION xs (\y. f (a (group_inv G gg) y))) /\
        f IN crossed_homomorphisms G (product_module xs (\y:Y. ring_module k))
                                   act /\
        gg IN group_carrier G /\ a gg x0 = x0 /\ h IN group_carrier G
        ==> f gg x0 IN ring_carrier k /\
            f (group_mul G gg h) x0 = ring_add k (f gg x0) (f h x0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(a:K->Y->Y) (group_inv (G:K group) gg) (x0:Y)
      = x0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `xs:Y->bool`; `a:K->Y->Y`; `gg:K`; `x0:Y`]
      GROUP_ACTION_LINV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(f:K->Y->A) gg IN
      group_carrier(FST(product_module xs (\y:Y. ring_module k)))`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[product_module; PRODUCT_GROUP; ring_module;
                RING_ADDITIVE_GROUP; IN_CARTESIAN_PRODUCT] THEN
    ASM_SMT_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`gg:K`; `h:K`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[product_module; PRODUCT_GROUP; ring_module;
                 RING_ADDITIVE_GROUP; RESTRICTION]]);;

(* The map f |-> (gg |-> f gg x0) is a module homomorphism from the crossed  *)
(* homomorphisms to the homomorphisms on the stabilizer of x0.               *)
let MLSHAP_PERM_EVAL_HOMOMORPHISM = prove
 (`!(k:A ring) (G:K group) (xs:Y->bool) (a:K->Y->Y) x0
    (act:K->(Y->A)->(Y->A)).
        group_action G xs a /\ x0 IN xs /\
        (!gg f. gg IN group_carrier G
               ==> act gg f = RESTRICTION xs (\y. f (a (group_inv G gg) y)))
        ==> module_homomorphism k
             ((subgroup_generated
                (FST(product_module (group_carrier G)
                       (\gg:K. product_module xs (\y:Y. ring_module k))))
                (crossed_homomorphisms G
                   (product_module xs (\y:Y. ring_module k)) act),
               SND(product_module (group_carrier G)
                       (\gg:K. product_module xs (\y:Y. ring_module k)))),
              (subgroup_generated
                (FST(product_module {gg | gg IN group_carrier G /\ a gg x0 =
                    x0}
                                    (\gg:K. ring_module k)))
                {f | f IN EXTENSIONAL {gg | gg IN group_carrier G
                    /\ a gg x0 = x0} /\
                     group_homomorphism
                      (subgroup_generated G
                         {gg | gg IN group_carrier G /\ a gg x0 = x0},
                       FST(ring_module k)) f},
               SND(product_module {gg | gg IN group_carrier G /\ a gg x0 = x0}
                                  (\gg:K. ring_module k))))
             (\f. RESTRICTION {gg | gg IN group_carrier G /\ a gg x0 = x0}
                              (\gg. f gg x0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{gg | gg IN group_carrier G /\ (a:K->Y->Y) gg x0 = x0} subgroup_of
    (G:K group)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `xs:Y->bool`; `a:K->Y->Y`; `x0:Y`]
      SUBGROUP_OF_GROUP_STABILIZER) THEN ASM_REWRITE_TAC[group_stabilizer];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (ISPEC `k:A ring` MLSHAP_HOM_MODULE))
      THEN
  SUBGOAL_THEN
   `!gg h. gg IN group_carrier G /\ (a:K->Y->Y) gg x0 = x0 /\
          h IN group_carrier G /\ a h x0 = x0
          ==> group_mul G gg h IN group_carrier G /\
              a (group_mul G gg h) x0 = x0` ASSUME_TAC THENL
   [MP_TAC(ASSUME `group_action (G:K group) xs (a:K->Y->Y)`) THEN
    REWRITE_TAC[group_action] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f gg. f IN crossed_homomorphisms G
                 (product_module xs (\y:Y. ring_module k))
                 (act:K->(Y->A)->(Y->A)) /\
          gg IN group_carrier G /\ a gg x0 = x0
          ==> f gg x0 IN ring_carrier k` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K group`; `xs:Y->bool`; `a:K->Y->Y`;
                   `x0:Y`; `act:K->(Y->A)->(Y->A)`; `f:K->Y->A`; `gg:K`;
                       `gg:K`]
      MLSHAP_PERM_COCYCLE_EVAL) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f gg h. f IN crossed_homomorphisms G
                 (product_module xs (\y:Y. ring_module k))
                 (act:K->(Y->A)->(Y->A)) /\
          gg IN group_carrier G /\ a gg x0 = x0 /\ h IN group_carrier G
          ==> f (group_mul G gg h) x0 = ring_add k (f gg x0) (f h x0)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K group`; `xs:Y->bool`; `a:K->Y->Y`;
                   `x0:Y`; `act:K->(Y->A)->(Y->A)`; `f:K->Y->A`; `gg:K`; `h:K`]
      MLSHAP_PERM_COCYCLE_EVAL) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module k G (product_module xs (\y:Y. ring_module k))
                (act:K->(Y->A)->(Y->A))` ASSUME_TAC THENL
   [MATCH_MP_TAC MLSHAP_PERM_GROUP_MODULE THEN EXISTS_TAC `a:K->Y->Y` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated
       (FST(product_module (group_carrier G)
              (\gg:K. product_module xs (\y:Y. ring_module k))))
       (crossed_homomorphisms G (product_module xs (\y:Y. ring_module k))
          (act:K->(Y->A)->(Y->A)))) =
    crossed_homomorphisms G (product_module xs (\y:Y. ring_module k)) act`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K group`;
                   `product_module (xs:Y->bool) (\y:Y. ring_module
                       (k:A ring))`;
                   `act:K->(Y->A)->(Y->A)`]
      SUBMODULE_CROSSED_HOMOMORPHISMS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
      REWRITE_RULE[product_module]) THEN
    REWRITE_TAC[product_module] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[module_homomorphism] THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GROUP_HOMOMORPHISM] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `f:K->Y->A` THEN
      DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   CONJUNCT2 SUBGROUP_GENERATED; ring_module;
                   RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                   RESTRICTION];
      REWRITE_TAC[product_module; PRODUCT_GROUP; ring_module;
                  RING_ADDITIVE_GROUP] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION;
          IN_ELIM_THM] THEN
      X_GEN_TAC `gg:K` THEN STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION;
          IN_ELIM_THM]];
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[product_module; ring_module] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `gg:K` THEN STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION;
        IN_ELIM_THM]]);;

(* A principal crossed homomorphism vanishes at x0 on the stabilizer of x0.  *)
let MLSHAP_PERM_PRINCIPAL_EVAL = prove
 (`!(k:A ring) (G:K group) (xs:Y->bool) (a:K->Y->Y) x0
    (act:K->(Y->A)->(Y->A)) p gg.
        group_action G xs a /\ x0 IN xs /\
        (!gg f. gg IN group_carrier G
               ==> act gg f = RESTRICTION xs (\y. f (a (group_inv G gg) y))) /\
        p IN principal_crossed_homomorphisms G
               (product_module xs (\y:Y. ring_module k)) act /\
        gg IN group_carrier G /\ a gg x0 = x0
        ==> p gg x0 = ring_0 k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[principal_crossed_homomorphisms;
      IN_IMAGE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(x:Y->A) x0 IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(x:Y->A) IN
      group_carrier(FST(product_module xs (\y:Y. ring_module
          (k:A ring))))` THEN
    REWRITE_TAC[product_module; PRODUCT_GROUP; ring_module;
                RING_ADDITIVE_GROUP; IN_CARTESIAN_PRODUCT] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:K->Y->Y) (group_inv (G:K group) gg) (x0:Y) = x0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `xs:Y->bool`; `a:K->Y->Y`; `gg:K`; `x0:Y`]
      GROUP_ACTION_LINV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[product_module; PRODUCT_GROUP; ring_module;
               RING_ADDITIVE_GROUP; RESTRICTION; RING_ADD_RNEG]);;

(* If G is transitive on xs, two crossed homomorphisms with the same values  *)
(* at x0 on the stabilizer of x0 have the same class.                        *)
let MLSHAP_PERM_H1PI_EQ = prove
 (`!(k:A ring) (G:K group) (xs:Y->bool) (a:K->Y->Y) x0
    (act:K->(Y->A)->(Y->A)) f f'.
        group_action G xs a /\ x0 IN xs /\
        (!y. y IN xs ==> ?t. t IN group_carrier G /\ a t x0 = y) /\
        (!gg f. gg IN group_carrier G
               ==> act gg f = RESTRICTION xs (\y. f (a (group_inv G gg) y))) /\
        f IN crossed_homomorphisms G (product_module xs (\y:Y. ring_module k))
                                   act /\
        f' IN crossed_homomorphisms G (product_module xs (\y:Y. ring_module k))
                                    act /\
        (!gg. gg IN group_carrier G /\ a gg x0 = x0 ==> f gg x0 = f' gg x0)
        ==> hcoh_h1pi G (product_module xs (\y:Y. ring_module k)) act f =
            hcoh_h1pi G (product_module xs (\y:Y. ring_module k)) act f'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module k G (product_module xs (\y:Y. ring_module k))
                (act:K->(Y->A)->(Y->A))` ASSUME_TAC THENL
   [MATCH_MP_TAC MLSHAP_PERM_GROUP_MODULE THEN EXISTS_TAC `a:K->Y->Y` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gg. gg IN group_carrier G /\ (a:K->Y->Y) gg x0 = x0
        ==> (f':K->Y->A) gg x0 IN ring_carrier k` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K group`; `xs:Y->bool`; `a:K->Y->Y`;
                   `x0:Y`; `act:K->(Y->A)->(Y->A)`; `f':K->Y->A`; `gg:K`;
                       `gg:K`]
      MLSHAP_PERM_COCYCLE_EVAL) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`;
                 `product_module (xs:Y->bool) (\y:Y. ring_module (k:A ring))`;
                 `act:K->(Y->A)->(Y->A)`]
    SUBMODULE_CROSSED_HOMOMORPHISMS) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`;
                 `product_module (xs:Y->bool) (\y:Y. ring_module (k:A ring))`;
                 `act:K->(Y->A)->(Y->A)`]
    SUBMODULE_PRINCIPAL_CROSSED_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `crossed_homomorphisms G (product_module xs (\y:Y. ring_module k))
      (act:K->(Y->A)->(Y->A)) subgroup_of
    FST(product_module (group_carrier G)
          (\gg:K. product_module xs (\y:Y. ring_module k))) /\
    principal_crossed_homomorphisms G (product_module xs (\y:Y. ring_module k))
      act subgroup_of
    FST(product_module (group_carrier G)
          (\gg:K. product_module xs (\y:Y. ring_module k)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    EXISTS_TAC `k:A ring` THEN
    EXISTS_TAC `SND(product_module (group_carrier G)
          (\gg:K. product_module xs (\y:Y. ring_module (k:A ring))))` THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  REWRITE_TAC[hcoh_h1pi; right_coset; group_setmul;
              CONJUNCT2 SUBGROUP_GENERATED] THEN
  REWRITE_TAC[GSYM group_setmul; GSYM right_coset] THEN
  W(fun (asl,w) -> let l,r = dest_eq w in
    MP_TAC(ISPECL [rand(rator l); rand l; rand r]
      (ISPEC (rand(rator(rator l))) RIGHT_COSET_EQ))) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC MLSHAP_PERM_COCYCLE_PRINCIPAL THEN EXISTS_TAC `a:K->Y->Y` THEN
  EXISTS_TAC `x0:Y` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[group_div] THEN ASM_SMT_TAC[subgroup_of];
    REWRITE_TAC[group_div; product_module; PRODUCT_GROUP; ring_module;
                RING_ADDITIVE_GROUP] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION; RING_ADD_RNEG]]);;

(* If G is transitive on xs, every homomorphism on the stabilizer of x0 is   *)
(* the evaluation at x0 of a crossed homomorphism.                           *)
let MLSHAP_PERM_EVAL_SURJECTIVE = prove
 (`!(k:A ring) (G:K group) (xs:Y->bool) (a:K->Y->Y) x0
    (act:K->(Y->A)->(Y->A)) h.
        group_action G xs a /\ x0 IN xs /\
        (!y. y IN xs ==> ?t. t IN group_carrier G /\ a t x0 = y) /\
        (!gg f. gg IN group_carrier G
               ==> act gg f = RESTRICTION xs (\y. f (a (group_inv G gg) y))) /\
        h IN EXTENSIONAL {gg | gg IN group_carrier G /\ a gg x0 = x0} /\
        group_homomorphism
         (subgroup_generated G {gg | gg IN group_carrier G /\ a gg x0 = x0},
          FST(ring_module k)) h
        ==> ?f. f IN crossed_homomorphisms G
                       (product_module xs (\y:Y. ring_module k)) act /\
                RESTRICTION {gg | gg IN group_carrier G /\ a gg x0 = x0}
                            (\gg. f gg x0) = h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{gg | gg IN group_carrier G /\ (a:K->Y->Y) gg x0 = x0} subgroup_of
    (G:K group)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `xs:Y->bool`; `a:K->Y->Y`; `x0:Y`]
      SUBGROUP_OF_GROUP_STABILIZER) THEN ASM_REWRITE_TAC[group_stabilizer];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `xs:Y->bool`; `a:K->Y->Y`;
                 `x0:Y`; `act:K->(Y->A)->(Y->A)`; `h:K->A`]
                     MLSHAP_PERM_COCYCLE_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `group_homomorphism
       (subgroup_generated G
          {gg | gg IN group_carrier G /\ (a:K->Y->Y) gg x0 = x0},
        FST(ring_module (k:A ring))) (h:K->A)` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED; ring_module;
                 RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE;
                     IN_ELIM_THM] THEN
    MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `f:K->Y->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `f:K->Y->A` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
    X_GEN_TAC `gg:K` THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[];
      UNDISCH_TAC
       `(h:K->A) IN
        EXTENSIONAL {gg | gg IN group_carrier G /\ (a:K->Y->Y) gg x0 = x0}`
            THEN
      REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN ASM_SMT_TAC[]]]);;

(* Shapiro's lemma in degree 1 for the functions on a transitive G-set:      *)
(* evaluation at x0 induces a module isomorphism from the first cohomology   *)
(* module onto the homomorphisms from the stabilizer of x0 to the additive   *)
(* group of k.                                                               *)
let MLSHAP_PERM_SHAPIRO = prove
 (`!(k:A ring) (G:K group) (xs:Y->bool) (a:K->Y->Y) x0
    (act:K->(Y->A)->(Y->A)).
        group_action G xs a /\ x0 IN xs /\
        (!y. y IN xs ==> ?t. t IN group_carrier G /\ a t x0 = y) /\
        (!gg f. gg IN group_carrier G
               ==> act gg f = RESTRICTION xs (\y. f (a (group_inv G gg) y)))
        ==> ?ph.
              module_isomorphism k
               (hcoh_h1_space G (product_module xs (\y:Y. ring_module k)) act,
                subgroup_generated
                 (FST(product_module {gg | gg IN group_carrier G /\ a gg x0 =
                     x0}
                                     (\gg:K. ring_module k)))
                 {f | f IN EXTENSIONAL {gg | gg IN group_carrier G
                     /\ a gg x0 = x0} /\
                      group_homomorphism
                       (subgroup_generated G
                          {gg | gg IN group_carrier G /\ a gg x0 = x0},
                        FST(ring_module k)) f},
                SND(product_module {gg | gg IN group_carrier G /\ a gg x0 = x0}
                                   (\gg:K. ring_module k)))
               ph /\
              (!f gg. f IN crossed_homomorphisms G
                            (product_module xs (\y:Y. ring_module k)) act /\
                     gg IN group_carrier G /\ a gg x0 = x0
                     ==> ph (hcoh_h1pi G (product_module xs
                         (\y:Y. ring_module k))
                                        act f) gg = f gg x0)`,
  let ss = `{gg | gg IN group_carrier (G:K group) /\ (a:K->Y->Y) gg x0 = x0}`
      in
  let pm = `product_module (group_carrier (G:K group))
              (\gg:K. product_module (xs:Y->bool) (\y:Y. ring_module
                  (k:A ring)))`
  and vv = `product_module (xs:Y->bool) (\y:Y. ring_module (k:A ring))`
  and cr = `crossed_homomorphisms (G:K group)
              (product_module (xs:Y->bool) (\y:Y. ring_module (k:A ring)))
              (act:K->(Y->A)->(Y->A))`
  and pr = `principal_crossed_homomorphisms (G:K group)
              (product_module (xs:Y->bool) (\y:Y. ring_module (k:A ring)))
              (act:K->(Y->A)->(Y->A))` in
  let sgc = list_mk_icomb "subgroup_generated" [mk_icomb(`FST:A#B->A`,pm); cr]
  and spm = mk_icomb(`SND:A#B->B`,pm)
  and qq = list_mk_icomb "product_module" [ss;
      `\gg:K. ring_module (k:A ring)`] in
  let hs = `{f | f IN EXTENSIONAL
                       {gg | gg IN group_carrier (G:K group)
                           /\ (a:K->Y->Y) gg x0 = x0} /\
                 group_homomorphism
                  (subgroup_generated G {gg | gg IN group_carrier G
                      /\ a gg x0 = x0},
                   FST(ring_module (k:A ring))) (f:K->A)}` in
  let sgt = list_mk_icomb "subgroup_generated" [mk_icomb(`FST:A#B->A`,qq); hs]
  and sq = mk_icomb(`SND:A#B->B`,qq)
  and uu = `\f:K->Y->A. RESTRICTION
             {gg | gg IN group_carrier (G:K group) /\ (a:K->Y->Y) gg x0 = x0}
             (\gg. f gg x0)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN (mk_icomb(mk_icomb(`(subgroup_of):(K->bool)->K
      group->bool`,ss),
                         `G:K group`)) ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `xs:Y->bool`; `a:K->Y->Y`; `x0:Y`]
      SUBGROUP_OF_GROUP_STABILIZER) THEN ASM_REWRITE_TAC[group_stabilizer];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (ISPEC `k:A ring` MLSHAP_HOM_MODULE))
      THEN
  SUBGOAL_THEN
   `group_module k G (product_module xs (\y:Y. ring_module k))
                (act:K->(Y->A)->(Y->A))` ASSUME_TAC THENL
   [MATCH_MP_TAC MLSHAP_PERM_GROUP_MODULE THEN EXISTS_TAC `a:K->Y->Y` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; vv; `act:K->(Y->A)->(Y->A)`]
    SUBMODULE_CROSSED_HOMOMORPHISMS) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; vv; `act:K->(Y->A)->(Y->A)`]
    SUBMODULE_PRINCIPAL_CROSSED_HOMOMORPHISMS) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; vv; `act:K->(Y->A)->(Y->A)`]
    PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
      (mk_eq(mk_icomb(`group_carrier:(K->Y->A)group->(K->Y->A)->bool`,
                               sgc), cr)) ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN EXISTS_TAC `k:A ring` THEN
    EXISTS_TAC spm THEN ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_icomb "module" [`k:A ring`; mk_pair(sgc,spm)])
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN REWRITE_TAC[PAIR] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN REWRITE_TAC[MODULE_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_icomb "submodule" [`k:A ring`; mk_pair(sgc,spm); pr])
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; mk_icomb(`FST:A#B->A`,pm); spm; cr; pr]
      SUBMODULE_OF_SUBGROUP_GENERATED) THEN
    REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `xs:Y->bool`; `a:K->Y->Y`; `x0:Y`;
                 `act:K->(Y->A)->(Y->A)`] MLSHAP_PERM_EVAL_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [module_homomorphism] th))) THEN
  GEN_REWRITE_TAC LAND_CONV [GROUP_HOMOMORPHISM] THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN (list_mk_icomb "SUBSET"
    [pr; list_mk_icomb "group_kernel" [mk_pair(sgc,sgt);
        uu]]) ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `p:K->Y->A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET];
      REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; product_module; PRODUCT_GROUP;
                  ring_module; RING_ADDITIVE_GROUP] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `gg:K` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `G:K group`; `xs:Y->bool`; `a:K->Y->Y`;
                     `x0:Y`; `act:K->(Y->A)->(Y->A)`; `p:K->Y->A`; `gg:K`]
        MLSHAP_PERM_PRINCIPAL_EVAL) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; sgc; spm; pr; sgt; sq; uu]
    QUOTIENT_MODULE_UNIVERSAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph:((K->Y->A)->bool)->K->A`
    (STRIP_ASSUME_TAC o BETA_RULE o
     REWRITE_RULE[quotient_module; module_homomorphism])) THEN
  let qg = list_mk_icomb "quotient_group" [sgc; pr]
  and rc = list_mk_icomb "right_coset" [sgc; pr] in
  SUBGOAL_THEN (mk_eq(mk_icomb(`group_carrier:B group->B->bool`,qg),
                      list_mk_icomb "IMAGE" [rc; cr])) ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; sgc; spm; pr] MODULE_EPIMORPHISM_RIGHT_COSET)
       THEN
    ASM_REWRITE_TAC[quotient_module; module_epimorphism;
        group_epimorphism] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ph:((K->Y->A)->bool)->K->A` THEN
  REWRITE_TAC[hcoh_h1_space; hcoh_h1pi; quotient_module; module_isomorphism;
              module_homomorphism] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM]] THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
    TRANS_TAC EQ_TRANS (list_mk_icomb "IMAGE" [uu; cr]) THEN CONJ_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `(!x:B. x IN s ==> (f:B->C) x = gg x) ==> IMAGE f s = IMAGE gg s`) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `h:K->A` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `G:K group`; `xs:Y->bool`; `a:K->Y->Y`;
                     `x0:Y`; `act:K->(Y->A)->(Y->A)`;
                         `h:K->A`] MLSHAP_PERM_EVAL_SURJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN SMT_TAC[]];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `f:K->Y->A` THEN DISCH_TAC THEN
    X_GEN_TAC `f':K->Y->A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K group`; `xs:Y->bool`; `a:K->Y->Y`;
                   `x0:Y`; `act:K->(Y->A)->(Y->A)`; `f:K->Y->A`; `f':K->Y->A`]
      MLSHAP_PERM_H1PI_EQ) THEN
    ASM_REWRITE_TAC[hcoh_h1pi]]);;

(* For a section rr of the right cosets of s2 with slip sg and a cocycle fc  *)
(* on s2, the function y |-> the sum over the cosets q of rr(q)^-1 . fc(sg q *)
(* y) is a crossed homomorphism on G (it differs from the corestriction of   *)
(* fc by a principal one: HCOH_SECTION_SUM_COR_FUN).                         *)
let MLSHAP_SECTION_COCYCLE = prove
 (`!r G s2 (M:B group#(A->B->B)) (act:K->B->B) (rr:(K->bool)->K)
    (sg:(K->bool)->K->K) (fc:K->B).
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
                   (fc s))
        ==> RESTRICTION (group_carrier G)
             (\y. group_sum (FST M)
                   {right_coset G s2 x | x | x IN group_carrier G}
                   (\q. act (group_inv G (rr q)) (fc (sg q y))))
            IN crossed_homomorphisms G M act`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN `abelian_group(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [UNDISCH_TAC `module (r:A ring) (M:B group#(A->B->B))` THEN
    SPEC_TAC(`M:B group#(A->B->B)`,`M:B group#(A->B->B)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; module_def] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s2:K->bool`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `fc:K->B`]
         HCOH_COR_FUN_MEM_COCYCLES1) THEN
  ASM_REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier G
        ==> group_sum (FST(M:B group#(A->B->B)))
             {right_coset G s2 x | x | x IN group_carrier G}
             (\q. (act:K->B->B) (group_inv G ((rr:(K->bool)->K) q))
                       ((fc:K->B) ((sg:(K->bool)->K->K) q y))) =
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
                                    (group_inv G (hcoh_rep q))))))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HCOH_SECTION_SUM_COR_FUN THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `mm = group_sum (FST(M:B group#(A->B->B)))
          {right_coset G s2 x | x | x IN group_carrier G}
          (\q. (act:K->B->B) (group_inv G ((rr:(K->bool)->K) q))
                ((fc:K->B) (group_mul G (rr q) (group_inv G
                    (hcoh_rep q)))))` THEN
  ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION; GROUP_SUM;
      GROUP_MUL] THEN
  SUBGOAL_THEN `(mm:B) IN group_carrier(FST(M:B group#(A->B->B)))` ASSUME_TAC
      THENL
   [EXPAND_TAC "mm" THEN REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  MATCH_MP_TAC MLSHAP_ABELIAN_SWAP THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

(* A finite sum of functions on xs is evaluated pointwise.                   *)
let MLSHAP_PRODUCT_SUM_EVAL = prove
 (`!(k:A ring) (xs:Y->bool) (x:Y) (s:K->bool) (fz:K->Y->A).
     x IN xs /\ FINITE s /\
     (!i. i IN s
          ==> fz i IN group_carrier(FST(product_module xs
              (\y:Y. ring_module k))))
     ==> group_sum (FST(product_module xs (\y:Y. ring_module k))) s fz x =
         group_sum (FST(ring_module k)) s (\i. fz i x)`,
  let th = prove
   (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_homomorphism r (M,N) f ==> group_homomorphism (FST M,FST N) f`,
    REWRITE_TAC[FORALL_PAIR_THM; module_homomorphism] THEN SIMP_TAC[]) in
  let th2 = prove
   (`!r (M:B group#(A->B->B)). module r M ==> abelian_group(FST M)`,
    REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[MODULE_IMP_ABELIAN_GROUP]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`FST(product_module xs (\y:Y. ring_module (k:A ring)))`;
                 `FST(ring_module (k:A ring))`; `\v:Y->A. v x`;
                 `s:K->bool`; `fz:K->Y->A`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC th2 THEN EXISTS_TAC `k:A ring` THEN
    MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN REWRITE_TAC[MODULE_RING_MODULE];
    MATCH_MP_TAC th2 THEN EXISTS_TAC `k:A ring` THEN
    REWRITE_TAC[MODULE_RING_MODULE];
    MATCH_MP_TAC th THEN EXISTS_TAC `k:A ring` THEN
    MP_TAC(ISPECL [`k:A ring`; `xs:Y->bool`; `\y:Y. ring_module (k:A ring)`;
                   `x:Y`] MODULE_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[FINITE_RESTRICT];
    ASM_REWRITE_TAC[]]);;

(* The class of a crossed homomorphism lies in the first cohomology module.  *)
let MLSHAP_H1PI_IN = prove
 (`!(r:A ring) (G:K group) (M:B group#(A->B->B)) (act:K->B->B) f.
     group_module r G M act /\ f IN crossed_homomorphisms G M act
     ==> hcoh_h1pi G M act f IN group_carrier(FST(hcoh_h1_space G M act))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
    `FST(product_module (group_carrier G) (\gg:K. M:B group#(A->B->B)))`;
    `SND(product_module (group_carrier G) (\gg:K. M:B group#(A->B->B)))`;
    `crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`]
   SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[SUBMODULE_CROSSED_HOMOMORPHISMS] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] HCOH_H1PI_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[hcoh_h1_space; QUOTIENT_MODULE_ALT] THEN
  REWRITE_TAC[module_epimorphism; group_epimorphism; FST] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `f:K->B` THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

(* The first cohomology module of a G-module is a module (a local lemma of   *)
(* cohheckeeig.ml).                                                          *)
let MLSHAP_MODULE_H1_SPACE = prove
 (`!(r:A ring) (G:K group) (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act ==> module r (hcoh_h1_space G M act)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module (r:A ring) (M:B group#(A->B->B))` ASSUME_TAC THENL
   [ASM_MESON_TAC[group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `group_carrier(G:K group)`;
                 `\gg:K. M:B group#(A->B->B)`] MODULE_PRODUCT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] SUBMODULE_CROSSED_HOMOMORPHISMS) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] SUBMODULE_PRINCIPAL_CROSSED_HOMOMORPHISMS)
                     THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
    `FST(product_module (group_carrier (G:K group))
        (\gg:K. M:B group#(A->B->B)))`;
    `SND(product_module (group_carrier (G:K group))
        (\gg:K. M:B group#(A->B->B)))`;
    `crossed_homomorphisms (G:K group) (M:B group#(A->B->B)) (act:K->B->B)`;
    `principal_crossed_homomorphisms (G:K group) (M:B group#(A->B->B))
       (act:K->B->B)`] SUBMODULE_OF_SUBGROUP_GENERATED) THEN
  MP_TAC(ISPECL [`r:A ring`;
    `FST(product_module (group_carrier (G:K group))
        (\gg:K. M:B group#(A->B->B)))`;
    `SND(product_module (group_carrier (G:K group))
        (\gg:K. M:B group#(A->B->B)))`;
    `crossed_homomorphisms (G:K group) (M:B group#(A->B->B)) (act:K->B->B)`]
    MODULE_SUBMODULE) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[hcoh_h1_space] THEN MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN
  ASM_REWRITE_TAC[]);;

(* The Hecke operator of a correspondence (s2,c) with twist tphi on a class, *)
(* through a cocycle: if s2 is transitive on xs, the twist does not change   *)
(* the value at x0 and c maps the elements of s2 that fix x0 to elements     *)
(* that fix x0, then the image of the class of f is the class of a crossed   *)
(* homomorphism f' whose value at x0 on the stabilizer of x0 is the transfer *)
(* sum, over the left cosets xc of the stabilizer of x0 in s2 in the         *)
(* stabilizer of x0 in G, of f(c(t)) x0, t the transfer element of xc. The   *)
(* section of the right cosets of s2 is taken in the stabilizer of x0        *)
(* (MLSHAP_COSET_SECTION), so that the translations and the twist in the     *)
(* Hecke operator (HCOH_H1_EQ_OF_SECTION) disappear at x0.                   *)
let MLSHAP_PERM_HECKE = prove
 (`!(k:A ring) (G:K group) (xs:Y->bool) (a:K->Y->Y) x0
    (act:K->(Y->A)->(Y->A)) s2 (c:K->K) tphi f.
        group_action G xs a /\ x0 IN xs /\
        (!gg f. gg IN group_carrier G
                ==> act gg f =
                    RESTRICTION xs (\y. f (a (group_inv G gg) y))) /\
        s2 subgroup_of G /\
        FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
        (!y. y IN xs ==> ?s. s IN s2 /\ a s x0 = y) /\
        group_homomorphism (subgroup_generated G s2,G) c /\
        module_homomorphism k
         (product_module xs (\y:Y. ring_module k),
          product_module xs (\y:Y. ring_module k)) tphi /\
        hcoh_is_twist s2 c (product_module xs (\y:Y. ring_module k)) act
                      tphi /\
        (!w. w IN group_carrier(FST(product_module xs (\y:Y. ring_module k)))
             ==> tphi w x0 = w x0) /\
        (!s. s IN s2 /\ a s x0 = x0 ==> a (c s) x0 = x0) /\
        f IN crossed_homomorphisms G (product_module xs (\y:Y. ring_module k))
                                   act
        ==> ?f'. f' IN crossed_homomorphisms G
                        (product_module xs (\y:Y. ring_module k)) act /\
                 hcoh_h1 G s2 c (product_module xs (\y:Y. ring_module k)) act
                         tphi
                   (hcoh_h1pi G (product_module xs (\y:Y. ring_module k)) act
                              f) =
                 hcoh_h1pi G (product_module xs (\y:Y. ring_module k)) act
                           f' /\
                 !gg. gg IN group_carrier G /\ a gg x0 = x0
                      ==> f' gg x0 =
                          group_sum (FST(ring_module k))
                           {left_coset G x
                              ({t | t IN group_carrier G /\ a t x0 = x0} INTER
                               s2) | x |
                            x IN {t | t IN group_carrier G /\ a t x0 = x0}}
                           (\xc. f (c (group_transfer_element G gg xc)) x0)`,
  let sgt = `\(q:K->bool) (z:K).
               group_mul G (group_mul G ((rr:(K->bool)->K) q) z)
                (group_inv G (rr (hcoh_cls G s2 (group_mul G (rr q) z))))`
  and fct = `\s:K. (tphi:(Y->A)->(Y->A)) ((f:K->Y->A) ((c:K->K) s))`
  and res = prove
   (`!s (f:K->B) f'. RESTRICTION s f = f' ==> !x. x IN s ==> f' x = f x`,
    REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SIMP_TAC[RESTRICTION]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "act") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tr")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fix")
       (CONJUNCTS_THEN2 (LABEL_TAC "cst") ASSUME_TAC))))))))))) THEN
  SUBGOAL_THEN
   `group_module k G (product_module xs (\y:Y. ring_module k))
                 (act:K->(Y->A)->(Y->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLSHAP_PERM_GROUP_MODULE THEN EXISTS_TAC `a:K->Y->Y` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> LABEL_TAC "actin"
    (el 1 (CONJUNCTS(MATCH_MP GROUP_MODULE_ACTION th)))) THEN
  SUBGOAL_THEN
   `{t | t IN group_carrier G /\ (a:K->Y->Y) t x0 = x0} subgroup_of G`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `xs:Y->bool`; `a:K->Y->Y`; `x0:Y`]
      SUBGROUP_OF_GROUP_STABILIZER) THEN
    ASM_REWRITE_TAC[group_stabilizer];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2 SUBSET group_carrier (G:K group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN `!s. s IN s2 ==> (c:K->K) s IN group_carrier G`
  (LABEL_TAC "cin") THENL
   [MP_TAC(ASSUME
     `group_homomorphism (subgroup_generated G s2,G) (c:K->K)`) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gg. gg IN group_carrier G
         ==> (f:K->Y->A) gg IN
             group_carrier(FST(product_module xs (\y:Y. ring_module k)))`
  (LABEL_TAC "fin") THENL
   [MP_TAC(ASSUME
     `(f:K->Y->A) IN
      crossed_homomorphisms G (product_module xs (\y:Y. ring_module k))
                            (act:K->(Y->A)->(Y->A))`) THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "tin" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> ?y. y IN s2 /\
                group_mul G y x IN
                {t | t IN group_carrier G /\ (a:K->Y->Y) t x0 = x0}`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:K->Y->Y) x x0 IN xs` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_action]; ALL_TAC] THEN
    USE_THEN "tr" (MP_TAC o SPEC `(a:K->Y->Y) x x0`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:K` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(s:K) IN group_carrier G /\ group_inv G s IN s2 /\
      group_inv G s IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET; GROUP_INV]; ALL_TAC] THEN
    EXISTS_TAC `group_inv G (s:K)` THEN
    ASM_SIMP_TAC[IN_ELIM_THM; GROUP_MUL] THEN
    MP_TAC(ISPECL [`G:K group`; `xs:Y->bool`; `a:K->Y->Y`;
                   `group_inv G (s:K)`; `x:K`; `x0:Y`] GROUP_ACTION_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `(a:K->Y->Y) s x0 = a x x0`)) THEN
    MATCH_MP_TAC GROUP_ACTION_LINV THEN EXISTS_TAC `xs:Y->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`; `group_carrier (G:K group)`;
    `{t | t IN group_carrier G /\ (a:K->Y->Y) t x0 = x0}`; `s2:K->bool`;
    `{t | t IN group_carrier G /\ (a:K->Y->Y) t x0 = x0} INTER s2`]
   MLSHAP_COSET_SECTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; SUBSET_RESTRICT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rr:(K->bool)->K`
    (CONJUNCTS_THEN2 (LABEL_TAC "rr") (LABEL_TAC "rx"))) THEN
  SUBGOAL_THEN
   `!q. q IN {right_coset G s2 x | x | x IN group_carrier G}
        ==> (rr:(K->bool)->K) q IN q /\ rr q IN group_carrier G /\
            (a:K->Y->Y) (rr q) x0 = x0`
  (LABEL_TAC "rq") THENL
   [GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "rr" (MP_TAC o C MATCH_MP th)) THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN {right_coset G s2 x | x | x IN group_carrier G}
        ==> (rr:(K->bool)->K) q IN group_carrier G`
  (LABEL_TAC "rin") THENL
   [GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "rq" (MP_TAC o C MATCH_MP th)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q z. q IN {right_coset G s2 x | x | x IN group_carrier G} /\
          z IN group_carrier G
          ==> group_mul G (group_mul G ((rr:(K->bool)->K) q) z)
                (group_inv G (rr (hcoh_cls G s2 (group_mul G (rr q) z)))) IN
              s2`
  (LABEL_TAC "slip") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLSHAP_SECTION_SLIP THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "rq" (MP_TAC o C MATCH_MP th)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN s2
        ==> (tphi:(Y->A)->(Y->A)) (f ((c:K->K) s)) IN
            group_carrier(FST(product_module xs (\y:Y. ring_module k)))`
  (LABEL_TAC "fc1") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "tin" MATCH_MP_TAC THEN
    USE_THEN "fin" MATCH_MP_TAC THEN USE_THEN "cin" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t. s IN s2 /\ t IN s2
          ==> (tphi:(Y->A)->(Y->A)) (f ((c:K->K) (group_mul G s t))) =
              group_mul (FST(product_module xs (\y:Y. ring_module k)))
               (act s (tphi (f (c t)))) (tphi (f (c s)))`
  (LABEL_TAC "fc2") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `G:K group`; `group_carrier (G:K group)`; `s2:K->bool`;
      `c:K->K`; `product_module (xs:Y->bool) (\y:Y. ring_module (k:A ring))`;
      `act:K->(Y->A)->(Y->A)`; `tphi:(Y->A)->(Y->A)`; `f:K->Y->A`;
      `s:K`; `t:K`] HCOH_TRANSPORT_COCYCLE) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_GENERATED_GROUP_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `s2:K->bool`;
    `product_module (xs:Y->bool) (\y:Y. ring_module (k:A ring))`;
    `act:K->(Y->A)->(Y->A)`; `rr:(K->bool)->K`; sgt; fct]
   MLSHAP_SECTION_COCYCLE) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC th THEN
    ABBREV_TAC(mk_eq(mk_var("f'",type_of(rand(rator(concl th)))),
                     rand(rator(concl th))))) THEN
  FIRST_X_ASSUM(LABEL_TAC "fdef" o BETA_RULE o MATCH_MP res) THEN
  SUBGOAL_THEN
   `hcoh_h1pi G (product_module xs (\y:Y. ring_module k)) act
              (f':K->Y->A) =
    hcoh_h1 G s2 c (product_module xs (\y:Y. ring_module k)) act tphi
      (hcoh_h1pi G (product_module xs (\y:Y. ring_module k)) act f)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `G:K group`; `group_carrier (G:K group)`; `s2:K->bool`;
      `c:K->K`; `product_module (xs:Y->bool) (\y:Y. ring_module (k:A ring))`;
      `act:K->(Y->A)->(Y->A)`; `tphi:(Y->A)->(Y->A)`; `rr:(K->bool)->K`;
      sgt; `f:K->Y->A`; `f':K->Y->A`] HCOH_H1_EQ_OF_SECTION) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_GENERATED_GROUP_CARRIER];
    ALL_TAC] THEN
  EXISTS_TAC `f':K->Y->A` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `gg:K` THEN STRIP_TAC THEN
  USE_THEN "fdef" (fun th ->
    REWRITE_TAC[MATCH_MP th (ASSUME `(gg:K) IN group_carrier G`)]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) MLSHAP_PRODUCT_SUM_EVAL o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
    USE_THEN "actin" MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_INV THEN USE_THEN "rin" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "fc1" MATCH_MP_TAC THEN USE_THEN "slip" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`; `group_carrier (G:K group)`;
    `{t | t IN group_carrier G /\ (a:K->Y->Y) t x0 = x0}`; `s2:K->bool`;
    `{t | t IN group_carrier G /\ (a:K->Y->Y) t x0 = x0} INTER s2`;
    `rr:(K->bool)->K`; `FST(ring_module (k:A ring))`;
    `\w:K. (f:K->Y->A) ((c:K->K) w) (x0:Y)`; `gg:K`]
   MLSHAP_COSET_SECTION_SUM) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; SUBSET_RESTRICT]; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; ring_module; ABELIAN_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[group_transfer_element; GSYM th]) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[hcoh_cls] THEN
  USE_THEN "slip" (MP_TAC o SPECL [`q:K->bool`; `gg:K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[hcoh_cls]] THEN
  ABBREV_TAC
   `u = group_mul G (group_mul G ((rr:(K->bool)->K) q) gg)
          (group_inv G (rr (right_coset G s2 (group_mul G (rr q) gg))))` THEN
  DISCH_TAC THEN
  USE_THEN "rq" (MP_TAC o SPEC `q:K->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(f:K->Y->A) ((c:K->K) u) IN
    group_carrier(FST(product_module xs (\y:Y. ring_module k)))`
  ASSUME_TAC THENL
   [USE_THEN "fin" MATCH_MP_TAC THEN USE_THEN "cin" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "act" (fun th ->
    REWRITE_TAC[MATCH_MP th
     (MATCH_MP GROUP_INV
       (ASSUME `(rr:(K->bool)->K) q IN group_carrier G`))]) THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_INV_INV]);;

(* The transfer element does not change when the group is replaced by the   *)
(* group of a subgroup (the tree has this as                                 *)
(* GROUP_TRANSFER_ELEMENT_SUBGROUP_GENERATED in a file that is not loaded    *)
(* here), and it lies in the subgroup h for the left cosets of h in a        *)
(* subgroup st.                                                              *)
let MLSHAP_TRANSFER_ELEMENT_SUBGROUP = prove
 (`!(G:K group) s gg xc.
        group_transfer_element (subgroup_generated G s) gg xc =
        group_transfer_element G gg xc`,
  REWRITE_TAC[group_transfer_element; LEFT_COSET_SUBGROUP_GENERATED;
              CONJUNCT2 SUBGROUP_GENERATED]);;

let MLSHAP_TRANSFER_ELEMENT_IN = prove
 (`!(G:K group) st h gg xc.
        st subgroup_of G /\ h subgroup_of G /\ h SUBSET st /\ gg IN st /\
        xc IN {left_coset G x h | x | x IN st}
        ==> group_transfer_element G gg xc IN h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subgroup_generated G (st:K->bool)`; `h:K->bool`; `gg:K`;
                 `xc:K->bool`] GROUP_TRANSFER_ELEMENT) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               LEFT_COSET_SUBGROUP_GENERATED; SUBGROUP_OF_SUBGROUP_GENERATED;
               MLSHAP_TRANSFER_ELEMENT_SUBGROUP]);;

(* Shapiro's lemma with a Hecke operator, on classes: for a map ph that      *)
(* takes the class of a crossed homomorphism f to gg |-> f gg x0 on the      *)
(* stabilizer of x0 (as the isomorphism of MLSHAP_PERM_SHAPIRO does), the    *)
(* image under ph of the Hecke operator of a class x is the transfer of ph x *)
(* composed with c, from the stabilizer of x0 in s2 to the stabilizer of x0. *)
let MLSHAP_PERM_SHAPIRO_HECKE = prove
 (`!(k:A ring) (G:K group) (xs:Y->bool) (a:K->Y->Y) x0
    (act:K->(Y->A)->(Y->A)) s2 (c:K->K) tphi
    (ph:((K->Y->A)->bool)->K->A) x gg.
        group_action G xs a /\ x0 IN xs /\
        (!gg f. gg IN group_carrier G
                ==> act gg f =
                    RESTRICTION xs (\y. f (a (group_inv G gg) y))) /\
        s2 subgroup_of G /\
        FINITE {right_coset G s2 z | z | z IN group_carrier G} /\
        (!y. y IN xs ==> ?s. s IN s2 /\ a s x0 = y) /\
        group_homomorphism (subgroup_generated G s2,G) c /\
        module_homomorphism k
         (product_module xs (\y:Y. ring_module k),
          product_module xs (\y:Y. ring_module k)) tphi /\
        hcoh_is_twist s2 c (product_module xs (\y:Y. ring_module k)) act
                      tphi /\
        (!w. w IN group_carrier(FST(product_module xs (\y:Y. ring_module k)))
             ==> tphi w x0 = w x0) /\
        (!s. s IN s2 /\ a s x0 = x0 ==> a (c s) x0 = x0) /\
        (!f gg. f IN crossed_homomorphisms G
                      (product_module xs (\y:Y. ring_module k)) act /\
                gg IN group_carrier G /\ a gg x0 = x0
                ==> ph (hcoh_h1pi G (product_module xs (\y:Y. ring_module k))
                                  act f) gg = f gg x0) /\
        x IN group_carrier(FST(hcoh_h1_space G
               (product_module xs (\y:Y. ring_module k)) act)) /\
        gg IN group_carrier G /\ a gg x0 = x0
        ==> ph (hcoh_h1 G s2 c (product_module xs (\y:Y. ring_module k)) act
                        tphi x) gg =
            group_sum (FST(ring_module k))
             {left_coset G y
                ({t | t IN group_carrier G /\ a t x0 = x0} INTER s2) | y |
              y IN {t | t IN group_carrier G /\ a t x0 = x0}}
             (\xc. ph x (c (group_transfer_element G gg xc)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 10 cs)) THEN
    LABEL_TAC "cst" (el 10 cs) THEN LABEL_TAC "ph" (el 11 cs) THEN
    MAP_EVERY ASSUME_TAC (snd(chop_list 12 cs))) THEN
  SUBGOAL_THEN
   `group_module k G (product_module xs (\y:Y. ring_module k))
                 (act:K->(Y->A)->(Y->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLSHAP_PERM_GROUP_MODULE THEN EXISTS_TAC `a:K->Y->Y` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{t | t IN group_carrier G /\ (a:K->Y->Y) t x0 = x0} subgroup_of G`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `xs:Y->bool`; `a:K->Y->Y`; `x0:Y`]
      SUBGROUP_OF_GROUP_STABILIZER) THEN
    ASM_REWRITE_TAC[group_stabilizer];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. s IN s2 ==> (c:K->K) s IN group_carrier G`
  (LABEL_TAC "cin") THENL
   [MP_TAC(ASSUME
     `group_homomorphism (subgroup_generated G s2,G) (c:K->K)`) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`;
    `product_module (xs:Y->bool) (\y:Y. ring_module (k:A ring))`;
    `act:K->(Y->A)->(Y->A)`; `x:(K->Y->A)->bool`]
   HCOH_H1_SPACE_REPRESENTATIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:K->Y->A`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `xs:Y->bool`; `a:K->Y->Y`; `x0:Y`;
    `act:K->(Y->A)->(Y->A)`; `s2:K->bool`; `c:K->K`;
    `tphi:(Y->A)->(Y->A)`; `f:K->Y->A`] MLSHAP_PERM_HECKE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':K->Y->A`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "sum")))) THEN
  USE_THEN "ph" (MP_TAC o SPECL [`f':K->Y->A`; `gg:K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "sum" (MP_TAC o SPEC `gg:K`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `xc:K->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  USE_THEN "ph" MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `group_transfer_element G gg xc IN
    {t | t IN group_carrier G /\ (a:K->Y->Y) t x0 = x0} INTER s2`
  MP_TAC THENL
   [MATCH_MP_TAC MLSHAP_TRANSFER_ELEMENT_IN THEN
    EXISTS_TAC `{t | t IN group_carrier G /\ (a:K->Y->Y) t x0 = x0}` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[INTER_SUBSET];
      ASM_REWRITE_TAC[IN_ELIM_THM];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "cin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "cst" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* A module isomorphism ph that intertwines two families of operators t1 i   *)
(* and t2 i (i with the property ix) carries the nonzero common eigenvectors *)
(* with eigenvalues c i to such eigenvectors, in both directions.            *)
let MLSHAP_EIGEN_TRANSPORT = prove
 (`!(r:A ring) (m1:B group#(A->B->B)) (m2:C group#(A->C->C)) (ph:B->C)
    (ix:J->bool) (t1:J->B->B) (t2:J->C->C) (c:J->A).
        module r m1 /\ module_isomorphism r (m1,m2) ph /\
        (!i x. ix i /\ x IN group_carrier(FST m1)
               ==> t1 i x IN group_carrier(FST m1) /\
                   ph(t1 i x) = t2 i (ph x)) /\
        (!i. ix i ==> c i IN ring_carrier r)
        ==> ((?x. x IN group_carrier(FST m1) /\ ~(x = group_id(FST m1)) /\
                  !i. ix i ==> t1 i x = SND m1 (c i) x) <=>
             (?y. y IN group_carrier(FST m2) /\ ~(y = group_id(FST m2)) /\
                  !i. ix i ==> t2 i y = SND m2 (c i) y))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN;
              GROUP_ISOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "tt") (LABEL_TAC "cc")))) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lin"))
    (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (LABEL_TAC "img") (LABEL_TAC "inj")))) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(m1:B group#(A->B->B)))
         ==> (ph:B->C) x IN group_carrier(FST(m2:C group#(A->C->C)))) /\
    (!y. y IN group_carrier(FST(m2:C group#(A->C->C)))
         ==> ?x. x IN group_carrier(FST(m1:B group#(A->B->B))) /\
                 (ph:B->C) x = y)`
  (CONJUNCTS_THEN2 (LABEL_TAC "into") (LABEL_TAC "onto")) THENL
   [USE_THEN "img" MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o el 1 o CONJUNCTS o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  FIRST_ASSUM(LABEL_TAC "smul" o MATCH_MP MODULE_SMUL_GEN) THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ev")))) THEN
    EXISTS_TAC `(ph:B->C) x` THEN REPEAT CONJ_TAC THENL
     [USE_THEN "into" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN
      USE_THEN "inj" (MP_TAC o SPECL
       [`x:B`; `group_id(FST(m1:B group#(A->B->B)))`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_ID]; ASM_REWRITE_TAC[]];
      X_GEN_TAC `i:J` THEN DISCH_TAC THEN
      USE_THEN "tt" (MP_TAC o SPECL [`i:J`; `x:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
      USE_THEN "ev" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(ix:J->bool) i`)]) THEN
      USE_THEN "lin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "cc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:C` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ev")))) THEN
  USE_THEN "onto" (MP_TAC o SPEC `y:C`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  EXISTS_TAC `x:B` THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[];
    X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    USE_THEN "tt" (MP_TAC o SPECL [`i:J`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "smul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "cc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[] THEN
      USE_THEN "ev" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(ix:J->bool) i`)]) THEN
      CONV_TAC SYM_CONV THEN USE_THEN "lin" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "cc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ========================================================================= *)
(* 3. The projective line over the integers modulo a prime q (the lines of   *)
(* (Z/q)^2, cuspidal_projline q) under the level groups acting through the   *)
(* reduction modulo q. The base point is the line of the first basis vector, *)
(* the set of the vectors v with v$2 = 0. The lemmas MLSHAP_PROJLINE_*,      *)
(* MLSHAP_RED_*, MLSHAP_LINE1_*, MLSHAP_LINE_UNIT, MLSHAP_INV_21 and         *)
(* MLSHAP_DIAG_* are the local lemmas of the two files cohshapiroind.ml and  *)
(* cohshapirohecke.ml, made top-level theorems.                              *)
(* ========================================================================= *)

(* The projective line in terms of ring_vector.                              *)
let MLSHAP_PROJLINE_ALT = prove
 (`!q. cuspidal_projline q =
        IMAGE (\v:int^2. IMAGE (\c. (lambda i. ring_mul (integer_mod_ring q) c
                                                         (v$i)):int^2)
                               (ring_carrier(integer_mod_ring q)))
              {v:int^2 | ring_vector (integer_mod_ring q) v /\
                         ~(v = lambda i. ring_0(integer_mod_ring q))}`,
  REWRITE_TAC[cuspidal_projline; ring_vector; DIMINDEX_2]);;

(* An invertible matrix maps lines to lines.                                 *)
let MLSHAP_PROJLINE_ACT = prove
 (`!q (gg:int^2^2) L.
        gg IN group_carrier(general_linear_group(integer_mod_ring q)) /\
        L IN cuspidal_projline q
        ==> IMAGE (ring_matrix_vector_mul (integer_mod_ring q) gg) L IN
            cuspidal_projline q`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MLSHAP_PROJLINE_ALT; GENERAL_LINEAR_GROUP; IN_IMAGE; IN_ELIM_THM]
      THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (X_CHOOSE_THEN `v:int^2` (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)))
       THEN
  EXISTS_TAC `ring_matrix_vector_mul (integer_mod_ring q) (gg:int^2^2) v` THEN
  ASM_SIMP_TAC[RING_VECTOR_MATRIX_VECTOR_MUL;
      RING_MATRIX_VECTOR_MUL_NONZERO] THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:A. x IN s ==> (f:A->B) x = gg x) ==> IMAGE f s = IMAGE gg s`) THEN
  ASM_SIMP_TAC[o_THM; RING_MATRIX_VECTOR_MUL_LMUL]);;

(* The elements of a line are vectors over the ring.                         *)
let MLSHAP_PROJLINE_VECTOR = prove
 (`!q L (w:int^2).
        L IN cuspidal_projline q /\ w IN L
        ==> ring_vector (integer_mod_ring q) w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MLSHAP_PROJLINE_ALT; IN_IMAGE; IN_ELIM_THM]
      THEN
  STRIP_TAC THEN UNDISCH_TAC `(w:int^2) IN L` THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[ring_vector] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
  ASM_SIMP_TAC[LAMBDA_BETA; RING_MUL]);;

(* The images of a line under a product of invertible matrices and under the *)
(* identity matrix.                                                          *)
let MLSHAP_PROJLINE_ACT_COMPOSE = prove
 (`!q (gg:int^2^2) h L.
        gg IN group_carrier(general_linear_group(integer_mod_ring q)) /\
        h IN group_carrier(general_linear_group(integer_mod_ring q)) /\
        L IN cuspidal_projline q
        ==> IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                    (group_mul (general_linear_group(integer_mod_ring q))
                        gg h))
                  L =
            IMAGE (ring_matrix_vector_mul (integer_mod_ring q) gg)
                  (IMAGE (ring_matrix_vector_mul (integer_mod_ring q) h) L) /\
            IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                    (group_id (general_linear_group(integer_mod_ring q)))) L =
            L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; GSYM IMAGE_o] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN s ==> (f:A->B) x = gg x) ==> IMAGE f s = IMAGE gg s`) THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
    MATCH_MP_TAC RING_MATRIX_VECTOR_MUL_ASSOC THEN
        ASM_MESON_TAC[MLSHAP_PROJLINE_VECTOR];
    MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN s ==> f x = x) ==> IMAGE f s = s`) THEN
    ASM_MESON_TAC[RING_MATRIX_VECTOR_MUL_1; MLSHAP_PROJLINE_VECTOR]]);;

(* The inverse of the general linear group is the matrix inverse.            *)
let MLSHAP_GL_INV = prove
 (`!q. ring_matrix_inv (integer_mod_ring q) =
       group_inv(general_linear_group(integer_mod_ring q):(int^2^2)group)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

(* A homomorphism rho from a group G to GL2 of the integers modulo q makes G *)
(* act on the projective line, and cuspidal_ind q k composed with rho is the *)
(* action on the functions that this action induces.                         *)
let MLSHAP_PROJLINE_GROUP_ACTION = prove
 (`!q (k:A ring) (G:K group) (rho:K->int^2^2).
        group_homomorphism (G,general_linear_group(integer_mod_ring q)) rho
        ==> group_action G (cuspidal_projline q)
              (\gg L. IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                  (rho gg))
                           L) /\
            (!gg f. gg IN group_carrier G
                   ==> cuspidal_ind q k (rho gg) f =
                       RESTRICTION (cuspidal_projline q)
                        (\y. f (IMAGE (ring_matrix_vector_mul
                                         (integer_mod_ring q)
                                         (rho (group_inv G gg))) y)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!gg. gg IN group_carrier G
        ==> (rho:K->int^2^2) gg IN
            group_carrier(general_linear_group(integer_mod_ring q))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])
       THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[group_action] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLSHAP_PROJLINE_ACT THEN
         ASM_SIMP_TAC[];
      FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2(
        GEN_REWRITE_RULE I [group_homomorphism] th))]) THEN
      X_GEN_TAC `L:int^2->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`q:num`; `group_id(general_linear_group(integer_mod_ring q)):int^2^2`;
        `group_id(general_linear_group(integer_mod_ring q)):int^2^2`;
        `L:int^2->bool`] MLSHAP_PROJLINE_ACT_COMPOSE) THEN
      ASM_SIMP_TAC[GROUP_ID];
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
            MLSHAP_PROJLINE_ACT_COMPOSE])];
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_INV th])
        THEN
    REWRITE_TAC[cuspidal_ind; GSYM MLSHAP_GL_INV]]);;

(* Reduction modulo q is a homomorphism from every subgroup of SL2(Z) to     *)
(* GL2(Z/q).                                                                 *)
let MLSHAP_RED_HOMOMORPHISM = prove
 (`!q (s:int^2^2->bool).
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring) s,
          general_linear_group(integer_mod_ring q))
         (ring_matrix_map (ring_of_int (integer_mod_ring
             q)):int^2^2->int^2^2)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
  MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL
   [`integer_ring`; `integer_mod_ring q`; `ring_of_int (integer_mod_ring q)`]
    GROUP_HOMOMORPHISM_SPECIAL_LINEAR_GROUP)) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV o RAND_CONV)
   [special_linear_group] THEN
  SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ_GEN]);;

(* The line of the first basis vector is a point of the projective line (q   *)
(* prime).                                                                   *)
let MLSHAP_LINE1_IN = prove
 (`!q. prime q
       ==> {v:int^2 | ring_vector (integer_mod_ring q) v /\
                      v$2 = ring_0 (integer_mod_ring q)} IN
           cuspidal_projline q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (integer_mod_ring q)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]; ALL_TAC] THEN
  REWRITE_TAC[MLSHAP_PROJLINE_ALT; IN_IMAGE; IN_ELIM_THM] THEN
  EXISTS_TAC `(lambda i. if i = 1 then ring_1 (integer_mod_ring q)
                         else ring_0 (integer_mod_ring q)):int^2` THEN
  SIMP_TAC[ring_vector; CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH;
           RING_1; RING_0] THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `v:int^2` THEN EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `(v:int^2)$1` THEN
    ASM_SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH;
                 RING_MUL_RID; RING_MUL_RZERO];
    DISCH_THEN(X_CHOOSE_THEN `c:int` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[ring_vector; CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2;
                 ARITH; RING_MUL_RID; RING_MUL_RZERO; RING_MUL; RING_0;
                 RING_1]]);;

(* A matrix over the integers modulo q maps the line of the first basis      *)
(* vector into itself iff its lower left entry is 0.                         *)
let MLSHAP_LINE1_STABLE = prove
 (`!q (M:int^2^2).
        ring_matrix (integer_mod_ring q) M
        ==> (IMAGE (ring_matrix_vector_mul (integer_mod_ring q) M)
                   {v:int^2 | ring_vector (integer_mod_ring q) v /\
                              v$2 = ring_0 (integer_mod_ring q)} SUBSET
             {v:int^2 | ring_vector (integer_mod_ring q) v /\
                        v$2 = ring_0 (integer_mod_ring q)} <=>
             M$2$1 = ring_0 (integer_mod_ring q))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!v:int^2. ring_vector (integer_mod_ring q) v
              ==> (ring_matrix_vector_mul (integer_mod_ring q) M v)$2 =
                  ring_add (integer_mod_ring q)
                   (ring_mul (integer_mod_ring q) ((M:int^2^2)$2$1) (v$1))
                   (ring_mul (integer_mod_ring q) (M$2$2) (v$2))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
       REPEAT STRIP_TAC THEN
    SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
              RING_VECTOR_MATRIX_VECTOR_MUL] THEN
  EQ_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC
     `(lambda i. if i = 1 then ring_1 (integer_mod_ring q)
                 else ring_0 (integer_mod_ring q)):int^2`) THEN
    ASM_SIMP_TAC[ring_vector; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH;
                 RING_1; RING_0; RING_MUL_RID; RING_MUL_RZERO;
                     RING_ADD_RZERO];
    REPEAT STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_vector; DIMINDEX_2; FORALL_1_2]) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO; RING_0]]);;

(* The lower left entry of the reduction modulo q of an integer matrix is 0  *)
(* iff q divides the entry.                                                  *)
let MLSHAP_RED_21 = prove
 (`!q (gg:int^2^2).
        (ring_matrix_map (ring_of_int (integer_mod_ring q)) gg:int^2^2)$2$1 =
        ring_0 (integer_mod_ring q) <=>
        &q divides gg$2$1`,
  SIMP_TAC[ring_matrix_map; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[RING_OF_INT_EQ_0; INTEGER_MOD_RING_CHAR]);;

(* The image of the line of the first basis vector under a matrix is the set *)
(* of the multiples of its first column.                                     *)
let MLSHAP_LINE1_IMAGE = prove
 (`!q (M:int^2^2).
        ring_matrix (integer_mod_ring q) M
        ==> IMAGE (ring_matrix_vector_mul (integer_mod_ring q) M)
                  {v:int^2 | ring_vector (integer_mod_ring q) v /\
                             v$2 = ring_0 (integer_mod_ring q)} =
            IMAGE (\c. (lambda i. ring_mul (integer_mod_ring q) c
                                   ((M:int^2^2)$i$1)):int^2)
                  (ring_carrier (integer_mod_ring q))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!v:int^2. ring_vector (integer_mod_ring q) v /\
              v$2 = ring_0 (integer_mod_ring q)
              ==> ring_matrix_vector_mul (integer_mod_ring q) M v =
                  (lambda i. ring_mul (integer_mod_ring q) (v$1)
                                ((M:int^2^2)$i$1)):int^2`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
       REPEAT STRIP_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; LAMBDA_BETA; ARITH;
             RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
    ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; RING_MUL_RZERO; RING_ADD_RZERO;
                 RING_0] THEN
    ASM_MESON_TAC[RING_MUL_SYM];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `w:int^2` THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `v:int^2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(v:int^2)$1` THEN ASM_SIMP_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_vector; DIMINDEX_2; FORALL_1_2]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `c:int` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(lambda i. if i = 1 then c
                           else ring_0 (integer_mod_ring q)):int^2` THEN
    SUBGOAL_THEN
     `ring_vector (integer_mod_ring q)
       ((lambda i. if i = 1 then c else ring_0 (integer_mod_ring q)):int^2) /\
      ((lambda i. if i = 1 then c
                  else ring_0 (integer_mod_ring q)):int^2)$2 =
      ring_0 (integer_mod_ring q)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ring_vector; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH;
                   RING_0];
      ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]]]);;

(* The set of the multiples of a vector does not change when the vector is   *)
(* multiplied by a unit.                                                     *)
let MLSHAP_LINE_UNIT = prove
 (`!q (w:int^2) y.
        ring_vector (integer_mod_ring q) w /\ ring_unit (integer_mod_ring q) y
        ==> IMAGE (\c. (lambda i. ring_mul (integer_mod_ring q) c
                        (ring_mul (integer_mod_ring q) y (w$i))):int^2)
                  (ring_carrier (integer_mod_ring q)) =
            IMAGE (\c. (lambda i. ring_mul (integer_mod_ring q) c
                                   (w$i)):int^2)
                  (ring_carrier (integer_mod_ring q))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_unit]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `z:int`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_mul (integer_mod_ring q) z y = ring_1
      (integer_mod_ring q)`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_MUL_SYM]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `v:int^2` THEN
  REWRITE_TAC[IN_IMAGE] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `c:int` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `ring_mul (integer_mod_ring q) c y`;
    EXISTS_TAC `ring_mul (integer_mod_ring q) c z` THEN
    SUBGOAL_THEN
     `ring_mul (integer_mod_ring q) (ring_mul (integer_mod_ring q) c z) y = c`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_RID]; ALL_TAC]] THEN
  ASM_SIMP_TAC[RING_MUL; CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH;
               RING_MUL_ASSOC]);;

(* An element of SL2(Z) whose lower left entry is divisible by q maps the    *)
(* line of the first basis vector into itself.                               *)
let MLSHAP_LINE1_FIX_SUBSET = prove
 (`!q (s:int^2^2).
      s IN group_carrier(special_linear_group integer_ring) /\
      &q divides s$2$1
      ==> IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                  (ring_matrix_map (ring_of_int (integer_mod_ring q)) s))
                {v:int^2 | ring_vector (integer_mod_ring q) v /\
                           v$2 = ring_0 (integer_mod_ring q)} SUBSET
          {v:int^2 | ring_vector (integer_mod_ring q) v /\
                     v$2 = ring_0 (integer_mod_ring q)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `group_carrier(special_linear_group
      integer_ring):int^2^2->bool`]
    MLSHAP_RED_HOMOMORPHISM) THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; group_homomorphism;
              SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `s:int^2^2` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`q:num`;
    `ring_matrix_map (ring_of_int (integer_mod_ring q)) (s:int^2^2):int^2^2`]
    MLSHAP_LINE1_STABLE) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `ring_matrix_map (ring_of_int (integer_mod_ring q))
                  (s:int^2^2) IN
                 group_carrier(general_linear_group(integer_mod_ring q))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[MLSHAP_RED_21; SUBSET; FORALL_IN_IMAGE]);;

(* The lower left entry of the inverse is then divisible by q too.           *)
let MLSHAP_INV_21 = prove
 (`!q (s:int^2^2).
        s IN group_carrier(special_linear_group integer_ring) /\
        &q divides s$2$1
        ==> &q divides (group_inv (special_linear_group integer_ring) s)$2$1`,
  REPEAT GEN_TAC THEN SUBST1_TAC(ISPEC `s:int^2^2` RING_MAT2_EXPAND) THEN
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_COMPONENT] THEN
  SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_COMPONENT] THEN
  CONV_TAC INTEGER_RULE);;

(* So such an element fixes the line of the first basis vector (q prime).    *)
let MLSHAP_LINE1_FIX = prove
 (`!q (s:int^2^2).
        prime q /\ s IN group_carrier(special_linear_group integer_ring) /\
        &q divides s$2$1
        ==> IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                    (ring_matrix_map (ring_of_int (integer_mod_ring q)) s))
                  {v:int^2 | ring_vector (integer_mod_ring q) v /\
                             v$2 = ring_0 (integer_mod_ring q)} =
            {v:int^2 | ring_vector (integer_mod_ring q) v /\
                       v$2 = ring_0 (integer_mod_ring q)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_SIMP_TAC[MLSHAP_LINE1_FIX_SUBSET] THEN
  ABBREV_TAC `t = group_inv (special_linear_group integer_ring)
      (s:int^2^2)` THEN
  SUBGOAL_THEN
   `t IN group_carrier(special_linear_group integer_ring) /\
    &q divides (t:int^2^2)$2$1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SIMP_TAC[GROUP_INV; MLSHAP_INV_21];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `t:int^2^2`] MLSHAP_LINE1_FIX_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `q:num` MLSHAP_LINE1_IN) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC
      THEN
  MP_TAC(ISPECL [`q:num`;
    `group_carrier(special_linear_group integer_ring):int^2^2->bool`]
    MLSHAP_RED_HOMOMORPHISM) THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_map (ring_of_int (integer_mod_ring q)) (s:int^2^2) IN
    group_carrier(general_linear_group(integer_mod_ring q))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (ring_of_int (integer_mod_ring q)) (t:int^2^2) =
    group_inv (general_linear_group(integer_mod_ring q))
     (ring_matrix_map (ring_of_int (integer_mod_ring q)) (s:int^2^2))`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SMT_TAC[GROUP_HOMOMORPHISM_INV]; ALL_TAC] THEN
  ABBREV_TAC `xl = {v:int^2 | ring_vector (integer_mod_ring q) v /\
                              v$2 = ring_0 (integer_mod_ring q)}` THEN
  MP_TAC(ISPECL [`q:num`;
    `ring_matrix_map (ring_of_int (integer_mod_ring q)) (s:int^2^2):int^2^2`;
    `ring_matrix_map (ring_of_int (integer_mod_ring q)) (t:int^2^2):int^2^2`;
    `xl:int^2->bool`] MLSHAP_PROJLINE_ACT_COMPOSE) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV] THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC
   `IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
            (ring_matrix_map (ring_of_int (integer_mod_ring q)) (s:int^2^2)))
          (IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
            (ring_matrix_map (ring_of_int (integer_mod_ring q)) (t:int^2^2)))
           xl)` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET_REFL];
    MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[]]);;

(* The action of diag(u,1) on the functions on the projective line does not  *)
(* change the value at the line of the first basis vector.                   *)
let MLSHAP_DIAG_FIX_LINE1 = prove
 (`!q (k:A ring) u (fz:(int^2->bool)->A).
     prime q /\ ring_unit (integer_mod_ring q) u
     ==> cuspidal_ind q k (cuspidal_diag_elem q u) fz
          {v:int^2 | ring_vector (integer_mod_ring q) v /\
                     v$2 = ring_0 (integer_mod_ring q)} =
         fz {v:int^2 | ring_vector (integer_mod_ring q) v /\
                       v$2 = ring_0 (integer_mod_ring q)}`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[cuspidal_ind; RESTRICTION; MLSHAP_LINE1_IN] THEN AP_TERM_TAC
      THEN
  SUBGOAL_THEN `u IN ring_carrier(integer_mod_ring q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
  ABBREV_TAC `D = cuspidal_diag_elem q u` THEN
  SUBGOAL_THEN
   `(D:int^2^2) IN group_carrier(general_linear_group(integer_mod_ring q)) /\
    D$2$1 = ring_0(integer_mod_ring q) /\
    (ring_matrix_inv (integer_mod_ring q) D)$2$1 = ring_0(integer_mod_ring q)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN
    SIMP_TAC[ASSUME `u IN ring_carrier(integer_mod_ring q)`;
             ASSUME `ring_unit (integer_mod_ring q) u`; cuspidal_diag_elem;
                 IN_GENERAL_LINEAR_GROUP_MAT2;
                 RING_MATRIX_INV_MAT2; RING_0; RING_1; RING_MAT2_COMPONENT;
                 RING_NEG_0; RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL_RID;
                 RING_SUB_RZERO; RING_INV];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MLSHAP_GL_INV]) THEN REWRITE_TAC[MLSHAP_GL_INV]
      THEN
  ABBREV_TAC `xl = {v:int^2 | ring_vector (integer_mod_ring q) v /\
                              v$2 = ring_0 (integer_mod_ring q)}` THEN
  SUBGOAL_THEN
   `!M:int^2^2. M IN group_carrier(general_linear_group(integer_mod_ring q))
       /\
                M$2$1 = ring_0(integer_mod_ring q)
                ==> IMAGE (ring_matrix_vector_mul (integer_mod_ring q) M) xl
                    SUBSET xl`
  ASSUME_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN EXPAND_TAC "xl" THEN
    MESON_TAC[MLSHAP_LINE1_STABLE];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`;
    `group_inv (general_linear_group(integer_mod_ring q)) (D:int^2^2)`;
    `D:int^2^2`; `xl:int^2->bool`] MLSHAP_PROJLINE_ACT_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV] THEN EXPAND_TAC "xl" THEN
       ASM_SIMP_TAC[MLSHAP_LINE1_IN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_LINV] THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC
   `IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
            (group_inv (general_linear_group(integer_mod_ring q))
                (D:int^2^2)))
          (IMAGE (ring_matrix_vector_mul (integer_mod_ring q) D) xl)` THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[SUBSET_REFL];
    MATCH_MP_TAC IMAGE_SUBSET THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* The action of diag(u,1), u a unit, is a module endomorphism of the        *)
(* functions on the projective line.                                         *)
let MLSHAP_DIAG_MODULE_HOMOMORPHISM = prove
 (`!q (k:A ring) u.
     prime q /\ ring_unit (integer_mod_ring q) u
     ==> module_homomorphism k
          (product_module (cuspidal_projline q)
              (\L:int^2->bool. ring_module k),
           product_module (cuspidal_projline q)
               (\L:int^2->bool. ring_module k))
          (cuspidal_ind q k (cuspidal_diag_elem q u))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `u IN ring_carrier(integer_mod_ring q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN
   `cuspidal_diag_elem q u IN
    group_carrier(general_linear_group(integer_mod_ring q))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[cuspidal_diag_elem; IN_GENERAL_LINEAR_GROUP_MAT2; RING_0;
                 RING_1; RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL_RID;
                 RING_SUB_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`;
    `general_linear_group(integer_mod_ring q):(int^2^2)group`;
    `\x:int^2^2. x`] MLSHAP_PROJLINE_GROUP_ACTION) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `general_linear_group(integer_mod_ring q):(int^2^2)group`;
    `cuspidal_projline q`;
    `\gg:int^2^2 L. IMAGE (ring_matrix_vector_mul (integer_mod_ring q) gg) L`;
    `cuspidal_ind q (k:A ring)`] MLSHAP_PERM_GROUP_MODULE) THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[group_module] THEN
  DISCH_THEN(MP_TAC o SPEC `cuspidal_diag_elem q u` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[]);;

(* An element of cohcarrier_h1 has the value ARB outside the level group.    *)
let MLSHAP_H1_EXTENSIONAL = prove
 (`!M (H:int->bool) (am:B group#(R->B->B)) y gg.
     y IN group_carrier(FST(cohcarrier_h1 M H am)) /\
     ~(gg IN cohcarrier_gamma_h M H)
     ==> y gg = ARB`,
  REWRITE_TAC[cohcarrier_h1] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
    GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET)) THEN
  REWRITE_TAC[product_module; PRODUCT_GROUP; cartesian_product; IN_ELIM_THM;
              EXTENSIONAL] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The level groups Gamma_H(N), any subgroup H of the units: the stabilizer  *)
(* of the line of the first basis vector, transitivity, the twist.           *)
(* ------------------------------------------------------------------------- *)

(* A subgroup of the units modulo N contains 1.                              *)
let MLSHAP_ONE_IN_SUBGROUP = prove
 (`!N (H:int->bool).
        H subgroup_of unit_group(integer_mod_ring N) ==> &1 rem &N IN H`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
  REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING_CLAUSES]);;

(* The reduction modulo q of an integer matrix is a matrix over Z/q, and it  *)
(* is invertible for an element of SL2(Z).                                   *)
let MLSHAP_RED_MATRIX = prove
 (`!q (s:int^2^2).
        ring_matrix (integer_mod_ring q)
         (ring_matrix_map (ring_of_int (integer_mod_ring q)) s:int^2^2)`,
  SIMP_TAC[ring_matrix; ring_matrix_map; LAMBDA_BETA; RING_OF_INT]);;

let MLSHAP_RED_IN_GL = prove
 (`!q (s:int^2^2).
        s IN group_carrier(special_linear_group integer_ring)
        ==> ring_matrix_map (ring_of_int (integer_mod_ring q)) s IN
            group_carrier(general_linear_group(integer_mod_ring q))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`q:num`;
    `group_carrier(special_linear_group integer_ring):int^2^2->bool`]
    MLSHAP_RED_HOMOMORPHISM) THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; group_homomorphism;
              SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[]);;

(* An element of SL2(Z) fixes the line of the first basis vector modulo q    *)
(* iff q divides its lower left entry.                                       *)
let MLSHAP_LINE1_FIX_EQ = prove
 (`!q (s:int^2^2).
        prime q /\ s IN group_carrier(special_linear_group integer_ring)
        ==> (IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                     (ring_matrix_map (ring_of_int (integer_mod_ring q)) s))
                   {v:int^2 | ring_vector (integer_mod_ring q) v /\
                              v$2 = ring_0 (integer_mod_ring q)} =
             {v:int^2 | ring_vector (integer_mod_ring q) v /\
                        v$2 = ring_0 (integer_mod_ring q)} <=>
             &q divides s$2$1)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o MATCH_MP (SET_RULE
     `!s t:int^2->bool. s = t ==> s SUBSET t`)) THEN
    SIMP_TAC[MLSHAP_LINE1_STABLE; MLSHAP_RED_MATRIX; MLSHAP_RED_21];
    DISCH_TAC THEN MATCH_MP_TAC MLSHAP_LINE1_FIX THEN ASM_REWRITE_TAC[]]);;

(* The stabilizer of the line of the first basis vector in Gamma_H(N) is     *)
(* the level group of N q for the preimage of H (q a prime not dividing N).  *)
let MLSHAP_STABILIZER_LINE1 = prove
 (`!N (H:int->bool) q.
        prime q /\ ~(q divides N)
        ==> {gg | gg IN cohcarrier_gamma_h N H /\
                  IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                          (ring_matrix_map (ring_of_int (integer_mod_ring q))
                             gg))
                        {v:int^2 | ring_vector (integer_mod_ring q) v /\
                                   v$2 = ring_0 (integer_mod_ring q)} =
                  {v:int^2 | ring_vector (integer_mod_ring q) v /\
                             v$2 = ring_0 (integer_mod_ring q)}} =
            cohcarrier_gamma_h (N * q) (cohcarrier_pre_h N q H)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM COHCARRIER_GAMMA_H_INTER_GAMMA0_MUL] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `gg:int^2^2` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_INTER] THEN
  ASM_CASES_TAC `(gg:int^2^2) IN cohcarrier_gamma_h N H` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(gg:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    &N divides gg$2$1`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(gg:int^2^2) IN cohcarrier_gamma_h N H` THEN
    SIMP_TAC[cohcarrier_gamma_h; congruence_subgroup_0; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MLSHAP_LINE1_FIX_EQ; congruence_subgroup_0; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  SUBGOAL_THEN `coprime(&N:int,&q)` MP_TAC THENL
   [REWRITE_TAC[GSYM num_coprime] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  UNDISCH_TAC `&N divides (gg:int^2^2)$2$1` THEN
  CONV_TAC INTEGER_RULE);;

(* Gamma_H(N) INTER Gamma^0(l) is transitive on the projective line modulo   *)
(* q, for q a prime not dividing N l: the matrix (1 + x N j, x; N j, 1) with *)
(* l | x lies in the group, and x, j can be chosen so that its first column  *)
(* is a unit multiple of a given nonzero vector modulo q. (At l = 1 this is  *)
(* the transitivity of Gamma_H(N); the tree has the case H = 1, l = 1 as a   *)
(* local lemma.)                                                             *)
let MLSHAP_GAMMA_UPPER_TRANSITIVE = prove
 (`!N (H:int->bool) q l.
        ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
        prime q /\ ~(q divides N) /\ ~(q divides l)
        ==> !L. L IN cuspidal_projline q
                ==> ?t. t IN cohcarrier_gamma_h N H /\
                        t IN cohcarrier_gamma0_upper l /\
                        IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                                (ring_matrix_map
                                  (ring_of_int (integer_mod_ring q))
                                  t:int^2^2))
                              {v:int^2 | ring_vector (integer_mod_ring q) v /\
                                         v$2 = ring_0 (integer_mod_ring q)} =
                        L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[MLSHAP_PROJLINE_ALT; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `w:int^2` THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(integer_mod_ring q) /\ 0 < q` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ; LT_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= (w:int^2)$1 /\ w$1 < &q /\ &0 <= w$2 /\ w$2 < &q /\
    ~(w$1 = &0 /\ w$2 = &0)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(w = (lambda i. ring_0(integer_mod_ring q)):int^2)` THEN
    UNDISCH_TAC `ring_vector (integer_mod_ring q) (w:int^2)` THEN
    ASM_SIMP_TAC[ring_vector; DIMINDEX_2; FORALL_1_2;
                 INTEGER_MOD_RING_CLAUSES;
                 IN_ELIM_THM; CART_EQ; LAMBDA_BETA; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(&N:int,&q) /\ coprime(&l:int,&q)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM num_coprime] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:int. &0 <= a /\ a < &q /\ ~(a = &0)
            ==> ring_unit (integer_mod_ring q)
                  (ring_inv (integer_mod_ring q) a) /\
                (ring_inv (integer_mod_ring q) a * a == &1) (mod &q)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:int` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `a IN ring_carrier (integer_mod_ring q) /\
      ~(a = ring_0 (integer_mod_ring q))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_mod_ring q`; `a:int`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul (integer_mod_ring q) (ring_inv (integer_mod_ring q) a) a =
      ring_1 (integer_mod_ring q)`
    ASSUME_TAC THENL [ASM_MESON_TAC[RING_MUL_SYM; RING_INV]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ring_unit] THEN ASM_SIMP_TAC[RING_INV] THEN
      EXISTS_TAC `a:int` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `ring_mul (integer_mod_ring q) (ring_inv (integer_mod_ring q) a) a =
        ring_1 (integer_mod_ring q)` THEN
      REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[INT_REM_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x j y. ring_unit (integer_mod_ring q) y /\ &l divides x /\
            (&1 + x * (&N * j) == y * (w:int^2)$1) (mod &q) /\
            (&N * j == y * w$2) (mod &q)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `(w:int^2)$1 = &0` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `(w:int^2)$2`) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `y = ring_inv (integer_mod_ring q) ((w:int^2)$2)` THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`&N:int`; `&q:int`; `&1:int`] (INTEGER_RULE
       `!n q b:int. coprime(n,q) ==> ?j. (n * j == b) (mod q)`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `j:int`) THEN
      MP_TAC(SPECL [`&l:int`; `&q:int`; `-- &1:int`] (INTEGER_RULE
       `!n q b:int. coprime(n,q) ==> ?j. (n * j == b) (mod q)`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `m:int`) THEN
      MAP_EVERY EXISTS_TAC [`&l * m:int`; `j:int`; `y:int`] THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [CONV_TAC INTEGER_RULE; ALL_TAC] THEN
      UNDISCH_TAC `(&l * (m:int) == -- &1) (mod &q)` THEN
      UNDISCH_TAC `(&N * (j:int) == &1) (mod &q)` THEN
      UNDISCH_TAC `(y * (w:int^2)$2 == &1) (mod &q)` THEN
      CONV_TAC INTEGER_RULE;
      FIRST_X_ASSUM(MP_TAC o SPEC `(w:int^2)$1`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `y = ring_inv (integer_mod_ring q) ((w:int^2)$1)` THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`&N:int`; `&q:int`; `y * (w:int^2)$2`] (INTEGER_RULE
       `!n q b:int. coprime(n,q) ==> ?j. (n * j == b) (mod q)`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `j:int`) THEN
      MAP_EVERY EXISTS_TAC [`&0:int`; `j:int`; `y:int`] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(y * (w:int^2)$1 == &1) (mod &q)` THEN
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&1 + x * (&N * j)) rem &q =
    ring_mul (integer_mod_ring q) y ((w:int^2)$1) /\
    (&N * j) rem &q = ring_mul (integer_mod_ring q) y (w$2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[INT_REM_EQ];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mat2 (&1 + x * (&N * j)) x (&N * j) (&1):int^2^2` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_COHCARRIER_GAMMA_H_MAT2; MLSHAP_ONE_IN_SUBGROUP] THEN
    CONJ_TAC THENL [INT_ARITH_TAC; CONV_TAC INTEGER_RULE];
    ASM_REWRITE_TAC[IN_COHCARRIER_GAMMA0_UPPER_MAT2] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (integer_mod_ring q)
     (ring_matrix_map (ring_of_int (integer_mod_ring q))
       (ring_mat2 (&1 + x * (&N * j)) x (&N * j) (&1):int^2^2):int^2^2)`
  ASSUME_TAC THENL [REWRITE_TAC[MLSHAP_RED_MATRIX]; ALL_TAC] THEN
  ASM_SIMP_TAC[MLSHAP_LINE1_IMAGE] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `IMAGE (\c. (lambda i. ring_mul (integer_mod_ring q) c
                 (ring_mul (integer_mod_ring q) y ((w:int^2)$i))):int^2)
          (ring_carrier (integer_mod_ring q))` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH] THEN
    ASM_SIMP_TAC[ring_matrix_map; ring_mat2; LAMBDA_BETA; DIMINDEX_2; ARITH;
                 INTEGER_MOD_RING_OF_INT];
    MATCH_MP_TAC MLSHAP_LINE_UNIT THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The twist: for a module of GL2(Z/m) with action rho, the action of the    *)
(* element diag(l,1) is twisted for the conjugation conj_upper l on          *)
(* Gamma_H(N) INTER Gamma^0(l), because diag(l,1) conj_upper(l)(s) = s       *)
(* diag(l,1) as integer matrices.                                            *)
(* ------------------------------------------------------------------------- *)

let MLSHAP_INT_MAT2_MUL = prove
 (`!a b c d a' b' c' d':int.
        ring_matrix_mul integer_ring (ring_mat2 a b c d)
                                     (ring_mat2 a' b' c' d') =
        ring_mat2 (a * a' + b * c') (a * b' + b * d')
                  (c * a' + d * c') (c * b' + d * d')`,
  SIMP_TAC[RING_MATRIX_MUL_MAT2; INTEGER_RING; IN_UNIV]);;

let MLSHAP_DIAG_CONJ_UPPER = prove
 (`!l s. ~(l = 0) /\ s IN cohcarrier_gamma0_upper l
         ==> ring_matrix_mul integer_ring (ring_mat2 (&l) (&0) (&0) (&1))
                                          (cohcarrier_conj_upper l s) =
             ring_matrix_mul integer_ring s (ring_mat2 (&l) (&0) (&0) (&1))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[IN_COHCARRIER_GAMMA0_UPPER_MAT2; COHCARRIER_CONJ_UPPER_MAT2] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `beta:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(&l:int) divides b`)) THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[MLSHAP_INT_MAT2_MUL; RING_MAT2_EQ] THEN
  CONV_TAC INT_RING);;

(* The element diag(l,1) modulo m.                                           *)
let MLSHAP_DIAG_ELEM_RED = prove
 (`!m l. ring_matrix_map (ring_of_int (integer_mod_ring m))
           (ring_mat2 (&l) (&0) (&0) (&1)) =
         cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l)`,
  REWRITE_TAC[cuspidal_diag_elem; RING_MATRIX_MAP_MAT2; RING_OF_INT_OF_NUM;
              RING_OF_INT_0; RING_OF_INT_1]);;

let MLSHAP_RING_OF_NUM_UNIT = prove
 (`!m l. coprime(l,m)
         ==> ring_unit (integer_mod_ring m)
                       (ring_of_num (integer_mod_ring m) l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INTEGER_MOD_RING_UNIT; RING_OF_NUM] THEN
  ASM_REWRITE_TAC[INTEGER_MOD_RING_OF_NUM; INT_COPRIME_LREM;
                  GSYM num_coprime]);;

let MLSHAP_DIAG_ELEM_IN_GL = prove
 (`!m u. ring_unit (integer_mod_ring m) u
         ==> cuspidal_diag_elem m u IN
             group_carrier(general_linear_group (integer_mod_ring m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `u IN ring_carrier(integer_mod_ring m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
  ASM_SIMP_TAC[cuspidal_diag_elem; IN_GENERAL_LINEAR_GROUP_MAT2; RING_0;
               RING_1; RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL_RID;
               RING_SUB_RZERO]);;

(* GL2(Z/q) acts on the functions on the projective line (the module of the  *)
(* statement ML_COEFF_SHAPIRO_P1).                                           *)
let MLSHAP_GROUP_MODULE_CUSPIDAL_IND = prove
 (`!q (k:A ring).
        group_module k (general_linear_group (integer_mod_ring q))
         (product_module (cuspidal_projline q)
                         (\L:int^2->bool. ring_module k))
         (cuspidal_ind q k)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`;
    `general_linear_group(integer_mod_ring q):(int^2^2)group`;
    `\x:int^2^2. x`] MLSHAP_PROJLINE_GROUP_ACTION) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `general_linear_group(integer_mod_ring q):(int^2^2)group`;
    `cuspidal_projline q`;
    `\(gg:int^2^2) (L:int^2->bool).
        IMAGE (ring_matrix_vector_mul (integer_mod_ring q) gg) L`;
    `cuspidal_ind q (k:A ring)`] MLSHAP_PERM_GROUP_MODULE) THEN
  ASM_SIMP_TAC[]);;

let MLSHAP_RED_TWIST = prove
 (`!(r:A ring) N (H:int->bool) m (vm:B group#(A->B->B))
    (rho:int^2^2->B->B) l.
        group_module r (general_linear_group (integer_mod_ring m)) vm rho /\
        ~(l = 0) /\ coprime(l,m)
        ==> module_homomorphism r (vm,vm)
             (rho (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l)))
            /\
            hcoh_is_twist
             (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l)
             (hcoh_c_top l) vm
             (\s:int^2^2.
                rho (ring_matrix_map (ring_of_int (integer_mod_ring m)) s))
             (rho (cuspidal_diag_elem m
                    (ring_of_num (integer_mod_ring m) l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> LABEL_TAC "amul"
    (el 3 (CONJUNCTS(MATCH_MP GROUP_MODULE_ACTION th)))) THEN
  SUBGOAL_THEN
   `cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l) IN
    group_carrier(general_linear_group (integer_mod_ring m))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLSHAP_DIAG_ELEM_IN_GL THEN
    MATCH_MP_TAC MLSHAP_RING_OF_NUM_UNIT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `dl = cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l)` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o last o CONJUNCTS o
      GEN_REWRITE_RULE I [group_module]) THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[hcoh_is_twist; hcoh_c_top; IN_INTER] THEN
  MAP_EVERY X_GEN_TAC [`s:int^2^2`; `x:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(s:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    cohcarrier_conj_upper l s IN
    group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`N:num`; `H:int->bool`; `l:num`; `s:int^2^2`]
      COHCARRIER_CONJ_UPPER_IN_GAMMA_H) THEN
    UNDISCH_TAC `(s:int^2^2) IN cohcarrier_gamma0_upper l` THEN
    ASM_REWRITE_TAC[cohcarrier_gamma0_upper; cohcarrier_gamma_h;
                    congruence_subgroup_0; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (ring_of_int (integer_mod_ring m)) (s:int^2^2) IN
    group_carrier(general_linear_group (integer_mod_ring m)) /\
    ring_matrix_map (ring_of_int (integer_mod_ring m))
      (cohcarrier_conj_upper l s) IN
    group_carrier(general_linear_group (integer_mod_ring m))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[MLSHAP_RED_IN_GL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group (integer_mod_ring m)) dl
      (ring_matrix_map (ring_of_int (integer_mod_ring m))
        (cohcarrier_conj_upper l s)) =
    group_mul (general_linear_group (integer_mod_ring m))
      (ring_matrix_map (ring_of_int (integer_mod_ring m)) (s:int^2^2)) dl`
  ASSUME_TAC THENL
   [EXPAND_TAC "dl" THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; GSYM MLSHAP_DIAG_ELEM_RED] THEN
    MP_TAC(ISPECL
     [`integer_ring`; `integer_mod_ring m`;
      `ring_of_int (integer_mod_ring m)`;
      `ring_mat2 (&l:int) (&0) (&0) (&1)`; `cohcarrier_conj_upper l s`]
     RING_MATRIX_MAP_MUL) THEN
    MP_TAC(ISPECL
     [`integer_ring`; `integer_mod_ring m`;
      `ring_of_int (integer_mod_ring m)`;
      `s:int^2^2`; `ring_mat2 (&l:int) (&0) (&0) (&1)`]
     RING_MATRIX_MAP_MUL) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; ring_matrix;
                INTEGER_RING; IN_UNIV] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC MLSHAP_DIAG_CONJ_UPPER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(rho:int^2^2->B->B)
     (group_mul (general_linear_group (integer_mod_ring m)) dl
       (ring_matrix_map (ring_of_int (integer_mod_ring m))
         (cohcarrier_conj_upper l s))) x` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "amul" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN USE_THEN "amul" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The data of MLSHAP_PERM_SHAPIRO and MLSHAP_PERM_SHAPIRO_HECKE for the     *)
(* level group Gamma_H(N) on the projective line modulo q: G the group of    *)
(* Gamma_H(N), the action through the reduction modulo q, x0 the line of the *)
(* first basis vector, with stabilizer Gamma_H'(N q), H' the preimage of H.  *)
(* ------------------------------------------------------------------------- *)

let MLSHAP_P1_FACTS = prove
 (`!N (H:int->bool) q (k:A ring).
        ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
        prime q /\ ~(q divides N)
        ==> group_action
             (subgroup_generated (special_linear_group integer_ring)
                                 (cohcarrier_gamma_h N H))
             (cuspidal_projline q)
             (\gg L. IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                       (ring_matrix_map (ring_of_int (integer_mod_ring q)) gg))
                     L) /\
            {v:int^2 | ring_vector (integer_mod_ring q) v /\
                       v$2 = ring_0 (integer_mod_ring q)} IN
            cuspidal_projline q /\
            (!gg f. gg IN group_carrier
                           (subgroup_generated
                             (special_linear_group integer_ring)
                             (cohcarrier_gamma_h N H))
                    ==> ml_red_act q (cuspidal_ind q k) gg f =
                        RESTRICTION (cuspidal_projline q)
                         (\y. f (IMAGE (ring_matrix_vector_mul
                                         (integer_mod_ring q)
                                         (ring_matrix_map
                                           (ring_of_int (integer_mod_ring q))
                                           (group_inv
                                             (subgroup_generated
                                               (special_linear_group
                                                 integer_ring)
                                               (cohcarrier_gamma_h N H))
                                             gg))) y))) /\
            {t | t IN group_carrier
                       (subgroup_generated (special_linear_group integer_ring)
                                           (cohcarrier_gamma_h N H)) /\
                 IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                         (ring_matrix_map (ring_of_int (integer_mod_ring q))
                            t))
                       {v:int^2 | ring_vector (integer_mod_ring q) v /\
                                  v$2 = ring_0 (integer_mod_ring q)} =
                 {v:int^2 | ring_vector (integer_mod_ring q) v /\
                            v$2 = ring_0 (integer_mod_ring q)}} =
            cohcarrier_gamma_h (N * q) (cohcarrier_pre_h N q H) /\
            cohcarrier_gamma_h (N * q) (cohcarrier_pre_h N q H) SUBSET
            cohcarrier_gamma_h N H /\
            cohcarrier_gamma_h (N * q) (cohcarrier_pre_h N q H) subgroup_of
            special_linear_group integer_ring`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COHCARRIER_GAMMA_H_SUBGROUP) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; MLSHAP_LINE1_IN;
               MLSHAP_STABILIZER_LINE1] THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`;
    `subgroup_generated (special_linear_group integer_ring)
                        (cohcarrier_gamma_h N (H:int->bool))`;
    `ring_matrix_map (ring_of_int (integer_mod_ring q)):int^2^2->int^2^2`]
    MLSHAP_PROJLINE_GROUP_ACTION) THEN
  REWRITE_TAC[MLSHAP_RED_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; ml_red_act] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM COHCARRIER_GAMMA_H_INTER_GAMMA0_MUL; INTER_SUBSET];
    MATCH_MP_TAC COHCARRIER_GAMMA_H_SUBGROUP THEN
    MATCH_MP_TAC COHCARRIER_PRE_H_SUBGROUP THEN ASM_REWRITE_TAC[]]);;

(* The functions on the projective line as a module of Gamma_H(N).           *)
let MLSHAP_P1_GROUP_MODULE = prove
 (`!N (H:int->bool) q (k:A ring).
        ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
        prime q /\ ~(q divides N)
        ==> group_module k
             (subgroup_generated (special_linear_group integer_ring)
                                 (cohcarrier_gamma_h N H))
             (product_module (cuspidal_projline q)
                             (\L:int^2->bool. ring_module k))
             (ml_red_act q (cuspidal_ind q k))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`N:num`; `H:int->bool`; `q:num`; `k:A ring`]
    MLSHAP_P1_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC MLSHAP_PERM_GROUP_MODULE THEN
  EXISTS_TAC
   `\(gg:int^2^2) (L:int^2->bool).
        IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                (ring_matrix_map (ring_of_int (integer_mod_ring q)) gg)) L`
  THEN
  ASM_REWRITE_TAC[]);;

let MLSHAP_P1_HECKE_FACTS = prove
 (`!N (H:int->bool) q (k:A ring) l.
        ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
        prime q /\ ~(q divides N) /\ ~(l = 0) /\ coprime(l,q)
        ==> (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l)
            subgroup_of
            subgroup_generated (special_linear_group integer_ring)
                               (cohcarrier_gamma_h N H) /\
            FINITE
             {right_coset
               (subgroup_generated (special_linear_group integer_ring)
                                   (cohcarrier_gamma_h N H))
               (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l) x |
              x |
              x IN group_carrier
                    (subgroup_generated (special_linear_group integer_ring)
                                        (cohcarrier_gamma_h N H))} /\
            (!y. y IN cuspidal_projline q
                 ==> ?s. s IN cohcarrier_gamma_h N H INTER
                              cohcarrier_gamma0_upper l /\
                         IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                                 (ring_matrix_map
                                   (ring_of_int (integer_mod_ring q)) s))
                               {v:int^2 | ring_vector (integer_mod_ring q) v /\
                                          v$2 = ring_0 (integer_mod_ring q)} =
                         y) /\
            group_homomorphism
             (subgroup_generated
               (subgroup_generated (special_linear_group integer_ring)
                                   (cohcarrier_gamma_h N H))
               (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l),
              subgroup_generated (special_linear_group integer_ring)
                                 (cohcarrier_gamma_h N H))
             (hcoh_c_top l) /\
            module_homomorphism k
             (product_module (cuspidal_projline q)
                             (\L:int^2->bool. ring_module k),
              product_module (cuspidal_projline q)
                             (\L:int^2->bool. ring_module k))
             (cuspidal_ind q k
               (cuspidal_diag_elem q (ring_of_num (integer_mod_ring q) l))) /\
            hcoh_is_twist
             (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l)
             (hcoh_c_top l)
             (product_module (cuspidal_projline q)
                             (\L:int^2->bool. ring_module k))
             (ml_red_act q (cuspidal_ind q k))
             (cuspidal_ind q k
               (cuspidal_diag_elem q (ring_of_num (integer_mod_ring q) l))) /\
            (!w. w IN group_carrier(FST(product_module (cuspidal_projline q)
                                         (\L:int^2->bool. ring_module k)))
                 ==> cuspidal_ind q k
                      (cuspidal_diag_elem q
                        (ring_of_num (integer_mod_ring q) l)) w
                      {v:int^2 | ring_vector (integer_mod_ring q) v /\
                                 v$2 = ring_0 (integer_mod_ring q)} =
                     w {v:int^2 | ring_vector (integer_mod_ring q) v /\
                                  v$2 = ring_0 (integer_mod_ring q)}) /\
            (!s. s IN cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l /\
                 IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                         (ring_matrix_map (ring_of_int (integer_mod_ring q))
                            s))
                       {v:int^2 | ring_vector (integer_mod_ring q) v /\
                                  v$2 = ring_0 (integer_mod_ring q)} =
                 {v:int^2 | ring_vector (integer_mod_ring q) v /\
                            v$2 = ring_0 (integer_mod_ring q)}
                 ==> IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                             (ring_matrix_map
                               (ring_of_int (integer_mod_ring q))
                               (hcoh_c_top l s)))
                           {v:int^2 | ring_vector (integer_mod_ring q) v /\
                                      v$2 = ring_0 (integer_mod_ring q)} =
                     {v:int^2 | ring_vector (integer_mod_ring q) v /\
                                v$2 = ring_0 (integer_mod_ring q)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COHCARRIER_GAMMA_H_SUBGROUP) THEN
  SUBGOAL_THEN `~(q divides l)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_COPRIME_EQ; COPRIME_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (integer_mod_ring q) (ring_of_num (integer_mod_ring q) l)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLSHAP_RING_OF_NUM_UNIT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC COHCARRIER_GAMMA_H_UPPER_RIGHT_COSETS_FINITE THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `y:int^2->bool` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `H:int->bool`; `q:num`; `l:num`]
      MLSHAP_GAMMA_UPPER_TRANSITIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:int^2->bool`) THEN
    ASM_REWRITE_TAC[IN_INTER; GSYM CONJ_ASSOC];
    SUBGOAL_THEN `hcoh_c_top l = cohcarrier_conj_upper l` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; hcoh_c_top]; ALL_TAC] THEN
    SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT; INTER_SUBSET] THEN
    ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_HOMOMORPHISM];
    MATCH_MP_TAC MLSHAP_DIAG_MODULE_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `N:num`; `H:int->bool`; `q:num`;
      `product_module (cuspidal_projline q)
                      (\L:int^2->bool. ring_module (k:A ring))`;
      `cuspidal_ind q (k:A ring)`; `l:num`] MLSHAP_RED_TWIST) THEN
    ASM_REWRITE_TAC[MLSHAP_GROUP_MODULE_CUSPIDAL_IND; ml_red_act] THEN
    SIMP_TAC[];
    X_GEN_TAC `w:(int^2->bool)->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC MLSHAP_DIAG_FIX_LINE1 THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `s:int^2^2` THEN REWRITE_TAC[IN_INTER; hcoh_c_top] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    SUBGOAL_THEN
     `(s:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
      cohcarrier_conj_upper l s IN
      group_carrier(special_linear_group integer_ring)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`N:num`; `H:int->bool`; `l:num`; `s:int^2^2`]
        COHCARRIER_CONJ_UPPER_IN_GAMMA_H) THEN
      UNDISCH_TAC `(s:int^2^2) IN cohcarrier_gamma0_upper l` THEN
      ASM_REWRITE_TAC[cohcarrier_gamma0_upper; cohcarrier_gamma_h;
                      congruence_subgroup_0; IN_ELIM_THM] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MLSHAP_LINE1_FIX_EQ] THEN
    REWRITE_TAC[cohcarrier_conj_upper; RING_MAT2_COMPONENT] THEN
    CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* Shapiro's lemma for the projective line at the level group Gamma_H(N):    *)
(* an isomorphism from H^1(Gamma_H(N), k[P^1(F_q)]) onto the homomorphisms   *)
(* from Gamma_H'(N q) to k that carries the Hecke operator of every l prime  *)
(* to q (twisted by diag(l,1)) to the Hecke operator T_l. For H = 1 and l    *)
(* prime this is HCOH_SHAPIRO_IND_KER_UNITS_LINEAR, without its hypothesis   *)
(* on the twist.                                                             *)
(* ------------------------------------------------------------------------- *)

let MLSHAP_P1_SHAPIRO = prove
 (`!N (H:int->bool) q (k:A ring).
        ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
        prime q /\ ~(q divides N)
        ==> ?ph. module_isomorphism k
                  (ml_h1_coeff N H q
                    (product_module (cuspidal_projline q)
                                    (\L:int^2->bool. ring_module k))
                    (cuspidal_ind q k),
                   cohcarrier_h1 (N * q) (cohcarrier_pre_h N q H)
                                 (ring_module k)) ph /\
                 !l x. ~(l = 0) /\ coprime(l,q) /\
                       x IN group_carrier(FST(ml_h1_coeff N H q
                             (product_module (cuspidal_projline q)
                                             (\L:int^2->bool. ring_module k))
                             (cuspidal_ind q k)))
                       ==> ml_hecke_coeff N H q
                             (product_module (cuspidal_projline q)
                                             (\L:int^2->bool. ring_module k))
                             (cuspidal_ind q k) l x IN
                           group_carrier(FST(ml_h1_coeff N H q
                             (product_module (cuspidal_projline q)
                                             (\L:int^2->bool. ring_module k))
                             (cuspidal_ind q k))) /\
                           ph (ml_hecke_coeff N H q
                                (product_module (cuspidal_projline q)
                                   (\L:int^2->bool. ring_module k))
                                (cuspidal_ind q k) l x) =
                           cohcarrier_hecke_t (N * q) (cohcarrier_pre_h N q H)
                                              l (ring_module k) (ph x)`,
  let grp_t = `subgroup_generated (special_linear_group integer_ring)
                                  (cohcarrier_gamma_h N (H:int->bool))`
  and act_t = `\(gg:int^2^2) (L:int^2->bool).
                 IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                         (ring_matrix_map (ring_of_int (integer_mod_ring q))
                            gg)) L`
  and pt_t = `{v:int^2 | ring_vector (integer_mod_ring q) v /\
                         v$2 = ring_0 (integer_mod_ring q)}`
  and ind_t = `ml_red_act q (cuspidal_ind q (k:A ring))`
  and vm_t = `product_module (cuspidal_projline q)
                             (\L:int^2->bool. ring_module (k:A ring))`
  and s2_t = `cohcarrier_gamma_h N (H:int->bool) INTER
              cohcarrier_gamma0_upper l`
  and tw_t = `cuspidal_ind q (k:A ring)
               (cuspidal_diag_elem q (ring_of_num (integer_mod_ring q) l))` in
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_h1_coeff; ml_hecke_coeff] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `H:int->bool`; `q:num`; `k:A ring`]
    MLSHAP_P1_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "act") (CONJUNCTS_THEN2 (LABEL_TAC "stab")
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`N:num`; `H:int->bool`; `q:num`; `k:A ring`]
    MLSHAP_P1_GROUP_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COHCARRIER_GAMMA_H_SUBGROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; grp_t; `cuspidal_projline q`; act_t; pt_t; ind_t]
    MLSHAP_PERM_SHAPIRO) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:int^2->bool` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `H:int->bool`; `q:num`; `1`]
      MLSHAP_GAMMA_UPPER_TRANSITIVE) THEN
    ASM_REWRITE_TAC[DIVIDES_ONE] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[PRIME_1]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:int^2->bool`) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `ph:((int^2^2->(int^2->bool)->A)->bool)->int^2^2->A`
    (CONJUNCTS_THEN2 (LABEL_TAC "iso0") (LABEL_TAC "phf"))) THEN
  SUBGOAL_THEN
   `module_isomorphism k
     (hcoh_h1_space
       (subgroup_generated (special_linear_group integer_ring)
                           (cohcarrier_gamma_h N H))
       (product_module (cuspidal_projline q) (\L:int^2->bool. ring_module k))
       (ml_red_act q (cuspidal_ind q k)),
      cohcarrier_h1 (N * q) (cohcarrier_pre_h N q H) (ring_module k))
     (ph:((int^2^2->(int^2->bool)->A)->bool)->int^2^2->A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_h1] THEN USE_THEN "iso0" ACCEPT_TAC; ALL_TAC] THEN
  REMOVE_THEN "iso0" (K ALL_TAC) THEN
  EXISTS_TAC `ph:((int^2^2->(int^2->bool)->A)->bool)->int^2^2->A` THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `x:(int^2^2->(int^2->bool)->A)->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `H:int->bool`; `q:num`; `k:A ring`; `l:num`]
    MLSHAP_P1_HECKE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  DISCH_THEN(LABEL_TAC "phin" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MP_TAC(ISPECL
   [`k:A ring`; grp_t;
    mk_comb(`group_carrier:(int^2^2)group->int^2^2->bool`,grp_t);
    s2_t; `hcoh_c_top l`; vm_t; ind_t; tw_t]
   MODULE_HOMOMORPHISM_HCOH_H1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_GENERATED_GROUP_CARRIER];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:(int^2^2->(int^2->bool)->A)->bool` o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `gg:int^2^2` THEN
  ASM_CASES_TAC
   `(gg:int^2^2) IN
    cohcarrier_gamma_h (N * q) (cohcarrier_pre_h N q H)`
  THENL
   [ALL_TAC;
    TRANS_TAC EQ_TRANS `ARB:A` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`N * q`; `cohcarrier_pre_h N q (H:int->bool)`;
        `ring_module (k:A ring)`] MLSHAP_H1_EXTENSIONAL) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "phin" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[cohcarrier_hecke_t; RESTRICTION]]] THEN
  SUBGOAL_THEN
   `(gg:int^2^2) IN
    group_carrier(subgroup_generated (special_linear_group integer_ring)
                                     (cohcarrier_gamma_h N H)) /\
    IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
            (ring_matrix_map (ring_of_int (integer_mod_ring q)) gg))
          {v:int^2 | ring_vector (integer_mod_ring q) v /\
                     v$2 = ring_0 (integer_mod_ring q)} =
    {v:int^2 | ring_vector (integer_mod_ring q) v /\
               v$2 = ring_0 (integer_mod_ring q)}`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(gg:int^2^2) IN
      cohcarrier_gamma_h (N * q) (cohcarrier_pre_h N q H)` THEN
    USE_THEN "stab" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; grp_t; `cuspidal_projline q`; act_t; pt_t; ind_t; s2_t;
    `hcoh_c_top l`; tw_t;
    `ph:((int^2^2->(int^2->bool)->A)->bool)->int^2^2->A`;
    `x:(int^2^2->(int^2->bool)->A)->bool`; `gg:int^2^2`]
   MLSHAP_PERM_SHAPIRO_HECKE) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_gamma_h (N * q) (cohcarrier_pre_h N q H) INTER
    (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l) =
    cohcarrier_gamma_h (N * q) (cohcarrier_pre_h N q H) INTER
    cohcarrier_gamma0_upper l`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `cohcarrier_gamma_h (N * q) (cohcarrier_pre_h N q H) SUBSET
      cohcarrier_gamma_h N H`) THEN
    SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COHCARRIER_HECKE_T_APPLY] THEN
  ASM_REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED;
                  MLSHAP_TRANSFER_ELEMENT_SUBGROUP; hcoh_c_top]);;

(* ========================================================================= *)
(* 4. The statement for the projective line: a system of eigenvalues occurs  *)
(* in H^1(Gamma_H(N), k[P^1(F_q)]) iff it occurs in Hom(Gamma_H'(N q), k).   *)
(* ========================================================================= *)

let ML_COEFF_SHAPIRO_P1 = prove
 (`!N (H:int->bool) q (k:A ring) (sp:num->bool) (th:num+int->A).
     ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
     prime q /\ ~(q divides N) /\ field k /\
     (!l. prime l ==> th(INL l) IN ring_carrier k)
     ==> (ml_coeff_eigen N H q
            (product_module (cuspidal_projline q)
                            (\L:int^2->bool. ring_module k))
            (cuspidal_ind q k) sp th <=>
          ml_h1_eigen (N * q) (cohcarrier_pre_h N q H) k sp th)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `H:int->bool`; `q:num`; `k:A ring`]
    MLSHAP_P1_SHAPIRO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `ph:((int^2^2->(int^2->bool)->A)->bool)->int^2^2->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hk"))) THEN
  REWRITE_TAC[ml_coeff_eigen; ml_h1_eigen] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ml_h1_coeff N H q
      (product_module (cuspidal_projline q)
                      (\L:int^2->bool. ring_module (k:A ring)))
      (cuspidal_ind q k)`;
    `cohcarrier_h1 (N * q) (cohcarrier_pre_h N q H) (ring_module (k:A ring))`;
    `ph:((int^2^2->(int^2->bool)->A)->bool)->int^2^2->A`;
    `\l. prime l /\ ~(l IN (sp:num->bool)) /\ ~(l divides N * q)`;
    `ml_hecke_coeff N H q
      (product_module (cuspidal_projline q)
                      (\L:int^2->bool. ring_module (k:A ring)))
      (cuspidal_ind q k)`;
    `\l. cohcarrier_hecke_t (N * q) (cohcarrier_pre_h N q H) l
                            (ring_module (k:A ring))`;
    `\l:num. (th:num+int->A) (INL l)`] MLSHAP_EIGEN_TRANSPORT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ml_h1_coeff] THEN MATCH_MP_TAC MLSHAP_MODULE_H1_SPACE THEN
    MATCH_MP_TAC MLSHAP_P1_GROUP_MODULE THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC
     [`l:num`; `x:(int^2^2->(int^2->bool)->A)->bool`] THEN
    STRIP_TAC THEN USE_THEN "hk" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[PRIME_IMP_NZ];
      ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN ASM_SMT_TAC[DIVIDES_LMUL]];
    ASM_SIMP_TAC[]]);;

(* The preimage of the full unit group is the full unit group, and the       *)
(* statement at the level groups Gamma_0.                                    *)
let MLSHAP_PRE_H_TOP = prove
 (`!N q. ~(N = 0)
         ==> cohcarrier_pre_h N q
               (group_carrier(unit_group(integer_mod_ring N))) =
             group_carrier(unit_group(integer_mod_ring (N * q)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cohcarrier_pre_h] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:int. x IN s ==> P x) ==> {x | x IN s /\ P x} = s`) THEN
  X_GEN_TAC `u:int` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N * q`; `N:num`] COHCARRIER_UNIT_GROUP_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `u:int` o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

let MLSHAP_COEFF_SHAPIRO_P1_TOP = prove
 (`!N q (k:A ring) (sp:num->bool) (th:num+int->A).
     ~(N = 0) /\ prime q /\ ~(q divides N) /\ field k /\
     (!l. prime l ==> th(INL l) IN ring_carrier k)
     ==> (ml_coeff_eigen N (group_carrier(unit_group(integer_mod_ring N))) q
            (product_module (cuspidal_projline q)
                            (\L:int^2->bool. ring_module k))
            (cuspidal_ind q k) sp th <=>
          ml_h1_eigen (N * q)
            (group_carrier(unit_group(integer_mod_ring (N * q)))) k sp th)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`; `q:num`;
    `k:A ring`; `sp:num->bool`; `th:num+int->A`] ML_COEFF_SHAPIRO_P1) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_OF; MLSHAP_PRE_H_TOP]);;

(* ========================================================================= *)
(* 5. The ordered pairs of distinct lines of (Z/q)^2 with the diagonal       *)
(* action. The base point is (line of e1, line of e2), the second line being *)
(* the image of the first under the matrix (0 -1; 1 0) of SL2(Z); its        *)
(* stabilizer in Gamma_H(N) is Gamma_H'(N q) INTER Gamma^0(q), which         *)
(* cohcarrier_conj_lower q identifies with the level group of N q q for the  *)
(* preimage of H.                                                            *)
(* ========================================================================= *)

(* A point a w x is fixed by s iff x is fixed by w^-1 s w.                   *)
let MLSHAP_ACTION_CONJ_FIX = prove
 (`!(G:K group) (xs:Y->bool) (a:K->Y->Y) s w x.
        group_action G xs a /\ s IN group_carrier G /\
        w IN group_carrier G /\ x IN xs
        ==> (a s (a w x) = a w x <=>
             a (group_mul G (group_inv G w) (group_mul G s w)) x = x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  SUBGOAL_THEN
   `(a:K->Y->Y) (group_mul G (group_inv G w) (group_mul G s w)) x =
    a (group_inv G w) (a s (a w x))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_ACTION_LINV THEN
    EXISTS_TAC `xs:Y->bool` THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `xs:Y->bool`; `a:K->Y->Y`; `w:K`;
                   `(a:K->Y->Y) s (a w x)`] GROUP_ACTION_RINV) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* SL2(Z) acts on the projective line modulo q through the reduction.        *)
let MLSHAP_SL2_ACTION = prove
 (`!q. group_action (special_linear_group integer_ring) (cuspidal_projline q)
        (\gg L. IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                  (ring_matrix_map (ring_of_int (integer_mod_ring q)) gg))
                L)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`q:num`; `integer_ring`;
    `special_linear_group integer_ring:(int^2^2)group`;
    `ring_matrix_map (ring_of_int (integer_mod_ring q)):int^2^2->int^2^2`]
    MLSHAP_PROJLINE_GROUP_ACTION) THEN
  MP_TAC(ISPECL [`q:num`;
    `group_carrier(special_linear_group integer_ring):int^2^2->bool`]
    MLSHAP_RED_HOMOMORPHISM) THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* The matrix (0 -1; 1 0) and the conjugation by it.                         *)
let MLSHAP_SWAP_IN_SL2 = prove
 (`ring_mat2 (&0) (-- &1) (&1) (&0) IN
   group_carrier(special_linear_group integer_ring)`,
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN INT_ARITH_TAC);;

let MLSHAP_SWAP_CONJ_21 = prove
 (`!s:int^2^2.
        s IN group_carrier(special_linear_group integer_ring)
        ==> (group_mul (special_linear_group integer_ring)
              (group_inv (special_linear_group integer_ring)
                (ring_mat2 (&0) (-- &1) (&1) (&0)))
              (group_mul (special_linear_group integer_ring) s
                (ring_mat2 (&0) (-- &1) (&1) (&0))))$2$1 =
            --(s$1$2)`,
  GEN_TAC THEN SUBST1_TAC(ISPEC `s:int^2^2` RING_MAT2_EXPAND) THEN
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_COMPONENT] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_COMPONENT;
               INT_ARITH `&0 * &0 - -- &1 * &1:int = &1`] THEN
  CONV_TAC INT_RING);;

(* The line of the second basis vector, as the image of the line of the      *)
(* first under (0 -1; 1 0): it is a point of the projective line, different  *)
(* from the first, and an element of SL2(Z) fixes it modulo q iff q divides  *)
(* its upper right entry.                                                    *)
let MLSHAP_LINE2 = prove
 (`!q. prime q
       ==> IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                   (ring_matrix_map (ring_of_int (integer_mod_ring q))
                     (ring_mat2 (&0) (-- &1) (&1) (&0))))
                 {v:int^2 | ring_vector (integer_mod_ring q) v /\
                            v$2 = ring_0 (integer_mod_ring q)} IN
           cuspidal_projline q /\
           ~(IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                     (ring_matrix_map (ring_of_int (integer_mod_ring q))
                       (ring_mat2 (&0) (-- &1) (&1) (&0))))
                   {v:int^2 | ring_vector (integer_mod_ring q) v /\
                              v$2 = ring_0 (integer_mod_ring q)} =
             {v:int^2 | ring_vector (integer_mod_ring q) v /\
                        v$2 = ring_0 (integer_mod_ring q)})`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC MLSHAP_PROJLINE_ACT THEN
    ASM_SIMP_TAC[MLSHAP_RED_IN_GL; MLSHAP_SWAP_IN_SL2; MLSHAP_LINE1_IN];
    ASM_SIMP_TAC[MLSHAP_LINE1_FIX_EQ; MLSHAP_SWAP_IN_SL2;
                 RING_MAT2_COMPONENT] THEN
    REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN
    ASM_MESON_TAC[PRIME_1]]);;

let MLSHAP_LINE2_FIX_EQ = prove
 (`!q (s:int^2^2).
        prime q /\ s IN group_carrier(special_linear_group integer_ring)
        ==> (IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                     (ring_matrix_map (ring_of_int (integer_mod_ring q)) s))
                   (IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                           (ring_matrix_map
                             (ring_of_int (integer_mod_ring q))
                             (ring_mat2 (&0) (-- &1) (&1) (&0))))
                         {v:int^2 | ring_vector (integer_mod_ring q) v /\
                                    v$2 = ring_0 (integer_mod_ring q)}) =
             IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                     (ring_matrix_map (ring_of_int (integer_mod_ring q))
                       (ring_mat2 (&0) (-- &1) (&1) (&0))))
                   {v:int^2 | ring_vector (integer_mod_ring q) v /\
                              v$2 = ring_0 (integer_mod_ring q)} <=>
             &q divides s$1$2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`;
    `cuspidal_projline q`;
    `\(gg:int^2^2) (L:int^2->bool).
        IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                (ring_matrix_map (ring_of_int (integer_mod_ring q)) gg)) L`;
    `s:int^2^2`; `ring_mat2 (&0:int) (-- &1) (&1) (&0)`;
    `{v:int^2 | ring_vector (integer_mod_ring q) v /\
                v$2 = ring_0 (integer_mod_ring q)}`]
   MLSHAP_ACTION_CONJ_FIX)) THEN
  ASM_SIMP_TAC[MLSHAP_SL2_ACTION; MLSHAP_SWAP_IN_SL2; MLSHAP_LINE1_IN] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[MLSHAP_LINE1_FIX_EQ; GROUP_MUL; GROUP_INV;
               MLSHAP_SWAP_IN_SL2; MLSHAP_SWAP_CONJ_21] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The set of the ordered pairs of distinct lines, the action of a matrix of *)
(* GL2(Z/q) on the functions on it (as cuspidal_ind on the functions on the  *)
(* lines), and the base point.                                               *)
(* ------------------------------------------------------------------------- *)

let ml_line_pairs = new_definition
 `ml_line_pairs q =
        {p:(int^2->bool)#(int^2->bool) |
         FST p IN cuspidal_projline q /\ SND p IN cuspidal_projline q /\
         ~(FST p = SND p)}`;;

let ml_line_pairs_ind = new_definition
 `ml_line_pairs_ind q (k:A ring) (s:int^2^2)
                    (f:(int^2->bool)#(int^2->bool)->A) =
        RESTRICTION (ml_line_pairs q)
         (\p. f (IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                         (ring_matrix_inv (integer_mod_ring q) s)) (FST p),
                 IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                         (ring_matrix_inv (integer_mod_ring q) s))
                       (SND p)))`;;

let ml_line_pairs_base = new_definition
 `ml_line_pairs_base q =
        ({v:int^2 | ring_vector (integer_mod_ring q) v /\
                    v$2 = ring_0 (integer_mod_ring q)},
         IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                 (ring_matrix_map (ring_of_int (integer_mod_ring q))
                   (ring_mat2 (&0) (-- &1) (&1) (&0))))
               {v:int^2 | ring_vector (integer_mod_ring q) v /\
                          v$2 = ring_0 (integer_mod_ring q)})`;;

let MLSHAP_PAIRS_BASE_IN = prove
 (`!q. prime q ==> ml_line_pairs_base q IN ml_line_pairs q`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MLSHAP_LINE2) THEN
  REWRITE_TAC[ml_line_pairs_base; ml_line_pairs; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[MLSHAP_LINE1_IN]);;

(* A homomorphism rho from a group G to GL2(Z/q) makes G act on the pairs,   *)
(* and ml_line_pairs_ind q k composed with rho is the induced action on the  *)
(* functions.                                                                *)
let MLSHAP_PAIRS_GROUP_ACTION = prove
 (`!q (k:A ring) (G:K group) (rho:K->int^2^2).
        group_homomorphism (G,general_linear_group(integer_mod_ring q)) rho
        ==> group_action G (ml_line_pairs q)
              (\gg p. IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                             (rho gg)) (FST p),
                      IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                             (rho gg)) (SND p)) /\
            (!gg f. gg IN group_carrier G
                    ==> ml_line_pairs_ind q k (rho gg) f =
                        RESTRICTION (ml_line_pairs q)
                         (\p. f (IMAGE (ring_matrix_vector_mul
                                         (integer_mod_ring q)
                                         (rho (group_inv G gg))) (FST p),
                                 IMAGE (ring_matrix_vector_mul
                                         (integer_mod_ring q)
                                         (rho (group_inv G gg))) (SND p))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`q:num`; `k:A ring`; `G:K group`; `rho:K->int^2^2`]
      MLSHAP_PROJLINE_GROUP_ACTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MLSHAP_GROUP_ACTION_PAIRS o CONJUNCT1) THEN
    REWRITE_TAC[ml_line_pairs];
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_INV th])
    THEN
    REWRITE_TAC[ml_line_pairs_ind; GSYM MLSHAP_GL_INV]]);;

(* The stabilizer of the base point.                                         *)
let MLSHAP_PAIRS_FIX_EQ = prove
 (`!q (s:int^2^2).
        prime q /\ s IN group_carrier(special_linear_group integer_ring)
        ==> ((IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                     (ring_matrix_map (ring_of_int (integer_mod_ring q)) s))
                   (FST(ml_line_pairs_base q)),
              IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                     (ring_matrix_map (ring_of_int (integer_mod_ring q)) s))
                   (SND(ml_line_pairs_base q))) =
             ml_line_pairs_base q <=>
             &q divides s$2$1 /\ &q divides s$1$2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ml_line_pairs_base; PAIR_EQ] THEN
  ASM_SIMP_TAC[MLSHAP_LINE1_FIX_EQ; MLSHAP_LINE2_FIX_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Transitivity on the pairs: Gamma_H(N) INTER Gamma^0(l) is transitive on   *)
(* the lines (MLSHAP_GAMMA_UPPER_TRANSITIVE), and its elements (1 b; 0 1)    *)
(* with l | b fix the first line and carry the second line to any line other *)
(* than the first.                                                           *)
(* ------------------------------------------------------------------------- *)

(* The inverse modulo a prime q of a nonzero residue.                        *)
let MLSHAP_MOD_INV = prove
 (`!q a. prime q /\ &0 <= a /\ a < &q /\ ~(a = &0)
         ==> ring_unit (integer_mod_ring q)
               (ring_inv (integer_mod_ring q) a) /\
             (ring_inv (integer_mod_ring q) a * a == &1) (mod &q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(integer_mod_ring q) /\ 0 < q` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ; LT_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `a IN ring_carrier (integer_mod_ring q) /\
    ~(a = ring_0 (integer_mod_ring q))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `a:int`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul (integer_mod_ring q) (ring_inv (integer_mod_ring q) a) a =
    ring_1 (integer_mod_ring q)`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_MUL_SYM; RING_INV]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ring_unit] THEN ASM_SIMP_TAC[RING_INV] THEN
    EXISTS_TAC `a:int` THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC
     `ring_mul (integer_mod_ring q) (ring_inv (integer_mod_ring q) a) a =
      ring_1 (integer_mod_ring q)` THEN
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[INT_REM_EQ]]);;

(* The multiples of a vector (a,0), a nonzero, are the first line (the       *)
(* vector is given by its two components f 1 and f 2).                       *)
let MLSHAP_LINE1_SPAN = prove
 (`!q (f:num->int).
        prime q /\ f 1 IN ring_carrier (integer_mod_ring q) /\
        ~(f 1 = ring_0 (integer_mod_ring q)) /\
        f 2 = ring_0 (integer_mod_ring q)
        ==> IMAGE (\c. (lambda i. ring_mul (integer_mod_ring q) c
                                           (f i)):int^2)
                  (ring_carrier (integer_mod_ring q)) =
            {v:int^2 | ring_vector (integer_mod_ring q) v /\
                       v$2 = ring_0 (integer_mod_ring q)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(integer_mod_ring q)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (integer_mod_ring q) ((f:num->int) 1)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `v:int^2` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:int` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[ring_vector; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH;
                 RING_MUL; RING_MUL_RZERO; RING_0];
    STRIP_TAC THEN
    EXISTS_TAC
     `ring_mul (integer_mod_ring q) ((v:int^2)$1)
        (ring_inv (integer_mod_ring q) ((f:num->int) 1))` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_vector; DIMINDEX_2; FORALL_1_2]) THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; CART_EQ; LAMBDA_BETA; DIMINDEX_2;
                 FORALL_1_2; ARITH; RING_MUL_RZERO; GSYM RING_MUL_ASSOC;
                 RING_MUL_LINV; RING_MUL_RID]]);;

(* Two matrices with the same first column have the same image of the first  *)
(* line.                                                                     *)
let MLSHAP_LINE1_IMAGE_EQ = prove
 (`!q (M:int^2^2) (M':int^2^2).
        ring_matrix (integer_mod_ring q) M /\
        ring_matrix (integer_mod_ring q) M' /\
        M$1$1 = M'$1$1 /\ M$2$1 = M'$2$1
        ==> IMAGE (ring_matrix_vector_mul (integer_mod_ring q) M)
                  {v:int^2 | ring_vector (integer_mod_ring q) v /\
                             v$2 = ring_0 (integer_mod_ring q)} =
            IMAGE (ring_matrix_vector_mul (integer_mod_ring q) M')
                  {v:int^2 | ring_vector (integer_mod_ring q) v /\
                             v$2 = ring_0 (integer_mod_ring q)}`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MLSHAP_LINE1_IMAGE] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  ASM_SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH]);;

(* An element (1 b; 0 1) of Gamma_H(N) INTER Gamma^0(l) fixes the first line *)
(* and carries the second line to a given line other than the first (q a     *)
(* prime not dividing l).                                                    *)
let MLSHAP_GAMMA_UPPER_LINE2 = prove
 (`!N (H:int->bool) q l.
        H subgroup_of unit_group(integer_mod_ring N) /\
        prime q /\ ~(q divides l)
        ==> !L. L IN cuspidal_projline q /\
                ~(L = {v:int^2 | ring_vector (integer_mod_ring q) v /\
                                 v$2 = ring_0 (integer_mod_ring q)})
                ==> ?u. u IN cohcarrier_gamma_h N H /\
                        u IN cohcarrier_gamma0_upper l /\
                        IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                                (ring_matrix_map
                                  (ring_of_int (integer_mod_ring q))
                                  u:int^2^2))
                              {v:int^2 | ring_vector (integer_mod_ring q) v /\
                                         v$2 = ring_0 (integer_mod_ring q)} =
                        {v:int^2 | ring_vector (integer_mod_ring q) v /\
                                   v$2 = ring_0 (integer_mod_ring q)} /\
                        IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                                (ring_matrix_map
                                  (ring_of_int (integer_mod_ring q)) u))
                              (IMAGE (ring_matrix_vector_mul
                                       (integer_mod_ring q)
                                       (ring_matrix_map
                                         (ring_of_int (integer_mod_ring q))
                                         (ring_mat2 (&0) (-- &1) (&1) (&0))))
                               {v:int^2 | ring_vector (integer_mod_ring q) v /\
                                          v$2 = ring_0 (integer_mod_ring q)}) =
                        L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[IMP_CONJ; MLSHAP_PROJLINE_ALT; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `w:int^2` THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(integer_mod_ring q) /\ 0 < q` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ; LT_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((w:int^2)$2 = ring_0 (integer_mod_ring q))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`q:num`; `\i. (w:int^2)$i`] MLSHAP_LINE1_SPAN))
    THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(w = (lambda i. ring_0(integer_mod_ring q)):int^2)` THEN
    UNDISCH_TAC `ring_vector (integer_mod_ring q) (w:int^2)` THEN
    ASM_SIMP_TAC[ring_vector; DIMINDEX_2; FORALL_1_2; CART_EQ; LAMBDA_BETA;
                 ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= (w:int^2)$1 /\ w$1 < &q /\ &0 <= w$2 /\ w$2 < &q /\ ~(w$2 = &0)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~((w:int^2)$2 = ring_0 (integer_mod_ring q))` THEN
    UNDISCH_TAC `ring_vector (integer_mod_ring q) (w:int^2)` THEN
    ASM_SIMP_TAC[ring_vector; DIMINDEX_2; FORALL_1_2;
                 INTEGER_MOD_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(&l:int,&q)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM num_coprime] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `(w:int^2)$2`] MLSHAP_MOD_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `y = ring_inv (integer_mod_ring q) ((w:int^2)$2)` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`&l:int`; `&q:int`; `y * (w:int^2)$1`] (INTEGER_RULE
   `!n q b:int. coprime(n,q) ==> ?j. (n * j == b) (mod q)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `m:int`) THEN
  SUBGOAL_THEN
   `(&l * m) rem &q = ring_mul (integer_mod_ring q) y ((w:int^2)$1) /\
    &1 rem &q = ring_mul (integer_mod_ring q) y (w$2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[INT_REM_EQ] THEN
    UNDISCH_TAC `(y * (w:int^2)$2 == &1) (mod &q)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  EXISTS_TAC `ring_mat2 (&1) (&l * m) (&0) (&1):int^2^2` THEN
  SUBGOAL_THEN
   `ring_mat2 (&1) (&l * m) (&0) (&1) IN
    group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_COHCARRIER_GAMMA_H_MAT2; MLSHAP_ONE_IN_SUBGROUP] THEN
    CONJ_TAC THENL [INT_ARITH_TAC; CONV_TAC INTEGER_RULE];
    REWRITE_TAC[IN_COHCARRIER_GAMMA0_UPPER_MAT2] THEN
    CONJ_TAC THENL [INT_ARITH_TAC; CONV_TAC INTEGER_RULE];
    MATCH_MP_TAC MLSHAP_LINE1_FIX THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPEC `q:num` MLSHAP_SL2_ACTION) THEN REWRITE_TAC[group_action] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_mat2 (&1) (&l * m) (&0) (&1):int^2^2`;
    `ring_mat2 (&0) (-- &1) (&1) (&0):int^2^2`;
    `{v:int^2 | ring_vector (integer_mod_ring q) v /\
                v$2 = ring_0 (integer_mod_ring q)}`] o last o CONJUNCTS) THEN
  ASM_SIMP_TAC[MLSHAP_SWAP_IN_SL2; MLSHAP_LINE1_IN] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  REWRITE_TAC[INT_MUL_LZERO; INT_MUL_RZERO; INT_MUL_LID; INT_MUL_RID;
              INT_ADD_LID; INT_ADD_RID] THEN
  SIMP_TAC[MLSHAP_LINE1_IMAGE; MLSHAP_RED_MATRIX] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `IMAGE (\c. (lambda i. ring_mul (integer_mod_ring q) c
                 (ring_mul (integer_mod_ring q) y ((w:int^2)$i))):int^2)
          (ring_carrier (integer_mod_ring q))` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH] THEN
    ASM_SIMP_TAC[ring_matrix_map; ring_mat2; LAMBDA_BETA; DIMINDEX_2; ARITH;
                 INTEGER_MOD_RING_OF_INT];
    MATCH_MP_TAC MLSHAP_LINE_UNIT THEN ASM_REWRITE_TAC[]]);;

(* Gamma_H(N) INTER Gamma^0(l) is transitive on the ordered pairs of         *)
(* distinct lines modulo q, for q a prime not dividing N l.                  *)
let MLSHAP_GAMMA_UPPER_PAIRS_TRANSITIVE = prove
 (`!N (H:int->bool) q l.
        ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
        prime q /\ ~(q divides N) /\ ~(q divides l)
        ==> !p. p IN ml_line_pairs q
                ==> ?s. s IN cohcarrier_gamma_h N H /\
                        s IN cohcarrier_gamma0_upper l /\
                        (IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                                 (ring_matrix_map
                                   (ring_of_int (integer_mod_ring q))
                                   s:int^2^2))
                               (FST(ml_line_pairs_base q)),
                         IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                                 (ring_matrix_map
                                   (ring_of_int (integer_mod_ring q)) s))
                               (SND(ml_line_pairs_base q))) = p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; ml_line_pairs; ml_line_pairs_base;
              IN_ELIM_THM; FST; SND; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`xl:int^2->bool`; `yl:int^2->bool`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `H:int->bool`; `q:num`; `l:num`]
    MLSHAP_GAMMA_UPPER_TRANSITIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `xl:int^2->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))) THEN
  SUBGOAL_THEN
   `(t:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    group_inv (special_linear_group integer_ring) t IN
    group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    SIMP_TAC[GROUP_INV] THEN
    UNDISCH_TAC `(t:int^2^2) IN cohcarrier_gamma0_upper l` THEN
    SIMP_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`;
    `cuspidal_projline q`;
    `\(gg:int^2^2) (L:int^2->bool).
        IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                (ring_matrix_map (ring_of_int (integer_mod_ring q)) gg)) L`;
    `t:int^2^2`; `yl:int^2->bool`] GROUP_ACTION_RINV)) THEN
  ASM_REWRITE_TAC[MLSHAP_SL2_ACTION] THEN DISCH_THEN(LABEL_TAC "rinv") THEN
  MP_TAC(SPECL [`N:num`; `H:int->bool`; `q:num`; `l:num`]
    MLSHAP_GAMMA_UPPER_LINE2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
            (ring_matrix_map (ring_of_int (integer_mod_ring q))
              (group_inv (special_linear_group integer_ring) (t:int^2^2))))
          (yl:int^2->bool)`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MLSHAP_PROJLINE_ACT THEN
      ASM_SIMP_TAC[MLSHAP_RED_IN_GL];
      DISCH_THEN(fun th -> REMOVE_THEN "rinv" (MP_TAC o REWRITE_RULE[th])) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:int^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "u1")
      (LABEL_TAC "u2"))))) THEN
  SUBGOAL_THEN
   `(u:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(u:int^2^2) IN cohcarrier_gamma0_upper l` THEN
    SIMP_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM];
    ALL_TAC] THEN
  EXISTS_TAC `group_mul (special_linear_group integer_ring) (t:int^2^2) u` THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h N (H:int->bool))`;
    `cohcarrier_gamma_h N (H:int->bool) INTER cohcarrier_gamma0_upper l`;
    `t:int^2^2`; `u:int^2^2`] IN_SUBGROUP_MUL) THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF; IN_INTER;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(SPEC `q:num` MLSHAP_SL2_ACTION) THEN REWRITE_TAC[group_action] THEN
  DISCH_THEN(MP_TAC o SPECL [`t:int^2^2`; `u:int^2^2`] o last o CONJUNCTS)
  THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MLSHAP_LINE1_IN; MLSHAP_LINE2]);;

(* ------------------------------------------------------------------------- *)
(* The matrix diag(u,1), u a unit, fixes the first and the second line, so   *)
(* its action on the functions on the pairs does not change the value at the *)
(* base point.                                                               *)
(* ------------------------------------------------------------------------- *)

let MLSHAP_DIAG_LINES = prove
 (`!q u. prime q /\ ring_unit (integer_mod_ring q) u
         ==> IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                     (cuspidal_diag_elem q u))
                   {v:int^2 | ring_vector (integer_mod_ring q) v /\
                              v$2 = ring_0 (integer_mod_ring q)} =
             {v:int^2 | ring_vector (integer_mod_ring q) v /\
                        v$2 = ring_0 (integer_mod_ring q)} /\
             IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                     (cuspidal_diag_elem q u))
                   (IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                           (ring_matrix_map (ring_of_int (integer_mod_ring q))
                             (ring_mat2 (&0) (-- &1) (&1) (&0))))
                         {v:int^2 | ring_vector (integer_mod_ring q) v /\
                                    v$2 = ring_0 (integer_mod_ring q)}) =
             IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                     (ring_matrix_map (ring_of_int (integer_mod_ring q))
                       (ring_mat2 (&0) (-- &1) (&1) (&0))))
                   {v:int^2 | ring_vector (integer_mod_ring q) v /\
                              v$2 = ring_0 (integer_mod_ring q)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(integer_mod_ring q)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `u IN ring_carrier(integer_mod_ring q) /\
    ~(u = ring_0 (integer_mod_ring q))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (integer_mod_ring q) (cuspidal_diag_elem q u)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`q:num`; `u:int`] MLSHAP_DIAG_ELEM_IN_GL) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[MLSHAP_LINE1_IMAGE] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`q:num`; `\i. (cuspidal_diag_elem q u:int^2^2)$i$1`]
     MLSHAP_LINE1_SPAN)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[cuspidal_diag_elem; RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (integer_mod_ring q)
     (group_mul (general_linear_group (integer_mod_ring q))
       (cuspidal_diag_elem q u)
       (ring_matrix_map (ring_of_int (integer_mod_ring q))
         (ring_mat2 (&0) (-- &1) (&1) (&0))):int^2^2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_group (integer_mod_ring q):(int^2^2)group`;
      `cuspidal_diag_elem q u`;
      `ring_matrix_map (ring_of_int (integer_mod_ring q))
        (ring_mat2 (&0:int) (-- &1) (&1) (&0)):int^2^2`] GROUP_MUL) THEN
    ASM_SIMP_TAC[MLSHAP_DIAG_ELEM_IN_GL; MLSHAP_RED_IN_GL;
                 MLSHAP_SWAP_IN_SL2] THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`q:num`; `cuspidal_diag_elem q u`;
    `ring_matrix_map (ring_of_int (integer_mod_ring q))
       (ring_mat2 (&0:int) (-- &1) (&1) (&0)):int^2^2`;
    `{v:int^2 | ring_vector (integer_mod_ring q) v /\
                v$2 = ring_0 (integer_mod_ring q)}`]
   MLSHAP_PROJLINE_ACT_COMPOSE) THEN
  ASM_SIMP_TAC[MLSHAP_DIAG_ELEM_IN_GL; MLSHAP_RED_IN_GL; MLSHAP_SWAP_IN_SL2;
               MLSHAP_LINE1_IN] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  MATCH_MP_TAC MLSHAP_LINE1_IMAGE_EQ THEN
  ASM_REWRITE_TAC[MLSHAP_RED_MATRIX] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; cuspidal_diag_elem; RING_MATRIX_MAP_MAT2;
              RING_OF_INT_0; RING_OF_INT_1] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_OF_INT;
               RING_MAT2_COMPONENT; RING_MUL_RZERO; RING_MUL_LZERO;
               RING_MUL_LID; RING_ADD_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* The conjugation cohcarrier_conj_lower q, (a b; c d) |-> (a bq; c/q d), is *)
(* a group isomorphism from the level group of N q for the preimage of H     *)
(* onto Gamma_H(N) INTER Gamma^0(q); it commutes with cohcarrier_conj_upper  *)
(* l and respects the subgroups cut out by Gamma^0(l), l prime to q.         *)
(* ------------------------------------------------------------------------- *)

let MLSHAP_CONJ_LOWER_ISOMORPHISM = prove
 (`!N (H:int->bool) q.
        ~(N = 0) /\ ~(q = 0) /\ H subgroup_of unit_group(integer_mod_ring N)
        ==> group_isomorphism
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h (N * q) (cohcarrier_pre_h N q H)),
              subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper q))
             (cohcarrier_conj_lower q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_pre_h N q H subgroup_of unit_group(integer_mod_ring (N * q))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_PRE_H_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_gamma_h (N * q) (cohcarrier_pre_h N q H) subgroup_of
    special_linear_group integer_ring /\
    cohcarrier_gamma_h N H subgroup_of special_linear_group integer_ring /\
    (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper q) subgroup_of
    special_linear_group integer_ring`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP] THEN
    MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED_REV THEN
    EXISTS_TAC `cohcarrier_gamma_h N (H:int->bool)` THEN
    MATCH_MP_TAC COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:int^2^2. z IN cohcarrier_gamma_h (N * q) (cohcarrier_pre_h N q H)
                ==> z IN congruence_subgroup_0 q`
  ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_gamma_h; congruence_subgroup_0; IN_ELIM_THM;
                GSYM INT_OF_NUM_MUL] THEN
    GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_IOTA_DEG_RANGE_PRE_H_Q] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`N:num`; `N * q`; `H:int->bool`; `cohcarrier_pre_h N q H`;
                  `q:num`] COHCARRIER_IOTA_DEG_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[COHCARRIER_LEVEL_LE_PRE_H;
                 GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_IOTA_DEG_RANGE_PRE_H_Q; SUBSET_REFL];
    MAP_EVERY X_GEN_TAC [`x:int^2^2`; `y:int^2^2`] THEN STRIP_TAC THEN
    MATCH_MP_TAC COHCARRIER_IOTA_DEG_INJECTIVE THEN EXISTS_TAC `q:num` THEN
    ASM_SIMP_TAC[]]);;

let MLSHAP_CONJ_LOWER_UPPER = prove
 (`!q l (s:int^2^2).
        ~(q = 0) /\ ~(l = 0) /\ &q divides s$2$1 /\ &l divides s$1$2
        ==> cohcarrier_conj_lower q (cohcarrier_conj_upper l s) =
            cohcarrier_conj_upper l (cohcarrier_conj_lower q s)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; COHCARRIER_CONJ_LOWER_MAT2;
              COHCARRIER_CONJ_UPPER_MAT2; RING_MAT2_EQ] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b':int` SUBST1_TAC o
    REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(&l:int) divides b`)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c':int` SUBST1_TAC o
    REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(&q:int) divides c`)) THEN
  ASM_SIMP_TAC[GSYM INT_MUL_ASSOC; INT_DIV_MUL; INT_OF_NUM_EQ]);;

let MLSHAP_CONJ_LOWER_IMAGE_UPPER = prove
 (`!N (H:int->bool) q l.
        ~(q = 0) /\ coprime(l,q)
        ==> IMAGE (cohcarrier_conj_lower q)
              (cohcarrier_gamma_h (N * q) (cohcarrier_pre_h N q H) INTER
               cohcarrier_gamma0_upper l) =
            (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper q) INTER
            cohcarrier_gamma0_upper l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `q:num`; `H:int->bool`]
    COHCARRIER_IOTA_DEG_RANGE_PRE_H_Q) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!x:int^2^2. x IN cohcarrier_gamma_h (N * q) (cohcarrier_pre_h N q H)
        ==> (cohcarrier_conj_lower q x IN cohcarrier_gamma0_upper l <=>
             x IN cohcarrier_gamma0_upper l)`
  MP_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    cohcarrier_conj_lower q x IN
    group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `(x:int^2^2) IN
        cohcarrier_gamma_h (N * q) (cohcarrier_pre_h N q H)` THEN
      SIMP_TAC[cohcarrier_gamma_h; congruence_subgroup_0; IN_ELIM_THM];
      MP_TAC(ISPECL
       [`cohcarrier_conj_lower q`;
        `cohcarrier_gamma_h (N * q) (cohcarrier_pre_h N q H)`;
        `x:int^2^2`] FUN_IN_IMAGE) THEN
      ASM_SIMP_TAC[COHCARRIER_IOTA_DEG_RANGE_PRE_H_Q] THEN
      SIMP_TAC[IN_INTER; cohcarrier_gamma0_upper; IN_ELIM_THM]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM] THEN
  REWRITE_TAC[cohcarrier_conj_lower; RING_MAT2_COMPONENT] THEN
  SUBGOAL_THEN `coprime(&l:int,&q)` MP_TAC THENL
   [ASM_REWRITE_TAC[GSYM num_coprime]; CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* Composition with a group homomorphism w from the group of a subgroup s    *)
(* to the group of a subgroup s' is a module homomorphism from the           *)
(* homomorphisms s' -> k to the homomorphisms s -> k (the modules of         *)
(* MLSHAP_HOM_MODULE), and a module isomorphism when w is a group            *)
(* isomorphism.                                                              *)
(* ------------------------------------------------------------------------- *)

let MLSHAP_HOM_PRECOMPOSE = prove
 (`!(k:A ring) (G:K group) (G':L group) s s' (w:K->L).
        s subgroup_of G /\ s' subgroup_of G' /\
        group_homomorphism (subgroup_generated G s,subgroup_generated G' s') w
        ==> module_homomorphism k
             ((subgroup_generated
                (FST(product_module s' (\gg:L. ring_module k)))
                {f | f IN EXTENSIONAL s' /\
                     group_homomorphism (subgroup_generated G' s',
                                         FST(ring_module k)) f},
               SND(product_module s' (\gg:L. ring_module k))),
              (subgroup_generated
                (FST(product_module s (\gg:K. ring_module k)))
                {f | f IN EXTENSIONAL s /\
                     group_homomorphism (subgroup_generated G s,
                                         FST(ring_module k)) f},
               SND(product_module s (\gg:K. ring_module k))))
             (\f. RESTRICTION s (\x. f (w x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `s:K->bool`] MLSHAP_HOM_MODULE) THEN
  MP_TAC(ISPECL [`k:A ring`; `G':L group`; `s':L->bool`] MLSHAP_HOM_MODULE)
  THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `!x. x IN s ==> (w:K->L) x IN s'` ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (subgroup_generated G s,subgroup_generated G' s') (w:K->L)` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[module_homomorphism] THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GROUP_HOMOMORPHISM] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `f:L->A` THEN
      REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN STRIP_TAC THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
      EXISTS_TAC `(f:L->A) o (w:K->L)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `subgroup_generated G' (s':L->bool)` THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; RESTRICTION;
                     o_THM]];
      REWRITE_TAC[product_module; PRODUCT_GROUP; ring_module;
                  RING_ADDITIVE_GROUP] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `gg:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION]];
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[product_module; ring_module] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `gg:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION]]);;

let MLSHAP_HOM_PRECOMPOSE_ISOMORPHISM = prove
 (`!(k:A ring) (G:K group) (G':L group) s s' (w:K->L).
        s subgroup_of G /\ s' subgroup_of G' /\
        group_isomorphism (subgroup_generated G s,subgroup_generated G' s') w
        ==> module_isomorphism k
             ((subgroup_generated
                (FST(product_module s' (\gg:L. ring_module k)))
                {f | f IN EXTENSIONAL s' /\
                     group_homomorphism (subgroup_generated G' s',
                                         FST(ring_module k)) f},
               SND(product_module s' (\gg:L. ring_module k))),
              (subgroup_generated
                (FST(product_module s (\gg:K. ring_module k)))
                {f | f IN EXTENSIONAL s /\
                     group_homomorphism (subgroup_generated G s,
                                         FST(ring_module k)) f},
               SND(product_module s (\gg:K. ring_module k))))
             (\f. RESTRICTION s (\x. f (w x)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_isomorphism; group_isomorphisms] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `w':L->K` MP_TAC))) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN s ==> (w:K->L) x IN s') /\ (!y. y IN s' ==> (w':L->K) y IN s)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (subgroup_generated G' s',subgroup_generated G s) (w':L->K)` THEN
    UNDISCH_TAC
     `group_homomorphism
       (subgroup_generated G s,subgroup_generated G' s') (w:K->L)` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `G':L group`; `s:K->bool`;
                 `s':L->bool`; `w:K->L`] MLSHAP_HOM_PRECOMPOSE) THEN
  MP_TAC(ISPECL [`k:A ring`; `G':L group`; `G:K group`; `s':L->bool`;
                 `s:K->bool`; `w':L->K`] MLSHAP_HOM_PRECOMPOSE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[module_isomorphism] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    REWRITE_TAC[th2] THEN
    ASSUME_TAC(CONJUNCT1(REWRITE_RULE[module_homomorphism] th1)) THEN
    ASSUME_TAC(CONJUNCT1(REWRITE_RULE[module_homomorphism] th2)))) THEN
  REWRITE_TAC[group_isomorphism] THEN
  EXISTS_TAC `\h:K->A. RESTRICTION s' (\y. h ((w':L->K) y))` THEN
  ASM_REWRITE_TAC[group_isomorphisms] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `s:K->bool`] MLSHAP_HOM_MODULE) THEN
  MP_TAC(ISPECL [`k:A ring`; `G':L group`; `s':L->bool`] MLSHAP_HOM_MODULE)
  THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_EXTENSIONAL] THEN CONJ_TAC THENL
   [X_GEN_TAC `f:L->A` THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `y:L` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `h:K->A` THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `x:K` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The preimage of a preimage is the preimage, and cohcarrier_conj_upper l   *)
(* is a homomorphism on the part of Gamma_H(M) INTER Gamma^0(q) cut out by   *)
(* Gamma^0(l), l prime to q.                                                 *)
(* ------------------------------------------------------------------------- *)

let MLSHAP_CONJ_UPPER_HOMOMORPHISM = prove
 (`!M (H:int->bool) q l.
        ~(l = 0) /\ coprime(l,q) /\
        H subgroup_of unit_group(integer_mod_ring M)
        ==> group_homomorphism
             (subgroup_generated (special_linear_group integer_ring)
                ((cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper q)
                 INTER cohcarrier_gamma0_upper l),
              subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper q))
             (cohcarrier_conj_upper l)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COHCARRIER_GAMMA_H_SUBGROUP) THEN
  SUBGOAL_THEN
   `(cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper q) subgroup_of
    special_linear_group integer_ring /\
    ((cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper q) INTER
     cohcarrier_gamma0_upper l) subgroup_of
    special_linear_group integer_ring`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_INTER; COHCARRIER_GAMMA0_UPPER_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`]
    COHCARRIER_CONJ_UPPER_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `(cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper q) INTER
    cohcarrier_gamma0_upper l` o
   MATCH_MP GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED) THEN
  SUBGOAL_THEN
   `(cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper q) INTER
    cohcarrier_gamma0_upper l SUBSET
    cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l`
  (fun th -> SIMP_TAC[th; SUBGROUP_GENERATED_IDEMPOT]) THENL
   [SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER] THEN
  X_GEN_TAC `s:int^2^2` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `l:num`; `s:int^2^2`]
    COHCARRIER_CONJ_UPPER_IN_GAMMA_H) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `cohcarrier_conj_upper l s IN
    group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `cohcarrier_conj_upper l s IN cohcarrier_gamma_h M H` THEN
    SIMP_TAC[cohcarrier_gamma_h; congruence_subgroup_0; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM] THEN
  REWRITE_TAC[cohcarrier_conj_upper; RING_MAT2_COMPONENT] THEN
  SUBGOAL_THEN `(&l:int) divides (s:int^2^2)$1$2 /\ &q divides s$1$2`
  MP_TAC THENL
   [UNDISCH_TAC `(s:int^2^2) IN cohcarrier_gamma0_upper q` THEN
    UNDISCH_TAC `(s:int^2^2) IN cohcarrier_gamma0_upper l` THEN
    SIMP_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_TAC `b:int` o REWRITE_RULE[int_divides]) MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN
  SUBGOAL_THEN `coprime(&q:int,&l)` MP_TAC THENL
   [REWRITE_TAC[GSYM num_coprime] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    ASM_REWRITE_TAC[];
    CONV_TAC INTEGER_RULE]);;

(* ========================================================================= *)
(* 6. The statement for the pairs of lines: a system of eigenvalues occurs   *)
(* in H^1(Gamma_H(N), k[pairs of lines modulo q]) iff it occurs in           *)
(* Hom(Gamma_H''(N q^2), k), H'' the preimage of H modulo N q^2.             *)
(* ========================================================================= *)

the_interface := ml_aut_shapiro_saved_interface;;
type_invention_error := ml_aut_shapiro_saved_tie;;
