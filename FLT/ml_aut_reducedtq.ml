(* ========================================================================= *)
(* The Hecke ring of the Taylor-Wiles module is reduced: the algebraic part. *)
(*                                                                           *)
(* Setting: the carrier H^1(Gamma_H(L), a) of the Hecke data (cohcarrier_h1  *)
(* with the operators T_l, U_q and the diamonds), its localization at the    *)
(* kernel of theta (cohcarrier_ml_at; cohcarrier_tw_ml at the Taylor-Wiles   *)
(* level) and the Hecke ring cohcarrier_tw_hecke_ring.                       *)
(*                                                                           *)
(* Main theorems.                                                            *)
(*  MLCAR_REDUCED_OF_EIGENSPAN: for any level L and subgroup H, the subring  *)
(*   of the operator algebra of cohcarrier_ml_at generated over r by the     *)
(*   operators of a set gs of generators is reduced (radical {0} = {0}), and *)
(*   pointwise a polynomial in gs that is nilpotent on an element kills it   *)
(*   (MLCAR_POINTWISE_OF_EIGENSPAN), provided that over some field fl that   *)
(*   contains r the operator of mlcar_epoly maps every class to a sum of     *)
(*   common eigenvectors (mlcar_eigenspan).                                  *)
(*  MLCAR_REDUCED_TQ_OF_EIGENSPAN: the same for cohcarrier_tw_ml and         *)
(*   cohcarrier_tw_hecke_ring under the hypotheses on theta (theta(T_l0) <>  *)
(*   l0 + 1 for a prime l0 == 1 mod the level, theta(U_q)^2 <> q for the U_q *)
(*   in gs, theta = 1 on the diamonds).                                      *)
(*  MLCAR_DQ_EXISTS: for a prime q that divides L exactly once there is a    *)
(*   unit dq q modulo L with dq q == q mod L DIV q. (The two statements for  *)
(*   every integral domain r of characteristic 0 are ML_REDUCED_TQ_OF_OPEN   *)
(*   of FLT/ml_aut_eigenspan_transport.ml.)                                  *)
(*                                                                           *)
(* Method. Over a field, an endomorphism that is nilpotent on a sum of its   *)
(* eigenvectors kills it after one application (MLCAR_EIGEN_SUM_NILPOTENT);  *)
(* a polynomial in a subfamily of commuting operators acts by a scalar on a  *)
(* common eigenvector (MLCAR_POLY_EIGEN); the coefficient map along r -> fl  *)
(* is injective, semilinear and commutes with the operators                  *)
(* (MLCAR_TRANSFER); the localization at theta is handled by                 *)
(* MLCAR_LOCALIZED_PULLBACK, MLCAR_LOCALIZED_PUSH, MLCAR_LOCAL_STEP          *)
(* (mlcar_epoly lies outside the kernel of theta: MLCAR_EPOLY_THETA); the    *)
(* ring form is MLCAR_RING_FORM with MLCAR_RADICAL_SUBRING.                  *)
(*                                                                           *)
(* New constants: mlcar_sums, mlcar_gens, mlcar_eigen, mlcar_epoly,          *)
(* mlcar_eigenspan.                                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 36 theorems of this file are kept.  *)

let ml_aut_reducedtq_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/heckedatamlequiv.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_lift.ml";;
type_invention_error := true;;

let ml_aut_reducedtq_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* Sums of lists in a group; an endomorphism of a module over a field        *)
(* that is nilpotent on a sum of its eigenvectors kills it.                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The sum of a list is ITLIST (group_mul G) l (group_id G).                 *)
(* ------------------------------------------------------------------------- *)

let MLCAR_LIST_SUM_IN = prove
 (`!(G:A group) l.
        ALL (\w. w IN group_carrier G) l
        ==> ITLIST (group_mul G) l (group_id G) IN group_carrier G`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; ITLIST; GROUP_ID] THEN
  STRIP_TAC THEN MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[]);;

let MLCAR_LIST_SUM_HOM = prove
 (`!(G:A group) (G':B group) (f:A->B) l.
        group_homomorphism (G,G') f /\ ALL (\w. w IN group_carrier G) l
        ==> f (ITLIST (group_mul G) l (group_id G)) =
            ITLIST (group_mul G') (MAP f l) (group_id G')`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; ITLIST; MAP] THENL
   [MESON_TAC[GROUP_HOMOMORPHISM_OF_ID]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ITLIST (group_mul G) t (group_id G) IN group_carrier (G:A group)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLCAR_LIST_SUM_IN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th]));;

let MLCAR_LIST_SUM_APPEND = prove
 (`!(G:A group) l1 l2.
        ALL (\w. w IN group_carrier G) l1 /\
        ALL (\w. w IN group_carrier G) l2
        ==> ITLIST (group_mul G) (APPEND l1 l2) (group_id G) =
            group_mul G (ITLIST (group_mul G) l1 (group_id G))
                        (ITLIST (group_mul G) l2 (group_id G))`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; ITLIST; APPEND] THEN
  REPEAT STRIP_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_LID THEN
    MATCH_MP_TAC MLCAR_LIST_SUM_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l2:A list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
  ASM_SIMP_TAC[MLCAR_LIST_SUM_IN]);;

(* ------------------------------------------------------------------------- *)
(* Iterates of a module endomorphism.                                        *)
(* ------------------------------------------------------------------------- *)

let MLCAR_ITER_EIGEN = prove
 (`!(r:R ring) (G:B group) (e:R->B->B) (af:B->B) c y n.
        module r (G,e) /\ module_homomorphism r ((G,e),(G,e)) af /\
        c IN ring_carrier r /\ y IN group_carrier G /\ af y = e c y
        ==> ITER n af y = e (ring_pow r c n) y`,
  REPLICATE_TAC 6 GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ITER; ring_pow] THEN STRIP_TAC THENL
   [CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_1_SMUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_HOMOMORPHISM_SMUL th;
                                      RING_POW]) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th);
                                      RING_POW]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
  ASM_SIMP_TAC[RING_POW]);;

let MLCAR_ITER_COMM = prove
 (`!(s:B->bool) (f:B->B) (h:B->B).
        (!x. x IN s ==> f x IN s) /\ (!x. x IN s ==> f (h x) = h (f x))
        ==> !n x. x IN s
                  ==> ITER n f x IN s /\ ITER n f (h x) = h (ITER n f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[ITER]);;

let MLCAR_FIELD_SMUL_EQ_ID = prove
 (`!(fl:R ring) (G:B group) (e:R->B->B) c y.
        field fl /\ module fl (G,e) /\ c IN ring_carrier fl /\
        ~(c = ring_0 fl) /\ y IN group_carrier G /\ e c y = group_id G
        ==> y = group_id G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(e:R->B->B) (ring_mul fl (ring_inv fl c) c) y = group_id G`
  MP_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th; RING_INV]) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_ID th; RING_INV]);
    ASM_SIMP_TAC[FIELD_MUL_LINV] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL th])]);;

let MLCAR_RING_MUL_SWAP = prove
 (`!r (a:A) b p.
        a IN ring_carrier r /\ b IN ring_carrier r /\ p IN ring_carrier r
        ==> ring_mul r (ring_mul r b p) a = ring_mul r (ring_mul r b a) p`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM RING_MUL_ASSOC] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]);;

let MLCAR_RING_MUL_REV = prove
 (`!r (a:A) b c.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_mul r (ring_mul r a b) c = ring_mul r c (ring_mul r b a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul r (a:A) b = ring_mul r b a` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Tools of this file: the conjuncts of a hypothesis as labelled             *)
(* assumptions (the last label takes what is left), and ALL P l ==> ALL Q l  *)
(* from an assumption ALL P l.                                               *)
(* ------------------------------------------------------------------------- *)

let mlcar_label_hyps =
  let rec lab labels th =
    match labels with
      [] -> ALL_TAC
    | [l] -> LABEL_TAC l th
    | l::rest -> LABEL_TAC l (CONJUNCT1 th) THEN lab rest (CONJUNCT2 th) in
  lab;;

let mlcar_all_imp_from th =
  MATCH_MP_TAC(MATCH_MP
   (ONCE_REWRITE_RULE[TAUT `a /\ b ==> c <=> b ==> a ==> c`] ALL_IMP) th);;

let mlcar_all_imp_tac = FIRST_ASSUM mlcar_all_imp_from;;

(* ------------------------------------------------------------------------- *)
(* mlcar_sums G s x: x is the sum of a list of elements of s.                *)
(* ------------------------------------------------------------------------- *)

let mlcar_sums = new_definition
 `mlcar_sums (G:A group) (s:A->bool) x <=>
        ?l. ALL (\u. u IN s) l /\
            x = ITLIST (group_mul G) l (group_id G)`;;

let MLCAR_SUMS_ID = prove
 (`!(G:A group) s. mlcar_sums G s (group_id G)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mlcar_sums] THEN
  EXISTS_TAC `[]:A list` THEN REWRITE_TAC[ALL; ITLIST]);;

let MLCAR_SUMS_SING = prove
 (`!(G:A group) s u.
        u IN s /\ u IN group_carrier G ==> mlcar_sums G s u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mlcar_sums] THEN
  EXISTS_TAC `[u:A]` THEN ASM_SIMP_TAC[ALL; ITLIST; GROUP_MUL_RID]);;

let MLCAR_SUMS_MUL = prove
 (`!(G:A group) s x y.
        s SUBSET group_carrier G /\ mlcar_sums G s x /\ mlcar_sums G s y
        ==> mlcar_sums G s (group_mul G x y)`,
  REWRITE_TAC[mlcar_sums; SUBSET] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `l1:A list` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `l2:A list` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `APPEND (l1:A list) l2` THEN ASM_REWRITE_TAC[ALL_APPEND] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MLCAR_LIST_SUM_APPEND THEN
  CONJ_TAC THEN mlcar_all_imp_tac THEN ASM_SIMP_TAC[]);;

let MLCAR_SUMS_IMAGE = prove
 (`!(G:A group) (G':B group) (f:A->B) s s' x.
        mlcar_sums G s x /\ group_homomorphism (G,G') f /\
        s SUBSET group_carrier G /\ (!u. u IN s ==> f u IN s')
        ==> mlcar_sums G' s' (f x)`,
  REWRITE_TAC[mlcar_sums; SUBSET] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `l:A list` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `MAP (f:A->B) l` THEN ASM_REWRITE_TAC[ALL_MAP; o_DEF] THEN
  CONJ_TAC THENL
   [mlcar_all_imp_tac THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC MLCAR_LIST_SUM_HOM THEN ASM_REWRITE_TAC[] THEN
    mlcar_all_imp_tac THEN ASM_SIMP_TAC[]]);;

let MLCAR_SUMS_MONO = prove
 (`!(G:A group) s s' x.
        s SUBSET s' /\ mlcar_sums G s x ==> mlcar_sums G s' x`,
  REWRITE_TAC[mlcar_sums; SUBSET] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `l:A list` THEN ASM_REWRITE_TAC[] THEN
  mlcar_all_imp_tac THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The nilpotency lemma. Over a field, an endomorphism af of a module that   *)
(* kills some iterate of a sum of its eigenvectors kills the sum after one   *)
(* application. Induction on the number of eigenvectors: for the first one,  *)
(* u with af u = c u, either c = 0 and u drops out after one application,    *)
(* or the endomorphism af - c kills u, maps the other eigenvectors to        *)
(* eigenvectors and commutes with af; the induction hypothesis then gives    *)
(* af y = c y for y = af (the sum), and c^n y = 0 forces y = 0.              *)
(* ------------------------------------------------------------------------- *)

let MLCAR_EIGEN_SUM_NILPOTENT = prove
 (`!(fl:R ring) (G:B group) (e:R->B->B) (af:B->B).
        field fl /\ module fl (G,e) /\
        module_homomorphism fl ((G,e),(G,e)) af
        ==> !m l n.
              LENGTH l = m /\
              ALL (\u. u IN group_carrier G /\
                       ?c. c IN ring_carrier fl /\ af u = e c u) l /\
              ITER n af (ITLIST (group_mul G) l (group_id G)) = group_id G
              ==> af (ITLIST (group_mul G) l (group_id G)) = group_id G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps ["fl"; "mod"; "hom"]) THEN
  USE_THEN "hom" (LABEL_TAC "gh" o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  USE_THEN "gh" (LABEL_TAC "afid" o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
  USE_THEN "mod" (LABEL_TAC "smin" o MATCH_MP MODULE_SMUL) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G ==> (af:B->B) x IN group_carrier G`
  (LABEL_TAC "afin") THENL
   [USE_THEN "gh" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH_EQ_NIL] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[ITLIST];
    POP_ASSUM(LABEL_TAC "ih")] THEN
  REWRITE_TAC[LENGTH_EQ_CONS; IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l:B list`; `n:num`; `u:B`; `t:B list`] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(LABEL_TAC "len") THEN
  REWRITE_TAC[ALL; ITLIST] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "u")
     (X_CHOOSE_THEN `c:R`
       (CONJUNCTS_THEN2 (LABEL_TAC "c") (LABEL_TAC "uc"))))
   (LABEL_TAC "tl")) THEN
  DISCH_THEN(LABEL_TAC "it") THEN
  SUBGOAL_THEN `ALL (\w. w IN group_carrier G) (t:B list)`
  (LABEL_TAC "tin") THENL
   [mlcar_all_imp_tac THEN SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `z = ITLIST (group_mul (G:B group)) t (group_id G)` THEN
  SUBGOAL_THEN `(z:B) IN group_carrier G` (LABEL_TAC "z") THENL
   [EXPAND_TAC "z" THEN MATCH_MP_TAC MLCAR_LIST_SUM_IN THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(af:B->B) (group_mul G u z) IN group_carrier G`
  (LABEL_TAC "y") THENL
   [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `ITER n (af:B->B) (af (group_mul G u z)) = group_id G`
  (LABEL_TAC "it1") THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 ITER_ALT)] THEN ASM_REWRITE_TAC[ITER];
    ALL_TAC] THEN
  ASM_CASES_TAC `c:R = ring_0 fl` THENL
   [SUBGOAL_THEN `(af:B->B) (group_mul G u z) = af z`
     (fun th -> REWRITE_TAC[th] THEN
                USE_THEN "it1" (MP_TAC o REWRITE_RULE[th])) THENL
     [USE_THEN "gh" (fun th ->
        ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th]) THEN
      USE_THEN "mod" (fun th ->
        ASM_SIMP_TAC[MATCH_MP MODULE_0_SMUL th; GROUP_MUL_LID]);
      ALL_TAC] THEN
    REWRITE_TAC[GSYM(CONJUNCT2 ITER_ALT)] THEN DISCH_TAC THEN
    USE_THEN "ih" (MP_TAC o SPECL [`t:B list`; `SUC n`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`fl:R ring`; `G:B group`; `e:R->B->B`; `G:B group`; `e:R->B->B`;
    `af:B->B`; `(e:R->B->B) c`] MODULE_HOMOMORPHISM_GROUP_DIV) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `gd = \v:B. group_div G ((af:B->B) v) ((e:R->B->B) c v)` THEN
  DISCH_THEN(LABEL_TAC "gdh") THEN
  USE_THEN "gdh" (LABEL_TAC "gdg" o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  USE_THEN "gdg" (LABEL_TAC "gdid" o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G ==> (gd:B->B) x IN group_carrier G`
  (LABEL_TAC "gdin") THENL
   [USE_THEN "gdg" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G ==> (af:B->B) (gd x) = gd (af x)`
  (LABEL_TAC "comm") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN EXPAND_TAC "gd" THEN
    REWRITE_TAC[] THEN
    USE_THEN "gh" (fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th]) THEN
    USE_THEN "hom" (fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_HOMOMORPHISM_SMUL th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(gd:B->B) u = group_id G` (LABEL_TAC "gdu") THENL
   [EXPAND_TAC "gd" THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_DIV_REFL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(gd:B->B) (group_mul G u z) = gd z` (LABEL_TAC "gds") THENL
   [USE_THEN "gdg" (fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th; GROUP_MUL_LID]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ITLIST (group_mul G) (MAP (gd:B->B) t) (group_id G) = gd (z:B)`
  (LABEL_TAC "gdsum") THENL
   [MP_TAC(ISPECL [`G:B group`; `G:B group`; `gd:B->B`; `t:B list`]
      MLCAR_LIST_SUM_HOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (\u. u IN group_carrier G /\
             ?c. c IN ring_carrier fl /\ (af:B->B) u = (e:R->B->B) c u)
        (MAP (gd:B->B) t)`
  (LABEL_TAC "gdall") THENL
   [REWRITE_TAC[ALL_MAP; o_DEF] THEN USE_THEN "tl" mlcar_all_imp_from THEN
    REWRITE_TAC[] THEN X_GEN_TAC `v:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `c1:R` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[] THEN EXISTS_TAC `c1:R` THEN ASM_SIMP_TAC[] THEN
    USE_THEN "gdh" (fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_HOMOMORPHISM_SMUL th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `ITER (SUC n) (af:B->B) (group_mul G u z) = group_id G`
  (LABEL_TAC "its") THENL
   [REWRITE_TAC[ITER] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`group_carrier (G:B group)`; `af:B->B`; `gd:B->B`]
    MLCAR_ITER_COMM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`SUC n`; `group_mul G (u:B) z`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[GROUP_ID] THEN DISCH_THEN(LABEL_TAC "it2") THEN
  USE_THEN "ih" (MP_TAC o SPECL [`MAP (gd:B->B) t`; `SUC n`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH_MAP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "agz") THEN
  USE_THEN "comm" (MP_TAC o SPEC `group_mul G (u:B) z`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
  EXPAND_TAC "gd" THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GROUP_DIV_EQ_ID] THEN DISCH_THEN(LABEL_TAC "yc") THEN
  MATCH_MP_TAC MLCAR_FIELD_SMUL_EQ_ID THEN
  MAP_EVERY EXISTS_TAC [`fl:R ring`; `e:R->B->B`; `ring_pow fl (c:R) n`] THEN
  ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  MP_TAC(ISPECL
   [`fl:R ring`; `G:B group`; `e:R->B->B`; `af:B->B`; `c:R`;
    `(af:B->B) (group_mul G u z)`; `n:num`] MLCAR_ITER_EIGEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

let MLCAR_EIGEN_SUMS_NILPOTENT = prove
 (`!(fl:R ring) (G:B group) (e:R->B->B) (af:B->B) x n.
        field fl /\ module fl (G,e) /\
        module_homomorphism fl ((G,e),(G,e)) af /\
        mlcar_sums G
          {u | u IN group_carrier G /\
               ?c. c IN ring_carrier fl /\ af u = e c u} x /\
        ITER n af x = group_id G
        ==> af x = group_id G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mlcar_sums; IN_ELIM_THM] THEN
  DISCH_THEN(mlcar_label_hyps ["fl"; "mod"; "hom"; "sum"; "it"]) THEN
  USE_THEN "sum" (X_CHOOSE_THEN `l:B list`
    (CONJUNCTS_THEN2 (LABEL_TAC "all") (LABEL_TAC "xl"))) THEN
  MP_TAC(ISPECL [`fl:R ring`; `G:B group`; `e:R->B->B`; `af:B->B`]
    MLCAR_EIGEN_SUM_NILPOTENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`LENGTH (l:B list)`; `l:B list`; `n:num`]) THEN
  USE_THEN "it" MP_TAC THEN USE_THEN "xl" SUBST1_TAC THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* HECKE DATA OVER A FIELD. A polynomial in a subfamily s' of the operators  *)
(* acts by a scalar on a common eigenvector of the subfamily; so on a sum of *)
(* such eigenvectors it is nilpotent only if it is zero, also after a        *)
(* multiplier c from the whole polynomial ring (MLCAR_FIELD_STEP).           *)
(* ========================================================================= *)

let MLCAR_POLY_RING_OPS = prove
 (`(!(r:A ring) (s:J->bool). ring_0(poly_ring r s) = poly_0 r) /\
   (!(r:A ring) (s:J->bool). ring_1(poly_ring r s) = poly_1 r) /\
   (!(r:A ring) (s:J->bool). ring_neg(poly_ring r s) = poly_neg r) /\
   (!(r:A ring) (s:J->bool). ring_add(poly_ring r s) = poly_add r) /\
   (!(r:A ring) (s:J->bool). ring_sub(poly_ring r s) = poly_sub r) /\
   (!(r:A ring) (s:J->bool). ring_mul(poly_ring r s) = poly_mul r) /\
   (!(r:A ring) (s:J->bool). ring_pow(poly_ring r s) = poly_pow r)`,
  REWRITE_TAC[POLY_RING_CLAUSES]);;

let MLCAR_POLY_EIGEN = prove
 (`!(r:A ring) (gp:B group) (e:A->B->B) (s:J->bool) (s':J->bool) op x.
        module r (gp,e) /\
        (!i. i IN s ==> module_homomorphism r ((gp,e),(gp,e)) (op i)) /\
        (!i j y. i IN s /\ j IN s /\ y IN group_carrier gp
                 ==> op i (op j y) = op j (op i y)) /\
        s' SUBSET s /\ x IN group_carrier gp /\
        (!i. i IN s' ==> ?c. c IN ring_carrier r /\ op i x = e c x)
        ==> !p. p IN ring_carrier(poly_ring r s')
                ==> ?c. c IN ring_carrier r /\
                        cohcarrier_heckedata_op_alg_hom r (gp,e) s op p x =
                        e c x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps ["mod"; "oph"; "opc"; "sub"; "x"; "eig"]) THEN
  MP_TAC(ISPECL [`r:A ring`; `gp:B group`; `e:A->B->B`; `s:J->bool`;
                 `op:J->B->B`]
    COHCARRIER_HECKEDATA_OP_ALG_HOM_MODULE_HOMOMORPHISM_VAR_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(mlcar_label_hyps ["hv1"; "hv2"; "hv3"; "hv4"]) THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring r (s':J->bool))
        ==> p IN ring_carrier(poly_ring (r:A ring) s)`
  (LABEL_TAC "mono") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC POLY_RING_MONO THEN
    EXISTS_TAC `s':J->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN
  REWRITE_TAC[MLCAR_POLY_RING_OPS] THEN
  USE_THEN "hv2" (MP_TAC o REWRITE_RULE[MLCAR_POLY_RING_OPS]) THEN
  DISCH_THEN(LABEL_TAC "hv2p") THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN EXISTS_TAC `c:A` THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    USE_THEN "eig" (MP_TAC o SPEC `i:J`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "hv3" (MP_TAC o SPECL [`i:J`; `x:B`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "sub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]);
        ALL_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`p:(J->num)->A`; `q:(J->num)->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `c1:A` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `c2:A` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `ring_add r (c1:A) c2` THEN
    USE_THEN "hv2p" (MP_TAC o SPECL
     [`p:(J->num)->A`; `q:(J->num)->A`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_ADD] THEN CONV_TAC SYM_CONV THEN
    USE_THEN "mod" (MATCH_MP_TAC o MATCH_MP MODULE_ADD_SMUL) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`p:(J->num)->A`; `q:(J->num)->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `c1:A` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `c2:A` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `ring_mul r (c2:A) c1` THEN
    USE_THEN "hv2p" (MP_TAC o SPECL
     [`p:(J->num)->A`; `q:(J->num)->A`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    USE_THEN "hv1" (MP_TAC o SPEC `p:(J->num)->A`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`c2:A`; `x:B`] o
      MATCH_MP MODULE_HOMOMORPHISM_SMUL o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    USE_THEN "mod" (MATCH_MP_TAC o MATCH_MP MODULE_MUL_SMUL) THEN
    ASM_REWRITE_TAC[]]);;

let MLCAR_FIELD_STEP = prove
 (`!(fl:A ring) (gp:B group) (e:A->B->B) (s:J->bool) (s':J->bool) op
    ep p c n x.
        field fl /\ module fl (gp,e) /\
        (!i. i IN s ==> module_homomorphism fl ((gp,e),(gp,e)) (op i)) /\
        (!i j y. i IN s /\ j IN s /\ y IN group_carrier gp
                 ==> op i (op j y) = op j (op i y)) /\
        s' SUBSET s /\
        ep IN ring_carrier(poly_ring fl s) /\
        p IN ring_carrier(poly_ring fl s') /\
        c IN ring_carrier(poly_ring fl s) /\
        x IN group_carrier gp /\
        mlcar_sums gp
          {u | u IN group_carrier gp /\
               !i. i IN s' ==> ?a. a IN ring_carrier fl /\ op i u = e a u}
          (cohcarrier_heckedata_op_alg_hom fl (gp,e) s op ep x) /\
        cohcarrier_heckedata_op_alg_hom fl (gp,e) s op
          (ring_mul (poly_ring fl s) c (ring_pow (poly_ring fl s) p n)) x =
        group_id gp
        ==> cohcarrier_heckedata_op_alg_hom fl (gp,e) s op
              (ring_mul (poly_ring fl s) (ring_mul (poly_ring fl s) c p) ep)
              x =
            group_id gp`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps
   ["fl"; "mod"; "oph"; "opc"; "sub"; "ep"; "p"; "c"; "x"; "sums";
    "nil"]) THEN
  MP_TAC(ISPECL [`fl:A ring`; `gp:B group`; `e:A->B->B`; `s:J->bool`;
                 `op:J->B->B`] MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[cohcarrier_heckedata_module] THEN
  DISCH_THEN(LABEL_TAC "pm") THEN
  MP_TAC(ISPECL [`fl:A ring`; `gp:B group`; `e:A->B->B`; `s:J->bool`;
                 `op:J->B->B`]
    COHCARRIER_HECKEDATA_OP_ALG_HOM_MODULE_HOMOMORPHISM_VAR_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "hv1" o CONJUNCT1) THEN
  SUBGOAL_THEN `(p:(J->num)->A) IN ring_carrier(poly_ring fl s)`
  (LABEL_TAC "p1") THENL
   [MATCH_MP_TAC POLY_RING_MONO THEN EXISTS_TAC `s':J->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`fl:A ring`; `gp:B group`; `e:A->B->B`; `s:J->bool`;
                 `op:J->B->B`; `p:(J->num)->A`]
    COHCARRIER_HECKEDATA_OP_ALG_HOM_RING_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "pow") THEN
  ABBREV_TAC
   `h = cohcarrier_heckedata_op_alg_hom (fl:A ring) (gp:B group,e:A->B->B)
          (s:J->bool) op` THEN
  ABBREV_TAC `pl = poly_ring (fl:A ring) (s:J->bool)` THEN
  USE_THEN "hv1" (MP_TAC o SPEC `c:(J->num)->A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "hc" o CONJUNCT1) THEN
  USE_THEN "hv1" (MP_TAC o SPEC `p:(J->num)->A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "hp" o CONJUNCT1) THEN
  USE_THEN "pm" (LABEL_TAC "hin" o MATCH_MP MODULE_SMUL) THEN
  SUBGOAL_THEN
   `ring_pow pl (p:(J->num)->A) n IN ring_carrier pl /\
    ring_mul pl c p IN ring_carrier pl /\
    ring_mul pl c (ring_pow pl p n) IN ring_carrier pl /\
    ring_mul pl (ring_pow pl p n) c IN ring_carrier pl /\
    (h:((J->num)->A)->B->B) ep x IN group_carrier gp /\
    h c (h ep x) IN group_carrier gp`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_MUL]; ALL_TAC] THEN
  USE_THEN "sums" (MP_TAC o ISPECL
   [`gp:B group`; `(h:((J->num)->A)->B->B) c`;
    `{u | u IN group_carrier (gp:B group) /\
          ?a. a IN ring_carrier (fl:A ring) /\
              (h:((J->num)->A)->B->B) p u = (e:A->B->B) a u}`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] MLCAR_SUMS_IMAGE)) THEN
  ANTS_TAC THENL
   [USE_THEN "hc" (ACCEPT_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM);
    ALL_TAC] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `u:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`fl:A ring`; `gp:B group`; `e:A->B->B`; `s:J->bool`; `s':J->bool`;
      `op:J->B->B`; `u:B`] MLCAR_POLY_EIGEN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `p:(J->num)->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(h:((J->num)->A)->B->B) c u IN group_carrier gp`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "pm" (MP_TAC o SPECL
     [`p:(J->num)->A`; `c:(J->num)->A`; `u:B`] o
     MATCH_MP MODULE_MUL_SMUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN `ring_mul pl (p:(J->num)->A) c = ring_mul pl c p`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "pm" (MP_TAC o SPECL
     [`c:(J->num)->A`; `p:(J->num)->A`; `u:B`] o
     MATCH_MP MODULE_MUL_SMUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "hc" (MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "csum") THEN
  SUBGOAL_THEN
   `ITER n ((h:((J->num)->A)->B->B) p) (h c (h ep x)) = group_id gp`
  (LABEL_TAC "it") THENL
   [USE_THEN "pow" (MP_TAC o SPECL
     [`n:num`; `(h:((J->num)->A)->B->B) c (h ep x)`]) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "pm" (MP_TAC o SPECL
     [`ring_pow pl (p:(J->num)->A) n`; `c:(J->num)->A`;
      `(h:((J->num)->A)->B->B) ep x`] o MATCH_MP MODULE_MUL_SMUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "pm" (MP_TAC o SPECL
     [`ring_mul pl (ring_pow pl (p:(J->num)->A) n) c`; `ep:(J->num)->A`;
      `x:B`] o MATCH_MP MODULE_MUL_SMUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN
     `ring_mul pl (ring_mul pl (ring_pow pl (p:(J->num)->A) n) c) ep =
      ring_mul pl ep (ring_mul pl c (ring_pow pl p n))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MLCAR_RING_MUL_REV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "pm" (MP_TAC o SPECL
     [`ep:(J->num)->A`; `ring_mul pl (c:(J->num)->A) (ring_pow pl p n)`;
      `x:B`] o MATCH_MP MODULE_MUL_SMUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "pm" (MATCH_MP_TAC o MATCH_MP MODULE_SMUL_ID) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`fl:A ring`; `gp:B group`; `e:A->B->B`; `(h:((J->num)->A)->B->B) p`;
    `(h:((J->num)->A)->B->B) c (h ep x)`; `n:num`]
   MLCAR_EIGEN_SUMS_NILPOTENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "pm" (MP_TAC o SPECL
   [`ring_mul pl (c:(J->num)->A) p`; `ep:(J->num)->A`; `x:B`] o
   MATCH_MP MODULE_MUL_SMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `ring_mul pl (c:(J->num)->A) p = ring_mul pl p c`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "pm" (MP_TAC o SPECL
   [`p:(J->num)->A`; `c:(J->num)->A`; `(h:((J->num)->A)->B->B) ep x`] o
   MATCH_MP MODULE_MUL_SMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* LOCALIZED MODULES. For a localization f : (gp,h) -> (gm,t) at sm: an      *)
(* element y of gm killed by p comes, after a multiplier, from an x killed   *)
(* by c p for some c in sm (PULLBACK); and p kills y as soon as b p kills    *)
(* such an x for some b in sm (PUSH).                                        *)
(* ========================================================================= *)

let MLCAR_LOCALIZED_PULLBACK = prove
 (`!(pr:A ring) sm (gp:B group) (h:A->B->B) (gm:C group) (t:A->C->C) f
    p y.
        is_localized_module pr sm (gp,h) (gm,t) f /\
        ring_multsys pr sm /\ module pr (gp,h) /\ module pr (gm,t) /\
        module_homomorphism pr ((gp,h),(gm,t)) f /\
        p IN ring_carrier pr /\ y IN group_carrier gm /\
        t p y = group_id gm
        ==> ?x a c. x IN group_carrier gp /\ a IN sm /\ c IN sm /\
                    t a y = f x /\
                    h (ring_mul pr c p) x = group_id gp`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_localized_module] THEN
  DISCH_THEN(mlcar_label_hyps
   ["loc"; "ms"; "mv"; "mm"; "hom"; "p"; "y"; "py"]) THEN
  USE_THEN "loc" (mlcar_label_hyps ["l1"; "l2"; "l3"; "l4"]) THEN
  USE_THEN "hom" (LABEL_TAC "fid" o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  USE_THEN "l3" (MP_TAC o SPEC `y:C`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `a:A`
    (mlcar_label_hyps ["x"; "a"; "ay"]))) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier pr` (LABEL_TAC "a1") THENL
   [MATCH_MP_TAC(CONJUNCT1 RING_MULTSYS) THEN
    EXISTS_TAC `sm:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:B->C) ((h:A->B->B) p x) = group_id gm`
  (LABEL_TAC "fpx") THENL
   [USE_THEN "hom" (MP_TAC o SPECL [`p:A`; `x:B`] o
      MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ay" (SUBST1_TAC o SYM) THEN
    USE_THEN "mm" (MP_TAC o SPECL [`p:A`; `a:A`; `y:C`] o
      MATCH_MP MODULE_MUL_SMUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN `ring_mul pr (p:A) a = ring_mul pr a p` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "mm" (MP_TAC o SPECL [`a:A`; `p:A`; `y:C`] o
      MATCH_MP MODULE_MUL_SMUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "mm" (MATCH_MP_TAC o MATCH_MP MODULE_SMUL_ID) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "l4" (MP_TAC o SPECL [`(h:A->B->B) p x`; `group_id gp:B`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_ID] THEN
    USE_THEN "mv" (MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (mlcar_label_hyps ["c"; "cx"])) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier pr` (LABEL_TAC "c1") THENL
   [MATCH_MP_TAC(CONJUNCT1 RING_MULTSYS) THEN
    EXISTS_TAC `sm:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`x:B`; `a:A`; `c:A`] THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "mv" (MP_TAC o SPECL [`c:A`; `p:A`; `x:B`] o
    MATCH_MP MODULE_MUL_SMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "mv" (MATCH_MP_TAC o MATCH_MP MODULE_SMUL_ID) THEN
  ASM_REWRITE_TAC[]);;

let MLCAR_LOCALIZED_PUSH = prove
 (`!(pr:A ring) sm (gp:B group) (h:A->B->B) (gm:C group) (t:A->C->C) f
    p y x a b.
        is_localized_module pr sm (gp,h) (gm,t) f /\
        ring_multsys pr sm /\ module pr (gp,h) /\ module pr (gm,t) /\
        module_homomorphism pr ((gp,h),(gm,t)) f /\
        p IN ring_carrier pr /\ y IN group_carrier gm /\
        x IN group_carrier gp /\ a IN sm /\ b IN sm /\ t a y = f x /\
        h (ring_mul pr b p) x = group_id gp
        ==> t p y = group_id gm`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_localized_module] THEN
  DISCH_THEN(mlcar_label_hyps
   ["loc"; "ms"; "mv"; "mm"; "hom"; "p"; "y"; "x"; "a"; "b"; "ay";
    "bx"]) THEN
  USE_THEN "loc" (mlcar_label_hyps ["l1"; "l2"; "l3"; "l4"]) THEN
  USE_THEN "hom" (LABEL_TAC "fid" o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier pr /\ (b:A) IN ring_carrier pr /\
    ring_mul pr b a IN sm`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(CONJUNCT1 RING_MULTSYS) THEN EXISTS_TAC `sm:A->bool`;
      MATCH_MP_TAC(CONJUNCT1 RING_MULTSYS) THEN EXISTS_TAC `sm:A->bool`;
      MATCH_MP_TAC(CONJUNCT2(CONJUNCT2 RING_MULTSYS))] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul pr (b:A) a IN ring_carrier pr /\
                ring_mul pr b p IN ring_carrier pr`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:A->C->C) p y IN group_carrier gm` ASSUME_TAC THENL
   [USE_THEN "mm" (MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A->C->C) (ring_mul pr b a) (t p y) = group_id gm`
  ASSUME_TAC THENL
   [USE_THEN "mm" (MP_TAC o SPECL [`ring_mul pr (b:A) a`; `p:A`; `y:C`] o
      MATCH_MP MODULE_MUL_SMUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN
     `ring_mul pr (ring_mul pr (b:A) a) p = ring_mul pr (ring_mul pr b p) a`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MLCAR_RING_MUL_SWAP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "mm" (MP_TAC o SPECL [`ring_mul pr (b:A) p`; `a:A`; `y:C`] o
      MATCH_MP MODULE_MUL_SMUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "hom" (MP_TAC o SPECL [`ring_mul pr (b:A) p`; `x:B`] o
      MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "l2" (MP_TAC o SPECL [`ring_mul pr (b:A) a`; `group_id gm:C`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`(t:A->C->C) p y`; `group_id gm:C`] o
    CONJUNCT2 o REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[GROUP_ID] THEN
  USE_THEN "mm" (MATCH_MP_TAC o MATCH_MP MODULE_SMUL_ID) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* FROM A RING TO A FIELD. Hecke data over r and over a field fl, joined by  *)
(* a ring homomorphism kappa and a kappa-semilinear injective map kp of the  *)
(* modules that commutes with the operators: if ep maps the module over fl   *)
(* into sums of common eigenvectors of the subfamily s', then over r         *)
(* "c p^n kills x" gives "c p ep kills x" for p in the subfamily.            *)
(* ========================================================================= *)

let MLCAR_TRANSFER = prove
 (`!(r:R ring) (fl:A ring) (kappa:R->A) (gp:B group) (e:R->B->B)
    (gp':C group) (e':A->C->C) (s:J->bool) (s':J->bool) op op' kp ep.
        ring_homomorphism (r,fl) kappa /\ field fl /\
        module r (gp,e) /\ module fl (gp',e') /\
        (!i. i IN s ==> module_homomorphism r ((gp,e),(gp,e)) (op i)) /\
        (!i j x. i IN s /\ j IN s /\ x IN group_carrier gp
                 ==> op i (op j x) = op j (op i x)) /\
        (!i. i IN s
             ==> module_homomorphism fl ((gp',e'),(gp',e')) (op' i)) /\
        (!i j y. i IN s /\ j IN s /\ y IN group_carrier gp'
                 ==> op' i (op' j y) = op' j (op' i y)) /\
        group_homomorphism (gp,gp') kp /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier gp
               ==> kp (e a x) = e' (kappa a) (kp x)) /\
        (!i x. i IN s /\ x IN group_carrier gp
               ==> kp (op i x) = op' i (kp x)) /\
        (!x. x IN group_carrier gp /\ kp x = group_id gp'
             ==> x = group_id gp) /\
        s' SUBSET s /\ ep IN ring_carrier(poly_ring r s) /\
        (!x. x IN group_carrier gp
             ==> mlcar_sums gp'
                  {u | u IN group_carrier gp' /\
                       !i. i IN s'
                           ==> ?a. a IN ring_carrier fl /\
                                   op' i u = e' a u}
                  (cohcarrier_heckedata_op_alg_hom fl (gp',e') s op'
                     (kappa o ep) (kp x)))
        ==> !p c n x.
              p IN ring_carrier(poly_ring r s') /\
              c IN ring_carrier(poly_ring r s) /\ x IN group_carrier gp /\
              cohcarrier_heckedata_op_alg_hom r (gp,e) s op
                (ring_mul (poly_ring r s) c
                   (ring_pow (poly_ring r s) p n)) x =
              group_id gp
              ==> cohcarrier_heckedata_op_alg_hom r (gp,e) s op
                    (ring_mul (poly_ring r s)
                       (ring_mul (poly_ring r s) c p) ep) x =
                  group_id gp`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps
   ["kh"; "fl"; "mr"; "mf"; "oph"; "opc"; "oph'"; "opc'"; "kg"; "ksm";
    "kop"; "kinj"; "sub"; "ep"; "es"]) THEN
  MAP_EVERY X_GEN_TAC
   [`p:(J->num)->R`; `c:(J->num)->R`; `n:num`; `x:B`] THEN
  DISCH_THEN(mlcar_label_hyps ["p"; "c"; "x"; "nil"]) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `fl:A ring`; `kappa:R->A`; `gp:B group`; `e:R->B->B`;
    `gp':C group`; `e':A->C->C`; `s:J->bool`; `op:J->B->B`; `op':J->C->C`;
    `kp:B->C`] COHCARRIER_HECKEDATA_OP_ALG_HOM_REDUCTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "red")] THEN
  MP_TAC(ISPECL [`r:R ring`; `fl:A ring`; `kappa:R->A`; `s:J->bool`]
    RING_HOMOMORPHISM_POLY_RINGS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "ph")] THEN
  MP_TAC(ISPECL [`r:R ring`; `fl:A ring`; `kappa:R->A`; `s':J->bool`]
    RING_HOMOMORPHISM_POLY_RINGS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "ph'")] THEN
  SUBGOAL_THEN
   `(!q. q IN ring_carrier(poly_ring (r:R ring) (s:J->bool))
         ==> (kappa:R->A) o q IN ring_carrier(poly_ring fl s)) /\
    (!q. q IN ring_carrier(poly_ring (r:R ring) (s':J->bool))
         ==> (kappa:R->A) o q IN ring_carrier(poly_ring fl s'))`
  (CONJUNCTS_THEN2 (LABEL_TAC "pin") (LABEL_TAC "pin'")) THENL
   [CONJ_TAC THENL
     [USE_THEN "ph" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_homomorphism]);
      USE_THEN "ph'" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_homomorphism])] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  USE_THEN "ph" (LABEL_TAC "phm" o BETA_RULE o
    MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  USE_THEN "ph" (LABEL_TAC "php" o BETA_RULE o
    MATCH_MP RING_HOMOMORPHISM_POW) THEN
  SUBGOAL_THEN `(p:(J->num)->R) IN ring_carrier(poly_ring r s)`
  (LABEL_TAC "p1") THENL
   [MATCH_MP_TAC POLY_RING_MONO THEN EXISTS_TAC `s':J->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(kp:B->C) x IN group_carrier gp'` (LABEL_TAC "kx") THENL
   [USE_THEN "kg" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(kappa:R->A) o
    ring_mul (poly_ring r (s:J->bool)) c (ring_pow (poly_ring r s) p n) =
    ring_mul (poly_ring fl s) (kappa o c)
             (ring_pow (poly_ring fl s) (kappa o p) n) /\
    (kappa:R->A) o
    ring_mul (poly_ring r (s:J->bool)) (ring_mul (poly_ring r s) c p) ep =
    ring_mul (poly_ring fl s)
             (ring_mul (poly_ring fl s) (kappa o c) (kappa o p))
             (kappa o ep)`
  (CONJUNCTS_THEN2 (LABEL_TAC "eq1") (LABEL_TAC "eq2")) THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_heckedata_op_alg_hom fl (gp':C group,e':A->C->C)
      (s:J->bool) op'
      (ring_mul (poly_ring fl s) ((kappa:R->A) o c)
                (ring_pow (poly_ring fl s) (kappa o p) n))
      ((kp:B->C) x) =
    group_id gp'`
  (LABEL_TAC "nil'") THENL
   [USE_THEN "red" (MP_TAC o SPECL
     [`ring_mul (poly_ring r (s:J->bool)) (c:(J->num)->R)
                (ring_pow (poly_ring r s) p n)`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
    USE_THEN "nil" SUBST1_TAC THEN USE_THEN "eq1" SUBST1_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "kg" (ACCEPT_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`fl:A ring`; `gp':C group`; `e':A->C->C`; `s:J->bool`; `s':J->bool`;
    `op':J->C->C`; `(kappa:R->A) o (ep:(J->num)->R)`;
    `(kappa:R->A) o (p:(J->num)->R)`; `(kappa:R->A) o (c:(J->num)->R)`;
    `n:num`; `(kp:B->C) x`] MLCAR_FIELD_STEP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(LABEL_TAC "fs")] THEN
  USE_THEN "red" (MP_TAC o SPECL
   [`ring_mul (poly_ring r (s:J->bool))
              (ring_mul (poly_ring r s) (c:(J->num)->R) p) ep`; `x:B`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  USE_THEN "eq2" SUBST1_TAC THEN USE_THEN "fs" SUBST1_TAC THEN
  DISCH_TAC THEN USE_THEN "kinj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:R ring`; `gp:B group`; `e:R->B->B`; `s:J->bool`;
                 `op:J->B->B`] MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[cohcarrier_heckedata_module] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
  ASM_SIMP_TAC[RING_MUL]);;

(* ========================================================================= *)
(* THE LOCALIZATION AT THETA. With the kill property of MLCAR_TRANSFER for a *)
(* polynomial ep outside the kernel of theta: on the localized module, a     *)
(* polynomial of the subfamily that is nilpotent on an element kills it.     *)
(* ========================================================================= *)

let MLCAR_LOCAL_STEP = prove
 (`!(r:A ring) (gp:B group) (e:A->B->B) (s:J->bool) (s':J->bool) op
    (k:K ring) (alg:A->K) th ep.
        module r (gp,e) /\
        (!i. i IN s ==> module_homomorphism r ((gp,e),(gp,e)) (op i)) /\
        (!i j x. i IN s /\ j IN s /\ x IN group_carrier gp
                 ==> op i (op j x) = op j (op i x)) /\
        field k /\ ring_homomorphism (r,k) alg /\
        (!i. i IN s ==> th i IN ring_carrier k) /\
        s' SUBSET s /\ ep IN ring_carrier(poly_ring r s) /\
        ~(poly_extend (r,k) alg th ep = ring_0 k) /\
        (!p c n x.
           p IN ring_carrier(poly_ring r s') /\
           c IN ring_carrier(poly_ring r s) /\ x IN group_carrier gp /\
           cohcarrier_heckedata_op_alg_hom r (gp,e) s op
             (ring_mul (poly_ring r s) c (ring_pow (poly_ring r s) p n)) x =
           group_id gp
           ==> cohcarrier_heckedata_op_alg_hom r (gp,e) s op
                 (ring_mul (poly_ring r s)
                    (ring_mul (poly_ring r s) c p) ep) x =
               group_id gp)
        ==> !p n y.
              p IN ring_carrier(poly_ring r s') /\
              y IN group_carrier
                    (FST(cohcarrier_heckedata_ml r (gp,e) s op k alg th)) /\
              SND(cohcarrier_heckedata_ml r (gp,e) s op k alg th)
                (ring_fractionate (poly_ring r s)
                   (ring_carrier(poly_ring r s) DIFF
                    cohcarrier_heckedata_mtheta r s k alg th)
                   (ring_pow (poly_ring r s) p n)) y =
              group_id(FST(cohcarrier_heckedata_ml r (gp,e) s op k alg th))
              ==> SND(cohcarrier_heckedata_ml r (gp,e) s op k alg th)
                    (ring_fractionate (poly_ring r s)
                       (ring_carrier(poly_ring r s) DIFF
                        cohcarrier_heckedata_mtheta r s k alg th) p) y =
                  group_id
                   (FST(cohcarrier_heckedata_ml r (gp,e) s op k alg th))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps
   ["mod"; "oph"; "opc"; "k"; "alg"; "thk"; "sub"; "ep"; "epth";
    "kill"]) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(mlcar_label_hyps ["p"; "y"; "pny"]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `gp:B group`; `e:A->B->B`; `s:J->bool`; `op:J->B->B`;
    `k:K ring`; `alg:A->K`; `th:J->K`] COHCARRIER_HECKEDATA_ML_BASICS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(mlcar_label_hyps ["ms"; "mv"; "mm"; "hom"; "loc"]) THEN
  SUBGOAL_THEN `(p:(J->num)->A) IN ring_carrier(poly_ring r s)`
  (LABEL_TAC "p1") THENL
   [MATCH_MP_TAC POLY_RING_MONO THEN EXISTS_TAC `s':J->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ep:(J->num)->A) IN
    ring_carrier(poly_ring r s) DIFF
    cohcarrier_heckedata_mtheta r (s:J->bool) (k:K ring) alg th`
  (LABEL_TAC "epsm") THENL
   [REWRITE_TAC[IN_DIFF; cohcarrier_heckedata_mtheta; ring_kernel;
                IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `pl = poly_ring (r:A ring) (s:J->bool)` THEN
  ABBREV_TAC
   `sm = ring_carrier pl DIFF
         cohcarrier_heckedata_mtheta (r:A ring) (s:J->bool) (k:K ring)
           alg th` THEN
  ABBREV_TAC
   `h = cohcarrier_heckedata_op_alg_hom (r:A ring) (gp:B group,e:A->B->B)
          (s:J->bool) op` THEN
  USE_THEN "y" (fun thy -> USE_THEN "loc" (MP_TAC o BETA_RULE o
    SPECL [`ring_pow pl (p:(J->num)->A) n`; lhand(concl thy)] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] MLCAR_LOCALIZED_PULLBACK))) THEN
  REPEAT(ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  REPEAT(ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `a:(J->num)->A`
   (X_CHOOSE_THEN `c:(J->num)->A`
     (mlcar_label_hyps ["x"; "a"; "c"; "ay"; "cx"])))) THEN
  SUBGOAL_THEN `(c:(J->num)->A) IN ring_carrier pl` (LABEL_TAC "c1") THENL
   [MATCH_MP_TAC(CONJUNCT1 RING_MULTSYS) THEN
    EXISTS_TAC `sm:((J->num)->A)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul pl (c:(J->num)->A) ep IN sm` (LABEL_TAC "bsm") THENL
   [MATCH_MP_TAC(CONJUNCT2(CONJUNCT2 RING_MULTSYS)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:((J->num)->A)->B->B) (ring_mul pl (ring_mul pl c ep) p) x =
    group_id gp`
  (LABEL_TAC "bx") THENL
   [SUBGOAL_THEN
     `ring_mul pl (ring_mul pl (c:(J->num)->A) ep) p =
      ring_mul pl (ring_mul pl c p) ep`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MLCAR_RING_MUL_SWAP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "kill" MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "y" (fun thy -> USE_THEN "loc" (MP_TAC o BETA_RULE o
    SPECL [`p:(J->num)->A`; lhand(concl thy); `x:B`; `a:(J->num)->A`;
           `ring_mul pl (c:(J->num)->A) ep`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] MLCAR_LOCALIZED_PUSH))) THEN
  REPEAT(ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  DISCH_THEN ACCEPT_TAC);;

(* ========================================================================= *)
(* THE CARRIER H^1(Gamma_H(L), a). mlcar_gens L sp qs: the generators        *)
(* without the U_q, q | L, q outside qs. mlcar_eigen a L H sp qs: the        *)
(* classes that are eigenvectors of all operators of mlcar_gens (with        *)
(* eigenvalues in a). mlcar_epoly a L sp l0 dq qs: the polynomial            *)
(*   (T_l0 - (l0 + 1)) * prod over q in qs of (U_q^2 - q <dq q>)^2.          *)
(* mlcar_eigenspan a L H sp l0 dq qs: the operator of mlcar_epoly maps       *)
(* every class to a sum of classes of mlcar_eigen.                           *)
(* ========================================================================= *)

let mlcar_gens = new_definition
 `mlcar_gens L (sp:num->bool) (qs:num->bool) =
        {t | t IN cohcarrier_gens L sp /\
             !q. t = INL q /\ q divides L ==> q IN qs}`;;

let mlcar_eigen = new_definition
 `mlcar_eigen (a:A ring) L (H:int->bool) (sp:num->bool) (qs:num->bool) =
        {w | w IN group_carrier(FST(cohcarrier_h1 L H (ring_module a))) /\
             !t. t IN mlcar_gens L sp qs
                 ==> ?c. c IN ring_carrier a /\
                         cohcarrier_op_family L H (ring_module a) t w =
                         SND(cohcarrier_h1 L H (ring_module a)) c w}`;;

let mlcar_epoly = new_definition
 `mlcar_epoly (a:A ring) L (sp:num->bool) l0 (dq:num->int)
              (qs:num->bool) =
        ring_mul (poly_ring a (cohcarrier_gens L sp))
         (ring_sub (poly_ring a (cohcarrier_gens L sp))
            (poly_var a (INL l0)) (poly_const a (ring_of_num a (l0 + 1))))
         (ring_product (poly_ring a (cohcarrier_gens L sp)) qs
            (\q. ring_pow (poly_ring a (cohcarrier_gens L sp))
                  (ring_sub (poly_ring a (cohcarrier_gens L sp))
                     (ring_pow (poly_ring a (cohcarrier_gens L sp))
                        (poly_var a (INL q)) 2)
                     (ring_mul (poly_ring a (cohcarrier_gens L sp))
                        (poly_const a (ring_of_num a q))
                        (poly_var a (INR (dq q)))))
                  2))`;;

let mlcar_eigenspan = new_definition
 `mlcar_eigenspan (a:A ring) L (H:int->bool) (sp:num->bool) l0 dq qs <=>
        !x. x IN group_carrier(FST(cohcarrier_h1 L H (ring_module a)))
            ==> mlcar_sums (FST(cohcarrier_h1 L H (ring_module a)))
                  (mlcar_eigen a L H sp qs)
                  (cohcarrier_heckedata_op_alg_hom a
                     (FST(cohcarrier_h1 L H (ring_module a)),
                      SND(cohcarrier_h1 L H (ring_module a)))
                     (cohcarrier_gens L sp)
                     (cohcarrier_op_family L H (ring_module a))
                     (mlcar_epoly a L sp l0 dq qs) x)`;;

let MLCAR_GENS_SUBSET = prove
 (`!L (sp:num->bool) qs. mlcar_gens L sp qs SUBSET cohcarrier_gens L sp`,
  REWRITE_TAC[mlcar_gens; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]);;

let MLCAR_EPOLY_FACTOR_IN = prove
 (`!(a:A ring) L (sp:num->bool) (dq:num->int) q.
        INL q IN cohcarrier_gens L sp /\ INR (dq q) IN cohcarrier_gens L sp
        ==> ring_pow (poly_ring a (cohcarrier_gens L sp))
              (ring_sub (poly_ring a (cohcarrier_gens L sp))
                 (ring_pow (poly_ring a (cohcarrier_gens L sp))
                    (poly_var a (INL q)) 2)
                 (ring_mul (poly_ring a (cohcarrier_gens L sp))
                    (poly_const a (ring_of_num a q))
                    (poly_var a (INR (dq q)))))
              2 IN
            ring_carrier(poly_ring a (cohcarrier_gens L sp))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_POW; RING_SUB; RING_MUL; POLY_VAR; POLY_CONST;
               RING_OF_NUM]);;

let MLCAR_EPOLY_IN = prove
 (`!(a:A ring) L (sp:num->bool) l0 (dq:num->int) qs.
        INL l0 IN cohcarrier_gens L sp
        ==> mlcar_epoly a L sp l0 dq qs IN
            ring_carrier(poly_ring a (cohcarrier_gens L sp))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mlcar_epoly] THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_PRODUCT; POLY_VAR; POLY_CONST;
               RING_OF_NUM]);;

let MLCAR_EPOLY_HOM = prove
 (`!(a:A ring) (rt:B ring) (f:((num+int->num)->A)->B) L (sp:num->bool) l0
    (dq:num->int) qs.
        ring_homomorphism (poly_ring a (cohcarrier_gens L sp),rt) f /\
        FINITE qs /\ INL l0 IN cohcarrier_gens L sp /\
        (!q. q IN qs
             ==> INL q IN cohcarrier_gens L sp /\
                 INR (dq q) IN cohcarrier_gens L sp)
        ==> f (mlcar_epoly a L sp l0 dq qs) =
            ring_mul rt
             (ring_sub rt (f (poly_var a (INL l0)))
                          (f (poly_const a (ring_of_num a (l0 + 1)))))
             (ring_product rt qs
               (\q. ring_pow rt
                     (ring_sub rt
                        (ring_pow rt (f (poly_var a (INL q))) 2)
                        (ring_mul rt (f (poly_const a (ring_of_num a q)))
                                     (f (poly_var a (INR (dq q))))))
                     2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps ["hom"; "fin"; "l0"; "qg"]) THEN
  USE_THEN "hom" (LABEL_TAC "hmul" o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  USE_THEN "hom" (LABEL_TAC "hsub" o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  USE_THEN "hom" (LABEL_TAC "hpow" o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  REWRITE_TAC[mlcar_epoly] THEN
  ABBREV_TAC `pl = poly_ring (a:A ring) (cohcarrier_gens L sp)` THEN
  SUBGOAL_THEN
   `!q. q IN qs
        ==> ring_pow pl
              (ring_sub pl (ring_pow pl (poly_var a (INL q)) 2)
                 (ring_mul pl (poly_const (a:A ring) (ring_of_num a q))
                              (poly_var a (INR ((dq:num->int) q))))) 2 IN
            ring_carrier pl`
  (LABEL_TAC "fac") THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN EXPAND_TAC "pl" THEN
    MATCH_MP_TAC MLCAR_EPOLY_FACTOR_IN THEN
    USE_THEN "qg" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_var (a:A ring) (INL l0:num+int) IN ring_carrier pl /\
    poly_const a (ring_of_num a (l0 + 1)) IN ring_carrier pl`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "pl" THEN REWRITE_TAC[POLY_VAR; POLY_CONST; RING_OF_NUM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB; RING_PRODUCT] THEN AP_TERM_TAC THEN
  USE_THEN "hom" (MP_TAC o ISPECL
   [`\q. ring_pow pl
           (ring_sub pl (ring_pow pl (poly_var a (INL q)) 2)
              (ring_mul pl (poly_const (a:A ring) (ring_of_num a q))
                           (poly_var a (INR ((dq:num->int) q))))) 2`;
    `qs:num->bool`] o MATCH_MP RING_HOMOMORPHISM_PRODUCT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  USE_THEN "qg" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `poly_var (a:A ring) (INL q) IN ring_carrier pl /\
    poly_var a (INR ((dq:num->int) q)) IN ring_carrier pl /\
    poly_const a (ring_of_num a q) IN ring_carrier pl`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "pl" THEN REWRITE_TAC[POLY_VAR; POLY_CONST; RING_OF_NUM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_POW]);;

let MLCAR_EPOLY_MAP = prove
 (`!(a:A ring) (a':B ring) (j:A->B) L (sp:num->bool) l0 (dq:num->int) qs.
        ring_homomorphism (a,a') j /\ FINITE qs /\
        INL l0 IN cohcarrier_gens L sp /\
        (!q. q IN qs
             ==> INL q IN cohcarrier_gens L sp /\
                 INR (dq q) IN cohcarrier_gens L sp)
        ==> j o mlcar_epoly a L sp l0 dq qs = mlcar_epoly a' L sp l0 dq qs`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps ["hom"; "fin"; "l0"; "qg"]) THEN
  MP_TAC(ISPECL
   [`a:A ring`; `poly_ring (a':B ring) (cohcarrier_gens L sp)`;
    `\p:(num+int->num)->A. (j:A->B) o p`; `L:num`; `sp:num->bool`;
    `l0:num`; `dq:num->int`; `qs:num->bool`] MLCAR_EPOLY_HOM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_RINGS THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[mlcar_epoly] THEN
  USE_THEN "hom" (fun th ->
    REWRITE_TAC[MATCH_MP POLY_COMPOSE_HOMOMORPHISM_VAR th]) THEN
  USE_THEN "hom" (fun th ->
    SIMP_TAC[MATCH_MP (REWRITE_RULE[IMP_CONJ]
               POLY_COMPOSE_HOMOMORPHISM_CONST) th;
             RING_OF_NUM; MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]));;

let MLCAR_EPOLY_THETA = prove
 (`!(r:A ring) (k:K ring) (alg:A->K) (th:num+int->K) L (sp:num->bool) l0
    (dq:num->int) qs.
        field k /\ ring_homomorphism (r,k) alg /\
        (!t. t IN cohcarrier_gens L sp ==> th t IN ring_carrier k) /\
        FINITE qs /\ INL l0 IN cohcarrier_gens L sp /\
        ~(th (INL l0) = ring_of_num k (l0 + 1)) /\
        (!q. q IN qs
             ==> INL q IN cohcarrier_gens L sp /\
                 INR (dq q) IN cohcarrier_gens L sp /\
                 th (INR (dq q)) = ring_1 k /\
                 ~(ring_pow k (th (INL q)) 2 = ring_of_num k q))
        ==> ~(poly_extend (r,k) alg th (mlcar_epoly r L sp l0 dq qs) =
              ring_0 k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps
   ["k"; "alg"; "thk"; "fin"; "l0"; "l0ne"; "qg"]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:K ring`;
    `poly_extend (r:A ring,k:K ring) alg (th:num+int->K)`; `L:num`;
    `sp:num->bool`; `l0:num`; `dq:num->int`; `qs:num->bool`]
   MLCAR_EPOLY_HOM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      USE_THEN "qg" (MP_TAC o SPEC `q:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `integral_domain (k:K ring)` (LABEL_TAC "dom") THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `(th:num+int->K) (INL l0) IN ring_carrier k`
  (LABEL_TAC "tl0") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "alg" (LABEL_TAC "anum" o
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
  ASM_SIMP_TAC[POLY_EXTEND_VAR; POLY_EXTEND_CONST; RING_OF_NUM;
               INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_PRODUCT;
               RING_SUB_EQ_0; INTEGRAL_DOMAIN_PRODUCT_EQ_0] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`] THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  USE_THEN "qg" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `(th:num+int->K) (INL q) IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[POLY_EXTEND_VAR; POLY_EXTEND_CONST; RING_OF_NUM; RING_1;
               INTEGRAL_DOMAIN_POW_EQ_0; RING_SUB; RING_POW; RING_MUL;
               RING_SUB_EQ_0; RING_MUL_RID; ARITH_EQ]);;

(* ========================================================================= *)
(* THE POINTWISE FORM ON cohcarrier_ml_at, from the eigen-span over a field  *)
(* fl that contains r: the coefficient map along j : r -> fl is semilinear,  *)
(* injective and commutes with the operators (MLCAR_TRANSFER), and           *)
(* mlcar_epoly lies outside the kernel of theta (MLCAR_LOCAL_STEP).          *)
(* ========================================================================= *)

let MLCAR_POINTWISE_OF_EIGENSPAN = prove
 (`!(r:R ring) (fl:A ring) (j:R->A) L (H:int->bool) (sp:num->bool)
    (k:K ring) (alg:R->K) (th:num+int->K) l0 (dq:num->int) qs gs.
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        field fl /\ ring_monomorphism (r,fl) j /\
        field k /\ ring_homomorphism (r,k) alg /\
        (!t. t IN cohcarrier_gens L sp ==> th t IN ring_carrier k) /\
        FINITE qs /\ INL l0 IN cohcarrier_gens L sp /\
        ~(th (INL l0) = ring_of_num k (l0 + 1)) /\
        (!q. q IN qs
             ==> INL q IN cohcarrier_gens L sp /\
                 INR (dq q) IN cohcarrier_gens L sp /\
                 th (INR (dq q)) = ring_1 k /\
                 ~(ring_pow k (th (INL q)) 2 = ring_of_num k q)) /\
        gs SUBSET mlcar_gens L sp qs /\
        mlcar_eigenspan fl L H sp l0 dq qs
        ==> !p n y.
              p IN ring_carrier(poly_ring r gs) /\
              y IN group_carrier(FST(cohcarrier_ml_at r L H sp k alg th)) /\
              SND(cohcarrier_ml_at r L H sp k alg th)
                (cohcarrier_ml_at_frac r L sp k alg th
                   (ring_pow (poly_ring r gs) p n)) y =
              group_id(FST(cohcarrier_ml_at r L H sp k alg th))
              ==> SND(cohcarrier_ml_at r L H sp k alg th)
                    (cohcarrier_ml_at_frac r L sp k alg th p) y =
                  group_id(FST(cohcarrier_ml_at r L H sp k alg th))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps
   ["L"; "H"; "fl"; "jm"; "k"; "alg"; "thk"; "fin"; "l0"; "l0ne"; "qg";
    "gs"; "span"]) THEN
  USE_THEN "jm" (CONJUNCTS_THEN2 (LABEL_TAC "jh") (LABEL_TAC "jinj") o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN
   `!q. q IN qs
        ==> INL q IN cohcarrier_gens L sp /\
            INR ((dq:num->int) q) IN cohcarrier_gens L sp`
  (LABEL_TAC "qg2") THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "qg" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`; `sp:num->bool`]
    MLLIFT_HECKEDATA_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(mlcar_label_hyps ["mr"; "ophr"; "opcr"]) THEN
  MP_TAC(ISPECL [`fl:A ring`; `L:num`; `H:int->bool`; `sp:num->bool`]
    MLLIFT_HECKEDATA_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(mlcar_label_hyps ["mf"; "ophf"; "opcf"]) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ring_additive_group (r:R ring),ring_additive_group (fl:A ring))
     (j:R->A)`
  (LABEL_TAC "jg") THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `fl:A ring`; `L:num`; `H:int->bool`;
    `ring_module (r:R ring)`; `ring_module (fl:A ring)`; `j:R->A`]
   MLLIFT_COEFF_MAP_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND] THEN
  DISCH_THEN(LABEL_TAC "kg") THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier (r:R ring) /\
          x IN group_carrier(FST(cohcarrier_h1 L H (ring_module r)))
          ==> cohcarrier_coeff_map L H (j:R->A)
                (SND(cohcarrier_h1 L H (ring_module r)) a x) =
              SND(cohcarrier_h1 L H (ring_module (fl:A ring))) (j a)
                (cohcarrier_coeff_map L H j x)`
  (LABEL_TAC "ksm") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLLIFT_COEFF_MAP_SMUL THEN
    EXISTS_TAC `r:R ring` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP] THEN
    REPEAT STRIP_TAC THEN
    USE_THEN "jh" (MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t IN cohcarrier_gens L sp /\
          x IN group_carrier
                (FST(cohcarrier_h1 L H (ring_module (r:R ring))))
          ==> cohcarrier_coeff_map L H (j:R->A)
                (cohcarrier_op_family L H (ring_module r) t x) =
              cohcarrier_op_family L H (ring_module (fl:A ring)) t
                (cohcarrier_coeff_map L H j x)`
  (LABEL_TAC "kop") THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MLLIFT_COEFF_MAP_OP_FAMILY THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `fl:A ring`; `sp:num->bool`] THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier
              (FST(cohcarrier_h1 L H (ring_module (r:R ring)))) /\
        cohcarrier_coeff_map L H (j:R->A) x =
        group_id(FST(cohcarrier_h1 L H (ring_module (fl:A ring))))
        ==> x = group_id(FST(cohcarrier_h1 L H (ring_module r)))`
  (LABEL_TAC "kinj") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:A`,`:C`] MLLIFT_COEFF_MAP_INJECTIVE) THEN
    MAP_EVERY EXISTS_TAC
     [`r:R ring`; `L:num`; `H:int->bool`; `ring_module (r:R ring)`;
      `j:R->A`] THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP; GROUP_ID] THEN
    CONV_TAC SYM_CONV THEN
    USE_THEN "kg" (ACCEPT_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `fl:A ring`; `j:R->A`; `L:num`; `sp:num->bool`; `l0:num`;
    `dq:num->int`; `qs:num->bool`] MLCAR_EPOLY_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "emap")] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `fl:A ring`; `j:R->A`;
    `FST(cohcarrier_h1 L H (ring_module (r:R ring)))`;
    `SND(cohcarrier_h1 L H (ring_module (r:R ring)))`;
    `FST(cohcarrier_h1 L H (ring_module (fl:A ring)))`;
    `SND(cohcarrier_h1 L H (ring_module (fl:A ring)))`;
    `cohcarrier_gens L sp`; `mlcar_gens L sp qs`;
    `cohcarrier_op_family L H (ring_module (r:R ring))`;
    `cohcarrier_op_family L H (ring_module (fl:A ring))`;
    `cohcarrier_coeff_map L H (j:R->A)`;
    `mlcar_epoly (r:R ring) L sp l0 dq qs`] MLCAR_TRANSFER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MLCAR_GENS_SUBSET] THEN
    ASM_SIMP_TAC[MLCAR_EPOLY_IN] THEN
    X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
    USE_THEN "span" (MP_TAC o
      SPEC `cohcarrier_coeff_map L H (j:R->A) x` o
      REWRITE_RULE[mlcar_eigenspan; mlcar_eigen]) THEN
    ANTS_TAC THENL
     [USE_THEN "kg" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "kill")] THEN
  MP_TAC(ISPECL
   [`r:R ring`;
    `FST(cohcarrier_h1 L H (ring_module (r:R ring)))`;
    `SND(cohcarrier_h1 L H (ring_module (r:R ring)))`;
    `cohcarrier_gens L sp`; `mlcar_gens L sp qs`;
    `cohcarrier_op_family L H (ring_module (r:R ring))`;
    `k:K ring`; `alg:R->K`; `th:num+int->K`;
    `mlcar_epoly (r:R ring) L sp l0 dq qs`] MLCAR_LOCAL_STEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MLCAR_GENS_SUBSET] THEN
    ASM_SIMP_TAC[MLCAR_EPOLY_IN] THEN
    MATCH_MP_TAC MLCAR_EPOLY_THETA THEN ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "loc")] THEN
  REWRITE_TAC[cohcarrier_ml_at; cohcarrier_ml_at_frac;
              MLCAR_POLY_RING_OPS] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(mlcar_label_hyps ["p"; "y"; "pny"]) THEN
  USE_THEN "loc" (MATCH_MP_TAC o REWRITE_RULE[MLCAR_POLY_RING_OPS]) THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC POLY_RING_MONO THEN EXISTS_TAC `gs:num+int->bool` THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE RING FORM. For a module (gm,sc) over a ring ar that receives the      *)
(* polynomial ring by frc: the operators sc (frc p), p a polynomial in the   *)
(* generators of gs, form the subring of the operator algebra generated by   *)
(* the operators of gs and the scalars of r; it is reduced as soon as the    *)
(* pointwise form holds.                                                     *)
(* ========================================================================= *)

let MLCAR_RADICAL_SUBRING = prove
 (`!(b:A ring) s0 s1 im.
        im subring_of b /\ s1 SUBSET im /\
        (!x n. x IN im /\ ~(n = 0) /\ ring_pow b x n = ring_0 b
               ==> x = ring_0 b)
        ==> radical (subring_generated (subring_generated b s0) s1)
              {ring_0 (subring_generated (subring_generated b s0) s1)} =
            {ring_0 (subring_generated (subring_generated b s0) s1)}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps ["ims"; "sub"; "nil"]) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[RADICAL_SUBSET] THEN REWRITE_TAC[SING_SUBSET; RING_0]] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier
                (subring_generated (subring_generated b s0) s1)
          ==> x IN im`
  (LABEL_TAC "all") THENL
   [MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    USE_THEN "ims" (STRIP_ASSUME_TAC o REWRITE_RULE[subring_of]) THEN
    USE_THEN "sub" (ASSUME_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; radical; IN_ELIM_THM; IN_SING;
              RING_POW_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED] THEN
  X_GEN_TAC `x:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
  USE_THEN "nil" MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
  ASM_SIMP_TAC[]);;

let MLCAR_RING_FORM = prove
 (`!(r:R ring) (ar:A ring) (frc:((J->num)->R)->A) (gm:C group) (sc:A->C->C)
    (gens:J->bool) gs.
        module ar (gm,sc) /\
        ring_homomorphism (poly_ring r gens,ar) frc /\ gs SUBSET gens /\
        (!p n y. p IN ring_carrier(poly_ring r gs) /\
                 y IN group_carrier gm /\
                 sc (frc (ring_pow (poly_ring r gs) p n)) y = group_id gm
                 ==> sc (frc p) y = group_id gm)
        ==> (!t. t IN gs
                 ==> RESTRICTION (group_carrier gm)
                       (sc (frc (poly_var r t))) IN
                     ring_carrier
                      (cohcarrier_heckedata_op_subalgebra ar (gm,sc) gens
                         (\t. sc (frc (poly_var r t))))) /\
            (!a. a IN ring_carrier r
                 ==> RESTRICTION (group_carrier gm)
                       (sc (frc (poly_const r a))) IN
                     ring_carrier
                      (cohcarrier_heckedata_op_subalgebra ar (gm,sc) gens
                         (\t. sc (frc (poly_var r t))))) /\
            radical
             (subring_generated
               (cohcarrier_heckedata_op_subalgebra ar (gm,sc) gens
                  (\t. sc (frc (poly_var r t))))
               (IMAGE (\t. RESTRICTION (group_carrier gm)
                             (sc (frc (poly_var r t)))) gs UNION
                IMAGE (\a. RESTRICTION (group_carrier gm)
                             (sc (frc (poly_const r a)))) (ring_carrier r)))
             {ring_0
               (subring_generated
                 (cohcarrier_heckedata_op_subalgebra ar (gm,sc) gens
                    (\t. sc (frc (poly_var r t))))
                 (IMAGE (\t. RESTRICTION (group_carrier gm)
                               (sc (frc (poly_var r t)))) gs UNION
                  IMAGE (\a. RESTRICTION (group_carrier gm)
                               (sc (frc (poly_const r a))))
                        (ring_carrier r)))} =
            {ring_0
              (subring_generated
                (cohcarrier_heckedata_op_subalgebra ar (gm,sc) gens
                   (\t. sc (frc (poly_var r t))))
                (IMAGE (\t. RESTRICTION (group_carrier gm)
                              (sc (frc (poly_var r t)))) gs UNION
                 IMAGE (\a. RESTRICTION (group_carrier gm)
                              (sc (frc (poly_const r a))))
                       (ring_carrier r)))}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps ["mod"; "frh"; "gs"; "pef"]) THEN
  SUBGOAL_THEN
   `(!p. p IN ring_carrier(poly_ring (r:R ring) (gens:J->bool))
         ==> (frc:((J->num)->R)->A) p IN ring_carrier ar) /\
    (!p. p IN ring_carrier(poly_ring (r:R ring) (gs:J->bool))
         ==> p IN ring_carrier(poly_ring r gens))`
  (CONJUNCTS_THEN2 (LABEL_TAC "frin") (LABEL_TAC "mono")) THENL
   [CONJ_TAC THENL
     [USE_THEN "frh" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC POLY_RING_MONO THEN
      EXISTS_TAC `gs:J->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!t. t IN gens
         ==> (frc:((J->num)->R)->A) (poly_var r (t:J)) IN ring_carrier ar) /\
    (!a. a IN ring_carrier r
         ==> (frc:((J->num)->R)->A) (poly_const r a) IN ring_carrier ar)`
  (CONJUNCTS_THEN2 (LABEL_TAC "fvar") (LABEL_TAC "fconst")) THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    USE_THEN "frin" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[POLY_VAR; POLY_CONST];
    ALL_TAC] THEN
  ABBREV_TAC
   `op = \t:J. (sc:A->C->C) ((frc:((J->num)->R)->A) (poly_var r t))` THEN
  SUBGOAL_THEN
   `(!h. h IN IMAGE (op:J->C->C) gens
         ==> module_homomorphism (ar:A ring) ((gm,sc),(gm,sc)) h) /\
    (!h h' x. h IN IMAGE (op:J->C->C) gens /\ h' IN IMAGE op gens /\
              x IN group_carrier gm
              ==> h (h' x) = h' (h x))`
  (CONJUNCTS_THEN2 (LABEL_TAC "hsh") (LABEL_TAC "hsc")) THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    EXPAND_TAC "op" THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:J` THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_SIMP_TAC[];
      X_GEN_TAC `t:J` THEN DISCH_TAC THEN X_GEN_TAC `t':J` THEN
      DISCH_TAC THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      USE_THEN "mod" (fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th)]) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ar:A ring`; `gm:C group`; `sc:A->C->C`; `IMAGE (op:J->C->C) gens`]
   MODULE_BICOMMUTANT_FAMILY_SCALAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b1") (LABEL_TAC "b2")) THEN
  MP_TAC(ISPECL
   [`ar:A ring`; `gm:C group`; `sc:A->C->C`; `IMAGE (op:J->C->C) gens`]
   MODULE_BICOMMUTANT_FAMILY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "b0" o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[cohcarrier_heckedata_op_subalgebra] THEN
  ABBREV_TAC
   `bc = module_bicommutant_family (ar:A ring) (gm:C group,sc:A->C->C)
           (IMAGE (op:J->C->C) gens)` THEN
  SUBGOAL_THEN
   `!x. x IN IMAGE (\t:J. RESTRICTION (group_carrier gm) ((op:J->C->C) t))
                   gens UNION
             IMAGE (\a:A. RESTRICTION (group_carrier gm) ((sc:A->C->C) a))
                   (ring_carrier ar)
        ==> x IN ring_carrier
                  (subring_generated (bc:(C->C)ring)
                    (IMAGE (\t:J. RESTRICTION (group_carrier gm) (op t))
                           gens UNION
                     IMAGE (\a:A. RESTRICTION (group_carrier gm) (sc a))
                           (ring_carrier ar)))`
  (LABEL_TAC "hrin") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:J` THEN DISCH_TAC THEN USE_THEN "b2" MATCH_MP_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "b1" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:J` THEN DISCH_TAC THEN USE_THEN "hrin" MATCH_MP_TAC THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE] THEN DISJ1_TAC THEN
    EXISTS_TAC `t:J` THEN EXPAND_TAC "op" THEN REWRITE_TAC[] THEN
    USE_THEN "gs" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `a:R` THEN DISCH_TAC THEN USE_THEN "hrin" MATCH_MP_TAC THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE] THEN DISJ2_TAC THEN
    EXISTS_TAC `(frc:((J->num)->R)->A) (poly_const r a)` THEN
    REWRITE_TAC[] THEN USE_THEN "fconst" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (r:R ring) (gens:J->bool)`; `ar:A ring`; `bc:(C->C)ring`;
    `frc:((J->num)->R)->A`;
    `\a:A. RESTRICTION (group_carrier (gm:C group)) ((sc:A->C->C) a)`]
   RING_HOMOMORPHISM_COMPOSE) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN(LABEL_TAC "phi") THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring (r:R ring) (gs:J->bool),bc:(C->C)ring)
      (\x. RESTRICTION (group_carrier gm)
             ((sc:A->C->C) ((frc:((J->num)->R)->A) x)))`
  (LABEL_TAC "phis") THENL
   [USE_THEN "phi" MP_TAC THEN
    REWRITE_TAC[ring_homomorphism; MLCAR_POLY_RING_OPS; SUBSET;
                FORALL_IN_IMAGE] THEN
    USE_THEN "mono" (fun th -> SMT_TAC[th]);
    ALL_TAC] THEN
  MATCH_MP_TAC MLCAR_RADICAL_SUBRING THEN
  EXISTS_TAC
   `IMAGE (\x. RESTRICTION (group_carrier gm)
                 ((sc:A->C->C) ((frc:((J->num)->R)->A) x)))
          (ring_carrier(poly_ring (r:R ring) (gs:J->bool)))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `poly_ring (r:R ring) (gs:J->bool)` THEN
    ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `t:J` THEN DISCH_TAC THEN
      EXISTS_TAC `poly_var (r:R ring) (t:J)` THEN
      ASM_REWRITE_TAC[POLY_VAR];
      X_GEN_TAC `a:R` THEN DISCH_TAC THEN
      EXISTS_TAC `poly_const (r:R ring) a:(J->num)->R` THEN
      ASM_REWRITE_TAC[POLY_CONST]];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `p:(J->num)->R` THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN
    DISCH_TAC THEN
    USE_THEN "phis" (MP_TAC o SPECL [`p:(J->num)->R`; `n:num`] o
      BETA_RULE o MATCH_MP RING_HOMOMORPHISM_POW) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "b0" (fun th -> REWRITE_TAC[th; RESTRICTION_EXTENSION]) THEN
    DISCH_TAC THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    USE_THEN "pef" MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
    ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* REDUCED FROM THE EIGEN-SPAN. For cohcarrier_ml_at at any level L and      *)
(* subgroup H: the pointwise form, the carrier clauses and "the subring      *)
(* generated by the operators of gs and the scalars of r is reduced", from   *)
(* the eigen-span over a field fl that contains r.                           *)
(* ========================================================================= *)

let MLCAR_REDUCED_OF_EIGENSPAN = prove
 (`!(r:R ring) (fl:A ring) (j:R->A) L (H:int->bool) (sp:num->bool)
    (k:K ring) (alg:R->K) (th:num+int->K) l0 (dq:num->int) qs gs.
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        field fl /\ ring_monomorphism (r,fl) j /\
        field k /\ ring_homomorphism (r,k) alg /\
        (!t. t IN cohcarrier_gens L sp ==> th t IN ring_carrier k) /\
        FINITE qs /\ INL l0 IN cohcarrier_gens L sp /\
        ~(th (INL l0) = ring_of_num k (l0 + 1)) /\
        (!q. q IN qs
             ==> INL q IN cohcarrier_gens L sp /\
                 INR (dq q) IN cohcarrier_gens L sp /\
                 th (INR (dq q)) = ring_1 k /\
                 ~(ring_pow k (th (INL q)) 2 = ring_of_num k q)) /\
        gs SUBSET mlcar_gens L sp qs /\
        mlcar_eigenspan fl L H sp l0 dq qs
        ==> (!t. t IN gs
                 ==> RESTRICTION
                      (group_carrier(FST(cohcarrier_ml_at r L H sp k alg th)))
                      (SND(cohcarrier_ml_at r L H sp k alg th)
                        (cohcarrier_ml_at_frac r L sp k alg th
                           (poly_var r t))) IN
                     ring_carrier
                      (cohcarrier_heckedata_op_subalgebra
                        (cohcarrier_ml_at_ring r L sp k alg th)
                        (cohcarrier_ml_at r L H sp k alg th)
                        (cohcarrier_gens L sp)
                        (\t. SND(cohcarrier_ml_at r L H sp k alg th)
                              (cohcarrier_ml_at_frac r L sp k alg th
                                 (poly_var r t))))) /\
            (!a. a IN ring_carrier r
                 ==> RESTRICTION
                      (group_carrier(FST(cohcarrier_ml_at r L H sp k alg th)))
                      (SND(cohcarrier_ml_at r L H sp k alg th)
                        (cohcarrier_ml_at_frac r L sp k alg th
                           (poly_const r a))) IN
                     ring_carrier
                      (cohcarrier_heckedata_op_subalgebra
                        (cohcarrier_ml_at_ring r L sp k alg th)
                        (cohcarrier_ml_at r L H sp k alg th)
                        (cohcarrier_gens L sp)
                        (\t. SND(cohcarrier_ml_at r L H sp k alg th)
                              (cohcarrier_ml_at_frac r L sp k alg th
                                 (poly_var r t))))) /\
            radical
             (subring_generated
               (cohcarrier_heckedata_op_subalgebra
                 (cohcarrier_ml_at_ring r L sp k alg th)
                 (cohcarrier_ml_at r L H sp k alg th)
                 (cohcarrier_gens L sp)
                 (\t. SND(cohcarrier_ml_at r L H sp k alg th)
                       (cohcarrier_ml_at_frac r L sp k alg th
                          (poly_var r t))))
               (IMAGE
                 (\t. RESTRICTION
                       (group_carrier
                         (FST(cohcarrier_ml_at r L H sp k alg th)))
                       (SND(cohcarrier_ml_at r L H sp k alg th)
                         (cohcarrier_ml_at_frac r L sp k alg th
                            (poly_var r t))))
                 gs UNION
                IMAGE
                 (\a. RESTRICTION
                       (group_carrier
                         (FST(cohcarrier_ml_at r L H sp k alg th)))
                       (SND(cohcarrier_ml_at r L H sp k alg th)
                         (cohcarrier_ml_at_frac r L sp k alg th
                            (poly_const r a))))
                 (ring_carrier r)))
             {ring_0
               (subring_generated
                 (cohcarrier_heckedata_op_subalgebra
                   (cohcarrier_ml_at_ring r L sp k alg th)
                   (cohcarrier_ml_at r L H sp k alg th)
                   (cohcarrier_gens L sp)
                   (\t. SND(cohcarrier_ml_at r L H sp k alg th)
                         (cohcarrier_ml_at_frac r L sp k alg th
                            (poly_var r t))))
                 (IMAGE
                   (\t. RESTRICTION
                         (group_carrier
                           (FST(cohcarrier_ml_at r L H sp k alg th)))
                         (SND(cohcarrier_ml_at r L H sp k alg th)
                           (cohcarrier_ml_at_frac r L sp k alg th
                              (poly_var r t))))
                   gs UNION
                  IMAGE
                   (\a. RESTRICTION
                         (group_carrier
                           (FST(cohcarrier_ml_at r L H sp k alg th)))
                         (SND(cohcarrier_ml_at r L H sp k alg th)
                           (cohcarrier_ml_at_frac r L sp k alg th
                              (poly_const r a))))
                   (ring_carrier r)))} =
            {ring_0
              (subring_generated
                (cohcarrier_heckedata_op_subalgebra
                  (cohcarrier_ml_at_ring r L sp k alg th)
                  (cohcarrier_ml_at r L H sp k alg th)
                  (cohcarrier_gens L sp)
                  (\t. SND(cohcarrier_ml_at r L H sp k alg th)
                        (cohcarrier_ml_at_frac r L sp k alg th
                           (poly_var r t))))
                (IMAGE
                  (\t. RESTRICTION
                        (group_carrier
                          (FST(cohcarrier_ml_at r L H sp k alg th)))
                        (SND(cohcarrier_ml_at r L H sp k alg th)
                          (cohcarrier_ml_at_frac r L sp k alg th
                             (poly_var r t))))
                  gs UNION
                 IMAGE
                  (\a. RESTRICTION
                        (group_carrier
                          (FST(cohcarrier_ml_at r L H sp k alg th)))
                        (SND(cohcarrier_ml_at r L H sp k alg th)
                          (cohcarrier_ml_at_frac r L sp k alg th
                             (poly_const r a))))
                  (ring_carrier r)))}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "pef" o MATCH_MP MLCAR_POINTWISE_OF_EIGENSPAN) THEN
  FIRST_X_ASSUM(mlcar_label_hyps
   ["L"; "H"; "fl"; "jm"; "k"; "alg"; "thk"; "fin"; "l0"; "l0ne"; "qg";
    "gs"; "span"]) THEN
  MP_TAC(ISPECL [`r:R ring`; `L:num`; `H:int->bool`; `sp:num->bool`]
    MLLIFT_HECKEDATA_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(mlcar_label_hyps ["mr"; "ophr"; "opcr"]) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `L:num`; `H:int->bool`; `sp:num->bool`; `k:K ring`;
    `alg:R->K`; `th:num+int->K`] MODULE_COHCARRIER_ML_AT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM cohcarrier_ml_at_ring] THEN
  DISCH_THEN(LABEL_TAC "mml") THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (poly_ring (r:R ring) (cohcarrier_gens L sp),
      cohcarrier_ml_at_ring r L sp (k:K ring) alg th)
     (cohcarrier_ml_at_frac r L sp k alg th)`
  (LABEL_TAC "frh") THENL
   [REWRITE_TAC[cohcarrier_ml_at_ring; cohcarrier_ml_at_frac] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FRACTIONATE THEN
    MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
    MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `cohcarrier_ml_at_ring (r:R ring) L sp (k:K ring) alg th`;
    `cohcarrier_ml_at_frac (r:R ring) L sp (k:K ring) alg th`;
    `FST(cohcarrier_ml_at (r:R ring) L H sp (k:K ring) alg th)`;
    `SND(cohcarrier_ml_at (r:R ring) L H sp (k:K ring) alg th)`;
    `cohcarrier_gens L sp`; `gs:num+int->bool`] MLCAR_RING_FORM) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `mlcar_gens L sp qs` THEN
  ASM_REWRITE_TAC[MLCAR_GENS_SUBSET]);;

(* ========================================================================= *)
(* THE TAYLOR-WILES MODULE. The statements of record on cohcarrier_tw_ml     *)
(* (the pointwise form and the ring form, with the hypotheses of record)     *)
(* from the eigen-span over a field fl that contains r, for the set of the   *)
(* primes q | level with U_q among the generators gs, and any units dq q.    *)
(* ========================================================================= *)

let MLCAR_REDUCED_TQ_OF_EIGENSPAN = prove
 (`!(r:R ring) p N (Tp:num->bool) (Q:num->bool) (sp:num->bool) (k:K ring)
    (alg:R->K) (th:num+int->K) (gs:num+int->bool) l0 (fl:A ring) (j:R->A)
    (dq:num->int).
     (prime p /\ ~(p = 2) /\
  integral_domain (r:R ring) /\ ring_char r = 0 /\
  field (k:K ring) /\ ring_homomorphism (r,k) (alg:R->K) /\
  ~(cohcarrier_tw_level N Q = 0) /\
  (!v. v IN Tp UNION Q
       ==> prime v /\ v divides cohcarrier_tw_level N Q /\
           ~(v EXP 2 divides cohcarrier_tw_level N Q)) /\
  (!t. t IN cohcarrier_gens (cohcarrier_tw_level N Q) sp
       ==> (th:num+int->K) t IN ring_carrier k) /\
  (!d. d IN group_carrier
             (unit_group(integer_mod_ring(cohcarrier_tw_level N Q)))
       ==> th (INR d) = ring_1 k) /\
  prime l0 /\ ~(l0 IN sp) /\ (l0 == 1) (mod (cohcarrier_tw_level N Q)) /\
  ~(th (INL l0) = ring_of_num k (l0 + 1)) /\
  (!t. t IN (gs:num+int->bool)
       ==> (?l. t = INL l /\ prime l /\ ~(l IN sp) /\
                ~(l divides cohcarrier_tw_level N Q)) \/
           (?d. t = INR d /\
                d IN group_carrier
                      (unit_group
                        (integer_mod_ring(cohcarrier_tw_level N Q)))) \/
           (?q. t = INL q /\ prime q /\
                q divides cohcarrier_tw_level N Q /\
                ~(q EXP 2 divides cohcarrier_tw_level N Q) /\
                ~(ring_pow k (th (INL q)) 2 = ring_of_num k q)))) /\
     field fl /\ ring_monomorphism (r,fl) j /\
     (!q. q IN {q | INL q IN gs /\ q divides cohcarrier_tw_level N Q}
          ==> dq q IN
              group_carrier
               (unit_group(integer_mod_ring(cohcarrier_tw_level N Q)))) /\
     mlcar_eigenspan fl (cohcarrier_tw_level N Q)
       (cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q))
       sp l0 dq {q | INL q IN gs /\ q divides cohcarrier_tw_level N Q}
     ==> (!P n x.
        P IN ring_carrier(poly_ring (r:R ring) (gs:num+int->bool)) /\
        x IN group_carrier(FST(cohcarrier_tw_ml r p N Tp Q sp (k:K ring)
                                 (alg:R->K) (th:num+int->K))) /\
        SND(cohcarrier_tw_ml r p N Tp Q sp k alg th)
          (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) sp k alg th
             (ring_pow (poly_ring r gs) P n)) x =
        group_id(FST(cohcarrier_tw_ml r p N Tp Q sp k alg th))
        ==> SND(cohcarrier_tw_ml r p N Tp Q sp k alg th)
              (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) sp k alg th
                 P) x =
            group_id(FST(cohcarrier_tw_ml r p N Tp Q sp k alg th))) /\
         (!t. t IN (gs:num+int->bool)
         ==> RESTRICTION
              (group_carrier(FST(cohcarrier_tw_ml (r:R ring) p N Tp Q sp
                                  (k:K ring) (alg:R->K) (th:num+int->K))))
              (SND(cohcarrier_tw_ml r p N Tp Q sp k alg th)
                (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) sp k alg
                   th (poly_var r t))) IN
             ring_carrier(cohcarrier_tw_hecke_ring r p N Tp Q sp k alg th)) /\
    (!a. a IN ring_carrier r
         ==> RESTRICTION
              (group_carrier(FST(cohcarrier_tw_ml r p N Tp Q sp k alg th)))
              (SND(cohcarrier_tw_ml r p N Tp Q sp k alg th)
                (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) sp k alg
                   th (poly_const r a))) IN
             ring_carrier(cohcarrier_tw_hecke_ring r p N Tp Q sp k alg th)) /\
    radical
     (subring_generated (cohcarrier_tw_hecke_ring r p N Tp Q sp k alg th)
       (IMAGE
         (\t. RESTRICTION
               (group_carrier(FST(cohcarrier_tw_ml r p N Tp Q sp k alg th)))
               (SND(cohcarrier_tw_ml r p N Tp Q sp k alg th)
                 (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) sp k
                    alg th (poly_var r t))))
         gs UNION
        IMAGE
         (\a. RESTRICTION
               (group_carrier(FST(cohcarrier_tw_ml r p N Tp Q sp k alg th)))
               (SND(cohcarrier_tw_ml r p N Tp Q sp k alg th)
                 (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) sp k
                    alg th (poly_const r a))))
         (ring_carrier r)))
     {ring_0
       (subring_generated (cohcarrier_tw_hecke_ring r p N Tp Q sp k alg th)
         (IMAGE
           (\t. RESTRICTION
                 (group_carrier
                   (FST(cohcarrier_tw_ml r p N Tp Q sp k alg th)))
                 (SND(cohcarrier_tw_ml r p N Tp Q sp k alg th)
                   (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) sp k
                      alg th (poly_var r t))))
           gs UNION
          IMAGE
           (\a. RESTRICTION
                 (group_carrier
                   (FST(cohcarrier_tw_ml r p N Tp Q sp k alg th)))
                 (SND(cohcarrier_tw_ml r p N Tp Q sp k alg th)
                   (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) sp k
                      alg th (poly_const r a))))
           (ring_carrier r)))} =
    {ring_0
      (subring_generated (cohcarrier_tw_hecke_ring r p N Tp Q sp k alg th)
        (IMAGE
          (\t. RESTRICTION
                (group_carrier
                  (FST(cohcarrier_tw_ml r p N Tp Q sp k alg th)))
                (SND(cohcarrier_tw_ml r p N Tp Q sp k alg th)
                  (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) sp k
                     alg th (poly_var r t))))
          gs UNION
         IMAGE
          (\a. RESTRICTION
                (group_carrier
                  (FST(cohcarrier_tw_ml r p N Tp Q sp k alg th)))
                (SND(cohcarrier_tw_ml r p N Tp Q sp k alg th)
                  (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) sp k
                     alg th (poly_const r a))))
          (ring_carrier r)))}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (mlcar_label_hyps
     ["pp"; "p2"; "dom"; "chr"; "k"; "alg"; "lev"; "vs"; "thk"; "thd";
      "l0p"; "l0s"; "l0c"; "l0ne"; "gsh"])
   (mlcar_label_hyps ["fl"; "jm"; "dqu"; "span"])) THEN
  REWRITE_TAC[cohcarrier_tw_hecke_ring; cohcarrier_tw_ml] THEN
  ABBREV_TAC `L = cohcarrier_tw_level N Q` THEN
  ABBREV_TAC `H = cohcarrier_tw_units p L (Tp UNION Q)` THEN
  ABBREV_TAC `qs = {q | INL q IN (gs:num+int->bool) /\ q divides L}` THEN
  SUBGOAL_THEN
   `!q. q IN qs
        ==> INL q IN (gs:num+int->bool) /\ prime q /\ q divides L /\
            ~(ring_pow (k:K ring) ((th:num+int->K) (INL q)) 2 =
              ring_of_num k q)`
  (LABEL_TAC "qsf") THENL
   [EXPAND_TAC "qs" THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `q:num` THEN
    STRIP_TAC THEN USE_THEN "gsh" (MP_TAC o SPEC `INL q:num+int`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[injectivity "sum"; distinctness "sum"; UNWIND_THM1] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `H subgroup_of unit_group(integer_mod_ring L)`
  (LABEL_TAC "hsub") THENL
   [EXPAND_TAC "H" THEN MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN
    X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    USE_THEN "vs" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (qs:num->bool)` (LABEL_TAC "finq") THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d | d divides L}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS] THEN EXPAND_TAC "qs" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `INL l0 IN cohcarrier_gens L sp` (LABEL_TAC "l0g") THENL
   [ASM_CASES_TAC `l0 divides L` THEN ASM_SIMP_TAC[MLLIFT_GENS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN qs
        ==> INL q IN cohcarrier_gens L sp /\
            INR ((dq:num->int) q) IN cohcarrier_gens L sp /\
            (th:num+int->K) (INR (dq q)) = ring_1 k /\
            ~(ring_pow (k:K ring) (th (INL q)) 2 = ring_of_num k q)`
  (LABEL_TAC "qg") THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "qsf" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "dqu" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    ASM_SIMP_TAC[MLLIFT_GENS];
    ALL_TAC] THEN
  SUBGOAL_THEN `(gs:num+int->bool) SUBSET mlcar_gens L sp qs`
  (LABEL_TAC "gsub") THENL
   [REWRITE_TAC[SUBSET; mlcar_gens; IN_ELIM_THM] THEN
    X_GEN_TAC `t:num+int` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "gsh" (MP_TAC o SPEC `t:num+int`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[MLLIFT_GENS];
      X_GEN_TAC `q:num` THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
      EXPAND_TAC "qs" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `fl:A ring`; `j:R->A`; `L:num`; `H:int->bool`;
    `sp:num->bool`; `k:K ring`; `alg:R->K`; `th:num+int->K`; `l0:num`;
    `dq:num->int`; `qs:num->bool`; `gs:num+int->bool`]
   MLCAR_POINTWISE_OF_EIGENSPAN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `fl:A ring`; `j:R->A`; `L:num`; `H:int->bool`;
    `sp:num->bool`; `k:K ring`; `alg:R->K`; `th:num+int->K`; `l0:num`;
    `dq:num->int`; `qs:num->bool`; `gs:num+int->bool`]
   MLCAR_REDUCED_OF_EIGENSPAN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The unit dq q with dq q == q mod L DIV q, from the Chinese remainder      *)
(* theorem (MLCAR_DQ_EXISTS).                                                *)
(* ========================================================================= *)

let MLCAR_DQ_EXISTS = prove
 (`!L q. ~(L = 0) /\ prime q /\ q divides L /\ ~(q EXP 2 divides L)
         ==> ?d. d IN group_carrier(unit_group(integer_mod_ring L)) /\
                 (d == &q) (mod &(L DIV q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(m = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_EQ_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[DIV_MULT] THEN
  SUBGOAL_THEN `coprime(&q:int,&m)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM num_coprime] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `q EXP 2 divides q * m` (fun th -> ASM_MESON_TAC[th]) THEN
    REWRITE_TAC[EXP_2] THEN POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`&q:int`; `&m:int`; `&1:int`; `&q:int`]
    INT_CHINESE_REMAINDER_COPRIME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x rem &(q * m)` THEN CONJ_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT] THEN
    ASM_SIMP_TAC[INTEGER_MOD_RING; LT_NZ; IN_ELIM_THM; INT_COPRIME_LREM;
                 INT_REM_POS; INT_LT_REM; INT_OF_NUM_EQ; INT_OF_NUM_LT] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(x rem &(q * m) == x) (mod &(q * m))` MP_TAC THENL
     [REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]; ALL_TAC] THEN
    UNDISCH_TAC `(x:int == &q) (mod &m)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    SPEC_TAC(`x rem (&q * &m):int`,`y:int`) THEN
    CONV_TAC INTEGER_RULE]);;

(* ========================================================================= *)
(* The end of the file: the interface as it was.                             *)
(* ========================================================================= *)

the_interface := ml_aut_reducedtq_saved_interface;;
type_invention_error := ml_aut_reducedtq_saved_tie;;
