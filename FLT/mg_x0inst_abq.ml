(* ========================================================================= *)
(* THE MAP FROM THE FINITE PART OF THE TORSION OF J_0(N q) AT q INTO         *)
(* J_0(N) x J_0(N).                                                          *)
(*                                                                           *)
(* In the setting x0nq_join_setting (FLT/mg_x0inst_setting.ml), with         *)
(* abq n = x0nq_abq .. n (the two classes of the pair of the specialization, *)
(* each lifted to the class of J_0(N) killed by n with that specialization   *)
(* under the covering of X_0(N) by one chart), for n prime to q:             *)
(*  - X0NQ_LIFT_FACTS: the lift of a class a of the residue curve killed by  *)
(*    n is a class of J_0(N) killed by n with specialization a; the lift is  *)
(*    multiplicative and one to one (the specialization of a covering by one *)
(*    chart is one to one and onto on the classes killed by n:               *)
(*    CURVE_CHART_SP_TORSION_OVER_PRIME, CURVE_CHART_SP_TORSION_INJECTIVE).  *)
(*  - X0NQ_ABQ_HOMOMORPHISM: abq n is a group homomorphism from fin n into   *)
(*    J_0(N) x J_0(N).                                                       *)
(*  - X0NQ_ABQ_KERNEL: its kernel is toric n.                                *)
(*  - X0NQ_ABQ_INDEPENDENT: abq n2 and abq n agree on the classes of fin n   *)
(*    and fin n2.                                                            *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0inst_abq_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0inst_decomp.ml";;
type_invention_error := true;;

let mg_x0inst_abq_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* THE LIFT OF THE CLASSES OF THE RESIDUE CURVE KILLED BY n.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For n prime to q: the lift of a class a of the residue curve killed by n  *)
(* is a class of J_0(N) killed by n with specialization a; it is the only    *)
(* one; the lift respects the identity, inverses and products, and only the  *)
(* identity is lifted to the identity.                                       *)
(* ------------------------------------------------------------------------- *)

let X0NQ_LIFT_FACTS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> !n. coprime(n,q)
                ==> (!a. a IN group_carrier(x0nq_res_pic0 k N v red) /\
                         group_pow (x0nq_res_pic0 k N v red) a n =
                         group_id (x0nq_res_pic0 k N v red)
                         ==> x0nq_lift k0 hq N sp n a IN
                             group_carrier(jzero k0 hq N) /\
                             group_pow (jzero k0 hq N)
                               (x0nq_lift k0 hq N sp n a) n =
                             group_id(jzero k0 hq N) /\
                             x0nq_chart_sp k0 hq N sp
                               (x0nq_lift k0 hq N sp n a) = a) /\
                    (!y. y IN group_carrier(jzero k0 hq N) /\
                         group_pow (jzero k0 hq N) y n =
                         group_id(jzero k0 hq N)
                         ==> x0nq_lift k0 hq N sp n
                               (x0nq_chart_sp k0 hq N sp y) = y) /\
                    x0nq_lift k0 hq N sp n
                      (group_id (x0nq_res_pic0 k N v red)) =
                    group_id(jzero k0 hq N) /\
                    (!a. a IN group_carrier(x0nq_res_pic0 k N v red) /\
                         group_pow (x0nq_res_pic0 k N v red) a n =
                         group_id (x0nq_res_pic0 k N v red)
                         ==> x0nq_lift k0 hq N sp n
                               (group_inv (x0nq_res_pic0 k N v red) a) =
                             group_inv (jzero k0 hq N)
                               (x0nq_lift k0 hq N sp n a)) /\
                    (!a b. a IN group_carrier(x0nq_res_pic0 k N v red) /\
                           group_pow (x0nq_res_pic0 k N v red) a n =
                           group_id (x0nq_res_pic0 k N v red) /\
                           b IN group_carrier(x0nq_res_pic0 k N v red) /\
                           group_pow (x0nq_res_pic0 k N v red) b n =
                           group_id (x0nq_res_pic0 k N v red)
                           ==> x0nq_lift k0 hq N sp n
                                 (group_mul (x0nq_res_pic0 k N v red) a b) =
                               group_mul (jzero k0 hq N)
                                 (x0nq_lift k0 hq N sp n a)
                                 (x0nq_lift k0 hq N sp n b)) /\
                    (!a. a IN group_carrier(x0nq_res_pic0 k N v red) /\
                         group_pow (x0nq_res_pic0 k N v red) a n =
                         group_id (x0nq_res_pic0 k N v red) /\
                         x0nq_lift k0 hq N sp n a = group_id(jzero k0 hq N)
                         ==> a = group_id (x0nq_res_pic0 k N v red))`,
  let step = MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC in
  REPEAT GEN_TAC THEN X0NQ_JOIN_SETTING_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  (* the base in the form of the count of the torsion *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`] QBAR_RATIONAL_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[qbar_setting] o CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o MATCH_MP GALOIS_IMP_ALGEBRAIC_EXTENSION))) THEN
  SUBGOAL_THEN `~(q divides n)` ASSUME_TAC THENL
   [USE_THEN "pq" (fun th ->
      MP_TAC(SPEC `n:num` (MATCH_MP PRIME_COPRIME_EQ th))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the specialization is one to one and onto on the classes killed by n *)
  USE_THEN "one" (fun one -> MP_TAC(ISPECL [`m:B->bool`; `q:num`; `n:num`]
    (MATCH_MP (mg_x8c_curry CURVE_CHART_SP_TORSION_OVER_PRIME) one))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "nzf" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "sur" (REWRITE_RULE[GSYM jzero] (el 5 (CONJUNCTS th)))) THEN
  USE_THEN "one" (fun one -> USE_THEN "nzf" (fun nz ->
    LABEL_TAC "inj" (REWRITE_RULE[GSYM jzero]
      (MATCH_MP CURVE_CHART_SP_TORSION_INJECTIVE (CONJ one nz))))) THEN
  USE_THEN "one" (LABEL_TAC "hom" o REWRITE_RULE[GSYM jzero] o
    MATCH_MP CURVE_CHART_SP_HOMOMORPHISM) THEN
  USE_THEN "hom" (STRIP_ASSUME_TAC o
    REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN `abelian_group(jzero (k0:B ring) hq N)` ASSUME_TAC THENL
   [REWRITE_TAC[jzero] THEN MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
    USE_THEN "one" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [curve_one_component_covering]) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  X0NQ_JOIN_SETTING_CLOSE_TAC THEN
  REWRITE_TAC[x0nq_res_pic0; x0nq_chart_sp] THEN
  (* the lift exists *)
  step THENL
   [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[x0nq_lift] THEN
    CONV_TAC SELECT_CONV THEN USE_THEN "sur" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "l1")] THEN
  (* it is unique *)
  step THENL
   [GEN_TAC THEN STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
    USE_THEN "hom" (fun hom -> ASM_SIMP_TAC
     [GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW hom)]);
    DISCH_THEN(LABEL_TAC "l2")] THEN
  REMOVE_THEN "inj" (K ALL_TAC) THEN REMOVE_THEN "sur" (K ALL_TAC) THEN
  (* the identity *)
  step THENL
   [USE_THEN "l2" (fun l2 -> MP_TAC(REWRITE_RULE[GROUP_ID; GROUP_POW_ID]
      (SPEC `group_id (jzero (k0:B ring) hq N)` l2))) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "lid")] THEN
  (* inverses *)
  step THENL
   [GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "l1" (MG_X8_SPECL_TAC [Xv "a"]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REMOVE_THEN "l2" (MG_X8_SPECL_TAC
     [Xf("group_inv",
         [Xf("jzero",[Xv "k0"; Xv "hq"; Xv "N"]);
          Xf("x0nq_lift",
             [Xv "k0"; Xv "hq"; Xv "N"; Xv "sp"; Xv "n"; Xv "a"])])]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV; GSYM GROUP_INV_POW; GROUP_INV_ID];
      ASM_SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "linv")] THEN
  (* products *)
  step THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "l1" (MG_X8_SPECL_TAC [Xv "a"]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "l1" (MG_X8_SPECL_TAC [Xv "b"]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REMOVE_THEN "l2" (MG_X8_SPECL_TAC
     [Xf("group_mul",
         [Xf("jzero",[Xv "k0"; Xv "hq"; Xv "N"]);
          Xf("x0nq_lift",
             [Xv "k0"; Xv "hq"; Xv "N"; Xv "sp"; Xv "n"; Xv "a"]);
          Xf("x0nq_lift",
             [Xv "k0"; Xv "hq"; Xv "N"; Xv "sp"; Xv "n"; Xv "b"])])]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; ABELIAN_GROUP_MUL_POW; GROUP_MUL_LID; GROUP_ID];
      ASM_SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "lmul")] THEN
  (* the kernel *)
  GEN_TAC THEN STRIP_TAC THEN USE_THEN "l1" (MG_X8_SPECL_TAC [Xv "a"]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ========================================================================= *)
(* THE MAP abq n.                                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The two components of the pair map are homomorphisms from the good        *)
(* classes into Pic0 of the residue curve.                                   *)
(* ------------------------------------------------------------------------- *)

let X0NQ_PAIR_COMPONENTS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> group_homomorphism
             (subgroup_generated (jzero k0 hq (N * q))
                {x | x0nq_cover_good k k0 hq N q v red sp x},
              x0nq_res_pic0 k N v red)
             (\x. FST(x0nq_cover_pair k k0 hq N q v red sp mm xs x)) /\
            group_homomorphism
             (subgroup_generated (jzero k0 hq (N * q))
                {x | x0nq_cover_good k k0 hq N q v red sp x},
              x0nq_res_pic0 k N v red)
             (\x. SND(x0nq_cover_pair k k0 hq N q v red sp mm xs x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o el 2 o CONJUNCTS o MATCH_MP X0NQ_COVER_GOOD_FACTS) THEN
  REWRITE_TAC[x0nq_res_pic0; GROUP_HOMOMORPHISM_PAIRWISE; o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism u from the good classes into Pic0 of the residue curve,    *)
(* followed by the lift, is a homomorphism from fin n into J_0(N), n prime   *)
(* to q: on fin n the values of u are killed by n.                           *)
(* ------------------------------------------------------------------------- *)

let X0NQ_LIFT_COMPONENT_HOMOMORPHISM = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> !n u. coprime(n,q) /\
                  group_homomorphism
                   (subgroup_generated (jzero k0 hq (N * q))
                      {x | x0nq_cover_good k k0 hq N q v red sp x},
                    x0nq_res_pic0 k N v red) u
                  ==> (!x. x IN x0nq_fin k k0 hq N q v red sp n
                           ==> u x IN group_carrier(x0nq_res_pic0 k N v red) /\
                               group_pow (x0nq_res_pic0 k N v red) (u x) n =
                               group_id (x0nq_res_pic0 k N v red)) /\
                      group_homomorphism
                       (subgroup_generated (jzero k0 hq (N * q))
                          (x0nq_fin k k0 hq N q v red sp n),
                        jzero k0 hq N)
                       (\x. x0nq_lift k0 hq N sp n (u x))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  USE_THEN "set" (MP_TAC o MATCH_MP X0NQ_COVER_GOOD_FACTS) THEN
  DISCH_THEN(LABEL_TAC "gs" o CONJUNCT1) THEN
  USE_THEN "set" (LABEL_TAC "fg" o MATCH_MP X0NQ_FIN_GOOD) THEN
  USE_THEN "set" (LABEL_TAC "sub" o MATCH_MP X0NQ_TORIC_FIN_SUBGROUPS) THEN
  USE_THEN "set" (LABEL_TAC "lf" o MATCH_MP X0NQ_LIFT_FACTS) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hu")) THEN
  USE_THEN "lf" (MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  INTRO_TAC "l1 l2 lid linv lmul lker" THEN
  REMOVE_THEN "l2" (K ALL_TAC) THEN REMOVE_THEN "lker" (K ALL_TAC) THEN
  USE_THEN "fg" (LABEL_TAC "fgn" o REWRITE_RULE[ASSUME `coprime(n:num,q)`] o
                 SPEC `n:num`) THEN
  USE_THEN "sub" (LABEL_TAC "fs" o CONJUNCT1 o CONJUNCT2 o SPEC `n:num`) THEN
  (* the laws of u on the good classes; its values on fin n *)
  USE_THEN "gs" (fun gs -> USE_THEN "hu" (STRIP_ASSUME_TAC o REWRITE_RULE
   [group_homomorphism; SUBSET; FORALL_IN_IMAGE; CONJUNCT2 SUBGROUP_GENERATED;
    MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP gs; IN_ELIM_THM])) THEN
  SUBGOAL_THEN
   `!x. x IN x0nq_fin (k:A ring) (k0:B ring) hq N q v red sp n
        ==> u x IN group_carrier(x0nq_res_pic0 k N v red) /\
            group_pow (x0nq_res_pic0 k N v red) (u x) n =
            group_id (x0nq_res_pic0 k N v red)`
  (LABEL_TAC "ut") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "fgn" (MP_TAC o SPEC_ALL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "gs" (fun gs -> USE_THEN "hu" (fun hu ->
      MP_TAC(REWRITE_RULE
       [GROUP_POW_SUBGROUP_GENERATED; IN_ELIM_THM;
        MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP gs]
       (MATCH_MP GROUP_HOMOMORPHISM_POW hu)))) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun l -> REMOVE_THEN l (K ALL_TAC))
   ["lf"; "sub"; "fg"; "set"] THEN
  USE_THEN "fs" (fun fs -> REWRITE_TAC
   [group_homomorphism; SUBSET; FORALL_IN_IMAGE; CONJUNCT2 SUBGROUP_GENERATED;
    MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP fs]) THEN
  USE_THEN "fs" (STRIP_ASSUME_TAC o
    REWRITE_RULE[subgroup_of; SUBSET]) THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For n prime to q the map abq n is a group homomorphism from fin n into    *)
(* J_0(N) x J_0(N).                                                          *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ABQ_HOMOMORPHISM = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> !n. coprime(n,q)
                ==> group_homomorphism
                     (subgroup_generated (jzero k0 hq (N * q))
                        (x0nq_fin k k0 hq N q v red sp n),
                      prod_group (jzero k0 hq N) (jzero k0 hq N))
                     (x0nq_abq k k0 hq N q v red sp mm xs n)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  USE_THEN "set" (MP_TAC o MATCH_MP X0NQ_PAIR_COMPONENTS) THEN
  INTRO_TAC "p1 p2" THEN
  USE_THEN "set" (LABEL_TAC "lb" o
    MATCH_MP X0NQ_LIFT_COMPONENT_HOMOMORPHISM) THEN
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
  EXISTS_TAC
   `\x. (x0nq_lift (k0:B ring) hq N sp n
           (FST(x0nq_cover_pair (k:A ring) k0 hq N q v red sp mm xs x)),
         x0nq_lift k0 hq N sp n
           (SND(x0nq_cover_pair k k0 hq N q v red sp mm xs x)))` THEN
  REWRITE_TAC[x0nq_abq] THEN REWRITE_TAC[GROUP_HOMOMORPHISM_PAIRED] THEN
  CONJ_TAC THENL
   [USE_THEN "lb" (MP_TAC o ISPECL
     [`n:num`;
      `\x. FST(x0nq_cover_pair (k:A ring) (k0:B ring) hq N q v red sp
                 mm xs x)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    USE_THEN "lb" (MP_TAC o ISPECL
     [`n:num`;
      `\x. SND(x0nq_cover_pair (k:A ring) (k0:B ring) hq N q v red sp
                 mm xs x)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* For n prime to q the kernel of abq n on fin n is toric n: the lift of a   *)
(* class killed by n is the identity only for the identity.                  *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ABQ_KERNEL = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> !n x. coprime(n,q) /\ x IN x0nq_fin k k0 hq N q v red sp n
                  ==> (x0nq_abq k k0 hq N q v red sp mm xs n x =
                       group_id(prod_group (jzero k0 hq N) (jzero k0 hq N)) <=>
                       x IN x0nq_toric k k0 hq N q v red sp mm xs n)`,
  let peq = prove
   (`!(p:C#D) a b. p = (a,b) <=> FST p = a /\ SND p = b`,
    REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ]) in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  USE_THEN "set" (MP_TAC o MATCH_MP X0NQ_PAIR_COMPONENTS) THEN
  INTRO_TAC "p1 p2" THEN
  USE_THEN "set" (LABEL_TAC "lb" o
    MATCH_MP X0NQ_LIFT_COMPONENT_HOMOMORPHISM) THEN
  USE_THEN "set" (LABEL_TAC "lf" o MATCH_MP X0NQ_LIFT_FACTS) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  USE_THEN "lb" (MP_TAC o ISPECL
   [`n:num`;
    `\x. FST(x0nq_cover_pair (k:A ring) (k0:B ring) hq N q v red sp
               mm xs x)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "c1" o REWRITE_RULE[] o CONJUNCT1) THEN
  USE_THEN "lb" (MP_TAC o ISPECL
   [`n:num`;
    `\x. SND(x0nq_cover_pair (k:A ring) (k0:B ring) hq N q v red sp
               mm xs x)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "c2" o REWRITE_RULE[] o CONJUNCT1) THEN
  USE_THEN "lf" (MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  INTRO_TAC "l1 l2 lid linv lmul lker" THEN
  ASM_REWRITE_TAC
   [x0nq_abq; PROD_GROUP; PAIR_EQ; x0nq_toric; IN_ELIM_THM] THEN
  REWRITE_TAC[peq; GSYM x0nq_res_pic0] THEN
  EQ_TAC THEN STRIP_TAC THENL
   [CONJ_TAC THEN USE_THEN "lker" MATCH_MP_TAC THEN
    MAP_EVERY (fun l -> REMOVE_THEN l (K ALL_TAC))
     ["lker"; "lf"; "l2"; "lb"] THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* abq n2 and abq n agree on the classes that lie in fin n and in fin n2, n  *)
(* and n2 prime to q: the two lifts of a class killed by n and by n2 are     *)
(* both killed by n * n2 and have the same specialization.                   *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ABQ_INDEPENDENT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> !n n2 x. coprime(n,q) /\ coprime(n2,q) /\
                     x IN x0nq_fin k k0 hq N q v red sp n /\
                     x IN x0nq_fin k k0 hq N q v red sp n2
                     ==> x0nq_abq k k0 hq N q v red sp mm xs n2 x =
                         x0nq_abq k k0 hq N q v red sp mm xs n x`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  USE_THEN "set" (MP_TAC o MATCH_MP X0NQ_PAIR_COMPONENTS) THEN
  INTRO_TAC "p1 p2" THEN
  USE_THEN "set" (LABEL_TAC "lb" o
    MATCH_MP X0NQ_LIFT_COMPONENT_HOMOMORPHISM) THEN
  USE_THEN "set" (LABEL_TAC "lf" o MATCH_MP X0NQ_LIFT_FACTS) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the lifts at n, at n2 and the uniqueness at n * n2 *)
  USE_THEN "lf" (MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "L1" o CONJUNCT1) THEN
  USE_THEN "lf" (MP_TAC o SPEC `n2:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "M1" o CONJUNCT1) THEN
  USE_THEN "lf" (MP_TAC o SPEC `n * n2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[COPRIME_LMUL]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "K2" o CONJUNCT1 o CONJUNCT2) THEN
  REMOVE_THEN "lf" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier(x0nq_res_pic0 (k:A ring) N (v:B->bool) red) /\
        group_pow (x0nq_res_pic0 k N v red) a n =
        group_id (x0nq_res_pic0 k N v red) /\
        group_pow (x0nq_res_pic0 k N v red) a n2 =
        group_id (x0nq_res_pic0 k N v red)
        ==> x0nq_lift (k0:B ring) hq N sp n2 a = x0nq_lift k0 hq N sp n a`
  (LABEL_TAC "ind") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "L1" (MG_X8_SPECL_TAC [Xv "a"]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "M1" (MG_X8_SPECL_TAC [Xv "a"]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "K2" (MG_X8_SPECL_TAC
     [Xf("x0nq_lift",
         [Xv "k0"; Xv "hq"; Xv "N"; Xv "sp"; Xv "n"; Xv "a"])]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID]; ALL_TAC] THEN
    USE_THEN "K2" (MG_X8_SPECL_TAC
     [Xf("x0nq_lift",
         [Xv "k0"; Xv "hq"; Xv "N"; Xv "sp"; Xv "n2"; Xv "a"])]) THEN
    ANTS_TAC THENL
     [ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID];
      ALL_TAC] THEN
    REMOVE_THEN "K2" (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* the components of the pair lie in the classes killed by n and by n2 *)
  MAP_EVERY (fun (nn,l) ->
    USE_THEN "lb" (MP_TAC o ISPECL
     [nn;
      `\x. FST(x0nq_cover_pair (k:A ring) (k0:B ring) hq N q v red sp
                 mm xs x)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC l o REWRITE_RULE[] o CONJUNCT1) THEN
    USE_THEN "lb" (MP_TAC o ISPECL
     [nn;
      `\x. SND(x0nq_cover_pair (k:A ring) (k0:B ring) hq N q v red sp
                 mm xs x)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC l o REWRITE_RULE[] o CONJUNCT1))
   [`n:num`,"c"; `n2:num`,"d"] THEN
  REMOVE_THEN "lb" (K ALL_TAC) THEN
  REWRITE_TAC[x0nq_abq; PAIR_EQ] THEN CONJ_TAC THEN
  USE_THEN "ind" MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

the_interface := mg_x0inst_abq_saved_interface;;
type_invention_error := mg_x0inst_abq_saved_tie;;
