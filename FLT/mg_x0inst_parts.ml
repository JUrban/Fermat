(* ========================================================================= *)
(* THE TORIC AND THE FINITE PART OF THE TORSION OF J_0(N q) AT q: THE HECKE  *)
(* ALGEBRA AND THE INERTIA GROUP.                                            *)
(*                                                                           *)
(* In the setting x0nq_join_setting (FLT/mg_x0inst_setting.ml), with         *)
(* fin n = x0nq_fin .. n and toric n = x0nq_toric .. n:                      *)
(*  - JZERO_GALOIS_HOMOMORPHISM: an element of the Galois                    *)
(*    group acts on J_0(n) by a group homomorphism.                          *)
(*  - X0NQ_JOIN_SETTING_HECKE, X0NQ_COVER_GOOD_FACTS: J_0(N q) is a module   *)
(*    over the Hecke algebra and its operators commute with the Galois       *)
(*    group; the good classes, and those killed by n, are subgroups, and the *)
(*    pair of classes of the specialization is a homomorphism on the good    *)
(*    classes.                                                               *)
(*  - X0NQ_FIN_GOOD: for n prime to q a class of fin n is good and killed    *)
(*    by n.                                                                  *)
(*  - X0NQ_FIN_HECKE: the Hecke algebra maps fin n into itself.              *)
(*  - X0NQ_TORIC_FIN_SUBGROUPS: toric n and fin n are subgroups of J_0(N q)  *)
(*    and toric n lies in fin n.                                             *)
(*  - X0NQ_FIN_INERTIA_FIXED: the inertia group at (v,m) fixes fin n.        *)
(*  - X0NQ_INERTIA_MONODROMY_TORIC: for n prime to q, sg in the inertia      *)
(*    group and a class x killed by n, the class sg x / x lies in toric n.   *)
(*  - X0NQ_FIXED_TORSION_POW_FIN: there is c, not 0, with x^c in fin n for   *)
(*    every class x killed by n, n prime to q, and fixed by the inertia      *)
(*    group.                                                                 *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0inst_parts_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0inst_fixed.ml";;
type_invention_error := false;;
needs "FLT/mg_bridge_hecke.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_torsion.ml";;
type_invention_error := true;;

let mg_x0inst_parts_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An element of the Galois group of k over the rationals acts on the        *)
(* classes of J_0(n) over k by a group homomorphism.                         *)
(* ------------------------------------------------------------------------- *)

let JZERO_GALOIS_HOMOMORPHISM = prove
 (`!(k:B ring) (h:real->B) n sg.
        field k /\ ring_homomorphism(rational_field,k) h /\
        sg IN group_carrier(galois_group (rational_field,k) h)
        ==> group_homomorphism (jzero k h n,jzero k h n)
              (IMAGE (frag_extend (frag_of o
                 IMAGE (laurent_coeffmap (k,k) sg))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_automorphism (k:B ring) sg` ASSUME_TAC THENL
   [UNDISCH_TAC
     `sg IN group_carrier(galois_group (rational_field,k) (h:real->B))` THEN
    SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k:B ring,k) sg` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[jzero] THEN MATCH_MP_TAC CURVE_PIC0_IMAGE_HOMOMORPHISM THEN
  EXISTS_TAC `sg:B->B` THEN
  ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION] THEN CONJ_TAC THENL
   [REWRITE_TAC[modular_function_field_bar] THEN
    MATCH_MP_TAC LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST]]);;

(* ========================================================================= *)
(* THE HECKE MODULE, THE GALOIS GROUP AND THE GOOD CLASSES IN THE SETTING.   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* In the setting the Hecke operators of J_0(N q) commute, J_0(N q) is a     *)
(* module over the Hecke algebra, the inertia group and the decomposition    *)
(* group at (v,m) lie in the Galois group, and the Galois group acts on      *)
(* J_0(N q) by group homomorphisms that commute with the Hecke algebra.      *)
(* ------------------------------------------------------------------------- *)

let X0NQ_JOIN_SETTING_HECKE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> field k0 /\
            ring_homomorphism(rational_field,k0) hq /\
            hecke_operators_commute_bar k0 hq (N * q) /\
            module hecke_alg
              (jzero k0 hq (N * q),hecke_module_bar k0 hq (N * q)) /\
            (!sg. sg IN group_carrier
                         (inertia_group (rational_field,k0) hq
                            (subring_generated k0 v) m)
                  ==> sg IN group_carrier
                             (galois_group (rational_field,k0) hq)) /\
            (!sg. sg IN group_carrier
                         (decomposition_group (rational_field,k0) hq m)
                  ==> sg IN group_carrier
                             (galois_group (rational_field,k0) hq)) /\
            (!sg. sg IN group_carrier(galois_group (rational_field,k0) hq)
                  ==> group_homomorphism
                       (jzero k0 hq (N * q),jzero k0 hq (N * q))
                       (IMAGE (frag_extend (frag_of o
                          IMAGE (laurent_coeffmap (k0,k0) sg))))) /\
            (!sg t c.
                  sg IN group_carrier(galois_group (rational_field,k0) hq) /\
                  t IN ring_carrier hecke_alg /\
                  c IN group_carrier(jzero k0 hq (N * q))
                  ==> IMAGE (frag_extend (frag_of o
                        IMAGE (laurent_coeffmap (k0,k0) sg)))
                       (hecke_module_bar k0 hq (N * q) t c) =
                      hecke_module_bar k0 hq (N * q) t
                       (IMAGE (frag_extend (frag_of o
                          IMAGE (laurent_coeffmap (k0,k0) sg))) c))`,
  REPEAT GEN_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  (LABEL_TAC "hh") THENL
   [USE_THEN "alg" (fun th -> SMT_TAC
     [th; algebraic_extension; field_extension; ring_monomorphism]);
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_operators_commute_bar (k0:B ring) hq (N * q)`
  (LABEL_TAC "cm") THENL
   [MATCH_MP_TAC CB1_J0_COMM THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
    USE_THEN "pq" (fun th -> MESON_TAC[th; PRIME_0]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HECKE_MODULE_BAR THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[inertia_group] THEN
    MATCH_ACCEPT_TAC(REWRITE_RULE[SUBSET]
      GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET);
    REWRITE_TAC[decomposition_group] THEN
    MATCH_ACCEPT_TAC(REWRITE_RULE[SUBSET]
      GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET);
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC JZERO_GALOIS_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SMUL_COMM_CLASS_JZERO_OF_HECKE_OPERATORS_COMMUTE_BAR THEN
    ASM_REWRITE_TAC[]]);;

(* The facts of X0NQ_JOIN_SETTING_HECKE as labelled assumptions, from the    *)
(* setting among the assumptions.                                            *)

let (X0NQ_HECKE_FACTS_TAC:tactic) =
  FIRST_ASSUM(MP_TAC o MATCH_MP X0NQ_JOIN_SETTING_HECKE) THEN
  INTRO_TAC "fk0 hh cm md ig dg gh gc";;

(* ------------------------------------------------------------------------- *)
(* The good classes of J_0(N q) are a subgroup, so are the good classes      *)
(* killed by n, and the pair of classes of the residue curve of the          *)
(* specialization is a group homomorphism on the good classes.               *)
(* ------------------------------------------------------------------------- *)

let X0NQ_COVER_GOOD_FACTS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> {x | x0nq_cover_good k k0 hq N q v red sp x} subgroup_of
            jzero k0 hq (N * q) /\
            (!n. {x | x0nq_cover_good k k0 hq N q v red sp x /\
                      group_pow (jzero k0 hq (N * q)) x n =
                      group_id (jzero k0 hq (N * q))} subgroup_of
                 jzero k0 hq (N * q)) /\
            group_homomorphism
             (subgroup_generated (jzero k0 hq (N * q))
                {x | x0nq_cover_good k k0 hq N q v red sp x},
              prod_group
               (curve_pic0
                 (subfield_generated (x0_function_field k N)
                    (IMAGE (laurent_const k o red) v),x0_function_field k N)
                 I)
               (curve_pic0
                 (subfield_generated (x0_function_field k N)
                    (IMAGE (laurent_const k o red) v),x0_function_field k N)
                 I))
             (x0nq_cover_pair k k0 hq N q v red sp mm xs)`,
  let lemma = prove
   (`!G1 G2 (f:A->B).
        group_homomorphism(G1,G2) f
        ==> !G3 (g:B->C) h.
              group_homomorphism(G2,G3) g /\ (!x. h x = g(f x))
              ==> group_homomorphism(G1,G3) h`,
    REPEAT STRIP_TAC THEN SUBGOAL_THEN `(h:A->C) = g o (f:A->B)` SUBST1_TAC
    THENL [ASM_REWRITE_TAC[FUN_EQ_THM; o_THM];
           ASM_MESON_TAC[GROUP_HOMOMORPHISM_COMPOSE]]) in
  REPEAT GEN_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  REWRITE_TAC[x0nq_cover_good; jzero] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "cov" (ACCEPT_TAC o MATCH_MP CURVE_COVER_GOOD_CLASS_SUBGROUP);
    USE_THEN "cov" (ACCEPT_TAC o MATCH_MP CURVE_COVER_GOOD_TORSION_SUBGROUP);
    USE_THEN "cov" (fun cov -> MATCH_MP_TAC(MATCH_MP lemma
      (MATCH_MP CURVE_COVER_SP_HOMOMORPHISM cov))) THEN
    W(fun (asl,w) ->
      let hom = lhand(snd(dest_exists w)) in
      let g2 = fst(dest_pair(rand(rator hom))) in
      EXISTS_TAC(list_mk_icomb "curve_glued_to_pic0_pair"
                  (snd(strip_comb g2)))) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_GLUED_TO_PIC0_PAIR_HOMOMORPHISM THEN
      REWRITE_TAC[FINITE_CURVE_COVER_NODES] THEN
      USE_THEN "cov" (fun cov -> REWRITE_TAC
       [MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS cov;
        MATCH_MP CURVE_COVER_NODES_PLACES cov]);
      REWRITE_TAC[x0nq_cover_pair]]]);;

(* ========================================================================= *)
(* THE FINITE PART AND THE HECKE ALGEBRA.                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For n prime to q a class of fin n is a good class of J_0(N q) killed by   *)
(* n (the unit of the Hecke algebra acts as the identity).                   *)
(* ------------------------------------------------------------------------- *)

let X0NQ_FIN_GOOD = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> !n x. coprime(n,q) /\ x IN x0nq_fin k k0 hq N q v red sp n
                  ==> x IN group_carrier(jzero k0 hq (N * q)) /\
                      x0nq_cover_good k k0 hq N q v red sp x /\
                      group_pow (jzero k0 hq (N * q)) x n =
                      group_id(jzero k0 hq (N * q))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  X0NQ_HECKE_FACTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[x0nq_fin] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 hecke_alg`) THEN
  REWRITE_TAC[RING_1] THEN
  USE_THEN "md" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL th]));;

(* ------------------------------------------------------------------------- *)
(* The Hecke algebra maps fin n into itself.                                 *)
(* ------------------------------------------------------------------------- *)

let X0NQ_FIN_HECKE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> !n t x. t IN ring_carrier hecke_alg /\
                    x IN x0nq_fin k k0 hq N q v red sp n
                    ==> hecke_module_bar k0 hq (N * q) t x IN
                        x0nq_fin k k0 hq N q v red sp n`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  X0NQ_HECKE_FACTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[x0nq_fin] THEN
  COND_CASES_TAC THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN STRIP_TAC THENL
   [USE_THEN "md" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]) THEN
    GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "md" (fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th)]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL];
    ASM_REWRITE_TAC[] THEN
    USE_THEN "md" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_ID th])]);;

(* ------------------------------------------------------------------------- *)
(* toric n and fin n are subgroups of J_0(N q), and toric n lies in fin n.   *)
(* (fin n: the good classes killed by n are a subgroup and the Hecke         *)
(* algebra acts by group homomorphisms; toric n: the part of fin n in the    *)
(* kernel of the pair map, a homomorphism on the good classes.)              *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TORIC_FIN_SUBGROUPS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> !n. x0nq_toric k k0 hq N q v red sp mm xs n subgroup_of
                jzero k0 hq (N * q) /\
                x0nq_fin k k0 hq N q v red sp n subgroup_of
                jzero k0 hq (N * q) /\
                x0nq_toric k k0 hq N q v red sp mm xs n SUBSET
                x0nq_fin k k0 hq N q v red sp n`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  X0NQ_HECKE_FACTS_TAC THEN
  USE_THEN "set" (MP_TAC o MATCH_MP X0NQ_COVER_GOOD_FACTS) THEN
  INTRO_TAC "gs ts ph" THEN
  USE_THEN "set" (LABEL_TAC "fg" o MATCH_MP X0NQ_FIN_GOOD) THEN
  GEN_TAC THEN
  SUBGOAL_THEN
   `x0nq_fin (k:A ring) (k0:B ring) hq N q v red sp n subgroup_of
    jzero k0 hq (N * q)`
  (LABEL_TAC "fs") THENL
   [REWRITE_TAC[x0nq_fin] THEN COND_CASES_TAC THEN
    REWRITE_TAC[TRIVIAL_SUBGROUP_OF] THEN
    USE_THEN "ts" (MP_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "md" (fun th -> ASM_SIMP_TAC
     [GROUP_ID; GROUP_INV; GROUP_MUL; MATCH_MP MODULE_SMUL_ID th;
      MATCH_MP MODULE_SMUL_INV th; MATCH_MP MODULE_SMUL_MUL th]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[x0nq_toric] THEN COND_CASES_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[TRIVIAL_SUBGROUP_OF; SING_SUBSET] THEN
    USE_THEN "fs" (fun th -> MESON_TAC[th; subgroup_of])] THEN
  CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  USE_THEN "ph" (MP_TAC o MATCH_MP SUBGROUP_OF_SUBGROUP_GENERATED_REV o
                 MATCH_MP SUBGROUP_GROUP_KERNEL) THEN
  USE_THEN "gs" (fun th -> REWRITE_TAC
   [group_kernel; MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th;
    PROD_GROUP]) THEN
  USE_THEN "fs" MP_TAC THEN
  USE_THEN "fg" (MP_TAC o SPEC `n:num`) THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN REPEAT DISCH_TAC THEN
  REPEAT CONJ_TAC THEN ASM_SMT_TAC[]);;

(* ========================================================================= *)
(* THE INERTIA GROUP.                                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The inertia group at (v,m) fixes every class of fin n: for n prime to q   *)
(* a good class killed by n is fixed (X0NQ_INERTIA_TORSION_FIXED).           *)
(* ------------------------------------------------------------------------- *)

let X0NQ_FIN_INERTIA_FIXED = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> !n x sg.
              x IN x0nq_fin k k0 hq N q v red sp n /\
              sg IN group_carrier
                     (inertia_group (rational_field,k0) hq
                        (subring_generated k0 v) m)
              ==> IMAGE (frag_extend (frag_of o
                    IMAGE (laurent_coeffmap (k0,k0) sg))) x = x`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  X0NQ_HECKE_FACTS_TAC THEN
  USE_THEN "set" (LABEL_TAC "fg" o MATCH_MP X0NQ_FIN_GOOD) THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `coprime(n:num,q)` THENL
   [STRIP_TAC THEN USE_THEN "fg" (fun th -> MP_TAC(SPEC_ALL th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[x0nq_cover_good; jzero] THEN
    STRIP_TAC THEN USE_THEN "set" MP_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
    MG_X8_SPECL_TAC
     [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
      Xv "abv"; Xv "sp"; Xv "sppic"; Xv "k"; Xv "red"; Xv "redbar";
      Xv "iota"; Xv "w1"; Xv "r1"; Xv "w2"; Xv "r2"; Xv "mm"; Xv "adom";
      Xv "t1"; Xv "t2"; Xv "qe"; Xv "wd"; Xv "xs"; Xv "sg"; Xv "n";
      Xv "x"] X0NQ_INERTIA_TORSION_FIXED THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
    REWRITE_TAC[x0nq_fin] THEN ASM_REWRITE_TAC[IN_SING] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "gh" (MP_TAC o SPEC `sg:B->B`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[group_homomorphism]]]);;

(* ------------------------------------------------------------------------- *)
(* For n prime to q, sg in the inertia group and a class x killed by n the   *)
(* class sg x / x is good, killed by n, and its specialization has the       *)
(* trivial pair of classes of the residue curve                              *)
(* (X0NQ_INERTIA_TORSION_MONODROMY in the notions of the setting).           *)
(* ------------------------------------------------------------------------- *)

let X0NQ_MONODROMY_GOOD = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> !n sg x.
              coprime(n,q) /\
              sg IN group_carrier
                     (inertia_group (rational_field,k0) hq
                        (subring_generated k0 v) m) /\
              x IN group_carrier(jzero k0 hq (N * q)) /\
              group_pow (jzero k0 hq (N * q)) x n =
              group_id(jzero k0 hq (N * q))
              ==> x0nq_cover_good k k0 hq N q v red sp
                    (group_div (jzero k0 hq (N * q))
                      (IMAGE (frag_extend (frag_of o
                         IMAGE (laurent_coeffmap (k0,k0) sg))) x) x) /\
                  group_pow (jzero k0 hq (N * q))
                    (group_div (jzero k0 hq (N * q))
                      (IMAGE (frag_extend (frag_of o
                         IMAGE (laurent_coeffmap (k0,k0) sg))) x) x) n =
                  group_id(jzero k0 hq (N * q)) /\
                  x0nq_cover_pair k k0 hq N q v red sp mm xs
                    (group_div (jzero k0 hq (N * q))
                      (IMAGE (frag_extend (frag_of o
                         IMAGE (laurent_coeffmap (k0,k0) sg))) x) x) =
                  (group_id
                    (curve_pic0
                      (subfield_generated (x0_function_field k N)
                         (IMAGE (laurent_const k o red) v),
                       x0_function_field k N) I),
                   group_id
                    (curve_pic0
                      (subfield_generated (x0_function_field k N)
                         (IMAGE (laurent_const k o red) v),
                       x0_function_field k N) I))`,
  REPEAT GEN_TAC THEN X0NQ_JOIN_SETTING_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[x0nq_cover_good; x0nq_cover_pair; jzero] THEN STRIP_TAC THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "abv"; Xv "sp"; Xv "sppic"; Xv "k"; Xv "red"; Xv "redbar";
    Xv "iota"; Xv "w1"; Xv "r1"; Xv "w2"; Xv "r2"; Xv "mm"; Xv "adom";
    Xv "t1"; Xv "t2"; Xv "qe"; Xv "wd"; Xv "xs"; Xv "sg"; Xv "n";
    Xv "x"] X0NQ_INERTIA_TORSION_MONODROMY THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* For n prime to q, sg in the inertia group and a class x of J_0(N q)       *)
(* killed by n, the class sg x / x lies in toric n: t (sg x / x) =           *)
(* sg (t x) / t x for every t of the Hecke algebra.                          *)
(* ------------------------------------------------------------------------- *)

let X0NQ_INERTIA_MONODROMY_TORIC = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> !n sg x.
              coprime(n,q) /\
              sg IN group_carrier
                     (inertia_group (rational_field,k0) hq
                        (subring_generated k0 v) m) /\
              x IN group_carrier(jzero k0 hq (N * q)) /\
              group_pow (jzero k0 hq (N * q)) x n =
              group_id(jzero k0 hq (N * q))
              ==> group_mul (jzero k0 hq (N * q))
                    (IMAGE (frag_extend (frag_of o
                       IMAGE (laurent_coeffmap (k0,k0) sg))) x)
                    (group_inv (jzero k0 hq (N * q)) x) IN
                  x0nq_toric k k0 hq N q v red sp mm xs n`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  X0NQ_HECKE_FACTS_TAC THEN
  USE_THEN "set" (LABEL_TAC "mo" o MATCH_MP X0NQ_MONODROMY_GOOD) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[x0nq_toric; x0nq_fin; IN_ELIM_THM; GSYM group_div] THEN
  SUBGOAL_THEN
   `sg IN group_carrier(galois_group (rational_field,k0) (hq:real->B))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k0:B ring,k0) sg)))
          x IN group_carrier(jzero k0 hq (N * q))`
  ASSUME_TAC THENL
   [USE_THEN "gh" (MP_TAC o SPEC `sg:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
    GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "md" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_DIV th]) THEN
    USE_THEN "gc" (MG_X8_SPECL_TAC [Xv "sg"; Xv "t"; Xv "x"]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "mo" (MG_X8_SPECL_TAC
     [Xv "n"; Xv "sg";
      Xf("hecke_module_bar",
         [Xv "k0"; Xv "hq"; Xt `(N:num) * q`; Xv "t"; Xv "x"])]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "md" (fun th -> ASM_SIMP_TAC
       [MATCH_MP MODULE_SMUL th; GSYM(MATCH_MP MODULE_SMUL_POW th);
        MATCH_MP MODULE_SMUL_ID th]);
      SIMP_TAC[]];
    USE_THEN "mo" (MG_X8_SPECL_TAC [Xv "n"; Xv "sg"; Xv "x"]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* There is c, not 0, such that x^c lies in fin n for every class x of       *)
(* J_0(N q) killed by n, n prime to q, and fixed by the inertia group: with  *)
(* x every t x is killed by n and fixed, and t (x^c) = (t x)^c.              *)
(* ------------------------------------------------------------------------- *)

let X0NQ_FIXED_TORSION_POW_FIN = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> ?c. ~(c = 0) /\
                !n x. coprime(n,q) /\
                      x IN group_carrier(jzero k0 hq (N * q)) /\
                      group_pow (jzero k0 hq (N * q)) x n =
                      group_id(jzero k0 hq (N * q)) /\
                      (!sg. sg IN group_carrier
                                   (inertia_group (rational_field,k0) hq
                                      (subring_generated k0 v) m)
                            ==> IMAGE (frag_extend (frag_of o
                                  IMAGE (laurent_coeffmap (k0,k0) sg))) x = x)
                      ==> group_pow (jzero k0 hq (N * q)) x c IN
                          x0nq_fin k k0 hq N q v red sp n`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  X0NQ_HECKE_FACTS_TAC THEN
  USE_THEN "set" (MP_TAC o MATCH_MP X0NQ_FIXED_TORSION_POW_GOOD) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pg")) THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[x0nq_fin; IN_ELIM_THM] THEN ASM_SIMP_TAC[GROUP_POW] THEN
  GEN_TAC THEN DISCH_TAC THEN
  USE_THEN "md" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_POW th]) THEN
  USE_THEN "pg" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [USE_THEN "md" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]);
    USE_THEN "md" (fun th -> ASM_SIMP_TAC
     [GSYM(MATCH_MP MODULE_SMUL_POW th); MATCH_MP MODULE_SMUL_ID th]);
    GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[]]);;

the_interface := mg_x0inst_parts_saved_interface;;
type_invention_error := mg_x0inst_parts_saved_tie;;
