(* ========================================================================= *)
(* THE SIZE OF THE GOOD CLASSES IN THE EISENSTEIN PART OF THE TORSION OF     *)
(* J_0(p) AND IN ITS PARTNER UNDER THE WEIL PAIRING.                         *)
(*                                                                           *)
(* Let k be an algebraic closure of the rationals, J = jzero k h p with the  *)
(* action hecke_module_bar k h p of hecke_alg, p and q primes, q other than  *)
(* p, n = q^m, (vp,mp) a valuation ring of k with its maximal ideal over p.  *)
(* Write J[n] for the classes killed by n, t_s for the operator T_s -        *)
(* eisenstein_system p s, W = jzero_eisenstein_part k h p {p,q} n for the    *)
(* classes of J[n] killed by all products of some number of operators t_s,   *)
(* s a prime other than p and q, W' = jzero_eisenstein_dual_part k h p {p,q} *)
(* n for its partner under the Weil pairing, and D =                         *)
(* jzero_inertia_divisible k h p (vp,mp) q (FLT/mg_eisenstein_part.ml).      *)
(* The file proves                                                           *)
(*      CARD W <= CARD (W INTER D) * CARD (W' INTER D)       (X0GOOD_SIZE).  *)
(* The proof: some a in hecke_alg maps J[n] into W and is the identity on W  *)
(* (JZERO_EISENSTEIN_PROJECTOR of FLT/mg_eisenstein_kummer_base.ml),         *)
(* and one number d serves all of W: every product of d operators t_s kills  *)
(* W (MODULE_ITLIST_SMUL_UNIFORM of FLT/                                     *)
(* mg_eisenstein_kummer_fitting.ml), so it maps J[n] into the kernel of a:   *)
(* X0GOOD_EISENSTEIN_PROJECTOR. The action of a commutes with the            *)
(* automorphisms of k, so it maps D to itself:                               *)
(* X0GOOD_HECKE_INERTIA_DIVISIBLE. A class of J[n] that is orthogonal to the *)
(* kernel of a on J[n] is orthogonal to the image of J[n] under every        *)
(* product of d operators, for every pairing of the level n, so it lies in   *)
(* W': X0GOOD_ORTHOGONAL_EISENSTEIN_DUAL. The function field of X_0(p) is a  *)
(* covering by two charts at (vp,mp) with a residue curve of genus 0, and on *)
(* J[n] the classes of D are the good classes of the covering (X0GOOD_COVER  *)
(* of FLT/mg_x0good_cover.ml); CURVE_COVER_GOOD_TORSION_IDEMPOTENT_CARD      *)
(* of FLT/mg_cover_isotropy_size.ml, for the idempotent endomorphism a       *)
(* of J[n], then says that the good classes of W times the good classes      *)
(* orthogonal to the kernel of a are as many as the classes of W.            *)
(* Section 1: a product of operators of a module maps a submodule to itself  *)
(* and commutes with every scalar.                                           *)
(* Numeral priority: int, real, num from the bottom (num on top), pinned     *)
(* after the needs lines; the interface is restored at the end.              *)
(* ========================================================================= *)

let mg_x0good_size_saved_tie = !type_invention_error;;
(* The needs lines. The first, the fourth and the last name the files whose  *)
(* theorems are used; the second and the third read six files of the chain   *)
(* of the fourth under the orders of the numeral priorities of its own load; *)
(* the lines behind the fourth, with the priority calls, load the files      *)
(* under FLT/mg_eisenstein_kummer_base.ml that the lines above have not      *)
(* read, each under an order of the numeral priorities under which a file    *)
(* reads it in its own load.                                                 *)
type_invention_error := false;;
needs "FLT/mg_x0good_cover.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
needs "FLT/reducedtorsionbound2.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/mg_cover_isotropy_size.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "100/perfect.ml";;
type_invention_error := false;;
needs "100/sqrt.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "100/fourier.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "Library/multiplicative.ml";;
type_invention_error := false;;
needs "FLT/jonefinite.ml";;
type_invention_error := false;;
needs "FLT/jonehecke.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/jonetorsion.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "FLT/mg_ribet_lib.ml";;
type_invention_error := false;;
needs "FLT/jzeromtorsionlevel.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/eisquotient.ml";;
type_invention_error := false;;
needs "FLT/rds_residual.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/ecresmodexit.ml";;
type_invention_error := false;;
needs "FLT/mg_eisenstein_kummer_base.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_torsion.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_one.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_x0good_group.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_ribet_jzero.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_base.ml";;
type_invention_error := false;;
prioritize_complex();; prioritize_int();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_x0inst_orbits.ml";;

let mg_x0good_size_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. A product of operators c s, s with P s, of a module is the action of   *)
(* one ring element (MODULE_ITLIST_SMUL); so it maps a submodule to itself   *)
(* and commutes with the action of every ring element.                       *)
(* ========================================================================= *)

let MODULE_ITLIST_SMUL_IN_SUBMODULE = prove
 (`!r G (e:A->B->B) (c:C->A) P u l x.
        module r (G,e) /\ (!s. P s ==> c s IN ring_carrier r) /\
        submodule r (G,e) u /\ ALL P l /\ x IN u
        ==> ITLIST (\s y. e (c s) y) l x IN u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `c:C->A`; `P:C->bool`]
    MODULE_ITLIST_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `l:C list`) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ITLIST (\s a. ring_mul r ((c:C->A) s) a) l (ring_1 r)`,`b:A`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [submodule]) THEN
  ASM_REWRITE_TAC[]);;

let MODULE_ITLIST_SMUL_SYM = prove
 (`!r G (e:A->B->B) (c:C->A) P a l x.
        module r (G,e) /\ (!s. P s ==> c s IN ring_carrier r) /\
        a IN ring_carrier r /\ ALL P l /\ x IN group_carrier G
        ==> e a (ITLIST (\s y. e (c s) y) l x) =
            ITLIST (\s y. e (c s) y) l (e a x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `c:C->A`; `P:C->bool`]
    MODULE_ITLIST_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `l:C list`) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ITLIST (\s a. ring_mul r ((c:C->A) s) a) l (ring_1 r)`,`b:A`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(e:A->B->B) a x IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(fun th ->
    MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 2. THE PROJECTOR OF J[n] ONTO ITS EISENSTEIN PART, WITH ONE LENGTH.       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For n not 0 and a set S0 of primes there are an element a of hecke_alg    *)
(* and a number d such that a maps J[n] into the Eisenstein part W of J[n]   *)
(* away from S0, a x = x for x in W, and every product of d operators t_s, s *)
(* a prime outside S0, maps J[n] into the classes of J[n] that a kills. (So  *)
(* a is idempotent on J[n] and W is the set of the classes of J[n] that a    *)
(* fixes.) The element a is that of JZERO_EISENSTEIN_PROJECTOR; W is finite, *)
(* so one number d serves all its classes (MODULE_ITLIST_SMUL_UNIFORM), and  *)
(* a commutes with the products.                                             *)
(* ------------------------------------------------------------------------- *)

let X0GOOD_EISENSTEIN_PROJECTOR =
  let inst l th =
    CONV_RULE(DEPTH_CONV BETA_CONV)
     (ISPECL ([`hecke_alg`; `jzero (k:A ring) (h:real->A) p`;
               `hecke_module_bar (k:A ring) (h:real->A) p`;
               `\s. ring_sub hecke_alg (hecke_gen s)
                      (ring_of_int hecke_alg (eisenstein_system p s))`;
               `\s. prime s /\ ~(s IN (S0:num->bool))`] @ l) th)
  and ut = `{x | x IN group_carrier (jzero (k:A ring) (h:real->A) p) /\
                 group_pow (jzero k h p) x n = group_id (jzero k h p)}` in
  prove
   (`!(k:A ring) (h:real->A) p S0 n.
       algebraically_closed_field k /\ ring_char k = 0 /\
       galois_extension(subfield_generated k {},k) I /\
       ring_homomorphism (rational_field,k) h /\ ~(p = 0) /\ ~(n = 0)
       ==> ?a d.
             a IN ring_carrier hecke_alg /\
             (!x. x IN group_carrier (jzero k h p) /\
                  group_pow (jzero k h p) x n = group_id (jzero k h p)
                  ==> hecke_module_bar k h p a x IN
                      jzero_eisenstein_part k h p S0 n) /\
             (!x. x IN jzero_eisenstein_part k h p S0 n
                  ==> hecke_module_bar k h p a x = x) /\
             (!l x. ALL (\s. prime s /\ ~(s IN S0)) l /\ LENGTH l = d /\
                    x IN group_carrier (jzero k h p) /\
                    group_pow (jzero k h p) x n = group_id (jzero k h p)
                    ==> ITLIST (\s y. hecke_module_bar k h p
                                       (ring_sub hecke_alg (hecke_gen s)
                                         (ring_of_int hecke_alg
                                           (eisenstein_system p s))) y)
                               l x IN group_carrier (jzero k h p) /\
                        group_pow (jzero k h p)
                         (ITLIST (\s y. hecke_module_bar k h p
                                         (ring_sub hecke_alg (hecke_gen s)
                                           (ring_of_int hecke_alg
                                             (eisenstein_system p s))) y)
                                 l x) n = group_id (jzero k h p) /\
                        hecke_module_bar k h p a
                         (ITLIST (\s y. hecke_module_bar k h p
                                         (ring_sub hecke_alg (hecke_gen s)
                                           (ring_of_int hecke_alg
                                             (eisenstein_system p s))) y)
                                 l x) = group_id (jzero k h p))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
      JZERO_EISENSTEIN_SETTING) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!s. prime s /\ ~(s IN (S0:num->bool))
          ==> ring_sub hecke_alg (hecke_gen s)
                (ring_of_int hecke_alg (eisenstein_system p s)) IN
              ring_carrier hecke_alg`
    ASSUME_TAC THENL [SIMP_TAC[JZERO_EISENSTEIN_OPERATOR]; ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_conj(mk_comb(`submodule hecke_alg
                        (jzero (k:A ring) (h:real->A) p,
                         hecke_module_bar k h p)`,ut),
              mk_comb(`FINITE:(mg_jzero_class->bool)->bool`,ut)))
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SUBMODULE_GROUP_POW_EQ_ID; JZERO_TORSION_FINITE];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `p:num`; `S0:num->bool`; `n:num`; `0`]
     JZERO_EISENSTEIN_PROJECTOR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:(num->num)->int`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "c1")
       (LABEL_TAC "c2" o CONJUNCT1)))) THEN
    MP_TAC(inst [`jzero_eisenstein_part (k:A ring) (h:real->A) p S0 n`]
      MODULE_ITLIST_SMUL_UNIFORM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC ut THEN
        ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        SIMP_TAC[IN_JZERO_EISENSTEIN_PART];
        SIMP_TAC[IN_JZERO_EISENSTEIN_PART]];
      DISCH_THEN(X_CHOOSE_THEN `d:num` (LABEL_TAC "len"))] THEN
    MAP_EVERY EXISTS_TAC [`a:(num->num)->int`; `d:num`] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "c1" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "c2" ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`l:num list`; `x:mg_jzero_class`] THEN
    STRIP_TAC THEN
    MP_TAC(inst [ut; `l:num list`; `x:mg_jzero_class`]
      MODULE_ITLIST_SMUL_IN_SUBMODULE) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(inst [`a:(num->num)->int`; `l:num list`; `x:mg_jzero_class`]
      MODULE_ITLIST_SMUL_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "len" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "c1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 3. THE HECKE ACTION AND THE DIVISIBLE CLASSES.                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Every element a of hecke_alg maps jzero_inertia_divisible k h p (v,m) q   *)
(* to itself: if x is the q^j-th power of a class y fixed by the inertia     *)
(* group, then a x is the q^j-th power of a y, which the inertia group fixes *)
(* because the Hecke action commutes with the automorphisms of k (the last   *)
(* clause of JZERO_GALOIS_HECKE_CLAUSES).                                    *)
(* ------------------------------------------------------------------------- *)

let X0GOOD_HECKE_INERTIA_DIVISIBLE = prove
 (`!(k:A ring) (h:real->A) p v m q a x.
     field k /\ ring_homomorphism (rational_field,k) h /\
     a IN ring_carrier hecke_alg /\
     x IN jzero_inertia_divisible k h p (v,m) q
     ==> hecke_module_bar k h p a x IN
         jzero_inertia_divisible k h p (v,m) q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_JZERO_INERTIA_DIVISIBLE] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_GALOIS_HECKE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "mod" (CONJUNCT1 th) THEN
    LABEL_TAC "comm" (last(CONJUNCTS th))) THEN
  CONJ_TAC THENL
   [USE_THEN "mod" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `y:mg_jzero_class` STRIP_ASSUME_TAC o
    SPEC `j:num`) THEN
  EXISTS_TAC `hecke_module_bar (k:A ring) (h:real->A) p a y` THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "mod" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `b:A->A` THEN DISCH_TAC THEN
    USE_THEN "comm" (MP_TAC o SPECL
     [`b:A->A`; `a:(num->num)->int`; `y:mg_jzero_class`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
      SPEC_TAC(`b:A->A`,`b:A->A`) THEN
      REWRITE_TAC[GSYM SUBSET; inertia_group;
                  GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    CONV_TAC SYM_CONV THEN
    USE_THEN "mod" (fun th ->
      MATCH_MP_TAC(MATCH_MP MODULE_SMUL_POW th)) THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* 4. THE PARTNER OF THE EISENSTEIN PART.                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let e be a divisorial Weil pairing of the level n, ep a map and d a       *)
(* number such that every product of d operators t_s, s a prime outside S0,  *)
(* maps J[n] into the classes of J[n] that ep maps to 1. A class y of J[n]   *)
(* that is orthogonal to all classes of J[n] that ep maps to 1 lies in the   *)
(* partner of the Eisenstein part: e y z = 1 exactly when e z y = 1          *)
(* (CURVE_DIVISORIAL_WEIL_PAIRING_SWAP_EQ_1), and two pairings of one level  *)
(* agree on J[n] (CURVE_DIVISORIAL_WEIL_PAIRING_UNIQUE).                     *)
(* ------------------------------------------------------------------------- *)

let X0GOOD_ORTHOGONAL_EISENSTEIN_DUAL =
  let pil =
   `ITLIST (\s y. hecke_module_bar (k:A ring) (h:real->A) p
                   (ring_sub hecke_alg (hecke_gen s)
                     (ring_of_int hecke_alg (eisenstein_system p s))) y)
           l (x:mg_jzero_class)`
  and mfb = `modular_function_field_bar (k:A ring) (h:real->A) p`
  and e1t = `e:mg_jzero_class->mg_jzero_class->A`
  and e2t = `e':mg_jzero_class->mg_jzero_class->A` in
  prove
   (`!(k:A ring) (h:real->A) p S0 n e ep d y.
       field_extension (k,modular_function_field_bar k h p)
                       (laurent_const k) /\
       curve_divisorial_weil_pairing
         (k,modular_function_field_bar k h p) (laurent_const k) n e /\
       (!l x. ALL (\s. prime s /\ ~(s IN S0)) l /\ LENGTH l = d /\
              x IN group_carrier (jzero k h p) /\
              group_pow (jzero k h p) x n = group_id (jzero k h p)
              ==> ITLIST (\s y. hecke_module_bar k h p
                                 (ring_sub hecke_alg (hecke_gen s)
                                   (ring_of_int hecke_alg
                                     (eisenstein_system p s))) y)
                         l x IN group_carrier (jzero k h p) /\
                  group_pow (jzero k h p)
                   (ITLIST (\s y. hecke_module_bar k h p
                                   (ring_sub hecke_alg (hecke_gen s)
                                     (ring_of_int hecke_alg
                                       (eisenstein_system p s))) y)
                           l x) n = group_id (jzero k h p) /\
                  ep (ITLIST (\s y. hecke_module_bar k h p
                                     (ring_sub hecke_alg (hecke_gen s)
                                       (ring_of_int hecke_alg
                                         (eisenstein_system p s))) y)
                             l x) = group_id (jzero k h p)) /\
       y IN group_carrier (jzero k h p) /\
       group_pow (jzero k h p) y n = group_id (jzero k h p) /\
       (!x. x IN group_carrier (jzero k h p) /\
            group_pow (jzero k h p) x n = group_id (jzero k h p) /\
            ep x = group_id (jzero k h p)
            ==> e x y = ring_1 k)
       ==> y IN jzero_eisenstein_dual_part k h p S0 n`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "c3") (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "orth")))))) THEN
    REWRITE_TAC[IN_JZERO_EISENSTEIN_DUAL_PART] THEN
    REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    EXISTS_TAC `d:num` THEN
    MAP_EVERY X_GEN_TAC [`l:num list`; `x:mg_jzero_class`; e2t] THEN
    STRIP_TAC THEN
    USE_THEN "c3" (MP_TAC o SPECL [`l:num list`; `x:mg_jzero_class`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SPEC_TAC(pil,`z:mg_jzero_class`) THEN X_GEN_TAC `z:mg_jzero_class` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; mfb; `laurent_const (k:A ring)`; `n:num`; e2t; e1t;
      `y:mg_jzero_class`; `z:mg_jzero_class`]
     CURVE_DIVISORIAL_WEIL_PAIRING_UNIQUE) THEN
    ASM_REWRITE_TAC[GSYM jzero] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; mfb; `laurent_const (k:A ring)`; `n:num`; e1t;
      `z:mg_jzero_class`; `y:mg_jzero_class`]
     CURVE_DIVISORIAL_WEIL_PAIRING_SWAP_EQ_1) THEN
    ASM_REWRITE_TAC[GSYM jzero] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "orth" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 5. THE SIZE.                                                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* CARD W <= CARD (W INTER D) * CARD (W' INTER D). With the covering of      *)
(* X0GOOD_COVER, a pairing e of the level n = q^m                            *)
(* (CURVE_DIVISORIAL_WEIL_PAIRING_EXISTS_CHAR_ZERO, in the setting           *)
(* CURVE_COVER_WEIL_SETTING) and the element a of                            *)
(* X0GOOD_EISENSTEIN_PROJECTOR, CURVE_COVER_GOOD_TORSION_IDEMPOTENT_CARD     *)
(* says CARD A1 * CARD A2 = CARD A3 for A3 the classes of J[n] fixed by a,   *)
(* A1 the good ones among them and A2 the good classes of J[n] orthogonal to *)
(* the kernel of a. Here A3 = W, A1 = W INTER D (on J[n] the good classes    *)
(* are those of D) and A2 lies in W' INTER D, which is finite. The terms     *)
(* cov_vars (the data of the covering, its number of annuli written mc) and  *)
(* gp (the good classes of the covering) are read off the statement.         *)
(* ------------------------------------------------------------------------- *)

let X0GOOD_SIZE =
  let cov_body =
    snd(dest_imp(snd(strip_forall(concl X0GOOD_COVER)))) in
  let cov_vars =
    map (fun v -> if fst(dest_var v) = "m" then mk_var("mc",type_of v) else v)
        (fst(strip_exists cov_body))
  and gp =
    let b1 = last(conjuncts(snd(strip_exists cov_body))) in
    rator(rand(snd(dest_imp(snd(strip_forall b1)))))
  and mfb = `modular_function_field_bar (k:A ring) (h:real->A) p`
  and lc = `laurent_const (k:A ring)`
  and hma = `hecke_module_bar (k:A ring) (h:real->A) p a`
  and et = `e:mg_jzero_class->mg_jzero_class->A`
  and xt = `x:mg_jzero_class`
  and wt = `jzero_eisenstein_part (k:A ring) (h:real->A) p {p,q} (q EXP m)`
  and wpt =
    `jzero_eisenstein_dual_part (k:A ring) (h:real->A) p {p,q} (q EXP m)`
  and gt = `jzero_inertia_divisible (k:A ring) (h:real->A) p (vp,mp) q`
  and ut =
    `{x | x IN group_carrier (jzero (k:A ring) (h:real->A) p) /\
          group_pow (jzero k h p) x (q EXP m) = group_id (jzero k h p)}`
  and tors =
    `group_pow (jzero (k:A ring) (h:real->A) p) x (q EXP m) =
     group_id (jzero k h p)`
  and fin = `FINITE:(mg_jzero_class->bool)->bool`
  and inter =
    `(INTER):(mg_jzero_class->bool)->(mg_jzero_class->bool)->
             mg_jzero_class->bool`
  and subs = `(SUBSET):(mg_jzero_class->bool)->(mg_jzero_class->bool)->bool` in
  prove
   (`!(k:A ring) (h:real->A) p q vp mp m.
       algebraically_closed_field k /\ ring_char k = 0 /\
       galois_extension(subfield_generated k {},k) I /\
       ring_homomorphism (rational_field,k) h /\
       prime p /\ prime q /\ ~(q = p) /\ q divides p - 1 /\
       valuation_lies_over k (vp,mp) p
       ==> CARD(jzero_eisenstein_part k h p {p,q} (q EXP m)) <=
           CARD(jzero_eisenstein_part k h p {p,q} (q EXP m) INTER
                jzero_inertia_divisible k h p (vp,mp) q) *
           CARD(jzero_eisenstein_dual_part k h p {p,q} (q EXP m) INTER
                jzero_inertia_divisible k h p (vp,mp) q)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 0) /\ ~(q EXP m = 0)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_NZ; EXP_EQ_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
      JZERO_EISENSTEIN_SETTING) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      let c = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC [el 0 c; el 1 c] THEN LABEL_TAC "mod" (el 2 c)) THEN
    (* The covering, the pairing, the projector. *)
    MP_TAC(SPECL [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `vp:A->bool`;
                  `mp:A->bool`] X0GOOD_COVER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC cov_vars THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cov") (CONJUNCTS_THEN2
     (LABEL_TAC "gen") (CONJUNCTS_THEN2 (LABEL_TAC "ig") (CONJUNCTS_THEN2
       (LABEL_TAC "fx") (CONJUNCTS_THEN2 (LABEL_TAC "qnz")
         (LABEL_TAC "b1")))))) THEN
    USE_THEN "cov" (LABEL_TAC "gin" o REWRITE_RULE[GSYM jzero] o
      MATCH_MP CURVE_COVER_GOOD_CLASS_IN_PIC0) THEN
    MP_TAC(ISPECL ([`k:A ring`; mfb; lc] @ butlast cov_vars)
      CURVE_COVER_WEIL_SETTING) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      let c = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC [el 2 c; el 3 c; el 4 c]) THEN
    MP_TAC(ISPECL [`k:A ring`; mfb; lc; `q EXP m`]
      CURVE_DIVISORIAL_WEIL_PAIRING_EXISTS_CHAR_ZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN et (LABEL_TAC "pair")) THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `{p:num,q}`; `q EXP m`]
      X0GOOD_EISENSTEIN_PROJECTOR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:(num->num)->int` (X_CHOOSE_THEN `d:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "c1")
       (CONJUNCTS_THEN2 (LABEL_TAC "c2") (LABEL_TAC "c3")))))) THEN
    (* J[n] is a finite submodule. *)
    MP_TAC(ISPECL [`hecke_alg`; `jzero (k:A ring) (h:real->A) p`;
                   `hecke_module_bar (k:A ring) (h:real->A) p`; `q EXP m`]
      SUBMODULE_GROUP_POW_EQ_ID) THEN
    ANTS_TAC THENL [USE_THEN "mod" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[submodule; IN_ELIM_THM] THEN
    DISCH_THEN(LABEL_TAC "stab" o CONJUNCT2) THEN
    SUBGOAL_THEN (mk_comb(fin,ut)) (LABEL_TAC "fin") THENL
     [MATCH_MP_TAC JZERO_TORSION_FINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN (mk_comb(fin,mk_binop inter wpt gt)) (LABEL_TAC "finp") THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC ut THEN
      CONJ_TAC THENL [USE_THEN "fin" ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM;
                  IN_JZERO_EISENSTEIN_DUAL_PART] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    (* The endomorphism of J[n] given by a. *)
    SUBGOAL_THEN
     `!x. x IN group_carrier (jzero (k:A ring) (h:real->A) p) /\
          group_pow (jzero k h p) x (q EXP m) = group_id (jzero k h p)
          ==> hecke_module_bar k h p a x IN group_carrier (jzero k h p) /\
              group_pow (jzero k h p) (hecke_module_bar k h p a x)
                        (q EXP m) = group_id (jzero k h p) /\
              hecke_module_bar k h p a (hecke_module_bar k h p a x) =
              hecke_module_bar k h p a x`
    (LABEL_TAC "ep1") THENL
     [X_GEN_TAC xt THEN STRIP_TAC THEN
      USE_THEN "stab" (MP_TAC o SPECL [`a:(num->num)->int`; xt]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "c2" MATCH_MP_TAC THEN USE_THEN "c1" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. x IN group_carrier (jzero (k:A ring) (h:real->A) p) /\
            group_pow (jzero k h p) x (q EXP m) = group_id (jzero k h p) /\
            y IN group_carrier (jzero k h p) /\
            group_pow (jzero k h p) y (q EXP m) = group_id (jzero k h p)
            ==> hecke_module_bar k h p a (group_mul (jzero k h p) x y) =
                group_mul (jzero k h p) (hecke_module_bar k h p a x)
                                        (hecke_module_bar k h p a y)`
    (LABEL_TAC "ep2") THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "mod" (fun th ->
        MATCH_MP_TAC(MATCH_MP MODULE_SMUL_MUL th)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_forall(xt,mk_imp(mk_conj(mk_comb(gp,xt),tors),
                          mk_comb(gp,mk_comb(hma,xt)))))
    (LABEL_TAC "ep3") THENL
     [X_GEN_TAC xt THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(x:mg_jzero_class) IN group_carrier (jzero (k:A ring) (h:real->A) p)`
      ASSUME_TAC THENL
       [USE_THEN "gin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "ep1" (MP_TAC o SPEC xt) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "b1" (MP_TAC o SPECL [`m:num`; mk_comb(hma,xt)]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC X0GOOD_HECKE_INERTIA_DIVISIBLE THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "b1" (MP_TAC o SPECL [`m:num`; xt]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    (* The count, and its three sets. *)
    MP_TAC(ISPECL ([`k:A ring`; mfb; lc] @ cov_vars @ [`q EXP m`; et; hma])
      CURVE_COVER_GOOD_TORSION_IDEMPOTENT_CARD) THEN
    REWRITE_TAC[GSYM jzero] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun card ->
      let l,r = dest_eq(concl card) in
      let a1 = rand(lhand l) and a2 = rand(rand l) and a3 = rand r in
      SUBGOAL_THEN (mk_eq(wt,a3)) SUBST1_TAC THENL
       [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC xt THEN EQ_TAC THENL
         [DISCH_TAC THEN USE_THEN "c2" (fun th -> ASM_SIMP_TAC[th]) THEN
          POP_ASSUM MP_TAC THEN SIMP_TAC[IN_JZERO_EISENSTEIN_PART];
          STRIP_TAC THEN USE_THEN "c1" (MP_TAC o SPEC xt) THEN
          ANTS_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN (mk_eq(mk_binop inter a3 gt,a1)) SUBST1_TAC THENL
       [GEN_REWRITE_TAC I [EXTENSION] THEN
        REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC xt THEN
        USE_THEN "b1" (MP_TAC o SPECL [`m:num`; xt]) THEN
        USE_THEN "gin" (MP_TAC o SPEC xt) THEN CONV_TAC TAUT;
        ALL_TAC] THEN
      SUBGOAL_THEN (mk_binop subs a2 (mk_binop inter wpt gt))
      ASSUME_TAC THENL
       [REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
        X_GEN_TAC `y:mg_jzero_class` THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `(y:mg_jzero_class) IN
          group_carrier (jzero (k:A ring) (h:real->A) p)`
        ASSUME_TAC THENL
         [USE_THEN "gin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC X0GOOD_ORTHOGONAL_EISENSTEIN_DUAL THEN
          MAP_EVERY EXISTS_TAC [et; hma; `d:num`] THEN ASM_REWRITE_TAC[];
          USE_THEN "b1" (MP_TAC o SPECL [`m:num`; `y:mg_jzero_class`]) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
          FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      SUBST1_TAC(SYM card) THEN
      REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
      MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[]));;

the_interface := mg_x0good_size_saved_interface;;
type_invention_error := mg_x0good_size_saved_tie;;
