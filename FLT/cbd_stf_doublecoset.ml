(* ========================================================================= *)
(* Langlands-Tunnell at 3: the double coset form of the level unit (for      *)
(* FIB_CLASS_SIMPLE_OF_ORTH).                                                *)
(*                                                                           *)
(* STF_LEVEL_DOUBLE_COSET. For a level (U,s) of a number field k, an element *)
(* h of GL2 of the finite adeles that is an integral unit at every prime     *)
(* outside s, and fa in the archimedean algebra there are a test function f  *)
(* of level (U,s), a constant c that is not 0, a number m > 0 and elements   *)
(* g_0, .., g_(m-1) of the double coset U h U such that                      *)
(*    conv_op k f v x = c * sum over j < m of cbd_arch_conv k fa v (x g_j)   *)
(* for every continuous function v that is right invariant under U and every *)
(* x in GL2 of the adeles. (STF_LEVEL_UNIT of FLT/cbd_stf_testfn.ml is       *)
(* the case h = 1.)                                                          *)
(*                                                                           *)
(* THE PROOF. Let Uf be the finite part of U (a compact open subgroup of GL2 *)
(* of the finite adeles) and hf the finite part of h. The double coset       *)
(* Uf hf Uf is a finite disjoint union of left cosets x_j Uf, j < m, with    *)
(* x_j in Uf hf (HECKE_COSET_SYSTEM_COMPACT_OPEN, HECKE_COSET_SYSTEM_        *)
(* PARTITION), and g_j is the image of x_j in GL2 of the adeles. The test    *)
(* function f is the pure tensor of fa and the indicators of the local       *)
(* double coset Up hp Up at the primes p of s (STF_PURE_EXISTS_GEN; these    *)
(* indicators are local test functions, bi-invariant under the local image   *)
(* Up of U: STFD_LOCAL_DOUBLE_COSET). Its finite factor is the indicator of  *)
(* Uf hf Uf (STFD_TENSOR_VALUE), because a finite adelic matrix lies in      *)
(* Uf hf Uf iff it is integral outside s and its component at every p in s   *)
(* lies in Up hp Up (STFD_DOUBLE_COSET_LOCAL: U is a product, and an element *)
(* with prescribed components at the primes of s exists). So f is the sum    *)
(* over j < m of the left translates by g_j of the level unit, cut off       *)
(* outside GL2 of the adeles (STFD_TENSOR_AS_SUM); conv_op of a left         *)
(* translate is conv_op at the right translated point (STFD_CONV_OP_LEFT_    *)
(* TRANSLATE: the Haar measure is left invariant), conv_op is additive       *)
(* (STF_CONV_OP_VSUM), and STF_LEVEL_UNIT gives the formula with c = Cx c0,  *)
(* c0 > 0 the constant of the level.                                         *)
(*                                                                           *)
(* A STRONGER FORM, STFD_LEVEL_DOUBLE_COSET_SYSTEM (the Hecke operator of    *)
(* the double coset): c0 depends on the level only, and for EVERY Hecke      *)
(* coset system reps of Uf hf Uf indexed by the numbers below n the function *)
(* f = fa (infinite part) * indicator of Uf hf Uf (finite part), 0 off GL2   *)
(* of the adeles, is a PURE test function of level (U,s) with                *)
(*    conv_op k f v x = Cx c0 * sum over j < n of                            *)
(*                               cbd_arch_conv k fa v (x * image of reps j). *)
(* STF_LEVEL_DOUBLE_COSET is its case of the system of HECKE_COSET_SYSTEM_   *)
(* COMPACT_OPEN, whose representatives lie in Uf hf.                         *)
(*                                                                           *)
(* GENERAL STATEMENTS:                                                       *)
(*   COMPACT_IN_TOPOLOGICAL_GROUP_FINITE_LEFT_COSETS: finitely many left     *)
(*     cosets of an open subgroup meet a compact set                         *)
(*   VSUM_COND_AT_MOST_ONE                                                   *)
(*   IN_SUBGROUP_MUL_INV_MUL                                                 *)
(*   CONTINUOUS_COMPACT_SUPPORT_LEFT_TRANSLATE                               *)
(*   Double cosets u a u = group_setmul G (right_coset G u a) u of a         *)
(*   subgroup u and Hecke coset systems (hecke_coset_system of FLT/          *)
(*   localgl2.ml):                                                           *)
(*   IN_DOUBLE_COSET_ALT, DOUBLE_COSET_MUL_INVARIANT,                        *)
(*     HECKE_COSET_SYSTEM_PARTITION                                          *)
(*   DOUBLE_COSET_COMPACT_OPEN                                               *)
(*   HECKE_COSET_SYSTEM_COMPACT_OPEN: a double coset of a compact open       *)
(*     subgroup of a topological group has a finite Hecke coset system       *)
(*                                                                           *)
(* Numeral priorities are pinned for the text and the interface is restored  *)
(* at the end; type_invention_error is on for the text.                      *)
(* ========================================================================= *)

let cbd_stf_doublecoset_saved_tie = !type_invention_error;;
(* The needs lines of FLT/cbd_stf_testfn.ml in its                           *)
(* order (FLT/adele_glhaar.ml must be loaded before the Fourier file of      *)
(* the definitions), then that file.                                         *)
type_invention_error := false;;
needs "FLT/spectralcusp.ml";;
type_invention_error := false;;
needs "FLT/cuttrace.ml";;
type_invention_error := false;;
needs "FLT/unitfactor.ml";;
type_invention_error := false;;
needs "FLT/adelickernel.ml";;
needs "FLT/twistednormclass.ml";;
type_invention_error := false;;
needs "FLT/oddvanishing.ml";;
type_invention_error := false;;
needs "FLT/casimirshift.ml";;
type_invention_error := false;;
needs "FLT/archoccurs.ml";;
type_invention_error := false;;
needs "FLT/localgl2hecke.ml";;
type_invention_error := false;;
needs "FLT/mf_analysis.ml";;
type_invention_error := false;;
needs "FLT/spectralleaves.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspops.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspfd.ml";;
type_invention_error := false;;
needs "FLT/ltlines.ml";;
type_invention_error := false;;
needs "FLT/cfunhaarint.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_defs.ml";;
type_invention_error := false;;
needs "FLT/archorbsplit.ml";;
type_invention_error := false;;
needs "FLT/archabel.ml";;
type_invention_error := false;;
needs "FLT/adele_glhaar.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_defs.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspcosetsum.ml";;
type_invention_error := false;;
needs "FLT/convcomm.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/adelicheckecoset.ml";;
type_invention_error := false;;
needs "FLT/localhaar.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
type_invention_error := true;;

let cbd_stf_doublecoset_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* General lemmas on topological groups, cosets, double cosets and Hecke     *)
(* coset systems, and on a sum with at most one term.                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* In a topological group only finitely many left cosets of an open          *)
(* subgroup meet a compact set.                                              *)
(* ------------------------------------------------------------------------- *)

let COMPACT_IN_TOPOLOGICAL_GROUP_FINITE_LEFT_COSETS = prove
 (`!G (top:A topology) h c.
        topological_group G top /\ h subgroup_of G /\ open_in top h /\
        compact_in top c
        ==> FINITE {left_coset G x h | x IN c}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN c ==> x IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o CONJUNCT1 o
      GEN_REWRITE_RULE I [topological_group]) THEN
    REWRITE_TAC[GSYM SUBSET] THEN
    ASM_SIMP_TAC[COMPACT_IN_SUBSET_TOPSPACE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `{left_coset G x h | (x:A) IN c}` o CONJUNCT2 o
    GEN_REWRITE_RULE I [compact_in]) THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `x:A`; `h:A->bool`]
                    OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_GSPEC] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXISTS_TAC `x:A` THEN
      ASM_SIMP_TAC[IN_LEFT_COSET_SELF]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `v:(A->bool)->bool` THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  UNDISCH_TAC `(c:A->bool) SUBSET UNIONS (v:(A->bool)->bool)` THEN
  REWRITE_TAC[SUBSET; IN_UNIONS] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?y:A. y IN c /\ d = left_coset G y h`
  (X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THENL
   [UNDISCH_TAC
     `(v:(A->bool)->bool) SUBSET {left_coset G x h | (x:A) IN c}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `left_coset G (x:A) h = left_coset G y h`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `x:A`; `y:A`] LEFT_COSETS_EQ) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[DISJOINT; GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
  EXISTS_TAC `x:A` THEN ASM_SIMP_TAC[IN_LEFT_COSET_SELF]);;

(* ------------------------------------------------------------------------- *)
(* A sum of terms "c if P i, else 0" in which P holds for at most one index. *)
(* ------------------------------------------------------------------------- *)

let VSUM_COND_AT_MOST_ONE = prove
 (`!(s:K->bool) P (c:real^N).
        (!i j. i IN s /\ j IN s /\ P i /\ P j ==> i = j)
        ==> vsum s (\i. if P i then c else vec 0) =
            if ?i. i IN s /\ P i then c else vec 0`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `m:K` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `vsum s (\i:K. if P i then c else vec 0:real^N) =
      vsum s (\i. if i = m then c else vec 0)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_CASES_TAC `i:K = m` THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[VSUM_DELTA]];
    MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* x * (c * d)^-1 is in a subgroup that contains c and d iff x is.           *)
(* ------------------------------------------------------------------------- *)

let IN_SUBGROUP_MUL_INV_MUL = prove
 (`!G h (x:A) c d.
        h subgroup_of G /\ x IN group_carrier G /\ c IN h /\ d IN h
        ==> (group_mul G x (group_inv G (group_mul G c d)) IN h <=> x IN h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_inv G (group_mul G c d):A IN h` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBGROUP_INV; IN_SUBGROUP_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `x:A`;
                 `group_inv G (group_mul G c d):A`]
                IN_SUBGROUP_MUL_CANCEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A left translate                                                          *)
(* x |-> f(a x) of a continuous function that vanishes off a compact set of  *)
(* a topological group, cut off by 0 outside the group, is continuous and    *)
(* vanishes off a compact set.                                               *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_COMPACT_SUPPORT_LEFT_TRANSLATE = prove
 (`!G (top:A topology) (f:A->complex) a.
        topological_group G top /\ a IN group_carrier G /\
        continuous_map (top,euclidean) f /\
        (?c. compact_in top c /\ !x. ~(x IN c) ==> f x = Cx(&0))
        ==> continuous_map (top,euclidean)
              (\x. if x IN group_carrier G then f(group_mul G a x)
                   else Cx(&0)) /\
            (?c. compact_in top c /\
                 !x. ~(x IN c)
                     ==> (if x IN group_carrier G then f(group_mul G a x)
                          else Cx(&0)) = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [topological_group])
  THEN
  SUBGOAL_THEN
   `continuous_map (top,top) (group_mul G (a:A)) /\
    continuous_map (top,top) (group_mul G (group_inv G (a:A)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HOMEOMORPHIC_IMP_CONTINUOUS_MAP THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS; GROUP_INV];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `(f:A->complex) o group_mul G (a:A)` THEN
    ASM_SIMP_TAC[o_THM] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `IMAGE (group_mul G (group_inv G (a:A))) c` THEN CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_IMAGE] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
      EXISTS_TAC `group_mul G (a:A) x` THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_LID]]]);;

(* ------------------------------------------------------------------------- *)
(* Double cosets u a u = group_setmul G (right_coset G u a) u of a subgroup  *)
(* u. Membership through one element of u; membership is invariant under     *)
(* multiplication by u on either side (the membership form of                *)
(* HECKE_INDICATOR_INVARIANT of FLT/localgl2iwahori.ml).                     *)
(* ------------------------------------------------------------------------- *)

let IN_DOUBLE_COSET_ALT = prove
 (`!G (u:A->bool) a x.
        u subgroup_of G /\ a IN group_carrier G /\ x IN group_carrier G
        ==> (x IN group_setmul G (right_coset G u a) u <=>
             ?z. z IN u /\
                 group_mul G x (group_inv G (group_mul G a z)) IN u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  REWRITE_TAC[IN_DOUBLE_COSET] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:A` (X_CHOOSE_THEN `z:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
    THEN
    EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_mul G (group_mul G (group_mul G y a) z)
                  (group_inv G (group_mul G a z)) = y:A`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC(GROUP_RULE
     `!G (y:A) a z.
        y IN group_carrier G /\ a IN group_carrier G /\ z IN group_carrier G
        ==> group_mul G (group_mul G (group_mul G y a) z)
                        (group_inv G (group_mul G a z)) = y`) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`group_mul G x (group_inv G (group_mul G a z)):A`; `z:A`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(GROUP_RULE
     `!G (x:A) a z.
        x IN group_carrier G /\ a IN group_carrier G /\ z IN group_carrier G
        ==> group_mul G
              (group_mul G (group_mul G x (group_inv G (group_mul G a z))) a)
              z = x`) THEN
    ASM_SIMP_TAC[]]);;

let DOUBLE_COSET_MUL_INVARIANT = prove
 (`!G (u:A->bool) a x y.
        u subgroup_of G /\ a IN group_carrier G /\ x IN group_carrier G /\
        y IN u
        ==> (group_mul G y x IN group_setmul G (right_coset G u a) u <=>
             x IN group_setmul G (right_coset G u a) u) /\
            (group_mul G x y IN group_setmul G (right_coset G u a) u <=>
             x IN group_setmul G (right_coset G u a) u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  REWRITE_TAC[IN_DOUBLE_COSET] THEN CONJ_TAC THEN
  EQ_TAC THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:A`; `c:A`] THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`group_mul G (group_inv G y) b:A`; `c:A`] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `group_mul G (group_inv G y):A->A`) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID;
                 GROUP_MUL];
    MAP_EVERY EXISTS_TAC [`group_mul G y b:A`; `c:A`] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL];
    MAP_EVERY EXISTS_TAC [`b:A`; `group_mul G c (group_inv G y):A`] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\w:A. group_mul G w (group_inv G y)`) THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID; GROUP_MUL];
    MAP_EVERY EXISTS_TAC [`b:A`; `group_mul G c y:A`] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* A double coset of a compact open subgroup of a topological group is       *)
(* compact and open.                                                         *)
(* ------------------------------------------------------------------------- *)

let DOUBLE_COSET_COMPACT_OPEN = prove
 (`!G (top:A topology) u a.
        topological_group G top /\ u subgroup_of G /\ open_in top u /\
        compact_in top u /\ a IN group_carrier G
        ==> compact_in top (group_setmul G (right_coset G u a) u) /\
            open_in top (group_setmul G (right_coset G u a) u)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RIGHT_COSET_AS_IMAGE] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HOMEOMORPHIC_IMP_CONTINUOUS_MAP THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS];
    SUBGOAL_THEN
     `group_setmul G (right_coset G u (a:A)) u =
      UNIONS {left_coset G x u | x | x IN right_coset G u a}`
    SUBST1_TAC THENL
     [REWRITE_TAC[left_coset; group_setmul; UNIONS_GSPEC; EXTENSION;
                  IN_ELIM_THM; IN_SING] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC OPEN_IN_UNIONS THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `x:A`; `u:A->bool`]
                  OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `a:A`] RIGHT_COSET) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A double coset u a u of a compact open subgroup u of a topological group  *)
(* has a finite Hecke coset system, indexed by the numbers below some n > 0, *)
(* with representatives in u a.                                              *)
(* ------------------------------------------------------------------------- *)

let HECKE_COSET_SYSTEM_COMPACT_OPEN = prove
 (`!G (top:A topology) u a.
        topological_group G top /\ u subgroup_of G /\ open_in top u /\
        compact_in top u /\ a IN group_carrier G
        ==> ?(n:num) reps.
                0 < n /\
                (!i. i < n ==> reps i IN right_coset G u a) /\
                hecke_coset_system G u a {i | i < n} reps`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `compact_in top (right_coset G u (a:A))` ASSUME_TAC THENL
   [REWRITE_TAC[RIGHT_COSET_AS_IMAGE] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HOMEOMORPHIC_IMP_CONTINUOUS_MAP THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN u ==> x IN group_carrier G` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN right_coset G u a ==> x IN group_carrier G`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC RIGHT_COSET THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:A->bool`;
                 `right_coset G u (a:A)`]
        COMPACT_IN_TOPOLOGICAL_GROUP_FINITE_LEFT_COSETS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `cs = {left_coset G x u | x | (x:A) IN right_coset G u a}` THEN
  DISCH_TAC THEN
  ABBREV_TAC `n = CARD(cs:(A->bool)->bool)` THEN
  MP_TAC(ISPECL [`cs:(A->bool)->bool`; `n:num`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->A->bool`
    (CONJUNCTS_THEN2 (LABEL_TAC "in") (LABEL_TAC "un"))) THEN
  SUBGOAL_THEN
   `!i:num. i < n
           ==> ?x:A. x IN right_coset G u a /\ f i = left_coset G x u`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "in" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "cs" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `reps:num->A` (LABEL_TAC "r") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN `!x:A. x IN right_coset G u a ==> left_coset G x u IN cs`
  ASSUME_TAC THENL
   [EXPAND_TAC "cs" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `reps:num->A`] THEN
  REWRITE_TAC[hecke_coset_system; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LT_NZ] THEN EXPAND_TAC "n" THEN ASM_SIMP_TAC[CARD_EQ_0] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `left_coset G (a:A) u` THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_RIGHT_COSET_SELF];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "r" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "r" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL [`G:A group`; `right_coset G u (a:A)`; `u:A->bool`]
      (CONJUNCT2 GROUP_SETMUL_INC_GEN)) THEN
    REWRITE_TAC[SUBSET] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[IN_SUBGROUP_ID];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[IN_GROUP_SETMUL] THEN X_GEN_TAC `x:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` (X_CHOOSE_THEN `w:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
    THEN
    USE_THEN "un" (MP_TAC o SPEC `left_coset G (y:A) u`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC o
               GEN_REWRITE_RULE I [EXISTS_UNIQUE]) THEN
    EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "r" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `left_coset G ((reps:num->A) i) u = left_coset G y u`
    SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `y:A`; `group_mul G y w:A`]
                  LEFT_COSET_EQ_EXISTS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; DISCH_THEN SUBST1_TAC] THEN
    EXISTS_TAC `w:A` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    USE_THEN "r" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "r" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "un" (MP_TAC o SPEC `(f:num->A->bool) i`) THEN
    ANTS_TAC THENL
     [USE_THEN "in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The left cosets of the representatives of a Hecke coset system partition  *)
(* the double coset.                                                         *)
(* ------------------------------------------------------------------------- *)

let HECKE_COSET_SYSTEM_PARTITION = prove
 (`!G (u:A->bool) a (s:K->bool) reps.
        u subgroup_of G /\ a IN group_carrier G /\
        hecke_coset_system G u a s reps
        ==> (!z. z IN group_setmul G (right_coset G u a) u <=>
                 ?i. i IN s /\ z IN left_coset G (reps i) u) /\
            (!i j z. i IN s /\ j IN s /\
                     z IN left_coset G (reps i) u /\
                     z IN left_coset G (reps j) u
                     ==> i = j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_coset_system] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "c1")
     (CONJUNCTS_THEN2 (LABEL_TAC "c2") (LABEL_TAC "c3"))))) THEN
  SUBGOAL_THEN
   `!x:A. x IN group_setmul G (right_coset G u a) u ==> x IN group_carrier G`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC GROUP_SETMUL THEN
    ASM_SIMP_TAC[RIGHT_COSET; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:A` THEN EQ_TAC THENL
     [DISCH_TAC THEN USE_THEN "c2" (MP_TAC o SPEC `z:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `i:K` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `i:K` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `i:K` STRIP_ASSUME_TAC) THEN
      USE_THEN "c1" (MP_TAC o SPEC `i:K`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      UNDISCH_TAC `(z:A) IN left_coset G ((reps:K->A) i) u` THEN
      REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
      THEN
      MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `a:A`; `(reps:K->A) i`; `w:A`]
        DOUBLE_COSET_MUL_INVARIANT) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN USE_THEN "c3" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `(reps:K->A) i`;
                   `(reps:K->A) j`] LEFT_COSETS_EQ) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[DISJOINT; GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
    EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The double coset form of the level unit.                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* At a prime p of s the indicator of a double coset Up x0 Up of the local   *)
(* image Up of a level is a local test function, and it is invariant under   *)
(* Up on both sides.                                                         *)
(* ------------------------------------------------------------------------- *)

let STFD_LOCAL_DOUBLE_COSET = prove
 (`!(k:A ring) s U p (x0:((num->A->bool)#(num->A->bool)->bool)^2^2).
     number_field k /\ cbd_level k s U /\ p IN s /\ x0 IN group_carrier
       (general_linear_group (fraction_ring(adic_completion_ring
         (ring_of_integers k) p)))
     ==> is_local_test_fn k p
           (\x. if x IN group_setmul (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                          (right_coset (general_linear_group
                            (fraction_ring(adic_completion_ring
                              (ring_of_integers k) p))) (IMAGE (local_at k p)
                                U) x0) (IMAGE (local_at k p) U)
                then Cx(&1) else Cx(&0)) /\
         (!x y z.
            x IN group_carrier (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\
                y IN IMAGE (local_at k p) U /\ z IN IMAGE (local_at k p) U
            ==> (group_mul (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) p))) y
                (group_mul (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                    x z) IN
                 group_setmul (general_linear_group
                   (fraction_ring(adic_completion_ring (ring_of_integers k)
                     p)))
                   (right_coset (general_linear_group
                     (fraction_ring(adic_completion_ring (ring_of_integers k)
                       p))) (IMAGE (local_at k p) U) x0) (IMAGE (local_at k p)
                         U) <=>
                 x IN group_setmul (general_linear_group
                   (fraction_ring(adic_completion_ring (ring_of_integers k)
                     p)))
                        (right_coset (general_linear_group
                          (fraction_ring(adic_completion_ring (ring_of_integers
                            k) p))) (IMAGE (local_at k p) U) x0) (IMAGE
                              (local_at k p) U)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`; `p:A->bool`]
    STF_LEVEL_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STF_TOPOLOGICAL_GROUP_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`; `p:A->bool`]
    STF_LEVEL_LOCAL_IMAGE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`; `p:A->bool`]
    STF_LEVEL_LOCAL_IMAGE_COMPACT_OPEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC STF_LOCAL_INDICATOR_TEST_FN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DOUBLE_COSET_COMPACT_OPEN THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(z:((num->A->bool)#(num->A->bool)->bool)^2^2) IN
      group_carrier (general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers k) p)))` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`general_linear_group (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring))
        (p:A->bool))):(((num->A->bool)#(num->A->bool)->bool)^2^2)group`; `IMAGE
          (local_at (k:A ring) (p:A->bool)) (U:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)`;
              `x0:((num->A->bool)#(num->A->bool)->bool)^2^2`;
      `group_mul (general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring))
          (p:A->bool))):(((num->A->bool)#(num->A->bool)->bool)^2^2)group)
            (x:((num->A->bool)#(num->A->bool)->bool)^2^2) z`;
              `y:((num->A->bool)#(num->A->bool)->bool)^2^2`]
      DOUBLE_COSET_MUL_INVARIANT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL [`general_linear_group (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring))
        (p:A->bool))):(((num->A->bool)#(num->A->bool)->bool)^2^2)group`; `IMAGE
          (local_at (k:A ring) (p:A->bool)) (U:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)`;
              `x0:((num->A->bool)#(num->A->bool)->bool)^2^2`;
                `x:((num->A->bool)#(num->A->bool)->bool)^2^2`;
                  `z:((num->A->bool)#(num->A->bool)->bool)^2^2`]
      DOUBLE_COSET_MUL_INVARIANT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The component at a prime p of b * (c * d)^-1 in GL2 of the finite adeles  *)
(* (the component map is a group homomorphism: STF_COMPONENT_HOMOMORPHISM).  *)
(* ------------------------------------------------------------------------- *)

let STFD_COMPONENT_QUOTIENT = prove
 (`!(k:A ring) p (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2) c d.
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)})
       /\ b IN group_carrier (general_linear_group
         (finite_adele_ring(ring_of_integers k))) /\ c IN group_carrier
           (general_linear_group (finite_adele_ring(ring_of_integers k))) /\ d
             IN group_carrier (general_linear_group
               (finite_adele_ring(ring_of_integers k)))
     ==> ((lambda i j. ((group_mul (general_linear_group
       (finite_adele_ring(ring_of_integers k))) b
                           (group_inv (general_linear_group
                             (finite_adele_ring(ring_of_integers k)))
                               (group_mul (general_linear_group
                                 (finite_adele_ring(ring_of_integers k))) c
                                   d)))$i$j)
                        p):((num->A->bool)#(num->A->bool)->bool)^2^2) =
         group_mul (general_linear_group (fraction_ring(adic_completion_ring
           (ring_of_integers k) p))) (lambda i j. (b$i$j) p)
           (group_inv (general_linear_group (fraction_ring(adic_completion_ring
             (ring_of_integers k) p)))
              (group_mul (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                  (lambda i j. (c$i$j) p)
                                  (lambda i j. (d$i$j) p)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] STF_COMPONENT_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[group_homomorphism] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* Global and local double cosets. Let Uf be the finite part of a level U    *)
(* and hf a finite adelic matrix that is an integral unit outside s. A       *)
(* finite adelic matrix b lies in Uf hf Uf iff it is integral outside s and  *)
(* its component at every p in s lies in the local double coset Up hp Up     *)
(* (U is the product of its local images, STF_LEVEL_MEMBER_LOCAL, and        *)
(* a finite adelic matrix with given components at the primes of s that is   *)
(* integral elsewhere exists, STF_PRESCRIBED_COMPONENTS).                    *)
(* ------------------------------------------------------------------------- *)

let STFD_DOUBLE_COSET_LOCAL = prove
 (`!(k:A ring) s U (hf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)
   (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2).
     number_field k /\ cbd_level k s U /\ hf IN group_carrier
       (general_linear_group (finite_adele_ring(ring_of_integers k))) /\
     (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers
       k)}) /\ ~(p IN s)
          ==> ((lambda i j. (hf$i$j)
            p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN local_integral_set
              k p) /\
     b IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k)))
     ==> (b IN group_setmul (general_linear_group
       (finite_adele_ring(ring_of_integers k))) (right_coset
         (general_linear_group (finite_adele_ring(ring_of_integers k)))
           ({w0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
             finite_gl_embedding k w0 IN U}) hf)
               ({w0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
                 finite_gl_embedding k w0 IN U}) <=>
          (!p. prime_ideal (ring_of_integers k) p /\ ~(p =
            {ring_0(ring_of_integers k)}) /\ ~(p IN s)
               ==> ((lambda i j. (b$i$j)
                 p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                   local_integral_set k p) /\
          (!p. p IN s
               ==> ((lambda i j. (b$i$j)
                 p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                   group_setmul (general_linear_group
                     (fraction_ring(adic_completion_ring (ring_of_integers k)
                       p)))
                     (right_coset (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers k)
                         p))) (IMAGE (local_at k p) U) (lambda i j. (hf$i$j)
                           p))
                     (IMAGE (local_at k p) U)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "h4") ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
    STF_LEVEL_FINITE_PART) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!c:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2.
     finite_gl_embedding (k:A ring) c IN (U:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) ==> c IN
         group_carrier (general_linear_group
           (finite_adele_ring(ring_of_integers k)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (s:(A->bool)->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_level (k:A ring) s U` THEN SIMP_TAC[cbd_level];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. p IN s ==> prime_ideal (ring_of_integers (k:A ring)) p /\
    ~(p = {ring_0(ring_of_integers k)})` (LABEL_TAC "pr") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC STF_LEVEL_PRIMES THEN
    MAP_EVERY EXISTS_TAC [`s:(A->bool)->bool`; `U:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
    {ring_0(ring_of_integers k)}) ==> (IMAGE (local_at (k:A ring) (p:A->bool))
      (U:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool))
          subgroup_of general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers k) p))`
  (LABEL_TAC "sub") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC STF_LEVEL_LOCAL_IMAGE_SUBGROUP THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`general_linear_group (finite_adele_ring(ring_of_integers (k:A
    ring))):(((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group`;
      `{w0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
        finite_gl_embedding (k:A ring) w0 IN (U:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)}`;
            `hf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`;
              `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`]
    IN_DOUBLE_COSET_ALT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `w:((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)^2^2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(w:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2) IN
      group_carrier (general_linear_group (finite_adele_ring(ring_of_integers
        k)))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
       {ring_0(ring_of_integers k)})
          ==> ((lambda i j. ((w:((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)^2^2)$i$j)
              p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                local_integral_set k p /\
              ((lambda i j. (w$i$j)
                p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN IMAGE
                  (local_at (k:A ring) (p:A->bool))
                    (U:(((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
                        bool) /\
              group_mul (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                  ((lambda i j. ((b:((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool)^2^2)$i$j)
                      p):((num->A->bool)#(num->A->bool)->bool)^2^2)
                (group_inv (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                   (group_mul (general_linear_group
                     (fraction_ring(adic_completion_ring (ring_of_integers k)
                       p))) (lambda i j. ((hf:((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool)^2^2)$i$j) p)
                                       (lambda i j. (w$i$j) p))) IN
              local_integral_set k p /\
              group_mul (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                  ((lambda i j. (b$i$j)
                    p):((num->A->bool)#(num->A->bool)->bool)^2^2)
                (group_inv (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                   (group_mul (general_linear_group
                     (fraction_ring(adic_completion_ring (ring_of_integers k)
                       p))) (lambda i j. (hf$i$j) p)
                                       (lambda i j. (w$i$j) p))) IN
              IMAGE (local_at (k:A ring) (p:A->bool))
                (U:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)`
    (LABEL_TAC "w") THENL
     [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `p:A->bool`; `b:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2`; `hf:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2`; `w:((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)^2^2`]
        STFD_COMPONENT_QUOTIENT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
        `U:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
            `w:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`;
                     `p:A->bool`] STF_LEVEL_COMPONENT) THEN
      MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
        `U:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
        `group_mul (general_linear_group (finite_adele_ring(ring_of_integers
          (k:A ring))):(((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)^2^2)group) (b:((A->bool)->(num->A->bool)#
              (num->A->bool)->bool)^2^2)
           (group_inv (general_linear_group (finite_adele_ring(ring_of_integers
             (k:A ring))):(((A->bool)->(num->A->bool)#
               (num->A->bool)->bool)^2^2)group) (group_mul
                 (general_linear_group (finite_adele_ring(ring_of_integers (k:A
                   ring))):(((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool)^2^2)group) hf w))`;
        `p:A->bool`] STF_LEVEL_COMPONENT) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THENL
     [USE_THEN "w" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring))
          (p:A->bool))):(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
            `local_integral_set (k:A ring) p`;
        `(lambda i j. ((b:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2)$i$j)
            (p:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2`;
        `(lambda i j. ((hf:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2)$i$j)
            (p:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2`;
        `(lambda i j. ((w:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2)$i$j)
            (p:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2`]
        IN_SUBGROUP_MUL_INV_MUL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP; STF_COMPONENT_CLAUSES];
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
      USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "w" (MP_TAC o SPEC `p:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring))
          (p:A->bool))):(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
            `IMAGE (local_at (k:A ring) (p:A->bool))
              (U:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)`;
        `(lambda i j. ((hf:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2)$i$j)
            (p:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2`;
        `(lambda i j. ((b:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2)$i$j)
            (p:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2`]
        IN_DOUBLE_COSET_ALT) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[STF_COMPONENT_CLAUSES]; DISCH_THEN SUBST1_TAC] THEN
      EXISTS_TAC `(lambda i j. ((w:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)$i$j)
          (p:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "i1") (LABEL_TAC "i2")) THEN
  SUBGOAL_THEN
   `!p. p IN s
        ==> ?z:((num->A->bool)#(num->A->bool)->bool)^2^2.
              z IN IMAGE (local_at (k:A ring) (p:A->bool))
                (U:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
                    /\
              group_mul (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                  ((lambda i j. ((b:((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool)^2^2)$i$j)
                      p):((num->A->bool)#(num->A->bool)->bool)^2^2)
                (group_inv (general_linear_group
                  (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                   (group_mul (general_linear_group
                     (fraction_ring(adic_completion_ring (ring_of_integers k)
                       p))) (lambda i j. ((hf:((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool)^2^2)$i$j) p) z)) IN
              IMAGE (local_at (k:A ring) (p:A->bool))
                (U:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)`
  MP_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "i2" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`general_linear_group (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring))
        (p:A->bool))):(((num->A->bool)#(num->A->bool)->bool)^2^2)group`; `IMAGE
          (local_at (k:A ring) (p:A->bool)) (U:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)`;
      `(lambda i j. ((hf:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)$i$j)
          (p:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2`;
      `(lambda i j. ((b:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)$i$j)
          (p:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2`]
      IN_DOUBLE_COSET_ALT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[STF_COMPONENT_CLAUSES]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `zs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2` (LABEL_TAC "zs")
      o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `zs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2`;
      `s:(A->bool)->bool`]
    STF_PRESCRIBED_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "sub" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "zs" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "w1") (LABEL_TAC "w2")))) THEN
  EXISTS_TAC `w:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group (finite_adele_ring(ring_of_integers k)))
     (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)
      (group_inv (general_linear_group (finite_adele_ring(ring_of_integers k)))
        (group_mul (general_linear_group (finite_adele_ring(ring_of_integers
          k))) hf w)) IN group_carrier (general_linear_group
            (finite_adele_ring(ring_of_integers k)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `w:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`]
    STF_LEVEL_MEMBER_LOCAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `group_mul (general_linear_group (finite_adele_ring(ring_of_integers (k:A
      ring))):(((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group)
        (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)
       (group_inv (general_linear_group (finite_adele_ring(ring_of_integers
         (k:A ring))):(((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)^2^2)group) (group_mul (general_linear_group
             (finite_adele_ring(ring_of_integers (k:A
               ring))):(((A->bool)->(num->A->bool)#
                 (num->A->bool)->bool)^2^2)group) hf w))`]
    STF_LEVEL_MEMBER_LOCAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
     {ring_0(ring_of_integers k)})
        ==> ((lambda i j. ((group_mul (general_linear_group
          (finite_adele_ring(ring_of_integers k)))
            (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)
                  (group_inv (general_linear_group
                    (finite_adele_ring(ring_of_integers k))) (group_mul
                      (general_linear_group (finite_adele_ring(ring_of_integers
                        k))) hf w)))$i$j)
                p):((num->A->bool)#(num->A->bool)->bool)^2^2) =
            group_mul (general_linear_group (fraction_ring(adic_completion_ring
              (ring_of_integers k) p))) (lambda i j. (b$i$j) p)
              (group_inv (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                 (group_mul (general_linear_group
                   (fraction_ring(adic_completion_ring (ring_of_integers k)
                     p))) (lambda i j. (hf$i$j) p)
                                     (lambda i j. (w$i$j) p)))`
  (LABEL_TAC "q") THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC STFD_COMPONENT_QUOTIENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THENL
   [USE_THEN "w2" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "w1" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "zs" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    USE_THEN "q" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "w2" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`general_linear_group (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring))
        (p:A->bool))):(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
          `local_integral_set (k:A ring) p`;
      `(lambda i j. ((b:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)$i$j)
          (p:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2`;
      `(lambda i j. ((hf:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)$i$j)
          (p:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2`;
      `(lambda i j. ((w:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)$i$j)
          (p:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2`]
      IN_SUBGROUP_MUL_INV_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP; STF_COMPONENT_CLAUSES];
      DISCH_THEN SUBST1_TAC THEN
      USE_THEN "i1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "q" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "w1" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "zs" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The finite factor of a unit factorization over s whose components at the  *)
(* primes of s are the indicators of the local double cosets Up hp Up is the *)
(* indicator of the double coset Uf hf Uf.                                   *)
(* ------------------------------------------------------------------------- *)

let STFD_TENSOR_VALUE = prove
 (`!(k:A ring) s U (hf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2) f
   fa ffn (b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2).
     number_field k /\ cbd_level k s U /\ hf IN group_carrier
       (general_linear_group (finite_adele_ring(ring_of_integers k))) /\
     (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers
       k)}) /\ ~(p IN s)
          ==> ((lambda i j. (hf$i$j)
            p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN local_integral_set
              k p) /\
     is_unit_factorization k s f fa ffn
       (\p x. if x IN group_setmul (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                        (right_coset (general_linear_group
                          (fraction_ring(adic_completion_ring (ring_of_integers
                            k) p))) (IMAGE (local_at k p) U) (lambda i j.
                              (hf$i$j) p))
                        (IMAGE (local_at k p) U)
              then Cx(&1) else Cx(&0)) /\
     b IN group_carrier (general_linear_group
       (finite_adele_ring(ring_of_integers k)))
     ==> ffn b =
         if b IN group_setmul (general_linear_group
           (finite_adele_ring(ring_of_integers k))) (right_coset
             (general_linear_group (finite_adele_ring(ring_of_integers k)))
               ({w0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
                 finite_gl_embedding k w0 IN U}) hf)
                   ({w0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
                     finite_gl_embedding k w0 IN U})
         then Cx(&1) else Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `hf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`;
                 `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`]
                   STFD_DOUBLE_COSET_LOCAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `FINITE (s:(A->bool)->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_level (k:A ring) s U` THEN SIMP_TAC[cbd_level];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_unit_factorization]) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` (el 4
      (CONJUNCTS th))) THEN
    MP_TAC(SPEC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` (el 3
      (CONJUNCTS th)))) THEN
  ASM_CASES_TAC
   `!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
     {ring_0(ring_of_integers k)}) /\ ~(p IN s)
        ==> ((lambda i j. ((b:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2)$i$j)
            p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN local_integral_set
              k p`
  THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN SUBST1_TAC THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL
     [`\p:A->bool. ((lambda i j. ((b:((A->bool)->(num->A->bool)#
       (num->A->bool)->bool)^2^2)$i$j)
         p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                   group_setmul (general_linear_group
                     (fraction_ring(adic_completion_ring (ring_of_integers k)
                       p)))
                     (right_coset (general_linear_group
                       (fraction_ring(adic_completion_ring (ring_of_integers k)
                         p))) (IMAGE (local_at (k:A ring) (p:A->bool))
                           (U:(((A->complex)->complex)#
                             ((A->bool)->(num->A->bool)#(num->A->bool)->
                               bool))^2^2->bool))
                        (lambda i j. ((hf:((A->bool)->(num->A->bool)#
                          (num->A->bool)->bool)^2^2)$i$j) p))
                     (IMAGE (local_at (k:A ring) (p:A->bool))
                       (U:(((A->complex)->complex)#
                         ((A->bool)->(num->A->bool)#(num->A->bool)->
                           bool))^2^2->bool))`;
      `s:(A->bool)->bool`] CPRODUCT_INDICATOR) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_IMP; GSYM CONJ_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* The left translate of the level unit by the image c' of a finite adelic   *)
(* matrix c: at y in GL2 of the adeles, cbd_level_unit k U fa (c'^-1 y) is   *)
(* fa at the infinite part of y if the finite part of y is in the left coset *)
(* c Uf, and 0 otherwise.                                                    *)
(* ------------------------------------------------------------------------- *)

let STFD_LEVEL_UNIT_TRANSLATE = prove
 (`!(k:A ring) s U fa (c:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)
   (y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
     number_field k /\ cbd_level k s U /\ c IN group_carrier
       (general_linear_group (finite_adele_ring(ring_of_integers k))) /\ y IN
         group_carrier (general_linear_group(adele_ring k))
     ==> cbd_level_unit k U fa
           (group_mul (general_linear_group(adele_ring k)) (group_inv
             (general_linear_group(adele_ring k)) (finite_gl_embedding k c)) y)
               =
         if ring_matrix_map SND y IN left_coset (general_linear_group
           (finite_adele_ring(ring_of_integers k))) c
             ({w0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
               finite_gl_embedding k w0 IN U})
         then fa (ring_matrix_map FST y) else Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
    STF_LEVEL_FINITE_PART) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(ring_matrix_map SND (y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->bool)->(num->
       A->bool)# (num->A->bool)->bool)^2^2) IN group_carrier
         (general_linear_group (finite_adele_ring(ring_of_integers k))) /\
    (ring_matrix_map FST (y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->complex)->
        complex)^2^2) IN group_carrier
          (general_linear_group(infinite_adele_ring k)) /\
    finite_gl_embedding (k:A ring) (c:((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2) IN group_carrier
        (general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[STF_FRAME_CLAUSES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`general_linear_group (finite_adele_ring(ring_of_integers (k:A
    ring))):(((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group`;
      `{w0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
        finite_gl_embedding (k:A ring) w0 IN (U:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)}`;
            `ring_matrix_map SND (y:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->
                bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`;
                 `c:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`]
                   IN_LEFT_COSET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[cbd_level_unit; GSYM ring_matrix_map; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[STF_FRAME_CLAUSES; GROUP_MUL; GROUP_INV; GROUP_INV_ID;
               GROUP_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* A function f that is 0 off GL2 of the adeles and has a unit factorization *)
(* with the archimedean factor fa and the indicators of the local double     *)
(* cosets as components is the sum, over a Hecke coset system reps of the    *)
(* double coset Uf hf Uf, of the left translates of the level unit by the    *)
(* images of the representatives, cut off outside GL2 of the adeles.         *)
(* ------------------------------------------------------------------------- *)

let STFD_TENSOR_AS_SUM = prove
 (`!(k:A ring) s U (hf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2) f
   fa ffn (n:num) reps.
     number_field k /\ cbd_level k s U /\ hf IN group_carrier
       (general_linear_group (finite_adele_ring(ring_of_integers k))) /\
     (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers
       k)}) /\ ~(p IN s)
          ==> ((lambda i j. (hf$i$j)
            p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN local_integral_set
              k p) /\
     (!gx. ~(gx IN group_carrier (general_linear_group(adele_ring k))) ==> f gx
       = Cx(&0)) /\
     is_unit_factorization k s f fa ffn
       (\p x. if x IN group_setmul (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                        (right_coset (general_linear_group
                          (fraction_ring(adic_completion_ring (ring_of_integers
                            k) p))) (IMAGE (local_at k p) U) (lambda i j.
                              (hf$i$j) p))
                        (IMAGE (local_at k p) U)
              then Cx(&1) else Cx(&0)) /\
     hecke_coset_system (general_linear_group
       (finite_adele_ring(ring_of_integers k)))
         ({w0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
           finite_gl_embedding k w0 IN U}) hf {i | i < n} reps
     ==> f = (\y. vsum {j | j < n}
                   (\j. if y IN group_carrier (general_linear_group(adele_ring
                     k))
                        then cbd_level_unit k U fa
                               (group_mul (general_linear_group(adele_ring k))
                                  (group_inv (general_linear_group(adele_ring
                                    k))
                                     (finite_gl_embedding k (reps j))) y)
                        else Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "off")
       (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
    STF_LEVEL_FINITE_PART) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`general_linear_group (finite_adele_ring(ring_of_integers (k:A
    ring))):(((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group`;
      `{w0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
        finite_gl_embedding (k:A ring) w0 IN (U:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)}`;
            `hf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`; `{i:num
              | i < n}`;
                 `reps:num->((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool)^2^2`] HECKE_COSET_SYSTEM_PARTITION)
                     THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "p2"))] THEN
  MP_TAC(ISPECL [`general_linear_group (finite_adele_ring(ring_of_integers (k:A
    ring))):(((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group`;
      `{w0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
        finite_gl_embedding (k:A ring) w0 IN (U:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)}`;
            `hf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`; `{i:num
              | i < n}`;
                 `reps:num->((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool)^2^2`]
                     HECKE_COSET_SYSTEM_REPS_IN_CARRIER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  ASM_CASES_TAC `(y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN group_carrier
      (general_linear_group(adele_ring k))` THENL
   [ALL_TAC; ASM_SIMP_TAC[GSYM COMPLEX_VEC_0; VSUM_0]] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` o last o CONJUNCTS o
    GEN_REWRITE_RULE I [is_unit_factorization]) THEN
  ASM_REWRITE_TAC[GSYM ring_matrix_map] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(ring_matrix_map SND (y:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->bool)->(num->
      A->bool)# (num->A->bool)->bool)^2^2) IN group_carrier
        (general_linear_group (finite_adele_ring(ring_of_integers k)))`
          ASSUME_TAC THENL
   [ASM_SIMP_TAC[STF_FRAME_CLAUSES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `hf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`;
    `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
        `fa:((A->complex)->complex)^2^2->complex`;
          `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
    `ring_matrix_map SND (y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->bool)->
        (num->A->bool)# (num->A->bool)->bool)^2^2`] STFD_TENSOR_VALUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `vsum {j:num | j < n}
      (\j. cbd_level_unit (k:A ring) U fa
             (group_mul (general_linear_group(adele_ring k))
                (group_inv (general_linear_group(adele_ring k))
                   (finite_gl_embedding k
                     ((reps:num->((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool)^2^2) j)))
                         (y:(((A->complex)->complex)#
                           ((A->bool)->(num->A->bool)#(num->A->bool)->
                             bool))^2^2))) =
    vsum {j | j < n}
      (\j. if ring_matrix_map SND y IN left_coset (general_linear_group
        (finite_adele_ring(ring_of_integers k))) (reps j)
          ({w0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
            finite_gl_embedding k w0 IN U})
           then fa (ring_matrix_map FST y) else Cx(&0))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC STFD_LEVEL_UNIT_TRANSLATE THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{j:num | j < n}`;
    `\j:num. ring_matrix_map SND (y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
             left_coset (general_linear_group
               (finite_adele_ring(ring_of_integers (k:A
                 ring))):(((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool)^2^2)group)
                     ((reps:num->((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool)^2^2) j)
                         ({w0:((A->bool)->(num->A->bool)#
                           (num->A->bool)->bool)^2^2 | finite_gl_embedding (k:A
                             ring) w0 IN (U:(((A->complex)->complex)#
                               ((A->bool)->(num->A->bool)#(num->A->bool)->
                                 bool))^2^2->bool)})`;
    `(fa:((A->complex)->complex)^2^2->complex) (ring_matrix_map FST
      (y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))`]
   VSUM_COND_AT_MOST_ONE) THEN
  REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    USE_THEN "p2" MATCH_MP_TAC THEN
    EXISTS_TAC `ring_matrix_map SND (y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->bool)->
        (num->A->bool)# (num->A->bool)->bool)^2^2` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "p1" (fun th -> REWRITE_TAC[th]) THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* conv_op of the left translate of f by a (cut off outside GL2 of the       *)
(* adeles) at x is conv_op of f at x a: the Haar measure is left invariant   *)
(* (the form for conv_op of RIGHT_CONVOLUTION_MUL_TRANSLATE of               *)
(* FLT/automorphic.ml; no integrability is needed).                          *)
(* ------------------------------------------------------------------------- *)

let STFD_CONV_OP_LEFT_TRANSLATE = prove
 (`!(k:A ring) (f:(((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) v
     (x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) a.
     number_field k /\ x IN group_carrier (general_linear_group(adele_ring k))
       /\ a IN group_carrier (general_linear_group(adele_ring k))
     ==> conv_op k
           (\y. if y IN group_carrier (general_linear_group(adele_ring k))
                then f(group_mul (general_linear_group(adele_ring k))
                  (group_inv (general_linear_group(adele_ring k)) a) y)
                else Cx(&0)) v x =
         conv_op k f v (ring_matrix_mul (adele_ring k) x a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_HAAR_ADELE_GL2) THEN
  SUBGOAL_THEN `ring_matrix_mul (adele_ring (k:A ring))
    (x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) a IN group_carrier
        (general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[conv_op] THEN ASM_REWRITE_TAC[right_convolution] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
       `general_linear_topology (adele_ring (k:A ring)) (adele_topology
         k):((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
             `(@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
               (general_linear_topology (adele_ring k) (adele_topology k))
                 m):((((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->
                     bool))^2^2)measure_space`;
    `\w:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        (v:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
            complex)(group_mul (general_linear_group(adele_ring (k:A
              ring)):((((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group) x
                  w) *
             f(group_mul (general_linear_group(adele_ring (k:A
               ring)):((((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
                   (group_inv (general_linear_group(adele_ring (k:A
                     ring)):((((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->
                         bool))^2^2)group) a) w)`;
    `a:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   STF_HAAR_INTEGRAL_LEFT_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP
   (MESON[] `(t1:complex) = t2 ==> l = t2 /\ t1 = r ==> l = r`) th)) THEN
  CONJ_TAC THEN MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC THENL
   [ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_LINV;
                 GROUP_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operator of a double coset at the level (U,s). There is a       *)
(* constant c0 > 0 that depends on the level only (the constant of           *)
(* STF_LEVEL_UNIT) such that for a finite adelic matrix hf that is an        *)
(* integral unit outside s, fa in the archimedean algebra and EVERY Hecke    *)
(* coset system reps of the double coset Uf hf Uf indexed by the numbers     *)
(* below n, the function f = fa at the infinite part times the indicator of  *)
(* Uf hf Uf at the finite part (0 off GL2 of the adeles) is a pure test      *)
(* function of level (U,s) and acts on the continuous right U-invariant      *)
(* functions by                                                              *)
(*   conv_op k f v x = Cx c0 * sum over j < n of                             *)
(*                              cbd_arch_conv k fa v (x * image of reps j).  *)
(* ------------------------------------------------------------------------- *)

let STFD_LEVEL_DOUBLE_COSET_SYSTEM = prove
 (`!(k:A ring) s U.
     number_field k /\ cbd_level k s U
     ==> ?c0. &0 < c0 /\
              !(hf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2) fa
                (n:num) reps.
                 hf IN group_carrier (general_linear_group
                   (finite_adele_ring(ring_of_integers k))) /\
                 (!p. prime_ideal (ring_of_integers k) p /\ ~(p =
                   {ring_0(ring_of_integers k)}) /\ ~(p IN s)
                      ==> ((lambda i j. (hf$i$j)
                        p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
                          local_integral_set k p) /\
                 fa IN cbd_arch_algebra k (cbd_ktypes k) /\
                 hecke_coset_system (general_linear_group
                   (finite_adele_ring(ring_of_integers k)))
                     ({w0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2
                       | finite_gl_embedding k w0 IN U}) hf {i | i < n} reps
                 ==> ?f. cbd_pure_test_fn k (cbd_ktypes k) U s f /\
                         (!gx. ~(gx IN group_carrier
                           (general_linear_group(adele_ring k))) ==> f gx =
                             Cx(&0)) /\
                         (!gx. gx IN group_carrier
                           (general_linear_group(adele_ring k))
                               ==> f gx =
                                   fa (ring_matrix_map FST gx) *
                                   (if ring_matrix_map SND gx IN
                                       group_setmul (general_linear_group
                                         (finite_adele_ring(ring_of_integers
                                           k)))
                                         (right_coset (general_linear_group
                                           (finite_adele_ring(ring_of_integers
                                             k)))
                                               ({w0:((A->bool)->(num->A->bool)#
                                                 (num->A->bool)->bool)^2^2 |
                                                   finite_gl_embedding k w0 IN
                                                     U}) hf)
                                         ({w0:((A->bool)->(num->A->bool)#
                                           (num->A->bool)->bool)^2^2 |
                                             finite_gl_embedding k w0 IN U})
                                    then Cx(&1) else Cx(&0))) /\
                         !v x. continuous_map (general_linear_topology
                           (adele_ring k) (adele_topology k),euclidean) v /\
                               (!y u. y IN group_carrier
                                 (general_linear_group(adele_ring k)) /\ u IN U
                                      ==> v(ring_matrix_mul (adele_ring k)
                                              y u) = v y) /\
                               x IN group_carrier
                                 (general_linear_group(adele_ring k))
                               ==> conv_op k f v x =
                                   Cx c0 *
                                   vsum {j | j < n}
                                     (\j. cbd_arch_conv k fa v
                                            (ring_matrix_mul (adele_ring k) x
                                               (finite_gl_embedding k
                                                  (reps j))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
      STF_LEVEL_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c0:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "unit")) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`hf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`;
     `fa:((A->complex)->complex)^2^2->complex`; `n:num`;
       `reps:num->((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE (s:(A->bool)->bool) /\
    (!p. p IN s
         ==> prime_ideal (ring_of_integers (k:A ring)) p /\
             ~(p = {ring_0 k}))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_level (k:A ring) s U` THEN SIMP_TAC[cbd_level];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
    STF_LEVEL_FINITE_PART) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`general_linear_group (finite_adele_ring(ring_of_integers (k:A
    ring))):(((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group`;
      `{w0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
        finite_gl_embedding (k:A ring) w0 IN (U:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)}`;
            `hf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`; `{i:num
              | i < n}`;
                 `reps:num->((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool)^2^2`]
                     HECKE_COSET_SYSTEM_REPS_IN_CARRIER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `s:(A->bool)->bool`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `\(p:A->bool) (x:((num->A->bool)#(num->A->bool)->bool)^2^2).
        if x IN group_setmul (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                  (right_coset (general_linear_group
                    (fraction_ring(adic_completion_ring (ring_of_integers k)
                      p))) (IMAGE (local_at (k:A ring) (p:A->bool))
                        (U:(((A->complex)->complex)#
                          ((A->bool)->(num->A->bool)#(num->A->bool)->
                            bool))^2^2->bool))
                     (lambda i j. ((hf:((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool)^2^2)$i$j) p))
                  (IMAGE (local_at (k:A ring) (p:A->bool))
                    (U:(((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
                        bool))
        then Cx(&1) else Cx(&0)`] STF_PURE_EXISTS_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
      `U:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
          `p:A->bool`;
      `(lambda i j. ((hf:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)$i$j)
          (p:A->bool)):((num->A->bool)#(num->A->bool)->bool)^2^2`]
      STFD_LOCAL_DOUBLE_COSET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
        `U:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
            `p:A->bool`]
        STF_LEVEL_PRIMES) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[STF_COMPONENT_CLAUSES];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`x:((num->A->bool)#(num->A->bool)->bool)^2^2`;
        `y:((num->A->bool)#(num->A->bool)->bool)^2^2`;
          `z:((num->A->bool)#(num->A->bool)->bool)^2^2`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`
      (X_CHOOSE_THEN `ffn:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "off")
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  EXISTS_TAC `f:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "off" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `gx:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `gx:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` o last o CONJUNCTS
        o
      GEN_REWRITE_RULE I [is_unit_factorization]) THEN
    ASM_REWRITE_TAC[GSYM ring_matrix_map] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
      `U:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
          `hf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`;
      `f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
          `fa:((A->complex)->complex)^2^2->complex`;
            `ffn:((A->bool)->(num->A->bool)#
              (num->A->bool)->bool)^2^2->complex`;
      `ring_matrix_map SND (gx:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2):((A->bool)->
          (num->A->bool)# (num->A->bool)->bool)^2^2`] STFD_TENSOR_VALUE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[STF_FRAME_CLAUSES];
      DISCH_THEN SUBST1_TAC THEN REFL_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
      `x:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN STRIP_TAC
          THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `hf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`;
    `f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
        `fa:((A->complex)->complex)^2^2->complex`;
          `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`;
            `n:num`;
    `reps:num->((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`]
      STFD_TENSOR_AS_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `fa:((A->complex)->complex)^2^2->complex`]
    STF_LEVEL_UNIT_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!j. j < n ==> finite_gl_embedding (k:A ring)
     ((reps:num->((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2) j) IN
       group_carrier (general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[STF_FRAME_CLAUSES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`;
    `\(j:num) (y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
        if y IN group_carrier (general_linear_group(adele_ring k))
        then cbd_level_unit (k:A ring) (U:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) fa
               (group_mul (general_linear_group(adele_ring (k:A
                 ring)):((((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
                  (group_inv (general_linear_group(adele_ring (k:A
                    ring)):((((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->
                        bool))^2^2)group)
                     (finite_gl_embedding k
                       ((reps:num->((A->bool)->(num->A->bool)#
                         (num->A->bool)->bool)^2^2) j))) y)
        else Cx(&0)`;
    `v:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`]
        STF_CONV_OP_VSUM) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`general_linear_group(adele_ring (k:A
      ring)):((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
          `general_linear_topology (adele_ring (k:A ring)) (adele_topology
            k):((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
      `cbd_level_unit (k:A ring) (U:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) fa`;
      `group_inv (general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
         (finite_gl_embedding (k:A ring)
           ((reps:num->((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)
             j))`]
      CONTINUOUS_COMPACT_SUPPORT_LEFT_TRANSLATE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING; GROUP_INV];
      REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum {j:num | j < n}
      (\j. Cx c0 *
           cbd_arch_conv (k:A ring) fa v
             (ring_matrix_mul (adele_ring k) (x:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                (finite_gl_embedding k ((reps:num->((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool)^2^2) j))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `cbd_level_unit (k:A ring)
      (U:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) fa`;
      `v:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
          `x:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `finite_gl_embedding (k:A ring) ((reps:num->((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2) j):(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
      STFD_CONV_OP_LEFT_TRANSLATE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "unit" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN ASM_SIMP_TAC[];
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT]]);;

(* ------------------------------------------------------------------------- *)
(* STF_LEVEL_DOUBLE_COSET: the double coset form of STF_LEVEL_UNIT. From     *)
(* STFD_LEVEL_DOUBLE_COSET_SYSTEM with the finite Hecke coset system of      *)
(* HECKE_COSET_SYSTEM_COMPACT_OPEN (Uf is compact and open); g_j is the      *)
(* image of the j-th representative, which lies in Uf hf.                    *)
(* ------------------------------------------------------------------------- *)

let STF_LEVEL_DOUBLE_COSET = prove
 (`!(k:A ring) s U
   (h:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
   fa.
     number_field k /\ cbd_level k s U /\
     h IN finite_adelic_gl_subgroup k /\
     (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
          ~(p IN s)
          ==> local_at k p h IN local_integral_set k p) /\
     fa IN cbd_arch_algebra k (cbd_ktypes k)
     ==> ?f c (m:num) gj.
            cbd_test_fn k (cbd_ktypes k) U s f /\
            ~(c = Cx(&0)) /\
            0 < m /\
            (!j. j < m
                 ==> ?u u'. u IN U /\ u' IN U /\
                            gj j =
                            ring_matrix_mul (adele_ring k)
                              (ring_matrix_mul (adele_ring k) u h) u') /\
            !v x. continuous_map
                    (general_linear_topology (adele_ring k)
                       (adele_topology k),
                     euclidean) v /\
                  (!y u. y IN group_carrier
                                (general_linear_group(adele_ring k)) /\
                         u IN U
                         ==> v(ring_matrix_mul (adele_ring k) y u) = v y) /\
                  x IN group_carrier(general_linear_group(adele_ring k))
                  ==> conv_op k f v x =
                      c * vsum {j | j < m}
                            (\j. cbd_arch_conv k fa v
                                   (ring_matrix_mul (adele_ring k) x
                                      (gj j)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))) THEN
  REWRITE_TAC[GSYM IMAGE_FINITE_GL_EMBEDDING; IN_IMAGE] THEN
  DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `hf:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[STF_LOCAL_AT_FINITE_GL_EMBEDDING]) THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
     {ring_0(ring_of_integers k)}) /\ ~(p IN s)
        ==> ((lambda i j. ((hf:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2)$i$j)
            p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN local_integral_set
              k p`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
    STF_LEVEL_FINITE_PART) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2.
     finite_gl_embedding (k:A ring) c IN (U:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) ==> c IN
         group_carrier (general_linear_group
           (finite_adele_ring(ring_of_integers k)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP STF_LEVEL_FACTS) THEN
  MP_TAC(ISPEC `k:A ring` STF_TOPOLOGICAL_GROUP_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`general_linear_group (finite_adele_ring(ring_of_integers (k:A
    ring))):(((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)group`;
      `general_linear_topology (finite_adele_ring(ring_of_integers (k:A ring)))
        (finite_adele_topology(ring_of_integers
          k)):(((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)topology`;
            `{w0:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2 |
              finite_gl_embedding (k:A ring) w0 IN (U:(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)}`;
                  `hf:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`]
    HECKE_COSET_SYSTEM_COMPACT_OPEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN
    `reps:num->((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "rc") ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `U:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
    STFD_LEVEL_DOUBLE_COSET_SYSTEM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPECL [`hf:((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2`; `fa:((A->complex)->complex)^2^2->complex`;
        `n:num`;
                     `reps:num->((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool)^2^2`]))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`; `Cx c0`;
       `n:num`;
    `\j:num. finite_gl_embedding (k:A ring)
      ((reps:num->((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2)
        j):(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC STF_PURE_IMP_TEST_FN THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[CX_INJ] THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "rc" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2` (X_CHOOSE_THEN `w':((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`finite_gl_embedding (k:A ring) (w:((A->bool)->(num->A->bool)#
       (num->A->bool)->bool)^2^2):(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`; `group_id
           (general_linear_group(adele_ring (k:A
             ring)):((((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`]
                 THEN
    SUBGOAL_THEN `(w:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2) IN
      group_carrier (general_linear_group (finite_adele_ring(ring_of_integers
        k)))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
      ASM_SIMP_TAC[STF_FRAME_CLAUSES; GROUP_MUL; GROUP_MUL_RID]];
    REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC]);;

the_interface := cbd_stf_doublecoset_saved_interface;;
type_invention_error := cbd_stf_doublecoset_saved_tie;;
