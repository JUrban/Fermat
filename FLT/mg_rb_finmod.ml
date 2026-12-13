(* ========================================================================= *)
(* Finite modules and an ideal, and two lemmas on the p-adic Tate module.    *)
(*                                                                           *)
(* General lemmas for the proof that the torsion of a Jacobian at a maximal  *)
(* ideal of its Hecke algebra is not zero:                                   *)
(*                                                                           *)
(*  - MODULE_FINITE_IDEAL_TORSION_NONTRIVIAL: let (G,e) be a finite module   *)
(*    over a ring r and j an ideal of r such that no a that acts as zero on  *)
(*    G has a + i = 1 with i in j. Then G has an element other than the      *)
(*    identity that every element of j kills. (Induction on the size of G:   *)
(*    for t in j that does not act as zero, the image of t is a proper       *)
(*    submodule, by the determinant trick, and so is its kernel; the         *)
(*    hypothesis passes to one of the two.)                                  *)
(*  - PADIC_INTEGER_OF_INT_DIVISIBLE: an integer that is p times a p-adic    *)
(*    integer is divisible by p.                                             *)
(*  - BASE_CHANGE_UNIT_PADIC_MULTIPLE: in a module over the integers with a  *)
(*    finite basis, an element whose image in the base change to the p-adic  *)
(*    integers is p times an element is itself p times an element (by the    *)
(*    coordinate functionals of the basis).                                  *)
(*  - TATE_HECKE_REP_TORSION_KILLER_MULTIPLE: if t kills the elements of     *)
(*    order p of a module G, then t maps every element of the p-adic Tate    *)
(*    module of G to p times an element of it (the shifted sequence).        *)
(*                                                                           *)
(* No new definitions. Numeral priority: num, pinned after the needs lines;  *)
(* every numeral and every variable of the statements has its type; the      *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

let mg_rb_finmod_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_jzero_tatehecke.ml";;

let mg_rb_finmod_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Two scalars commute in their action on a module.                          *)
(* ------------------------------------------------------------------------- *)

let MODULE_SMUL_SMUL_SWAP = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) a b x.
        module r (G,e) /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        x IN group_carrier G
        ==> e a (e b x) = e b (e a x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th)]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[RING_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The kernel of a scalar is a submodule.                                    *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_KERNEL_SMUL = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) t.
        module r (G,e) /\ t IN ring_carrier r
        ==> submodule r (G,e) (group_kernel (G,G) (e t))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[submodule] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`b:A`; `x:B`] THEN STRIP_TAC THEN
    CONJ_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `t:A`; `b:A`;
                   `x:B`] MODULE_SMUL_SMUL_SWAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MODULE_ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A finite module on which no element of 1 + j acts as zero has an element  *)
(* other than the identity that the ideal j kills.                           *)
(* ------------------------------------------------------------------------- *)

let MODULE_FINITE_IDEAL_TORSION_NONTRIVIAL = prove
 (`!(r:A ring) (e:A->B->B) j (G:B group).
        module r (G,e) /\ FINITE(group_carrier G) /\ ring_ideal r j /\
        (!a i. a IN ring_carrier r /\ i IN j /\
               (!x. x IN group_carrier G ==> e a x = group_id G)
               ==> ~(ring_add r a i = ring_1 r))
        ==> ?x. x IN group_carrier G /\ ~(x = group_id G) /\
                !t. t IN j ==> e t x = group_id G`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN
   `!n (G:B group).
        CARD(group_carrier G) = n /\
        module (r:A ring) (G,(e:A->B->B)) /\ FINITE(group_carrier G) /\
        ring_ideal r j /\
        (!a i. a IN ring_carrier r /\ i IN j /\
               (!x. x IN group_carrier G ==> e a x = group_id G)
               ==> ~(ring_add r a i = ring_1 r))
        ==> ?x. x IN group_carrier G /\ ~(x = group_id G) /\
                !t. t IN j ==> e t x = group_id G`
   (fun th ->
      GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC(SPEC `CARD(group_carrier(G:B group))` th) THEN
      ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN X_GEN_TAC `G:B group` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hyp"))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  (* The module is not trivial. *)
  SUBGOAL_THEN `?x0:B. x0 IN group_carrier G /\ ~(x0 = group_id G)`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "hyp" (MP_TAC o SPECL [`ring_1 r:A`; `ring_0 r:A`]) THEN
    ASM_SIMP_TAC[RING_1; RING_0; RING_ADD_RZERO; IN_RING_IDEAL_0] THEN
    MODULE_ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!t x. t IN j /\ x IN group_carrier G
          ==> (e:A->B->B) t x = group_id G`
  THENL [EXISTS_TAC `x0:B` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t:A`; `x1:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `t:A`]
    GROUP_HOMOMORPHISM_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `t:A`]
    SUBMODULE_IMAGE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `w2 = IMAGE ((e:A->B->B) t) (group_carrier G)` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  ASM_CASES_TAC `w2:B->bool = group_carrier G` THENL
   [(* The image of t is everything: the determinant trick. *)
    SUBGOAL_THEN
     `finitely_generated_module (r:A ring) (G:B group,e:A->B->B)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      ASM_REWRITE_TAC[FST];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_ideal_product r (G:B group,e:A->B->B) j (group_carrier G) =
      group_carrier G`
    ASSUME_TAC THENL
     [REWRITE_TAC[module_ideal_product] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
      ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC
       `group_carrier G INTER
        {(e:A->B->B) a x | a,x | a IN j /\ x IN group_carrier G}` THEN
      REWRITE_TAC[MODULE_SPAN_SUPERSET_GEN] THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(y:B) IN IMAGE ((e:A->B->B) t) (group_carrier G)`
      MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`t:A`; `x:B`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`]
      MODULE_DETERMINANT_TRICK) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "hyp" (MP_TAC o SPECL
     [`a:A`; `ring_neg r (ring_sub r a (ring_1 r)):A`]) THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_NEG; RING_RULE
     `ring_add r a (ring_neg r (ring_sub r a (ring_1 r))):A = ring_1 r`];
    ALL_TAC] THEN
  (* The image w2 of t and the kernel w1 of t are proper submodules. *)
  SUBGOAL_THEN `(w2:B->bool) PSUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[PSUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `t:A`]
    SUBMODULE_KERNEL_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `w1 = group_kernel (G:B group,G) ((e:A->B->B) t)` THEN
  SUBGOAL_THEN `(w1:B->bool) PSUBSET group_carrier G` ASSUME_TAC THENL
   [REWRITE_TAC[PSUBSET] THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP SUBMODULE_IMP_SUBSET); ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\s:B->bool. (x1:B) IN s`) THEN
    EXPAND_TAC "w1" THEN REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. submodule r (G:B group,e:A->B->B) w /\ w PSUBSET group_carrier G
        ==> group_carrier(subgroup_generated G w) = w /\
            module r (subgroup_generated G w,e) /\ FINITE w /\
            CARD w < CARD(group_carrier G) /\ w SUBSET group_carrier G`
  (LABEL_TAC "sub") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(G:B group)` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CARD_PSUBSET THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!a i. a IN ring_carrier r /\ i IN j /\
          (!x. x IN w1 ==> (e:A->B->B) a x = group_id G)
          ==> ~(ring_add r a i = ring_1 r)`
  THENL
   [(* The hypothesis holds for the kernel: induction. *)
    USE_THEN "sub" (MP_TAC o SPEC `w1:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC `CARD(w1:B->bool)`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `subgroup_generated (G:B group) w1`) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(w1:B->bool) SUBSET group_carrier G` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* Otherwise a + i = 1 with a zero on the kernel: the hypothesis holds   *)
  (* for the image, since a b is zero on G when b is zero on the image.    *)
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `i:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(i:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "sub" (MP_TAC o SPEC `w2:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `CARD(w2:B->bool)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `subgroup_generated (G:B group) w2`) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`b:A`; `i':A`] THEN STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(i':A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "hyp" (MP_TAC o SPECL
     [`ring_mul r a b:A`; `ring_add r (ring_mul r a i') i:A`]) THEN
    MATCH_MP_TAC(TAUT
     `(p /\ q /\ s) /\ u ==> (p /\ q /\ s ==> ~u) ==> F`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL];
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN MODULE_ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `!x:B. x IN w1 ==> (e:A->B->B) a x = group_id G` THEN
      DISCH_THEN MATCH_MP_TAC THEN EXPAND_TAC "w1" THEN
      REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
      CONJ_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `t:A`; `b:A`;
                     `x:B`] MODULE_SMUL_SMUL_SWAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `!x:B. x IN w2 ==> (e:A->B->B) b x = group_id G` THEN
      DISCH_THEN MATCH_MP_TAC THEN
      SUBGOAL_THEN `(e:A->B->B) t x IN IMAGE (e t) (group_carrier G)`
      MP_TAC THENL
       [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      MP_TAC(RING_RULE
       `ring_add r a i = ring_1 r /\ ring_add r b i' = ring_1 r
        ==> ring_add r (ring_mul r a b) (ring_add r (ring_mul r a i') i):A =
            ring_1 r`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(w2:B->bool) SUBSET group_carrier G` THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An integer that is p times a p-adic integer is divisible by p. Proof:     *)
(* the remainder k of n modulo p is p times a p-adic integer as well, and    *)
(* its first approximation is k on the one side and 0 on the other.          *)
(* ------------------------------------------------------------------------- *)

let PADIC_INTEGER_OF_INT_DIVISIBLE = prove
 (`!p n w. prime p /\ w IN ring_carrier(padic_integer_ring p) /\
           ring_of_int (padic_integer_ring p) n =
           ring_mul (padic_integer_ring p)
                    (ring_of_num (padic_integer_ring p) p) w
           ==> (&p:int) divides n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e"))) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:int`; `&p:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "div") STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `n rem (&p:int)` INT_OF_NUM_OF_INT) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `k = num_of_int (n rem (&p:int))` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN
   `ring_of_num (padic_integer_ring p) k =
    ring_mul (padic_integer_ring p) (ring_of_num (padic_integer_ring p) p)
     (ring_sub (padic_integer_ring p) w
        (ring_of_int (padic_integer_ring p) (n div (&p:int))))`
  MP_TAC THENL
   [USE_THEN "e" MP_TAC THEN
    USE_THEN "div" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th]) THEN
    REWRITE_TAC[RING_OF_INT_ADD; RING_OF_INT_MUL; RING_OF_INT_OF_NUM] THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`;
      `ring_of_int (padic_integer_ring p) (n div (&p:int))`;
      `ring_of_num (padic_integer_ring p) p`;
      `ring_of_num (padic_integer_ring p) k`;
      `w:num->int->bool`]
     (RING_RULE
       `!r a b c w:A.
          ring_add r (ring_mul r a b) c = ring_mul r b w
          ==> c = ring_mul r b (ring_sub r w a)`)) THEN
    ASM_REWRITE_TAC[RING_OF_INT; RING_OF_NUM];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `padic_appr p 1`) THEN
  ASM_SIMP_TAC[PADIC_APPR_RING_OF_NUM; PADIC_APPR_MUL; RING_OF_NUM;
               RING_SUB; RING_OF_INT; EXP_1; MOD_REFL; MULT_CLAUSES;
               MOD_0] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `k = 0` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[GSYM INT_OF_NUM_LT];
    ALL_TAC] THEN
  USE_THEN "div" SUBST1_TAC THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* In a module over the integers with a finite basis, an element u whose     *)
(* image 1 (x) u in the base change to the p-adic integers is p times an     *)
(* element is p times an element of the module. For each basis element the   *)
(* coordinate functional extends to a linear form on the base change with    *)
(* values in the p-adic integers, so the coordinates of u are p times        *)
(* p-adic integers, hence divisible by p.                                    *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_UNIT_PADIC_MULTIPLE = prove
 (`!p (G:B group) (e:int->B->B) b u z.
        prime p /\ module integer_ring (G,e) /\
        FINITE b /\ module_basis integer_ring (G,e) b /\
        u IN group_carrier G /\
        z IN group_carrier
              (FST(base_change_module (integer_ring,padic_integer_ring p)
                     (ring_of_int (padic_integer_ring p)) (G,e))) /\
        module_tensor integer_ring
          (algebra_module (integer_ring,padic_integer_ring p)
             (ring_of_int (padic_integer_ring p)),(G,e))
          (ring_1 (padic_integer_ring p)) u =
        SND(base_change_module (integer_ring,padic_integer_ring p)
              (ring_of_int (padic_integer_ring p)) (G,e))
           (ring_of_num (padic_integer_ring p) p) z
        ==> ?v. v IN group_carrier G /\ u = e (&p) v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "te"))))))) THEN
  ABBREV_TAC `zp = padic_integer_ring p` THEN
  ABBREV_TAC `h = ring_of_int (zp:(num->int->bool)ring)` THEN
  SUBGOAL_THEN
   `ring_homomorphism (integer_ring,zp) (h:int->num->int->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP MODULE_BASIS_SUBSET) THEN
  MP_TAC(ISPECL [`integer_ring`; `(G:B group,e:int->B->B)`; `b:B->bool`;
                 `u:B`] MODULE_BASIS_COORDINATES) THEN
  ASM_REWRITE_TAC[FST; SND; INTEGER_RING; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->int` (LABEL_TAC "cu" o SYM)) THEN
  SUBGOAL_THEN `!b0:B. b0 IN b ==> (&p:int) divides c b0` MP_TAC THENL
   [X_GEN_TAC `b0:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `G:B group`; `e:int->B->B`; `b:B->bool`;
                   `b0:B`] MODULE_BASIS_COORDINATE_FUNCTIONAL) THEN
    ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
    DISCH_THEN(X_CHOOSE_THEN `lam:B->int`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lc"))) THEN
    MP_TAC(ISPECL
     [`integer_ring`; `zp:(num->int->bool)ring`; `h:int->num->int->bool`;
      `G:B group`; `e:int->B->B`;
      `ring_additive_group(zp:(num->int->bool)ring)`;
      `ring_mul(zp:(num->int->bool)ring)`;
      `(h:int->num->int->bool) o (lam:B->int)`]
     BASE_CHANGE_MODULE_UNIVERSAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE] THEN
      UNDISCH_TAC
       `module_homomorphism integer_ring
         ((G,e),ring_module integer_ring) (lam:B->int)` THEN
      REWRITE_TAC[module_homomorphism; ring_module; GROUP_HOMOMORPHISM] THEN
      REWRITE_TAC[RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE; o_THM] THEN
      UNDISCH_TAC
       `ring_homomorphism(integer_ring,zp) (h:int->num->int->bool)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `kk:(((num->int->bool)#B->int)->bool)->num->int->bool`
      (CONJUNCTS_THEN2 (LABEL_TAC "kh") (LABEL_TAC "ku" o CONJUNCT1))) THEN
    SUBGOAL_THEN
     `(kk:(((num->int->bool)#B->int)->bool)->num->int->bool) z IN
      ring_carrier zp`
    ASSUME_TAC THENL
     [USE_THEN "kh" (MP_TAC o SPEC `z:((num->int->bool)#B->int)->bool` o
        MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[FST; RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    USE_THEN "kh" (MP_TAC o SPECL
      [`ring_of_num zp p:num->int->bool`;
       `z:((num->int->bool)#B->int)->bool`] o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
    ASM_REWRITE_TAC[RING_OF_NUM; SND] THEN
    USE_THEN "te" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "ku" (MP_TAC o SPEC `u:B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(lam:B->int) u = c (b0:B)` SUBST1_TAC THENL
     [USE_THEN "cu" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
      USE_THEN "lc" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC PADIC_INTEGER_OF_INT_DIVISIBLE THEN
    EXISTS_TAC
     `(kk:(((num->int->bool)#B->int)->bool)->num->int->bool) z` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:B->int` (LABEL_TAC "cd") o
    REWRITE_RULE[int_divides; RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  EXISTS_TAC `group_sum G b (\y:B. (e:int->B->B) (d y) y)` THEN
  REWRITE_TAC[GROUP_SUM] THEN
  MP_TAC(ISPECL
   [`G:B group`; `G:B group`; `(e:int->B->B) (&p)`; `b:B->bool`;
    `\y:B. (e:int->B->B) (d y) y`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
      EXISTS_TAC `integer_ring` THEN ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV];
      MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
      ASM_SIMP_TAC[INTEGER_RING; IN_UNIV]];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "cu" (fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  MP_TAC(ISPECL [`integer_ring`; `G:B group`; `e:int->B->B`]
    MODULE_MUL_SMUL) THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* If t kills the elements of order p of the module G, then t maps every     *)
(* element x of the Tate module of G at p to p times an element of it,       *)
(* namely the sequence n |-> t (x (n + 1)).                                  *)
(* ------------------------------------------------------------------------- *)

let TATE_HECKE_REP_TORSION_KILLER_MULTIPLE = prove
 (`!(r:((num->num)->int)ring) (G:A group) e p t x.
        prime p /\ module r (G,e) /\ t IN ring_carrier r /\
        (!y. y IN group_carrier G /\ group_pow G y p = group_id G
             ==> e t y = group_id G) /\
        x IN group_carrier(tate_module G p)
        ==> ?z. z IN group_carrier(tate_module G p) /\
                tate_hecke_rep e t x =
                tate_module_smul G p (ring_of_num (padic_integer_ring p) p) z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "kill")
     MP_TAC)))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  ASM_SIMP_TAC[IN_TATE_MODULE] THEN DISCH_THEN(LABEL_TAC "x") THEN
  SUBGOAL_THEN
   `!n. (e:((num->num)->int)->A->A) t (x (SUC n)) IN group_carrier G`
  (LABEL_TAC "zc") THENL
   [GEN_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_pow G ((e:((num->num)->int)->A->A) t (x (SUC n))) p =
        e t (x n)`
  (LABEL_TAC "zp") THENL
   [GEN_TAC THEN FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_SMUL_POW th)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_pow G ((e:((num->num)->int)->A->A) t (x (SUC n))) (p EXP n) =
        group_id G`
  (LABEL_TAC "zo") THENL
   [GEN_TAC THEN FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_SMUL_POW th)]) THEN
    USE_THEN "kill" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW; GSYM GROUP_POW_MUL] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[GSYM(CONJUNCT2 EXP)];
    ALL_TAC] THEN
  EXISTS_TAC `\n. (e:((num->num)->int)->A->A) t (x (SUC n))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_TATE_MODULE] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[tate_hecke_rep; tate_module_smul; FUN_EQ_THM] THEN
  X_GEN_TAC `n:num` THEN ASM_SIMP_TAC[PADIC_APPR_RING_OF_NUM] THEN
  USE_THEN "zp" (fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
  USE_THEN "zc" (fun th -> SIMP_TAC[GROUP_POW_EQ; th]) THEN
  MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `p EXP n` THEN
  USE_THEN "zc" (fun th -> SIMP_TAC[GSYM GROUP_POW_EQ_ID; th]) THEN
  USE_THEN "zo" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[CONG_RMOD; CONG_LMOD; CONG_REFL]);;

the_interface := mg_rb_finmod_saved_interface;;
type_invention_error := mg_rb_finmod_saved_tie;;
