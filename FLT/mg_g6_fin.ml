(* ========================================================================= *)
(* The statement (FIN) of the theorem ML_G6 and its normalized form.         *)
(*                                                                           *)
(* Let kf be an algebraically closed field of characteristic q in which      *)
(* every element is fixed by a power of the q-th power map, and M a level    *)
(* with q exactly once in M and 5 <= M DIV q. Every class x of order         *)
(* dividing n in Pic0 of the function field of X_1(M) over kf has a divisor  *)
(* that is the lift of a divisor d0 of the field over a finite subfield with *)
(* q^r elements, with n d0 the divisor of a function g0 of that field        *)
(* (G6_FIN). For n prime to q and two nonzero functions da, db of a level    *)
(* r0, the level r can be taken a multiple of r0 and g0 congruent to 1       *)
(* modulo da and modulo db at every place of the level r where da or db is   *)
(* not a unit (S3E_FIN_NORM).                                                *)
(*                                                                           *)
(* The proofs. A class of order dividing n holds a divisor d with n d the    *)
(* divisor of a function g (CURVE_PIC0_TORSION_REP). For S3E_FIN_NORM the    *)
(* pair (d,g) is first changed by a function f into (d + div f, g f^n) with  *)
(* g f^n congruent to 1 to a high order at the zeros of da and db            *)
(* (CURVE_KUMMER_NORMALIZE of FLT/mg_g6_fin_base.ml). Then g and one         *)
(* function with order 1 at all zeros and poles of g lie in the image of     *)
(* the field of some level r (QEXP_FIELD_FINITE_LEVEL), and the descent of   *)
(* divisors (CURVE_DIVISOR_DESCENT) gives d0 (G6_FIN_LEVEL); every place of  *)
(* the level r is the trace of a place over kf (CURVE_PLACE_TRACE_EXISTS),   *)
(* which carries the congruences down.                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 11 theorems of this file are kept.  *)

let mg_g6_fin_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_fin_base.ml";;

let mg_g6_fin_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

let FINITE_INT_BOUND = prove
 (`!(s:A->bool) (f:A->int). FINITE s ==> ?N. !x. x IN s ==> f x <= &N`,
  GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[NOT_IN_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `N:num`) STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `N + num_of_int(abs((f:A->int) a))` THEN
  REWRITE_TAC[IN_INSERT; GSYM INT_OF_NUM_ADD] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `N:num` INT_POS) THEN INT_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC]);;

let FROBENIUS_FIXED_ROOT_OF_UNITY = prove
 (`!(kf:C ring) q.
        field kf /\ 1 < q /\
        (!a. a IN ring_carrier kf
             ==> ?e. 0 < e /\ ring_pow kf a (q EXP e) = a)
        ==> !c. c IN ring_carrier kf
                ==> c = ring_0 kf \/
                    ?e. ~(e = 0) /\ ring_pow kf c e = ring_1 kf`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `c:C = ring_0 kf` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`q:num`; `e:num`] EXP_GT_SELF) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN EXISTS_TAC `q EXP e - 1` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`kf:C ring`; `c:C`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_1; RING_MUL_RID] THEN
  ASM_SIMP_TAC[GSYM(CONJUNCT2 ring_pow)] THEN
  SUBGOAL_THEN `SUC(q EXP e - 1) = q EXP e` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]);;

let CURVE_FINITE_ZEROS_POLES = prove
 (`!k l (h:A->B) z.
        curve_has_principal_divisors (k,l) h /\
        z IN ring_carrier l /\ ~(z = ring_0 l)
        ==> FINITE {w | curve_place (k,l) h w /\ ~(curve_ord l w z = &0)}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_has_principal_divisors] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `z:B`) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `frag_support (d:(B->bool)frag)` THEN
  REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET; IN_ELIM_THM; frag_support] THEN
  ASM_MESON_TAC[]);;

let CURVE_PLACE_DIV_MEM = prove
 (`!k l (h:A->B) w a b.
        curve_place (k,l) h w /\ a IN ring_carrier l /\
        b IN ring_carrier l /\ ~(b = ring_0 l) /\
        (a = ring_0 l \/ curve_ord l w b <= curve_ord l w a)
        ==> ring_div l a b IN w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ASM_CASES_TAC `a:B = ring_0 l` THENL
   [ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div l (a:B) b IN ring_carrier l /\ ~(ring_div l a b = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_div l (a:B) b`] CURVE_PLACE_MEM_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `a:B`;
                 `b:B`] CURVE_ORD_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let CURVE_PLACE_TRACE_NONUNIT = prove
 (`!(k':C ring) (l:B ring) (l':D ring) h' (j:B->D) w' z.
        field_extension (l,l') j /\ curve_place (k',l') h' w' /\
        z IN ring_carrier l /\ ~(z = ring_0 l) /\
        z IN valuation_nonunits l {y | y IN ring_carrier l /\ j y IN w'}
        ==> j z IN w' /\ &0 < curve_ord l' w' (j z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FIELD_EXTENSION_RULES) THEN
  UNDISCH_TAC
   `(z:B) IN valuation_nonunits l
              {y | y IN ring_carrier l /\ (j:B->D) y IN w'}` THEN
  ASM_SIMP_TAC[valuation_nonunits; IN_ELIM_THM; RING_INV] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w':D->bool`;
                 `(j:B->D) z`] CURVE_PLACE_NONUNIT_ORD) THEN
  ASM_SIMP_TAC[]);;

(* A class of order dividing n holds a divisor d with n d the divisor of a   *)
(* function; adding a principal divisor of degree 0 stays in the class.      *)
let CURVE_PIC0_TORSION_REP = prove
 (`!k l (h:A->B) n x.
        field l /\ x IN group_carrier (curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id (curve_pic0 (k,l) h)
        ==> ?d g. d IN x /\
                  d IN group_carrier
                        (free_abelian_group {w | curve_place (k,l) h w}) /\
                  g IN ring_carrier l /\ ~(g = ring_0 l) /\
                  (!w. curve_place (k,l) h w
                       ==> &n * dest_frag d w = curve_ord l w g) /\
                  (!e. e IN curve_principal_divisors (k,l) h /\
                       curve_divisor_degree (k,l) h e = &0
                       ==> frag_add e d IN x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[CURVE_PIC0; IMP_CONJ; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[curve_pic0] THEN
  REWRITE_TAC[GSYM(ISPECL
   [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
    `{d | curve_divisor_degree (k,l) (h:A->B) d = &0}`]
   RIGHT_COSET_SUBGROUP_GENERATED)] THEN
  MP_TAC(ISPECL
   [`subgroup_generated
      (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
      {d | curve_divisor_degree (k,l) h d = &0}`;
    `curve_principal_divisors (k,l) (h:A->B) INTER
     {c | curve_divisor_degree (k,l) h c = &0}`;
    `d:(B->bool)frag`; `n:num`] QUOTIENT_GROUP_POW_EQ_ID) THEN
  ASM_SIMP_TAC[CURVE_PIC0_NORMAL; CURVE_DIVISOR_DEGREE_ZERO; IN_ELIM_THM;
               GROUP_POW_SUBGROUP_GENERATED; FREE_ABELIAN_GROUP_POW] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RIGHT_COSET_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[IN_INTER; curve_principal_divisors; IN_ELIM_THM;
              DEST_FRAG_CMUL] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`d:(B->bool)frag`; `g:B`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
    ASM_SIMP_TAC[REWRITE_RULE[curve_principal_divisors]
      CURVE_PIC0_SUBGROUP];
    X_GEN_TAC `e:(B->bool)frag` THEN REPEAT DISCH_TAC THEN
    REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING;
                IN_INTER] THEN
    MAP_EVERY EXISTS_TAC [`e:(B->bool)frag`; `d:(B->bool)frag`] THEN
    ASM_REWRITE_TAC[FREE_ABELIAN_GROUP]]);;

(* The fields of a finite level and their maps to the field over kf.         *)
let QEXP_FIELD_LEVEL_FACTS = prove
 (`!(kf:C ring) q G r.
        field kf /\ 1 < q /\
        (!a. a IN ring_carrier kf
             ==> ?e. 0 < e /\ ring_pow kf a (q EXP e) = a)
        ==> field (finite_subfield kf q r) /\
            field_extension
             (finite_subfield kf q r,
              qexp_function_field_c (finite_subfield kf q r) G)
             (laurent_const (finite_subfield kf q r)) /\
            field_extension
             (qexp_function_field_c (finite_subfield kf q r) G,
              qexp_function_field_c kf G)
             (laurent_coeffmap (finite_subfield kf q r,kf) I) /\
            (!c. c IN ring_carrier (finite_subfield kf q r)
                 ==> c IN ring_carrier kf /\
                     laurent_coeffmap (finite_subfield kf q r,kf) I
                       (laurent_const (finite_subfield kf q r) c) =
                     laurent_const kf c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (finite_subfield (kf:C ring) q r)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBFIELD_FIELD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`finite_subfield (kf:C ring) q r`; `kf:C ring`; `I:C->C`;
      `G:mat2->bool`] QEXP_FIELD_COEFFMAP_HOM) THEN
    ASM_REWRITE_TAC[FINITE_SUBFIELD_INTO] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`finite_subfield (kf:C ring) q r`; `G:mat2->bool`]
      QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION) THEN
    MP_TAC(ISPECL [`kf:C ring`; `G:mat2->bool`]
      QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[field_extension] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    X_GEN_TAC `c:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`kf:C ring`; `q:num`; `r:num`] FINITE_SUBFIELD_INTO) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(c:C) IN ring_carrier kf` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; I_THM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`finite_subfield (kf:C ring) q r`; `kf:C ring`; `I:C->C`; `c:C`]
     LAURENT_COEFFMAP_CONST) THEN
    ASM_REWRITE_TAC[I_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The descent to a finite level of a divisor d with n d = div g.            *)
(* ------------------------------------------------------------------------- *)

let QEXP_FIELD_DIVISOR_FINITE_LEVEL = prove
 (`!(kf:C ring) q G n r0 d g x.
        field kf /\ 1 < q /\
        (!a. a IN ring_carrier kf
             ==> ?e. 0 < e /\ ring_pow kf a (q EXP e) = a) /\
        x IN ring_carrier (qexp_function_field_c kf G) /\
        finite_extension
         (subfield_generated (qexp_function_field_c kf G)
           (x INSERT IMAGE (laurent_const kf) (ring_carrier kf)),
          qexp_function_field_c kf G) I /\
        ~(n = 0) /\ 0 < r0 /\
        d IN group_carrier
              (free_abelian_group
                {w | curve_place (kf,qexp_function_field_c kf G)
                                 (laurent_const kf) w}) /\
        g IN ring_carrier (qexp_function_field_c kf G) /\
        ~(g = ring_0 (qexp_function_field_c kf G)) /\
        (!w. curve_place (kf,qexp_function_field_c kf G) (laurent_const kf) w
             ==> &n * dest_frag d w =
                 curve_ord (qexp_function_field_c kf G) w g)
        ==> ?r d0 g0.
              0 < r /\ r0 divides r /\
              d0 IN group_carrier
                     (free_abelian_group
                       {w | curve_place
                             (finite_subfield kf q r,
                              qexp_function_field_c (finite_subfield kf q r) G)
                             (laurent_const (finite_subfield kf q r)) w}) /\
              g0 IN ring_carrier
                     (qexp_function_field_c (finite_subfield kf q r) G) /\
              ~(g0 = ring_0
                      (qexp_function_field_c (finite_subfield kf q r) G)) /\
              laurent_coeffmap (finite_subfield kf q r,kf) I g0 = g /\
              (!w. curve_place
                    (finite_subfield kf q r,
                     qexp_function_field_c (finite_subfield kf q r) G)
                    (laurent_const (finite_subfield kf q r)) w
                   ==> &n * dest_frag d0 w =
                       curve_ord
                        (qexp_function_field_c (finite_subfield kf q r) G)
                        w g0) /\
              curve_divisor_lifts (kf,qexp_function_field_c kf G)
                (laurent_const kf)
                (qexp_function_field_c (finite_subfield kf q r) G,
                 laurent_coeffmap (finite_subfield kf q r,kf) I) d0 d /\
              (!w. curve_place
                    (finite_subfield kf q r,
                     qexp_function_field_c (finite_subfield kf q r) G)
                    (laurent_const (finite_subfield kf q r)) w
                   ==> ?p. curve_place (kf,qexp_function_field_c kf G)
                                       (laurent_const kf) p /\
                           {y | y IN ring_carrier
                                      (qexp_function_field_c
                                        (finite_subfield kf q r) G) /\
                                laurent_coeffmap (finite_subfield kf q r,kf)
                                  I y IN p} = w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`kf:C ring`; `G:mat2->bool`]
    QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `sp = {p | curve_place (kf:C ring,qexp_function_field_c kf G)
                          (laurent_const kf) p /\
              ~(curve_ord (qexp_function_field_c kf G) p g = &0)}` THEN
  SUBGOAL_THEN
   `FINITE (sp:((((1->num)->C)#((1->num)->C)->bool)->bool)->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `frag_support
       (d:((((1->num)->C)#((1->num)->C)->bool)->bool)frag)` THEN
    REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN EXPAND_TAC "sp" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; frag_support] THEN
    X_GEN_TAC `p:(((1->num)->C)#((1->num)->C)->bool)->bool` THEN
    STRIP_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o
      SPEC `p:(((1->num)->C)#((1->num)->C)->bool)->bool` o
      check (fun th -> free_in `&n:int` (concl th))) THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `qexp_function_field_c (kf:C ring) G`;
    `laurent_const (kf:C ring)`;
    `sp:((((1->num)->C)#((1->num)->C)->bool)->bool)->bool`;
    `\w:(((1->num)->C)#((1->num)->C)->bool)->bool. &1:int`]
   CURVE_PLACES_APPROX_ORD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXPAND_TAC "sp" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:((1->num)->C)#((1->num)->C)->bool`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `q:num`; `G:mat2->bool`; `r0:num`;
    `g:((1->num)->C)#((1->num)->C)->bool`] QEXP_FIELD_FINITE_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `q:num`; `G:mat2->bool`; `r1:num`;
    `t:((1->num)->C)#((1->num)->C)->bool`] QEXP_FIELD_FINITE_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`kf:C ring`; `q:num`; `G:mat2->bool`; `r1:num`; `r:num`]
    QEXP_FIELD_LEVEL_UP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(g:((1->num)->C)#((1->num)->C)->bool) IN
    IMAGE (laurent_coeffmap (finite_subfield kf q r,kf) I)
          (ring_carrier (qexp_function_field_c (finite_subfield kf q r) G))`
  MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC
   `(t:((1->num)->C)#((1->num)->C)->bool) IN
    IMAGE (laurent_coeffmap (finite_subfield kf q r,kf) I)
          (ring_carrier (qexp_function_field_c (finite_subfield kf q r) G))`
  THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:((1->num)->C)#((1->num)->C)->bool`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:((1->num)->C)#((1->num)->C)->bool`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`kf:C ring`; `q:num`; `G:mat2->bool`; `r:num`]
    QEXP_FIELD_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(g0 = ring_0 (qexp_function_field_c (finite_subfield (kf:C ring) q r) G))`
  ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_neg (concl th) &&
      free_in `laurent_coeffmap (finite_subfield (kf:C ring) q r,kf) I`
              (concl th))) THEN
    REWRITE_TAC[] THEN ASM_SMT_TAC[FIELD_EXTENSION_RULES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place
         (finite_subfield (kf:C ring) q r,
          qexp_function_field_c (finite_subfield kf q r) G)
         (laurent_const (finite_subfield kf q r)) w
        ==> ?p. curve_place (kf,qexp_function_field_c kf G)
                            (laurent_const kf) p /\
                {y | y IN ring_carrier
                           (qexp_function_field_c (finite_subfield kf q r) G)
                             /\
                     laurent_coeffmap (finite_subfield kf q r,kf) I y IN p} =
                w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:(((1->num)->C)#((1->num)->C)->bool)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`finite_subfield (kf:C ring) q r`;
      `qexp_function_field_c (finite_subfield (kf:C ring) q r) G`;
      `kf:C ring`; `qexp_function_field_c (kf:C ring) G`;
      `laurent_const (finite_subfield (kf:C ring) q r)`;
      `laurent_const (kf:C ring)`;
      `laurent_coeffmap (finite_subfield (kf:C ring) q r,kf) I`;
      `x:((1->num)->C)#((1->num)->C)->bool`;
      `w:(((1->num)->C)#((1->num)->C)->bool)->bool`]
     CURVE_PLACE_TRACE_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC FROBENIUS_FIXED_ROOT_OF_UNITY THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`finite_subfield (kf:C ring) q r`;
    `qexp_function_field_c (finite_subfield (kf:C ring) q r) G`;
    `kf:C ring`; `qexp_function_field_c (kf:C ring) G`;
    `laurent_const (finite_subfield (kf:C ring) q r)`;
    `laurent_const (kf:C ring)`;
    `laurent_coeffmap (finite_subfield (kf:C ring) q r,kf) I`;
    `n:num`; `g0:((1->num)->C)#((1->num)->C)->bool`;
    `d:((((1->num)->C)#((1->num)->C)->bool)->bool)frag`]
   CURVE_DIVISOR_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC
       [`c:C`; `w:(((1->num)->C)#((1->num)->C)->bool)->bool`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_SMT_TAC[CURVE_PLACE_IMP];
      X_GEN_TAC `w:(((1->num)->C)#((1->num)->C)->bool)->bool` THEN STRIP_TAC
        THEN
      EXISTS_TAC `t0:((1->num)->C)#((1->num)->C)->bool` THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXPAND_TAC "sp" THEN ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `d0:((((1->num)->C)#((1->num)->C)->bool)->bool)frag`
   STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`r:num`; `d0:((((1->num)->C)#((1->num)->C)->bool)->bool)frag`;
    `g0:((1->num)->C)#((1->num)->C)->bool`] THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[DIVIDES_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* A congruence modulo a function z of a level r0 goes down from the field   *)
(* over kf to the level r, at a place of the level r that is a trace.        *)
(* ------------------------------------------------------------------------- *)

let QEXP_FIELD_LEVEL_CONGRUENCE = prove
 (`!(kf:C ring) q G r0 r z g0.
        field kf /\ 1 < q /\
        (!a. a IN ring_carrier kf
             ==> ?e. 0 < e /\ ring_pow kf a (q EXP e) = a) /\
        r0 divides r /\
        z IN ring_carrier (qexp_function_field_c (finite_subfield kf q r0) G)
          /\
        ~(laurent_coeffmap (finite_subfield kf q r0,kf) I z =
          ring_0 (qexp_function_field_c kf G)) /\
        g0 IN ring_carrier (qexp_function_field_c (finite_subfield kf q r) G)
          /\
        (!p. curve_place (kf,qexp_function_field_c kf G) (laurent_const kf) p
          /\
             &0 < curve_ord (qexp_function_field_c kf G) p
                    (laurent_coeffmap (finite_subfield kf q r0,kf) I z)
             ==> ring_sub (qexp_function_field_c kf G)
                   (laurent_coeffmap (finite_subfield kf q r,kf) I g0)
                   (ring_1 (qexp_function_field_c kf G)) =
                 ring_0 (qexp_function_field_c kf G) \/
                 curve_ord (qexp_function_field_c kf G) p
                   (laurent_coeffmap (finite_subfield kf q r0,kf) I z) <=
                 curve_ord (qexp_function_field_c kf G) p
                   (ring_sub (qexp_function_field_c kf G)
                     (laurent_coeffmap (finite_subfield kf q r,kf) I g0)
                     (ring_1 (qexp_function_field_c kf G))))
        ==> !w p. curve_place (kf,qexp_function_field_c kf G)
                              (laurent_const kf) p /\
                  w = {y | y IN ring_carrier
                                 (qexp_function_field_c
                                   (finite_subfield kf q r) G) /\
                           laurent_coeffmap (finite_subfield kf q r,kf) I y
                           IN p} /\
                  laurent_coeffmap
                    (finite_subfield kf q r0,finite_subfield kf q r) I z IN
                  valuation_nonunits
                    (qexp_function_field_c (finite_subfield kf q r) G) w
                  ==> ring_div
                       (qexp_function_field_c (finite_subfield kf q r) G)
                       (ring_sub
                         (qexp_function_field_c (finite_subfield kf q r) G)
                         g0
                         (ring_1
                           (qexp_function_field_c
                             (finite_subfield kf q r) G)))
                       (laurent_coeffmap
                         (finite_subfield kf q r0,finite_subfield kf q r)
                         I z) IN w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`kf:C ring`; `q:num`; `G:mat2->bool`; `r0:num`]
    QEXP_FIELD_LEVEL_FACTS) THEN
  MP_TAC(ISPECL [`kf:C ring`; `q:num`; `G:mat2->bool`; `r:num`]
    QEXP_FIELD_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`kf:C ring`; `q:num`; `r0:num`; `r:num`]
    FINITE_SUBFIELD_LEVEL_UP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_coeffmap
     (finite_subfield (kf:C ring) q r0,finite_subfield kf q r) I
     (z:((1->num)->C)#((1->num)->C)->bool) IN
    ring_carrier (qexp_function_field_c (finite_subfield kf q r) G) /\
    laurent_coeffmap (finite_subfield kf q r,kf) I
     (laurent_coeffmap
       (finite_subfield (kf:C ring) q r0,finite_subfield kf q r) I z) =
    laurent_coeffmap (finite_subfield kf q r0,kf) I z`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`finite_subfield (kf:C ring) q r0`; `finite_subfield (kf:C ring) q r`;
        `I:C->C`; `G:mat2->bool`] QEXP_FIELD_COEFFMAP_HOM) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`finite_subfield (kf:C ring) q r0`; `finite_subfield (kf:C ring) q r`;
        `kf:C ring`;
        `z:((1->num)->C)#((1->num)->C)->bool`] LAURENT_COEFFMAP_I_COMPOSE) THEN
      ASM_REWRITE_TAC[FINITE_SUBFIELD_INTO] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_MESON_TAC[QEXP_FUNCTION_FIELD_C; SUBSET;
                    RING_CARRIER_SUBFIELD_GENERATED_SUBSET]];
    ALL_TAC] THEN
  ABBREV_TAC
   `z' = laurent_coeffmap
          (finite_subfield (kf:C ring) q r0,finite_subfield kf q r) I
          (z:((1->num)->C)#((1->num)->C)->bool)` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FIELD_EXTENSION_RULES o check
   (fun th -> free_in
     `laurent_coeffmap (finite_subfield (kf:C ring) q r,kf) I` (concl th) &&
     can (MATCH_MP FIELD_EXTENSION_RULES) th)) THEN
  SUBGOAL_THEN
   `laurent_coeffmap (finite_subfield (kf:C ring) q r0,kf) I
     (z:((1->num)->C)#((1->num)->C)->bool) IN
    ring_carrier (qexp_function_field_c kf G)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_RULES]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`w:(((1->num)->C)#((1->num)->C)->bool)->bool`;
    `p:(((1->num)->C)#((1->num)->C)->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `~(z' = ring_0 (qexp_function_field_c (finite_subfield (kf:C ring) q r) G))`
  ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `qexp_function_field_c (finite_subfield (kf:C ring) q r) G`;
    `qexp_function_field_c (kf:C ring) G`; `laurent_const (kf:C ring)`;
    `laurent_coeffmap (finite_subfield (kf:C ring) q r,kf) I`;
    `p:(((1->num)->C)#((1->num)->C)->bool)->bool`;
    `z':((1->num)->C)#((1->num)->C)->bool`] CURVE_PLACE_TRACE_NONUNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `p:(((1->num)->C)#((1->num)->C)->bool)->bool` o check (fun th ->
      is_forall (concl th) && is_disj (rand (snd (dest_forall (concl th))))))
  THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; RING_SUB; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (finite_subfield kf q r,kf) I
     (ring_div (qexp_function_field_c (finite_subfield kf q r) G)
       (ring_sub (qexp_function_field_c (finite_subfield kf q r) G) g0
         (ring_1 (qexp_function_field_c (finite_subfield kf q r) G))) z') =
    ring_div (qexp_function_field_c (kf:C ring) G)
     (ring_sub (qexp_function_field_c kf G)
       (laurent_coeffmap (finite_subfield kf q r,kf) I g0)
       (ring_1 (qexp_function_field_c kf G)))
     (laurent_coeffmap (finite_subfield kf q r0,kf) I z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_div] THEN
    MP_TAC(ISPECL
     [`qexp_function_field_c (finite_subfield (kf:C ring) q r) G`;
      `qexp_function_field_c (kf:C ring) G`;
      `laurent_coeffmap (finite_subfield (kf:C ring) q r,kf) I`]
     RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL
     [`qexp_function_field_c (finite_subfield (kf:C ring) q r) G`;
      `qexp_function_field_c (kf:C ring) G`;
      `laurent_coeffmap (finite_subfield (kf:C ring) q r,kf) I`]
     RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; RING_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `qexp_function_field_c (kf:C ring) G`;
    `laurent_const (kf:C ring)`;
    `p:(((1->num)->C)#((1->num)->C)->bool)->bool`;
    `ring_sub (qexp_function_field_c (kf:C ring) G)
       (laurent_coeffmap (finite_subfield kf q r,kf) I g0)
       (ring_1 (qexp_function_field_c kf G))`;
    `laurent_coeffmap (finite_subfield (kf:C ring) q r0,kf) I
       (z:((1->num)->C)#((1->num)->C)->bool)`] CURVE_PLACE_DIV_MEM) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* The normalized (FIN): the statement S3E_FIN_NORM of the route to G6_S3.   *)
(* ------------------------------------------------------------------------- *)

let S3E_FIN_NORM = prove
 ( `!(kf:C ring) M q n x r0 da db.
     algebraically_closed_field kf /\ prime q /\ ring_char kf = q /\
     (!a. a IN ring_carrier kf
          ==> ?e. 0 < e /\ ring_pow kf a (q EXP e) = a) /\
     ~(M = 0) /\ q divides M /\ ~(q EXP 2 divides M) /\ 5 <= M DIV q /\
     ~(n = 0) /\ coprime(n,q) /\ 0 < r0 /\
     da IN ring_carrier (x1_function_field_c (finite_subfield kf q r0) M) /\
     ~(da = ring_0 (x1_function_field_c (finite_subfield kf q r0) M)) /\
     db IN ring_carrier (x1_function_field_c (finite_subfield kf q r0) M) /\
     ~(db = ring_0 (x1_function_field_c (finite_subfield kf q r0) M)) /\
     x IN group_carrier
           (curve_pic0 (kf,x1_function_field_c kf M) (laurent_const kf)) /\
     group_pow (curve_pic0 (kf,x1_function_field_c kf M) (laurent_const kf))
               x n =
     group_id (curve_pic0 (kf,x1_function_field_c kf M) (laurent_const kf))
     ==> ?r d0 g0 d.
           0 < r /\ r0 divides r /\
           let kq = finite_subfield kf q r in
           let fq = x1_function_field_c kq M
           and cm = laurent_coeffmap (finite_subfield kf q r0,kq) I in
           d0 IN group_carrier
                  (free_abelian_group
                    {w | curve_place (kq,fq) (laurent_const kq) w}) /\
           g0 IN ring_carrier fq /\ ~(g0 = ring_0 fq) /\
           (!w. curve_place (kq,fq) (laurent_const kq) w
                ==> &n * dest_frag d0 w = curve_ord fq w g0) /\
           curve_divisor_lifts (kf,x1_function_field_c kf M)
             (laurent_const kf) (fq,laurent_coeffmap (kq,kf) I) d0 d /\
           d IN x /\
           pic0_kummer_rep n (kf,x1_function_field_c kf M)
             (laurent_const kf) x (laurent_coeffmap (kq,kf) I g0) /\
           (!w. curve_place (kq,fq) (laurent_const kq) w /\
                cm da IN valuation_nonunits fq w
                ==> ring_div fq (ring_sub fq g0 (ring_1 fq)) (cm da) IN w) /\
           (!w. curve_place (kq,fq) (laurent_const kq) w /\
                cm db IN valuation_nonunits fq w
                ==> ring_div fq (ring_sub fq g0 (ring_1 fq)) (cm db) IN w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `1 < q` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_GE_2; ARITH_RULE `2 <= q ==> 1 < q`]; ALL_TAC] THEN
  MP_TAC(ISPECL [`kf:C ring`; `q:num`; `M:num`]
    X1_FIELD_C_FUNCTION_FIELD_CHAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
    `laurent_const (kf:C ring)`; `modular_jq (kf:C ring)`]
   CURVE_OVER_TRANSCENDENTAL_PERFECT) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o MATCH_MP CURVE_OVER_IMP) THEN
  SUBGOAL_THEN `field (x1_function_field_c (kf:C ring) M)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
    `laurent_const (kf:C ring)`; `n:num`;
    `x:((((1->num)->C)#((1->num)->C)->bool)->bool)frag->bool`]
   CURVE_PIC0_TORSION_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:((((1->num)->C)#((1->num)->C)->bool)->bool)frag`
    (X_CHOOSE_THEN `g:((1->num)->C)#((1->num)->C)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "add")))))))) THEN
  MP_TAC(ISPECL [`kf:C ring`; `q:num`; `congruence_subgroup_1 M`; `r0:num`]
    QEXP_FIELD_LEVEL_FACTS) THEN
  REWRITE_TAC[GSYM x1_function_field_c] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FIELD_EXTENSION_RULES o CONJUNCT1 o
             CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `da:((1->num)->C)#((1->num)->C)->bool` (el 3 (CONJUNCTS th)))
      THEN
    MP_TAC(SPEC `da:((1->num)->C)#((1->num)->C)->bool` (el 4 (CONJUNCTS th)))
      THEN
    MP_TAC(SPEC `db:((1->num)->C)#((1->num)->C)->bool` (el 3 (CONJUNCTS th)))
      THEN
    MP_TAC(SPEC `db:((1->num)->C)#((1->num)->C)->bool` (el 4 (CONJUNCTS th))))
      THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `daf = laurent_coeffmap (finite_subfield (kf:C ring) q r0,kf) I
            (da:((1->num)->C)#((1->num)->C)->bool)` THEN
  ABBREV_TAC
   `dbf = laurent_coeffmap (finite_subfield (kf:C ring) q r0,kf) I
            (db:((1->num)->C)#((1->num)->C)->bool)` THEN
  REPEAT DISCH_TAC THEN
  ABBREV_TAC
   `sz = {p | curve_place (kf:C ring,x1_function_field_c kf M)
                          (laurent_const kf) p /\
              ~(curve_ord (x1_function_field_c kf M) p
                (daf:((1->num)->C)#((1->num)->C)->bool) = &0)} UNION
         {p | curve_place (kf:C ring,x1_function_field_c kf M)
                          (laurent_const kf) p /\
              ~(curve_ord (x1_function_field_c kf M) p
                (dbf:((1->num)->C)#((1->num)->C)->bool) = &0)}` THEN
  SUBGOAL_THEN `FINITE (sz:((((1->num)->C)#((1->num)->C)->bool)->bool)->bool)`
    ASSUME_TAC THENL
   [EXPAND_TAC "sz" THEN REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THEN
    MATCH_MP_TAC CURVE_FINITE_ZEROS_POLES THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN sz
        ==> curve_place (kf:C ring,x1_function_field_c kf M)
                        (laurent_const kf)
                          (p:(((1->num)->C)#((1->num)->C)->bool)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "sz" THEN SIMP_TAC[IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`sz:((((1->num)->C)#((1->num)->C)->bool)->bool)->bool`;
    `\p:(((1->num)->C)#((1->num)->C)->bool)->bool. curve_ord
      (x1_function_field_c (kf:C ring) M) p
        (daf:((1->num)->C)#((1->num)->C)->bool)`]
   FINITE_INT_BOUND) THEN
  MP_TAC(ISPECL
   [`sz:((((1->num)->C)#((1->num)->C)->bool)->bool)->bool`;
    `\p:(((1->num)->C)#((1->num)->C)->bool)->bool. curve_ord
      (x1_function_field_c (kf:C ring) M) p
        (dbf:((1->num)->C)#((1->num)->C)->bool)`]
   FINITE_INT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `Nb:num`) THEN
  DISCH_THEN(X_CHOOSE_TAC `Na:num`) THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
    `laurent_const (kf:C ring)`; `modular_jq (kf:C ring)`; `q:num`; `n:num`;
    `sz:((((1->num)->C)#((1->num)->C)->bool)->bool)->bool`;
      `g:((1->num)->C)#((1->num)->C)->bool`; `Na + Nb`] CURVE_KUMMER_NORMALIZE)
        THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `w:(((1->num)->C)#((1->num)->C)->bool)->bool` THEN DISCH_TAC THEN
    EXISTS_TAC `dest_frag (d:((((1->num)->C)#((1->num)->C)->bool)->bool)frag)
      w` THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:((1->num)->C)#((1->num)->C)->bool`
    STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `f:((1->num)->C)#((1->num)->C)->bool` o
    GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:((((1->num)->C)#((1->num)->C)->bool)->bool)frag`
    STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "add" (MP_TAC o SPEC
    `e:((((1->num)->C)#((1->num)->C)->bool)->bool)frag`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN
    EXISTS_TAC `f:((1->num)->C)#((1->num)->C)->bool` THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `frag_add (e:((((1->num)->C)#((1->num)->C)->bool)->bool)frag) d IN
    group_carrier
     (free_abelian_group
       {w | curve_place (kf:C ring,x1_function_field_c kf M)
                        (laurent_const kf) w})`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(e:((((1->num)->C)#((1->num)->C)->bool)->bool)frag) IN
      group_carrier
       (free_abelian_group
         {w | curve_place (kf:C ring,x1_function_field_c kf M)
                          (laurent_const kf) w})` THEN
    UNDISCH_TAC
     `(d:((((1->num)->C)#((1->num)->C)->bool)->bool)frag) IN
      group_carrier
       (free_abelian_group
         {w | curve_place (kf:C ring,x1_function_field_c kf M)
                          (laurent_const kf) w})` THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`e:((((1->num)->C)#((1->num)->C)->bool)->bool)frag`;
      `d:((((1->num)->C)#((1->num)->C)->bool)->bool)frag`] FRAG_SUPPORT_ADD)
        THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (x1_function_field_c (kf:C ring) M) g
      (ring_pow (x1_function_field_c kf M) f n) IN
    ring_carrier (x1_function_field_c kf M) /\
    ~(ring_mul (x1_function_field_c (kf:C ring) M) g
       (ring_pow (x1_function_field_c kf M) f n) =
      ring_0 (x1_function_field_c kf M)) /\
    (!w. curve_place (kf:C ring,x1_function_field_c kf M)
                     (laurent_const kf) w
         ==> &n * dest_frag (frag_add
           (e:((((1->num)->C)#((1->num)->C)->bool)->bool)frag) d) w =
             curve_ord (x1_function_field_c kf M) w
              (ring_mul (x1_function_field_c (kf:C ring) M) g
                (ring_pow (x1_function_field_c kf M) f n)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW; FIELD_MUL_EQ_0; FIELD_POW_EQ_0] THEN
    X_GEN_TAC `w:(((1->num)->C)#((1->num)->C)->bool)->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[DEST_FRAG_ADD] THEN
    MP_TAC(ISPECL
     [`kf:C ring`; `x1_function_field_c (kf:C ring) M`;
      `laurent_const (kf:C ring)`;
        `w:(((1->num)->C)#((1->num)->C)->bool)->bool`;
          `g:((1->num)->C)#((1->num)->C)->bool`;
            `f:((1->num)->C)#((1->num)->C)->bool`; `n:num`]
     CURVE_ORD_MUL_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:(((1->num)->C)#((1->num)->C)->bool)->bool` o
      check (fun th ->
      free_in `dest_frag (d:((((1->num)->C)#((1->num)->C)->bool)->bool)frag)`
        (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:(((1->num)->C)#((1->num)->C)->bool)->bool` o
      check (fun th ->
      free_in `dest_frag (e:((((1->num)->C)#((1->num)->C)->bool)->bool)frag)`
        (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `g' = ring_mul (x1_function_field_c (kf:C ring) M) g
           (ring_pow (x1_function_field_c kf M)
             (f:((1->num)->C)#((1->num)->C)->bool) n)` THEN
  SUBGOAL_THEN
   `!p. curve_place (kf:C ring,x1_function_field_c kf M)
                    (laurent_const kf) p /\
        (&0 < curve_ord (x1_function_field_c kf M) p
          (daf:((1->num)->C)#((1->num)->C)->bool) \/
         &0 < curve_ord (x1_function_field_c kf M) p
           (dbf:((1->num)->C)#((1->num)->C)->bool))
        ==> ring_sub (x1_function_field_c kf M) g'
              (ring_1 (x1_function_field_c kf M)) =
            ring_0 (x1_function_field_c kf M) \/
            curve_ord (x1_function_field_c kf M) p daf <=
            curve_ord (x1_function_field_c kf M) p
              (ring_sub (x1_function_field_c kf M) g'
                (ring_1 (x1_function_field_c kf M))) /\
            curve_ord (x1_function_field_c kf M) p dbf <=
            curve_ord (x1_function_field_c kf M) p
              (ring_sub (x1_function_field_c kf M) g'
                (ring_1 (x1_function_field_c kf M)))`
   (LABEL_TAC "key") THENL
   [X_GEN_TAC `p:(((1->num)->C)#((1->num)->C)->bool)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN `(p:(((1->num)->C)#((1->num)->C)->bool)->bool) IN sz`
      ASSUME_TAC THENL
     [EXPAND_TAC "sz" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[INT_LT_REFL];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:(((1->num)->C)#((1->num)->C)->bool)->bool` o
      check (fun th ->
      free_in `&(Na + Nb):int` (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:(((1->num)->C)#((1->num)->C)->bool)->bool` o
      check (fun th ->
      free_in `&Na:int` (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:(((1->num)->C)#((1->num)->C)->bool)->bool` o
      check (fun th ->
      free_in `&Nb:int` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `ring_sub (x1_function_field_c (kf:C ring) M) g'
        (ring_1 (x1_function_field_c kf M)) =
      ring_0 (x1_function_field_c kf M)` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
    MP_TAC(SPEC `Na:num` INT_POS) THEN MP_TAC(SPEC `Nb:num` INT_POS) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `q:num`; `congruence_subgroup_1 M`; `n:num`; `r0:num`;
    `frag_add (e:((((1->num)->C)#((1->num)->C)->bool)->bool)frag) d`;
      `g':((1->num)->C)#((1->num)->C)->bool`; `modular_jq (kf:C ring)`]
   QEXP_FIELD_DIVISOR_FINITE_LEVEL) THEN
  REWRITE_TAC[GSYM x1_function_field_c] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN
    `d0:((((1->num)->C)#((1->num)->C)->bool)->bool)frag`
   (X_CHOOSE_THEN `g0:((1->num)->C)#((1->num)->C)->bool` STRIP_ASSUME_TAC)))
     THEN
  MAP_EVERY EXISTS_TAC
   [`r:num`; `d0:((((1->num)->C)#((1->num)->C)->bool)->bool)frag`;
     `g0:((1->num)->C)#((1->num)->C)->bool`; `frag_add
       (e:((((1->num)->C)#((1->num)->C)->bool)->bool)frag) d`] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[pic0_kummer_rep] THEN
  (let clause zt =
     X_GEN_TAC `w:(((1->num)->C)#((1->num)->C)->bool)->bool` THEN STRIP_TAC
       THEN
     FIRST_ASSUM(MP_TAC o SPEC `w:(((1->num)->C)#((1->num)->C)->bool)->bool` o
       check (fun th ->
       is_forall (concl th) &&
       type_of (fst (dest_forall (concl th))) =
         `:(((1->num)->C)#((1->num)->C)->bool)->bool` &&
       is_imp (snd (dest_forall (concl th))) &&
       is_exists (rand (snd (dest_forall (concl th)))))) THEN
     ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
     DISCH_THEN(X_CHOOSE_THEN `p:(((1->num)->C)#((1->num)->C)->bool)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
     MP_TAC(ISPECL
      [`kf:C ring`; `q:num`; `congruence_subgroup_1 M`; `r0:num`; `r:num`; zt;
        `g0:((1->num)->C)#((1->num)->C)->bool`]
      QEXP_FIELD_LEVEL_CONGRUENCE) THEN
     REWRITE_TAC[GSYM x1_function_field_c] THEN ASM_REWRITE_TAC[] THEN
     ANTS_TAC THENL
      [X_GEN_TAC `p':(((1->num)->C)#((1->num)->C)->bool)->bool` THEN STRIP_TAC
        THEN
       REMOVE_THEN "key" (MP_TAC o SPEC
         `p':(((1->num)->C)#((1->num)->C)->bool)->bool`) THEN ASM_REWRITE_TAC[]
           THEN
       DISCH_THEN(DISJ_CASES_THEN2
        (fun th -> REWRITE_TAC[th]) (fun th -> REWRITE_TAC[th]));
       ALL_TAC] THEN
     W(fun (_,gl) ->
       DISCH_THEN(MP_TAC o SPECL [rand(rand gl);
         `p:(((1->num)->C)#((1->num)->C)->bool)->bool`])) THEN
     ASM_REWRITE_TAC[] in
   REPEAT CONJ_TAC THENL
    [EXISTS_TAC `frag_add (e:((((1->num)->C)#((1->num)->C)->bool)->bool)frag)
      d` THEN ASM_REWRITE_TAC[];
     clause `da:((1->num)->C)#((1->num)->C)->bool`;
     clause `db:((1->num)->C)#((1->num)->C)->bool`]));;

the_interface := mg_g6_fin_saved_interface;;
type_invention_error := mg_g6_fin_saved_tie;;
