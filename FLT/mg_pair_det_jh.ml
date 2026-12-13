(* ========================================================================= *)
(* The operators of J_H(M) on its rational Tate module, and the determinant  *)
(* of a Frobenius element from a similitude pairing.                         *)
(*                                                                           *)
(* Let k be an algebraically closed field, algebraic over the rationals, and *)
(* V the rational Tate module at p of the Jacobian J_H(M) of X_H(M) over k.  *)
(* The operators of the generators of cohcarrier_gens M sp (the Hecke        *)
(* operators at the primes and the diamond operators at the units modulo M)  *)
(* act on V componentwise by pairwise commuting endomorphisms over the       *)
(* p-adic numbers (RATIONAL_TATE_MODULE_GEN_OP_H; GEN_OP_H_COMM), the Galois *)
(* group acts by endomorphisms that commute with them                        *)
(* (RATIONAL_TATE_MODULE_XH_GALOIS), and the diamond operator of every l     *)
(* prime to M lies in the algebra they generate, since it depends on l       *)
(* modulo M only (DIAMOND_H_BAR_CONG, RATIONAL_HECKE_ALGEBRA_H_DIAMOND).     *)
(*                                                                           *)
(* The main theorem (DIAMOND_MUL_COORD_DET_OF_SIMILITUDE_PAIRING): let bf be *)
(* a bilinear form on V with values in the p-adic numbers, alternating and   *)
(* nondegenerate, for which the Hecke and the diamond operators are          *)
(* self-adjoint, and sg an element of the Galois group with                  *)
(* bf (<l> (sg x)) (sg y) = l * bf x y. If b0, b1 form a basis of V over the *)
(* algebra and sg b0 = a b0 + c b1, sg b1 = b b0 + d b1 there, then          *)
(* <l> * (a * d - b * c) = l in the algebra. It is the instance of           *)
(* OPERATOR_SUBALGEBRA_SIMILITUDE_DET_BASIS of FLT/mg_pair_det_alg.ml        *)
(* at the rational Tate module.                                              *)
(* ========================================================================= *)

let mg_pair_det_jh_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g1_defs_h.ml";;
prioritize_complex();; prioritize_int();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_pair_det_alg.ml";;
prioritize_int();; prioritize_num();; prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/xhdiamondcomm.ml";;
type_invention_error := false;;
needs "FLT/mg_ops_diamond.ml";;
type_invention_error := false;;
needs "FLT/mg_ops_galois.ml";;
type_invention_error := false;;
needs "FLT/curvetaterank.ml";;
type_invention_error := false;;
needs "ANT/cyclotomic_galois.ml";;
type_invention_error := true;;

let mg_pair_det_jh_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The field of p-adic numbers is a field of characteristic 0; in            *)
(* particular 1 + 1 is not 0 there. (The characteristic is                   *)
(* PADIC_NUMBER_FIELD_CHAR of FLT/localfield_cyclo.ml, which lies            *)
(* outside the files loaded here: its proof is repeated.)                    *)
(* ------------------------------------------------------------------------- *)

let PADIC_NUMBER_FIELD_FIELD = prove
 (`!p. prime p
       ==> field(padic_number_field p) /\
           ring_char(padic_number_field p) = 0 /\
           ~(ring_add (padic_number_field p)
               (ring_1(padic_number_field p))
               (ring_1(padic_number_field p)) =
             ring_0(padic_number_field p))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_char(padic_number_field p) = 0` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
    REWRITE_TAC[GSYM INTEGER_RING_CHAR] THEN CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS `ring_char(padic_integer_ring p)` THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THENL
     [EXISTS_TAC `padic_integer_map p`;
      EXISTS_TAC `padic_integer_inclusion p`] THEN
    ASM_REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                    RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD) THEN
    ASM_REWRITE_TAC[field_of_fractions] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    FIRST_X_ASSUM(MP_TAC o SPEC `2` o
      GEN_REWRITE_RULE I [RING_CHAR_EQ_0]) THEN
    REWRITE_TAC[ARITH_EQ] THEN
    REWRITE_TAC[ARITH_RULE `2 = SUC 1`; ring_of_num; RING_OF_NUM_1]]);;

(* ------------------------------------------------------------------------- *)
(* The components of an element of the rational Tate module lie in the       *)
(* group.                                                                    *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_TATE_MODULE_COMPONENT = prove
 (`!(gr:A group) p y n.
     abelian_group gr /\ y IN group_carrier(FST(rational_tate_module gr p))
     ==> y n IN group_carrier gr`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[IN_RATIONAL_TATE_MODULE] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The generators of cohcarrier_gens M sp, by cases; the number of a         *)
(* diamond generator is prime to M, and the residue of every number prime to *)
(* M gives a diamond generator.                                              *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_GENS_CLAUSES = prove
 (`(!M (sp:num->bool) l.
      INL l IN cohcarrier_gens M sp <=>
      prime l /\ (~(l IN sp) /\ ~(l divides M) \/ l divides M)) /\
   (!M (sp:num->bool) d.
      INR d IN cohcarrier_gens M sp <=>
      d IN group_carrier(unit_group(integer_mod_ring M)))`,
  REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM] THEN
  SMT_TAC[distinctness "sum"; injectivity "sum"]);;

let COHCARRIER_GENS_DIAMOND_COPRIME = prove
 (`!M (sp:num->bool) d.
     ~(M = 0) /\ INR d IN cohcarrier_gens M sp
     ==> coprime(num_of_int d,M)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COHCARRIER_GENS_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[UNIT_GROUP_INTEGER_MOD_RING; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num`
   (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM]);;

let COHCARRIER_GENS_DIAMOND_MOD = prove
 (`!M (sp:num->bool) l.
     ~(M = 0) /\ coprime(l,M)
     ==> INR (&(l MOD M)) IN cohcarrier_gens M sp`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[COHCARRIER_GENS_CLAUSES; UNIT_GROUP_INTEGER_MOD_RING;
               IN_IMAGE; IN_ELIM_THM] THEN
  EXISTS_TAC `l MOD M` THEN ASM_REWRITE_TAC[MOD_LT_EQ] THEN
  MP_TAC(SPECL [`l:num`; `M:num`] CONG_MOD) THEN
  UNDISCH_TAC `coprime(l,M)` THEN
  SPEC_TAC(`l MOD M`,`r:num`) THEN CONV_TAC NUMBER_RULE);;

(* ========================================================================= *)
(* The operators of J_H(M).                                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The Jacobian is an abelian group; the Hecke operators and the operators   *)
(* of the generators are endomorphisms of it.                                *)
(* ------------------------------------------------------------------------- *)

let XH_PIC0_ABELIAN_GROUP = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool).
     field k
     ==> abelian_group
          (curve_pic0
            (k,laurent_base_change (rational_field,k) h
                 (xh_function_field M H))
            (laurent_const k))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
  REWRITE_TAC[laurent_base_change] THEN
  MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD]);;

let HECKE_OPERATOR_H_ALONG_GROUP_HOMOMORPHISM = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l.
     group_homomorphism
      (curve_pic0
        (k,laurent_base_change (rational_field,k) h
             (xh_function_field M H))
        (laurent_const k),
       curve_pic0
        (k,laurent_base_change (rational_field,k) h
             (xh_function_field M H))
        (laurent_const k))
      (hecke_operator_h_along k h M H l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_operator_h_along] THEN
  COND_CASES_TAC THEN REWRITE_TAC[GROUP_HOMOMORPHISM_TRIVIAL] THEN
  MATCH_MP_TAC HECKE_PIC0_H_BAR_HOMOMORPHISM THEN ASM_REWRITE_TAC[]);;

let GEN_OP_H_GROUP_HOMOMORPHISM = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) gn.
     field k
     ==> group_homomorphism
          (curve_pic0
            (k,laurent_base_change (rational_field,k) h
                 (xh_function_field M H))
            (laurent_const k),
           curve_pic0
            (k,laurent_base_change (rational_field,k) h
                 (xh_function_field M H))
            (laurent_const k))
          (gen_op_h k h M H gn)`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_THEN (CHOOSE_THEN SUBST1_TAC) (ISPEC `gn:num+int` sum_CASES) THEN
  REWRITE_TAC[gen_op_h; HECKE_OPERATOR_H_ALONG_GROUP_HOMOMORPHISM] THEN
  MATCH_MP_TAC DIAMOND_H_BAR_GROUP_HOMOMORPHISM THEN
  ASM_SIMP_TAC[XH_FUNCTION_FIELD_BAR_FIELD_EXTENSION]);;

(* ------------------------------------------------------------------------- *)
(* The diamond operator of d depends on d modulo M only.                     *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_H_BAR_CONG = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) d d'.
     (d == d') (mod M)
     ==> diamond_h_bar k h M H d = diamond_h_bar k h M H d'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[diamond_h_bar] THEN
  SUBGOAL_THEN
   `diamond_aut_h_bar (k:B ring) (h:real->B) M H d =
    diamond_aut_h_bar k h M H d'`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[diamond_aut_h_bar] THEN
  SUBGOAL_THEN
   `!s. is_diamond_aut_h_bar (k:B ring) (h:real->B) M H d s <=>
        is_diamond_aut_h_bar k h M H d' s`
   (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN REWRITE_TAC[is_diamond_aut_h_bar] THEN
  SUBGOAL_THEN
   `(coprime(d,M) <=> coprime(d',M)) /\
    (!a:int. (a == &d) (mod &M) <=> (a == &d') (mod &M))`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(d == d') (mod M)` THEN CONV_TAC NUMBER_RULE;
    UNDISCH_TAC `(d == d') (mod M)` THEN REWRITE_TAC[num_congruent] THEN
    SPEC_TAC(`&M:int`,`z:int`) THEN SPEC_TAC(`&d':int`,`y:int`) THEN
    SPEC_TAC(`&d:int`,`x:int`) THEN CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The operators of two generators commute.                                  *)
(* ------------------------------------------------------------------------- *)

let GEN_OP_H_COMM = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) (sp:num->bool) gn gn' x.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
     gn IN cohcarrier_gens M sp /\ gn' IN cohcarrier_gens M sp /\
     x IN group_carrier
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k))
     ==> gen_op_h k h M H gn (gen_op_h k h M H gn' x) =
         gen_op_h k h M H gn' (gen_op_h k h M H gn x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:B ring) /\ ring_homomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  DISJ_CASES_THEN2 (X_CHOOSE_THEN `q:num` SUBST_ALL_TAC)
                   (X_CHOOSE_THEN `e:int` SUBST_ALL_TAC)
   (ISPEC `gn:num+int` sum_CASES) THEN
  DISJ_CASES_THEN2 (X_CHOOSE_THEN `q':num` SUBST_ALL_TAC)
                   (X_CHOOSE_THEN `e':int` SUBST_ALL_TAC)
   (ISPEC `gn':num+int` sum_CASES) THEN
  REWRITE_TAC[gen_op_h] THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[COHCARRIER_GENS_CLAUSES]) THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`;
                   `q:num`; `q':num`] HECKE_OPERATOR_H_ALONG_COMM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE[COHCARRIER_GENS_CLAUSES]) THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`;
                   `q:num`; `num_of_int e'`]
      HECKE_OPERATOR_H_ALONG_DIAMOND_H_BAR_COMM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE[COHCARRIER_GENS_CLAUSES]) THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`;
                   `q':num`; `num_of_int e`]
      HECKE_OPERATOR_H_ALONG_DIAMOND_H_BAR_COMM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `coprime(num_of_int e,M) /\ coprime(num_of_int e',M)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC COHCARRIER_GENS_DIAMOND_COPRIME THEN
      EXISTS_TAC `sp:num->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`;
                   `num_of_int e`; `num_of_int e'`;
                   `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
      DIAMOND_H_BAR_MUL) THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`;
                   `num_of_int e'`; `num_of_int e`;
                   `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
      DIAMOND_H_BAR_MUL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC MULT_SYM]);;

(* ------------------------------------------------------------------------- *)
(* On the rational Tate module the operators of the generators act           *)
(* componentwise, by endomorphisms over the p-adic numbers that commute.     *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_TATE_MODULE_GEN_OP_H = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) p (sp:num->bool).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\ prime p
     ==> module (padic_number_field p)
          (rational_tate_module
            (curve_pic0
              (k,laurent_base_change (rational_field,k) h
                   (xh_function_field M H))
              (laurent_const k)) p) /\
         (!gn. module_homomorphism (padic_number_field p)
                (rational_tate_module
                  (curve_pic0
                    (k,laurent_base_change (rational_field,k) h
                         (xh_function_field M H))
                    (laurent_const k)) p,
                 rational_tate_module
                  (curve_pic0
                    (k,laurent_base_change (rational_field,k) h
                         (xh_function_field M H))
                    (laurent_const k)) p)
                (\y (n:num). gen_op_h k h M H gn (y n))) /\
         (!gn gn' x.
            gn IN cohcarrier_gens M sp /\ gn' IN cohcarrier_gens M sp /\
            x IN group_carrier
                  (FST(rational_tate_module
                        (curve_pic0
                          (k,laurent_base_change (rational_field,k) h
                               (xh_function_field M H))
                          (laurent_const k)) p))
            ==> (\n:num. gen_op_h k h M H gn (gen_op_h k h M H gn' (x n))) =
                (\n. gen_op_h k h M H gn' (gen_op_h k h M H gn (x n))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`]
    XH_PIC0_ABELIAN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_RATIONAL_TATE_MODULE THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN MATCH_MP_TAC RATIONAL_TATE_MODULE_HOMOMORPHISM THEN
    REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[GEN_OP_H_GROUP_HOMOMORPHISM];
    REPEAT STRIP_TAC THEN ABS_TAC THEN MATCH_MP_TAC GEN_OP_H_COMM THEN
    EXISTS_TAC `sp:num->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RATIONAL_TATE_MODULE_COMPONENT THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An element of the Galois group acts on the Jacobian by an endomorphism,   *)
(* and on the rational Tate module by an endomorphism over the p-adic        *)
(* numbers that commutes with the operators of the generators.               *)
(* ------------------------------------------------------------------------- *)

let XH_PIC0_GALOIS_GROUP_HOMOMORPHISM = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) sg.
     field k /\ ring_homomorphism(rational_field,k) h /\
     sg IN group_carrier(galois_group (rational_field,k) h)
     ==> group_homomorphism
          (curve_pic0
            (k,laurent_base_change (rational_field,k) h
                 (xh_function_field M H))
            (laurent_const k),
           curve_pic0
            (k,laurent_base_change (rational_field,k) h
                 (xh_function_field M H))
            (laurent_const k))
          (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_automorphism (k:B ring) sg` ASSUME_TAC THENL
   [UNDISCH_TAC
     `sg IN group_carrier(galois_group (rational_field,k) (h:real->B))` THEN
    SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k:B ring,k) sg` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_PIC0_IMAGE_HOMOMORPHISM THEN
  EXISTS_TAC `sg:B->B` THEN
  ASM_SIMP_TAC[XH_FUNCTION_FIELD_BAR_FIELD_EXTENSION;
               LAURENT_COEFFMAP_CONST] THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
  MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_BAR_COEFFMAP_AUTOMORPHISM THEN
  ASM_REWRITE_TAC[]);;

let RATIONAL_TATE_MODULE_XH_GALOIS = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) p (sp:num->bool) sg.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\ prime p /\
     sg IN group_carrier(galois_group (rational_field,k) h)
     ==> module_homomorphism (padic_number_field p)
          (rational_tate_module
            (curve_pic0
              (k,laurent_base_change (rational_field,k) h
                   (xh_function_field M H))
              (laurent_const k)) p,
           rational_tate_module
            (curve_pic0
              (k,laurent_base_change (rational_field,k) h
                   (xh_function_field M H))
              (laurent_const k)) p)
          (rational_galois_rep
            (\s. IMAGE (frag_extend (frag_of o
                          IMAGE (laurent_coeffmap (k,k) s)))) sg) /\
         (!gn x.
            gn IN cohcarrier_gens M sp /\
            x IN group_carrier
                  (FST(rational_tate_module
                        (curve_pic0
                          (k,laurent_base_change (rational_field,k) h
                               (xh_function_field M H))
                          (laurent_const k)) p))
            ==> rational_galois_rep
                 (\s. IMAGE (frag_extend (frag_of o
                               IMAGE (laurent_coeffmap (k,k) s)))) sg
                 (\n. gen_op_h k h M H gn (x n)) =
                (\n. gen_op_h k h M H gn
                      (rational_galois_rep
                        (\s. IMAGE (frag_extend (frag_of o
                                      IMAGE (laurent_coeffmap (k,k) s)))) sg
                        x n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:B ring) /\ ring_homomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`]
    XH_PIC0_ABELIAN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[rational_galois_rep] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RATIONAL_TATE_MODULE_HOMOMORPHISM THEN
    REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[XH_PIC0_GALOIS_GROUP_HOMOMORPHISM];
    REPEAT STRIP_TAC THEN ABS_TAC THEN
    MATCH_MP_TAC GALOIS_SMUL_GEN_OP_H_COMM THEN
    EXISTS_TAC `sp:num->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RATIONAL_TATE_MODULE_COMPONENT THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The diamond operator of a number l prime to M, on the rational Tate       *)
(* module, is an element of the algebra of the operators.                    *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_HECKE_ALGEBRA_H_DIAMOND = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) p (sp:num->bool) l.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\ prime p /\
     coprime(l,M)
     ==> RESTRICTION
          (group_carrier
            (FST(rational_tate_module
                  (curve_pic0
                    (k,laurent_base_change (rational_field,k) h
                         (xh_function_field M H))
                    (laurent_const k)) p)))
          (\y (n:num). gen_op_h k h M H (INR (&l)) (y n)) IN
         ring_carrier(rational_hecke_algebra_h k h M H p sp)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `p:num`;
                 `sp:num->bool`] RATIONAL_TATE_MODULE_GEN_OP_H) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`padic_number_field p`;
    `FST(rational_tate_module
          (curve_pic0
            (k:B ring,
             laurent_base_change (rational_field,k) (h:real->B)
               (xh_function_field M H))
            (laurent_const k)) p)`;
    `SND(rational_tate_module
          (curve_pic0
            (k:B ring,
             laurent_base_change (rational_field,k) (h:real->B)
               (xh_function_field M H))
            (laurent_const k)) p)`;
    `cohcarrier_gens M sp`;
    `\gn y (n:num). gen_op_h (k:B ring) (h:real->B) M H gn (y n)`]
   OPERATOR_SUBALGEBRA_FACTS) THEN
  REWRITE_TAC[PAIR; GSYM rational_hecke_algebra_h] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `INR(&(l MOD M)):num+int` o el 6 o CONJUNCTS) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC COHCARRIER_GENS_DIAMOND_MOD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[gen_op_h; NUM_OF_INT_OF_NUM] THEN
  SUBGOAL_THEN
   `diamond_h_bar (k:B ring) (h:real->B) M H (l MOD M) =
    diamond_h_bar k h M H l`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC DIAMOND_H_BAR_CONG THEN REWRITE_TAC[CONG_MOD]);;

(* ========================================================================= *)
(* The determinant of a Frobenius element from a similitude pairing: for a   *)
(* bilinear form bf on the rational Tate module, alternating, nondegenerate, *)
(* with the Hecke and diamond operators self-adjoint, and an element sg of   *)
(* the Galois group with bf (<l> (sg x)) (sg y) = l * bf x y, the matrix     *)
(* (a b; c d) of sg in a basis b0, b1 over the algebra of the operators has  *)
(* <l> * (a * d - b * c) = l.                                                *)
(* ========================================================================= *)

let DIAMOND_MUL_COORD_DET_OF_SIMILITUDE_PAIRING = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) p (sp:num->bool) bf b0 b1 l sg
    a b c d.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
     prime p /\ coprime(l,M) /\
     sg IN group_carrier(galois_group (rational_field,k) h) /\
     (!y. y IN group_carrier
                (FST(rational_tate_module
                      (curve_pic0
                        (k,laurent_base_change (rational_field,k) h
                             (xh_function_field M H))
                        (laurent_const k)) p))
          ==> module_homomorphism (padic_number_field p)
               (rational_tate_module
                 (curve_pic0
                   (k,laurent_base_change (rational_field,k) h
                        (xh_function_field M H))
                   (laurent_const k)) p,
                ring_module(padic_number_field p))
               (\x. bf x y)) /\
     (!x. x IN group_carrier
                (FST(rational_tate_module
                      (curve_pic0
                        (k,laurent_base_change (rational_field,k) h
                             (xh_function_field M H))
                        (laurent_const k)) p))
          ==> module_homomorphism (padic_number_field p)
               (rational_tate_module
                 (curve_pic0
                   (k,laurent_base_change (rational_field,k) h
                        (xh_function_field M H))
                   (laurent_const k)) p,
                ring_module(padic_number_field p))
               (bf x)) /\
     (!x. x IN group_carrier
                (FST(rational_tate_module
                      (curve_pic0
                        (k,laurent_base_change (rational_field,k) h
                             (xh_function_field M H))
                        (laurent_const k)) p))
          ==> bf x x = ring_0(padic_number_field p)) /\
     (!x. x IN group_carrier
                (FST(rational_tate_module
                      (curve_pic0
                        (k,laurent_base_change (rational_field,k) h
                             (xh_function_field M H))
                        (laurent_const k)) p)) /\
          (!y. y IN group_carrier
                     (FST(rational_tate_module
                           (curve_pic0
                             (k,laurent_base_change (rational_field,k) h
                                  (xh_function_field M H))
                             (laurent_const k)) p))
               ==> bf x y = ring_0(padic_number_field p))
          ==> x = group_id
                   (FST(rational_tate_module
                         (curve_pic0
                           (k,laurent_base_change (rational_field,k) h
                                (xh_function_field M H))
                           (laurent_const k)) p))) /\
     (!q x y.
        prime q /\
        x IN group_carrier
              (FST(rational_tate_module
                    (curve_pic0
                      (k,laurent_base_change (rational_field,k) h
                           (xh_function_field M H))
                      (laurent_const k)) p)) /\
        y IN group_carrier
              (FST(rational_tate_module
                    (curve_pic0
                      (k,laurent_base_change (rational_field,k) h
                           (xh_function_field M H))
                      (laurent_const k)) p))
        ==> bf (\n. hecke_operator_h_along k h M H q (x n)) y =
            bf x (\n. hecke_operator_h_along k h M H q (y n))) /\
     (!e x y.
        coprime(e,M) /\
        x IN group_carrier
              (FST(rational_tate_module
                    (curve_pic0
                      (k,laurent_base_change (rational_field,k) h
                           (xh_function_field M H))
                      (laurent_const k)) p)) /\
        y IN group_carrier
              (FST(rational_tate_module
                    (curve_pic0
                      (k,laurent_base_change (rational_field,k) h
                           (xh_function_field M H))
                      (laurent_const k)) p))
        ==> bf (\n. diamond_h_bar k h M H e (x n)) y =
            bf x (\n. diamond_h_bar k h M H e (y n))) /\
     (!x y.
        x IN group_carrier
              (FST(rational_tate_module
                    (curve_pic0
                      (k,laurent_base_change (rational_field,k) h
                           (xh_function_field M H))
                      (laurent_const k)) p)) /\
        y IN group_carrier
              (FST(rational_tate_module
                    (curve_pic0
                      (k,laurent_base_change (rational_field,k) h
                           (xh_function_field M H))
                      (laurent_const k)) p))
        ==> bf (\n. diamond_h_bar k h M H l
                     (rational_galois_rep
                       (\s. IMAGE (frag_extend (frag_of o
                                     IMAGE (laurent_coeffmap (k,k) s)))) sg
                       x n))
               (rational_galois_rep
                 (\s. IMAGE (frag_extend (frag_of o
                               IMAGE (laurent_coeffmap (k,k) s)))) sg y) =
            ring_mul (padic_number_field p)
              (ring_of_num (padic_number_field p) l) (bf x y)) /\
     module_basis (rational_hecke_algebra_h k h M H p sp)
       (FST(rational_tate_module
             (curve_pic0
               (k,laurent_base_change (rational_field,k) h
                    (xh_function_field M H))
               (laurent_const k)) p),
        (\t y. t y)) {b0,b1} /\
     a IN ring_carrier(rational_hecke_algebra_h k h M H p sp) /\
     b IN ring_carrier(rational_hecke_algebra_h k h M H p sp) /\
     c IN ring_carrier(rational_hecke_algebra_h k h M H p sp) /\
     d IN ring_carrier(rational_hecke_algebra_h k h M H p sp) /\
     rational_galois_rep
      (\s. IMAGE (frag_extend (frag_of o
                    IMAGE (laurent_coeffmap (k,k) s)))) sg b0 =
     group_mul
       (FST(rational_tate_module
             (curve_pic0
               (k,laurent_base_change (rational_field,k) h
                    (xh_function_field M H))
               (laurent_const k)) p))
       (a b0) (c b1) /\
     rational_galois_rep
      (\s. IMAGE (frag_extend (frag_of o
                    IMAGE (laurent_coeffmap (k,k) s)))) sg b1 =
     group_mul
       (FST(rational_tate_module
             (curve_pic0
               (k,laurent_base_change (rational_field,k) h
                    (xh_function_field M H))
               (laurent_const k)) p))
       (b b0) (d b1)
     ==> ring_mul (rational_hecke_algebra_h k h M H p sp)
           (RESTRICTION
             (group_carrier
               (FST(rational_tate_module
                     (curve_pic0
                       (k,laurent_base_change (rational_field,k) h
                            (xh_function_field M H))
                       (laurent_const k)) p)))
             (\y (n:num). gen_op_h k h M H (INR (&l)) (y n)))
           (ring_sub (rational_hecke_algebra_h k h M H p sp)
              (ring_mul (rational_hecke_algebra_h k h M H p sp) a d)
              (ring_mul (rational_hecke_algebra_h k h M H p sp) b c)) =
         ring_of_num (rational_hecke_algebra_h k h M H p sp) l`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 7 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `p:num`;
                 `sp:num->bool`; `l:num`]
    RATIONAL_HECKE_ALGEBRA_H_DIAMOND) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `p:num`;
                 `sp:num->bool`; `sg:B->B`]
    RATIONAL_TATE_MODULE_XH_GALOIS) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `p:num`;
                 `sp:num->bool`] RATIONAL_TATE_MODULE_GEN_OP_H) THEN
  MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun fq -> DISCH_THEN(fun fo -> DISCH_THEN(fun fg ->
   DISCH_THEN(fun fd -> DISCH_THEN(fun hyp ->
    let hs = CONJUNCTS hyp in
    let frv = MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (CONJUNCT1 fg) in
    MP_TAC(REWRITE_RULE[PAIR; GSYM rational_hecke_algebra_h] (ISPECL
     [`padic_number_field p`;
      `FST(rational_tate_module
            (curve_pic0
              (k:B ring,
               laurent_base_change (rational_field,k) (h:real->B)
                 (xh_function_field M H))
              (laurent_const k)) p)`;
      `SND(rational_tate_module
            (curve_pic0
              (k:B ring,
               laurent_base_change (rational_field,k) (h:real->B)
                 (xh_function_field M H))
              (laurent_const k)) p)`;
      `cohcarrier_gens M sp`;
      `\gn y (n:num). gen_op_h (k:B ring) (h:real->B) M H gn (y n)`;
      `bf:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->int->bool)#(num->int->bool)->bool`;
      `rational_galois_rep
        (\s. IMAGE (frag_extend (frag_of o
                      IMAGE (laurent_coeffmap (k:B ring,k) s)))) (sg:B->B)`;
      `RESTRICTION
        (group_carrier
          (FST(rational_tate_module
                (curve_pic0
                  (k:B ring,
                   laurent_base_change (rational_field,k) (h:real->B)
                     (xh_function_field M H))
                  (laurent_const k)) p)))
        (\y (n:num). gen_op_h (k:B ring) (h:real->B) M H (INR (&l)) (y n))`;
      `l:num`;
      `b0:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `b1:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `a:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
         num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `b:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
         num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `c:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
         num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `d:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
         num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
     OPERATOR_SUBALGEBRA_SIMILITUDE_DET_BASIS)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[fq; fo; fg; fd] THEN REWRITE_TAC hs THEN CONJ_TAC THENL
       [REWRITE_TAC[FORALL_SUM_THM; gen_op_h; COHCARRIER_GENS_CLAUSES] THEN
        CONJ_TAC THENL
         [REPEAT STRIP_TAC THEN MATCH_MP_TAC(el 4 hs) THEN
          ASM_REWRITE_TAC[];
          REPEAT STRIP_TAC THEN MATCH_MP_TAC(el 5 hs) THEN
          ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC COHCARRIER_GENS_DIAMOND_COPRIME THEN
          EXISTS_TAC `sp:num->bool` THEN
          ASM_REWRITE_TAC[COHCARRIER_GENS_CLAUSES]];
        REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[frv; RESTRICTION_DEFINED] THEN
        REWRITE_TAC[gen_op_h; NUM_OF_INT_OF_NUM] THEN
        MATCH_MP_TAC(el 6 hs) THEN ASM_REWRITE_TAC[]];
      DISCH_THEN ACCEPT_TAC]))))));;

the_interface := mg_pair_det_jh_saved_interface;;
type_invention_error := mg_pair_det_jh_saved_tie;;
