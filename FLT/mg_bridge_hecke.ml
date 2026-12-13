(* ========================================================================= *)
(* J_0(N) as the Jacobian J_H(N) of the subgroup H of all units: the fields, *)
(* the Hecke correspondences and the diamond operators.                      *)
(*                                                                           *)
(* H is the set {x:int | coprime(x,&N)}; its group Gamma_H(N) is Gamma_0(N)  *)
(* (CB1_UNITS, FLT/mg_bridge_field.ml), and the q-expansion function field   *)
(* of Gamma_0(N) over the rationals is the function field of level N         *)
(* (CB1_QEXP_GAMMA0_RAT). So the field of level H over k is the field        *)
(* modular_function_field_bar k h N of FLT/jzerohecke.ml                     *)
(* (CB1_XH_UNITS_BAR), the group of classes of degree zero is jzero k h N    *)
(* (CB1_PIC0_UNITS), and the definitions of the Hecke correspondences of     *)
(* level H (FLT/xhhecke.ml) and of X_0(N) agree word for word after this:    *)
(* the top field at l is the function field of level N l, and the            *)
(* q-expansion along l is defined on the field of level N                    *)
(* (CB1_HECKE_UNITS). The diamond operators of level H are the identity      *)
(* (CB1_DIAMOND_UNITS): a diamond automorphism covers the identity of the    *)
(* field over the rationals, since the slash by a matrix of Gamma_0(N)       *)
(* fixes the forms of Gamma_0(N).                                            *)
(*                                                                           *)
(* Two statements on J_0(N) follow from the theorems on J_H: the Hecke       *)
(* operators at the primes commute (CB1_J0_COMM, from GEN_OP_H_COMM of       *)
(* FLT/mg_pair_det_jh.ml) and their inputs hold (CB1_J0_INPUTS, from         *)
(* HECKE_DIAMOND_INPUTS_H_ALL of FLT/mg_ops_inputs_h.ml).                    *)
(*                                                                           *)
(* General lemma: GAMMA0_INTER_MUL (Gamma_0(N) meets Gamma_0(N l) in         *)
(* Gamma_0(N l)).                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 16 theorems of this file are kept.  *)

let mg_bridge_hecke_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_bridge_field.ml";;
type_invention_error := false;;
needs "FLT/mg_pair_det_jh.ml";;
type_invention_error := false;;
needs "FLT/mg_ops_exchange.ml";;

let mg_bridge_hecke_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_INTER_MUL = prove
 (`!N l. congruence_subgroup_0 N INTER congruence_subgroup_0 (N * l) =
  congruence_subgroup_0 (N * l)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EXTENSION; FORALL_MAT2; IN_INTER; IN_CONGRUENCE_SUBGROUP_0_MAT2]
  THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  SPEC_TAC(`&l:int`,`e:int`) THEN SPEC_TAC(`&N:int`,`n:int`) THEN
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(TAUT `(q ==> p) ==> (p /\ q <=> q)`) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(n * e:int) divides c` THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The fields of level H = all units.                                        *)
(* ------------------------------------------------------------------------- *)

let XH_FUNCTION_FIELD_UNITS = prove
 (`!N. ~(N = 0)
       ==> xh_function_field N {x:int | coprime(x,&N)} =
           x0_function_field_full rational_field N`,
  SIMP_TAC[xh_function_field; xh_function_field_c; CB1_UNITS;
           CB1_QEXP_GAMMA0_RAT]);;

let XH_TOP_FUNCTION_FIELD_C_UNITS = prove
 (`!N l. ~(N = 0) /\ ~(l = 0)
         ==> xh_top_function_field_c rational_field N
               {x:int | coprime(x,&N)} (N * l) =
             x0_function_field_full rational_field (N * l)`,
  SIMP_TAC[xh_top_function_field_c; CB1_UNITS; GAMMA0_INTER_MUL;
           CB1_QEXP_GAMMA0_RAT; MULT_EQ_0]);;

let CB1_XH_UNITS_BAR = prove
 (`!(k:B ring) (h:real->B) N.
      ~(N = 0)
      ==> laurent_base_change (rational_field,k) h
            (xh_function_field N {x:int | coprime(x,&N)}) =
          modular_function_field_bar k h N`,
  SIMP_TAC[modular_function_field_bar; XH_FUNCTION_FIELD_UNITS]);;

let CB1_PIC0_UNITS = prove
 (`!(k:B ring) (h:real->B) N.
      ~(N = 0)
      ==> curve_pic0
            (k,laurent_base_change (rational_field,k) h
                 (xh_function_field N {x:int | coprime(x,&N)}))
            (laurent_const k) =
          jzero k h N`,
  SIMP_TAC[jzero; CB1_XH_UNITS_BAR]);;

(* ------------------------------------------------------------------------- *)
(* The two degeneracy maps, the inputs and the Hecke correspondence of level *)
(* H = all units are those of X_0(N).                                        *)
(* ------------------------------------------------------------------------- *)

let HECKE_ALPHA_H_BAR_EQ = prove
 (`!(k:B ring) N (H:int->bool) l.
        hecke_alpha_h_bar k N H l = hecke_alpha_bar k N l`,
  REWRITE_TAC[FUN_EQ_THM; hecke_alpha_h_bar; hecke_alpha_bar]);;

let HECKE_BETA_H_DEFINED_UNITS = prove
 (`!N l. ~(N = 0) /\ ~(l = 0)
         ==> hecke_beta_h_defined N {x:int | coprime(x,&N)} l`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[hecke_beta_h_defined; XH_FUNCTION_FIELD_UNITS;
               XH_TOP_FUNCTION_FIELD_C_UNITS] THEN
  X_GEN_TAC `y:((1->num)->real)#((1->num)->real)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`rational_field`; `\x:real. x`; `N:num`; `l:num`;
    `y:((1->num)->real)#((1->num)->real)->bool`] HECKE_BETA_BAR_IN) THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_RATIONAL_BASE_CHANGE;
               FIELD_RATIONAL_FIELD; RING_HOMOMORPHISM_ID;
               hecke_beta_bar]);;

let HECKE_BETA_H_BAR_UNITS = prove
 (`!(k:B ring) N l.
        ~(N = 0) /\ ~(l = 0)
        ==> hecke_beta_h_bar k N {x:int | coprime(x,&N)} l =
            hecke_beta_bar k N l`,
  SIMP_TAC[FUN_EQ_THM; hecke_beta_h_bar; HECKE_BETA_H_DEFINED_UNITS;
           hecke_beta_h_bar_of; hecke_beta_h_bar_ring_hom_of;
           hecke_beta_bar]);;

let HECKE_PIC0_H_BAR_UNITS = prove
 (`!(k:B ring) (h:real->B) N l.
        ~(N = 0) /\ ~(l = 0)
        ==> hecke_pic0_h_bar k h N {x:int | coprime(x,&N)} l =
            hecke_pic0_bar k h N l`,
  SIMP_TAC[FUN_EQ_THM; hecke_pic0_h_bar; hecke_pic0_bar; hecke_div_h_bar;
           hecke_div_bar; HECKE_BETA_H_BAR_UNITS; HECKE_ALPHA_H_BAR_EQ;
           XH_FUNCTION_FIELD_UNITS; XH_TOP_FUNCTION_FIELD_C_UNITS]);;

let CB1_HECKE_UNITS = prove
 (`!(k:B ring) (h:real->B) N l.
      ~(N = 0)
      ==> (hecke_inputs_h_along k h N {x:int | coprime(x,&N)} l <=>
           hecke_inputs_along k h N l) /\
          hecke_operator_h_along k h N {x:int | coprime(x,&N)} l =
          hecke_operator_along k h N l /\
          gen_op_h k h N {x:int | coprime(x,&N)} (INL l) =
          hecke_operator_along k h N l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `hecke_inputs_h_along (k:B ring) h N {x:int | coprime(x,&N)} l <=>
    hecke_inputs_along k h N l`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `l = 0` THENL
     [ASM_REWRITE_TAC[hecke_inputs_h_along; hecke_inputs_along];
      ASM_SIMP_TAC[hecke_inputs_h_along; hecke_inputs_along;
                   HECKE_BETA_H_DEFINED_UNITS; HECKE_BETA_H_BAR_UNITS;
                   HECKE_ALPHA_H_BAR_EQ; XH_FUNCTION_FIELD_UNITS;
                   XH_TOP_FUNCTION_FIELD_C_UNITS;
                   modular_function_field_bar]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[gen_op_h; hecke_operator_h_along; hecke_operator_along] THEN
  ASM_CASES_TAC `hecke_inputs_along (k:B ring) h N l` THEN
  ASM_REWRITE_TAC[] THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [hecke_inputs_along]) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[HECKE_PIC0_H_BAR_UNITS];
    ASM_SIMP_TAC[CB1_PIC0_UNITS]]);;

(* ========================================================================= *)
(* The Hecke operators of J_0(N): they commute, and their inputs hold.       *)
(* ========================================================================= *)

let CB1_J0_COMM = prove
 (`!(k:B ring) (h:real->B) (N:num).
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0)
    ==> hecke_operators_commute_bar k h N`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_operators_commute_bar] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `N:num`; `{x:int | coprime(x,&N)}`;
    `{}:num->bool`; `INL l:num+int`; `INL l':num+int`] GEN_OP_H_COMM) THEN
  ASM_SIMP_TAC[CB1_UNITS; CB1_PIC0_UNITS; CB1_HECKE_UNITS] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[cohcarrier_gens; IN_UNION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
  CONJ_TAC THEN DISJ1_TAC THENL
   [EXISTS_TAC `l:num`; EXISTS_TAC `l':num`] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

let CB1_J0_INPUTS = prove
 (`!(k:B ring) (h:real->B) (N:num) l.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime l
    ==> hecke_inputs_along k h N l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `N:num`; `{x:int | coprime(x,&N)}`]
   HECKE_DIAMOND_INPUTS_H_ALL) THEN
  ASM_REWRITE_TAC[CB1_UNITS; hecke_diamond_inputs_h_all] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num` o CONJUNCT1) THEN
  ASM_SIMP_TAC[CB1_HECKE_UNITS]);;

(* ========================================================================= *)
(* The diamond operators of level H = all units are the identity.            *)
(* ========================================================================= *)

(* A diamond automorphism of level H = all units covers the identity of the  *)
(* field over the rationals (DIAMOND_AUT_H_BAR_COVERS_SLASH_AUT of           *)
(* FLT/mg_ops_inputs_h.ml at the identity: the slash by a matrix of          *)
(* Gamma_0(N) does not change the q-expansion of a form of Gamma_0(N)); so   *)
(* it fixes the constants and the coefficient images, which generate the     *)
(* field, and outside the field it is the identity as every element of a     *)
(* Galois group.                                                             *)

let DIAMOND_AUT_H_BAR_UNITS = prove
 (`!(k:B ring) (h:real->B) N d.
        field k /\ ring_homomorphism (rational_field,k) h /\ ~(N = 0)
        ==> diamond_aut_h_bar k h N {x:int | coprime(x,&N)} d = I`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `?s. s IN group_carrier
              (galois_group
                (k:B ring,laurent_base_change (rational_field,k) h
                     (xh_function_field N {x:int | coprime(x,&N)}))
                (laurent_const k)) /\
        is_diamond_aut_h_bar k h N {x:int | coprime(x,&N)} d s`
  THENL
   [ALL_TAC;
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP DIAMOND_AUT_H_BAR_OF_NOT)] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP IS_DIAMOND_AUT_H_BAR_DIAMOND_AUT_H_BAR) THEN
  SPEC_TAC(`diamond_aut_h_bar (k:B ring) h N {x:int | coprime(x,&N)} d`,
           `s0:(((1->num)->B)#((1->num)->B)->bool)->
               (((1->num)->B)#((1->num)->B)->bool)`) THEN
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gal") (LABEL_TAC "dia")) THEN
  USE_THEN "dia" (ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [is_diamond_aut_h_bar]) THEN
  MP_TAC(SPECL [`N:num`; `d:num`] GAMMA0_EXISTS_MAT2_A_CONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gd:mat2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `N:num`; `{x:int | coprime(x,&N)}`; `d:num`;
    `gd:mat2`;
    `I:(((1->num)->real)#((1->num)->real)->bool)->
       (((1->num)->real)#((1->num)->real)->bool)`;
    `s0:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`]
   DIAMOND_AUT_H_BAR_COVERS_SLASH_AUT) THEN
  ASM_SIMP_TAC[CB1_UNITS] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(REWRITE_TAC[IN_ELIM_THM] THEN CONV_TAC INTEGER_RULE THEN NO_TAC) THEN
    TRY(MP_TAC(ISPEC
         `galois_group
           (rational_field,qexp_function_field_c rational_field
            (congruence_subgroup_0 N))
           (laurent_const rational_field)` GROUP_ID) THEN
        REWRITE_TAC[GALOIS_GROUP] THEN NO_TAC) THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[I_THM] THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (modular_slash (&w) gd f) = qcoefficient (&1) f /\
      qcoefficient (&1) (modular_slash (&w) gd gg) = qcoefficient (&1) gg`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC MODULAR_FORM_SLASH_INVARIANT THEN
      EXISTS_TAC `congruence_subgroup_0 N` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`f:complex->complex`; `gg:complex->complex`; `pf:(1->num)->int`;
      `pg:(1->num)->int`] LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[is_base_change_aut_of; I_THM] THEN DISCH_TAC THEN
  USE_THEN "gal" (STRIP_ASSUME_TAC o
    REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (laurent_base_change (rational_field,k:B ring) h
        (xh_function_field N {x:int | coprime(x,&N)}),
      laurent_base_change (rational_field,k) h
        (xh_function_field N {x:int | coprime(x,&N)})) s0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`;
    `xh_function_field N {x:int | coprime(x,&N)}`;
    `laurent_base_change (rational_field,k:B ring) h
       (xh_function_field N {x:int | coprime(x,&N)})`;
    `s0:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`;
    `\x:((1->num)->B)#((1->num)->B)->bool. x`]
   LAURENT_BASE_CHANGE_HOMS_EQ) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID] THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; I_THM] THEN
  X_GEN_TAC `z:((1->num)->B)#((1->num)->B)->bool` THEN
  ASM_CASES_TAC
   `(z:((1->num)->B)#((1->num)->B)->bool) IN
    ring_carrier
     (laurent_base_change (rational_field,k:B ring) h
        (xh_function_field N {x:int | coprime(x,&N)}))`
  THENL [ASM_SIMP_TAC[]; ASM_SMT_TAC[permutes]]);;

let DIAMOND_H_BAR_UNITS = prove
 (`!(k:B ring) (h:real->B) N d x.
        field k /\ ring_homomorphism (rational_field,k) h /\ ~(N = 0)
        ==> diamond_h_bar k h N {x:int | coprime(x,&N)} d x = x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[diamond_h_bar; DIAMOND_AUT_H_BAR_UNITS] THEN
  REWRITE_TAC[o_DEF; IMAGE_I; ETA_AX] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; GSYM FRAG_EXPANSION] THEN MESON_TAC[]);;

let CB1_DIAMOND_UNITS = prove
 (`!(k:B ring) (h:real->B) N (d:num) c.
      field k /\ ring_homomorphism (rational_field,k) h /\ ~(N = 0) /\
      c IN group_carrier(jzero k h N)
      ==> diamond_h_bar k h N {x:int | coprime(x,&N)} d c = c`,
  SIMP_TAC[DIAMOND_H_BAR_UNITS]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke and diamond operators of J_H(M) for the subgroup H of all units *)
(* are those of J_0(M). The three antecedents on the inputs and on the       *)
(* fields are theorems (CB1_J0_INPUTS, HECKE_DIAMOND_INPUTS_H_ALL,           *)
(* CB1_XH_UNITS_BAR) and are not used.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_bridge_hecke_saved_interface;;
type_invention_error := mg_bridge_hecke_saved_tie;;
