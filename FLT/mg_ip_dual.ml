(* ========================================================================= *)
(* THE TORIC PART OF THE TORSION OF J_0(N p) AT A PLACE OVER p, BY THE WEIL  *)
(* PAIRING.                                                                  *)
(*                                                                           *)
(* Let k be an algebraically closed field that is algebraic over the         *)
(* rational field through h, N a nonzero number, p an odd prime that does    *)
(* not divide N and (v,m) a place of k over p. For the chosen covering of    *)
(* X_0(N p) at (v,m) (FLT/mg_ip_defs.ml) the finite part fin n =             *)
(* mg_ip_fin k h N p (v,m) n is the set of the good classes killed by n, and *)
(* the toric part toric n = mg_ip_toric k h N p (v,m) n is the set of the    *)
(* classes of fin n that are orthogonal to fin n for a Weil pairing of the   *)
(* level n, n nonzero. The file proves, from the two statements on the       *)
(* finite part (the inertia group displaces every class killed by n into fin *)
(* n; fin n is a subgroup that the decomposition group maps into itself):    *)
(*  - MG_IP_TORIC_INERTIA: an element of the inertia group that raises the   *)
(*    n-th roots of unity to the power c acts on toric n as the power c.     *)
(*  - MG_IP_TORIC_OF_ORTHOGONAL: a class killed by p^j that is orthogonal to *)
(*    fin (p^j) lies in toric (p^j): the orthogonal of fin (p^j) is          *)
(*    isotropic, because an inertia element squares the roots of unity of    *)
(*    order dividing p^j and p is odd, and fin (p^j) is its own double       *)
(*    orthogonal.                                                            *)
(*  - MG_IP_TORIC_SUBGROUP: toric n is a subgroup for n nonzero.             *)
(*  - MG_IP_TORIC_DECOMPOSITION: the decomposition group maps toric n into   *)
(*    itself.                                                                *)
(*  - MG_IP_P3: the four statements in one.                                  *)
(* The general theorems on orthogonal complements are those of FLT/          *)
(* mg_weil_orth.ml; the facts on the function field and on the inertia group *)
(* those of FLT/mg_ip_dual_base.ml. MG_IP_TORIC_EXPAND and                   *)
(* MG_IP_TORIC_PAIRING unfold the toric part.                                *)
(*                                                                           *)
(* The file needs FLT/mg_ip_hecke.ml first (MG_IP_P2; it brings              *)
(* FLT/mg_ip_cover.ml with MG_IP_P1, FLT/mg_ip_exists.ml and                 *)
(* FLT/mg_ip_defs.ml, and every file is read as in a first load of that      *)
(* file), then FLT/mg_ip_dual_base.ml and FLT/mg_weil_orth.ml; its           *)
(* text is read with num on top, then real, then int, and the interface and  *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)

let mg_ip_dual_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ip_hecke.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_exists.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_cover.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_dual_base.ml";;
type_invention_error := false;;
needs "FLT/mg_weil_orth.ml";;
type_invention_error := true;;

let mg_ip_dual_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The toric part unfolded: by its definition, and by any pairing of the     *)
(* level.                                                                    *)
(* ------------------------------------------------------------------------- *)

let MG_IP_TORIC_EXPAND = prove
 (`!(k:A ring) (h:real->A) N p v m n x.
        x IN mg_ip_toric k h N p (v,m) n <=>
        x IN mg_ip_fin k h N p (v,m) n /\ ~(n = 0) /\
        ?e. curve_divisorial_weil_pairing
              (k,modular_function_field_bar k h (N * p)) (laurent_const k)
              n e /\
            !y. y IN mg_ip_fin k h N p (v,m) n ==> e x y = ring_1 k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mg_ip_toric; mg_ip_fin] THEN
  MG_IP_COVER_GEN_TAC THEN REWRITE_TAC[IN_CURVE_COVER_TORIC]);;

let MG_IP_TORIC_PAIRING = prove
 (`!(k:A ring) (h:real->A) N p v m n e x.
        field_extension (k,modular_function_field_bar k h (N * p))
                        (laurent_const k) /\
        ~(n = 0) /\
        curve_divisorial_weil_pairing
          (k,modular_function_field_bar k h (N * p)) (laurent_const k) n e
        ==> (x IN mg_ip_toric k h N p (v,m) n <=>
             x IN mg_ip_fin k h N p (v,m) n /\
             !y. y IN mg_ip_fin k h N p (v,m) n ==> e x y = ring_1 k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mg_ip_toric; mg_ip_fin] THEN
  MG_IP_COVER_GEN_TAC THEN REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC CURVE_COVER_TORIC_PAIRING);;

(* ------------------------------------------------------------------------- *)
(* The two statements on the finite part without the abbreviations: it is a  *)
(* subgroup, and the decomposition group maps it into itself.                *)
(* ------------------------------------------------------------------------- *)

let MG_IP_FIN_FACTS = prove
 (`!(k:A ring) (h:real->A) (N:num) (p:num) v m.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p
    ==> (!n. mg_ip_fin k h N p (v,m) n subgroup_of jzero k h (N * p)) /\
        (!n sg x.
           sg IN group_carrier(decomposition_group (rational_field,k) h m) /\
           x IN mg_ip_fin k h N p (v,m) n
           ==> IMAGE (frag_extend (frag_of o
                        IMAGE (laurent_coeffmap (k,k) sg))) x IN
               mg_ip_fin k h N p (v,m) n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MG_IP_P2) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Terms and tactics of the proofs: the class type, the function field, the  *)
(* curve facts of the level N p, the action of an element of the Galois      *)
(* group.                                                                    *)
(* ------------------------------------------------------------------------- *)

let mg_ip3_cls_ty =
  `:((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool`;;

let mg_ip3_e =
  mk_var("e",mk_fun_ty mg_ip3_cls_ty (mk_fun_ty mg_ip3_cls_ty `:A`));;

let mg_ip3_field = `modular_function_field_bar (k:A ring) h (N * p)`;;

let mg_ip3_act = `laurent_coeffmap (k:A ring,k) sg`;;

(* The curve facts, labelled fk hh cz fx ex co.                              *)

let MG_IP3_CURVE_TAC : tactic =
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N * p`]
    MODULAR_FUNCTION_FIELD_BAR_CURVE_FACTS) THEN
  ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ] THEN
  INTRO_TAC "fk hh cz fx ex co";;

(* From the assumption lab (sg in the inertia or the decomposition group):   *)
(* sg is in the Galois group, and it acts semilinearly: ga ka gk.            *)

let MG_IP3_GALOIS_TAC lab : tactic =
  SUBGOAL_THEN
   `sg IN group_carrier(galois_group (rational_field,k) (h:real->A))`
  ASSUME_TAC THENL
   [USE_THEN lab MP_TAC THEN
    REWRITE_TAC[inertia_group; decomposition_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N * p`; `sg:A->A`]
    MODULAR_FUNCTION_FIELD_BAR_GALOIS_SEMILINEAR) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "ga ka gk";;

(* ------------------------------------------------------------------------- *)
(* The inertia group acts on the toric part by the exponent of the roots of  *)
(* unity.                                                                    *)
(* ------------------------------------------------------------------------- *)

let MG_IP_TORIC_INERTIA = prove
 (`!(k:A ring) (h:real->A) (N:num) (p:num) v m n sg (c:num) x.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
    sg IN group_carrier(inertia_group (rational_field,k) h
                          (subring_generated k v) m) /\
    (!z. z IN ring_carrier k /\ ring_pow k z n = ring_1 k
         ==> sg z = ring_pow k z c) /\
    x IN mg_ip_toric k h N p (v,m) n
    ==> IMAGE (frag_extend (frag_of o
                 IMAGE (laurent_coeffmap (k,k) sg))) x =
        group_pow (jzero k h (N * p)) x c`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac al nz pp p2 pn vl si tc xt" THEN
  MG_IP3_CURVE_TAC THEN MG_IP3_GALOIS_TAC "si" THEN
  USE_THEN "xt" (MP_TAC o GEN_REWRITE_RULE I [MG_IP_TORIC_EXPAND]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xf") (CONJUNCTS_THEN2
    (LABEL_TAC "n0") (X_CHOOSE_THEN mg_ip3_e
      (CONJUNCTS_THEN2 (LABEL_TAC "pe") (LABEL_TAC "xo"))))) THEN
  USE_THEN "xf" (STRIP_ASSUME_TAC o MATCH_MP MG_IP_FIN_SUBSET_TORSION) THEN
  MP_TAC(ISPECL
   [`k:A ring`; mg_ip3_field; `laurent_const (k:A ring)`; `n:num`;
    mg_ip3_e; `mg_ip_fin (k:A ring) h N p (v,m) n`; mg_ip3_act; `sg:A->A`;
    `c:num`; mk_var("x",mg_ip3_cls_ty)]
   CURVE_WEIL_ORTHOGONAL_SEMILINEAR) THEN
  ASM_REWRITE_TAC[GSYM jzero] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC (mk_var("y",mg_ip3_cls_ty)) THEN STRIP_TAC THEN
  MATCH_MP_TAC MG_IP_P1 THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A class killed by p^j that is orthogonal to the finite part lies in the   *)
(* toric part.                                                               *)
(* ------------------------------------------------------------------------- *)

let MG_IP_TORIC_OF_ORTHOGONAL = prove
 (`!(k:A ring) (h:real->A) (N:num) (p:num) v m j e u.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
    curve_divisorial_weil_pairing
      (k,modular_function_field_bar k h (N * p)) (laurent_const k)
      (p EXP j) e /\
    u IN group_carrier(jzero k h (N * p)) /\
    group_pow (jzero k h (N * p)) u (p EXP j) = group_id(jzero k h (N * p)) /\
    (!x. x IN mg_ip_fin k h N p (v,m) (p EXP j) ==> e u x = ring_1 k)
    ==> u IN mg_ip_toric k h N p (v,m) (p EXP j)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac al nz pp p2 pn vl pe uc ut uo" THEN
  MG_IP3_CURVE_TAC THEN
  SUBGOAL_THEN `~(p EXP j = 0)` (LABEL_TAC "n0") THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `N:num`; `p:num`; `v:A->bool`; `m:A->bool`;
    `p EXP j`; mg_ip3_e; mk_var("u",mg_ip3_cls_ty)]
   MG_IP_TORIC_PAIRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `v:A->bool`;
                 `m:A->bool`; `j:num`] QBAR_RATIONAL_INERTIA_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:A->A`
    (CONJUNCTS_THEN2 (LABEL_TAC "si") (LABEL_TAC "tc"))) THEN
  MG_IP3_GALOIS_TAC "si" THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`; `p:num`; `v:A->bool`;
                 `m:A->bool`] MG_IP_FIN_FACTS) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "fsub fdp" THEN
  MP_TAC(ISPECL
   [`k:A ring`; mg_ip3_field; `laurent_const (k:A ring)`; `p EXP j`;
    mg_ip3_e; `mg_ip_fin (k:A ring) h N p (v,m) (p EXP j)`; mg_ip3_act;
    `sg:A->A`; `2`; mk_var("u",mg_ip3_cls_ty)]
   CURVE_WEIL_ORTHOGONAL_SUBSET) THEN
  ASM_REWRITE_TAC[GSYM jzero] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC (mk_var("a",mg_ip3_cls_ty)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP MG_IP_FIN_SUBSET_TORSION) THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC COPRIME_EXP THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ; DIVIDES_PRIME_PRIME; PRIME_2];
    ALL_TAC] THEN
  X_GEN_TAC (mk_var("y",mg_ip3_cls_ty)) THEN STRIP_TAC THEN
  MATCH_MP_TAC MG_IP_P1 THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The toric part is a subgroup, for a nonzero level.                        *)
(* ------------------------------------------------------------------------- *)

let MG_IP_TORIC_SUBGROUP = prove
 (`!(k:A ring) (h:real->A) (N:num) (p:num) v m n.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
    ~(n = 0)
    ==> mg_ip_toric k h N p (v,m) n subgroup_of jzero k h (N * p)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac al nz pp p2 pn vl n0" THEN
  MG_IP3_CURVE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N * p`; `n:num`]
    MODULAR_FUNCTION_FIELD_BAR_WEIL_PAIRING_EXISTS) THEN
  ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN mg_ip3_e (LABEL_TAC "pe")) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`; `p:num`; `v:A->bool`;
                 `m:A->bool`] MG_IP_FIN_FACTS) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "fsub fdp" THEN
  SUBGOAL_THEN
   `mg_ip_toric (k:A ring) h N p (v,m) n =
    mg_ip_fin k h N p (v,m) n INTER
    {u | u IN group_carrier(jzero k h (N * p)) /\
         group_pow (jzero k h (N * p)) u n = group_id(jzero k h (N * p)) /\
         !a. a IN mg_ip_fin k h N p (v,m) n ==> e u a = ring_1 k}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC (mk_var("u",mg_ip3_cls_ty)) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `N:num`; `p:num`; `v:A->bool`; `m:A->bool`;
      `n:num`; mg_ip3_e; mk_var("u",mg_ip3_cls_ty)]
     MG_IP_TORIC_PAIRING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MG_IP_FIN_SUBSET_TORSION) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[jzero] THEN
  MATCH_MP_TAC CURVE_WEIL_ORTHOGONAL_SUBGROUP THEN
  ASM_REWRITE_TAC[GSYM jzero] THEN
  X_GEN_TAC (mk_var("a",mg_ip3_cls_ty)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP MG_IP_FIN_SUBSET_TORSION) THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The decomposition group maps the toric part into itself.                  *)
(* ------------------------------------------------------------------------- *)

let MG_IP_TORIC_DECOMPOSITION = prove
 (`!(k:A ring) (h:real->A) (N:num) (p:num) v m n sg x.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
    sg IN group_carrier(decomposition_group (rational_field,k) h m) /\
    x IN mg_ip_toric k h N p (v,m) n
    ==> IMAGE (frag_extend (frag_of o
                 IMAGE (laurent_coeffmap (k,k) sg))) x IN
        mg_ip_toric k h N p (v,m) n`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac al nz pp p2 pn vl sd xt" THEN
  MG_IP3_CURVE_TAC THEN MG_IP3_GALOIS_TAC "sd" THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`; `p:num`; `v:A->bool`;
                 `m:A->bool`] MG_IP_FIN_FACTS) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "fsub fdp" THEN
  USE_THEN "xt" (MP_TAC o GEN_REWRITE_RULE I [MG_IP_TORIC_EXPAND]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xf") (CONJUNCTS_THEN2
    (LABEL_TAC "n0") (X_CHOOSE_THEN mg_ip3_e
      (CONJUNCTS_THEN2 (LABEL_TAC "pe") (LABEL_TAC "xo"))))) THEN
  USE_THEN "xf" (STRIP_ASSUME_TAC o MATCH_MP MG_IP_FIN_SUBSET_TORSION) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `N:num`; `p:num`; `v:A->bool`; `m:A->bool`;
    `n:num`; mg_ip3_e;
    mk_comb(`IMAGE (frag_extend (frag_of o
                      IMAGE (laurent_coeffmap (k:A ring,k) sg)))`,
            mk_var("x",mg_ip3_cls_ty))]
   MG_IP_TORIC_PAIRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONJ_TAC THENL
   [USE_THEN "fdp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; mg_ip3_field; `laurent_const (k:A ring)`; `n:num`;
    mg_ip3_e; `mg_ip_fin (k:A ring) h N p (v,m) n`; mg_ip3_act; `sg:A->A`;
    mk_var("x",mg_ip3_cls_ty)]
   CURVE_WEIL_ORTHOGONAL_IMAGE) THEN
  ASM_REWRITE_TAC[GSYM jzero] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC (mk_var("a",mg_ip3_cls_ty)) THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MG_IP_FIN_SUBSET_TORSION) THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "fdp" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The four statements in one.                                               *)
(* ------------------------------------------------------------------------- *)

let MG_IP_P3 = prove
 (`!(k:A ring) (h:real->A) (N:num) (p:num) v m.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p
    ==> let jp = jzero k h (N * p)
        and gal = \sg. IMAGE (frag_extend (frag_of o
                          IMAGE (laurent_coeffmap (k,k) sg)))
        and ip = group_carrier(inertia_group (rational_field,k) h
                                 (subring_generated k v) m)
        and dp = group_carrier(decomposition_group (rational_field,k) h m)
        and fin = mg_ip_fin k h N p (v,m)
        and toric = mg_ip_toric k h N p (v,m) in
        (!n sg (c:num) x.
            sg IN ip /\
            (!z. z IN ring_carrier k /\ ring_pow k z n = ring_1 k
                 ==> sg z = ring_pow k z c) /\
            x IN toric n
            ==> gal sg x = group_pow jp x c) /\
        (!j e u.
            curve_divisorial_weil_pairing
              (k,modular_function_field_bar k h (N * p)) (laurent_const k)
              (p EXP j) e /\
            u IN group_carrier jp /\
            group_pow jp u (p EXP j) = group_id jp /\
            (!x. x IN fin (p EXP j) ==> e u x = ring_1 k)
            ==> u IN toric (p EXP j)) /\
        (!n. ~(n = 0) ==> toric n subgroup_of jp) /\
        (!n sg x. sg IN dp /\ x IN toric n ==> gal sg x IN toric n)`,
  let kv = [`k:A ring`; `h:real->A`; `N:num`; `p:num`; `v:A->bool`;
            `m:A->bool`] in
  let cv s = mk_var(s,mg_ip3_cls_ty) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MP_TAC(ISPECL (kv @ [`n:num`; `sg:A->A`; `c:num`; cv "x"])
      MG_IP_TORIC_INERTIA) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL (kv @ [`j:num`; mg_ip3_e; cv "u"])
      MG_IP_TORIC_OF_ORTHOGONAL) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL (kv @ [`n:num`]) MG_IP_TORIC_SUBGROUP) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL (kv @ [`n:num`; `sg:A->A`; cv "x"])
      MG_IP_TORIC_DECOMPOSITION) THEN
    ASM_REWRITE_TAC[]]);;

the_interface := mg_ip_dual_saved_interface;;
type_invention_error := mg_ip_dual_saved_tie;;
