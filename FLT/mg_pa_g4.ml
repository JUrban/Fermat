(* ========================================================================= *)
(* The unit root without the unit hypothesis: for a normalized newform f of  *)
(* weight 2 and level M, an odd prime p not dividing M, and an adic          *)
(* representation rho over a complete discrete valuation ring O with the     *)
(* Frobenius traces of f whose residual representation is absolutely         *)
(* irreducible: if a line is mapped to itself by the decomposition group at  *)
(* a place over p, the inertia group acts trivially on the quotient and the  *)
(* Frobenius elements act there by al, then al^2 - a_p(f) al + p = 0         *)
(* (MG_PA_G4).                                                               *)
(*                                                                           *)
(* How the proof goes. The eigenplane of f (MG_EP_NEWFORM of FLT/            *)
(* mg_eigenplane_rep.ml) gives a representation rc over O itself with a      *)
(* saturated lattice lat in a power of the Tate module of J_0(M), on which   *)
(* the Galois group acts as rc and the Hecke operator at p as a_p(f); rho is *)
(* conjugate to rc over O (equal characteristic polynomials at the Frobenius *)
(* elements, rho residually absolutely irreducible). The line gives an       *)
(* O-linear functional fn on O^2, zero exactly on the line. For a Frobenius  *)
(* element F and a vector x put y = (rc(F)^2 - a_p rc(F) + p) x. At every    *)
(* level n the reduction map kills the components of lat y (the laws of the  *)
(* reduction map and the Eichler-Shimura relation F_* F_* - T F_* + p = 0 in *)
(* characteristic p), and the inertia displacements of lat y lie in the      *)
(* image of the kernel of fn, a subgroup that the decomposition group maps   *)
(* to itself; by MG_PA_KERNEL_INERTIA lat y lies in that image, and since    *)
(* the lattice is saturated fn y is divisible by p^n. So fn y = 0, while fn  *)
(* y = (al^2 - a_p al + p) fn x, and fn x is a unit for a suitable x         *)
(* (MG_PA_G4_FUNCTIONAL). No step uses that a_p(f) is a unit.                *)
(*                                                                           *)
(* No new constant.                                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

let mg_pa_g4_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* The first needs line and the lines of hopforders.ml and of                *)
(* mg_jzero_torsion_module.ml stand here for the order of the load only      *)
(* (curvemultidegree.ml before ANT/number_field_places.ml).                  *)
needs "FLT/curvemultidegree.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/mg_eigenplane_rep.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/hopforders.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/mg_jzero_torsion_module.ml";;
type_invention_error := false;;
needs "FLT/mg_pa_kernel.ml";;
type_invention_error := false;;
needs "FLT/galrepfrob.ml";;
type_invention_error := false;;
needs "FLT/rds_residual.ml";;
type_invention_error := true;;

let mg_pa_g4_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* The elements of J_0(M) over a field on A (for this file only).            *)

new_type_abbrev("mgg_jz",
 `:((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool`);;

(* The elements of the Jacobian over the residue field of a place of that    *)
(* field (for this file only).                                               *)

new_type_abbrev("mgg_jc",
 `:((((1->num)->(A->bool))#((1->num)->(A->bool))->bool)->bool)frag->bool`);;

(* The assumptions with the given labels, handed to a tactic as a list.      *)

let mg_pa_g4_uses (labs:string list) (ttac:thm list -> tactic) : tactic =
  fun (asl,w) -> ttac (map (fun l -> assoc l asl) labs) (asl,w);;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* The component at the level n of the Tate module of an abelian group is a  *)
(* homomorphism into the group and into its p^n-torsion.                     *)

let TATE_MODULE_LEVEL_HOMOMORPHISM_GEN = prove
 (`!(G:A group) p n.
        group_homomorphism (tate_module G p,G) (\x. x n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tate_module] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
  MP_TAC(ISPECL [`\n:num. (G:A group)`; `(:num)`; `n:num`]
    GROUP_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
  REWRITE_TAC[IN_UNIV]);;

(* A multiple of a unit that is zero.                                        *)

let RING_MUL_UNIT_EQ_0 = prove
 (`!(r:A ring) x u.
        x IN ring_carrier r /\ ring_unit r u /\ ring_mul r x u = ring_0 r
        ==> x = ring_0 r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC))
   ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A`; `u:A`; `w:A`] (RING_RULE
   `!(r:A ring) x u w.
        x IN ring_carrier r /\ u IN ring_carrier r /\ w IN ring_carrier r /\
        ring_mul r u w = ring_1 r /\ ring_mul r x u = ring_0 r
        ==> x = ring_0 r`)) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE FUNCTIONAL. k an algebraic closure of the rationals, (v,m) a place    *)
(* over an odd prime p not dividing M; O with an ideal j for which it is     *)
(* complete, p in j; lat a homomorphism of O^2 into the d-fold product of    *)
(* the Tate module of J_0(M) at p, saturated, on which the Galois group acts *)
(* through rc and the Hecke operator at p by the scalar a; fn an O-linear    *)
(* functional on O^2 whose kernel the decomposition group maps to itself,    *)
(* which the inertia group fixes, and which the Frobenius elements multiply  *)
(* by al, with a unit among its values. Then al^2 - a al + p = 0.            *)
(* ========================================================================= *)

let MG_PA_G4_FUNCTIONAL = prove
 (`!(k:A ring) (h:real->A) (O:B ring) j M p v m (rc:(A->A)->B^2^2) d
    (lat:(num->B)->num->num->mgg_jz) a al (fn:(num->B)->B).
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ~(M = 0) /\ prime p /\ ~(p = 2) /\ ~(p divides M) /\
        valuation_lies_over k (v,m) p /\
        ring_ideal O j /\ adically_complete O j /\ ring_of_num O p IN j /\
        a IN ring_carrier O /\ al IN ring_carrier O /\
        group_homomorphism
         (FST(free_module O {i:num | i < dimindex(:2)}),
          product_group {i:num | i < d}
            (\i. tate_module (jzero k h M) p)) lat /\
        (!x n. x IN group_carrier
                     (FST(free_module O {i:num | i < dimindex(:2)}))
               ==> ((!i. i < d ==> lat x i n = group_id(jzero k h M)) <=>
                    ?y. y IN group_carrier
                              (FST(free_module O
                                     {i:num | i < dimindex(:2)})) /\
                        x = SND(free_module O {i:num | i < dimindex(:2)})
                              (ring_of_num O (p EXP n)) y)) /\
        (!sg x i n.
            sg IN group_carrier(galois_group(rational_field,k) h) /\
            x IN group_carrier
                  (FST(free_module O {i:num | i < dimindex(:2)})) /\
            i < d
            ==> lat (matrix_action O rc sg x) i n =
                IMAGE (frag_extend
                        (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                      (lat x i n)) /\
        (!x i n.
            x IN group_carrier
                  (FST(free_module O {i:num | i < dimindex(:2)})) /\
            i < d
            ==> lat (SND(free_module O {i:num | i < dimindex(:2)}) a x) i n =
                hecke_operator_along k h M p (lat x i n)) /\
        group_homomorphism
         (FST(free_module O {i:num | i < dimindex(:2)}),
          ring_additive_group O) fn /\
        (!c x. c IN ring_carrier O /\
               x IN group_carrier
                     (FST(free_module O {i:num | i < dimindex(:2)}))
               ==> fn (SND(free_module O {i:num | i < dimindex(:2)}) c x) =
                   ring_mul O c (fn x)) /\
        (!sg x. sg IN group_carrier
                       (decomposition_group(rational_field,k) h m) /\
                x IN group_carrier
                      (FST(free_module O {i:num | i < dimindex(:2)})) /\
                fn x = ring_0 O
                ==> fn (matrix_action O rc sg x) = ring_0 O) /\
        (!sg x. sg IN group_carrier
                       (inertia_group(rational_field,k) h
                          (subring_generated k v) m) /\
                x IN group_carrier
                      (FST(free_module O {i:num | i < dimindex(:2)}))
                ==> fn (matrix_action O rc sg x) = fn x) /\
        (!sg x. is_frobenius_at (rational_field,k) h (v,m) p sg /\
                x IN group_carrier
                      (FST(free_module O {i:num | i < dimindex(:2)}))
                ==> fn (matrix_action O rc sg x) = ring_mul O al (fn x)) /\
        (?x. x IN group_carrier
                   (FST(free_module O {i:num | i < dimindex(:2)})) /\
             ring_unit O (fn x))
        ==> ring_add O
              (ring_sub O (ring_mul O al al) (ring_mul O a al))
              (ring_of_num O p) = ring_0 O`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_pa_kernel_labels
   ["kac"; "alg"; "mz"; "pr"; "p2"; "pm"; "vlo"; "jid"; "cpl"; "pj"; "ac";
    "alc"; "lhom"; "sat"; "gal"; "hk"; "fhom"; "flin"; "fdec"; "finr";
    "ffr"; "fx"]) THEN
  (* the forms; a Frobenius element at the place *)
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_ALGEBRAIC_CLOSURE_PRIME_SUBFIELD) THEN
  ANTS_TAC THENL
   [USE_THEN "kac" (fun t1 -> USE_THEN "alg" (fun t2 ->
      REWRITE_TAC[t1; t2]));
    ALL_TAC] THEN
  DISCH_THEN(mg_pa_kernel_labels ["ch0"; "gal0"; "ggq"]) THEN
  USE_THEN "kac" (LABEL_TAC "kfld" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  USE_THEN "vlo" (mg_pa_kernel_labels ["vs"; "mm"; "pin"] o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  USE_THEN "pr" (fun pr -> USE_THEN "vlo" (LABEL_TAC "pdiv" o
    CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I
     [MATCH_MP (ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
        VALUATION_LIES_OVER_PRIME) pr])) THEN
  SUBGOAL_THEN
   `?fb. is_frobenius_at (rational_field,k:A ring) h (v,m) p fb`
  (X_CHOOSE_THEN `fb:A->A` (LABEL_TAC "fbf")) THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
      IS_FROBENIUS_AT_EXISTS) THEN
    ANTS_TAC THENL
     [USE_THEN "ch0" (fun t1 -> USE_THEN "gal0" (fun t2 -> USE_THEN "pr"
       (fun t3 -> USE_THEN "vlo" (fun t4 -> REWRITE_TAC[t1; t2; t3; t4]))));
      USE_THEN "ggq" (fun th ->
        REWRITE_TAC[is_frobenius_at; decomposition_group; th])];
    ALL_TAC] THEN
  USE_THEN "fbf" (LABEL_TAC "fbg" o
    MATCH_MP IS_FROBENIUS_AT_IMP_GALOIS_GROUP) THEN
  (* the residue field *)
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_RESIDUE_ALGEBRAICALLY_CLOSED) THEN
  ANTS_TAC THENL
   [USE_THEN "kac" (fun t1 -> USE_THEN "vs" (fun t2 -> USE_THEN "mm"
     (fun t3 -> REWRITE_TAC[t1; t2; t3])));
    DISCH_THEN(LABEL_TAC "kapac")] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_SUBRING_RESIDUE_CHAR) THEN
  ANTS_TAC THENL
   [USE_THEN "vs" (fun t1 -> USE_THEN "mm" (fun t2 -> USE_THEN "pdiv"
     (fun t3 -> REWRITE_TAC[t1; t2; t3])));
    DISCH_THEN(LABEL_TAC "kapch")] THEN
  (* the reduction map with the kernel statement *)
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`; `p:num`; `v:A->bool`;
                 `m:A->bool`] MG_PA_KERNEL_INERTIA) THEN
  ANTS_TAC THENL
   [USE_THEN "kac" (fun t1 -> USE_THEN "alg" (fun t2 -> USE_THEN "mz"
     (fun t3 -> USE_THEN "pr" (fun t4 -> USE_THEN "p2" (fun t5 ->
      USE_THEN "pm" (fun t6 -> USE_THEN "vlo" (fun t7 ->
        REWRITE_TAC[t1; t2; t3; t4; t5; t6; t7])))))));
    ALL_TAC] THEN
  DISCH_THEN(CHOOSE_THEN
   (CONJUNCTS_THEN2 (LABEL_TAC "redl") (LABEL_TAC "ki"))) THEN
  USE_THEN "redl" (mg_pa_kernel_labels
    ["rhom"; "rsur"; "rin"; "rfr"; "rhk"; "rtor"] o
    GEN_REWRITE_RULE I [jzero_reduction_modl]) THEN
  (* J_0(M) and the levels of the lattice *)
  USE_THEN "kfld" (fun fld -> LABEL_TAC "jab"
   (MATCH_MP MODULE_IMP_ABELIAN_GROUP
     (ISPECL [`h:real->A`; `M:num`]
       (MATCH_MP MODULE_HECKE_MODULE_BAR fld)))) THEN
  ABBREV_TAC `Fg = FST(free_module (O:B ring) {i:num | i < dimindex(:2)})` THEN
  ABBREV_TAC `sm = SND(free_module (O:B ring) {i:num | i < dimindex(:2)})` THEN
  ABBREV_TAC `Jz = jzero (k:A ring) (h:real->A) M` THEN
  ABBREV_TAC
   `Jc = jzero_c (quotient_ring (subring_generated (k:A ring) v) m) M` THEN
  SUBGOAL_THEN
   `!x i n. x IN group_carrier Fg /\ i < d
            ==> (lat:(num->B)->num->num->mgg_jz) x i n IN group_carrier Jz /\
                group_pow Jz (lat x i n) (p EXP n) = group_id Jz`
  (LABEL_TAC "lt") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "lhom" (MP_TAC o SPEC `x:num->B` o
      REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT2) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "jab" (fun th -> REWRITE_TAC[MATCH_MP IN_TATE_MODULE th]) THEN
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i n. i < d
          ==> group_homomorphism (Fg,Jz)
               (\x. (lat:(num->B)->num->num->mgg_jz) x i n)`
  (LABEL_TAC "lc") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
    EXISTS_TAC
     `(\y:num->mgg_jz. y n) o (\t:num->num->mgg_jz. t i) o
      (lat:(num->B)->num->num->mgg_jz)` THEN
    REWRITE_TAC[o_THM] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `tate_module (Jz:mgg_jz group) p` THEN
    REWRITE_TAC[TATE_MODULE_LEVEL_HOMOMORPHISM_GEN] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `product_group {i:num | i < d}
        (\i. tate_module (Jz:mgg_jz group) p)` THEN
    USE_THEN "lhom" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`\i:num. tate_module (Jz:mgg_jz group) p`;
                   `{i:num | i < d}`; `i:num`]
      GROUP_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  USE_THEN "fhom" (LABEL_TAC "fcar" o
    REWRITE_RULE[SUBSET; FORALL_IN_IMAGE; RING_ADDITIVE_GROUP] o
    CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  (* the vector y = (F^2 - a F + p) x0 and its value under fn *)
  USE_THEN "fx" (X_CHOOSE_THEN `x0:num->B`
   (CONJUNCTS_THEN2 (LABEL_TAC "x0c") (LABEL_TAC "x0u"))) THEN
  ABBREV_TAC
   `x1 = matrix_action (O:B ring) (rc:(A->A)->B^2^2) fb x0` THEN
  ABBREV_TAC
   `x2 = matrix_action (O:B ring) (rc:(A->A)->B^2^2) fb x1` THEN
  SUBGOAL_THEN
   `(x1:num->B) IN group_carrier Fg /\ (x2:num->B) IN group_carrier Fg`
  (CONJUNCTS_THEN2 (LABEL_TAC "x1c") (LABEL_TAC "x2c")) THENL
   [MAP_EVERY EXPAND_TAC ["x1"; "x2"; "Fg"] THEN
    REWRITE_TAC[MATRIX_ACTION_IN_FREE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c x. c IN ring_carrier O /\ x IN group_carrier Fg
          ==> (sm:B->(num->B)->num->B) c x IN group_carrier Fg`
  (LABEL_TAC "smc") THENL
   [MP_TAC(ISPECL [`O:B ring`;
                   `free_module (O:B ring) {i:num | i < dimindex(:2)}`]
      MODULE_SMUL_GEN) THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN mg_pa_kernel_fold ["Fg"; "sm"] THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `ax1 = (sm:B->(num->B)->num->B) a x1` THEN
  SUBGOAL_THEN `(ax1:num->B) IN group_carrier Fg` (LABEL_TAC "ax1c") THENL
   [EXPAND_TAC "ax1" THEN USE_THEN "smc" MATCH_MP_TAC THEN
    USE_THEN "ac" (fun t1 -> USE_THEN "x1c" (fun t2 ->
      REWRITE_TAC[t1; t2]));
    ALL_TAC] THEN
  ABBREV_TAC
   `yy = group_mul Fg (group_div Fg (x2:num->B) ax1) (group_pow Fg x0 p)` THEN
  SUBGOAL_THEN `(yy:num->B) IN group_carrier Fg` (LABEL_TAC "yc") THENL
   [EXPAND_TAC "yy" THEN MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_DIV THEN
      USE_THEN "x2c" (fun t1 -> USE_THEN "ax1c" (fun t2 ->
        REWRITE_TAC[t1; t2]));
      MATCH_MP_TAC GROUP_POW THEN USE_THEN "x0c" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(fn:(num->B)->B) x1 = ring_mul O al (fn x0) /\
    fn x2 = ring_mul O al (fn x1) /\
    fn ax1 = ring_mul O a (fn x1)`
  (CONJUNCTS_THEN2 (LABEL_TAC "fx1")
    (CONJUNCTS_THEN2 (LABEL_TAC "fx2") (LABEL_TAC "fax"))) THENL
   [MAP_EVERY EXPAND_TAC ["ax1"; "x2"; "x1"] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "ffr" MATCH_MP_TAC THEN
      USE_THEN "fbf" (fun t1 -> USE_THEN "x0c" (fun t2 ->
        REWRITE_TAC[t1; t2]));
      USE_THEN "ffr" MATCH_MP_TAC THEN
      USE_THEN "fbf" (fun t1 -> REWRITE_TAC[t1]) THEN
      MAP_EVERY EXPAND_TAC ["Fg"] THEN
      REWRITE_TAC[MATRIX_ACTION_IN_FREE_MODULE];
      USE_THEN "flin" MATCH_MP_TAC THEN
      USE_THEN "ac" (fun t1 -> REWRITE_TAC[t1]) THEN
      MAP_EVERY EXPAND_TAC ["Fg"] THEN
      REWRITE_TAC[MATRIX_ACTION_IN_FREE_MODULE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(fn:(num->B)->B) yy =
    ring_mul O
     (ring_add O (ring_sub O (ring_mul O al al) (ring_mul O a al))
                 (ring_of_num O p))
     (fn x0)`
  (LABEL_TAC "fyy") THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rhs(concl th)) &&
      fst(dest_var(rhs(concl th))) = "yy")) THEN
    SUBGOAL_THEN
     `group_div Fg (x2:num->B) ax1 IN group_carrier Fg /\
      group_pow Fg (x0:num->B) p IN group_carrier Fg /\
      (fn:(num->B)->B) x0 IN ring_carrier O`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_DIV THEN
        USE_THEN "x2c" (fun t1 -> USE_THEN "ax1c" (fun t2 ->
          REWRITE_TAC[t1; t2]));
        MATCH_MP_TAC GROUP_POW THEN USE_THEN "x0c" ACCEPT_TAC;
        USE_THEN "fcar" MATCH_MP_TAC THEN USE_THEN "x0c" ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "fhom" (fun th ->
      USE_THEN "x2c" (fun t1 -> USE_THEN "ax1c" (fun t2 -> USE_THEN "x0c"
       (fun t3 ->
          ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                       MATCH_MP GROUP_HOMOMORPHISM_DIV th;
                       MATCH_MP GROUP_HOMOMORPHISM_POW th; t1; t2; t3])))) THEN
    ASM_SIMP_TAC[GROUP_POW_RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[group_div; RING_ADDITIVE_GROUP; GSYM ring_sub] THEN
    USE_THEN "fx2" (fun t1 -> USE_THEN "fax" (fun t2 -> USE_THEN "fx1"
     (fun t3 -> REWRITE_TAC[t1; t2; t3]))) THEN
    MATCH_MP_TAC(RING_RULE
     `!(r:B ring) al a c u.
          al IN ring_carrier r /\ a IN ring_carrier r /\
          c IN ring_carrier r /\ u IN ring_carrier r
          ==> ring_add r
                (ring_sub r (ring_mul r al (ring_mul r al u))
                            (ring_mul r a (ring_mul r al u)))
                (ring_mul r c u) =
              ring_mul r
                (ring_add r (ring_sub r (ring_mul r al al) (ring_mul r a al))
                            c) u`) THEN
    USE_THEN "alc" (fun t1 -> USE_THEN "ac" (fun t2 ->
      ASM_REWRITE_TAC[t1; t2; RING_OF_NUM]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!sg. sg IN group_carrier
                 (decomposition_group(rational_field,k:A ring) h m)
          ==> sg IN group_carrier(galois_group(rational_field,k) h)) /\
    (!sg. sg IN group_carrier
                 (inertia_group(rational_field,k:A ring) h
                    (subring_generated k v) m)
          ==> sg IN group_carrier(galois_group(rational_field,k) h))`
  (CONJUNCTS_THEN2 (LABEL_TAC "dsub") (LABEL_TAC "isub")) THENL
   [REWRITE_TAC[INERTIA_GROUP_IMP_GALOIS_GROUP] THEN
    REWRITE_TAC[decomposition_group; GSYM SUBSET;
                GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  (* fn yy lies in every power of j *)
  SUBGOAL_THEN `!n. (fn:(num->B)->B) yy IN ideal_pow O j n`
  (LABEL_TAC "inpow") THENL
   [ALL_TAC;
    USE_THEN "jid" (fun ji -> USE_THEN "cpl" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [MATCH_MP ADICALLY_COMPLETE ji])) THEN
    DISCH_THEN(MP_TAC o SPEC `(fn:(num->B)->B) yy`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "fcar" MATCH_MP_TAC THEN USE_THEN "yc" ACCEPT_TAC;
        USE_THEN "inpow" ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "fyy" SUBST1_TAC THEN DISCH_THEN(LABEL_TAC "fz") THEN
    MATCH_MP_TAC RING_MUL_UNIT_EQ_0 THEN
    EXISTS_TAC `(fn:(num->B)->B) x0` THEN
    USE_THEN "x0u" (fun t1 -> USE_THEN "fz" (fun t2 ->
      REWRITE_TAC[t1; t2])) THEN
    USE_THEN "alc" (fun t1 -> USE_THEN "ac" (fun t2 ->
      SIMP_TAC[RING_ADD; RING_SUB; RING_MUL; RING_OF_NUM; t1; t2]))] THEN
  (* the claim at a level n: the lattice at that level *)
  X_GEN_TAC `n:num` THEN
  ABBREV_TAC
   `Jn = subgroup_generated (Jz:mgg_jz group)
          {z | z IN group_carrier Jz /\
               group_pow Jz z (p EXP n) = group_id Jz}` THEN
  ABBREV_TAC
   `Pn = product_group {i:num | i < d} (\i. (Jn:mgg_jz group))` THEN
  ABBREV_TAC
   `Lm = \x:num->B. RESTRICTION {i:num | i < d}
                     (\i. (lat:(num->B)->num->num->mgg_jz) x i n)` THEN
  SUBGOAL_THEN
   `!x i. i < d
          ==> (Lm:(num->B)->num->mgg_jz) x i =
              (lat:(num->B)->num->num->mgg_jz) x i n`
  (LABEL_TAC "lmx") THENL
   [EXPAND_TAC "Lm" THEN SIMP_TAC[RESTRICTION; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (Fg,Pn) (Lm:(num->B)->num->mgg_jz)`
  (LABEL_TAC "lmh") THENL
   [EXPAND_TAC "Pn" THEN REWRITE_TAC[GROUP_HOMOMORPHISM_COMPONENTWISE] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "Lm" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `\x:num->B. (lat:(num->B)->num->num->mgg_jz) x i n` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      X_GEN_TAC `x:num->B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "lmx" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
    EXPAND_TAC "Jn" THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN
    CONJ_TAC THENL
     [USE_THEN "lc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:num->B` THEN DISCH_TAC THEN
      USE_THEN "lt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "lmh" (LABEL_TAC "lmcar" o
    REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  ABBREV_TAC
   `Lf = {x | x IN group_carrier (Fg:(num->B) group) /\
              (fn:(num->B)->B) x IN {ring_0 (O:B ring)}}` THEN
  SUBGOAL_THEN
   `!x. x IN Lf <=>
        x IN group_carrier Fg /\ (fn:(num->B)->B) x = ring_0 O`
  (LABEL_TAC "lf") THENL
   [EXPAND_TAC "Lf" THEN REWRITE_TAC[IN_ELIM_THM; IN_SING]; ALL_TAC] THEN
  SUBGOAL_THEN `(Lf:(num->B)->bool) subgroup_of Fg`
  (LABEL_TAC "lfsub") THENL
   [EXPAND_TAC "Lf" THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `ring_additive_group (O:B ring)` THEN
    USE_THEN "fhom" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPEC `ring_additive_group (O:B ring)` TRIVIAL_SUBGROUP_OF) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  ABBREV_TAC `Nn = IMAGE (Lm:(num->B)->num->mgg_jz) Lf` THEN
  SUBGOAL_THEN `(Nn:(num->mgg_jz)->bool) subgroup_of Pn`
  (LABEL_TAC "nnsub") THENL
   [EXPAND_TAC "Nn" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `Fg:(num->B) group` THEN
    mg_pa_g4_uses ["lmh"; "lfsub"] REWRITE_TAC;
    ALL_TAC] THEN
  (* the Galois group acts through Lm; the decomposition group keeps Nn *)
  SUBGOAL_THEN
   `!sg x. sg IN group_carrier(galois_group(rational_field,k:A ring) h) /\
           x IN group_carrier Fg
           ==> (Lm:(num->B)->num->mgg_jz)
                 (matrix_action O (rc:(A->A)->B^2^2) sg x) =
               RESTRICTION {i:num | i < d}
                (\i. IMAGE (frag_extend
                       (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                     (Lm x i))`
  (LABEL_TAC "lmg") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "Lm" THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    USE_THEN "gal" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg y. sg IN group_carrier
                  (decomposition_group(rational_field,k:A ring) h m) /\
           y IN Nn
           ==> RESTRICTION {i:num | i < d}
                (\i. IMAGE (frag_extend
                       (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                     ((y:num->mgg_jz) i)) IN Nn`
  (LABEL_TAC "h2") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "Nn" THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sgd")
     (X_CHOOSE_THEN `w:num->B`
       (CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "wl")))) THEN
    USE_THEN "lf" (fun th -> USE_THEN "wl"
     (CONJUNCTS_THEN2 (LABEL_TAC "wc") (LABEL_TAC "wz") o
      GEN_REWRITE_RULE I [th])) THEN
    USE_THEN "dsub" (fun th -> USE_THEN "sgd"
     (LABEL_TAC "sgg" o MATCH_MP th)) THEN
    EXISTS_TAC `matrix_action (O:B ring) (rc:(A->A)->B^2^2) sg w` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "lmg" MATCH_MP_TAC THEN
      mg_pa_g4_uses ["sgg"; "wc"] REWRITE_TAC;
      USE_THEN "lf" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
       [EXPAND_TAC "Fg" THEN REWRITE_TAC[MATRIX_ACTION_IN_FREE_MODULE];
        USE_THEN "fdec" MATCH_MP_TAC THEN
        mg_pa_g4_uses ["sgd"; "wc"; "wz"] REWRITE_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Lm:(num->B)->num->mgg_jz) yy IN group_carrier Pn`
  (LABEL_TAC "h3") THENL
   [USE_THEN "lmcar" MATCH_MP_TAC THEN USE_THEN "yc" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "rhom" (LABEL_TAC "rcar" o
    REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  (* the reduction map kills the components of Lm yy (Eichler-Shimura) *)
  SUBGOAL_THEN
   `!i. i < d
        ==> (red:mgg_jz->mgg_jc) ((Lm:(num->B)->num->mgg_jz) yy i) =
            group_id Jc`
  (LABEL_TAC "h4") THENL
   [X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "id") THEN
    USE_THEN "lmx" (MP_TAC o SPECL [`yy:num->B`; `i:num`]) THEN
    ANTS_TAC THENL [USE_THEN "id" ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "lc" (MP_TAC o SPECL [`i:num`; `n:num`]) THEN
    ANTS_TAC THENL [USE_THEN "id" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "lh")] THEN
    SUBGOAL_THEN
     `(lat:(num->B)->num->num->mgg_jz) x0 i n IN group_carrier Jz /\
      lat x1 i n IN group_carrier Jz /\ lat x2 i n IN group_carrier Jz /\
      lat ax1 i n IN group_carrier Jz`
    (mg_pa_kernel_labels ["w0"; "w1"; "w2"; "wa"]) THENL
     [mg_pa_g4_uses ["lt"; "x0c"; "x1c"; "x2c"; "ax1c"; "id"] SIMP_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(lat:(num->B)->num->num->mgg_jz) x1 i n =
      IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) (fb:A->A))))
            (lat x0 i n) /\
      lat x2 i n =
      IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) fb)))
            (lat x1 i n) /\
      lat ax1 i n = hecke_operator_along k h M p (lat x1 i n)`
    (mg_pa_kernel_labels ["q1"; "q2"; "qa"]) THENL
     [MAP_EVERY EXPAND_TAC ["ax1"; "x2"; "x1"] THEN REPEAT CONJ_TAC THENL
       [USE_THEN "gal" MATCH_MP_TAC THEN
        mg_pa_g4_uses ["fbg"; "x0c"; "id"] REWRITE_TAC;
        USE_THEN "gal" MATCH_MP_TAC THEN
        mg_pa_g4_uses ["fbg"; "id"] REWRITE_TAC THEN
        EXPAND_TAC "Fg" THEN REWRITE_TAC[MATRIX_ACTION_IN_FREE_MODULE];
        USE_THEN "hk" MATCH_MP_TAC THEN
        mg_pa_g4_uses ["id"] REWRITE_TAC THEN
        EXPAND_TAC "Fg" THEN REWRITE_TAC[MATRIX_ACTION_IN_FREE_MODULE]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(red:mgg_jz->mgg_jc) (lat x1 i n) =
      frobenius_pushforward_modl
       (quotient_ring (subring_generated k v) m) M p
       (red ((lat:(num->B)->num->num->mgg_jz) x0 i n)) /\
      red (lat x2 i n) =
      frobenius_pushforward_modl
       (quotient_ring (subring_generated k v) m) M p (red (lat x1 i n)) /\
      red (lat ax1 i n) =
      hecke_operator_modl
       (quotient_ring (subring_generated k v) m) M p (red (lat x1 i n))`
    (mg_pa_kernel_labels ["r1"; "r2"; "ra"]) THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "q1" SUBST1_TAC THEN USE_THEN "rfr" MATCH_MP_TAC THEN
        mg_pa_g4_uses ["fbf"; "w0"] REWRITE_TAC;
        USE_THEN "q2" SUBST1_TAC THEN USE_THEN "rfr" MATCH_MP_TAC THEN
        mg_pa_g4_uses ["fbf"; "w1"] REWRITE_TAC;
        USE_THEN "qa" SUBST1_TAC THEN USE_THEN "rhk" MATCH_MP_TAC THEN
        USE_THEN "w1" ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(lat:(num->B)->num->num->mgg_jz) yy i n =
      group_mul Jz (group_div Jz (lat x2 i n) (lat ax1 i n))
                   (group_pow Jz (lat x0 i n) p)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_var(rhs(concl th)) &&
        fst(dest_var(rhs(concl th))) = "yy")) THEN
      USE_THEN "lh" (fun th ->
        MP_TAC(SPECL [`group_div Fg (x2:num->B) ax1`;
                      `group_pow Fg (x0:num->B) p`]
                (MATCH_MP GROUP_HOMOMORPHISM_MUL th)) THEN
        MP_TAC(SPECL [`x2:num->B`; `ax1:num->B`]
                (MATCH_MP GROUP_HOMOMORPHISM_DIV th)) THEN
        MP_TAC(SPECL [`x0:num->B`; `p:num`]
                (MATCH_MP GROUP_HOMOMORPHISM_POW th))) THEN
      REWRITE_TAC[] THEN
      mg_pa_g4_uses ["x0c"; "x2c"; "ax1c"]
       (fun ths -> SIMP_TAC(GROUP_DIV::GROUP_POW::ths));
      ALL_TAC] THEN
    USE_THEN "rhom" (fun th ->
      mg_pa_g4_uses ["w0"; "w2"; "wa"] (fun ths ->
        SIMP_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL th::
                 MATCH_MP GROUP_HOMOMORPHISM_DIV th::
                 MATCH_MP GROUP_HOMOMORPHISM_POW th::
                 GROUP_DIV::GROUP_POW::ths))) THEN
    mg_pa_g4_uses ["r2"; "ra"; "r1"] REWRITE_TAC THEN
    MP_TAC(ISPECL
     [`quotient_ring (subring_generated (k:A ring) v) m`; `M:num`; `p:num`;
      `(red:mgg_jz->mgg_jc)
         ((lat:(num->B)->num->num->mgg_jz) x0 i n)`]
     FROBENIUS_FROBENIUS_SUB_HECKE_OPERATOR_MODL) THEN
    mg_pa_kernel_fold ["Jc"] THEN
    ANTS_TAC THENL
     [mg_pa_g4_uses ["kapac"; "pr"; "kapch"; "mz"; "pm"] REWRITE_TAC THEN
      USE_THEN "rcar" MATCH_MP_TAC THEN USE_THEN "w0" ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  (* the inertia displacements of Lm yy lie in Nn *)
  SUBGOAL_THEN
   `!sg. sg IN group_carrier
                (inertia_group(rational_field,k:A ring) h
                   (subring_generated k v) m)
         ==> group_div Pn
              (RESTRICTION {i:num | i < d}
                (\i. IMAGE (frag_extend
                       (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                     ((Lm:(num->B)->num->mgg_jz) yy i)))
              (Lm yy) IN Nn`
  (LABEL_TAC "h5") THENL
   [X_GEN_TAC `sg:A->A` THEN DISCH_THEN(LABEL_TAC "sgi") THEN
    USE_THEN "isub" (fun th -> USE_THEN "sgi"
     (LABEL_TAC "sgg" o MATCH_MP th)) THEN
    SUBGOAL_THEN
     `matrix_action (O:B ring) (rc:(A->A)->B^2^2) sg yy IN group_carrier Fg`
    (LABEL_TAC "zc") THENL
     [EXPAND_TAC "Fg" THEN REWRITE_TAC[MATRIX_ACTION_IN_FREE_MODULE];
      ALL_TAC] THEN
    USE_THEN "lmg" (MP_TAC o SPECL [`sg:A->A`; `yy:num->B`]) THEN
    ANTS_TAC THENL
     [mg_pa_g4_uses ["sgg"; "yc"] REWRITE_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "lmh" (fun th -> MP_TAC(SPECL
     [`matrix_action (O:B ring) (rc:(A->A)->B^2^2) sg yy`; `yy:num->B`]
     (MATCH_MP GROUP_HOMOMORPHISM_DIV th))) THEN
    ANTS_TAC THENL
     [mg_pa_g4_uses ["zc"; "yc"] REWRITE_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    EXPAND_TAC "Nn" THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    USE_THEN "lf" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_DIV THEN mg_pa_g4_uses ["zc"; "yc"] REWRITE_TAC;
      ALL_TAC] THEN
    USE_THEN "fhom" (fun th -> MP_TAC(SPECL
     [`matrix_action (O:B ring) (rc:(A->A)->B^2^2) sg yy`; `yy:num->B`]
     (MATCH_MP GROUP_HOMOMORPHISM_DIV th))) THEN
    ANTS_TAC THENL
     [mg_pa_g4_uses ["zc"; "yc"] REWRITE_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "finr" (MP_TAC o SPECL [`sg:A->A`; `yy:num->B`]) THEN
    ANTS_TAC THENL
     [mg_pa_g4_uses ["sgi"; "yc"] REWRITE_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[group_div; RING_ADDITIVE_GROUP; GSYM ring_sub] THEN
    MATCH_MP_TAC RING_SUB_REFL THEN USE_THEN "fcar" MATCH_MP_TAC THEN
    USE_THEN "yc" ACCEPT_TAC;
    ALL_TAC] THEN
  (* the kernel statement: Lm yy lies in Nn *)
  USE_THEN "ki" (MP_TAC o SPECL
   [`n:num`; `d:num`; `Nn:(num->mgg_jz)->bool`;
    `(Lm:(num->B)->num->mgg_jz) yy`]) THEN
  mg_pa_kernel_fold ["Jn"; "Pn"] THEN
  ANTS_TAC THENL
   [mg_pa_g4_uses ["nnsub"; "h2"; "h3"; "h4"; "h5"] REWRITE_TAC;
    ALL_TAC] THEN
  EXPAND_TAC "Nn" THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->B`
   (CONJUNCTS_THEN2 (LABEL_TAC "lw") (LABEL_TAC "wl"))) THEN
  USE_THEN "lf" (fun th -> USE_THEN "wl"
   (CONJUNCTS_THEN2 (LABEL_TAC "wc") (LABEL_TAC "wz") o
    GEN_REWRITE_RULE I [th])) THEN
  (* dv = yy / w has trivial components at the level n: saturation *)
  ABBREV_TAC `dv = group_div Fg (yy:num->B) w` THEN
  SUBGOAL_THEN `(dv:num->B) IN group_carrier Fg` (LABEL_TAC "dvc") THENL
   [EXPAND_TAC "dv" THEN MATCH_MP_TAC GROUP_DIV THEN
    mg_pa_g4_uses ["yc"; "wc"] REWRITE_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < d
        ==> (lat:(num->B)->num->num->mgg_jz) dv i n = group_id Jz`
  (LABEL_TAC "dvz") THENL
   [X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "id") THEN
    USE_THEN "lc" (MP_TAC o SPECL [`i:num`; `n:num`]) THEN
    ANTS_TAC THENL [USE_THEN "id" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "lh")] THEN
    EXPAND_TAC "dv" THEN
    USE_THEN "lh" (fun th -> MP_TAC(SPECL [`yy:num->B`; `w:num->B`]
     (MATCH_MP GROUP_HOMOMORPHISM_DIV th))) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [mg_pa_g4_uses ["yc"; "wc"] REWRITE_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "lw" (MP_TAC o C AP_THM `i:num`) THEN
    USE_THEN "lmx" (fun th -> USE_THEN "id" (fun idth ->
      REWRITE_TAC[MATCH_MP th idth])) THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_DIV_REFL THEN
    USE_THEN "lt" (MP_TAC o SPECL [`w:num->B`; `i:num`; `n:num`]) THEN
    ANTS_TAC THENL [mg_pa_g4_uses ["wc"; "id"] REWRITE_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "sat" (MP_TAC o SPECL [`dv:num->B`; `n:num`]) THEN
  ANTS_TAC THENL [USE_THEN "dvc" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "dvz" (MP_TAC o EQ_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:num->B`
   (CONJUNCTS_THEN2 (LABEL_TAC "y1c") (LABEL_TAC "dve"))) THEN
  (* fn yy = fn dv = p^n fn y1 lies in the n-th power of j *)
  SUBGOAL_THEN
   `(fn:(num->B)->B) yy =
    ring_mul O (ring_of_num O (p EXP n)) (fn (y1:num->B))`
  SUBST1_TAC THENL
   [USE_THEN "flin" (MP_TAC o SPECL
     [`ring_of_num (O:B ring) (p EXP n)`; `y1:num->B`]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_OF_NUM] THEN USE_THEN "y1c" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "dve" (SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXPAND_TAC "dv" THEN
    USE_THEN "fhom" (fun th -> MP_TAC(SPECL [`yy:num->B`; `w:num->B`]
     (MATCH_MP GROUP_HOMOMORPHISM_DIV th))) THEN
    ANTS_TAC THENL
     [mg_pa_g4_uses ["yc"; "wc"] REWRITE_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "wz" SUBST1_TAC THEN
    REWRITE_TAC[group_div; RING_ADDITIVE_GROUP; GSYM ring_sub] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUB_RZERO THEN
    USE_THEN "fcar" MATCH_MP_TAC THEN USE_THEN "yc" ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[RING_OF_NUM_EXP] THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN
    mg_pa_g4_uses ["jid"; "pj"] REWRITE_TAC;
    USE_THEN "fcar" MATCH_MP_TAC THEN USE_THEN "y1c" ACCEPT_TAC]);;

(* ========================================================================= *)
(* THE LINE OF A COLUMN. For a 2 x 2 matrix P with invertible determinant    *)
(* the line of the first column is the kernel of the form                    *)
(*   w |-> P11 w2 - P21 w1,                                                  *)
(* whose value at the second column is the determinant.                      *)
(* ========================================================================= *)

let RING_VECTOR_LINE_2_COLUMN_FORM = prove
 (`!(r:A ring) (P:A^2^2) (w:A^2).
        ring_matrix r P /\ ring_unit r (ring_matrix_det r P) /\
        ring_vector r w
        ==> (w IN ring_vector_line r (lambda i. P$i$1) <=>
             ring_sub r (ring_mul r (P$1$1) (w$2))
                        (ring_mul r (P$2$1) (w$1)) = ring_0 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(P:A^2^2)$1$1 IN ring_carrier r /\ P$1$2 IN ring_carrier r /\
    P$2$1 IN ring_carrier r /\ P$2$2 IN ring_carrier r /\
    (w:A^2)$1 IN ring_carrier r /\ w$2 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_vector r (w:A^2)` THEN
    UNDISCH_TAC `ring_matrix r (P:A^2^2)` THEN
    REWRITE_TAC[ring_matrix; MLFC_VEC2_CARRIER; DIMINDEX_2; FORALL_1_2_2] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_unit r (ring_matrix_det r (P:A^2^2))` THEN
  SUBGOAL_THEN
   `ring_matrix_det r (P:A^2^2) =
    ring_sub r (ring_mul r (P$1$1) (P$2$2)) (ring_mul r (P$1$2) (P$2$1))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[ring_matrix_det; DIMINDEX_2; RING_DET_NUMSEG_2];
    ALL_TAC] THEN
  REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `di:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  REWRITE_TAC[IN_RING_VECTOR_LINE; MLFC_VEC2_EQ; MLFC_VEC2_LAMBDA] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN MLFC_RING_TAC;
    DISCH_TAC THEN
    EXISTS_TAC
     `ring_mul r di
       (ring_sub r (ring_mul r ((w:A^2)$1) ((P:A^2^2)$2$2))
                   (ring_mul r (w$2) (P$1$2)))` THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN CONJ_TAC THEN MLFC_RING_TAC]);;

let RING_MATRIX_DET_2_COLUMN_FORM = prove
 (`!(r:A ring) (P:A^2^2).
        ring_matrix r P
        ==> ring_sub r (ring_mul r (P$1$1) (((lambda i. P$i$2):A^2)$2))
                       (ring_mul r (P$2$1) (((lambda i. P$i$2):A^2)$1)) =
            ring_matrix_det r P`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(P:A^2^2)$1$1 IN ring_carrier r /\ P$1$2 IN ring_carrier r /\
    P$2$1 IN ring_carrier r /\ P$2$2 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix r (P:A^2^2)` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_matrix_det; DIMINDEX_2; RING_DET_NUMSEG_2] THEN
  REWRITE_TAC[MLFC_VEC2_LAMBDA] THEN MLFC_RING_TAC);;

(* A linear form in the two components of the image of a vector of the free  *)
(* module of rank 2 under a matrix is additive and linear.                   *)

let RING_LINEAR_FORM_MATRIX_SHIFT_2 = prove
 (`!(r:A ring) (q1:A) (q2:A) (c:A^2^2).
        q1 IN ring_carrier r /\ q2 IN ring_carrier r /\ ring_matrix r c
        ==> group_homomorphism
             (FST(free_module r {i:num | i < dimindex(:2)}),
              ring_additive_group r)
             (\x. ring_sub r
                   (ring_mul r q1
                     (ring_matrix_vector_mul r c (shift_vector x:A^2)$2))
                   (ring_mul r q2
                     (ring_matrix_vector_mul r c (shift_vector x:A^2)$1))) /\
            (!a x. a IN ring_carrier r /\
                   x IN group_carrier
                         (FST(free_module r {i:num | i < dimindex(:2)}))
                   ==> ring_sub r
                        (ring_mul r q1
                          (ring_matrix_vector_mul r c
                            (shift_vector
                              (SND(free_module r {i:num | i < dimindex(:2)})
                                a x):A^2)$2))
                        (ring_mul r q2
                          (ring_matrix_vector_mul r c
                            (shift_vector
                              (SND(free_module r {i:num | i < dimindex(:2)})
                                a x):A^2)$1)) =
                       ring_mul r a
                        (ring_sub r
                          (ring_mul r q1
                            (ring_matrix_vector_mul r c
                              (shift_vector x:A^2)$2))
                          (ring_mul r q2
                            (ring_matrix_vector_mul r c
                              (shift_vector x:A^2)$1))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `free_module (r:A ring) {i:num | i < dimindex(:2)}`;
    `ring_vector_module (r:A ring):(A^2)group#(A->A^2->A^2)`;
    `ring_vector_module (r:A ring):(A^2)group#(A->A^2->A^2)`;
    `shift_vector:(num->A)->A^2`;
    `ring_matrix_vector_mul (r:A ring) (c:A^2^2)`]
   MODULE_HOMOMORPHISM_COMPOSE) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SHIFT_VECTOR;
               MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL] THEN
  REWRITE_TAC[FREE_MODULE; ring_vector_module; module_homomorphism;
              GROUP_HOMOMORPHISM; RING_VECTOR_GROUP; RING_ADDITIVE_GROUP;
              SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; o_THM] THEN
  REWRITE_TAC[MLFC_VEC2_CARRIER] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "wc") (LABEL_TAC "wadd"))
   (LABEL_TAC "wsm")) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
    USE_THEN "wc" (MP_TAC o SPEC `x:num->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL];
    MAP_EVERY X_GEN_TAC [`x:num->A`; `y:num->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xc") (LABEL_TAC "yc")) THEN
    USE_THEN "wc" (fun th ->
      USE_THEN "xc" (STRIP_ASSUME_TAC o MATCH_MP th) THEN
      USE_THEN "yc" (STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    USE_THEN "wadd" (fun th -> USE_THEN "xc" (fun t1 -> USE_THEN "yc"
     (fun t2 -> SUBST1_TAC(MATCH_MP th (CONJ t1 t2))))) THEN
    REWRITE_TAC[MLFC_VEC2_LAMBDA] THEN MLFC_RING_TAC;
    MAP_EVERY X_GEN_TAC [`a:A`; `x:num->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ac") (LABEL_TAC "xc")) THEN
    USE_THEN "wc" (fun th ->
      USE_THEN "xc" (STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    USE_THEN "wsm" (fun th -> USE_THEN "ac" (fun t1 -> USE_THEN "xc"
     (fun t2 -> SUBST1_TAC(MATCH_MP th (CONJ t1 t2))))) THEN
    REWRITE_TAC[MLFC_VEC2_LAMBDA] THEN MLFC_RING_TAC]);;

(* A matrix c that intertwines two matrices carries the action of the first  *)
(* on the free module to the action of the second on the vectors.            *)

let MATRIX_ACTION_INTERTWINING_SHIFT = prove
 (`!(r:A ring) (c:A^N^N) (rc:H->A^N^N) (rho:H->A^N^N) sg x.
        ring_matrix r c /\ ring_matrix r (rc sg) /\ ring_matrix r (rho sg) /\
        ring_matrix_mul r c (rc sg) = ring_matrix_mul r (rho sg) c /\
        x IN group_carrier(FST(free_module r {i:num | i < dimindex(:N)}))
        ==> ring_matrix_vector_mul r c
              (shift_vector (matrix_action r rc sg x):A^N) =
            ring_matrix_vector_mul r (rho sg)
              (ring_matrix_vector_mul r c (shift_vector x:A^N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[matrix_action; SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP SHIFT_VECTOR_IN_RING_VECTOR_FREE_MODULE) THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC]);;

(* ========================================================================= *)
(* THE FUNCTIONAL OF A LINE. P a 2 x 2 matrix over O with invertible         *)
(* determinant, c an invertible matrix, fn the form of the line of the first *)
(* column of P applied to c x (x in the free module of rank 2). Then fn is   *)
(* additive and linear and takes a unit value; and for matrices rc(sg),      *)
(* rho(sg) with c rc(sg) = rho(sg) c: if rho(sg) maps the line to itself,    *)
(* the action of rc(sg) maps the kernel of fn to itself; if rho(sg) is the   *)
(* identity modulo the line, the action of rc(sg) fixes fn; if rho(sg) is    *)
(* the scalar al modulo the line, it multiplies fn by al.                    *)
(* ========================================================================= *)

let MG_PA_LINE_FUNCTIONAL = prove
 (`!(O:B ring) (P:B^2^2) (c:B^2^2) (rc:H->B^2^2) (rho:H->B^2^2)
    (fn:(num->B)->B).
        ring_matrix O P /\ ring_unit O (ring_matrix_det O P) /\
        ring_matrix O c /\ ring_unit O (ring_matrix_det O c) /\
        (!x. fn x =
             ring_sub O
              (ring_mul O (P$1$1)
                (ring_matrix_vector_mul O c (shift_vector x:B^2)$2))
              (ring_mul O (P$2$1)
                (ring_matrix_vector_mul O c (shift_vector x:B^2)$1)))
        ==> group_homomorphism
             (FST(free_module O {i:num | i < dimindex(:2)}),
              ring_additive_group O) fn /\
            (!a x. a IN ring_carrier O /\
                   x IN group_carrier
                         (FST(free_module O {i:num | i < dimindex(:2)}))
                   ==> fn (SND(free_module O {i:num | i < dimindex(:2)})
                             a x) =
                       ring_mul O a (fn x)) /\
            (?x. x IN group_carrier
                       (FST(free_module O {i:num | i < dimindex(:2)})) /\
                 ring_unit O (fn x)) /\
            (!sg. ring_matrix O (rc sg) /\ ring_matrix O (rho sg) /\
                  ring_matrix_mul O c (rc sg) = ring_matrix_mul O (rho sg) c
                  ==> (ring_matrix_vector_mul O (rho sg) (lambda i. P$i$1) IN
                       ring_vector_line O (lambda i. P$i$1)
                       ==> !x. x IN group_carrier
                                     (FST(free_module O
                                           {i:num | i < dimindex(:2)})) /\
                               fn x = ring_0 O
                               ==> fn (matrix_action O rc sg x) =
                                   ring_0 O) /\
                      ((!w. ring_vector O w
                            ==> ((lambda i. ring_sub O
                                   (ring_matrix_vector_mul O (rho sg) w$i)
                                   (w$i)):B^2) IN
                                ring_vector_line O (lambda i. P$i$1))
                       ==> !x. x IN group_carrier
                                     (FST(free_module O
                                           {i:num | i < dimindex(:2)}))
                               ==> fn (matrix_action O rc sg x) = fn x) /\
                      (!al. al IN ring_carrier O /\
                            (!w. ring_vector O w
                                 ==> ((lambda i. ring_sub O
                                        (ring_matrix_vector_mul O (rho sg)
                                           w$i)
                                        (ring_mul O al (w$i))):B^2) IN
                                     ring_vector_line O (lambda i. P$i$1))
                            ==> !x. x IN group_carrier
                                          (FST(free_module O
                                                {i:num | i < dimindex(:2)}))
                                    ==> fn (matrix_action O rc sg x) =
                                        ring_mul O al (fn x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_pa_kernel_labels ["pm"; "pu"; "cm"; "cu"; "fnx"]) THEN
  SUBGOAL_THEN
   `(P:B^2^2)$1$1 IN ring_carrier O /\ P$1$2 IN ring_carrier O /\
    P$2$1 IN ring_carrier O /\ P$2$2 IN ring_carrier O`
  (mg_pa_kernel_labels ["p11"; "p12"; "p21"; "p22"]) THENL
   [USE_THEN "pm" MP_TAC THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_vector O ((lambda i. (P:B^2^2)$i$1):B^2) /\
    ring_vector O ((lambda i. (P:B^2^2)$i$2):B^2)`
  (CONJUNCTS_THEN2 (LABEL_TAC "uv") (LABEL_TAC "uv2")) THENL
   [REWRITE_TAC[MLFC_VEC2_CARRIER; MLFC_VEC2_LAMBDA] THEN
    mg_pa_g4_uses ["p11"; "p12"; "p21"; "p22"] REWRITE_TAC;
    ALL_TAC] THEN
  (* additive and linear *)
  MP_TAC(ISPECL [`O:B ring`; `(P:B^2^2)$1$1`; `(P:B^2^2)$2$1`; `c:B^2^2`]
    RING_LINEAR_FORM_MATRIX_SHIFT_2) THEN
  ANTS_TAC THENL
   [mg_pa_g4_uses ["p11"; "p21"; "cm"] REWRITE_TAC; ALL_TAC] THEN
  USE_THEN "fnx" (fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[ETA_AX] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fh") (LABEL_TAC "fl")) THEN
  (* a unit value: at the vector that c maps to the second column of P *)
  SUBGOAL_THEN
   `?x. x IN group_carrier(FST(free_module O {i:num | i < dimindex(:2)})) /\
        ring_unit O ((fn:(num->B)->B) x)`
  (LABEL_TAC "fu") THENL
   [EXISTS_TAC
     `unshift_vector
       (ring_matrix_vector_mul O (ring_matrix_inv O (c:B^2^2))
         ((lambda i. (P:B^2^2)$i$2):B^2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC UNSHIFT_VECTOR_IN_FREE_MODULE THEN
      REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL];
      ALL_TAC] THEN
    USE_THEN "fnx" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
    SUBGOAL_THEN
     `ring_matrix_vector_mul O (c:B^2^2)
       (ring_matrix_vector_mul O (ring_matrix_inv O c)
         ((lambda i. (P:B^2^2)$i$2):B^2)) = (lambda i. P$i$2)`
    SUBST1_TAC THENL
     [mg_pa_g4_uses ["cm"; "uv2"] (fun ths ->
        SIMP_TAC(GSYM RING_MATRIX_VECTOR_MUL_ASSOC::RING_MATRIX_INV::ths)) THEN
      mg_pa_g4_uses ["cm"; "cu"] (fun ths ->
        SIMP_TAC(RING_MATRIX_MUL_RINV::ths)) THEN
      MATCH_MP_TAC RING_MATRIX_VECTOR_MUL_1 THEN USE_THEN "uv2" ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "pm" (fun th ->
      REWRITE_TAC[MATCH_MP RING_MATRIX_DET_2_COLUMN_FORM th]) THEN
    USE_THEN "pu" ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "fh" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "fl" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "fu" ACCEPT_TAC; ALL_TAC] THEN
  (* the matrices rc(sg), rho(sg) intertwined by c *)
  X_GEN_TAC `sg:H` THEN
  DISCH_THEN(mg_pa_kernel_labels ["rcm"; "rhm"; "itw"]) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(free_module O {i:num | i < dimindex(:2)}))
        ==> (fn:(num->B)->B) (matrix_action O (rc:H->B^2^2) sg x) =
            ring_sub O
             (ring_mul O ((P:B^2^2)$1$1)
               (ring_matrix_vector_mul O ((rho:H->B^2^2) sg)
                 (ring_matrix_vector_mul O c (shift_vector x:B^2))$2))
             (ring_mul O (P$2$1)
               (ring_matrix_vector_mul O (rho sg)
                 (ring_matrix_vector_mul O c (shift_vector x:B^2))$1))`
  (LABEL_TAC "fk") THENL
   [X_GEN_TAC `x:num->B` THEN DISCH_THEN(LABEL_TAC "xc") THEN
    USE_THEN "fnx" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    MP_TAC(ISPECL
     [`O:B ring`; `c:B^2^2`; `rc:H->B^2^2`; `rho:H->B^2^2`; `sg:H`;
      `x:num->B`] MATRIX_ACTION_INTERTWINING_SHIFT) THEN
    ANTS_TAC THENL
     [mg_pa_g4_uses ["cm"; "rcm"; "rhm"; "itw"; "xc"] REWRITE_TAC;
      DISCH_THEN SUBST1_TAC THEN REFL_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* rho(sg) maps the line to itself *)
    DISCH_THEN(LABEL_TAC "du") THEN X_GEN_TAC `x:num->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xc") (fun fz ->
      USE_THEN "fnx" (fun th ->
        LABEL_TAC "pz" (GEN_REWRITE_RULE LAND_CONV [th] fz)))) THEN
    USE_THEN "fk" (fun th -> USE_THEN "xc" (SUBST1_TAC o MATCH_MP th)) THEN
    ABBREV_TAC
     `w = ring_matrix_vector_mul O (c:B^2^2)
            (shift_vector (x:num->B):B^2)` THEN
    SUBGOAL_THEN `ring_vector O (w:B^2)` (LABEL_TAC "wv") THENL
     [EXPAND_TAC "w" THEN REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`O:B ring`; `P:B^2^2`; `w:B^2`]
      RING_VECTOR_LINE_2_COLUMN_FORM) THEN
    ANTS_TAC THENL
     [mg_pa_g4_uses ["pm"; "pu"; "wv"] REWRITE_TAC; ALL_TAC] THEN
    REMOVE_THEN "pz" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B`
     (CONJUNCTS_THEN2 (LABEL_TAC "tc") SUBST1_TAC)) THEN
    USE_THEN "rhm" (fun t1 -> USE_THEN "tc" (fun t2 -> USE_THEN "uv"
     (fun t3 -> REWRITE_TAC
       [MATCH_MP RING_MATRIX_VECTOR_MUL_LMUL (CONJ t1 (CONJ t2 t3))]))) THEN
    USE_THEN "du" (X_CHOOSE_THEN `s1:B`
     (CONJUNCTS_THEN2 (LABEL_TAC "sc") SUBST1_TAC) o
     REWRITE_RULE[IN_RING_VECTOR_LINE]) THEN
    REWRITE_TAC[MLFC_VEC2_LAMBDA] THEN MLFC_RING_TAC;
    (* rho(sg) is the identity modulo the line *)
    DISCH_THEN(LABEL_TAC "dq") THEN X_GEN_TAC `x:num->B` THEN
    DISCH_THEN(LABEL_TAC "xc") THEN
    USE_THEN "fk" (fun th -> USE_THEN "xc" (SUBST1_TAC o MATCH_MP th)) THEN
    USE_THEN "fnx" (fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
    ABBREV_TAC
     `w = ring_matrix_vector_mul O (c:B^2^2)
            (shift_vector (x:num->B):B^2)` THEN
    ABBREV_TAC
     `z = ring_matrix_vector_mul O ((rho:H->B^2^2) sg) (w:B^2)` THEN
    SUBGOAL_THEN `ring_vector O (w:B^2) /\ ring_vector O (z:B^2)`
    (CONJUNCTS_THEN2 (LABEL_TAC "wv") (LABEL_TAC "zv")) THENL
     [MAP_EVERY EXPAND_TAC ["z"; "w"] THEN
      REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL];
      ALL_TAC] THEN
    USE_THEN "dq" (fun th -> USE_THEN "wv" (MP_TAC o MATCH_MP th)) THEN
    mg_pa_kernel_fold ["z"] THEN
    REWRITE_TAC[IN_RING_VECTOR_LINE; MLFC_VEC2_EQ; MLFC_VEC2_LAMBDA] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
    USE_THEN "wv" (STRIP_ASSUME_TAC o REWRITE_RULE[MLFC_VEC2_CARRIER]) THEN
    USE_THEN "zv" (STRIP_ASSUME_TAC o REWRITE_RULE[MLFC_VEC2_CARRIER]) THEN
    MLFC_RING_TAC;
    (* rho(sg) is the scalar al modulo the line *)
    X_GEN_TAC `al:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "alc") (LABEL_TAC "dq")) THEN
    X_GEN_TAC `x:num->B` THEN DISCH_THEN(LABEL_TAC "xc") THEN
    USE_THEN "fk" (fun th -> USE_THEN "xc" (SUBST1_TAC o MATCH_MP th)) THEN
    USE_THEN "fnx" (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
    ABBREV_TAC
     `w = ring_matrix_vector_mul O (c:B^2^2)
            (shift_vector (x:num->B):B^2)` THEN
    ABBREV_TAC
     `z = ring_matrix_vector_mul O ((rho:H->B^2^2) sg) (w:B^2)` THEN
    SUBGOAL_THEN `ring_vector O (w:B^2) /\ ring_vector O (z:B^2)`
    (CONJUNCTS_THEN2 (LABEL_TAC "wv") (LABEL_TAC "zv")) THENL
     [MAP_EVERY EXPAND_TAC ["z"; "w"] THEN
      REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL];
      ALL_TAC] THEN
    USE_THEN "dq" (fun th -> USE_THEN "wv" (MP_TAC o MATCH_MP th)) THEN
    mg_pa_kernel_fold ["z"] THEN
    REWRITE_TAC[IN_RING_VECTOR_LINE; MLFC_VEC2_EQ; MLFC_VEC2_LAMBDA] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
    USE_THEN "wv" (STRIP_ASSUME_TAC o REWRITE_RULE[MLFC_VEC2_CARRIER]) THEN
    USE_THEN "zv" (STRIP_ASSUME_TAC o REWRITE_RULE[MLFC_VEC2_CARRIER]) THEN
    MLFC_RING_TAC]);;

(* ========================================================================= *)
(* THE INPUT G4, for a field k as in qbar_setting and every ring O (the      *)
(* statement of the head of the file). Proof: an embedding h                 *)
(* of the rational field (the Galois group, the decomposition and inertia    *)
(* groups, the Frobenius elements and the adic representations over the      *)
(* rational field by h are those over the prime subfield); the eigenplane of *)
(* f at the prime lam and the set Sp less lam, with its representation rc    *)
(* and its lattice; rho and rc have the same characteristic polynomials at   *)
(* the Frobenius elements outside Sp, so that c rc(sg) = rho(sg) c for an    *)
(* invertible c; the functional of the line of P composed with c             *)
(* (MG_PA_LINE_FUNCTIONAL); then MG_PA_G4_FUNCTIONAL.                        *)
(* ========================================================================= *)

let MG_PA_G4 = prove
 (`!(k:A ring) (O:B ring) M (f:complex->complex) lam Sp j (iota:complex->B)
    v0 m0 (rho:(A->A)->B^2^2) (P:B^2^2) al.
     qbar_setting k /\
     ~(M = 0) /\ newform M 2 f /\ qcoefficient (&1) f 1 = Cx(&1) /\
     prime lam /\ ~(lam = 2) /\ FINITE Sp /\ lam IN Sp /\
     (!q. prime q /\ q divides M ==> q IN Sp) /\
     DVR O /\ maximal_ideal O j /\ adically_complete O j /\
     FINITE(ring_carrier(quotient_ring O j)) /\ ring_char O = 0 /\
     ring_of_num O lam IN j /\
     ring_homomorphism
      (subring_generated complex_ring
         {qcoefficient (&1) f q | prime q /\ ~(q divides M) /\
                            ~(q IN Sp DIFF {lam})},O) iota /\
     ~(lam divides M) /\
     valuation_lies_over k (v0,m0) lam /\
     galois_rep_adic (subfield_generated k {},k) I O j rho /\
     galois_rep_absolutely_irreducible (subfield_generated k {},k) I
       (quotient_ring O j)
       (\sg. ring_matrix_map (ring_coset O j) (rho sg)) /\
     (!p v m sg.
         prime p /\ ~(p divides M) /\ ~(p IN Sp) /\
         valuation_lies_over k (v,m) p /\
         is_frobenius_at (subfield_generated k {},k) I (v,m) p sg
         ==> ring_matrix_trace O (rho sg) = iota(qcoefficient (&1) f p) /\
             ring_matrix_det O (rho sg) = ring_of_num O p) /\
     ring_matrix O P /\ ring_unit O (ring_matrix_det O P) /\
     al IN ring_carrier O /\
     (!sg. sg IN group_carrier
                  (decomposition_group(subfield_generated k {},k) I
                     (m0 INTER ring_carrier(ring_of_integers k)))
           ==> ring_matrix_vector_mul O (rho sg) (lambda i. P$i$1) IN
               ring_vector_line O (lambda i. P$i$1)) /\
     (!sg x. sg IN group_carrier
                    (inertia_group(subfield_generated k {},k) I
                       (subring_generated k v0) m0) /\
             ring_vector O x
             ==> ((lambda i. ring_sub O
                     (ring_matrix_vector_mul O (rho sg) x$i)
                     (x$i)):B^2) IN
                 ring_vector_line O (lambda i. P$i$1)) /\
     (!sg x. is_frobenius_at (subfield_generated k {},k) I (v0,m0) lam sg /\
             ring_vector O x
             ==> ((lambda i. ring_sub O
                     (ring_matrix_vector_mul O (rho sg) x$i)
                     (ring_mul O al (x$i))):B^2) IN
                 ring_vector_line O (lambda i. P$i$1))
     ==> ring_add O
           (ring_sub O (ring_mul O al al)
              (ring_mul O (iota(qcoefficient (&1) f lam)) al))
           (ring_of_num O lam) = ring_0 O`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_pa_kernel_labels
   ["qb"; "mz"; "nf"; "nrm"; "pr"; "p2"; "fs"; "ls"; "ms"; "dvr"; "mx";
    "cpl"; "fq"; "c0"; "pj"; "ih"; "pm"; "vlo"; "radic"; "rirr"; "rtr";
    "pmat"; "pu"; "alc"; "hd"; "hi"; "hf"]) THEN
  (* the forms: an embedding h of the rational field *)
  USE_THEN "qb" (mg_pa_kernel_labels ["kac"; "ch0"; "gal0"] o
    GEN_REWRITE_RULE I [qbar_setting]) THEN
  USE_THEN "kac" (LABEL_TAC "kfld" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  USE_THEN "gal0" (LABEL_TAC "aI" o
    MATCH_MP GALOIS_IMP_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPEC `k:A ring` RATIONAL_FIELD_EMBEDDING_CHAR_0) THEN
  ANTS_TAC THENL
   [mg_pa_g4_uses ["kfld"; "ch0"] REWRITE_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real->A` (LABEL_TAC "hm" o CONJUNCT1)) THEN
  USE_THEN "hm" (LABEL_TAC "hh" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `algebraic_extension (rational_field,k) (h:real->A)`
  (LABEL_TAC "alg") THENL
   [MATCH_MP_TAC ALGEBRAIC_EXTENSION_RATIONAL_OF_PRIME_SUBFIELD THEN
    mg_pa_g4_uses ["kfld"; "hh"; "aI"] REWRITE_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
  ANTS_TAC THENL
   [mg_pa_g4_uses ["kfld"; "hh"] REWRITE_TAC;
    DISCH_THEN(LABEL_TAC "gg")] THEN
  SUBGOAL_THEN
   `(!v m l sg.
        is_frobenius_at (rational_field,k) (h:real->A) (v,m) l sg <=>
        is_frobenius_at (subfield_generated k {},k) I (v,m) l sg) /\
    (!(r:(A->A)->B^2^2).
        galois_rep_adic (rational_field,k) (h:real->A) (O:B ring) j r <=>
        galois_rep_adic (subfield_generated k {},k) I O j r) /\
    (!Q. decomposition_group (rational_field,k) (h:real->A) Q =
         decomposition_group (subfield_generated k {},k) I Q) /\
    (!b Q. inertia_group (rational_field,k) (h:real->A) b Q =
           inertia_group (subfield_generated k {},k) I b Q)`
  (mg_pa_kernel_labels ["frobeq"; "adeq"; "deceq"; "ineq"]) THENL
   [REWRITE_TAC[is_frobenius_at; decomposition_group; inertia_group;
                galois_rep_adic; galois_rep_adic_continuous;
                galois_rep_finite_level] THEN
    USE_THEN "gg" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  (* the place: the decomposition group of m0 *)
  USE_THEN "vlo" (mg_pa_kernel_labels ["vs"; "mm"; "pin"] o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v0:A->bool`; `m0:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ANTS_TAC THENL
   [mg_pa_g4_uses ["ch0"; "aI"; "vs"; "mm"] REWRITE_TAC;
    DISCH_THEN(LABEL_TAC "deq" o CONJUNCT1)] THEN
  (* the eigenplane of f at lam, outside Sp less lam *)
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `O:B ring`; `M:num`; `f:complex->complex`;
    `lam:num`; `Sp DIFF {lam:num}`; `j:B->bool`; `iota:complex->B`]
   MG_EP_NEWFORM) THEN
  ANTS_TAC THENL
   [mg_pa_g4_uses
     ["kac"; "alg"; "mz"; "nf"; "nrm"; "pr"; "dvr"; "mx"; "cpl"; "fq"; "c0";
      "pj"; "ih"] REWRITE_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_DIFF THEN USE_THEN "fs" ACCEPT_TAC;
      USE_THEN "ms" MP_TAC THEN USE_THEN "pm" MP_TAC THEN
      REWRITE_TAC[IN_DIFF; IN_SING] THEN MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rc:(A->A)->B^2^2` (X_CHOOSE_THEN `d:num`
   (X_CHOOSE_THEN `lat:(num->B)->num->num->mgg_jz`
     (mg_pa_kernel_labels
       ["cadic"; "ctr"; "cunr"; "lhom"; "sat"; "gal"; "hk"])))) THEN
  (* rho and rc are homomorphisms into GL_2(O); they are conjugate *)
  USE_THEN "adeq" (fun th -> USE_THEN "cadic"
   (LABEL_TAC "cadic2" o GEN_REWRITE_RULE I [th])) THEN
  USE_THEN "radic" (LABEL_TAC "rhom" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  USE_THEN "cadic2" (LABEL_TAC "chom" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  SUBGOAL_THEN `local_ring (O:B ring) /\ noetherian_ring O`
  (CONJUNCTS_THEN2 (LABEL_TAC "loc") (LABEL_TAC "noe")) THENL
   [USE_THEN "dvr" MP_TAC THEN REWRITE_TAC[DVR] THEN
    MESON_TAC[PID_IMP_NOETHERIAN_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_equiv (subfield_generated k {},k) (I:A->A) (O:B ring)
      (rc:(A->A)->B^2^2) rho`
  (LABEL_TAC "eqv") THENL
   [MATCH_MP_TAC GALOIS_REP_EQUIV_SYM THEN
    USE_THEN "rhom" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC GALOIS_REP_ADIC_EQUIV_OF_CHARPOLY_FROBENIUS_UNCOND THEN
    MAP_EVERY EXISTS_TAC [`j:B->bool`; `Sp:num->bool`] THEN
    mg_pa_g4_uses
     ["ch0"; "gal0"; "loc"; "noe"; "mx"; "radic"; "cadic2"; "rirr"; "fs"]
     REWRITE_TAC THEN
    MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`; `t:A->A`] THEN
    DISCH_THEN(mg_pa_kernel_labels ["lp"; "lns"; "lv"; "lfr"]) THEN
    USE_THEN "lfr" (LABEL_TAC "tg" o
      MATCH_MP IS_FROBENIUS_AT_IMP_GALOIS_GROUP) THEN
    USE_THEN "rhom" (fun th -> USE_THEN "tg" (fun tg -> LABEL_TAC "rm"
     (MATCH_MP GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX
       (CONJ th tg)))) THEN
    USE_THEN "chom" (fun th -> USE_THEN "tg" (fun tg -> LABEL_TAC "cm"
     (MATCH_MP GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX
       (CONJ th tg)))) THEN
    USE_THEN "rm" (fun t1 -> USE_THEN "cm" (fun t2 ->
      REWRITE_TAC[MATCH_MP RING_MATRIX_CHARPOLY_EQ_2 (CONJ t1 t2)])) THEN
    SUBGOAL_THEN
     `~(l divides M) /\ ~(l = lam) /\ ~(l IN Sp DIFF {lam:num})`
    (mg_pa_kernel_labels ["lm"; "ll"; "ld"]) THENL
     [USE_THEN "lns" MP_TAC THEN USE_THEN "ls" MP_TAC THEN
      USE_THEN "lp" MP_TAC THEN USE_THEN "ms" MP_TAC THEN
      REWRITE_TAC[IN_DIFF; IN_SING] THEN MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "rtr" (MP_TAC o SPECL
     [`l:num`; `v:A->bool`; `m:A->bool`; `t:A->A`]) THEN
    ANTS_TAC THENL
     [mg_pa_g4_uses ["lp"; "lm"; "lns"; "lv"; "lfr"] REWRITE_TAC;
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    USE_THEN "ctr" (MP_TAC o SPECL
     [`l:num`; `v:A->bool`; `m:A->bool`; `t:A->A`]) THEN
    ANTS_TAC THENL
     [USE_THEN "frobeq" (fun th -> REWRITE_TAC[th]) THEN
      mg_pa_g4_uses ["lp"; "lm"; "ld"; "ll"; "lv"; "lfr"] REWRITE_TAC;
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  (* an invertible c with c rc(sg) = rho(sg) c *)
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`; `O:B ring`;
    `rc:(A->A)->B^2^2`; `rho:(A->A)->B^2^2`]
   GALOIS_REP_EQUIV_INTERTWINING) THEN
  ANTS_TAC THENL
   [mg_pa_g4_uses ["chom"; "rhom"] REWRITE_TAC; ALL_TAC] THEN
  USE_THEN "eqv" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B^2^2` (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "cm") (LABEL_TAC "cu")) (LABEL_TAC "itw"))) THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier(galois_group(subfield_generated k {},k) (I:A->A))
         ==> ring_matrix (O:B ring) ((rc:(A->A)->B^2^2) sg) /\
             ring_matrix O ((rho:(A->A)->B^2^2) sg) /\
             ring_matrix_mul O c (rc sg) = ring_matrix_mul O (rho sg) c`
  (LABEL_TAC "gm") THENL
   [X_GEN_TAC `sg:A->A` THEN DISCH_THEN(LABEL_TAC "sgg") THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "chom" (fun th -> USE_THEN "sgg" (fun tg -> ACCEPT_TAC
       (MATCH_MP GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX
         (CONJ th tg))));
      USE_THEN "rhom" (fun th -> USE_THEN "sgg" (fun tg -> ACCEPT_TAC
       (MATCH_MP GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX
         (CONJ th tg))));
      USE_THEN "itw" MATCH_MP_TAC THEN USE_THEN "sgg" ACCEPT_TAC];
    ALL_TAC] THEN
  (* the functional of the line of P, composed with c *)
  ABBREV_TAC
   `fn = \x:num->B.
           ring_sub O
            (ring_mul O ((P:B^2^2)$1$1)
              (ring_matrix_vector_mul O (c:B^2^2) (shift_vector x:B^2)$2))
            (ring_mul O (P$2$1)
              (ring_matrix_vector_mul O c (shift_vector x:B^2)$1))` THEN
  MP_TAC(ISPECL
   [`O:B ring`; `P:B^2^2`; `c:B^2^2`; `rc:(A->A)->B^2^2`;
    `rho:(A->A)->B^2^2`; `fn:(num->B)->B`] MG_PA_LINE_FUNCTIONAL) THEN
  ANTS_TAC THENL
   [mg_pa_g4_uses ["pmat"; "pu"; "cm"; "cu"] REWRITE_TAC THEN
    EXPAND_TAC "fn" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(mg_pa_kernel_labels ["fhom"; "flin"; "fx"; "fpt"]) THEN
  SUBGOAL_THEN
   `!sg x. sg IN group_carrier
                  (decomposition_group(rational_field,k:A ring) h m0) /\
           x IN group_carrier
                 (FST(free_module (O:B ring) {i:num | i < dimindex(:2)})) /\
           (fn:(num->B)->B) x = ring_0 O
           ==> fn (matrix_action O (rc:(A->A)->B^2^2) sg x) = ring_0 O`
  (LABEL_TAC "fdec") THENL
   [MAP_EVERY X_GEN_TAC [`sg:A->A`; `x:num->B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sgd") (LABEL_TAC "xz")) THEN
    USE_THEN "deceq" (fun th -> USE_THEN "sgd"
     (LABEL_TAC "sgd2" o REWRITE_RULE[th])) THEN
    SUBGOAL_THEN
     `(sg:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
    (LABEL_TAC "sgg") THENL
     [USE_THEN "sgd2" MP_TAC THEN SPEC_TAC(`sg:A->A`,`sg:A->A`) THEN
      REWRITE_TAC[decomposition_group; GSYM SUBSET;
                  GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
      ALL_TAC] THEN
    USE_THEN "deq" (fun th -> USE_THEN "sgd2"
     (LABEL_TAC "sgi" o REWRITE_RULE[GSYM th])) THEN
    USE_THEN "fpt" (MP_TAC o SPEC `sg:A->A`) THEN
    ANTS_TAC THENL
     [USE_THEN "gm" MATCH_MP_TAC THEN USE_THEN "sgg" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ANTS_TAC THENL
     [USE_THEN "hd" MATCH_MP_TAC THEN USE_THEN "sgi" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "xz" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg x. sg IN group_carrier
                  (inertia_group(rational_field,k:A ring) h
                     (subring_generated k v0) m0) /\
           x IN group_carrier
                 (FST(free_module (O:B ring) {i:num | i < dimindex(:2)}))
           ==> (fn:(num->B)->B) (matrix_action O (rc:(A->A)->B^2^2) sg x) =
               fn x`
  (LABEL_TAC "finr") THENL
   [MAP_EVERY X_GEN_TAC [`sg:A->A`; `x:num->B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sgn") (LABEL_TAC "xc")) THEN
    USE_THEN "ineq" (fun th -> USE_THEN "sgn"
     (LABEL_TAC "sgn2" o REWRITE_RULE[th])) THEN
    USE_THEN "sgn2" (LABEL_TAC "sgg" o
      MATCH_MP INERTIA_GROUP_IMP_GALOIS_GROUP) THEN
    USE_THEN "fpt" (MP_TAC o SPEC `sg:A->A`) THEN
    ANTS_TAC THENL
     [USE_THEN "gm" MATCH_MP_TAC THEN USE_THEN "sgg" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `w:B^2` THEN DISCH_THEN(LABEL_TAC "wv") THEN
      USE_THEN "hi" MATCH_MP_TAC THEN
      mg_pa_g4_uses ["sgn2"; "wv"] REWRITE_TAC;
      ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "xc" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg x. is_frobenius_at (rational_field,k:A ring) h (v0,m0) lam sg /\
           x IN group_carrier
                 (FST(free_module (O:B ring) {i:num | i < dimindex(:2)}))
           ==> (fn:(num->B)->B) (matrix_action O (rc:(A->A)->B^2^2) sg x) =
               ring_mul O al (fn x)`
  (LABEL_TAC "ffr") THENL
   [MAP_EVERY X_GEN_TAC [`sg:A->A`; `x:num->B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sgf") (LABEL_TAC "xc")) THEN
    USE_THEN "frobeq" (fun th -> USE_THEN "sgf"
     (LABEL_TAC "sgf2" o GEN_REWRITE_RULE I [th])) THEN
    USE_THEN "sgf2" (LABEL_TAC "sgg" o
      MATCH_MP IS_FROBENIUS_AT_IMP_GALOIS_GROUP) THEN
    USE_THEN "fpt" (MP_TAC o SPEC `sg:A->A`) THEN
    ANTS_TAC THENL
     [USE_THEN "gm" MATCH_MP_TAC THEN USE_THEN "sgg" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `al:B` o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL
     [USE_THEN "alc" (fun th -> REWRITE_TAC[th]) THEN
      X_GEN_TAC `w:B^2` THEN DISCH_THEN(LABEL_TAC "wv") THEN
      USE_THEN "hf" MATCH_MP_TAC THEN
      mg_pa_g4_uses ["sgf2"; "wv"] REWRITE_TAC;
      ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "xc" ACCEPT_TAC;
    ALL_TAC] THEN
  (* the ideal j; a_lam(f) in O; the Hecke operator at lam on the lattice *)
  USE_THEN "mx" (LABEL_TAC "jid" o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `~(lam IN Sp DIFF {lam:num}) /\
    (iota:complex->B) (qcoefficient (&1) f lam) IN ring_carrier O`
  (CONJUNCTS_THEN2 (LABEL_TAC "lnd") (LABEL_TAC "ac")) THENL
   [CONJ_TAC THENL [REWRITE_TAC[IN_DIFF; IN_SING]; ALL_TAC] THEN
    USE_THEN "ih" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET_UNIV; IN_ELIM_THM] THEN
    EXISTS_TAC `lam:num` THEN
    mg_pa_g4_uses ["pr"; "pm"] (fun ths ->
      REWRITE_TAC(IN_DIFF::IN_SING::ths));
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `O:B ring`; `j:B->bool`; `M:num`; `lam:num`;
    `v0:A->bool`; `m0:A->bool`; `rc:(A->A)->B^2^2`; `d:num`;
    `lat:(num->B)->num->num->mgg_jz`;
    `(iota:complex->B) (qcoefficient (&1) f lam)`; `al:B`; `fn:(num->B)->B`]
   MG_PA_G4_FUNCTIONAL) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  mg_pa_g4_uses
   ["kac"; "alg"; "mz"; "pr"; "p2"; "pm"; "vlo"; "jid"; "cpl"; "pj"; "ac";
    "alc"; "lhom"; "sat"; "gal"; "fhom"; "flin"; "fdec"; "finr"; "ffr";
    "fx"] REWRITE_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:num->B`; `i:num`; `n:num`] THEN
  DISCH_THEN(fun th -> USE_THEN "hk" (fun hk -> USE_THEN "pr" (fun t1 ->
    USE_THEN "pm" (fun t2 -> USE_THEN "lnd" (fun t3 ->
      MATCH_ACCEPT_TAC
       (MATCH_MP hk (CONJ t1 (CONJ t2 (CONJ t3 th))))))))));;

(* ------------------------------------------------------------------------- *)
(* Remove the type abbreviations; restore the interface and the flag.        *)
(* ------------------------------------------------------------------------- *)

do_list remove_type_abbrev ["mgg_jz"; "mgg_jc"];;
the_interface := mg_pa_g4_saved_interface;;
type_invention_error := mg_pa_g4_saved_tie;;
