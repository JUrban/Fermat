(* ========================================================================= *)
(* MODULARITY LIFTING ON RINGS OF TRACES: THE RUNG AT p.                     *)
(*                                                                           *)
(* Two levels of Hecke data over the coefficient ring l (FLT/                *)
(* ml_rt_defs.ml, ml_rt_types.ml): the lower one of the type                 *)
(* (Smin,ins,lin,zl,0), flat at p, with a point piT1 and its pairing; the    *)
(* upper one of the type (Smin,ins,lin,zl,2), ordinary at p, with a point    *)
(* piT0 in the full sense. At a place (Vp,Mp) over p the upper point has a   *)
(* frame P0 over l: the line through its first column is stable under the    *)
(* decomposition group, the inertia group acts trivially modulo it, and an   *)
(* element sg of the decomposition group acts by alpha modulo it. The two    *)
(* levels are linked with the constant alpha^2 - 1 (ml_rung_link), and the   *)
(* traces of the two points agree.                                           *)
(*                                                                           *)
(*   ML_RT_RUNG_P   if the lower module is free over the lower Hecke ring,   *)
(*       that ring is a complete intersection over l, and every lift of the  *)
(*       lower type over the dual numbers of the quotients of l has the      *)
(*       traces of a point of it, then the upper module is free over the     *)
(*       upper Hecke ring, that ring is a complete intersection over l, and  *)
(*       every lift of the upper type over a finite local l-algebra, on any  *)
(*       type, has the traces of a point of it.                              *)
(*                                                                           *)
(* The proof is that of the rungs (FLT/ml_rt_rung_common.ml) with the        *)
(* cotangent bound of FLT/rungbound_ordline.ml. What belongs to p:           *)
(*   ML_LIFT_TYPE_RESIDUAL_ORDINARY, ML_LIFT_TYPE_ORDINARY_OF_FLAT,          *)
(*   ML_RT_RUNG_P_LOWER   the lower lift has the upper type: the residual    *)
(*       representation is ordinary at p as the reduction of the upper lift, *)
(*       and a flat lift of an ordinary residual representation over a       *)
(*       complete noetherian local ring is ordinary;                         *)
(*   ML_RT_LOCAL_FIELD_AT_P   an algebraic closure c of Q_p with an          *)
(*       embedding of qb for the place (Vp,Mp), and the map of the Galois    *)
(*       group of c into the decomposition group at Mp;                      *)
(*   GALOIS_REP_ORDINARY_AT_MATRIX_ACTION, GALOIS_REP_FLAT_AT_OF_PADIC_      *)
(*   MODULE, GALOIS_REP_FINITE_LEVEL_ADIC_FINITE, GALOIS_REP_LOCAL_LIFT_     *)
(*   KERNEL_OPEN, LOCAL_GALOIS_TO_GLOBAL_ROOT_POW   what the bound asks of   *)
(*       the lift along a point of a cover in the dual numbers: its line,    *)
(*       its type when its module is flat over Z_p, its open kernel, its     *)
(*       determinant;                                                        *)
(*   ML_RT_RUNG_P_BOUND   the cotangent bound at a cover of the two levels:  *)
(*       the length at the cover is at most the length at the lower Hecke    *)
(*       ring plus the length of l / (alpha^2 - 1).                          *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the overloading interface at its end.                                     *)
(* ========================================================================= *)

let ml_rt_rung_atp_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* ml_rung_cover, ML_RUNG_COVER_POINTS_EQ, ML_RUNG_COVER_FRAME,
   ML_RUNG_COVER_POINT, ML_RT_RUNG; in its closure FLT/ml_rt_types.ml,
   ml_rt_defs.ml, tracelifts.ml (mlxb_label_conjuncts), numcrit.ml *)
needs "FLT/ml_rt_rung_common.ml";;
type_invention_error := false;;
(* LENGTH_COTANGENT_LE_ADD_ORDINARY_LINE_REP *)
needs "FLT/rungbound_ordline.ml";;
type_invention_error := false;;
(* GALOIS_REP_ORDINARY_AT_OF_FLAT_AT; in its closure FLT/flattangent.ml
   (PADIC_EMBEDDING_OVER_PLACE), flatrep_padic.ml (GALOIS_REP_FLAT_AT_OF_
   PADIC), flatrep.ml, localfield_l2g.ml, galrepcond.ml, galrep.ml *)
needs "FLT/flatordline.ml";;
type_invention_error := false;;
(* RING_MATRIX_COLUMN_UNIMODULAR_2, MATRIX_ACTION_LINE_SCALAR_2,
   MATRIX_ACTION_LINE_QUOTIENT_1_2 *)
needs "FLT/ml_rt_type.ml";;
type_invention_error := true;;

let ml_rt_rung_atp_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS: REPRESENTATIONS OVER FINITE LOCAL RINGS AND THE LOCAL     *)
(* FIELD AT p.                                                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A finite ring is noetherian (every ideal is a finite set of generators of *)
(* itself).                                                                  *)
(* ------------------------------------------------------------------------- *)

let NOETHERIAN_FINITE_RING = prove
 (`!r:A ring. FINITE(ring_carrier r) ==> noetherian_ring r`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[noetherian_ring; finitely_generated_ideal] THEN
  X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN EXISTS_TAC `j:A->bool` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_RING_IDEAL] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `ring_carrier (r:A ring)` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An adic representation over a finite local ring is at finite level: it is *)
(* at finite level modulo the zero ideal (GALOIS_REP_ADIC_FINITE_LEVEL_      *)
(* QUOTIENT of FLT/galrep.ml), and a matrix that is 1 modulo the zero        *)
(* ideal is 1.                                                               *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_FINITE_LEVEL_ADIC_FINITE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (r:(B->B)->R^N^N).
        local_ring a /\ FINITE(ring_carrier a) /\ proper_ideal a j /\
        galois_rep_adic (k,l) h a j r
        ==> galois_rep_finite_level (k,l) h (general_linear_group a) r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts ["loc"; "fin"; "prj"; "ad"]) THEN
  USE_THEN "ad" (LABEL_TAC "hr" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `a:R ring`; `j:R->bool`;
    `r:(B->B)->R^N^N`; `{ring_0 (a:R ring)}`]
   GALOIS_REP_ADIC_FINITE_LEVEL_QUOTIENT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NOETHERIAN_FINITE_RING; RING_IDEAL_0] THEN
    SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_0] THEN
    REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[galois_rep_finite_level; GENERAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:B->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lev"))) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:B->B` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix a ((r:(B->B)->R^N^N) g)` (LABEL_TAC "rm") THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(k:A ring,l:B ring) (h:A->B)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "lev" (MP_TAC o SPEC `g:B->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`a:R ring`; `a:R ring`; `\x:R. x`; `{ring_0 (a:R ring)}`;
    `(r:(B->B)->R^N^N) g`] RING_MATRIX_MAP_COSET_MAP_EQ_1) THEN
  ASM_REWRITE_TAC[RING_IDEAL_0; RING_HOMOMORPHISM_ID; RING_MATRIX_MAP_ID] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_SING] THEN
  DISCH_THEN(LABEL_TAC "ent") THEN
  SIMP_TAC[CART_EQ] THEN
  X_GEN_TAC `u:num` THEN STRIP_TAC THEN X_GEN_TAC `v:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`a:R ring`; `((r:(B->B)->R^N^N) g)$u$v`;
    `(ring_matrix_1 (a:R ring):R^N^N)$u$v`] RING_SUB_EQ_0) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "rm" MP_TAC;
      MP_TAC(ISPEC `a:R ring` RING_MATRIX_1)] THEN
    REWRITE_TAC[ring_matrix] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM) THEN USE_THEN "ent" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* For a representation r at finite level and a continuous homomorphism d of *)
(* a group G1 with a topology into the Galois group, the elements of G1      *)
(* that act trivially through r o d on the free module form an open set: the *)
(* preimage under d of the kernel of r, which is open.                       *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_LOCAL_LIFT_KERNEL_OPEN = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r:(B->B)->R^N^N)
    (G1:H group) top1 (d:H->B->B).
        group_homomorphism (galois_group (k,l) h,general_linear_group a) r /\
        galois_rep_finite_level (k,l) h (general_linear_group a) r /\
        group_homomorphism (G1,galois_group (k,l) h) d /\
        continuous_map (top1,krull_topology (k,l) h) d /\
        topspace top1 = group_carrier G1
        ==> open_in top1
             (lift_kernel G1 (dimindex(:N)) a
                (\s. matrix_action a r (d s)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts ["hr"; "lev"; "hd"; "cd"; "tp"]) THEN
  SUBGOAL_THEN
   `lift_kernel (G1:H group) (dimindex(:N)) (a:R ring)
      (\s. matrix_action a (r:(B->B)->R^N^N) ((d:H->B->B) s)) =
    {x | x IN topspace top1 /\
         d x IN group_kernel
                 (galois_group (k:A ring,l:B ring) (h:A->B),
                  general_linear_group a) r}`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[lift_kernel; group_kernel; EXTENSION; IN_ELIM_THM;
                    GENERAL_LINEAR_GROUP] THEN
    X_GEN_TAC `s:H` THEN
    ASM_CASES_TAC `(s:H) IN group_carrier G1` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(d:H->B->B) s IN
      group_carrier (galois_group (k:A ring,l:B ring) (h:A->B))`
    ASSUME_TAC THENL
     [USE_THEN "hd" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[matrix_action] THEN
    MATCH_MP_TAC RING_MATRIX_VECTOR_MUL_FIXES_FREE_MODULE THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group (k:A ring,l:B ring) (h:A->B)` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `krull_topology (k:A ring,l:B ring) (h:A->B)` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM GALOIS_REP_FINITE_LEVEL_OPEN]]);;

(* ------------------------------------------------------------------------- *)
(* FLAT AT p FROM ONE MODULE. Let a be a finite local ring, r an adic        *)
(* representation of the Galois group of l in GL_N(a), and e an embedding of *)
(* l in an algebraic closure c of Q_p. If the module a^N, with the Galois    *)
(* group of c acting through local_galois_to_global (l,c) e and r, is a flat *)
(* Galois module over Z_p, then r is flat at p: the module of every quotient *)
(* a / J is the image of a^N (FLAT_GALOIS_MODULE_FREE_PUSHFORWARD of         *)
(* FLT/flatrep.ml), and GALOIS_REP_FLAT_AT_OF_PADIC of FLT/                  *)
(* flatrep_padic.ml applies.                                                 *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_FLAT_AT_OF_PADIC_MODULE = prove
 (`!(l:B ring) (a:R ring) j (r:(B->B)->R^N^N) p (c:C ring) hc e.
        ring_char l = 0 /\
        galois_extension(subfield_generated l {},l) I /\ prime p /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) hc /\
        ring_monomorphism(l,c) e /\
        local_ring a /\ FINITE(ring_carrier a) /\ proper_ideal a j /\
        galois_rep_adic (subfield_generated l {},l) I a j r /\
        flat_galois_module (padic_integer_ring p,c)
          (hc o padic_integer_inclusion p)
          (FST(free_module a {i | i < dimindex(:N)}))
          (matrix_action a (\t. r (local_galois_to_global (l,c) e t)))
        ==> galois_rep_flat_at (subfield_generated l {},l) I a j r p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["ch0"; "gal"; "pp"; "acc"; "alg"; "mono"; "loc"; "fin"; "prj"; "ad";
    "flat"]) THEN
  USE_THEN "ad" (LABEL_TAC "hr" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  MATCH_MP_TAC GALOIS_REP_FLAT_AT_OF_PADIC THEN
  MAP_EVERY EXISTS_TAC
   [`c:C ring`; `hc:((num->int->bool)#(num->int->bool)->bool)->C`;
    `e:B->C`] THEN
  ASM_SIMP_TAC[NOETHERIAN_FINITE_RING] THEN
  REWRITE_TAC[galois_rep_flat_at_padic] THEN
  SUBGOAL_THEN
   `!J. ring_ideal (a:R ring) J
        ==> FINITE(ring_carrier(quotient_ring a J)) /\
            ring_homomorphism (a,quotient_ring a J) (ring_coset a J)`
  (LABEL_TAC "quo") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; QUOTIENT_RING_CARRIER] THEN
    REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "prj" (fun th -> USE_THEN "quo" (fun q ->
      ACCEPT_TAC(CONJUNCT1(MATCH_MP q (MATCH_MP PROPER_IMP_RING_IDEAL th)))));
    ALL_TAC] THEN
  X_GEN_TAC `J:R->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "idJ") (LABEL_TAC "finJ")) THEN
  USE_THEN "idJ" (fun th -> USE_THEN "quo" (fun q ->
    LABEL_TAC "hJ" (CONJUNCT2(MATCH_MP q th)))) THEN
  USE_THEN "acc" (LABEL_TAC "fc" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `field_extension(padic_number_field p,c)
      (hc:((num->int->bool)#(num->int->bool)->bool)->C) /\
    galois_extension(padic_number_field p,c) hc`
  (CONJUNCTS_THEN2 (LABEL_TAC "fext") (LABEL_TAC "galc")) THENL
   [ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION; galois_extension;
                 ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier
              (galois_group(padic_integer_ring p,c:C ring)
                 (hc o padic_integer_inclusion p))
        ==> ring_matrix (a:R ring)
              ((r:(B->B)->R^N^N) (local_galois_to_global (l:B ring,c) e t))`
  (LABEL_TAC "rmat") THENL
   [X_GEN_TAC `t:C->C` THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM) THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group (subfield_generated (l:B ring) {},l) I` THEN
    USE_THEN "hr" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`l:B ring`; `c:C ring`; `e:B->C`; `t:C->C`]
      LOCAL_GALOIS_TO_GLOBAL) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`padic_integer_ring p`; `c:C ring`;
    `(hc:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p`;
    `dimindex(:N)`; `a:R ring`; `quotient_ring (a:R ring) J`;
    `ring_coset (a:R ring) J`;
    `matrix_action (a:R ring)
       (\t. (r:(B->B)->R^N^N)
              (local_galois_to_global (l:B ring,c:C ring) e t))`;
    `\t. matrix_action (quotient_ring (a:R ring) J)
           (\g. ring_matrix_map (ring_coset a J) ((r:(B->B)->R^N^N) g))
           (local_galois_to_global (l:B ring,c:C ring) e t)`]
   FLAT_GALOIS_MODULE_FREE_PUSHFORWARD) THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [USE_THEN "pp" (MP_TAC o CONJUNCT1 o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
    SIMP_TAC[DVR];
    MP_TAC(ISPECL
     [`p:num`; `c:C ring`;
      `hc:((num->int->bool)#(num->int->bool)->bool)->C`]
     PADIC_INTEGER_RING_EMBEDDED) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `padic_number_field p`; `c:C ring`;
      `padic_integer_inclusion p`;
      `hc:((num->int->bool)#(num->int->bool)->bool)->C`; `y:C`]
     FIELD_OF_FRACTIONS_GALOIS_DESCENT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC PADIC_NUMBER_FIELD THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC];
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_MATRIX_ACTION THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `a:R ring` THEN
    USE_THEN "hJ" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "rmat" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`t:C->C`; `v:num->R`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`a:R ring`; `quotient_ring (a:R ring) J`; `ring_coset (a:R ring) J`;
      `\t. (r:(B->B)->R^N^N) (local_galois_to_global (l:B ring,c:C ring) e t)`;
      `t:C->C`; `v:num->R`] MATRIX_ACTION_RESIDUE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [USE_THEN "hJ" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
       [USE_THEN "rmat" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[matrix_action]]]);;

(* ------------------------------------------------------------------------- *)
(* The condition "ordinary at p" reads a representation on the Galois group  *)
(* only. The name, the statement and the proof are those of FLT/             *)
(* ladderord.ml.                                                             *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_ORDINARY_AT_CONG = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r1:(B->B)->R^2^2) r2 p.
        (!g. g IN group_carrier(galois_group(k,l) h) ==> r2 g = r1 g) /\
        galois_rep_ordinary_at (k,l) h a r1 p
        ==> galois_rep_ordinary_at (k,l) h a r2 p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_ordinary_at] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:R^2^2` STRIP_ASSUME_TAC) THEN EXISTS_TAC
    `P:R^2^2` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!g. g IN group_carrier(decomposition_group(k,l) (h:A->B)
                            (m INTER ring_carrier(ring_of_integers l)))
         ==> g IN group_carrier(galois_group(k,l) h)) /\
    (!g. g IN group_carrier(inertia_group(k,l) (h:A->B)
                            (subring_generated l v) m)
         ==> g IN group_carrier(galois_group(k,l) h))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[decomposition_group; inertia_group] THEN
    SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(r2:(B->B)->R^2^2) g = r1 g` SUBST1_TAC THENL
    [ASM_SMT_TAC[]; ASM_SMT_TAC[]];
    MAP_EVERY X_GEN_TAC [`g:B->B`; `x:R^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(r2:(B->B)->R^2^2) g = r1 g` SUBST1_TAC THENL
    [ASM_SMT_TAC[]; ASM_SMT_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* THE LINE OF AN ORDINARY REPRESENTATION, ON THE FREE MODULE. A             *)
(* representation rw over a local ring b that is ordinary at p has, at a     *)
(* place (v,m) over p, a unimodular vector u of the free module b^2 that     *)
(* every element of the decomposition group multiplies by a scalar, while    *)
(* every element of the inertia group moves every vector by a multiple of u: *)
(* u is the first column of the matrix of the line (RING_MATRIX_COLUMN_      *)
(* UNIMODULAR_2, MATRIX_ACTION_LINE_SCALAR_2, MATRIX_ACTION_LINE_QUOTIENT_   *)
(* 1_2 of FLT/ml_rt_type.ml). The inertia group is taken in its form         *)
(* on the ring of integers.                                                  *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_ORDINARY_AT_MATRIX_ACTION = prove
 (`!(qb:A ring) (b:B ring) (rw:(A->A)->B^2^2) p v m.
        ring_char qb = 0 /\
        algebraic_extension (subfield_generated qb {},qb) I /\
        local_ring b /\ valuation_lies_over qb (v,m) p /\
        galois_rep_ordinary_at (subfield_generated qb {},qb) I b rw p
        ==> ?u. u IN group_carrier(FST(free_module b {i:num | i < 2})) /\
                (ring_unit b (u 0) \/ ring_unit b (u 1)) /\
                (!g. g IN group_carrier
                           (decomposition_group
                              (subfield_generated qb {},qb) I
                              (m INTER ring_carrier(ring_of_integers qb)))
                     ==> ?z. z IN ring_carrier b /\
                             matrix_action b rw g u =
                             SND(free_module b {i:num | i < 2}) z u) /\
                (!g w. g IN group_carrier
                             (inertia_group
                                (subfield_generated qb {},qb) I
                                (ring_of_integers qb)
                                (m INTER ring_carrier(ring_of_integers qb))) /\
                       w IN group_carrier(FST(free_module b {i:num | i < 2}))
                       ==> ?z. z IN ring_carrier b /\
                               matrix_action b rw g w =
                               group_mul (FST(free_module b {i:num | i < 2}))
                                 w
                                 (SND(free_module b {i:num | i < 2}) z u))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts ["ch0"; "alg"; "loc"; "vl"; "ord"]) THEN
  USE_THEN "vl" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  USE_THEN "ord" (MP_TAC o SPECL [`v:A->bool`; `m:A->bool`] o
    GEN_REWRITE_RULE I [galois_rep_ordinary_at]) THEN
  ANTS_TAC THENL [USE_THEN "vl" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:B^2^2`
   (mlxb_label_conjuncts ["Pm"; "Pu"; "Pd"; "Pi"])) THEN
  MP_TAC(ISPECL [`b:B ring`; `P:B^2^2`] RING_MATRIX_COLUMN_UNIMODULAR_2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `cl = (lambda i. (P:B^2^2)$i$1):B^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "clv")
   (CONJUNCTS_THEN2 (LABEL_TAC "clm") (LABEL_TAC "clu"))) THEN
  EXISTS_TAC `unshift_vector (cl:B^2)` THEN
  USE_THEN "clm" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "clu" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    USE_THEN "Pd" (MP_TAC o SPEC `g:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MATRIX_ACTION_LINE_SCALAR_2 THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`g:A->A`; `w:num->B`] THEN STRIP_TAC THEN
    MATCH_MP_TAC MATRIX_ACTION_LINE_QUOTIENT_1_2 THEN
    USE_THEN "clv" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "Pi" MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC QBAR_INERTIA_GROUP_INTEGERS_SUBSET_VALUATION THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(REWRITE_RULE[DIMINDEX_2]
       (ISPECL [`b:B ring`; `w:num->B`]
         (INST_TYPE [`:2`,`:N`] SHIFT_VECTOR_IN_RING_VECTOR_FREE_MODULE))) THEN
      FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Roots of unity under local_galois_to_global: for an embedding e of k in a *)
(* field c and an automorphism t of c that raises the n-th roots of unity of *)
(* c to the power a, the automorphism local_galois_to_global (k,c) e t of k  *)
(* raises the n-th roots of unity of k to the power a (e is injective and    *)
(* intertwines the two automorphisms).                                       *)
(* ------------------------------------------------------------------------- *)

let LOCAL_GALOIS_TO_GLOBAL_ROOT_POW = prove
 (`!(k:A ring) (c:C ring) e t n a.
        galois_extension(subfield_generated k {},k) I /\ field c /\
        ring_monomorphism(k,c) e /\ ring_automorphism c t /\
        (!z. z IN ring_carrier c /\ ring_pow c z n = ring_1 c
             ==> t z = ring_pow c z a)
        ==> !x. x IN ring_carrier k /\ ring_pow k x n = ring_1 k
                ==> local_galois_to_global (k,c) e t x = ring_pow k x a`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts ["gal"; "fc"; "mono"; "aut"; "root"]) THEN
  X_GEN_TAC `x:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xk") (LABEL_TAC "xn")) THEN
  USE_THEN "mono" (LABEL_TAC "he" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `t:C->C`]
    LOCAL_GALOIS_TO_GLOBAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lin") (LABEL_TAC "lcomp")) THEN
  SUBGOAL_THEN
   `local_galois_to_global (k:A ring,c:C ring) e t x IN ring_carrier k`
  (LABEL_TAC "lxk") THENL
   [USE_THEN "lin" (MP_TAC o CONJUNCT1 o REWRITE_RULE[IN_GALOIS_GROUP]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_IN_IMAGE th]) THEN
    USE_THEN "xk" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "mono" (MATCH_MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  USE_THEN "lxk" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "xk" (fun th -> REWRITE_TAC[MATCH_MP RING_POW th]) THEN
  USE_THEN "lcomp" (fun th -> USE_THEN "xk" (fun xk ->
    REWRITE_TAC[MATCH_MP th xk])) THEN
  USE_THEN "he" (fun th -> USE_THEN "xk" (fun xk ->
    REWRITE_TAC[MATCH_MP (MATCH_MP RING_HOMOMORPHISM_POW th) xk])) THEN
  USE_THEN "root" MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
    USE_THEN "he" (fun th -> REWRITE_TAC[th]) THEN USE_THEN "xk" ACCEPT_TAC;
    USE_THEN "he" (fun th -> USE_THEN "xk" (fun xk ->
      REWRITE_TAC[GSYM(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_POW th) xk)])) THEN
    USE_THEN "xn" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "he" (ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_1)]);;

(* ------------------------------------------------------------------------- *)
(* THE LOCAL FIELD AT A PLACE OVER p. For a place (Vp,Mp) of qb over p there *)
(* are an algebraic closure c of Q_p with its absolute value gv and an       *)
(* embedding e of qb in c for which Vp is the preimage of the unit ball      *)
(* (PADIC_EMBEDDING_OVER_PLACE of FLT/flattangent.ml). The map               *)
(* local_galois_to_global (qb,c) e of FLT/localfield_l2g.ml is then a        *)
(* continuous homomorphism of the Galois group of c over Z_p to the Galois   *)
(* group of qb; it lands in the decomposition group at Mp and is onto it;    *)
(* it intertwines the two actions through e; and it carries the elements s   *)
(* with gv (s y - y) < 1 on the unit ball into the inertia group at Mp.      *)
(* ------------------------------------------------------------------------- *)

let ML_RT_LOCAL_FIELD_AT_P = prove
 (`!(qb:A ring) p Vp Mp.
        qbar_setting qb /\ prime p /\ valuation_lies_over qb (Vp,Mp) p
        ==> ?(c:(((num->int->bool)#(num->int->bool)->bool)#num) ring)
             hp gv e.
              algebraically_closed_field c /\
              algebraic_extension(padic_number_field p,c) hp /\
              nonarchimedean_absolute_value c gv /\
              (!x. x IN ring_carrier c
                   ==> (gv x <= &1 <=>
                        integral_element (padic_integer_ring p,c)
                         (hp o padic_integer_inclusion p) x)) /\
              ring_monomorphism(qb,c) e /\
              {x | x IN ring_carrier qb /\
                   integral_element (padic_integer_ring p,c)
                    (hp o padic_integer_inclusion p) (e x)} = Vp /\
              group_homomorphism
               (galois_group(padic_integer_ring p,c)
                  (hp o padic_integer_inclusion p),
                galois_group (subfield_generated qb {},qb) I)
               (local_galois_to_global (qb,c) e) /\
              continuous_map
               (krull_topology(padic_integer_ring p,c)
                  (hp o padic_integer_inclusion p),
                krull_topology (subfield_generated qb {},qb) I)
               (local_galois_to_global (qb,c) e) /\
              (!s. s IN group_carrier
                         (galois_group(padic_integer_ring p,c)
                            (hp o padic_integer_inclusion p))
                   ==> local_galois_to_global (qb,c) e s IN
                       group_carrier
                        (decomposition_group (subfield_generated qb {},qb) I
                           (Mp INTER ring_carrier (ring_of_integers qb))) /\
                       !x. x IN ring_carrier qb
                           ==> e (local_galois_to_global (qb,c) e s x) =
                               s (e x)) /\
              (!s. s IN group_carrier
                         (galois_group(padic_integer_ring p,c)
                            (hp o padic_integer_inclusion p)) /\
                   (!y. y IN ring_carrier c /\ gv y <= &1
                        ==> gv(ring_sub c (s y) y) < &1)
                   ==> local_galois_to_global (qb,c) e s IN
                       group_carrier
                        (inertia_group (subfield_generated qb {},qb) I
                           (ring_of_integers qb)
                           (Mp INTER ring_carrier (ring_of_integers qb)))) /\
              (!g. g IN group_carrier
                         (decomposition_group (subfield_generated qb {},qb) I
                            (Mp INTER ring_carrier (ring_of_integers qb)))
                   ==> ?s. s IN group_carrier
                                 (galois_group(padic_integer_ring p,c)
                                    (hp o padic_integer_inclusion p)) /\
                           local_galois_to_global (qb,c) e s = g)`,
  let cv = `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`
  and hv = `hp:((num->int->bool)#(num->int->bool)->bool)->
               ((num->int->bool)#(num->int->bool)->bool)#num`
  and gvv = `gv:(((num->int->bool)#(num->int->bool)->bool)#num)->real`
  and ev = `e:A->((num->int->bool)#(num->int->bool)->bool)#num`
  and sv = `s:(((num->int->bool)#(num->int->bool)->bool)#num)->
              ((num->int->bool)#(num->int->bool)->bool)#num`
  and tv = `t:(((num->int->bool)#(num->int->bool)->bool)#num)->
              ((num->int->bool)#(num->int->bool)->bool)#num` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting])
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vl"))) THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`; `Vp:A->bool`; `Mp:A->bool`]
    PADIC_EMBEDDING_OVER_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC cv THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC hv THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC gvv THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC ev THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th] THEN STRIP_ASSUME_TAC th) THEN
  USE_THEN "vl" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD o
    check (fun th -> rand(concl th) = cv)) THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `padic_number_field p`; cv;
    `padic_integer_inclusion p`; hv] GALOIS_GROUP_FIELD_OF_FRACTIONS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PADIC_NUMBER_FIELD; ALGEBRAIC_IMP_FIELD_EXTENSION];
    DISCH_THEN(fun th -> REWRITE_TAC[krull_topology; th]) THEN
    REWRITE_TAC[GSYM krull_topology]] THEN
  MP_TAC(ISPECL [`p:num`; cv; hv; `qb:A ring`; ev; `Mp:A->bool`]
    LOCAL_GALOIS_TO_GLOBAL_DECOMPOSITION_ISOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iso") (LABEL_TAC "homeo")) THEN
  CONJ_TAC THENL
   [USE_THEN "iso" (MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[decomposition_group] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ_GEN] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_INTO_FULLTOPOLOGY THEN
    EXISTS_TAC
     `group_carrier
       (decomposition_group (subfield_generated (qb:A ring) {},qb) I
          (Mp INTER ring_carrier (ring_of_integers qb)))` THEN
    USE_THEN "homeo" (ACCEPT_TAC o MATCH_MP HOMEOMORPHIC_IMP_CONTINUOUS_MAP);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC sv THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`p:num`; cv; hv; `qb:A ring`; ev; sv; `Mp:A->bool`]
        LOCAL_GALOIS_TO_GLOBAL_DECOMPOSITION) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      MP_TAC(ISPECL [`qb:A ring`; cv; ev; sv] LOCAL_GALOIS_TO_GLOBAL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC sv THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; cv; hv; `qb:A ring`; ev; gvv; `Mp:A->bool`; sv]
      LOCAL_GALOIS_TO_GLOBAL_INERTIA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(g:A->A) IN group_carrier
      (galois_group (subfield_generated (qb:A ring) {},qb) I)`
  MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> free_in `g:A->A` (concl th))) THEN
    REWRITE_TAC[decomposition_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM; permutes]) THEN
  MP_TAC(ISPECL [`p:num`; cv; hv; `qb:A ring`; ev; `Mp:A->bool`; `g:A->A`]
    LOCAL_GALOIS_TO_GLOBAL_DECOMPOSITION_SURJECTIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC tv THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier qb` THEN ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[local_galois_to_global]);;

(* ========================================================================= *)
(* THE TYPE OF A LIFT AT p: FLAT GIVES ORDINARY.                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The residual representation of a lift that is ordinary at p is ordinary   *)
(* at p: the reduction of the matrix of the line is a matrix of the line.    *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_TYPE_RESIDUAL_ORDINARY = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl
    (a:B ring) pa rho.
        residue_map (a,k) pa /\
        ml_lift_type qb (k,r) p (Smin,ins,lin,zl,2) (a,pa) rho
        ==> galois_rep_ordinary_at (subfield_generated qb {},qb) I k r p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "resa") (mlxb_label_conjuncts
    ["ad"; "lf"; "un"; "dc"; "up"; "ln"; "c0"; "c1"; "c2"] o
    GEN_REWRITE_RULE I [ml_lift_type])) THEN
  USE_THEN "ad" (LABEL_TAC "hr" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  MATCH_MP_TAC GALOIS_REP_ORDINARY_AT_CONG THEN
  EXISTS_TAC `\g. ring_matrix_map (pa:B->K) ((rho:(A->A)->B^2^2) g)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "lf" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC GALOIS_REP_ORDINARY_AT_BASE_CHANGE THEN
    EXISTS_TAC `a:B ring` THEN
    USE_THEN "hr" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [USE_THEN "resa" (ACCEPT_TAC o
        MATCH_MP RESIDUE_MAP_IMP_RING_HOMOMORPHISM);
      USE_THEN "c2" MATCH_MP_TAC THEN REFL_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* FLAT GIVES ORDINARY, ON THE TYPE. Let p be odd and r ordinary at p. A     *)
(* lift of r of a type that is flat at p, over a noetherian local ring a     *)
(* that is complete for the kernel of its residue map, has the type that is  *)
(* ordinary at p (GALOIS_REP_ORDINARY_AT_OF_FLAT_AT of FLT/                  *)
(* flatordline.ml). The reduction of the lift modulo the kernel of pa is     *)
(* the image of r under the inverse of the isomorphism of a / ker pa onto k, *)
(* so it is ordinary at p.                                                   *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_TYPE_ORDINARY_OF_FLAT = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl
    (a:B ring) pa rho.
        qbar_setting qb /\ prime p /\ ~(p = 2) /\
        group_homomorphism
         (galois_group (subfield_generated qb {},qb) I,
          general_linear_group k) r /\
        galois_rep_ordinary_at (subfield_generated qb {},qb) I k r p /\
        residue_map (a,k) pa /\ noetherian_ring a /\
        adically_complete a (ring_kernel (a,k) pa) /\
        ml_lift_type qb (k,r) p (Smin,ins,lin,zl,0) (a,pa) rho
        ==> ml_lift_type qb (k,r) p (Smin,ins,lin,zl,2) (a,pa) rho`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["qs"; "pp"; "p2"; "hrb"; "ordk"; "resa"; "noe"; "cpa"; "ty"]) THEN
  USE_THEN "qs" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  USE_THEN "ty" (mlxb_label_conjuncts
    ["ad"; "lf"; "un"; "dc"; "up"; "ln"; "c0"; "c1"; "c2"] o
    GEN_REWRITE_RULE I [ml_lift_type]) THEN
  USE_THEN "ad" (LABEL_TAC "hr" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  USE_THEN "c0" (fun th -> LABEL_TAC "fl" (MP th (REFL `0`))) THEN
  USE_THEN "resa" (LABEL_TAC "hpa" o
    MATCH_MP RESIDUE_MAP_IMP_RING_HOMOMORPHISM) THEN
  MATCH_MP_TAC ML_LIFT_TYPE_AT_P THEN EXISTS_TAC `0` THEN
  USE_THEN "ty" (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[ARITH_EQ] THEN
  MATCH_MP_TAC GALOIS_REP_ORDINARY_AT_OF_FLAT_AT THEN
  EXISTS_TAC `ring_kernel (a:B ring,k:K ring) pa` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [USE_THEN "resa" (ACCEPT_TAC o MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING);
    USE_THEN "resa" (ACCEPT_TAC o MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:B ring`; `k:K ring`; `pa:B->K`]
    RING_ISOMORPHISM_QUOTIENT_LIFT_KERNEL) THEN
  ANTS_TAC THENL
   [USE_THEN "resa" MP_TAC THEN SIMP_TAC[residue_map]; ALL_TAC] THEN
  REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `qi:K->B->bool`
     (mlxb_label_conjuncts ["hq"; "hqi"; "qq"; "qqi"]))
   (LABEL_TAC "lift")) THEN
  MATCH_MP_TAC GALOIS_REP_ORDINARY_AT_CONG THEN
  EXISTS_TAC `\g. ring_matrix_map (qi:K->B->bool) ((r:(A->A)->K^2^2) g)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "lf" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (ASSUME
     `(g:A->A) IN group_carrier
        (galois_group (subfield_generated (qb:A ring) {},qb) I)`))]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `a:B ring` THEN CONJ_TAC THENL
     [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group (subfield_generated (qb:A ring) {},qb) I` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      USE_THEN "lift" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (ASSUME
       `(x:B) IN ring_carrier a`))]) THEN
      USE_THEN "qq" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_RING_KERNEL] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `x:B` THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC GALOIS_REP_ORDINARY_AT_BASE_CHANGE THEN
    EXISTS_TAC `k:K ring` THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE RUNG AT p.                                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Tools. The conjunction of the assumptions with the given labels, in that  *)
(* order, is passed to a theorem tactic; the clauses of the blocks of the    *)
(* statements below (the frame, the coefficient ring, the lower and the      *)
(* upper level) become assumptions with labels.                              *)
(* ------------------------------------------------------------------------- *)

let mlrgp_conj_then (ls:string list) (ttac:thm_tactic) : tactic =
  fun (asl,w as gl) ->
    ttac (end_itlist CONJ (map (fun s -> assoc s asl) ls)) gl;;

let mlrgp_blocks_tac : tactic =
  USE_THEN "frame" (mlxb_label_conjuncts
    ["qs"; "pp"; "p2"; "fk"; "fink"; "chk"; "res"; "irrodd"]) THEN
  USE_THEN "qs" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  USE_THEN "res" (LABEL_TAC "hrb" o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  USE_THEN "coeff" (mlxb_label_conjuncts
    ["resl"; "noe"; "cpl"; "pidnf"]) THEN
  USE_THEN "lower" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [ml_hecke_datum] (CONJUNCT1 th)) in
    MAP_EVERY (fun (s,th1) -> LABEL_TAC s th1)
     ["resT",el 0 cs; "hT",el 1 cs; "vT",el 2 cs; "finT",el 3 cs;
      "tT",el 4 cs]) THEN
  USE_THEN "upper" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [ml_hecke_datum] (CONJUNCT1 th))
    and ps = CONJUNCTS(GEN_REWRITE_RULE I [ml_hecke_point]
                         (CONJUNCT2 th)) in
    MAP_EVERY (fun (s,th1) -> LABEL_TAC s th1)
     ["resT0",el 0 cs; "tT0",el 4 cs; "hpi0",el 0 ps]);;

(* ------------------------------------------------------------------------- *)
(* THE LOWER LIFT HAS THE UPPER TYPE. The residual representation is         *)
(* ordinary at p as the reduction of the lift of the upper level             *)
(* (ML_LIFT_TYPE_RESIDUAL_ORDINARY); the lower Hecke ring is finite over l,  *)
(* so noetherian and complete; so its lift, which is flat at p, is ordinary  *)
(* at p (ML_LIFT_TYPE_ORDINARY_OF_FLAT).                                     *)
(* ------------------------------------------------------------------------- *)

let ML_RT_RUNG_P_LOWER = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl
    (l:L ring) pl (Th1:C ring) hT1 pT1 rhoT1 Fr1 (Mo1:Y group) eT1 B1 piT1
    (Th0:T ring) hT0 pT0 rhoT0 Fr0 (Mo0:X group) eT0 B0 piT0.
        (qbar_setting qb /\ prime p /\ ~(p = 2) /\
         field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
         residual_galois_rep (subfield_generated qb {},qb) I k r /\
         galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k
           r /\
         galois_rep_odd (subfield_generated qb {},qb) I k r) /\
        (residue_map (l,k) pl /\ noetherian_ring l /\
         adically_complete l (ring_kernel (l,k) pl) /\ PID l /\ ~field l) /\
        (ml_hecke_datum qb (k,r) p (Smin,ins,lin,zl,0) (l,pl)
           (Th1,hT1,pT1) rhoT1 Fr1 (Mo1,eT1) /\
         ml_hecke_pairing k (l,pl) (Th1,hT1,pT1) (Mo1,eT1) B1 piT1) /\
        (ml_hecke_datum qb (k,r) p (Smin,ins,lin,zl,2) (l,pl)
           (Th0,hT0,pT0) rhoT0 Fr0 (Mo0,eT0) /\
         ml_hecke_point k (l,pl) (Th0,hT0,pT0) (Mo0,eT0) B0 piT0)
        ==> ml_lift_type qb (k,r) p (Smin,ins,lin,zl,2) (Th1,pT1) rhoT1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts ["frame"; "coeff"; "lower"; "upper"]) THEN
  mlrgp_blocks_tac THEN
  mlrgp_conj_then ["resT0"; "tT0"]
   (fun th -> LABEL_TAC "ordk"
      (MATCH_MP ML_LIFT_TYPE_RESIDUAL_ORDINARY th)) THEN
  SUBGOAL_THEN `finite_algebra (l:L ring,Th1:C ring) hT1`
  (LABEL_TAC "faT") THENL
   [REWRITE_TAC[finite_algebra; algebra_module] THEN
    CONJ_TAC THENL [USE_THEN "hT" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "finT" (X_CHOOSE_THEN `sT:C->bool` MP_TAC) THEN
    REWRITE_TAC[MODULE_BASIS_IMP_FINITELY_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `noetherian_ring (Th1:C ring)` (LABEL_TAC "noeT") THENL
   [MATCH_MP_TAC(ISPECL [`l:L ring`; `Th1:C ring`; `hT1:L->C`]
      NOETHERIAN_FINITE_TYPE_ALGEBRA) THEN
    USE_THEN "noe" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "faT" (ACCEPT_TAC o MATCH_MP FINITE_IMP_FINITE_TYPE_ALGEBRA);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adically_complete (Th1:C ring) (ring_kernel (Th1,k:K ring) pT1)`
  (LABEL_TAC "cpT") THENL
   [USE_THEN "resT" (fun th -> REWRITE_TAC[CONJUNCT2
      (GEN_REWRITE_RULE I [residue_map] th)]) THEN
    MATCH_MP_TAC ADICALLY_COMPLETE_FINITE_LOCAL_ALGEBRA THEN
    MAP_EVERY EXISTS_TAC
     [`l:L ring`; `hT1:L->C`; `ring_kernel (l:L ring,k:K ring) pl`] THEN
    USE_THEN "noe" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "cpl" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "faT" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "resl" (fun th ->
      REWRITE_TAC[MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL th]) THEN
    USE_THEN "resT" (ACCEPT_TAC o MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING);
    ALL_TAC] THEN
  mlrgp_conj_then
   ["qs"; "pp"; "p2"; "hrb"; "ordk"; "resT"; "noeT"; "cpT"; "tT"]
   (fun th -> ACCEPT_TAC(MATCH_MP ML_LIFT_TYPE_ORDINARY_OF_FLAT th)));;

(* ------------------------------------------------------------------------- *)
(* THE COTANGENT BOUND AT A COVER. For a cover R0 of the two levels (a       *)
(* finite local l-algebra with a lift rhoR of the upper type and maps th to  *)
(* the lower and u to the upper Hecke ring: ml_rung_cover of                 *)
(* FLT/ml_rt_rung_common.ml), the cotangent module of R0 at the point        *)
(* piT1 o th has finite length, at most the length at the lower Hecke ring   *)
(* plus the length of l / (alpha^2 - 1): LENGTH_COTANGENT_LE_ADD_ORDINARY_   *)
(* LINE_REP of FLT/rungbound_ordline.ml at the Galois group of qb, the       *)
(* local field c at the place (Vp,Mp) and the restriction                    *)
(* local_galois_to_global (qb,c) e (ML_RT_LOCAL_FIELD_AT_P). Its frame is    *)
(* that of every rung (ML_RUNG_COVER_FRAME). The frame of the line: the      *)
(* representation (piT1 o th) o rhoR over l is intertwined with piT0 o rhoT0 *)
(* by a matrix cm of GL_2(l) (the cover carries rhoR to a conjugate of       *)
(* rhoT0, and piT1 o th = piT0 o u: ML_RUNG_COVER_POINTS_EQ), so cm P0 is a  *)
(* frame for it with the same alpha (ORDINARY_LINE_CONJUGATE). The four      *)
(* clauses on the points ps of R0 in the dual numbers D over a quotient of l *)
(* (ML_RUNG_COVER_POINT gives the upper type of the lift along ps):          *)
(*  (i) its determinant is cyclotomic (the clause of the type, with          *)
(*      LOCAL_GALOIS_TO_GLOBAL_ROOT_POW);                                    *)
(*  (ii) it has a line (GALOIS_REP_ORDINARY_AT_MATRIX_ACTION);               *)
(*  (iii) if its module is flat over Z_p it is flat at p (GALOIS_REP_FLAT_   *)
(*      AT_OF_PADIC_MODULE), so of the lower type, and by the universality   *)
(*      at the lower level ps factors through th: it kills the kernel of th; *)
(*  (iv) its kernel is open (GALOIS_REP_FINITE_LEVEL_ADIC_FINITE,            *)
(*      GALOIS_REP_LOCAL_LIFT_KERNEL_OPEN).                                  *)
(* ------------------------------------------------------------------------- *)

let ML_RT_RUNG_P_BOUND = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl
    (l:L ring) pl (Th1:C ring) hT1 pT1 rhoT1 Fr1 (Mo1:Y group) eT1 B1 piT1
    (Th0:T ring) hT0 pT0 rhoT0 Fr0 (Mo0:X group) eT0 B0 piT0
    Vp Mp (P0:L^2^2) alpha sg.
        (qbar_setting qb /\ prime p /\ ~(p = 2) /\
         field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
         residual_galois_rep (subfield_generated qb {},qb) I k r /\
         galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k
           r /\
         galois_rep_odd (subfield_generated qb {},qb) I k r) /\
        (residue_map (l,k) pl /\ noetherian_ring l /\
         adically_complete l (ring_kernel (l,k) pl) /\ PID l /\ ~field l) /\
        valuation_lies_over qb (Vp,Mp) p /\
        (ml_hecke_datum qb (k,r) p (Smin,ins,lin,zl,0) (l,pl)
           (Th1,hT1,pT1) rhoT1 Fr1 (Mo1,eT1) /\
         ml_hecke_pairing k (l,pl) (Th1,hT1,pT1) (Mo1,eT1) B1 piT1) /\
        (ml_hecke_datum qb (k,r) p (Smin,ins,lin,zl,2) (l,pl)
           (Th0,hT0,pT0) rhoT0 Fr0 (Mo0,eT0) /\
         ml_hecke_point k (l,pl) (Th0,hT0,pT0) (Mo0,eT0) B0 piT0) /\
        ~(ring_sub l (ring_pow l alpha 2) (ring_1 l) = ring_0 l) /\
        (!gg. gg IN group_carrier
                     (galois_group (subfield_generated qb {},qb) I)
              ==> ring_matrix_trace l (ring_matrix_map piT0 (rhoT0 gg)) =
                  ring_matrix_trace l (ring_matrix_map piT1 (rhoT1 gg))) /\
        (ring_matrix l P0 /\ ring_unit l (ring_matrix_det l P0) /\
         (!s. s IN group_carrier
                     (decomposition_group (subfield_generated qb {},qb) I
                        (Mp INTER ring_carrier (ring_of_integers qb)))
              ==> ring_matrix_vector_mul l
                    (ring_matrix_map piT0 (rhoT0 s))
                    (lambda i. P0$i$1) IN
                  ring_vector_line l (lambda i. P0$i$1)) /\
         (!s x. s IN group_carrier
                       (inertia_group (subfield_generated qb {},qb) I
                          (ring_of_integers qb)
                          (Mp INTER ring_carrier (ring_of_integers qb))) /\
                ring_vector l x
                ==> ((lambda i. ring_sub l
                        (ring_matrix_vector_mul l
                           (ring_matrix_map piT0 (rhoT0 s)) x$i)
                        (x$i)):L^2) IN
                    ring_vector_line l (lambda i. P0$i$1)) /\
         sg IN group_carrier
                 (decomposition_group (subfield_generated qb {},qb) I
                    (Mp INTER ring_carrier (ring_of_integers qb))) /\
         alpha IN ring_carrier l /\
         (!x. ring_vector l x
              ==> ((lambda i. ring_sub l
                      (ring_matrix_vector_mul l
                         (ring_matrix_map piT0 (rhoT0 sg)) x$i)
                      (ring_mul l alpha (x$i))):L^2) IN
                  ring_vector_line l (lambda i. P0$i$1))) /\
        ((?b. FINITE b /\ module_basis Th1 (Mo1,eT1) b) /\
         ml_ci_over l (Th1,hT1)) /\
        ml_rt_universal qb (k,r) p (Smin,ins,lin,zl,0) (l,pl) (Th1,hT1)
          rhoT1 (:(L->bool)#(L->bool))
        ==> !(R0:E ring) hR pR rhoR th u.
                ml_rung_cover qb (k,r) p (Smin,ins,lin,zl,2) (l,pl)
                  (Th1,hT1,rhoT1) (Th0,hT0,rhoT0) (R0,hR,pR) rhoR th u
                ==> finite_length_module l
                      (cotangent_module l (R0,hR) (piT1 o th)) /\
                    module_length l
                      (cotangent_module l (R0,hR) (piT1 o th)) <=
                    module_length l (cotangent_module l (Th1,hT1) piT1) +
                    module_length l
                      (quotient_module (ring_module l)
                         (ideal_generated l
                            {ring_sub l (ring_pow l alpha 2) (ring_1 l)}))`,
  let cty = `:((num->int->bool)#(num->int->bool)->bool)#num` in
  let loc = inst [cty,`:Z`] in
  let cv = loc `c:Z ring`
  and hv = loc `hp:((num->int->bool)#(num->int->bool)->bool)->Z`
  and gvv = loc `gv:Z->real`
  and ev = loc `e:A->Z`
  and sv = loc `s:Z->Z`
  and sgcv = loc `sgc:Z->Z`
  and gct = loc
   `galois_group(padic_integer_ring p,c:Z ring)
      (hp o padic_integer_inclusion p)`
  and dres = loc `local_galois_to_global (qb:A ring,c:Z ring) e`
  and gqt = `galois_group (subfield_generated (qb:A ring) {},qb) I`
  and krt = loc
   `krull_topology(padic_integer_ring p,c:Z ring)
      (hp o padic_integer_inclusion p)`
  and rwt = `\s. ring_matrix_map (ps:E->(L->bool)#(L->bool))
                   ((rhoR:(A->A)->E^2^2) s)` in
  (* a point ps of the cover in the dual numbers D: the three clauses of a   *)
  (* point become the assumption "point"; then the residue map of D, its     *)
  (* finiteness, the type of the lift along ps and its clauses               *)
  let split_point (rest:thm_tactic) : thm_tactic =
    fun th ->
      LABEL_TAC "point"
       (CONJ (CONJUNCT1 th)
          (CONJ (CONJUNCT1(CONJUNCT2 th))
                (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))))) THEN
      rest (CONJUNCT2(CONJUNCT2(CONJUNCT2 th))) in
  let point_tac : tactic =
    mlrgp_conj_then ["frame"; "coeff"; "lower"; "cover"; "point"]
     (fun th ->
        let pth = MATCH_MP ML_RUNG_COVER_POINT th in
        LABEL_TAC "resD" (CONJUNCT1 pth) THEN
        LABEL_TAC "finD" (CONJUNCT1(CONJUNCT2 pth)) THEN
        LABEL_TAC "tyD" (CONJUNCT1(CONJUNCT2(CONJUNCT2 pth))) THEN
        LABEL_TAC "kill" (CONJUNCT2(CONJUNCT2(CONJUNCT2 pth)))) THEN
    USE_THEN "resD" (LABEL_TAC "locD" o
      MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING) THEN
    USE_THEN "resD" (LABEL_TAC "prD" o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL o
      MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL) THEN
    USE_THEN "tyD" (fun th ->
      let cs = CONJUNCTS(GEN_REWRITE_RULE I [ml_lift_type] th) in
      LABEL_TAC "adD" (el 0 cs) THEN LABEL_TAC "dcD" (el 3 cs) THEN
      LABEL_TAC "ordD" (MP (el 8 cs) (REFL `2`))) in
  (* the ring D and the kernel of its residue map, read off the type *)
  let with_d (f:term->term->tactic) : tactic =
    USE_THEN "adD" (fun th ->
      let args = snd(strip_comb(concl th)) in f (el 2 args) (el 3 args)) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["frame"; "coeff"; "plc"; "lower"; "upper"; "cst"; "traces"; "localp";
    "free1"; "univ1"]) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cover") THEN
  mlrgp_blocks_tac THEN
  mlrgp_conj_then ["frame"; "coeff"; "lower"; "free1"; "cover"]
   (fun th -> MAP_EVERY ASSUME_TAC
     (CONJUNCTS(MATCH_MP ML_RUNG_COVER_FRAME th))) THEN
  mlrgp_conj_then ["lower"; "upper"; "traces"; "cover"]
   (fun th -> LABEL_TAC "pts" (MATCH_MP ML_RUNG_COVER_POINTS_EQ th)) THEN
  mlrgp_conj_then ["qs"; "pp"; "plc"]
   (fun th -> X_CHOOSE_THEN cv (X_CHOOSE_THEN hv
     (X_CHOOSE_THEN gvv (X_CHOOSE_THEN ev
       (mlxb_label_conjuncts
         ["acc"; "alg"; "nav"; "ball"; "mono"; "vpe"; "dhom"; "dcont";
          "ddec"; "diner"; "dsur"]))))
     (MATCH_MP ML_RT_LOCAL_FIELD_AT_P th)) THEN
  USE_THEN "cover" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [ml_rung_cover] th) in
    MAP_EVERY (fun (s,th1) -> LABEL_TAC s th1)
     ["tR",el 5 cs; "hu",el 10 cs; "equ",el 12 cs]) THEN
  USE_THEN "tT0" (LABEL_TAC "hr0" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic] o CONJUNCT1 o
    GEN_REWRITE_RULE I [ml_lift_type]) THEN
  USE_THEN "tR" (LABEL_TAC "hrR" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic] o CONJUNCT1 o
    GEN_REWRITE_RULE I [ml_lift_type]) THEN
  USE_THEN "localp" (mlxb_label_conjuncts
    ["P0m"; "P0u"; "P0d"; "P0i"; "sgd"; "alc"; "P0s"]) THEN
  USE_THEN "acc" (LABEL_TAC "fc" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   (loc `!s. s IN group_carrier
                   (galois_group(padic_integer_ring p,c:Z ring)
                      (hp o padic_integer_inclusion p))
             ==> local_galois_to_global (qb:A ring,c) e s IN
                 group_carrier
                  (galois_group (subfield_generated qb {},qb) I)`)
  (LABEL_TAC "dgq") THENL
   [USE_THEN "dhom" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  (* the frame of the upper point passes to the cover: the two              *)
  (* representations over l are intertwined by a matrix cm                   *)
  SUBGOAL_THEN
   `?cm:L^2^2.
        cm IN group_carrier(general_linear_group l) /\
        !g. g IN group_carrier
                   (galois_group (subfield_generated (qb:A ring) {},qb) I)
            ==> ring_matrix l
                  (ring_matrix_map (piT0:T->L) ((rhoT0:(A->A)->T^2^2) g)) /\
                ring_matrix l
                  (ring_matrix_map ((piT1:C->L) o (th:E->C))
                     ((rhoR:(A->A)->E^2^2) g)) /\
                ring_matrix_mul l cm (ring_matrix_map piT0 (rhoT0 g)) =
                ring_matrix_mul l
                  (ring_matrix_map (piT1 o th) (rhoR g)) cm`
  (X_CHOOSE_THEN `cm:L^2^2`
    (CONJUNCTS_THEN2 (LABEL_TAC "cmg") (LABEL_TAC "cmi"))) THENL
   [SUBGOAL_THEN
     `group_homomorphism
       (galois_group (subfield_generated (qb:A ring) {},qb) I,
        general_linear_group (l:L ring))
       (\g. ring_matrix_map (piT0:T->L) ((rhoT0:(A->A)->T^2^2) g)) /\
      group_homomorphism
       (galois_group (subfield_generated qb {},qb) I,
        general_linear_group l)
       (\g. ring_matrix_map piT0
              (ring_matrix_map (u:E->T) ((rhoR:(A->A)->E^2^2) g)))`
    (CONJUNCTS_THEN2 (LABEL_TAC "h1") (LABEL_TAC "h2")) THENL
     [CONJ_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
      EXISTS_TAC `Th0:T ring` THEN
      USE_THEN "hpi0" (fun th -> REWRITE_TAC[th]) THENL
       [USE_THEN "hr0" ACCEPT_TAC;
        MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
        EXISTS_TAC `R0:E ring` THEN
        USE_THEN "hu" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "hrR" ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
      `Th0:T ring`; `l:L ring`; `piT0:T->L`; `rhoT0:(A->A)->T^2^2`;
      `\s. ring_matrix_map (u:E->T) ((rhoR:(A->A)->E^2^2) s)`]
     GALOIS_REP_EQUIV_BASE_CHANGE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN
    mlrgp_conj_then ["h1"; "h2"] (fun th ->
      REWRITE_TAC[MATCH_MP GALOIS_REP_EQUIV_INTERTWINING th]) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `cm:L^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "int")) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_map ((piT1:C->L) o (th:E->C)) ((rhoR:(A->A)->E^2^2) g) =
      ring_matrix_map (piT0:T->L) (ring_matrix_map (u:E->T) (rhoR g))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
      EXISTS_TAC `R0:E ring` THEN CONJ_TAC THENL
       [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
        EXISTS_TAC
         `galois_group (subfield_generated (qb:A ring) {},qb) I` THEN
        CONJ_TAC THENL [USE_THEN "hrR" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
        X_GEN_TAC `y:E` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
        CONV_TAC SYM_CONV THEN USE_THEN "pts" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [mlrgp_conj_then ["h1"] (fun th -> MP_TAC(MATCH_MP
        GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX (CONJ th (ASSUME
         `(g:A->A) IN group_carrier
            (galois_group (subfield_generated (qb:A ring) {},qb) I)`)))) THEN
      REWRITE_TAC[];
      mlrgp_conj_then ["h2"] (fun th -> MP_TAC(MATCH_MP
        GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX (CONJ th (ASSUME
         `(g:A->A) IN group_carrier
            (galois_group (subfield_generated (qb:A ring) {},qb) I)`)))) THEN
      REWRITE_TAC[];
      USE_THEN "int" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* an element sgc of the local Galois group over sg, and the frame P1     *)
  (* of the cover: the conjugate of P0 by cm                                 *)
  USE_THEN "sgd" (fun th -> USE_THEN "dsur" (fun ds ->
    X_CHOOSE_THEN sgcv
     (CONJUNCTS_THEN2 (LABEL_TAC "sgc") (LABEL_TAC "sgeq"))
     (MATCH_MP ds th))) THEN
  MP_TAC(ISPECL
   [`l:L ring`; gct;
    loc `\s. ring_matrix_map (piT0:T->L)
               ((rhoT0:(A->A)->T^2^2)
                  (local_galois_to_global (qb:A ring,c:Z ring) e s))`;
    loc `\s. ring_matrix_map ((piT1:C->L) o (th:E->C))
               ((rhoR:(A->A)->E^2^2)
                  (local_galois_to_global (qb:A ring,c:Z ring) e s))`;
    `cm:L^2^2`;
    mk_comb(loc `group_carrier:(Z->Z)group->(Z->Z)->bool`,gct);
    loc `{s | s IN group_carrier
                    (galois_group(padic_integer_ring p,c:Z ring)
                       (hp o padic_integer_inclusion p)) /\
              !y. y IN ring_carrier c /\ (gv:Z->real) y <= &1
                  ==> gv(ring_sub c (s y) y) < &1}`;
    `P0:L^2^2`; sgcv; `alpha:L`] ORDINARY_LINE_CONJUGATE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [X_GEN_TAC sv THEN DISCH_TAC THEN USE_THEN "cmi" MATCH_MP_TAC THEN
      USE_THEN "dgq" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET_REFL];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      X_GEN_TAC sv THEN DISCH_TAC THEN USE_THEN "P0d" MATCH_MP_TAC THEN
      USE_THEN "ddec" (fun th -> FIRST_ASSUM(fun a ->
        ACCEPT_TAC(CONJUNCT1(MATCH_MP th a))));
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [sv; `x:L^2`] THEN STRIP_TAC THEN
      USE_THEN "P0i" MATCH_MP_TAC THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      USE_THEN "diner" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "sgeq" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "P0s" ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  ABBREV_TAC `P1 = ring_matrix_mul (l:L ring) (cm:L^2^2) (P0:L^2^2)` THEN
  DISCH_THEN(mlxb_label_conjuncts ["P1m"; "P1u"; "P1d"; "P1i"; "P1s"]) THEN
  (* the bound, at the Galois group and the cover *)
  MP_TAC(ISPECL
   [gqt; `k:K ring`; `l:L ring`; `pl:L->K`;
    `ring_kernel (l:L ring,k:K ring) pl`; `R0:E ring`; `hR:L->E`;
    `Th1:C ring`; `hT1:L->C`; `th:E->C`; `piT1:C->L`;
    `rhoR:(A->A)->E^2^2`; `p:num`; cv; hv; gvv; dres; `P1:L^2^2`;
    `alpha:L`; sgcv] LENGTH_COTANGENT_LE_ADD_ORDINARY_LINE_REP) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [(* (i) the determinant of the lift along a point is cyclotomic *)
    MAP_EVERY X_GEN_TAC
     [`n:num`; `ps:E->(L->bool)#(L->bool)`; sv; `m:num`; `a:num`] THEN
    DISCH_THEN(split_point
     (CONJUNCTS_THEN2 (LABEL_TAC "sG") (LABEL_TAC "rt"))) THEN
    point_tac THEN
    USE_THEN "dcD" (MP_TAC o
      SPECL [`m:num`; mk_comb(dres,sv); `a:num`] o CONJUNCT2 o
      GEN_REWRITE_RULE I [galois_rep_det_cyclotomic]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "dgq" MATCH_MP_TAC THEN USE_THEN "sG" ACCEPT_TAC;
      MATCH_MP_TAC LOCAL_GALOIS_TO_GLOBAL_ROOT_POW THEN
      USE_THEN "sG" (ASSUME_TAC o
        MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM) THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    (* (ii) the line of the lift along a point *)
    MAP_EVERY X_GEN_TAC [`n:num`; `ps:E->(L->bool)#(L->bool)`] THEN
    DISCH_THEN(LABEL_TAC "point") THEN point_tac THEN
    with_d (fun dn jd -> MP_TAC(ISPECL
     [`qb:A ring`; dn; rwt; `p:num`; `Vp:A->bool`; `Mp:A->bool`]
     GALOIS_REP_ORDINARY_AT_MATRIX_ACTION)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC GALOIS_IMP_ALGEBRAIC_EXTENSION THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `uu:num->(L->bool)#(L->bool)` THEN
    DISCH_THEN(mlxb_label_conjuncts ["u1"; "u2"; "u3"; "u4"]) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "u1" ACCEPT_TAC;
      USE_THEN "u2" ACCEPT_TAC;
      X_GEN_TAC sv THEN DISCH_TAC THEN USE_THEN "u3" MATCH_MP_TAC THEN
      USE_THEN "ddec" (fun th -> FIRST_ASSUM(fun a ->
        ACCEPT_TAC(CONJUNCT1(MATCH_MP th a))));
      MAP_EVERY X_GEN_TAC [sv; `v:num->(L->bool)#(L->bool)`] THEN
      STRIP_TAC THEN USE_THEN "u4" MATCH_MP_TAC THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      USE_THEN "diner" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    (* (iii) a point whose lift has a flat module kills the kernel of th:   *)
    (* the lift is flat at p, so of the lower type                           *)
    MAP_EVERY X_GEN_TAC [`n:num`; `ps:E->(L->bool)#(L->bool)`] THEN
    DISCH_THEN(split_point (LABEL_TAC "flt")) THEN point_tac THEN
    USE_THEN "kill" MATCH_MP_TAC THEN
    CONJ_TAC THENL [USE_THEN "univ1" ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC ML_LIFT_TYPE_AT_P THEN EXISTS_TAC `2` THEN
    USE_THEN "tyD" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[ARITH_EQ] THEN
    with_d (fun dn jd -> MATCH_MP_TAC(ISPECL
     [`qb:A ring`; dn; jd; rwt; `p:num`; cv; hv; ev]
     GALOIS_REP_FLAT_AT_OF_PADIC_MODULE)) THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* (iv) the kernel of the lift along a point is open *)
    MAP_EVERY X_GEN_TAC [`n:num`; `ps:E->(L->bool)#(L->bool)`] THEN
    DISCH_THEN(LABEL_TAC "point") THEN point_tac THEN
    with_d (fun dn jd -> MATCH_MP_TAC(ISPECL
     [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`; dn; rwt;
      gct; krt; dres] GALOIS_REP_LOCAL_LIFT_KERNEL_OPEN)) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "adD" (ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [galois_rep_adic]);
      with_d (fun dn jd -> MATCH_MP_TAC(ISPECL
       [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`; dn; jd;
        rwt] GALOIS_REP_FINITE_LEVEL_ADIC_FINITE)) THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[krull_topology; TOPSPACE_POINTWISE_TOPOLOGY]]]);;

(* ------------------------------------------------------------------------- *)
(* THE RUNG AT p. From the lower level of the type (Smin,ins,lin,zl,0),      *)
(* flat at p, to the upper level of the type (Smin,ins,lin,zl,2), ordinary   *)
(* at p: if the lower module is free, the lower Hecke ring a complete        *)
(* intersection, and the lifts of the lower type over the dual numbers of    *)
(* the quotients of l have the traces of points of the lower Hecke ring,     *)
(* then the upper module is free, the upper Hecke ring is a complete         *)
(* intersection, and every lift of the upper type over a finite local        *)
(* l-algebra on the type B has the traces of a point of the upper Hecke      *)
(* ring. By the closing theorem of the rungs (ML_RT_RUNG of FLT/             *)
(* ml_rt_rung_common.ml): the lower lift has the upper type                  *)
(* (ML_RT_RUNG_P_LOWER), and the cotangent bound holds at every cover on the *)
(* two types of the trace algebras (ML_RT_RUNG_P_BOUND); the constant        *)
(* alpha^2 - 1 lies in l and is not 0 by the link.                           *)
(* ------------------------------------------------------------------------- *)

let ML_RT_RUNG_P = prove
 (`!(B0:X->X->L) (B1:Y->Y->L) (Fr0:(A->A)->bool) (Fr1:(A->A)->bool)
    (Mo0:X group) (Mo1:Y group) (Mp:A->bool) (P0:L^2^2) (Smin:num->bool)
    (Th0:T ring) (Th1:C ring) (Vp:A->bool) (alpha:L) (dl:C) (eT0:T->X->X)
    (eT1:C->Y->Y) (hT0:L->T) (hT1:L->C) (im:Y->X) (ins:num->bool) (jm:X->Y)
    (k:K ring) (l:L ring) (lin:num->bool) (p:num) (pT0:T->K) (pT1:C->K)
    (piT0:T->L) (piT1:C->L) (pl:L->K) (qb:A ring) (r:(A->A)->K^2^2)
    (rhoT0:(A->A)->T^2^2) (rhoT1:(A->A)->C^2^2) (sg:A->A) (zl:num->K).
        (qbar_setting qb /\ prime p /\ ~(p = 2) /\
         field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
         residual_galois_rep (subfield_generated qb {},qb) I k r /\
         galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k
           r /\
         galois_rep_odd (subfield_generated qb {},qb) I k r) /\
        (residue_map (l,k) pl /\ noetherian_ring l /\
         adically_complete l (ring_kernel (l,k) pl) /\ PID l /\ ~field l) /\
        (!t. t IN lin
             ==> prime t /\
                 !v m f. valuation_lies_over qb (v,m) t /\
                         is_frobenius_at (subfield_generated qb {},qb) I
                           (v,m) t f
                         ==> ~(ring_matrix_det k (r f) =
                               ring_mul k (zl t) (zl t))) /\
        valuation_lies_over qb (Vp,Mp) p /\
        (ml_hecke_datum qb (k,r) p (Smin,ins,lin,zl,0) (l,pl)
           (Th1,hT1,pT1) rhoT1 Fr1 (Mo1,eT1) /\
         ml_hecke_pairing k (l,pl) (Th1,hT1,pT1) (Mo1,eT1) B1 piT1) /\
        (ml_hecke_datum qb (k,r) p (Smin,ins,lin,zl,2) (l,pl)
           (Th0,hT0,pT0) rhoT0 Fr0 (Mo0,eT0) /\
         ml_hecke_point k (l,pl) (Th0,hT0,pT0) (Mo0,eT0) B0 piT0) /\
        ml_rung_link l (Th1,hT1,piT1) (Mo1,eT1) B1 (Th0,hT0,piT0)
          (Mo0,eT0) B0 im jm dl
          (ring_sub l (ring_pow l alpha 2) (ring_1 l)) /\
        (!gg. gg IN group_carrier
                     (galois_group (subfield_generated qb {},qb) I)
              ==> ring_matrix_trace l (ring_matrix_map piT0 (rhoT0 gg)) =
                  ring_matrix_trace l (ring_matrix_map piT1 (rhoT1 gg))) /\
        (ring_matrix l P0 /\ ring_unit l (ring_matrix_det l P0) /\
         (!s. s IN group_carrier
                     (decomposition_group (subfield_generated qb {},qb) I
                        (Mp INTER ring_carrier (ring_of_integers qb)))
              ==> ring_matrix_vector_mul l
                    (ring_matrix_map piT0 (rhoT0 s))
                    (lambda i. P0$i$1) IN
                  ring_vector_line l (lambda i. P0$i$1)) /\
         (!s x. s IN group_carrier
                       (inertia_group (subfield_generated qb {},qb) I
                          (ring_of_integers qb)
                          (Mp INTER ring_carrier (ring_of_integers qb))) /\
                ring_vector l x
                ==> ((lambda i. ring_sub l
                        (ring_matrix_vector_mul l
                           (ring_matrix_map piT0 (rhoT0 s)) x$i)
                        (x$i)):L^2) IN
                    ring_vector_line l (lambda i. P0$i$1)) /\
         sg IN group_carrier
                 (decomposition_group (subfield_generated qb {},qb) I
                    (Mp INTER ring_carrier (ring_of_integers qb))) /\
         alpha IN ring_carrier l /\
         (!x. ring_vector l x
              ==> ((lambda i. ring_sub l
                      (ring_matrix_vector_mul l
                         (ring_matrix_map piT0 (rhoT0 sg)) x$i)
                      (ring_mul l alpha (x$i))):L^2) IN
                  ring_vector_line l (lambda i. P0$i$1))) /\
        (?b. FINITE b /\ module_basis Th1 (Mo1,eT1) b) /\
        ml_ci_over l (Th1,hT1) /\
        ml_rt_universal qb (k,r) p (Smin,ins,lin,zl,0) (l,pl) (Th1,hT1)
          rhoT1 (:(L->bool)#(L->bool))
        ==> (?b. FINITE b /\ module_basis Th0 (Mo0,eT0) b) /\
            ml_ci_over l (Th0,hT0) /\
            ml_rt_universal qb (k,r) p (Smin,ins,lin,zl,2) (l,pl)
              (Th0,hT0) rhoT0 (:B)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["frame"; "coeff"; "lines"; "plc"; "lower"; "upper"; "link"; "traces";
    "localp"; "state1"]) THEN
  USE_THEN "state1" (fun th ->
    LABEL_TAC "free1" (CONJ (CONJUNCT1 th) (CONJUNCT1(CONJUNCT2 th))) THEN
    LABEL_TAC "univ1" (CONJUNCT2(CONJUNCT2 th))) THEN
  USE_THEN "link" (LABEL_TAC "cst" o el 6 o CONJUNCTS o
    GEN_REWRITE_RULE I [ml_rung_link]) THEN
  LABEL_TAC "cpc" (EQT_ELIM(NUM_REDUCE_CONV `2 = 0 \/ 2 = 1 \/ 2 = 2`)) THEN
  SUBGOAL_THEN
   `ring_sub l (ring_pow l alpha 2) (ring_1 l) IN ring_carrier (l:L ring)`
  (LABEL_TAC "cstin") THENL
   [MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_1] THEN
    MATCH_MP_TAC RING_POW THEN
    USE_THEN "localp" (fun th -> ACCEPT_TAC(el 5 (CONJUNCTS th)));
    ALL_TAC] THEN
  mlrgp_conj_then ["frame"; "coeff"; "lower"; "upper"]
   (fun th -> LABEL_TAC "low0" (MATCH_MP ML_RT_RUNG_P_LOWER th)) THEN
  MAP_EVERY (fun (s,ety) ->
    mlrgp_conj_then
     ["frame"; "coeff"; "plc"; "lower"; "upper"; "cst"; "traces"; "localp";
      "free1"; "univ1"]
     (fun th -> LABEL_TAC s
        (MATCH_MP (INST_TYPE [ety,`:E`] ML_RT_RUNG_P_BOUND) th)))
   ["bd1",`:T#C`; "bd2",`:T#(B#C)`] THEN
  mlrgp_conj_then
   ["frame"; "coeff"; "lines"; "lower"; "upper"; "link"; "cstin"; "traces";
    "free1"; "cpc"; "low0"; "bd1"; "bd2"]
   (fun th -> ACCEPT_TAC(MATCH_MP ML_RT_RUNG th)));;

the_interface := ml_rt_rung_atp_saved_interface;;
type_invention_error := ml_rt_rung_atp_saved_tie;;
