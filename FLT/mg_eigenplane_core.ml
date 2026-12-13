(* ========================================================================= *)
(* The eigenplane of a newform fm of level M in fK (x) T, for T the Tate     *)
(* module at a prime p of a group jg with a module structure over the        *)
(* polynomial ring hecke_alg and a family of endomorphisms that commute with *)
(* it, T being given with an injective homomorphism into the base change of  *)
(* the period lattice of Gamma0(M) whose image holds p^m times it and that   *)
(* respects the Hecke maps, and fK a field of characteristic 0 over the      *)
(* p-adic integers: the common eigenspace wl of the Hecke maps at the good   *)
(* primes. It is a submodule with a basis of size 2, stable under the        *)
(* family; the eigen-ideal of fm kills it; an element of hecke_alg that      *)
(* differs from an integer a by an element of the eigen-ideal acts on it as  *)
(* a; and when a member of the family satisfies the quadratic of a Frobenius *)
(* element at a good prime l on T and has determinant l on the plane, its    *)
(* trace there is the image in fK of the coefficient a_l of fm.              *)
(*                                                                           *)
(* The statements name the base change bc, the maps galk of the family, the  *)
(* Hecke maps hekk and the plane wl by equations among their hypotheses.     *)
(*                                                                           *)
(* No new definitions. Numeral priority: num, pinned after the needs; the    *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "FLT/mg_jzero_period_exchange.ml";;
type_invention_error := false;;
needs "FLT/mg_eigenplane_desc.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/tatemodulefree.ml";;
type_invention_error := false;;
needs "FLT/eisquotient.ml";;
type_invention_error := false;;
needs "FLT/moduletracedet.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_transport.ml";;

let mg_eigenplane_core_saved_interface = !the_interface;;
let mg_eigenplane_core_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* Type abbreviations for this file only (removed at the end): the p-adic   *)
(* integers, the elements of the base change of the period lattice and of   *)
(* the base change to a field on C of a Tate module of sequences in X.       *)

new_type_abbrev("mgt_zp",`:num->int->bool`);;
new_type_abbrev("mgt_y",
 `:((num->int->bool)#((complex->complex)->complex)->int)->bool`);;
new_type_abbrev("mgt_k",`:(C#(num->X)->num->int->bool)->bool`);;

(* ------------------------------------------------------------------------- *)
(* 1. The base change of a pointwise quotient of two endomorphisms, and of a *)
(* scalar.                                                                   *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_MAP_GROUP_DIV = prove
 (`!r s (h:A->C) (G:B group) (e:A->B->B) u v.
        ring_homomorphism(r,s) h /\ module r (G,e) /\
        module_homomorphism r ((G,e),(G,e)) u /\
        module_homomorphism r ((G,e),(G,e)) v
        ==> !w. w IN group_carrier(FST(base_change_module (r,s) h (G,e)))
                ==> base_change_map (r,s) h ((G,e),(G,e))
                     (\x. group_div G (u x) (v x)) w =
                    group_div (FST(base_change_module (r,s) h (G,e)))
                     (base_change_map (r,s) h ((G,e),(G,e)) u w)
                     (base_change_map (r,s) h ((G,e),(G,e)) v w)`,
  REPEAT GEN_TAC THEN INTRO_TAC "hh mg uh vh" THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
   MODULE_BASE_CHANGE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mb") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
   MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "un" o CONJUNCT1 o
    GEN_REWRITE_RULE I [module_homomorphism]) THEN
  SUBGOAL_THEN
   `module_homomorphism (r:A ring) ((G,e),(G,e))
     (\x:B. group_div G ((u:B->B) x) (v x)) /\
    (!x. x IN group_carrier G ==> (u:B->B) x IN group_carrier G) /\
    (!x. x IN group_carrier G ==> (v:B->B) x IN group_carrier G)`
  (DESTRUCT_TAC "dh uin vin") THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_DIV THEN ASM_REWRITE_TAC[];
      USE_THEN "uh" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism] o CONJUNCT1 o
        GEN_REWRITE_RULE I [module_homomorphism]) THEN
      USE_THEN "vh" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism] o CONJUNCT1 o
        GEN_REWRITE_RULE I [module_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY (fun (tm,l1,l2) ->
    MP_TAC(ISPECL
     [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
      `G:B group`; `e:A->B->B`; tm] BASE_CHANGE_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC l1) (LABEL_TAC l2)))
   [`u:B->B`,"bu","tu"; `v:B->B`,"bv","tv";
    `\x:B. group_div G ((u:B->B) x) (v x)`,"bd","td"] THEN
  ABBREV_TAC
   `bc = base_change_module (r:A ring,s:C ring) (h:A->C)
          (G:B group,e:A->B->B)` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `FST(bc:((C#B->A)->bool)group#(C->((C#B->A)->bool)->(C#B->A)->bool))`;
    `SND(bc:((C#B->A)->bool)group#(C->((C#B->A)->bool)->(C#B->A)->bool))`;
    `base_change_map (r:A ring,s:C ring) (h:A->C)
      ((G:B group,e:A->B->B),(G,e)) (\x. group_div G (u x) (v x))`;
    `\w. group_div
          (FST(bc:((C#B->A)->bool)group#
                  (C->((C#B->A)->bool)->(C#B->A)->bool)))
          (base_change_map (r:A ring,s:C ring) (h:A->C)
            ((G:B group,e:A->B->B),(G,e)) u w)
          (base_change_map (r,s) h ((G,e),(G,e)) v w)`]
   BASE_CHANGE_MODULE_HOMOMORPHISM_EQ) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`s:C ring`;
      `FST(bc:((C#B->A)->bool)group#(C->((C#B->A)->bool)->(C#B->A)->bool))`;
      `SND(bc:((C#B->A)->bool)group#(C->((C#B->A)->bool)->(C#B->A)->bool))`;
      `FST(bc:((C#B->A)->bool)group#(C->((C#B->A)->bool)->(C#B->A)->bool))`;
      `SND(bc:((C#B->A)->bool)group#(C->((C#B->A)->bool)->(C#B->A)->bool))`;
      `base_change_map (r:A ring,s:C ring) (h:A->C)
        ((G:B group,e:A->B->B),(G,e)) u`;
      `base_change_map (r:A ring,s:C ring) (h:A->C)
        ((G:B group,e:A->B->B),(G,e)) v`]
     MODULE_HOMOMORPHISM_GROUP_DIV) THEN
    ASM_REWRITE_TAC[PAIR];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_1] THEN
    USE_THEN "un" (MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    ASM_SIMP_TAC[]]);;

let BASE_CHANGE_MAP_GROUP_MUL = prove
 (`!r s (h:A->C) (G:B group) (e:A->B->B) u v.
        ring_homomorphism(r,s) h /\ module r (G,e) /\
        module_homomorphism r ((G,e),(G,e)) u /\
        module_homomorphism r ((G,e),(G,e)) v
        ==> !w. w IN group_carrier(FST(base_change_module (r,s) h (G,e)))
                ==> base_change_map (r,s) h ((G,e),(G,e))
                     (\x. group_mul G (u x) (v x)) w =
                    group_mul (FST(base_change_module (r,s) h (G,e)))
                     (base_change_map (r,s) h ((G,e),(G,e)) u w)
                     (base_change_map (r,s) h ((G,e),(G,e)) v w)`,
  REPEAT GEN_TAC THEN INTRO_TAC "hh mg uh vh" THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
   MODULE_BASE_CHANGE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mb") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
   MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "un" o CONJUNCT1 o
    GEN_REWRITE_RULE I [module_homomorphism]) THEN
  SUBGOAL_THEN
   `module_homomorphism (r:A ring) ((G,e),(G,e))
     (\x:B. group_mul G ((u:B->B) x) (v x)) /\
    (!x. x IN group_carrier G ==> (u:B->B) x IN group_carrier G) /\
    (!x. x IN group_carrier G ==> (v:B->B) x IN group_carrier G)`
  (DESTRUCT_TAC "dh uin vin") THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_MUL THEN ASM_REWRITE_TAC[];
      USE_THEN "uh" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism] o CONJUNCT1 o
        GEN_REWRITE_RULE I [module_homomorphism]) THEN
      USE_THEN "vh" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism] o CONJUNCT1 o
        GEN_REWRITE_RULE I [module_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY (fun (tm,l1,l2) ->
    MP_TAC(ISPECL
     [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
      `G:B group`; `e:A->B->B`; tm] BASE_CHANGE_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC l1) (LABEL_TAC l2)))
   [`u:B->B`,"bu","tu"; `v:B->B`,"bv","tv";
    `\x:B. group_mul G ((u:B->B) x) (v x)`,"bd","td"] THEN
  ABBREV_TAC
   `bc = base_change_module (r:A ring,s:C ring) (h:A->C)
          (G:B group,e:A->B->B)` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `FST(bc:((C#B->A)->bool)group#(C->((C#B->A)->bool)->(C#B->A)->bool))`;
    `SND(bc:((C#B->A)->bool)group#(C->((C#B->A)->bool)->(C#B->A)->bool))`;
    `base_change_map (r:A ring,s:C ring) (h:A->C)
      ((G:B group,e:A->B->B),(G,e)) (\x. group_mul G (u x) (v x))`;
    `\w. group_mul
          (FST(bc:((C#B->A)->bool)group#
                  (C->((C#B->A)->bool)->(C#B->A)->bool)))
          (base_change_map (r:A ring,s:C ring) (h:A->C)
            ((G:B group,e:A->B->B),(G,e)) u w)
          (base_change_map (r,s) h ((G,e),(G,e)) v w)`]
   BASE_CHANGE_MODULE_HOMOMORPHISM_EQ) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`s:C ring`;
      `FST(bc:((C#B->A)->bool)group#(C->((C#B->A)->bool)->(C#B->A)->bool))`;
      `SND(bc:((C#B->A)->bool)group#(C->((C#B->A)->bool)->(C#B->A)->bool))`;
      `FST(bc:((C#B->A)->bool)group#(C->((C#B->A)->bool)->(C#B->A)->bool))`;
      `SND(bc:((C#B->A)->bool)group#(C->((C#B->A)->bool)->(C#B->A)->bool))`;
      `base_change_map (r:A ring,s:C ring) (h:A->C)
        ((G:B group,e:A->B->B),(G,e)) u`;
      `base_change_map (r:A ring,s:C ring) (h:A->C)
        ((G:B group,e:A->B->B),(G,e)) v`]
     MODULE_HOMOMORPHISM_GROUP_MUL) THEN
    ASM_REWRITE_TAC[PAIR];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_1] THEN
    USE_THEN "un" (MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[]]);;

let BASE_CHANGE_MAP_SCALAR = prove
 (`!r s (h:A->C) (G:B group) (e:A->B->B) c.
        ring_homomorphism(r,s) h /\ module r (G,e) /\ c IN ring_carrier r
        ==> !w. w IN group_carrier(FST(base_change_module (r,s) h (G,e)))
                ==> base_change_map (r,s) h ((G,e),(G,e)) (e c) w =
                    SND(base_change_module (r,s) h (G,e)) (h c) w`,
  REPEAT GEN_TAC THEN INTRO_TAC "hh mg cin" THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
   MODULE_BASE_CHANGE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mb") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
   MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "un" o CONJUNCT2 o
    GEN_REWRITE_RULE I [module_homomorphism]) THEN
  SUBGOAL_THEN
   `module_homomorphism r ((G,e),(G,e)) ((e:A->B->B) c) /\
    (h:A->C) c IN ring_carrier s`
  (DESTRUCT_TAC "eh hc") THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_REWRITE_TAC[];
      USE_THEN "hh" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `G:B group`; `e:A->B->B`; `(e:A->B->B) c`] BASE_CHANGE_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bu") (LABEL_TAC "tu")) THEN
  ABBREV_TAC
   `bc = base_change_module (r:A ring,s:C ring) (h:A->C)
          (G:B group,e:A->B->B)` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `FST(bc:((C#B->A)->bool)group#(C->((C#B->A)->bool)->(C#B->A)->bool))`;
    `SND(bc:((C#B->A)->bool)group#(C->((C#B->A)->bool)->(C#B->A)->bool))`;
    `base_change_map (r:A ring,s:C ring) (h:A->C)
      ((G:B group,e:A->B->B),(G,e)) (e c)`;
    `SND(bc:((C#B->A)->bool)group#(C->((C#B->A)->bool)->(C#B->A)->bool))
      ((h:A->C) c)`]
   BASE_CHANGE_MODULE_HOMOMORPHISM_EQ) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`s:C ring`;
      `FST(bc:((C#B->A)->bool)group#(C->((C#B->A)->bool)->(C#B->A)->bool))`;
      `SND(bc:((C#B->A)->bool)group#(C->((C#B->A)->bool)->(C#B->A)->bool))`;
      `(h:A->C) c`] MODULE_HOMOMORPHISM_SCALAR) THEN
    ASM_REWRITE_TAC[PAIR];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_1] THEN
    REMOVE_THEN "un" (MP_TAC o SPECL [`c:A`; `x:B`]) THEN
    ASM_REWRITE_TAC[]]);;

(* A quadratic relation g(g x) / h(g x) * (c x) = 1 between endomorphisms   *)
(* and a scalar passes to the base change.                                   *)

let BASE_CHANGE_MAP_QUADRATIC = prove
 (`!r s (h:A->C) (G:B group) (e:A->B->B) g1 h1 c.
        ring_homomorphism(r,s) h /\ module r (G,e) /\
        module_homomorphism r ((G,e),(G,e)) g1 /\
        module_homomorphism r ((G,e),(G,e)) h1 /\
        c IN ring_carrier r /\
        (!x. x IN group_carrier G
             ==> group_mul G (group_div G (g1 (g1 x)) (h1 (g1 x))) (e c x) =
                 group_id G)
        ==> !w. w IN group_carrier(FST(base_change_module (r,s) h (G,e)))
                ==> group_mul (FST(base_change_module (r,s) h (G,e)))
                     (group_div (FST(base_change_module (r,s) h (G,e)))
                       (base_change_map (r,s) h ((G,e),(G,e)) g1
                         (base_change_map (r,s) h ((G,e),(G,e)) g1 w))
                       (base_change_map (r,s) h ((G,e),(G,e)) h1
                         (base_change_map (r,s) h ((G,e),(G,e)) g1 w)))
                     (SND(base_change_module (r,s) h (G,e)) (h c) w) =
                    group_id (FST(base_change_module (r,s) h (G,e)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "hh mg gh hgh cin rel" THEN
  SUBGOAL_THEN
   `module_homomorphism r ((G,e),(G,e)) ((g1:B->B) o g1) /\
    module_homomorphism r ((G,e),(G,e)) ((h1:B->B) o (g1:B->B)) /\
    module_homomorphism r ((G,e),(G,e)) ((e:A->B->B) c) /\
    (!x. x IN group_carrier G ==> (e:A->B->B) c x IN group_carrier G)`
  (DESTRUCT_TAC "ggh hg1 ech ecin") THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(G:B group,e:A->B->B)` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(G:B group,e:A->B->B)` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_REWRITE_TAC[];
      USE_THEN "mg" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r ((G,e),(G,e))
     (\x:B. group_div G (((g1:B->B) o g1) x) (((h1:B->B) o g1) x)) /\
    module_homomorphism r ((G,e),(G,e))
     (\x:B. group_mul G
             (group_div G (((g1:B->B) o g1) x) (((h1:B->B) o g1) x))
             ((e:A->B->B) c x)) /\
    module_homomorphism r ((G,e),(G,e))
     (\x:B. group_div G ((e:A->B->B) c x) (e c x))`
  (DESTRUCT_TAC "udh zh z0h") THENL
   [MATCH_MP_TAC(TAUT `p /\ r /\ (p ==> q) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_DIV THEN
      ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_DIV THEN
      ASM_REWRITE_TAC[ETA_AX];
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`; `e:A->B->B`;
        `\x:B. group_div G (((g1:B->B) o g1) x) (((h1:B->B) o g1) x)`;
        `(e:A->B->B) c`] MODULE_HOMOMORPHISM_GROUP_MUL) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`;
    `(G:B group,e:A->B->B)`; `(G:B group,e:A->B->B)`; `g1:B->B`; `g1:B->B`]
   BASE_CHANGE_MAP_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "i1") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`;
    `(G:B group,e:A->B->B)`; `(G:B group,e:A->B->B)`; `g1:B->B`; `h1:B->B`]
   BASE_CHANGE_MAP_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "i2") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `(g1:B->B) o g1`; `(h1:B->B) o (g1:B->B)`]
   BASE_CHANGE_MAP_GROUP_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "i3") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `\x:B. group_div G (((g1:B->B) o g1) x) (((h1:B->B) o g1) x)`;
    `(e:A->B->B) c`] BASE_CHANGE_MAP_GROUP_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "i4") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`; `c:A`]
   BASE_CHANGE_MAP_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "i5") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `(e:A->B->B) c`; `(e:A->B->B) c`] BASE_CHANGE_MAP_GROUP_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "i6") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`;
    `(G:B group,e:A->B->B)`;
    `\x:B. group_mul G
            (group_div G (((g1:B->B) o g1) x) (((h1:B->B) o g1) x))
            ((e:A->B->B) c x)`;
    `\x:B. group_div G ((e:A->B->B) c x) (e c x)`] BASE_CHANGE_MAP_EQ) THEN
  REWRITE_TAC[FST] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[GROUP_DIV_REFL];
    DISCH_THEN(LABEL_TAC "i7")] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `G:B group`; `e:A->B->B`; `(e:A->B->B) c`] BASE_CHANGE_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  GEN_REWRITE_TAC LAND_CONV [MODULE_HOMOMORPHISM_GEN] THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(LABEL_TAC "bec" o CONJUNCT1 o CONJUNCT1) THEN
  X_GEN_TAC `w:(C#B->A)->bool` THEN DISCH_TAC THEN
  REMOVE_THEN "i1" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  REMOVE_THEN "i2" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  REMOVE_THEN "i5" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  REMOVE_THEN "i3" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  REMOVE_THEN "i4" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  ASM_SIMP_TAC[GROUP_DIV_REFL]);;

(* On a plane wl stable under an endomorphism gm, on which hm acts by the    *)
(* scalar a, the relation gm(gm w) / hm(gm w) * (d w) = 1 with d = det gm <> *)
(* 0 gives the trace a.                                                      *)

let MODULE_TRACE_QUADRATIC_EIGENPLANE = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) wl gm hm a d.
        field r /\ module r (G,e) /\ submodule r (G,e) wl /\
        (?c. c HAS_SIZE 2 /\ module_basis r (subgroup_generated G wl,e) c) /\
        module_homomorphism r ((G,e),(G,e)) gm /\
        (!w. w IN wl ==> gm w IN wl) /\
        (!w. w IN wl ==> hm w = e a w) /\
        a IN ring_carrier r /\ d IN ring_carrier r /\ ~(d = ring_0 r) /\
        module_det r (subgroup_generated G wl,e) gm = d /\
        (!w. w IN group_carrier G
             ==> group_mul G (group_div G (gm (gm w)) (hm (gm w))) (e d w) =
                 group_id G)
        ==> module_trace r (subgroup_generated G wl,e) gm = a`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fr mg sub cx gh stab eig ain din dnz det rel" THEN
  REMOVE_THEN "cx" (X_CHOOSE_THEN `c:B->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "csz") (LABEL_TAC "cb"))) THEN
  USE_THEN "sub" (LABEL_TAC "sg" o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  USE_THEN "sg" (LABEL_TAC "car" o
    MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  USE_THEN "sg" (LABEL_TAC "wsub" o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(subgroup_generated (G:B group) wl,(e:A->B->B))`;
    `gm:B->B`; `c:B->bool`; `a:A`; `d:A`]
   MODULE_TRACE_EQ_QUADRATIC_DET_DIM_2) THEN
  REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; MODULE_SUBMODULE] THEN
  USE_THEN "csz" (STRIP_ASSUME_TAC o REWRITE_RULE[HAS_SIZE]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `(subgroup_generated (G:B group) wl,(e:A->B->B))`;
      `(G:B group,e:A->B->B)`; `wl:B->bool`; `gm:B->B`]
     MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `(G:B group,e:A->B->B)`; `(G:B group,e:A->B->B)`;
      `wl:B->bool`; `gm:B->B`] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
    ASM_REWRITE_TAC[FST; SND];
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED;
                    GROUP_DIV_SUBGROUP_GENERATED] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REMOVE_THEN "rel" (MP_TAC o SPEC `x:B`) THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* 2. Integer powers in the Tate module are componentwise, and a             *)
(* componentwise endomorphism of the group is linear over the p-adic         *)
(* integers.                                                                 *)
(* ------------------------------------------------------------------------- *)

let TATE_MODULE_ZPOW = prove
 (`!(gp:A group) p y a.
        group_zpow (tate_module gp p) y a = (\n. group_zpow gp (y n) a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_zpow] THEN COND_CASES_TAC THEN
  REWRITE_TAC[TATE_MODULE_POW; TATE_MODULE_INV]);;

let TATE_MODULE_COMPONENTWISE_HOMOMORPHISM = prove
 (`!(gp:A group) p f.
        abelian_group gp /\ prime p /\ group_homomorphism (gp,gp) f
        ==> module_homomorphism (padic_integer_ring p)
             ((tate_module gp p,tate_module_smul gp p),
              (tate_module gp p,tate_module_smul gp p))
             (\x (n:num). f (x n)) /\
            (!x. x IN group_carrier(tate_module gp p)
                 ==> (\n:num. f (x n)) IN group_carrier(tate_module gp p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`gp:A group`; `gp:A group`; `p:num`; `f:A->A`]
    TATE_MODULE_MAP_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(num->A)->num->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "tg") (CONJUNCTS_THEN2 (LABEL_TAC "ts")
     (CONJUNCTS_THEN2 (LABEL_TAC "tc") (K ALL_TAC))))) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(tate_module gp p)
        ==> (\n:num. (f:A->A) (x n)) = (t:(num->A)->num->A) x`
  (LABEL_TAC "eq") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `n:num` THEN CONV_TAC SYM_CONV THEN
    USE_THEN "tc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `t:(num->A)->num->A` THEN
    ASM_SIMP_TAC[MODULE_PADIC_TATE_MODULE] THEN
    ASM_REWRITE_TAC[module_homomorphism] THEN
    REPEAT STRIP_TAC THEN USE_THEN "ts" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
    USE_THEN "eq" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "tg" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* 2a. The eigenplane for a module (tg,sm) over the p-adic integers with an  *)
(* injective homomorphism ev into the base change of the period lattice of   *)
(* Gamma0(M) whose image holds p^m times that base change, and operators opt *)
(* that ev carries to those of the lattice: NEWFORM_EIGENPLANE_OF_PERIOD_    *)
(* EQUIV for the base change of the lattice itself, then the transport along *)
(* ev (PERIOD_ISOGENY_EIGENPLANE_TRANSPORT of                                *)
(* FLT/mg_jzero_period_exchange.ml).                                         *)
(* ------------------------------------------------------------------------- *)

let NEWFORM_EIGENPLANE_OF_PERIOD_ISOGENY = prove
 (`!M fm ps gl p (tg:Q group) sm
    (ev:Q->((num->int->bool)#((complex->complex)->complex)->int)->bool)
    (opt:((num->num)->int)->Q->Q) (fK:C ring)
    (i0:(num->int->bool)->C) (ph:complex->C) m.
     ~(M = 0) /\ normnew M 2 fm /\ FINITE ps /\
     gl = {l | prime l /\ ~(l divides M) /\ ~(l IN ps)} /\
     prime p /\ field fK /\ ring_char fK = 0 /\
     ring_homomorphism (padic_integer_ring p,fK) i0 /\
     ring_homomorphism
      (subring_generated complex_ring {qcoefficient (&1) fm l | l IN gl},fK) ph
          /\
     module (padic_integer_ring p) (tg,sm) /\
     module_homomorphism (padic_integer_ring p)
      ((tg,sm),
       base_change_module (integer_ring,padic_integer_ring p)
        (ring_of_int (padic_integer_ring p))
        (gamma0_period_lattice_group M,
         (\a x. group_zpow (gamma0_period_lattice_group M) x a))) ev /\
     (!x. x IN group_carrier tg /\
          ev x =
          group_id
           (FST(base_change_module (integer_ring,padic_integer_ring p)
                 (ring_of_int (padic_integer_ring p))
                 (gamma0_period_lattice_group M,
                  (\a x. group_zpow (gamma0_period_lattice_group M) x a))))
          ==> x = group_id tg) /\
     (!y. y IN group_carrier
               (FST(base_change_module (integer_ring,padic_integer_ring p)
                     (ring_of_int (padic_integer_ring p))
                     (gamma0_period_lattice_group M,
                      (\a x. group_zpow (gamma0_period_lattice_group M)
                                        x a))))
          ==> ?x. x IN group_carrier tg /\
                  ev x =
                  SND(base_change_module (integer_ring,padic_integer_ring p)
                       (ring_of_int (padic_integer_ring p))
                       (gamma0_period_lattice_group M,
                        (\a x. group_zpow (gamma0_period_lattice_group M)
                                          x a)))
                     (ring_of_num (padic_integer_ring p) (p EXP m)) y) /\
     (!t x. t IN ring_carrier hecke_alg /\ x IN group_carrier tg
            ==> opt t x IN group_carrier tg /\
                ev (opt t x) =
                base_change_map (integer_ring,padic_integer_ring p)
                 (ring_of_int (padic_integer_ring p))
                 ((gamma0_period_lattice_group M,
                   (\a x. group_zpow (gamma0_period_lattice_group M) x a)),
                  (gamma0_period_lattice_group M,
                   (\a x. group_zpow (gamma0_period_lattice_group M) x a)))
                 (gamma0_period_lattice_hecke_end M (gamma0_hecke_proj M t))
                 (ev x))
     ==> (?c. c HAS_SIZE 2 /\
              module_basis fK
               (subgroup_generated
                 (FST(base_change_module (padic_integer_ring p,fK) i0
                       (tg,sm)))
                 {w | w IN group_carrier
                            (FST(base_change_module
                                  (padic_integer_ring p,fK) i0 (tg,sm))) /\
                      !l. l IN gl
                          ==> base_change_map (padic_integer_ring p,fK) i0
                               ((tg,sm),(tg,sm)) (opt (hecke_gen l)) w =
                              SND(base_change_module
                                   (padic_integer_ring p,fK) i0 (tg,sm))
                                 (ph (qcoefficient (&1) fm l)) w},
                SND(base_change_module (padic_integer_ring p,fK) i0
                     (tg,sm))) c) /\
         (!t w. t IN ring_carrier hecke_alg /\
                t IN eigen_ideal complex_ring (\l. qcoefficient (&1) fm l) /\
                w IN group_carrier
                      (FST(base_change_module (padic_integer_ring p,fK) i0
                            (tg,sm))) /\
                (!l. l IN gl
                     ==> base_change_map (padic_integer_ring p,fK) i0
                          ((tg,sm),(tg,sm)) (opt (hecke_gen l)) w =
                         SND(base_change_module
                              (padic_integer_ring p,fK) i0 (tg,sm))
                            (ph (qcoefficient (&1) fm l)) w)
                ==> base_change_map (padic_integer_ring p,fK) i0
                     ((tg,sm),(tg,sm)) (opt t) w =
                    group_id
                     (FST(base_change_module (padic_integer_ring p,fK) i0
                           (tg,sm))))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "mz nn fps gl pp fk ch hi hph mt evh evi evc evo" THEN
  SUBGOAL_THEN `!l. l IN gl ==> prime l` (LABEL_TAC "glp") THENL
   [USE_THEN "gl" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  LABEL_TAC "ml" (SPEC `M:num` GAMMA0_PERIOD_LATTICE_GROUP_INTEGER_MODULE) THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier hecke_alg
        ==> module_homomorphism integer_ring
             ((gamma0_period_lattice_group M,
               (\a x. group_zpow (gamma0_period_lattice_group M) x a)),
              (gamma0_period_lattice_group M,
               (\a x. group_zpow (gamma0_period_lattice_group M) x a)))
             (gamma0_period_lattice_hecke_end M (gamma0_hecke_proj M t))`
  (LABEL_TAC "sl") THENL
   [X_GEN_TAC `t:(num->num)->int` THEN DISCH_TAC THEN
    MATCH_MP_TAC GAMMA0_PERIOD_LATTICE_HECKE_END_INTEGER_LINEAR THEN
    USE_THEN "mz" (fun th ->
      REWRITE_TAC[th; GSYM GAMMA0_HECKE_PROJ_IMAGE]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `xm = base_change_module (integer_ring,padic_integer_ring p)
          (ring_of_int (padic_integer_ring p))
          (gamma0_period_lattice_group M,
           (\a x. group_zpow (gamma0_period_lattice_group M) x a))` THEN
  POP_ASSUM(LABEL_TAC "xmd") THEN
  SUBGOAL_THEN
   `module (padic_integer_ring p) (xm:mgt_y group#(mgt_zp->mgt_y->mgt_y))`
  (LABEL_TAC "mx") THENL
   [EXPAND_TAC "xm" THEN MATCH_MP_TAC MODULE_BASE_CHANGE_MODULE THEN
    USE_THEN "ml" (fun th ->
      REWRITE_TAC[th; RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier hecke_alg
        ==> module_homomorphism (padic_integer_ring p)
             (xm:mgt_y group#(mgt_zp->mgt_y->mgt_y),xm)
             (base_change_map (integer_ring,padic_integer_ring p)
               (ring_of_int (padic_integer_ring p))
               ((gamma0_period_lattice_group M,
                 (\a x. group_zpow (gamma0_period_lattice_group M) x a)),
                (gamma0_period_lattice_group M,
                 (\a x. group_zpow (gamma0_period_lattice_group M) x a)))
               (gamma0_period_lattice_hecke_end M (gamma0_hecke_proj M t)))`
  (LABEL_TAC "oxh") THENL
   [X_GEN_TAC `t:(num->num)->int` THEN DISCH_TAC THEN EXPAND_TAC "xm" THEN
    MP_TAC(ISPECL
     [`integer_ring`; `padic_integer_ring p`;
      `ring_of_int (padic_integer_ring p)`;
      `gamma0_period_lattice_group M`;
      `\a (x:(complex->complex)->complex).
          group_zpow (gamma0_period_lattice_group M) x a`;
      `gamma0_period_lattice_group M`;
      `\a (x:(complex->complex)->complex).
          group_zpow (gamma0_period_lattice_group M) x a`;
      `gamma0_period_lattice_hecke_end M (gamma0_hecke_proj M t)`]
     BASE_CHANGE_MAP) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
      USE_THEN "ml" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "sl" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `fm:complex->complex`; `ps:num->bool`; `gl:num->bool`; `p:num`;
    `FST(xm:mgt_y group#(mgt_zp->mgt_y->mgt_y))`;
    `SND(xm:mgt_y group#(mgt_zp->mgt_y->mgt_y))`; `\y:mgt_y. y`;
    `\t. base_change_map (integer_ring,padic_integer_ring p)
          (ring_of_int (padic_integer_ring p))
          ((gamma0_period_lattice_group M,
            (\a x. group_zpow (gamma0_period_lattice_group M) x a)),
           (gamma0_period_lattice_group M,
            (\a x. group_zpow (gamma0_period_lattice_group M) x a)))
          (gamma0_period_lattice_hecke_end M (gamma0_hecke_proj M t))`;
    `fK:C ring`; `i0:mgt_zp->C`; `ph:complex->C`]
   NEWFORM_EIGENPLANE_OF_PERIOD_EQUIV) THEN
  USE_THEN "xmd" (fun th ->
    REWRITE_TAC[PAIR; th; MODULE_ISOMORPHISM_ID]) THEN
  ANTS_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["mz"; "nn"; "fps"; "fk"; "ch"; "hi"; "hph"; "mx"] THEN
    USE_THEN "gl" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MAP_EVERY X_GEN_TAC [`t:(num->num)->int`; `y:mgt_y`] THEN STRIP_TAC THEN
    USE_THEN "oxh" (MP_TAC o SPEC `t:(num->num)->int`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lb") (LABEL_TAC "lk"))] THEN
  MP_TAC(ISPECL
   [`fm:complex->complex`; `gl:num->bool`; `p:num`; `tg:Q group`;
    `sm:mgt_zp->Q->Q`; `xm:mgt_y group#(mgt_zp->mgt_y->mgt_y)`;
    `ev:Q->mgt_y`; `opt:((num->num)->int)->Q->Q`;
    `\t. base_change_map (integer_ring,padic_integer_ring p)
          (ring_of_int (padic_integer_ring p))
          ((gamma0_period_lattice_group M,
            (\a x. group_zpow (gamma0_period_lattice_group M) x a)),
           (gamma0_period_lattice_group M,
            (\a x. group_zpow (gamma0_period_lattice_group M) x a)))
          (gamma0_period_lattice_hecke_end M (gamma0_hecke_proj M t))`;
    `fK:C ring`; `i0:mgt_zp->C`; `ph:complex->C`; `m:num`]
   PERIOD_ISOGENY_EIGENPLANE_TRANSPORT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
   ["pp"; "glp"; "fk"; "ch"; "hi"; "hph"; "mt"; "mx"; "evh"; "evi"; "evc";
    "oxh"; "evo"; "lb"; "lk"]);;

(* ------------------------------------------------------------------------- *)
(* 3. The eigenplane for a group jg with a module structure hm over the      *)
(* polynomial ring hecke_alg, a family act sg (sg in gs) of endomorphisms    *)
(* commuting with it, and an injective homomorphism ev of its Tate module    *)
(* into the base change of the period lattice of Gamma0(M) whose image holds *)
(* p^m times that base change and that carries the Hecke maps to those of    *)
(* the lattice. bc, galk, hekk, wl are named by equations.                   *)
(* ------------------------------------------------------------------------- *)

(* The linear algebra behind the eigenplane statement, for a group with      *)
(* operators and a commuting family of endomorphisms whose Tate module is    *)
(* given with its map into the period lattice.                               *)
let EIGENPLANE_TATE_MODULE_ABSTRACT = prove
 (`!M fm ps gl p (jg:X group) (hm:((num->num)->int)->X->X) (gs:S->bool)
    (act:S->X->X) (fK:C ring) (i0:mgt_zp->C)
    (ph:complex->C) bc galk hekk wl.
     ~(M = 0) /\ normnew M 2 fm /\ FINITE ps /\
     gl = {l | prime l /\ ~(l divides M) /\ ~(l IN ps)} /\
     prime p /\ abelian_group jg /\ module hecke_alg (jg,hm) /\
     (!sg. sg IN gs ==> group_homomorphism (jg,jg) (act sg)) /\
     (!sg t x. sg IN gs /\ t IN ring_carrier hecke_alg /\
               x IN group_carrier jg
               ==> act sg (hm t x) = hm t (act sg x)) /\
     field fK /\ ring_char fK = 0 /\
     ring_homomorphism (padic_integer_ring p,fK) i0 /\
     ring_homomorphism
      (subring_generated complex_ring {qcoefficient (&1) fm l | l IN gl},fK) ph
          /\
     (?(ev:(num->X)->mgt_y) m.
        module_homomorphism (padic_integer_ring p)
         ((tate_module jg p,tate_module_smul jg p),
          base_change_module (integer_ring,padic_integer_ring p)
           (ring_of_int (padic_integer_ring p))
           (gamma0_period_lattice_group M,
            (\a x. group_zpow (gamma0_period_lattice_group M) x a))) ev /\
        (!x. x IN group_carrier(tate_module jg p) /\
             ev x =
             group_id
              (FST(base_change_module (integer_ring,padic_integer_ring p)
                    (ring_of_int (padic_integer_ring p))
                    (gamma0_period_lattice_group M,
                     (\a x. group_zpow (gamma0_period_lattice_group M)
                                       x a))))
             ==> x = group_id(tate_module jg p)) /\
        (!y. y IN group_carrier
                   (FST(base_change_module
                         (integer_ring,padic_integer_ring p)
                         (ring_of_int (padic_integer_ring p))
                         (gamma0_period_lattice_group M,
                          (\a x. group_zpow
                                  (gamma0_period_lattice_group M) x a))))
             ==> ?x. x IN group_carrier(tate_module jg p) /\
                     ev x =
                     SND(base_change_module
                          (integer_ring,padic_integer_ring p)
                          (ring_of_int (padic_integer_ring p))
                          (gamma0_period_lattice_group M,
                           (\a x. group_zpow
                                   (gamma0_period_lattice_group M) x a)))
                        (ring_of_num (padic_integer_ring p) (p EXP m))
                        y) /\
        (!t x. t IN ring_carrier hecke_alg /\
               x IN group_carrier(tate_module jg p)
               ==> ev (\n. hm t (x n)) =
                   base_change_map (integer_ring,padic_integer_ring p)
                    (ring_of_int (padic_integer_ring p))
                    ((gamma0_period_lattice_group M,
                      (\a x. group_zpow (gamma0_period_lattice_group M) x a)),
                     (gamma0_period_lattice_group M,
                      (\a x. group_zpow (gamma0_period_lattice_group M) x a)))
                    (gamma0_period_lattice_hecke_end M
                      (gamma0_hecke_proj M t))
                    (ev x))) /\
     bc = base_change_module (padic_integer_ring p,fK) i0
           (tate_module jg p,tate_module_smul jg p) /\
     galk = (\sg. base_change_map (padic_integer_ring p,fK) i0
                   ((tate_module jg p,tate_module_smul jg p),
                    (tate_module jg p,tate_module_smul jg p))
                   (\x (n:num). act sg (x n))) /\
     hekk = (\t. base_change_map (padic_integer_ring p,fK) i0
                  ((tate_module jg p,tate_module_smul jg p),
                   (tate_module jg p,tate_module_smul jg p))
                  (\x (n:num). hm t (x n))) /\
     wl = {w | w IN group_carrier(FST bc) /\
               !l. l IN gl
                   ==> hekk (hecke_gen l) w =
                       SND bc (ph (qcoefficient (&1) fm l)) w}
     ==> module fK bc /\
         (!sg. sg IN gs ==> module_homomorphism fK (bc,bc) (galk sg)) /\
         (!t. t IN ring_carrier hecke_alg
              ==> module_homomorphism fK (bc,bc) (hekk t)) /\
         (!sg t w. sg IN gs /\ t IN ring_carrier hecke_alg /\
                   w IN group_carrier(FST bc)
                   ==> hekk t (galk sg w) = galk sg (hekk t w)) /\
         submodule fK bc wl /\
         (?c. c HAS_SIZE 2 /\
              module_basis fK (subgroup_generated (FST bc) wl,SND bc) c) /\
         (!sg w. sg IN gs /\ w IN wl ==> galk sg w IN wl) /\
         (!t w. t IN ring_carrier hecke_alg /\
                t IN eigen_ideal complex_ring (\l. qcoefficient (&1) fm l) /\
                w IN wl
                ==> hekk t w = group_id(FST bc)) /\
         (!t (a:int) w.
                t IN ring_carrier hecke_alg /\
                ring_sub hecke_alg t (ring_of_int hecke_alg a) IN
                eigen_ideal complex_ring (\l. qcoefficient (&1) fm l) /\
                w IN wl
                ==> hekk t w = SND bc (ring_of_int fK a) w) /\
         (!sg l. sg IN gs /\ l IN gl /\
                 (!x. x IN group_carrier(tate_module jg p)
                      ==> group_mul (tate_module jg p)
                           (group_mul (tate_module jg p)
                             (\n. act sg (act sg (x n)))
                             (group_inv (tate_module jg p)
                               (\n. hm (hecke_gen l) (act sg (x n)))))
                           (group_pow (tate_module jg p) x l) =
                          group_id (tate_module jg p)) /\
                 module_det fK (subgroup_generated (FST bc) wl,SND bc)
                  (galk sg) = ring_of_num fK l
                 ==> module_trace fK (subgroup_generated (FST bc) wl,SND bc)
                      (galk sg) = ph (qcoefficient (&1) fm l))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC
   "mz nn fps gl pp ab mh ah com fk ch hi hph evx bceq geq heq weq" THEN
  MAP_EVERY (fun l -> REMOVE_THEN l SUBST1_TAC)
   ["weq"; "heq"; "geq"; "bceq"] THEN
  REWRITE_TAC[] THEN
  ABBREV_TAC `tg = tate_module (jg:X group) p` THEN
  ABBREV_TAC `sm = tate_module_smul (jg:X group) p` THEN
  SUBGOAL_THEN
   `module (padic_integer_ring p)
     (tg:(num->X)group,sm:mgt_zp->(num->X)->num->X)`
  (LABEL_TAC "mt") THENL
   [MAP_EVERY EXPAND_TAC ["tg"; "sm"] THEN
    MATCH_MP_TAC MODULE_PADIC_TATE_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier hecke_alg
        ==> module_homomorphism (padic_integer_ring p)
             ((tg,sm),(tg,sm))
             (\(x:num->X) (n:num). (hm:((num->num)->int)->X->X) t (x n)) /\
            (!x. x IN group_carrier tg
                 ==> (\n:num. hm t ((x:num->X) n)) IN group_carrier tg)`
  (LABEL_TAC "oph") THENL
   [X_GEN_TAC `t:(num->num)->int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`jg:X group`; `p:num`; `(hm:((num->num)->int)->X->X) t`]
      TATE_MODULE_COMPONENTWISE_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`hecke_alg`; `jg:X group`; `hm:((num->num)->int)->X->X`;
      `t:(num->num)->int`] MODULE_HOMOMORPHISM_SCALAR) THEN
    ASM_REWRITE_TAC[module_homomorphism] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg. sg IN gs
         ==> module_homomorphism (padic_integer_ring p)
              ((tg,sm),(tg,sm))
              (\(x:num->X) (n:num). (act:S->X->X) sg (x n)) /\
             (!x. x IN group_carrier tg
                  ==> (\n:num. act sg ((x:num->X) n)) IN group_carrier tg)`
  (LABEL_TAC "gah") THENL
   [X_GEN_TAC `sg:S` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`jg:X group`; `p:num`; `(act:S->X->X) sg`]
      TATE_MODULE_COMPONENTWISE_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg t x. sg IN gs /\ t IN ring_carrier hecke_alg /\
             x IN group_carrier tg
             ==> (\n:num. (hm:((num->num)->int)->X->X) t
                           ((act:S->X->X) sg ((x:num->X) n))) =
                 (\n. act sg (hm t (x n)))`
  (LABEL_TAC "gcom") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `n:num` THEN CONV_TAC SYM_CONV THEN
    USE_THEN "com" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(x:num->X) IN group_carrier tg` THEN EXPAND_TAC "tg" THEN
    USE_THEN "ab" (fun th -> REWRITE_TAC[MATCH_MP IN_TATE_MODULE th]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "evx" (X_CHOOSE_THEN `ev:(num->X)->mgt_y`
   (X_CHOOSE_THEN `m:num` (DESTRUCT_TAC "evh evi evc evo"))) THEN
  MP_TAC(ISPECL
   [`M:num`; `fm:complex->complex`; `ps:num->bool`; `gl:num->bool`; `p:num`;
    `tg:(num->X)group`; `sm:mgt_zp->(num->X)->num->X`; `ev:(num->X)->mgt_y`;
    `\(t:(num->num)->int) (x:num->X) (n:num).
        (hm:((num->num)->int)->X->X) t (x n)`;
    `fK:C ring`; `i0:mgt_zp->C`; `ph:complex->C`; `m:num`]
   NEWFORM_EIGENPLANE_OF_PERIOD_ISOGENY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REPEAT STRIP_TAC THENL
     [USE_THEN "oph" (MP_TAC o SPEC `t:(num->num)->int`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "evo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY (fun l -> REMOVE_THEN l (K ALL_TAC))
   ["evh"; "evi"; "evc"; "evo"] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pb") (LABEL_TAC "kill")) THEN
  ABBREV_TAC
   `bc = base_change_module (padic_integer_ring p,fK) (i0:mgt_zp->C)
          (tg:(num->X)group,sm:mgt_zp->(num->X)->num->X)` THEN
  ABBREV_TAC
   `bmk = base_change_map (padic_integer_ring p,fK) (i0:mgt_zp->C)
           ((tg:(num->X)group,sm:mgt_zp->(num->X)->num->X),(tg,sm))` THEN
  SUBGOAL_THEN
   `module fK (bc:mgt_k group#(C->mgt_k->mgt_k)) /\
    (!sg. sg IN gs
          ==> module_homomorphism fK (bc,bc)
               ((bmk:((num->X)->num->X)->mgt_k->mgt_k)
                (\x n. (act:S->X->X) sg (x n)))) /\
    (!t. t IN ring_carrier hecke_alg
         ==> module_homomorphism fK (bc,bc)
              ((bmk:((num->X)->num->X)->mgt_k->mgt_k)
               (\x n. (hm:((num->num)->int)->X->X) t (x n))))`
  (DESTRUCT_TAC "mb bkg bkh") THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`padic_integer_ring p`; `fK:C ring`; `i0:mgt_zp->C`;
        `(tg:(num->X)group,sm:mgt_zp->(num->X)->num->X)`]
       MODULE_BASE_CHANGE_MODULE) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `sg:S` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`padic_integer_ring p`; `fK:C ring`; `i0:mgt_zp->C`;
        `tg:(num->X)group`; `sm:mgt_zp->(num->X)->num->X`;
        `tg:(num->X)group`; `sm:mgt_zp->(num->X)->num->X`;
        `\(x:num->X) (n:num). (act:S->X->X) sg (x n)`] BASE_CHANGE_MAP) THEN
      ASM_SIMP_TAC[] THEN SIMP_TAC[];
      X_GEN_TAC `t:(num->num)->int` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`padic_integer_ring p`; `fK:C ring`; `i0:mgt_zp->C`;
        `tg:(num->X)group`; `sm:mgt_zp->(num->X)->num->X`;
        `tg:(num->X)group`; `sm:mgt_zp->(num->X)->num->X`;
        `\(x:num->X) (n:num). (hm:((num->num)->int)->X->X) t (x n)`]
       BASE_CHANGE_MAP) THEN
      ASM_SIMP_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg t w. sg IN gs /\ t IN ring_carrier hecke_alg /\
             w IN group_carrier(FST(bc:mgt_k group#(C->mgt_k->mgt_k)))
             ==> (bmk:((num->X)->num->X)->mgt_k->mgt_k)
                  (\x n. (hm:((num->num)->int)->X->X) t (x n))
                  (bmk (\x n. (act:S->X->X) sg (x n)) w) =
                 bmk (\x n. act sg (x n)) (bmk (\x n. hm t (x n)) w)`
  (LABEL_TAC "kcom") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `module_homomorphism (padic_integer_ring p) ((tg,sm),(tg,sm))
       (\(x:num->X) (n:num). (act:S->X->X) sg (x n)) /\
      module_homomorphism (padic_integer_ring p) ((tg,sm),(tg,sm))
       (\(x:num->X) (n:num). (hm:((num->num)->int)->X->X) t (x n))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `fK:C ring`; `i0:mgt_zp->C`;
      `(tg:(num->X)group,sm:mgt_zp->(num->X)->num->X)`;
      `(tg:(num->X)group,sm:mgt_zp->(num->X)->num->X)`;
      `(tg:(num->X)group,sm:mgt_zp->(num->X)->num->X)`;
      `\(x:num->X) (n:num). (act:S->X->X) sg (x n)`;
      `\(x:num->X) (n:num). (hm:((num->num)->int)->X->X) t (x n)`]
     BASE_CHANGE_MAP_COMPOSE) THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `fK:C ring`; `i0:mgt_zp->C`;
      `(tg:(num->X)group,sm:mgt_zp->(num->X)->num->X)`;
      `(tg:(num->X)group,sm:mgt_zp->(num->X)->num->X)`;
      `(tg:(num->X)group,sm:mgt_zp->(num->X)->num->X)`;
      `\(x:num->X) (n:num). (hm:((num->num)->int)->X->X) t (x n)`;
      `\(x:num->X) (n:num). (act:S->X->X) sg (x n)`]
     BASE_CHANGE_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `fK:C ring`; `i0:mgt_zp->C`;
      `(tg:(num->X)group,sm:mgt_zp->(num->X)->num->X)`;
      `(tg:(num->X)group,sm:mgt_zp->(num->X)->num->X)`;
      `(\(x:num->X) (n:num). (hm:((num->num)->int)->X->X) t (x n)) o
       (\(x:num->X) (n:num). (act:S->X->X) sg (x n))`;
      `(\(x:num->X) (n:num). (act:S->X->X) sg (x n)) o
       (\(x:num->X) (n:num). (hm:((num->num)->int)->X->X) t (x n))`]
     BASE_CHANGE_MAP_EQ) THEN
    REWRITE_TAC[FST] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `(tg:(num->X)group,sm:mgt_zp->(num->X)->num->X)` THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `(tg:(num->X)group,sm:mgt_zp->(num->X)->num->X)` THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
        USE_THEN "gcom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. l IN gl
        ==> hecke_gen l IN ring_carrier hecke_alg /\
            (ph:complex->C) (qcoefficient (&1) fm l) IN ring_carrier fK /\
            ~(l = 0)`
  (LABEL_TAC "glf") THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(l:num) IN gl` THEN USE_THEN "gl" SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM; hecke_alg; hecke_gen; POLY_VAR] THEN
      SIMP_TAC[];
      USE_THEN "hph" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET_UNIV; IN_ELIM_THM] THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `(l:num) IN gl` THEN USE_THEN "gl" SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[PRIME_0]];
    ALL_TAC] THEN
  REMOVE_THEN "gl" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `(!sg w. sg IN gs /\
            w IN group_carrier(FST(bc:mgt_k group#(C->mgt_k->mgt_k)))
            ==> (bmk:((num->X)->num->X)->mgt_k->mgt_k)
                 (\x n. (act:S->X->X) sg (x n)) w IN
                group_carrier(FST bc)) /\
    (!t w. t IN ring_carrier hecke_alg /\
           w IN group_carrier(FST(bc:mgt_k group#(C->mgt_k->mgt_k)))
           ==> (bmk:((num->X)->num->X)->mgt_k->mgt_k)
                (\x n. (hm:((num->num)->int)->X->X) t (x n)) w IN
               group_carrier(FST bc)) /\
    (!c w. c IN ring_carrier fK /\
           w IN group_carrier(FST(bc:mgt_k group#(C->mgt_k->mgt_k)))
           ==> SND bc c w IN group_carrier(FST bc)) /\
    (!sg c w. sg IN gs /\ c IN ring_carrier fK /\
              w IN group_carrier(FST(bc:mgt_k group#(C->mgt_k->mgt_k)))
              ==> (bmk:((num->X)->num->X)->mgt_k->mgt_k)
                   (\x n. (act:S->X->X) sg (x n)) (SND bc c w) =
                  SND bc c (bmk (\x n. act sg (x n)) w))`
  (DESTRUCT_TAC "gin kin sin glin") THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`sg:S`; `w:mgt_k`] THEN STRIP_TAC THEN
      USE_THEN "bkg" (MP_TAC o SPEC `sg:S`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`t:(num->num)->int`; `w:mgt_k`] THEN STRIP_TAC THEN
      USE_THEN "bkh" (MP_TAC o SPEC `t:(num->num)->int`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`fK:C ring`; `FST(bc:mgt_k group#(C->mgt_k->mgt_k))`;
        `SND(bc:mgt_k group#(C->mgt_k->mgt_k))`] MODULE_SMUL) THEN
      ASM_REWRITE_TAC[PAIR];
      MAP_EVERY X_GEN_TAC [`sg:S`; `c:C`; `w:mgt_k`] THEN STRIP_TAC THEN
      USE_THEN "bkg" (MP_TAC o SPEC `sg:S`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`fK:C ring`; `FST(bc:mgt_k group#(C->mgt_k->mgt_k))`;
    `SND(bc:mgt_k group#(C->mgt_k->mgt_k))`; `gl:num->bool`;
    `\l. (bmk:((num->X)->num->X)->mgt_k->mgt_k)
           (\x n. (hm:((num->num)->int)->X->X) (hecke_gen l) (x n))`;
    `\l:num. (ph:complex->C) (qcoefficient (&1) fm l)`]
   SUBMODULE_COMMON_EIGENSPACE) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    USE_THEN "glf" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "sub")] THEN
  USE_THEN "sub" (fun th -> SUBGOAL_THEN
   (vsubst [rand(concl th),`wv:mgt_k->bool`]
     `!sg w. sg IN gs /\ w IN (wv:mgt_k->bool)
             ==> (bmk:((num->X)->num->X)->mgt_k->mgt_k)
                  (\x n. (act:S->X->X) sg (x n)) w IN wv`)
   (LABEL_TAC "stab")) THENL
   [MAP_EVERY X_GEN_TAC [`sg:S`; `w:mgt_k`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "win") (LABEL_TAC "weig"))) THEN
    CONJ_TAC THENL
     [USE_THEN "gin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    USE_THEN "glf" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    USE_THEN "kcom" (MP_TAC o SPECL [`sg:S`; `hecke_gen l`; `w:mgt_k`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "weig" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "glin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:(num->num)->int`; `w:mgt_k`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "kill" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:(num->num)->int`; `a:int`; `w:mgt_k`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tin") (CONJUNCTS_THEN2
   (LABEL_TAC "tei") (CONJUNCTS_THEN2 (LABEL_TAC "win")
     (LABEL_TAC "weig")))) THEN
  USE_THEN "kill" (MP_TAC o SPECL
   [`ring_sub hecke_alg t (ring_of_int hecke_alg a)`; `w:mgt_k`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_OF_INT]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "k0") THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier tg
        ==> (\n:num. (hm:((num->num)->int)->X->X)
                      (ring_sub hecke_alg t (ring_of_int hecke_alg a))
                      ((x:num->X) n)) =
            group_div tg (\n. hm t (x n))
             ((sm:mgt_zp->(num->X)->num->X)
              (ring_of_int (padic_integer_ring p) a) x)`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `x:num->X` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!n. (x:num->X) n IN group_carrier jg`
    (LABEL_TAC "xn") THENL
     [UNDISCH_TAC `(x:num->X) IN group_carrier tg` THEN EXPAND_TAC "tg" THEN
      USE_THEN "ab" (fun th -> REWRITE_TAC[MATCH_MP IN_TATE_MODULE th]) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "mt" (fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_OF_INT_SMUL th]) THEN
    EXPAND_TAC "tg" THEN
    REWRITE_TAC[TATE_MODULE_ZPOW; group_div; TATE_MODULE_MUL_ID;
                TATE_MODULE_INV; FUN_EQ_THM] THEN
    X_GEN_TAC `n:num` THEN
    USE_THEN "mh" (fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL th;
                   MATCH_MP MODULE_OF_INT_SMUL th; RING_OF_INT; group_div]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism (padic_integer_ring p) ((tg,sm),(tg,sm))
     (\(x:num->X) (n:num). (hm:((num->num)->int)->X->X) t (x n)) /\
    module_homomorphism (padic_integer_ring p) ((tg,sm),(tg,sm))
     (\(x:num->X) (n:num). (hm:((num->num)->int)->X->X)
        (ring_sub hecke_alg t (ring_of_int hecke_alg a)) (x n)) /\
    module_homomorphism (padic_integer_ring p) ((tg,sm),(tg,sm))
     ((sm:mgt_zp->(num->X)->num->X) (ring_of_int (padic_integer_ring p) a))`
  (DESTRUCT_TAC "h1 h2 h3") THENL
   [ASM_SIMP_TAC[RING_SUB; RING_OF_INT] THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `tg:(num->X)group`;
      `sm:mgt_zp->(num->X)->num->X`;
      `ring_of_int (padic_integer_ring p) a`] MODULE_HOMOMORPHISM_SCALAR) THEN
    ASM_REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `fK:C ring`; `i0:mgt_zp->C`; `tg:(num->X)group`;
    `sm:mgt_zp->(num->X)->num->X`;
    `\(x:num->X) (n:num). (hm:((num->num)->int)->X->X) t (x n)`;
    `(sm:mgt_zp->(num->X)->num->X) (ring_of_int (padic_integer_ring p) a)`]
   BASE_CHANGE_MAP_GROUP_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `w:mgt_k`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "e1") THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `fK:C ring`; `i0:mgt_zp->C`; `tg:(num->X)group`;
    `sm:mgt_zp->(num->X)->num->X`; `ring_of_int (padic_integer_ring p) a`]
   BASE_CHANGE_MAP_SCALAR) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN(MP_TAC o SPEC `w:mgt_k`) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "hi" (fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
  DISCH_THEN(LABEL_TAC "e2") THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `fK:C ring`; `i0:mgt_zp->C`;
    `(tg:(num->X)group,sm:mgt_zp->(num->X)->num->X)`;
    `(tg:(num->X)group,sm:mgt_zp->(num->X)->num->X)`;
    `\(x:num->X) (n:num). (hm:((num->num)->int)->X->X)
        (ring_sub hecke_alg t (ring_of_int hecke_alg a)) (x n)`;
    `\(x:num->X). group_div tg
        (\n:num. (hm:((num->num)->int)->X->X) t (x n))
        ((sm:mgt_zp->(num->X)->num->X)
         (ring_of_int (padic_integer_ring p) a) x)`]
   BASE_CHANGE_MAP_EQ) THEN
  REWRITE_TAC[FST] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `tg:(num->X)group`;
      `sm:mgt_zp->(num->X)->num->X`; `tg:(num->X)group`;
      `sm:mgt_zp->(num->X)->num->X`;
      `\(x:num->X) (n:num). (hm:((num->num)->int)->X->X) t (x n)`;
      `(sm:mgt_zp->(num->X)->num->X)
       (ring_of_int (padic_integer_ring p) a)`]
     MODULE_HOMOMORPHISM_GROUP_DIV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `w:mgt_k`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC GROUP_DIV_EQ_ID THEN
  ASM_SIMP_TAC[RING_OF_INT];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`sg:S`; `l:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sgin") (CONJUNCTS_THEN2
   (LABEL_TAC "lin") (CONJUNCTS_THEN2 (LABEL_TAC "fq")
     (LABEL_TAC "det")))) THEN
  USE_THEN "glf" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xl") (CONJUNCTS_THEN2
   (LABEL_TAC "al") (LABEL_TAC "lnz"))) THEN
  USE_THEN "sub" (fun th -> MP_TAC(ISPECL
   [`fK:C ring`; `FST(bc:mgt_k group#(C->mgt_k->mgt_k))`;
    `SND(bc:mgt_k group#(C->mgt_k->mgt_k))`; rand(concl th);
    `(bmk:((num->X)->num->X)->mgt_k->mgt_k)
     (\x n. (act:S->X->X) sg (x n))`;
    `(bmk:((num->X)->num->X)->mgt_k->mgt_k)
     (\x n. (hm:((num->num)->int)->X->X) (hecke_gen l) (x n))`;
    `(ph:complex->C) (qcoefficient (&1) fm l)`; `ring_of_num (fK:C ring) l`]
   MODULE_TRACE_QUADRATIC_EIGENPLANE)) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  REMOVE_THEN "kcom" (K ALL_TAC) THEN REMOVE_THEN "gcom" (K ALL_TAC) THEN
  ASM_SIMP_TAC[RING_OF_NUM] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `w:mgt_k` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "ch" (fun th ->
      ASM_REWRITE_TAC[REWRITE_RULE[RING_CHAR_EQ_0] th]);
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `fK:C ring`; `i0:mgt_zp->C`;
      `tg:(num->X)group`; `sm:mgt_zp->(num->X)->num->X`;
      `\(x:num->X) (n:num). (act:S->X->X) sg (x n)`;
      `\(x:num->X) (n:num).
          (hm:((num->num)->int)->X->X) (hecke_gen l) (x n)`;
      `ring_of_num (padic_integer_ring p) l`] BASE_CHANGE_MAP_QUADRATIC) THEN
    ASM_SIMP_TAC[RING_OF_NUM] THEN
    USE_THEN "hi" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `x:num->X` THEN DISCH_TAC THEN
    USE_THEN "mt" (fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_OF_NUM_SMUL th]) THEN
    REWRITE_TAC[group_div] THEN USE_THEN "fq" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The type abbreviations of this file are removed; the interface and the    *)
(* type invention flag are restored.                                         *)
(* ------------------------------------------------------------------------- *)

do_list remove_type_abbrev ["mgt_zp"; "mgt_y"; "mgt_k"];;
the_interface := mg_eigenplane_core_saved_interface;;
type_invention_error := mg_eigenplane_core_saved_tie;;
