(* ========================================================================= *)
(* The conjugates of a system of coordinates under a group of automorphisms. *)
(*                                                                           *)
(* A group gg of ring automorphisms of a field k (unit I, product o,         *)
(* inverse the function inverse) that keep a subring v and a set m inside v, *)
(* with a normal subgroup ig, acts on a set ker (act; the laws of an action  *)
(* are asked on ker only) that is closed under an operation mul which the    *)
(* action respects. Given coordinates xf y (y in a finite set u) on ker with *)
(* values in m that separate the points of ker, commute with ig, and have    *)
(* power series Lf y over the subring v INTER fixed_field k ig for the       *)
(* operation mul (expansions in the sense of powser_expansion at the pair of *)
(* tuples of coordinates of two points), and given that the conjugates       *)
(*                                                                           *)
(*   \P. tu (xf y (act (inverse tu) P))        (tu in gg, y in u)            *)
(*                                                                           *)
(* are finitely many functions on ker, FRAME_CONJUGATES gives a finite set s *)
(* of numbers, coordinates x i and series La i (i in s) such that: the       *)
(* x i have values in m and separate ker; x i (act sg P) = sg (x i P) for sg *)
(* in ig; every sg in gg permutes the coordinates (for i in s there is j in  *)
(* s with x j (act sg P) = sg (x i P)); and x i (mul P Q) has the expansion  *)
(* La i, a series over the same subring, at the tuples of the x of P and Q.  *)
(*                                                                           *)
(* How the proof goes. The set of conjugates is finite, so it is the image   *)
(* of a finite set s of numbers under a map x (FINITE_INDEX_NUMBERS). The    *)
(* conjugate at tu = I is xf y on ker, which gives the separation. For sg in *)
(* ig the element inverse tu o sg o tu lies in ig (normality), which gives   *)
(* the equivariance of the conjugate at tu; for sg in gg the conjugate at    *)
(* sg o tu is the one that sg sends the conjugate at tu to. For the series:  *)
(* the expansion of xf y at the points act (inverse tu) P, act (inverse tu)  *)
(* Q is mapped by tu (POWSER_EXPANSION_HOMOMORPHIC_IMAGE; tu keeps the       *)
(* subring v INTER fixed_field k ig because ig is normal:                    *)
(* FIXED_FIELD_NORMALIZED), and the entries tu (xf y' (act (inverse tu) P))  *)
(* of the mapped tuple are coordinates x j again, so the variables are       *)
(* renamed (POWSER_EXPANSION_SUBST_VARS: a map of variables that need not be *)
(* injective; two y may give the same coordinate).                           *)
(*                                                                           *)
(* General lemmas: POWSER_RING_HOMOMORPHIC_IMAGE; FIXED_FIELD_NORMALIZED;    *)
(* POWSER_EXPANSION_SUBST_VARS, POWSER_SUBST_VARS_SUBRING_GENERATED.         *)
(*                                                                           *)
(* The file needs Library/galois.ml and FLT/mg_powser_expansion.ml.          *)
(* ========================================================================= *)

let mg_frame_conjugates_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/galois.ml";;
type_invention_error := false;;
needs "FLT/mg_powser_expansion.ml";;
let mg_frame_conjugates_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The image of a power series under a ring homomorphism, and a map that     *)
(* normalizes a set of maps keeps its fixed field.                           *)
(* ------------------------------------------------------------------------- *)

let POWSER_RING_HOMOMORPHIC_IMAGE = prove
 (`!(r:A ring) (r':B ring) (h:A->B) (s:V->bool) p.
        ring_homomorphism (r,r') h /\
        p IN ring_carrier(powser_ring r s)
        ==> h o p IN ring_carrier(powser_ring r' s)`,
  REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM; o_THM] THEN
  SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_0]);;

let FIXED_FIELD_NORMALIZED = prove
 (`!(l:B ring) G f.
        (!x. x IN ring_carrier l ==> f x IN ring_carrier l) /\
        (!h. h IN G
             ==> ?h'. h' IN G /\
                      !x. x IN ring_carrier l ==> h (f x) = f (h' x))
        ==> !x. x IN fixed_field l G ==> f x IN fixed_field l G`,
  REWRITE_TAC[IN_FIXED_FIELD] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An expansion in the variables t gives one in the variables s under a map  *)
(* j of variables (not necessarily injective): if the tuple e x restricts on *)
(* t to the tuple x read along j, then the series with the variables renamed *)
(* by j is an expansion of f o e. With the series over a subring the renamed *)
(* series is over the same subring, and it is the same series whether the    *)
(* substitution is made in the subring or the ring.                          *)
(* ------------------------------------------------------------------------- *)

let POWSER_EXPANSION_SUBST_VARS = prove
 (`!(r:A ring) (s:V->bool) (t:W->bool) u w f p (j:W->V) (e:(V->A)->W->A).
        FINITE s /\
        (!x i. x IN u /\ i IN s ==> x i IN ring_carrier r) /\
        powser_expansion r t w f p /\
        (!i. i IN t ==> j i IN s) /\
        (!x. x IN u ==> e x IN w /\ (!i. i IN t ==> e x i = x (j i)))
        ==> powser_expansion r s u (\x. f (e x))
              (powser_subst r (\i. poly_var r (j i)) p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:V->bool`; `t:W->bool`; `u:(V->A)->bool`;
    `w:(W->A)->bool`; `f:(W->A)->A`; `p:(W->num)->A`;
    `\(i:W) (x:V->A). (e:(V->A)->W->A) x i`;
    `\i:W. poly_var (r:A ring) ((j:W->V) i)`]
   POWSER_EXPANSION_COMPOSE) THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:W` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC POWSER_EXPANSION_EQ THEN
      EXISTS_TAC `\x:V->A. x ((j:W->V) i)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC POWSER_EXPANSION_VAR THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]];
      REWRITE_TAC[poly_var; MONOMIAL_VAR_1]];
    ASM_SIMP_TAC[]]);;

let POWSER_SUBST_VARS_SUBRING_GENERATED = prove
 (`!(r:A ring) c (s:V->bool) (t:W->bool) (j:W->V) p.
        FINITE s /\ FINITE t /\
        (!i. i IN t ==> j i IN s) /\
        p IN ring_carrier(powser_ring (subring_generated r c) t)
        ==> powser_subst (subring_generated r c) (\i. poly_var r (j i)) p =
            powser_subst r (\i. poly_var r (j i)) p /\
            powser_subst r (\i. poly_var r (j i)) p IN
            ring_carrier(powser_ring (subring_generated r c) s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN t
        ==> poly_var (r:A ring) ((j:W->V) i) IN
            ring_carrier(powser_ring (subring_generated r c) s) /\
            poly_var r (j i) monomial_1 = ring_0 r`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:W` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated r (c:A->bool)`; `s:V->bool`;
                     `(j:W->V) i`] POWSER_VAR) THEN
      ASM_SIMP_TAC[POLY_VAR_SUBRING_GENERATED];
      REWRITE_TAC[poly_var; MONOMIAL_VAR_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `c:A->bool`; `t:W->bool`; `s:V->bool`;
    `\i:W. poly_var (r:A ring) ((j:W->V) i)`; `p:(W->num)->A`]
   POWSER_SUBST_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th] THEN SUBST1_TAC(SYM th)) THEN
  MATCH_MP_TAC POWSER_SUBST_IN_CARRIER THEN EXISTS_TAC `t:W->bool` THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The set of the variables: two copies of a finite set.                     *)
(* ------------------------------------------------------------------------- *)

let FINITE_FST_LT_SND_IN = prove
 (`!n (u:Y->bool). FINITE u ==> FINITE {c:num#Y | FST c < n /\ SND c IN u}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{c:num#Y | FST c < n /\ SND c IN u} = {i | i < n} CROSS u`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM];
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT]]);;

(* ------------------------------------------------------------------------- *)
(* A group of maps with unit I, product o and inverse the function inverse,  *)
(* and a normal subgroup: the laws in the form used below.                   *)
(* ------------------------------------------------------------------------- *)

let FRAME_CONJ_GROUP_LAWS = prove
 (`!(gg:(B->B)group) ig.
        group_id gg = I /\ group_mul gg = (o) /\ group_inv gg = inverse /\
        ig normal_subgroup_of gg
        ==> I IN group_carrier gg /\
            inverse (I:B->B) = I /\
            (!sg. sg IN group_carrier gg
                  ==> inverse sg IN group_carrier gg /\
                      inverse sg o sg = I /\ sg o inverse sg = I /\
                      (!a. sg (inverse sg a) = a) /\
                      (!a. inverse sg (sg a) = a)) /\
            (!sg tu. sg IN group_carrier gg /\ tu IN group_carrier gg
                     ==> sg o tu IN group_carrier gg /\
                         inverse (sg o tu) = inverse tu o inverse sg) /\
            (!sg. sg IN ig ==> sg IN group_carrier gg) /\
            (!sg tu. sg IN ig /\ tu IN group_carrier gg
                     ==> inverse tu o sg o tu IN ig)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `gg:(B->B)group` GROUP_ID) THEN
  MP_TAC(ISPEC `gg:(B->B)group` GROUP_INV_ID) THEN
  MP_TAC(ISPEC `gg:(B->B)group` GROUP_INV) THEN
  MP_TAC(ISPEC `gg:(B->B)group` GROUP_MUL) THEN
  MP_TAC(ISPEC `gg:(B->B)group` GROUP_MUL_LINV) THEN
  MP_TAC(ISPEC `gg:(B->B)group` GROUP_MUL_RINV) THEN
  MP_TAC(ISPEC `gg:(B->B)group` GROUP_INV_MUL) THEN
  MP_TAC(ISPEC `gg:(B->B)group` GROUP_INV_INV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP NORMAL_SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!a x:B->B. a IN group_carrier gg /\ x IN ig
               ==> a o x o inverse a IN ig`
  (LABEL_TAC "cj") THENL
   [UNDISCH_TAC `(ig:(B->B)->bool) normal_subgroup_of gg` THEN
    REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION; SUBSET; FORALL_IN_IMAGE;
                group_conjugation] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `inverse (sg:B->B) o sg = I /\ sg o inverse sg = I`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[] THEN MP_TAC th) THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM] THEN MESON_TAC[];
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`sg:B->B`; `tu:B->B`] THEN STRIP_TAC THEN
    USE_THEN "cj" (MP_TAC o SPECL [`inverse (tu:B->B)`; `sg:B->B`]) THEN
    SUBGOAL_THEN `inverse (inverse (tu:B->B)) = tu` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Three tactics for the proof below: the instance of a labelled assumption  *)
(* at given terms, its antecedent discharged by rewriting with the           *)
(* assumptions, the conclusion stripped or labelled by a pattern; and the    *)
(* instance rewritten with the other assumptions, as an antecedent of the    *)
(* goal.                                                                     *)
(* ------------------------------------------------------------------------- *)

let frame_conj_use_tac lab tms : tactic =
  USE_THEN lab (MP_TAC o SPECL tms) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC];;

let frame_conj_lab_tac lab tms pat : tactic =
  USE_THEN lab (MP_TAC o SPECL tms) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(DESTRUCT_TAC pat)];;

let frame_conj_rw_tac lab tms : tactic =
  USE_THEN lab (fun th -> ASSUM_LIST(fun asl ->
    MP_TAC(REWRITE_RULE (filter (fun a -> not (concl a = concl th)) asl)
                        (SPECL tms th))));;

(* ------------------------------------------------------------------------- *)
(* The conjugates: a finite index set s of numbers, coordinates x i and      *)
(* series La i with the properties stated at the head of the file.           *)
(* ------------------------------------------------------------------------- *)

let FRAME_CONJUGATES = prove
 (`!(k:B ring) v m (gg:(B->B)group) ig (ker:P->bool) (act:(B->B)->P->P)
   (mul:P->P->P) (u:Y->bool) (xf:Y->P->B) (Lf:Y->(num#Y->num)->B).
     field k /\ v subring_of k /\ m SUBSET v /\
     group_id gg = I /\ group_mul gg = (o) /\ group_inv gg = inverse /\
     ig normal_subgroup_of gg /\
     (!sg. sg IN group_carrier gg
           ==> ring_automorphism k sg /\
               (!a. a IN v ==> sg a IN v) /\
               (!a. a IN m ==> sg a IN m)) /\
     (!sg P. sg IN group_carrier gg /\ P IN ker ==> act sg P IN ker) /\
     (!P. P IN ker ==> act I P = P) /\
     (!sg tu P. sg IN group_carrier gg /\ tu IN group_carrier gg /\
                P IN ker
                ==> act (sg o tu) P = act sg (act tu P)) /\
     (!P Q. P IN ker /\ Q IN ker ==> mul P Q IN ker) /\
     (!sg P Q. sg IN group_carrier gg /\ P IN ker /\ Q IN ker
               ==> act sg (mul P Q) = mul (act sg P) (act sg Q)) /\
     FINITE u /\
     (!y P. y IN u /\ P IN ker ==> xf y P IN m) /\
     (!P Q. P IN ker /\ Q IN ker /\ (!y. y IN u ==> xf y P = xf y Q)
            ==> P = Q) /\
     (!sg y P. sg IN ig /\ y IN u /\ P IN ker
               ==> xf y (act sg P) = sg (xf y P)) /\
     (!y. y IN u
          ==> Lf y IN
              ring_carrier
               (powser_ring
                 (subring_generated k (v INTER fixed_field k ig))
                 {c:num#Y | FST c < 2 /\ SND c IN u}) /\
              Lf y monomial_1 = ring_0 k) /\
     (!y P Q.
         y IN u /\ P IN ker /\ Q IN ker
         ==> powser_expansion (subring_generated k v)
              {c:num#Y | FST c < 2 /\ SND c IN u}
              {(\c. if FST c = 0 then xf (SND c) P else xf (SND c) Q)}
              (\t. xf y (mul P Q))
              (Lf y)) /\
     FINITE {f | ?tu y. tu IN group_carrier gg /\ y IN u /\
                        f = (\P. if P IN ker
                                 then tu (xf y (act (inverse tu) P))
                                 else ring_0 k)}
     ==> ?(s:num->bool) x La.
           FINITE s /\
           (!i P. i IN s /\ P IN ker ==> x i P IN m) /\
           (!P Q. P IN ker /\ Q IN ker /\
                  (!i. i IN s ==> (x i P:B) = x i Q)
                  ==> P = Q) /\
           ((!sg i P. sg IN ig /\ i IN s /\ P IN ker
                      ==> x i (act sg P) = sg (x i P)) /\
            (!sg i. sg IN group_carrier gg /\ i IN s
                    ==> ?j. j IN s /\
                            !P. P IN ker
                                ==> x j (act sg P) = sg (x i P))) /\
           ((!i. i IN s
                 ==> La i IN
                     ring_carrier
                      (powser_ring
                        (subring_generated k (v INTER fixed_field k ig))
                        {w:num#num | FST w < 2 /\ SND w IN s}) /\
                     La i monomial_1 = ring_0 k) /\
            (!i P Q.
                i IN s /\ P IN ker /\ Q IN ker
                ==> powser_expansion (subring_generated k v)
                     {w:num#num | FST w < 2 /\ SND w IN s}
                     {(\w. if FST w = 0 then x (SND w) P else x (SND w) Q)}
                     (\t. x i (mul P Q))
                     (La i)))`,
  INTRO_TAC "!k v m gg ig ker act mul u xf Lf; fld vsub msub gid rest" THEN
  REMOVE_THEN "rest" (DESTRUCT_TAC "gmul ginv nrm auto actk act1 rest") THEN
  REMOVE_THEN "rest" (DESTRUCT_TAC "actc mulk actm finu xm sep rest") THEN
  REMOVE_THEN "rest" (DESTRUCT_TAC "equiv lfc lfex finc") THEN
  MP_TAC(ISPECL [`gg:(B->B)group`; `ig:(B->B)->bool`]
    FRAME_CONJ_GROUP_LAWS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(DESTRUCT_TAC "gI invI ginvl gmull gsub gconj") THEN
  USE_THEN "msub" (LABEL_TAC "mv" o REWRITE_RULE[SUBSET]) THEN
  (* The action of an inverse. *)
  SUBGOAL_THEN
   `!tu P. tu IN group_carrier gg /\ P IN ker
           ==> (act:(B->B)->P->P) (inverse tu) P IN ker /\
               act tu (act (inverse tu) P) = P /\
               act (inverse tu) (act tu P) = P`
  (LABEL_TAC "ainv") THENL
   [MAP_EVERY X_GEN_TAC [`tu:B->B`; `P:P`] THEN STRIP_TAC THEN
    frame_conj_use_tac "ginvl" [`tu:B->B`] THEN
    frame_conj_use_tac "act1" [`P:P`] THEN
    frame_conj_use_tac "actk" [`inverse (tu:B->B)`; `P:P`] THEN
    ASM_REWRITE_TAC[] THEN
    frame_conj_rw_tac "actc" [`tu:B->B`; `inverse (tu:B->B)`; `P:P`] THEN
    frame_conj_rw_tac "actc" [`inverse (tu:B->B)`; `tu:B->B`; `P:P`] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  (* The conjugates are indexed by a finite set s of numbers. *)
  USE_THEN "finc" (MP_TAC o GEN_REWRITE_RULE I [FINITE_INDEX_NUMBERS]) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->bool` (X_CHOOSE_THEN `x:num->P->B`
   (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "fins") (LABEL_TAC "enum"))))) THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> ?tu y. tu IN group_carrier gg /\ y IN u /\
                   !P. P IN ker
                       ==> (x:num->P->B) i P =
                           tu ((xf:Y->P->B) y (act (inverse tu) P))`
  (LABEL_TAC "enA") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "enum" (MP_TAC o SPEC `(x:num->P->B) i` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!tu y. tu IN group_carrier gg /\ y IN u
           ==> ?j. j IN s /\
                   !P. P IN ker
                       ==> (x:num->P->B) j P =
                           tu ((xf:Y->P->B) y (act (inverse tu) P))`
  (X_CHOOSE_THEN `idx:(B->B)->Y->num` (LABEL_TAC "idx") o
   REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
   [MAP_EVERY X_GEN_TAC [`tu:B->B`; `y:Y`] THEN STRIP_TAC THEN
    USE_THEN "enum" (MP_TAC o SPEC
     `\P:P. if P IN ker
            then (tu:B->B) ((xf:Y->P->B) y (act (inverse tu) P))
            else ring_0 k` o GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`tu:B->B`; `y:Y`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* The values lie in m. *)
  SUBGOAL_THEN `!i P. i IN s /\ P IN ker ==> (x:num->P->B) i P IN m`
  (LABEL_TAC "xm3") THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `P:P`] THEN STRIP_TAC THEN
    frame_conj_lab_tac "enA" [`i:num`] "@tu y. tuG yu xi" THEN
    frame_conj_use_tac "ainv" [`tu:B->B`; `P:P`] THEN
    frame_conj_use_tac "xm"
     [`y:Y`; `(act:(B->B)->P->P) (inverse tu) P`] THEN
    frame_conj_lab_tac "auto" [`tu:B->B`] "tuaut tuv tum" THEN
    frame_conj_use_tac "xi" [`P:P`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "tum" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* Every element of the group is a homomorphism of the three rings. *)
  SUBGOAL_THEN
   `!tu. tu IN group_carrier gg
         ==> ring_homomorphism (k:B ring,k) tu /\
             ring_homomorphism
              (subring_generated k v,subring_generated k v) tu /\
             ring_homomorphism
              (subring_generated k (v INTER fixed_field k ig),
               subring_generated k (v INTER fixed_field k ig)) tu`
  (LABEL_TAC "tuh") THENL
   [X_GEN_TAC `tu:B->B` THEN DISCH_TAC THEN
    frame_conj_lab_tac "auto" [`tu:B->B`] "tuaut tuv tum" THEN
    frame_conj_use_tac "ginvl" [`tu:B->B`] THEN
    SUBGOAL_THEN `ring_homomorphism (k:B ring,k) tu` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[GSYM ring_automorphism];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_BETWEEN_SUBRINGS THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER] THEN
    X_GEN_TAC `a:B` THEN STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "tuv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:B ring`; `ig:(B->B)->bool`; `tu:B->B`]
      FIXED_FIELD_NORMALIZED) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `b:B` THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `k:B ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
      EXISTS_TAC `inverse (tu:B->B) o (sg:B->B) o tu` THEN
      frame_conj_use_tac "gconj" [`sg:B->B`; `tu:B->B`] THEN
      ASM_REWRITE_TAC[o_THM];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The two sets of variables are finite. *)
  SUBGOAL_THEN
   `FINITE {c:num#Y | FST c < 2 /\ SND c IN u} /\
    FINITE {w:num#num | FST w < 2 /\ SND w IN s}`
  (CONJUNCTS_THEN2 (LABEL_TAC "finVY") (LABEL_TAC "finVN")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_FST_LT_SND_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The series of the coordinate x i. *)
  SUBGOAL_THEN
   `!i. i IN s
        ==> ?L. L IN
                ring_carrier
                 (powser_ring
                   (subring_generated k (v INTER fixed_field k ig))
                   {w:num#num | FST w < 2 /\ SND w IN s}) /\
                L monomial_1 = ring_0 k /\
                !P Q. P IN ker /\ Q IN ker
                      ==> powser_expansion (subring_generated k v)
                           {w:num#num | FST w < 2 /\ SND w IN s}
                           {(\w. if FST w = 0 then (x:num->P->B) (SND w) P
                                 else x (SND w) Q)}
                           (\t. x i (mul P Q))
                           L`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    frame_conj_lab_tac "enA" [`i:num`] "@tu y. tuG yu xi" THEN
    frame_conj_lab_tac "tuh" [`tu:B->B`] "tuk tuhv tuhz" THEN
    frame_conj_use_tac "ginvl" [`tu:B->B`] THEN
    frame_conj_use_tac "lfc" [`y:Y`] THEN
    SUBGOAL_THEN
     `(tu:B->B) o (Lf:Y->(num#Y->num)->B) y IN
      ring_carrier
       (powser_ring (subring_generated k (v INTER fixed_field k ig))
                    {c:num#Y | FST c < 2 /\ SND c IN u})`
    (LABEL_TAC "pz") THENL
     [MATCH_MP_TAC POWSER_RING_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC
       `subring_generated (k:B ring) (v INTER fixed_field k ig)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(tu:B->B) o (Lf:Y->(num#Y->num)->B) y IN
      ring_carrier
       (powser_ring (subring_generated k v)
                    {c:num#Y | FST c < 2 /\ SND c IN u})`
    (LABEL_TAC "pv") THENL
     [USE_THEN "pz" MP_TAC THEN
      MATCH_MP_TAC(SET_RULE
       `(s:A->bool) SUBSET t ==> a IN s ==> a IN t`) THEN
      MATCH_MP_TAC RING_CARRIER_POWSER_SUBRING_GENERATED_MONO THEN
      REWRITE_TAC[INTER_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((tu:B->B) o (Lf:Y->(num#Y->num)->B) y) monomial_1 = ring_0 k`
    (LABEL_TAC "pc") THENL
     [ASM_REWRITE_TAC[o_THM] THEN
      MP_TAC(ISPECL [`k:B ring`; `k:B ring`; `tu:B->B`]
        RING_HOMOMORPHISM_0) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!d:num#Y. d IN {c | FST c < 2 /\ SND c IN u}
                ==> (FST d,(idx:(B->B)->Y->num) tu (SND d)) IN
                    {w:num#num | FST w < 2 /\ SND w IN s}`
    (LABEL_TAC "idxs") THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `d:num#Y` THEN STRIP_TAC THEN
      frame_conj_use_tac "idx" [`tu:B->B`; `SND(d:num#Y)`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:B ring`; `v:B->bool`;
      `{w:num#num | FST w < 2 /\ SND w IN s}`;
      `{c:num#Y | FST c < 2 /\ SND c IN u}`;
      `\c:num#Y. FST c,(idx:(B->B)->Y->num) tu (SND c)`;
      `(tu:B->B) o (Lf:Y->(num#Y->num)->B) y`]
     POWSER_SUBST_VARS_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "eqv" o CONJUNCT1) THEN
    EXISTS_TAC
     `powser_subst (k:B ring)
       (\c:num#Y. poly_var k (FST c,(idx:(B->B)->Y->num) tu (SND c)))
       ((tu:B->B) o (Lf:Y->(num#Y->num)->B) y)` THEN
    MP_TAC(ISPECL
     [`k:B ring`; `v INTER fixed_field (k:B ring) ig`;
      `{w:num#num | FST w < 2 /\ SND w IN s}`;
      `{c:num#Y | FST c < 2 /\ SND c IN u}`;
      `\c:num#Y. FST c,(idx:(B->B)->Y->num) tu (SND c)`;
      `(tu:B->B) o (Lf:Y->(num#Y->num)->B) y`]
     POWSER_SUBST_VARS_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:B ring`;
        `\c:num#Y. poly_var (k:B ring)
                           (FST c,(idx:(B->B)->Y->num) tu (SND c))`;
        `(tu:B->B) o (Lf:Y->(num#Y->num)->B) y`]
       POWSER_SUBST_CONSTANT_TERM) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC POWSER_RING_CARRIER_POWERSERIES THEN
        EXISTS_TAC `{c:num#Y | FST c < 2 /\ SND c IN u}` THEN
        USE_THEN "pz" MP_TAC THEN
        MATCH_MP_TAC(SET_RULE
         `(s:A->bool) SUBSET t ==> a IN s ==> a IN t`) THEN
        REWRITE_TAC[RING_CARRIER_POWSER_SUBRING_GENERATED_SUBSET];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`P:P`; `Q:P`] THEN STRIP_TAC THEN
    frame_conj_use_tac "ainv" [`tu:B->B`; `P:P`] THEN
    frame_conj_use_tac "ainv" [`tu:B->B`; `Q:P`] THEN
    frame_conj_use_tac "mulk" [`P:P`; `Q:P`] THEN
    frame_conj_use_tac "xi" [`(mul:P->P->P) P Q`] THEN
    frame_conj_use_tac "actm" [`inverse (tu:B->B)`; `P:P`; `Q:P`] THEN
    frame_conj_lab_tac "lfex"
     [`y:Y`; `(act:(B->B)->P->P) (inverse tu) P`;
      `(act:(B->B)->P->P) (inverse tu) Q`] "e1" THEN
    MP_TAC(ISPECL
     [`subring_generated (k:B ring) v`; `subring_generated (k:B ring) v`;
      `tu:B->B`; `{c:num#Y | FST c < 2 /\ SND c IN u}`;
      `{(\c:num#Y. if FST c = 0
                   then (xf:Y->P->B) (SND c)
                          ((act:(B->B)->P->P) (inverse tu) P)
                   else xf (SND c) (act (inverse tu) Q))}`;
      `\t:num#Y->B. (xf:Y->P->B) y
                     ((mul:P->P->P) ((act:(B->B)->P->P) (inverse tu) P)
                                    (act (inverse tu) Q))`;
      `\t:num#Y->B. (tu:B->B) ((xf:Y->P->B) y
                     ((mul:P->P->P) ((act:(B->B)->P->P) (inverse tu) P)
                                    (act (inverse tu) Q)))`;
      `(Lf:Y->(num#Y->num)->B) y`]
     POWSER_EXPANSION_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[IMAGE_CLAUSES] THEN DISCH_THEN(LABEL_TAC "e2") THEN
    MP_TAC(ISPECL
     [`subring_generated (k:B ring) v`;
      `{w:num#num | FST w < 2 /\ SND w IN s}`;
      `{c:num#Y | FST c < 2 /\ SND c IN u}`;
      `{(\w:num#num. if FST w = 0 then (x:num->P->B) (SND w) P
                     else x (SND w) Q)}`;
      `{(tu:B->B) o
        (\c:num#Y. if FST c = 0
                   then (xf:Y->P->B) (SND c)
                          ((act:(B->B)->P->P) (inverse tu) P)
                   else xf (SND c) (act (inverse tu) Q))}`;
      `\t:num#Y->B. (tu:B->B) ((xf:Y->P->B) y
                     ((mul:P->P->P) ((act:(B->B)->P->P) (inverse tu) P)
                                    (act (inverse tu) Q)))`;
      `(tu:B->B) o (Lf:Y->(num#Y->num)->B) y`;
      `\c:num#Y. FST c,(idx:(B->B)->Y->num) tu (SND c)`;
      `\X:num#num->B.
          (tu:B->B) o
          (\c:num#Y. if FST c = 0
                     then (xf:Y->P->B) (SND c)
                            ((act:(B->B)->P->P) (inverse tu) P)
                     else xf (SND c) (act (inverse tu) Q))`]
     POWSER_EXPANSION_SUBST_VARS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_SING] THEN
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
      REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
       [X_GEN_TAC `w:num#num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
        STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC SUBRING_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        USE_THEN "mv" MATCH_MP_TAC THEN COND_CASES_TAC THEN
        USE_THEN "xm3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `d:num#Y` THEN REWRITE_TAC[IN_ELIM_THM] THEN
        STRIP_TAC THEN
        frame_conj_lab_tac "idx" [`tu:B->B`; `SND(d:num#Y)`] "ixs ixe" THEN
        frame_conj_rw_tac "ixe" [`P:P`] THEN
        frame_conj_rw_tac "ixe" [`Q:P`] THEN
        DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[POLY_VAR_SUBRING_GENERATED];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `La:num->(num#num->num)->B` (LABEL_TAC "LA")) THEN
  MAP_EVERY EXISTS_TAC
   [`s:num->bool`; `x:num->P->B`; `La:num->(num#num->num)->B`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    (* Separation: the conjugate at the unit is xf y. *)
    INTRO_TAC "!P Q; Pk Qk xeq" THEN
    USE_THEN "sep" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:Y` THEN DISCH_TAC THEN
    frame_conj_lab_tac "idx" [`I:B->B`; `y:Y`] "ixs ixe" THEN
    frame_conj_rw_tac "ixe" [`P:P`] THEN
    frame_conj_rw_tac "ixe" [`Q:P`] THEN
    frame_conj_rw_tac "act1" [`P:P`] THEN
    frame_conj_rw_tac "act1" [`Q:P`] THEN
    frame_conj_rw_tac "xeq" [`(idx:(B->B)->Y->num) I y`] THEN
    REWRITE_TAC[I_THM] THEN MESON_TAC[];
    (* Equivariance under the normal subgroup. *)
    INTRO_TAC "!sg i P; sgi iins Pk" THEN
    frame_conj_lab_tac "enA" [`i:num`] "@tu y. tuG yu xi" THEN
    frame_conj_use_tac "gsub" [`sg:B->B`] THEN
    frame_conj_use_tac "ginvl" [`tu:B->B`] THEN
    frame_conj_use_tac "gconj" [`sg:B->B`; `tu:B->B`] THEN
    frame_conj_use_tac "gsub" [`inverse (tu:B->B) o (sg:B->B) o tu`] THEN
    frame_conj_use_tac "actk" [`sg:B->B`; `P:P`] THEN
    frame_conj_use_tac "ainv" [`tu:B->B`; `P:P`] THEN
    frame_conj_use_tac "xi" [`P:P`] THEN
    frame_conj_use_tac "xi" [`(act:(B->B)->P->P) sg P`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(act:(B->B)->P->P) (inverse tu) (act sg P) =
      act (inverse tu o sg o tu) (act (inverse tu) P)`
    SUBST1_TAC THENL
     [frame_conj_rw_tac "actc"
       [`inverse (tu:B->B) o (sg:B->B) o tu`; `inverse (tu:B->B)`; `P:P`] THEN
      frame_conj_rw_tac "actc"
       [`inverse (tu:B->B)`; `sg:B->B`; `P:P`] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_REWRITE_TAC[GSYM o_ASSOC; I_O_ID];
      ALL_TAC] THEN
    frame_conj_use_tac "equiv"
     [`inverse (tu:B->B) o (sg:B->B) o tu`; `y:Y`;
      `(act:(B->B)->P->P) (inverse tu) P`] THEN
    ASM_REWRITE_TAC[o_THM];
    (* The whole group permutes the coordinates. *)
    INTRO_TAC "!sg i; sgG iins" THEN
    frame_conj_lab_tac "enA" [`i:num`] "@tu y. tuG yu xi" THEN
    frame_conj_use_tac "gmull" [`sg:B->B`; `tu:B->B`] THEN
    frame_conj_use_tac "ginvl" [`sg:B->B`] THEN
    frame_conj_use_tac "ginvl" [`tu:B->B`] THEN
    frame_conj_lab_tac "idx" [`(sg:B->B) o (tu:B->B)`; `y:Y`] "ixs ixe" THEN
    EXISTS_TAC `(idx:(B->B)->Y->num) ((sg:B->B) o (tu:B->B)) y` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:P` THEN DISCH_TAC THEN
    frame_conj_use_tac "actk" [`sg:B->B`; `P:P`] THEN
    frame_conj_use_tac "ixe" [`(act:(B->B)->P->P) sg P`] THEN
    frame_conj_use_tac "xi" [`P:P`] THEN
    ASM_REWRITE_TAC[o_THM] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    frame_conj_use_tac "actc"
     [`inverse (tu:B->B)`; `inverse (sg:B->B)`;
      `(act:(B->B)->P->P) sg P`] THEN
    frame_conj_use_tac "ainv" [`sg:B->B`; `P:P`] THEN
    ASM_REWRITE_TAC[];
    (* The series: carrier and constant term; the expansions. *)
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    frame_conj_lab_tac "LA" [`i:num`] "lam lac lae" THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`i:num`; `P:P`; `Q:P`] THEN STRIP_TAC THEN
    frame_conj_lab_tac "LA" [`i:num`] "lam lac lae" THEN
    USE_THEN "lae" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

the_interface := mg_frame_conjugates_saved_interface;;
type_invention_error := mg_frame_conjugates_saved_tie;;
