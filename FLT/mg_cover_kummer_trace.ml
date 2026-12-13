(* ========================================================================= *)
(* Groups with coordinates in a valued field: the trace from the layer p f,  *)
(* the transfer, and the Kummer map onto the unit-Kummer characters.         *)
(*                                                                           *)
(* The setting of FLT/mg_cover_kummer_coords.ml: a subgroup H of an          *)
(* abelian group J with coordinates in the maximal ideal of a valuation ring *)
(* of an algebraic closure k of Q over p, on which the group G_f of the      *)
(* local layer f acts. Let io be an isomorphism of the elements of H killed  *)
(* by p with the t-tuples of p-th roots of 1 (kummer_root_coordinates). For  *)
(* w in H with w^p fixed by G_f the quotients act s w / w are killed by p,   *)
(* and s |-> io (act s w / w) j is a character of G_f with values in the     *)
(* p-th roots of 1 and with open kernel (KUMMER_COCYCLE, KUMMER_CHARACTER).  *)
(* The results:                                                              *)
(*  - with a Frobenius element ph of G_f, the product Tr x of the act ph^e x *)
(*    (e < p) of a point x fixed by G_(p f) is fixed by G_f                  *)
(*    (KUMMER_TRACE_FIXED), its coordinates are the sums of the ph^e of the  *)
(*    coordinates of x modulo products (KUMMER_TRACE_COORDINATE), and every  *)
(*    fixed point of G_f is a Tr x times the p-th power of a fixed point     *)
(*    (KUMMER_FIXED_TRACE_DECOMPOSITION: the trace of the residue fields is  *)
(*    onto, and the p-th powers of the level 2 are the level p + 1);         *)
(*  - the transfer: for w' with w'^p fixed by G_(p f) and s in the inertia   *)
(*    group fixing the p-th roots of 1, io (act s (Tr w') / Tr w') j is      *)
(*    s B / B, B^p a unit of the layer f: B is the product of the ph^e of a  *)
(*    Kummer generator over the layer p f, divided by a power of lam         *)
(*    (KUMMER_TRANSFER);                                                     *)
(*  - a character of G_f with open kernel that is s |-> s B / B on that      *)
(*    inertia group, B^p a unit of the layer, is s |-> s B' / B' on G_f with *)
(*    B'^p a unit of the layer (LOCAL_LAYER_UNRAMIFIED_UNIT: an element      *)
(*    fixed by that inertia group is a power of lam times a unit);           *)
(*  - so every w in H with w^p fixed has unit-Kummer characters              *)
(*    (KUMMER_UNIT_KUMMER), and by the count of the fixed points modulo p-th *)
(*    powers against the units of the layer modulo p-th powers every         *)
(*    t-tuple of unit-Kummer characters occurs (KUMMER_ONTO).                *)
(*                                                                           *)
(* The needs lines are read as in a fresh load of the first. The text is     *)
(* read under pinned numeral priorities; the interface and the flag          *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)

let mg_cover_kummer_trace_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_kummer_coords.ml";;
type_invention_error := false;;
needs "FLT/mg_loc_trace.ml";;
type_invention_error := false;;
needs "FLT/mg_loc_hilbert90.ml";;
type_invention_error := true;;

let mg_cover_kummer_trace_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Products over an initial segment in an abelian group.                     *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_SUM_NUMSEG_LT_0 = prove
 (`!(G:A group) f. group_sum G {j | j < 0} f = group_id G`,
  REWRITE_TAC[NUMSEG_CLAUSES_LT; GROUP_SUM_CLAUSES_EXISTS]);;

let ABELIAN_GROUP_SUM_NUMSEG_LT_IN = prove
 (`!(G:A group) h f n.
        h subgroup_of G /\ (!j. f j IN h)
        ==> group_sum G {j | j < n} f IN h`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBGROUP_SUM THEN
  ASM_REWRITE_TAC[]);;

let ABELIAN_GROUP_SUM_NUMSEG_LT_MAP = prove
 (`!(G:A group) h (hm:A->A) f n.
        abelian_group G /\ h subgroup_of G /\
        hm (group_id G) = group_id G /\
        (!x. x IN h ==> hm x IN h) /\
        (!x y. x IN h /\ y IN h
               ==> hm (group_mul G x y) = group_mul G (hm x) (hm y)) /\
        (!j. f j IN h)
        ==> hm (group_sum G {j | j < n} f) =
            group_sum G {j | j < n} (\j. hm (f j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN h ==> x IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_REWRITE_TAC[ABELIAN_GROUP_SUM_NUMSEG_LT_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `f:num->A`; `n:num`]
    ABELIAN_GROUP_SUM_NUMSEG_LT_SUC) THEN
  MP_TAC(ISPECL [`G:A group`; `\j:num. (hm:A->A) (f j)`; `n:num`]
    ABELIAN_GROUP_SUM_NUMSEG_LT_SUC) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ABELIAN_GROUP_SUM_NUMSEG_LT_IN THEN ASM_REWRITE_TAC[]);;

let ABELIAN_GROUP_SUM_NUMSEG_LT_MUL = prove
 (`!(G:A group) f f' n.
        abelian_group G /\
        (!j. f j IN group_carrier G) /\ (!j. f' j IN group_carrier G)
        ==> group_sum G {j | j < n} (\j. group_mul G (f j) (f' j)) =
            group_mul G (group_sum G {j | j < n} f)
                        (group_sum G {j | j < n} f')`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABELIAN_GROUP_SUM_MUL THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT]);;

let ABELIAN_GROUP_SUM_NUMSEG_LT_DIV = prove
 (`!(G:A group) f f' n.
        abelian_group G /\
        (!j. f j IN group_carrier G) /\ (!j. f' j IN group_carrier G)
        ==> group_sum G {j | j < n} (\j. group_div G (f j) (f' j)) =
            group_div G (group_sum G {j | j < n} f)
                        (group_sum G {j | j < n} f')`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_div] THEN
  MP_TAC(ISPECL [`G:A group`; `{j:num | j < n}`; `f':num->A`]
    ABELIAN_GROUP_SUM_INV) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`G:A group`; `f:num->A`;
                 `\j:num. group_inv G ((f':num->A) j)`; `n:num`]
    ABELIAN_GROUP_SUM_NUMSEG_LT_MUL) THEN
  ASM_SIMP_TAC[GROUP_INV]);;

let ABELIAN_GROUP_SUM_NUMSEG_LT_POW = prove
 (`!(G:A group) f n m.
        abelian_group G /\ (!j. f j IN group_carrier G)
        ==> group_sum G {j | j < n} (\j. group_pow G (f j) m) =
            group_pow G (group_sum G {j | j < n} f) m`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABELIAN_GROUP_SUM_POW THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT]);;

let ABELIAN_GROUP_SUM_NUMSEG_LT_PERIOD = prove
 (`!(G:A group) f n.
        abelian_group G /\ (!j. f j IN group_carrier G) /\ f n = f 0
        ==> group_sum G {j | j < n} (\j. f (SUC j)) =
            group_sum G {j | j < n} f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `f:num->A`; `n:num`]
    ABELIAN_GROUP_SUM_NUMSEG_LT_SUC) THEN
  MP_TAC(ISPECL [`G:A group`; `f:num->A`; `n:num`]
    ABELIAN_GROUP_SUM_NUMSEG_LT_SUC_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `(f:num->A) 0`;
    `group_sum G {j | j < n} (\j. (f:num->A) (SUC j))`;
    `group_sum G {j | j < n} (f:num->A)`] GROUP_MUL_LCANCEL) THEN
  ASM_REWRITE_TAC[GROUP_SUM] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The norm from the layer n f to the layer f: for a Frobenius element ph of *)
(* G_f, the product over e < n of the act (ph^e) x. If G_f acts on a         *)
(* subgroup H of an abelian group by homomorphisms, compatibly with the      *)
(* composition, and G_(n f) fixes all the act (ph^e) x, then G_f fixes the   *)
(* norm of x: G_f is generated by ph and G_(n f), and ph^n lies in G_(n f).  *)
(* ------------------------------------------------------------------------- *)

let local_layer_norm = new_definition
 `local_layer_norm (k:A ring,mm:A->bool) (p:num,f:num) (G:B group)
        (act:(A->A)->B->B) (ph:A->A) (n:num) (x:B) =
   group_sum G {e | e < n}
     (\e. act (group_pow (local_layer_group k mm p f) ph e) x)`;;

let LOCAL_LAYER_NORM_INVARIANT = prove
 (`!(k:A ring) v mm p f n ph (G:B group) H (act:(A->A)->B->B) x.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,mm) p /\
        1 <= f /\ 1 <= n /\
        ph IN group_carrier(local_layer_group k mm p f) /\
        (!y. y IN v ==> ring_sub k (ph y) (ring_pow k y (p EXP f)) IN mm) /\
        abelian_group G /\ H subgroup_of G /\
        (!s y. s IN group_carrier(local_layer_group k mm p f) /\ y IN H
               ==> act s y IN H) /\
        (!s y y'. s IN group_carrier(local_layer_group k mm p f) /\
                  y IN H /\ y' IN H
                  ==> act s (group_mul G y y') =
                      group_mul G (act s y) (act s y')) /\
        (!s. s IN group_carrier(local_layer_group k mm p f)
             ==> act s (group_id G) = group_id G) /\
        (!s s' y. s IN group_carrier(local_layer_group k mm p f) /\
                  s' IN group_carrier(local_layer_group k mm p f) /\
                  y IN H
                  ==> act (s o s') y = act s (act s' y)) /\
        (!y. y IN H ==> act I y = y) /\
        x IN H /\
        (!hh e. hh IN group_carrier(local_layer_group k mm p (n * f))
                ==> act hh
                     (act (group_pow (local_layer_group k mm p f) ph e) x) =
                    act (group_pow (local_layer_group k mm p f) ph e) x)
        ==> !s. s IN group_carrier(local_layer_group k mm p f)
                ==> act s (local_layer_norm (k,mm) (p,f) G act ph n x) =
                    local_layer_norm (k,mm) (p,f) G act ph n x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[local_layer_norm] THEN
  SUBGOAL_THEN
   `!e. group_pow (local_layer_group (k:A ring) mm p f) ph e IN
        group_carrier(local_layer_group k mm p f)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!hh:A->A. hh IN group_carrier(local_layer_group k mm p (n * f))
              ==> hh IN group_carrier(local_layer_group k mm p f)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                   `n:num`] LOCAL_LAYER_GROUP_NORMAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. (act:(A->A)->B->B)
          (group_pow (local_layer_group k mm p f) ph e) x IN H`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(local_layer_group k mm p f)
        ==> (act:(A->A)->B->B) s
             (group_sum G {e | e < n}
               (\e. act (group_pow (local_layer_group k mm p f) ph e) x)) =
            group_sum G {e | e < n}
             (\e. act s (act (group_pow (local_layer_group k mm p f) ph e)
                             x))`
  (LABEL_TAC "map") THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`G:B group`; `H:B->bool`; `(act:(A->A)->B->B) s`;
      `\e:num. (act:(A->A)->B->B)
                (group_pow (local_layer_group k mm p f) ph e) x`;
      `n:num`] ABELIAN_GROUP_SUM_NUMSEG_LT_MAP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `nm = group_sum G {e | e < n}
          (\e. (act:(A->A)->B->B)
                 (group_pow (local_layer_group k mm p f) ph e) x)` THEN
  SUBGOAL_THEN `(nm:B) IN H` ASSUME_TAC THENL
   [EXPAND_TAC "nm" THEN MATCH_MP_TAC ABELIAN_GROUP_SUM_NUMSEG_LT_IN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!hh:A->A. hh IN group_carrier(local_layer_group k mm p (n * f))
              ==> (act:(A->A)->B->B) hh nm = nm`
  ASSUME_TAC THENL
   [X_GEN_TAC `hh:A->A` THEN DISCH_TAC THEN
    USE_THEN "map" (MP_TAC o SPEC `hh:A->A`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "nm" THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(act:(A->A)->B->B) ph nm = nm` ASSUME_TAC THENL
   [USE_THEN "map" (MP_TAC o SPEC `ph:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `!e. (act:(A->A)->B->B) ph
            (act (group_pow (local_layer_group k mm p f) ph e) x) =
          act (group_pow (local_layer_group k mm p f) ph (SUC e)) x`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[group_pow; LOCAL_LAYER_GROUP] THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "nm" THEN
    MP_TAC(ISPECL
     [`G:B group`;
      `\e:num. (act:(A->A)->B->B)
                (group_pow (local_layer_group k mm p f) ph e) x`;
      `n:num`] ABELIAN_GROUP_SUM_NUMSEG_LT_PERIOD) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN
      UNDISCH_TAC `(H:B->bool) subgroup_of G` THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[group_pow; LOCAL_LAYER_GROUP] THEN
    SUBGOAL_THEN `(act:(A->A)->B->B) I x = x` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`group_pow (local_layer_group (k:A ring) mm p f) ph n`; `0`]) THEN
    ASM_REWRITE_TAC[group_pow; LOCAL_LAYER_GROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC LOCAL_LAYER_FROBENIUS_POW_IN THEN
    EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (act:(A->A)->B->B)
          (group_pow (local_layer_group k mm p f) ph i) nm = nm`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[group_pow; LOCAL_LAYER_GROUP] THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(act:(A->A)->B->B)
        (ph o group_pow (local_layer_group k mm p f) ph i) nm =
      act ph (act (group_pow (local_layer_group k mm p f) ph i) nm)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `n:num`; `ph:A->A`; `s:A->A`] LOCAL_LAYER_GROUP_COSETS) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num`
   (X_CHOOSE_THEN `hh:A->A` STRIP_ASSUME_TAC o CONJUNCT2)) THEN
  ASM_REWRITE_TAC[LOCAL_LAYER_GROUP] THEN
  SUBGOAL_THEN
   `(act:(A->A)->B->B)
      (group_pow (local_layer_group k mm p f) ph i o hh) nm =
    act (group_pow (local_layer_group k mm p f) ph i) (act hh nm)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The trace on H: the norm of the action. The variables of the setting, and *)
(* a theorem "setting /\ action ==> c" applied to the two assumptions when   *)
(* the actions of two layers are among the assumptions (the layer is given). *)
(* ------------------------------------------------------------------------- *)

let kummer_setting_terms =
  [`k:A ring`; `v:A->bool`; `mm:A->bool`; `abv:A->real`; `p:num`; `z:A`;
   `J:B group`; `H:B->bool`; `t:num`; `d:B->num->A`; `rho:B->real`];;

let KUMMER_ACTION_AT_TAC ftm th ttac =
  FIRST_ASSUM(fun l ->
    if rand(rand(rator(rator(rator(concl l))))) = ftm
    then ttac(MATCH_MP th l) else failwith "KUMMER_ACTION_AT_TAC");;

let KUMMER_USE_AT_TAC ftm th ttac =
  FIRST_ASSUM(fun c -> FIRST_ASSUM(fun l ->
    if rand(rand(rator(rator(rator(concl l))))) = ftm
    then ttac(MATCH_MP th (CONJ c l)) else failwith "KUMMER_USE_AT_TAC"));;

let KUMMER_LAYER_ACTION_HOMOMORPHISM_ALT = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act
        ==> (!s. s IN group_carrier(local_layer_group k mm p f)
                 ==> act s (group_id J) = group_id J) /\
            (!s x. s IN group_carrier(local_layer_group k mm p f) /\ x IN H
                   ==> act s x IN H) /\
            (!s x y. s IN group_carrier(local_layer_group k mm p f) /\
                     x IN H /\ y IN H
                     ==> act s (group_mul J x y) =
                         group_mul J (act s x) (act s y)) /\
            (!s x y. s IN group_carrier(local_layer_group k mm p f) /\
                     x IN H /\ y IN H
                     ==> act s (group_div J x y) =
                         group_div J (act s x) (act s y)) /\
            (!s x n. s IN group_carrier(local_layer_group k mm p f) /\
                     x IN H
                     ==> act s (group_pow J x n) =
                         group_pow J (act s x) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  KUMMER_USE_TAC KUMMER_LAYER_ACTION_HOMOMORPHISM MP_TAC THEN
  MESON_TAC[]);;

let KUMMER_FIXED_STABLE = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act n.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act /\ 1 <= n
        ==> !s x. s IN group_carrier(local_layer_group k mm p f) /\
                  x IN kummer_fixed (k,mm) (p,n * f) (H,act)
                  ==> act s x IN kummer_fixed (k,mm) (p,n * f) (H,act)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   (kummer_setting_terms @ [`f:num`; `n:num`; `act:(A->A)->B->B`])
   KUMMER_LAYER_ACTION_MONO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  KUMMER_USE_AT_TAC `n * f:num` KUMMER_FIXED_COORDINATES
   (fun th -> REWRITE_TAC[th]) THEN
  MAP_EVERY X_GEN_TAC [`s:A->A`; `x:B`] THEN STRIP_TAC THEN
  KUMMER_ACTION_AT_TAC `f:num` KUMMER_LAYER_ACTION_COORDINATES
   (MP_TAC o SPECL [`s:A->A`; `x:B`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC LOCAL_LAYER_FIELD_STABLE THEN EXISTS_TAC `v:A->bool` THEN
  KUMMER_CLAUSES_TAC [0; 1; 3] THEN
  KUMMER_ACTION_AT_TAC `f:num` KUMMER_LAYER_ACTION_LE ASSUME_TAC THEN
  ASM_SIMP_TAC[]);;

let KUMMER_TRACE_FIXED = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act n ph.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act /\ 1 <= n /\
        ph IN group_carrier(local_layer_group k mm p f) /\
        (!y. y IN v ==> ring_sub k (ph y) (ring_pow k y (p EXP f)) IN mm)
        ==> !x. x IN kummer_fixed (k,mm) (p,n * f) (H,act)
                ==> local_layer_norm (k,mm) (p,f) J act ph n x IN
                    kummer_fixed (k,mm) (p,f) (H,act)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  KUMMER_CLAUSES_TAC [0; 1; 3; 8; 9] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP KUMMER_LAYER_ACTION_LE) THEN
  KUMMER_USE_TAC KUMMER_LAYER_ACTION_HOMOMORPHISM_ALT STRIP_ASSUME_TAC THEN
  KUMMER_USE_TAC KUMMER_LAYER_ACTION_COMPOSE STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL
   (kummer_setting_terms @ [`f:num`; `act:(A->A)->B->B`; `n:num`])
   KUMMER_FIXED_STABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "stab") THEN
  SUBGOAL_THEN `(x:B) IN H` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:B) IN kummer_fixed (k:A ring,mm) (p,n * f) (H,act)` THEN
    REWRITE_TAC[kummer_fixed; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. group_pow (local_layer_group (k:A ring) mm p f) ph e IN
        group_carrier(local_layer_group k mm p f)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  REWRITE_TAC[kummer_fixed; IN_ELIM_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[local_layer_norm] THEN
    MATCH_MP_TAC ABELIAN_GROUP_SUM_NUMSEG_LT_IN THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`; `n:num`;
    `ph:A->A`; `J:B group`; `H:B->bool`; `act:(A->A)->B->B`; `x:B`]
   LOCAL_LAYER_NORM_INVARIANT) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`hh:A->A`; `e:num`] THEN
  DISCH_TAC THEN
  USE_THEN "stab" (MP_TAC o SPECL
   [`group_pow (local_layer_group (k:A ring) mm p f) ph e`; `x:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[kummer_fixed; IN_ELIM_THM] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]);;

let KUMMER_TRACE_HOMOMORPHISM = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act n ph.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act /\
        ph IN group_carrier(local_layer_group k mm p f)
        ==> (!x. x IN H
                 ==> local_layer_norm (k,mm) (p,f) J act ph n x IN H) /\
            local_layer_norm (k,mm) (p,f) J act ph n (group_id J) =
            group_id J /\
            (!x y. x IN H /\ y IN H
                   ==> local_layer_norm (k,mm) (p,f) J act ph n
                         (group_mul J x y) =
                       group_mul J
                        (local_layer_norm (k,mm) (p,f) J act ph n x)
                        (local_layer_norm (k,mm) (p,f) J act ph n y)) /\
            (!x m. x IN H
                   ==> local_layer_norm (k,mm) (p,f) J act ph n
                         (group_pow J x m) =
                       group_pow J
                        (local_layer_norm (k,mm) (p,f) J act ph n x) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KUMMER_CLAUSES_TAC [8; 9] THEN
  KUMMER_USE_TAC KUMMER_LAYER_ACTION_HOMOMORPHISM_ALT STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `!e. group_pow (local_layer_group (k:A ring) mm p f) ph e IN
        group_carrier(local_layer_group k mm p f)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN H ==> y IN group_carrier J` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[local_layer_norm] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ABELIAN_GROUP_SUM_NUMSEG_LT_IN THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC GROUP_SUM_EQ_ID THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC ABELIAN_GROUP_SUM_NUMSEG_LT_MUL THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC ABELIAN_GROUP_SUM_NUMSEG_LT_POW THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The coordinates of a trace: for x of radius at most (abv lam)^i the trace *)
(* of n = m + 1 terms has radius at most (abv lam)^i, and its coordinates    *)
(* are the sums of the ph^e (d x j), e <= m, modulo (abv lam)^(2 i).         *)
(* ------------------------------------------------------------------------- *)

let LOCAL_LAYER_NORM_CLAUSES = prove
 (`(!(k:A ring) mm p f (G:B group) act ph x.
        local_layer_norm (k,mm) (p,f) G act ph 0 x = group_id G) /\
   (!(k:A ring) mm p f (G:B group) act ph n x.
        abelian_group G /\
        (!e. act (group_pow (local_layer_group k mm p f) ph e) x IN
             group_carrier G)
        ==> local_layer_norm (k,mm) (p,f) G act ph (SUC n) x =
            group_mul G
             (act (group_pow (local_layer_group k mm p f) ph n) x)
             (local_layer_norm (k,mm) (p,f) G act ph n x))`,
  REWRITE_TAC[local_layer_norm; ABELIAN_GROUP_SUM_NUMSEG_LT_0] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:B group`;
    `\e:num. (act:(A->A)->B->B)
              (group_pow (local_layer_group k mm p f) ph e) x`;
    `n:num`] ABELIAN_GROUP_SUM_NUMSEG_LT_SUC) THEN
  ASM_REWRITE_TAC[]);;

let KUMMER_TRACE_COORDINATE = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act ph x i.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act /\
        ph IN group_carrier(local_layer_group k mm p f) /\
        x IN H /\ rho x <= abv(ring_sub k z (ring_1 k)) pow i
        ==> !m. local_layer_norm (k,mm) (p,f) J act ph (SUC m) x IN H /\
                rho(local_layer_norm (k,mm) (p,f) J act ph (SUC m) x) <=
                abv(ring_sub k z (ring_1 k)) pow i /\
                !j. j < t
                    ==> abv(ring_sub k
                             (d (local_layer_norm (k,mm) (p,f) J act ph
                                   (SUC m) x) j)
                             (ring_sum k (0..m)
                               (\e. group_pow (local_layer_group k mm p f)
                                              ph e (d x j)))) <=
                        abv(ring_sub k z (ring_1 k)) pow i *
                        abv(ring_sub k z (ring_1 k)) pow i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_BASE) THEN
  KUMMER_USE_TAC KUMMER_LAYER_ACTION_HOMOMORPHISM_ALT
   (ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  KUMMER_USE_TAC KUMMER_LAYER_ACTION_COMPOSE (ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!e. group_pow (local_layer_group (k:A ring) mm p f) ph e IN
        group_carrier(local_layer_group k mm p f)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e c. c IN ring_carrier k
          ==> group_pow (local_layer_group (k:A ring) mm p f) ph e c IN
              ring_carrier k`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`e:num`; `c:A`] THEN DISCH_TAC THEN
    KUMMER_USE_TAC KUMMER_LAYER_ELEMENT
     (MP_TAC o
      SPEC `group_pow (local_layer_group (k:A ring) mm p f) ph e`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o el 1 o CONJUNCTS) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN H ==> y IN group_carrier J` ASSUME_TAC THENL
   [UNDISCH_TAC `(H:B->bool) SUBSET group_carrier J` THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. (act:(A->A)->B->B)
          (group_pow (local_layer_group k mm p f) ph e) x IN H /\
        (rho:B->real)
          (act (group_pow (local_layer_group k mm p f) ph e) x) <=
        abv(ring_sub k z (ring_1 k):A) pow i /\
        !j. j < t
            ==> (d:B->num->A)
                 (act (group_pow (local_layer_group k mm p f) ph e) x) j =
                group_pow (local_layer_group k mm p f) ph e (d x j)`
  (LABEL_TAC "ae") THENL
   [X_GEN_TAC `e:num` THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`group_pow (local_layer_group (k:A ring) mm p f) ph e`; `x:B`] o
     MATCH_MP KUMMER_LAYER_ACTION_COORDINATES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    KUMMER_USE_TAC KUMMER_LAYER_ACTION_RADIUS_LE MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:num` o
    MATCH_MP KUMMER_COORDINATES_LAMBDA_POW) THEN
  DISCH_THEN(ASSUME_TAC o el 4 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `!y:B. y IN H
          ==> &0 <= rho y /\
              !j. j < t ==> (d:B->num->A) y j IN ring_carrier k`
  (LABEL_TAC "bd") THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `y:B` o
      MATCH_MP KUMMER_COORDINATES_RADIUS_BOUNDS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   (kummer_setting_terms @
    [`(abv:A->real)(ring_sub k z (ring_1 k)) pow i`])
   KUMMER_COORDINATES_BALL_SUBGROUP) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_THEN(LABEL_TAC "ball") THEN
  INDUCT_TAC THENL
   [SUBGOAL_THEN
     `local_layer_norm (k:A ring,mm) (p,f) (J:B group) act ph (SUC 0) x = x`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[LOCAL_LAYER_NORM_CLAUSES] THEN
      REWRITE_TAC[group_pow; LOCAL_LAYER_GROUP] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    KUMMER_INST_TAC "bd" [`x:B`] THEN
    DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; group_pow; LOCAL_LAYER_GROUP;
                I_THM] THEN
    ASM_SIMP_TAC[RING_SUB_REFL] THEN
    SUBGOAL_THEN `(abv:A->real)(ring_0 k) = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_0 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))) THEN
  ABBREV_TAC
   `tm = local_layer_norm (k:A ring,mm) (p,f) (J:B group) act ph
                          (SUC m) x` THEN
  ABBREV_TAC
   `y = (act:(A->A)->B->B)
          (group_pow (local_layer_group k mm p f) ph (SUC m)) x` THEN
  SUBGOAL_THEN
   `local_layer_norm (k:A ring,mm) (p,f) (J:B group) act ph
                     (SUC(SUC m)) x =
    group_mul J y tm`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `mm:A->bool`; `p:num`; `f:num`; `J:B group`;
      `act:(A->A)->B->B`; `ph:A->A`; `SUC m`; `x:B`]
     (CONJUNCT2 LOCAL_LAYER_NORM_CLAUSES)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    USE_THEN "ae" (MP_TAC o SPEC `e:num`) THEN SIMP_TAC[];
    ALL_TAC] THEN
  KUMMER_INST_TAC "ae" [`SUC m`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yc"))) THEN
  SUBGOAL_THEN
   `group_mul J (y:B) tm IN
    {u | u IN H /\ rho u <= (abv:A->real)(ring_sub k z (ring_1 k)) pow i}`
  MP_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  KUMMER_INST_TAC "bd" [`x:B`] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  KUMMER_INST_TAC "bd" [`tm:B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `j:num`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  KUMMER_INST_TAC "bd" [`y:B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `j:num`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  KUMMER_INST_TAC "bd" [`group_mul J (y:B) tm`] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  REMOVE_THEN "yc" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!e. group_pow (local_layer_group (k:A ring) mm p f) ph e
          ((d:B->num->A) x j) IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k (0..SUC m)
      (\e. group_pow (local_layer_group (k:A ring) mm p f) ph e
             ((d:B->num->A) x j)) =
    ring_add k
     (ring_sum k (0..m)
       (\e. group_pow (local_layer_group k mm p f) ph e (d x j)))
     (d (y:B) j)`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; LE_0] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `sm:A = ring_sum k (0..m)
            (\e. group_pow (local_layer_group (k:A ring) mm p f) ph e
                   ((d:B->num->A) x j))` THEN
  SUBGOAL_THEN `(sm:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "sm" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((d:B->num->A) (group_mul J y tm) j)
               (ring_add k sm (d y j)) =
    ring_add k
     (ring_sub k (d (group_mul J y tm) j)
                 (ring_add k (d y j) (d tm j)))
     (ring_sub k (d tm j) sm)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `da IN ring_carrier r /\ ya IN ring_carrier r /\
      ta IN ring_carrier r /\ sa IN ring_carrier r
      ==> ring_sub r da (ring_add r sa ya):A =
          ring_add r (ring_sub r da (ring_add r ya ta))
                     (ring_sub r ta sa)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_BOUND THEN
  ASM_SIMP_TAC[RING_SUB; RING_ADD] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(rho:B->real) y * rho tm` THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`y:B`; `tm:B`; `j:num`] o
      MATCH_MP KUMMER_COORDINATES_ADD) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The trace step: a point of the level i of the layer f is the trace of a   *)
(* point fixed by G_(p f) times a point of the level i + 1 (the trace of the *)
(* residue fields is onto, and the coordinates of a trace are the traces of  *)
(* the coordinates modulo lam^(2 i)).                                        *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_IDEAL_MUL = prove
 (`!(k:A ring) v mm a c.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) mm /\
        a IN mm /\ c IN v
        ==> ring_mul k a c IN mm`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `mm:A->bool`; `a:A`;
                 `c:A`] IN_RING_IDEAL_RMUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]);;

let KUMMER_LEVEL_TRACE_STEP = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act ph i y.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act /\
        ph IN group_carrier(local_layer_group k mm p f) /\
        (!c. c IN v ==> ring_sub k (ph c) (ring_pow k c (p EXP f)) IN mm) /\
        1 <= i /\
        y IN kummer_level (k,mm,abv) (p,z,f) (H,rho,act) i
        ==> ?x y'. x IN kummer_fixed (k,mm) (p,p * f) (H,act) /\
                   y' IN kummer_level (k,mm,abv) (p,z,f) (H,rho,act)
                                      (i + 1) /\
                   y = group_mul J
                        (local_layer_norm (k,mm) (p,f) J act ph p x) y'`,
  let lemma = prove
   (`!(r:real) i.
        &0 < r /\ r < &1 /\ 1 <= i
        ==> r pow i * r pow i <= r pow (i + 1) /\
            &0 <= r pow (i + 1) /\
            !a. &0 <= a /\ a <= r ==> r pow i * a <= r pow (i + 1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
    SUBGOAL_THEN `&0 <= (r:real) pow i /\ r pow i <= r`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
      MP_TAC(ISPECL [`i:num`; `1`; `r:real`] REAL_POW_MONO_INV) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_1];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_BASE) THEN
  FIRST_ASSUM(fun th ->
    let l = MATCH_MP KUMMER_COORDINATES_LAMBDA th in
    ASSUME_TAC(CONJUNCT1 l) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 l))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP KUMMER_LAYER_ACTION_LE) THEN
  SUBGOAL_THEN `1 <= p /\ SUC(p - 1) = p` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_IMP_NZ) THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  KUMMER_USE_TAC KUMMER_FIXED_SUBGROUP STRIP_ASSUME_TAC THEN
  KUMMER_USE_TAC KUMMER_LEVEL_SUBGROUP
   (STRIP_ASSUME_TAC o SPEC `i:num`) THEN
  KUMMER_USE_TAC KUMMER_LAYER_FIELD
   (fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
              LABEL_TAC "fm" (last(CONJUNCTS th))) THEN
  KUMMER_USE_TAC KUMMER_LEVEL_COORDINATES (fun th ->
    MP_TAC(fst(EQ_IMP_RULE(SPECL [`y:B`; `i:num`] th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `cf:num->A` (LABEL_TAC "cf")) THEN
  SUBGOAL_THEN
   `!j. j < t
        ==> ?c. c IN v /\ c IN local_layer_field k mm p (p * f) /\
                ring_sub k
                 (ring_sum k (0..p-1)
                   (\e. group_pow (local_layer_group (k:A ring) mm p f)
                                  ph e c))
                 (cf j) IN mm`
  MP_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC LOCAL_LAYER_TRACE_SURJECTIVE THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "cf" (MP_TAC o SPEC `j:num`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `cg:num->A` (LABEL_TAC "cg")) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `z:A`] LOCAL_LAYER_LAMBDA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  SUBGOAL_THEN
   `ring_pow k (ring_sub k z (ring_1 k)) i:A IN mm` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `1 <= i` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:num` o
    MATCH_MP KUMMER_COORDINATES_LAMBDA_POW) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "lp" (el 3 (CONJUNCTS th))) THEN
  FIRST_ASSUM(MP_TAC o
    SPEC `\j:num. ring_mul k (ring_pow k (ring_sub k z (ring_1 k)) i)
                             ((cg:num->A) j)` o
    MATCH_MP KUMMER_COORDINATES_SURJECTIVE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC VALUATION_SUBRING_IDEAL_MUL THEN
    EXISTS_TAC `v:A->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xd"))) THEN
  MP_TAC(ISPECL
   (kummer_setting_terms @ [`f:num`; `p:num`; `act:(A->A)->B->B`])
   KUMMER_LAYER_ACTION_MONO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  KUMMER_USE_AT_TAC `p * f:num` KUMMER_LAYER_FIELD
   (fun th -> LABEL_TAC "f2" (CONJUNCT1 th) THEN
              LABEL_TAC "l2" (CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  SUBGOAL_THEN `(x:B) IN kummer_fixed (k:A ring,mm) (p,p * f) (H,act)`
  ASSUME_TAC THENL
   [KUMMER_USE_AT_TAC `p * f:num` KUMMER_FIXED_COORDINATES
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    KUMMER_INST_TAC "xd" [`j:num`] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC IN_SUBFIELD_MUL THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rho:B->real) x <= abv(ring_sub k z (ring_1 k):A) pow i`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP KUMMER_COORDINATES_RADIUS_POW th]) THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    EXISTS_TAC `(cg:num->A) j` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   (kummer_setting_terms @
    [`f:num`; `act:(A->A)->B->B`; `ph:A->A`; `x:B`; `i:num`])
   KUMMER_TRACE_COORDINATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `p - 1`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   (kummer_setting_terms @
    [`f:num`; `act:(A->A)->B->B`; `p:num`; `ph:A->A`])
   KUMMER_TRACE_FIXED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `tr = local_layer_norm (k:A ring,mm) (p,f) (J:B group) act ph p x` THEN
  DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tc"))) THEN
  SUBGOAL_THEN `!u:B. u IN H ==> u IN group_carrier J` ASSUME_TAC THENL
   [UNDISCH_TAC `(H:B->bool) SUBSET group_carrier J` THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`x:B`; `group_div J (y:B) tr`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABELIAN_GROUP_MUL_DIV_CANCEL THEN
    ASM_SIMP_TAC[]] THEN
  REWRITE_TAC[kummer_level; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[] THEN
    KUMMER_SUBSET_TAC
     `kummer_level (k:A ring,mm,abv) (p,z,f) (H:B->bool,rho,act) i SUBSET
      kummer_fixed (k,mm) (p,f) (H,act)`;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP KUMMER_COORDINATES_METRIC th]) THEN
  MP_TAC(ISPECL [`(abv:A->real)(ring_sub k z (ring_1 k))`; `i:num`]
    lemma) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rl"))) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  KUMMER_INST_TAC "cf" [`j:num`] THEN STRIP_TAC THEN
  KUMMER_INST_TAC "cg" [`j:num`] THEN STRIP_TAC THEN
  KUMMER_INST_TAC "xd" [`j:num`] THEN DISCH_TAC THEN
  KUMMER_INST_TAC "tc" [`j:num`] THEN DISCH_TAC THEN
  ABBREV_TAC `lmi:A = ring_pow k (ring_sub k z (ring_1 k)) i` THEN
  ABBREV_TAC
   `sg:A = ring_sum k (0..p-1)
            (\e. group_pow (local_layer_group (k:A ring) mm p f) ph e
                   ((cg:num->A) j))` THEN
  SUBGOAL_THEN
   `(sg:A) IN local_layer_field k mm p f /\ sg IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "sg" THEN REWRITE_TAC[RING_SUM] THEN
    MATCH_MP_TAC LOCAL_LAYER_TRACE_IN THEN EXISTS_TAC `v:A->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(cf:num->A) j IN ring_carrier k /\ (cg:num->A) j IN ring_carrier k /\
    (d:B->num->A) tr j IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [KUMMER_SUBSET_TAC `(v:A->bool) SUBSET ring_carrier k`;
      KUMMER_SUBSET_TAC `(v:A->bool) SUBSET ring_carrier k`;
      FIRST_ASSUM(MP_TAC o SPEC `tr:B` o
        MATCH_MP KUMMER_COORDINATES_RADIUS_BOUNDS) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. group_pow (local_layer_group (k:A ring) mm p f) ph e
          (ring_mul k lmi ((cg:num->A) j)) =
        ring_mul k lmi (group_pow (local_layer_group k mm p f) ph e (cg j)) /\
        group_pow (local_layer_group k mm p f) ph e (cg j) IN ring_carrier k`
  (LABEL_TAC "pe") THENL
   [X_GEN_TAC `e:num` THEN
    KUMMER_USE_AT_TAC `f:num` KUMMER_LAYER_ELEMENT
     (MP_TAC o
      SPEC `group_pow (local_layer_group (k:A ring) mm p f) ph e`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(el 1 (CONJUNCTS th)) THEN
      MP_TAC(SPECL [`lmi:A`; `(cg:num->A) j`]
        (MATCH_MP RING_HOMOMORPHISM_MUL (el 0 (CONJUNCTS th)))) THEN
      MP_TAC(SPEC `i:num` (el 7 (CONJUNCTS th)))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k (0..p-1)
      (\e. group_pow (local_layer_group (k:A ring) mm p f) ph e
             (ring_mul k lmi ((cg:num->A) j))) =
    ring_mul k lmi sg`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "sg" THEN
    MATCH_MP_TAC RING_SUM_LMUL THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG];
    ALL_TAC] THEN
  USE_THEN "fm" (MP_TAC o SPEC `ring_sub k sg ((cf:num->A) j)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBFIELD_SUB THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
   [KUMMER_SUBSET_TAC `(v:A->bool) SUBSET ring_carrier k`; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= (abv:A->real)(ring_sub k sg (cf (j:num))) /\
    abv(ring_sub k sg (cf j)) <= abv(ring_sub k z (ring_1 k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      FIRST_ASSUM(MP_TAC o SPEC `b:A` o CONJUNCT1 o
        MATCH_MP KUMMER_COORDINATES_VALUATION) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  UNDISCH_THEN
   `ring_sub k sg ((cf:num->A) j) =
    ring_mul k (ring_sub k z (ring_1 k)) b` (K ALL_TAC) THEN
  REMOVE_THEN "rl" (MP_TAC o
    SPEC `(abv:A->real)(ring_sub k sg ((cf:num->A) j))`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_mul k lmi ((cf:num->A) j)) ((d:B->num->A) tr j) =
    ring_neg k
     (ring_add k (ring_sub k (d tr j) (ring_mul k lmi sg))
                 (ring_mul k lmi (ring_sub k sg (cf j))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ta IN ring_carrier r /\ la IN ring_carrier r /\
      sa IN ring_carrier r /\ ca IN ring_carrier r
      ==> ring_sub r (ring_mul r la ca) ta:A =
          ring_neg r
           (ring_add r (ring_sub r ta (ring_mul r la sa))
                       (ring_mul r la (ring_sub r sa ca)))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((d:B->num->A) tr j) (ring_mul k lmi sg) IN ring_carrier k /\
    ring_mul k lmi (ring_sub k sg ((cf:num->A) j)) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    REPEAT((MATCH_MP_TAC RING_SUB ORELSE MATCH_MP_TAC RING_MUL) THEN
           CONJ_TAC) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(abv:A->real)
     (ring_neg k
       (ring_add k (ring_sub k ((d:B->num->A) tr j) (ring_mul k lmi sg))
                   (ring_mul k lmi (ring_sub k sg ((cf:num->A) j))))) =
    abv(ring_add k (ring_sub k (d tr j) (ring_mul k lmi sg))
                   (ring_mul k lmi (ring_sub k sg (cf j))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_NEG THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_BOUND THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `(abv:A->real)(ring_sub k z (ring_1 k)) pow i *
      abv(ring_sub k z (ring_1 k)) pow i` THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    UNDISCH_TAC
     `(abv:A->real)
       (ring_sub k ((d:B->num->A) tr j)
         (ring_sum k (0..p-1)
           (\e. group_pow (local_layer_group (k:A ring) mm p f) ph e
                  (ring_mul k lmi ((cg:num->A) j))))) <=
      abv(ring_sub k z (ring_1 k)) pow i *
      abv(ring_sub k z (ring_1 k)) pow i` THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `(abv:A->real)(ring_mul k lmi (ring_sub k sg ((cf:num->A) j))) =
      abv(ring_sub k z (ring_1 k)) pow i * abv(ring_sub k sg (cf j))`
    SUBST1_TAC THENL
     [REMOVE_THEN "lp" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC ABSOLUTE_VALUE_MUL THEN REPEAT CONJ_TAC THEN
      TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC RING_SUB THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The decomposition: a point fixed by G_f is the trace of a point fixed by  *)
(* G_(p f) times the p-th power of a point fixed by G_f (the trace step up   *)
(* to the level p + 1, which consists of the p-th powers of the level 2).    *)
(* ------------------------------------------------------------------------- *)

let KUMMER_FIXED_TRACE_LEVEL = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act ph.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act /\
        ph IN group_carrier(local_layer_group k mm p f) /\
        (!c. c IN v ==> ring_sub k (ph c) (ring_pow k c (p EXP f)) IN mm)
        ==> !m y. y IN kummer_fixed (k,mm) (p,f) (H,act)
                  ==> ?x y'. x IN kummer_fixed (k,mm) (p,p * f) (H,act) /\
                             y' IN kummer_level (k,mm,abv) (p,z,f)
                                                (H,rho,act) (1 + m) /\
                             y = group_mul J
                                  (local_layer_norm (k,mm) (p,f) J act ph
                                                    p x) y'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  KUMMER_CLAUSES_TAC [1; 8; 9] THEN
  SUBGOAL_THEN `1 <= p` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_IMP_NZ) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!u:B. u IN H ==> u IN group_carrier J` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  KUMMER_USE_TAC KUMMER_FIXED_SUBGROUP
   (fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
              LABEL_TAC "h1" (REWRITE_RULE[SUBSET] (CONJUNCT2 th))) THEN
  KUMMER_USE_TAC KUMMER_LEVEL_SUBGROUP
   (LABEL_TAC "lev" o REWRITE_RULE[SUBSET]) THEN
  KUMMER_USE_TAC KUMMER_LEVEL_1 ASSUME_TAC THEN
  MP_TAC(ISPECL
   (kummer_setting_terms @
    [`f:num`; `act:(A->A)->B->B`; `p:num`; `ph:A->A`])
   KUMMER_TRACE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "trh")
   (CONJUNCTS_THEN2 (LABEL_TAC "tri")
     (CONJUNCTS_THEN2 (LABEL_TAC "trm") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL
   (kummer_setting_terms @ [`f:num`; `p:num`; `act:(A->A)->B->B`])
   KUMMER_LAYER_ACTION_MONO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  KUMMER_USE_AT_TAC `p * f:num` KUMMER_FIXED_SUBGROUP
   (fun th -> LABEL_TAC "s2" (CONJUNCT1 th) THEN
              LABEL_TAC "h2" (REWRITE_RULE[SUBSET] (CONJUNCT2 th))) THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`group_id J:B`; `y:B`] THEN
    REWRITE_TAC[ADD_CLAUSES] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_LID THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      USE_THEN "h1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ih") THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:B` (X_CHOOSE_THEN `y1:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MP_TAC(ISPECL
   (kummer_setting_terms @
    [`f:num`; `act:(A->A)->B->B`; `ph:A->A`; `1 + m`; `y1:B`])
   KUMMER_LEVEL_TRACE_STEP) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= 1 + m`] THEN
  DISCH_THEN(X_CHOOSE_THEN `x2:B` (X_CHOOSE_THEN `y2:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  SUBGOAL_THEN `(x1:B) IN H /\ (x2:B) IN H /\ (y2:B) IN H`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "h2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "h2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "lev" (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
                      SPEC `(1 + m) + 1`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`group_mul J (x1:B) x2`; `y2:B`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC
     `(y2:B) IN kummer_level (k:A ring,mm,abv) (p,z,f) (H,rho,act)
                             ((1 + m) + 1)` THEN
    REWRITE_TAC[ARITH_RULE `(1 + m) + 1 = 1 + SUC m`];
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
    ASM_SIMP_TAC[]]);;

let KUMMER_FIXED_TRACE_DECOMPOSITION = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act ph y.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act /\
        ph IN group_carrier(local_layer_group k mm p f) /\
        (!c. c IN v ==> ring_sub k (ph c) (ring_pow k c (p EXP f)) IN mm) /\
        y IN kummer_fixed (k,mm) (p,f) (H,act)
        ==> ?x w. x IN kummer_fixed (k,mm) (p,p * f) (H,act) /\
                  w IN kummer_fixed (k,mm) (p,f) (H,act) /\
                  y = group_mul J
                       (local_layer_norm (k,mm) (p,f) J act ph p x)
                       (group_pow J w p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   (kummer_setting_terms @ [`f:num`; `act:(A->A)->B->B`; `ph:A->A`])
   KUMMER_FIXED_TRACE_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`p:num`; `y:B`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y':B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))) THEN
  KUMMER_USE_TAC KUMMER_LEVEL_POW (fun th ->
    REWRITE_TAC[ARITH_RULE `1 + p = p + 1`; GSYM th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`x:B`; `w:B`] THEN ASM_REWRITE_TAC[] THEN
  KUMMER_USE_TAC KUMMER_LEVEL_SUBGROUP
   (MP_TAC o CONJUNCT1 o CONJUNCT2 o SPEC `2`) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The coordinates of the elements killed by p: an isomorphism io of the     *)
(* group of the elements of H killed by p with the t-tuples of p-th roots of *)
(* 1 of k. The values of io lie in k (by the count: there are p^t tuples and *)
(* p^t elements), io is injective, and it turns products into products.      *)
(* ------------------------------------------------------------------------- *)

let kummer_root_coordinates = new_definition
 `kummer_root_coordinates (k:A ring) (p:num) (J:B group,H:B->bool) (t:num)
        (io:B->num->A) <=>
   (!u j. u IN H /\ group_pow J u p = group_id J /\ j < t
          ==> ring_pow k (io u j) p = ring_1 k) /\
   (!u u' j. u IN H /\ group_pow J u p = group_id J /\
             u' IN H /\ group_pow J u' p = group_id J /\ j < t
             ==> io (group_mul J u u') j = ring_mul k (io u j) (io u' j)) /\
   (!c. (!j. j < t
             ==> c j IN ring_carrier k /\ ring_pow k (c j) p = ring_1 k)
        ==> ?!u. u IN H /\ group_pow J u p = group_id J /\
                 !j. j < t ==> io u j = c j)`;;

let RING_ROOT_OF_UNITY_NONZERO = prove
 (`!(r:A ring) a n.
        ~(ring_1 r = ring_0 r) /\ ~(n = 0) /\ ring_pow r a n = ring_1 r
        ==> ~(a = ring_0 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `ring_pow r (ring_0 r:A) n = ring_1 r` THEN
  ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[]);;

let KUMMER_TORSION_SUBGROUP = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho)
        ==> {u | u IN H /\ group_pow J u p = group_id J} subgroup_of J /\
            FINITE {u | u IN H /\ group_pow J u p = group_id J} /\
            CARD {u | u IN H /\ group_pow J u p = group_id J} = p EXP t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN KUMMER_CLAUSES_TAC [8; 9; 19] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [HAS_SIZE]) THEN
    SIMP_TAC[]] THEN
  SUBGOAL_THEN `!y:B. y IN H ==> y IN group_carrier J` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM; GROUP_POW_ID] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `u:B` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GSYM GROUP_INV_POW; GROUP_INV_ID]];
    MAP_EVERY X_GEN_TAC [`u:B`; `u':B`] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_MUL_LID; GROUP_ID]]]);;

let KUMMER_ROOT_COORDINATES_CARRIER = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho io.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_root_coordinates k p (J,H) t io
        ==> !u j. u IN H /\ group_pow J u p = group_id J /\ j < t
                  ==> io u j IN ring_carrier k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_TORSION_SUBGROUP) THEN
  KUMMER_CLAUSES_TAC [0; 1; 3] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`]
    LOCAL_PLACE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `{c:num->A | (!j. j < t ==> c j IN ring_carrier k /\
                             ring_pow k (c j) p = ring_1 k) /\
                (!j. ~(j < t) ==> c j = ring_1 k)} HAS_SIZE p EXP t`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`ring_1 k:A`; `p:num`;
      `{a:A | a IN ring_carrier k /\ ring_pow k a p = ring_1 k}`;
      `t:num`; `{j:num | j < t}`] HAS_SIZE_FUNSPACE) THEN
    ASM_REWRITE_TAC[HAS_SIZE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `tup = {c:num->A | (!j. j < t ==> c j IN ring_carrier k /\
                                   ring_pow k (c j) p = ring_1 k) /\
                      (!j. ~(j < t) ==> c j = ring_1 k)}` THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  ABBREV_TAC `tor = {u:B | u IN H /\ group_pow J u p = group_id J}` THEN
  FIRST_X_ASSUM(LABEL_TAC "io3" o last o CONJUNCTS o
    GEN_REWRITE_RULE I [kummer_root_coordinates]) THEN
  SUBGOAL_THEN
   `!c:num->A. c IN tup
               ==> ?u:B. u IN tor /\ !j. j < t ==> io u j = c j`
  MP_TAC THENL
   [X_GEN_TAC `c:num->A` THEN EXPAND_TAC "tup" THEN EXPAND_TAC "tor" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    REMOVE_THEN "io3" (MP_TAC o SPEC `c:num->A`) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM; GSYM CONJ_ASSOC] THEN SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `fu:(num->A)->B` (LABEL_TAC "fu")) THEN
  SUBGOAL_THEN `IMAGE (fu:(num->A)->B) tup = tor` (LABEL_TAC "onto") THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`fu:(num->A)->B`; `tup:(num->A)->bool`]
      CARD_IMAGE_INJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY X_GEN_TAC [`c:num->A`; `c':num->A`] THEN STRIP_TAC THEN
    KUMMER_INST_TAC "fu" [`c:num->A`] THEN
    DISCH_THEN(LABEL_TAC "c1" o CONJUNCT2) THEN
    KUMMER_INST_TAC "fu" [`c':num->A`] THEN
    DISCH_THEN(LABEL_TAC "c2" o CONJUNCT2) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
    ASM_CASES_TAC `j < t` THENL
     [REMOVE_THEN "c1" (MP_TAC o SPEC `j:num`) THEN
      REMOVE_THEN "c2" (MP_TAC o SPEC `j:num`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      MAP_EVERY UNDISCH_TAC
       [`(c:num->A) IN tup`; `(c':num->A) IN tup`] THEN
      EXPAND_TAC "tup" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u:B`; `j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:B) IN IMAGE (fu:(num->A)->B) tup` MP_TAC THENL
   [REMOVE_THEN "onto" SUBST1_TAC THEN EXPAND_TAC "tor" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  KUMMER_INST_TAC "fu" [`c:num->A`] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `(c:num->A) IN tup` THEN EXPAND_TAC "tup" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT1) THEN ASM_SIMP_TAC[]);;

let KUMMER_ROOT_COORDINATES = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho io.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_root_coordinates k p (J,H) t io
        ==> (!u j. u IN H /\ group_pow J u p = group_id J /\ j < t
                   ==> io u j IN ring_carrier k /\
                       ring_pow k (io u j) p = ring_1 k) /\
            (!u u' j. u IN H /\ group_pow J u p = group_id J /\
                      u' IN H /\ group_pow J u' p = group_id J /\ j < t
                      ==> io (group_mul J u u') j =
                          ring_mul k (io u j) (io u' j)) /\
            (!u u'. u IN H /\ group_pow J u p = group_id J /\
                    u' IN H /\ group_pow J u' p = group_id J /\
                    (!j. j < t ==> io u j = io u' j)
                    ==> u = u') /\
            (!j. j < t ==> io (group_id J) j = ring_1 k)`,
  let lemma = prove
   (`!f a:A. field f /\ a IN ring_carrier f /\ ~(a = ring_0 f) /\
             a = ring_mul f a a
             ==> a = ring_1 f`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL (kummer_setting_terms @ [`io:B->num->A`])
    KUMMER_ROOT_COORDINATES_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "car") THEN
  FIRST_X_ASSUM(fun th ->
    let l = CONJUNCTS(GEN_REWRITE_RULE I [kummer_root_coordinates] th) in
    LABEL_TAC "i1" (el 0 l) THEN LABEL_TAC "i2" (el 1 l) THEN
    LABEL_TAC "i3" (el 2 l)) THEN
  MATCH_MP_TAC(TAUT
   `a /\ b /\ (a ==> c) /\ (a /\ b ==> d) ==> a /\ b /\ c /\ d`) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "car" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "i1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    USE_THEN "i2" ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "a") THEN
    MAP_EVERY X_GEN_TAC [`u:B`; `u':B`] THEN STRIP_TAC THEN
    REMOVE_THEN "i3" (MP_TAC o SPEC `(io:B->num->A) u'`) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN USE_THEN "a" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a") (LABEL_TAC "b")) THEN
  MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC)) ["i1"; "i2"; "i3"; "car"] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_BASE) THEN
  SUBGOAL_THEN `group_id J:B IN H` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "b" (MP_TAC o
    SPECL [`group_id J:B`; `group_id J:B`; `j:num`]) THEN
  REMOVE_THEN "a" (MP_TAC o SPECL [`group_id J:B`; `j:num`]) THEN
  SUBGOAL_THEN `group_mul J (group_id J) (group_id J):B = group_id J`
  SUBST1_TAC THENL [SIMP_TAC[GROUP_MUL_LID; GROUP_ID]; ALL_TAC] THEN
  ASM_REWRITE_TAC[GROUP_POW_ID] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_ROOT_OF_UNITY_NONZERO THEN EXISTS_TAC `p:num` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PRIME_IMP_NZ THEN
      ASM_REWRITE_TAC[];
      ACCEPT_TAC th]));;

let KUMMER_ROOT_COORDINATES_SUM = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho io (u:num->B) j n.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_root_coordinates k p (J,H) t io /\ j < t /\
        (!e. u e IN H /\ group_pow J (u e) p = group_id J)
        ==> group_sum J {e | e < n} u IN H /\
            group_pow J (group_sum J {e | e < n} u) p = group_id J /\
            io (group_sum J {e | e < n} u) j =
            group_sum (unit_group k) {e | e < n} (\e. io (u e) j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL (kummer_setting_terms @ [`io:B->num->A`])
    KUMMER_ROOT_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "r1" (el 0 l) THEN LABEL_TAC "r2" (el 1 l) THEN
    LABEL_TAC "r4" (el 3 l)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_BASE) THEN
  SUBGOAL_THEN `!y:B. y IN H ==> y IN group_carrier J` ASSUME_TAC THENL
   [UNDISCH_TAC `(H:B->bool) SUBSET group_carrier J` THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN H /\ group_pow J y p = group_id J
          ==> ring_unit k ((io:B->num->A) y j)`
  (LABEL_TAC "ru") THENL
   [X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    KUMMER_INST_TAC "r1" [`y:B`; `j:num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN
    MATCH_MP_TAC RING_ROOT_OF_UNITY_NONZERO THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PRIME_IMP_NZ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[ABELIAN_GROUP_SUM_NUMSEG_LT_0; GROUP_POW_ID; UNIT_GROUP] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
      USE_THEN "r4" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`J:B group`; `u:num->B`; `n:num`]
    ABELIAN_GROUP_SUM_NUMSEG_LT_SUC) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`unit_group (k:A ring)`; `\e:num. (io:B->num->A) (u e) j`; `n:num`]
   ABELIAN_GROUP_SUM_NUMSEG_LT_SUC) THEN
  REWRITE_TAC[ABELIAN_UNIT_GROUP; UNIT_GROUP; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [GEN_TAC THEN USE_THEN "ru" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_MUL_LID; GROUP_ID];
    KUMMER_INST_TAC "r2"
     [`(u:num->B) n`; `group_sum J {e | e < n} (u:num->B)`; `j:num`] THEN
    TRY(DISCH_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Kummer cocycle of a point w of H with w^p fixed by G_f: the quotients *)
(* act s w / w are killed by p and multiplicative in s; their coordinates    *)
(* are characters of G_f with values in the p-th roots of 1 and with open    *)
(* kernel (s fixes w as soon as it fixes the t coordinates of w).            *)
(* ------------------------------------------------------------------------- *)

let KUMMER_COCYCLE = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act w.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act /\
        w IN H /\ group_pow J w p IN kummer_fixed (k,mm) (p,f) (H,act)
        ==> (!s. s IN group_carrier(local_layer_group k mm p f)
                 ==> group_div J (act s w) w IN H /\
                     group_pow J (group_div J (act s w) w) p = group_id J) /\
            (!s s'. s IN group_carrier(local_layer_group k mm p f) /\
                    s' IN group_carrier(local_layer_group k mm p f)
                    ==> group_div J (act (s o s') w) w =
                        group_mul J (group_div J (act s w) w)
                                    (group_div J (act s' w) w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KUMMER_CLAUSES_TAC [8; 9] THEN
  SUBGOAL_THEN `!y:B. y IN H ==> y IN group_carrier J` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  KUMMER_USE_TAC KUMMER_LAYER_ACTION_HOMOMORPHISM_ALT (fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "hc" (el 1 l) THEN LABEL_TAC "hd" (el 3 l) THEN
    LABEL_TAC "hp" (el 4 l)) THEN
  KUMMER_USE_TAC KUMMER_LAYER_ACTION_COMPOSE (LABEL_TAC "co" o CONJUNCT1) THEN
  FIRST_ASSUM(LABEL_TAC "to" o MATCH_MP KUMMER_LAYER_ACTION_TORSION) THEN
  UNDISCH_TAC
   `group_pow J (w:B) p IN kummer_fixed (k:A ring,mm) (p,f) (H,act)` THEN
  REWRITE_TAC[kummer_fixed; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fx")) THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(local_layer_group (k:A ring) mm p f)
        ==> (act:(A->A)->B->B) s w IN H /\
            group_div J (act s w) w IN H /\
            group_pow J (group_div J (act s w) w) p = group_id J`
  (LABEL_TAC "c1") THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(act:(A->A)->B->B) s w IN H` ASSUME_TAC THENL
     [USE_THEN "hc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_div] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_INV; GSYM GROUP_INV_POW] THEN
    KUMMER_INST_TAC "hp" [`s:A->A`; `w:B`; `p:num`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    KUMMER_INST_TAC "fx" [`s:A->A`] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC GROUP_MUL_RINV THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    REMOVE_THEN "c1" (MP_TAC o SPEC `s:A->A`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:A->A`; `s':A->A`] THEN STRIP_TAC THEN
  REMOVE_THEN "c1" (fun th ->
    MP_TAC(SPEC `s':A->A` th) THEN MP_TAC(SPEC `s:A->A` th)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  KUMMER_INST_TAC "co" [`s:A->A`; `s':A->A`; `w:B`] THEN
  DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `a1 = (act:(A->A)->B->B) s w` THEN
  ABBREV_TAC `a2 = (act:(A->A)->B->B) s' w` THEN
  SUBGOAL_THEN `(act:(A->A)->B->B) s a2 IN H` ASSUME_TAC THENL
   [USE_THEN "hc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `a3 = (act:(A->A)->B->B) s a2` THEN
  SUBGOAL_THEN `group_div J (a3:B) a1 = group_div J a2 w` ASSUME_TAC THENL
   [KUMMER_INST_TAC "hd" [`s:A->A`; `a2:B`; `w:B`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "to" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div J (a3:B) w =
    group_mul J (group_div J a3 a1) (group_div J a1 w)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(GROUP_RULE
     `group_div G x z:B =
      group_mul G (group_div G x y) (group_div G y z)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
  ASM_SIMP_TAC[]);;

let KUMMER_CHARACTER = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act io w j.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act /\
        kummer_root_coordinates k p (J,H) t io /\
        w IN H /\ group_pow J w p IN kummer_fixed (k,mm) (p,f) (H,act) /\
        j < t
        ==> (!s. s IN group_carrier(local_layer_group k mm p f)
                 ==> io (group_div J (act s w) w) j IN ring_carrier k /\
                     ring_pow k (io (group_div J (act s w) w) j) p =
                     ring_1 k) /\
            (!s s'. s IN group_carrier(local_layer_group k mm p f) /\
                    s' IN group_carrier(local_layer_group k mm p f)
                    ==> io (group_div J (act (s o s') w) w) j =
                        ring_mul k (io (group_div J (act s w) w) j)
                                   (io (group_div J (act s' w) w) j)) /\
            krull_open_in k (group_carrier(local_layer_group k mm p f))
              {s | s IN group_carrier(local_layer_group k mm p f) /\
                   io (group_div J (act s w) w) j = ring_1 k}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN KUMMER_CLAUSES_TAC [9] THEN
  SUBGOAL_THEN `!y:B. y IN H ==> y IN group_carrier J` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   (kummer_setting_terms @ [`f:num`; `act:(A->A)->B->B`; `w:B`])
   KUMMER_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2")) THEN
  MP_TAC(ISPECL (kummer_setting_terms @ [`io:B->num->A`])
    KUMMER_ROOT_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "r1" (el 0 l) THEN LABEL_TAC "r2" (el 1 l) THEN
    LABEL_TAC "r4" (el 3 l)) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    USE_THEN "r1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "c1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`s:A->A`; `s':A->A`] THEN STRIP_TAC THEN
    KUMMER_INST_TAC "c1" [`s:A->A`] THEN STRIP_TAC THEN
    KUMMER_INST_TAC "c1" [`s':A->A`] THEN STRIP_TAC THEN
    KUMMER_INST_TAC "c2" [`s:A->A`; `s':A->A`] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "r2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[krull_open_in] THEN
  EXISTS_TAC `IMAGE ((d:B->num->A) w) {i | i < t}` THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `w:B` o
      MATCH_MP KUMMER_COORDINATES_RADIUS_BOUNDS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s:A->A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(act:(A->A)->B->B) s w = w` SUBST1_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP KUMMER_COORDINATES_INJECTIVE) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`s:A->A`; `w:B`] o
      MATCH_MP KUMMER_LAYER_ACTION_COORDINATES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_DIV_REFL] THEN USE_THEN "r4" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Kummer generators over a layer. The facts on an element of G_f and on a   *)
(* unit of the layer; b^p lies in the layer when all s b / b are p-th roots  *)
(* of 1; two generators whose p-th powers differ by the p-th power of a unit *)
(* of the layer have the same character s |-> s b / b.                       *)
(* ------------------------------------------------------------------------- *)

let LOCAL_LAYER_PLACE_TAC =
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`]
    LOCAL_PLACE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

let LOCAL_LAYER_GROUP_FIELD_MAP = prove
 (`!(k:A ring) v mm p f s.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,mm) p /\
        s IN group_carrier(local_layer_group k mm p f)
        ==> ring_homomorphism (k,k) s /\
            (!x. x IN ring_carrier k ==> s x IN ring_carrier k) /\
            (!x. x IN local_layer_field k mm p f ==> s x = x) /\
            (!x. x IN ring_carrier k /\ ring_pow k x p = ring_1 k
                 ==> s x = x) /\
            (!x. ring_unit k x ==> ring_unit k (s x)) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> s (ring_mul k x y) = ring_mul k (s x) (s y)) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> s (ring_div k x y) = ring_div k (s x) (s y)) /\
            (!x n. x IN ring_carrier k
                   ==> s (ring_pow k x n) = ring_pow k (s x) n) /\
            s (ring_1 k) = ring_1 k /\
            (!x. ring_unit (subring_generated k v) x
                 ==> ring_unit (subring_generated k v) (s x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_LAYER_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `s:A->A`] LOCAL_LAYER_GROUP_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[local_layer_field; IN_FIXED_FIELD] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                   `s:A->A`] LOCAL_LAYER_GROUP_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_MUL);
    MATCH_MP_TAC FIELD_HOMOMORPHISM_DIV THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_POW);
    UNDISCH_TAC `ring_homomorphism (k,k) (s:A->A)` THEN
    REWRITE_TAC[ring_homomorphism] THEN SIMP_TAC[];
    X_GEN_TAC `x:A` THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] RING_UNIT_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k ((s:A->A) x) = s (ring_inv k x)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `s:A->A`]
        FIELD_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]]);;

let LOCAL_LAYER_RING_UNIT_FACTS = prove
 (`!(k:A ring) v mm p f u.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,mm) p /\
        ring_unit (local_layer_ring k v mm p f) u
        ==> u IN local_layer_field k mm p f /\ u IN ring_carrier k /\
            ~(u = ring_0 k) /\ u IN v /\ ring_unit k u /\
            ring_unit (subring_generated k v) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_LAYER_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `u:A`] LOCAL_LAYER_RING_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `u:A`]
    RING_UNIT_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_unit k (u:A)` THEN ASM_SIMP_TAC[FIELD_UNIT]);;

let FIELD_UNIT_POW_ROOT = prove
 (`!(k:A ring) b n.
        field k /\ b IN ring_carrier k /\ ~(n = 0) /\
        ring_unit k (ring_pow k b n)
        ==> ~(b = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `ring_unit k (ring_pow k (ring_0 k:A) n)` THEN
  ASM_SIMP_TAC[RING_POW_ZERO; FIELD_UNIT]);;

let FIELD_POW_EQ_ROOT_OF_UNITY = prove
 (`!(k:A ring) u w n.
        field k /\ u IN ring_carrier k /\ w IN ring_carrier k /\
        ~(w = ring_0 k) /\ ring_pow k u n = ring_pow k w n
        ==> ?c. c IN ring_carrier k /\ ring_pow k c n = ring_1 k /\
                u = ring_mul k c w`,
  let lemma1 = prove
   (`!f u w:A. field f /\ u IN ring_carrier f /\ w IN ring_carrier f /\
               ~(w = ring_0 f)
               ==> ring_mul f (ring_div f u w) w = u`,
    FIELD_TAC)
  and lemma2 = prove
   (`!f a w:A. field f /\ a IN ring_carrier f /\ w IN ring_carrier f /\
               ~(w = ring_0 f) /\ ring_mul f a w = w
               ==> a = ring_1 f`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `ring_div k u w:A` THEN
  ABBREV_TAC `c:A = ring_div k u w` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k c w:A = u` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC lemma1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC lemma2 THEN
  EXISTS_TAC `ring_pow k w n:A` THEN
  ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; GSYM RING_MUL_POW]);;

let LOCAL_LAYER_KUMMER_POW_FIXED = prove
 (`!(k:A ring) v mm p f b.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,mm) p /\
        b IN ring_carrier k /\ ~(b = ring_0 k) /\
        (!s. s IN group_carrier(local_layer_group k mm p f)
             ==> ring_pow k (ring_div k (s b) b) p = ring_1 k)
        ==> ring_pow k b p IN local_layer_field k mm p f`,
  let lemma = prove
   (`!f sb b:A. field f /\ sb IN ring_carrier f /\ b IN ring_carrier f /\
                ~(b = ring_0 f)
                ==> ring_mul f (ring_div f sb b) b = sb`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_LAYER_PLACE_TAC THEN
  REWRITE_TAC[local_layer_field; IN_FIXED_FIELD] THEN
  ASM_SIMP_TAC[RING_POW] THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:A->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `s:A->A`] LOCAL_LAYER_GROUP_FIELD_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    ASSUME_TAC(el 1 l) THEN ASSUME_TAC(el 7 l)) THEN
  SUBGOAL_THEN `(s:A->A) b IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:A->A) (ring_pow k b p) = ring_pow k (s b) p` SUBST1_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->A) b = ring_mul k (ring_div k (s b) b) b`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_DIV; RING_MUL_LID; RING_POW]);;

let LOCAL_LAYER_KUMMER_SAME_CLASS = prove
 (`!(k:A ring) v mm p f b b' x y y'.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,mm) p /\
        b IN ring_carrier k /\ b' IN ring_carrier k /\
        ring_unit (local_layer_ring k v mm p f) x /\
        ring_unit (local_layer_ring k v mm p f) y /\
        ring_unit (local_layer_ring k v mm p f) y' /\
        ring_pow k b p = ring_mul k x (ring_pow k y p) /\
        ring_pow k b' p = ring_mul k x (ring_pow k y' p)
        ==> !s. s IN group_carrier(local_layer_group k mm p f)
                ==> ring_div k (s b) b = ring_div k (s b') b'`,
  let lemma = prove
   (`!f b b' y y' c sb sb':A.
        field f /\ b IN ring_carrier f /\ b' IN ring_carrier f /\
        y IN ring_carrier f /\ y' IN ring_carrier f /\
        c IN ring_carrier f /\ sb IN ring_carrier f /\
        sb' IN ring_carrier f /\ ~(b = ring_0 f) /\ ~(b' = ring_0 f) /\
        ~(y' = ring_0 f) /\
        ring_mul f sb y' = ring_mul f c (ring_mul f sb' y) /\
        ring_mul f b y' = ring_mul f c (ring_mul f b' y)
        ==> ring_div f sb b = ring_div f sb' b'`,
    FIELD_TAC)
  and lemma_nz = prove
   (`!f a b:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
               ~(a = ring_0 f) /\ ~(b = ring_0 f)
               ==> ~(ring_mul f a b = ring_0 f)`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_LAYER_PLACE_TAC THEN
  MAP_EVERY (fun tm ->
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                   tm] LOCAL_LAYER_RING_UNIT_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC) [`x:A`; `y:A`; `y':A`] THEN
  SUBGOAL_THEN `~(b:A = ring_0 k) /\ ~(b':A = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FIELD_UNIT_POW_ROOT THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_UNIT_MUL THEN ASM_SIMP_TAC[RING_UNIT_POW];
    ALL_TAC] THEN
  X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `s:A->A`] LOCAL_LAYER_GROUP_FIELD_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "sc" (el 1 l) THEN LABEL_TAC "sf" (el 2 l) THEN
    LABEL_TAC "sr" (el 3 l) THEN LABEL_TAC "sm" (el 5 l)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_mul k b y':A`; `ring_mul k b' y:A`; `p:num`]
   FIELD_POW_EQ_ROOT_OF_UNITY) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC lemma_nz THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_POW] THEN
    MATCH_MP_TAC(RING_RULE
     `xa IN ring_carrier r /\ ya IN ring_carrier r /\ za IN ring_carrier r
      ==> ring_mul r (ring_mul r xa ya) za:A =
          ring_mul r (ring_mul r xa za) ya`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (fun th -> MP_TAC th THEN MP_TAC(AP_TERM `s:A->A` th))))) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC lemma THEN MAP_EVERY EXISTS_TAC [`y:A`; `y':A`; `c:A`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An element c <> 0 fixed by the inertia group that fixes the p-th roots of *)
(* 1 is a unit of the valuation ring times a nonzero element of the layer    *)
(* (a power of lam or its inverse). Hence a character of G_f with open       *)
(* kernel that is s |-> s b / b on that inertia group, b^p a unit of the     *)
(* layer, is s |-> s b' / b' on G_f with b'^p a unit of the layer.           *)
(* ------------------------------------------------------------------------- *)

let LOCAL_LAYER_INERTIA_FIXED_UNIT = prove
 (`!(k:A ring) v mm p f z c.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,mm) p /\
        1 <= f /\ z IN ring_carrier k /\ ring_order k z = p /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\
        (!s. s IN group_carrier(local_layer_inertia k v mm p) ==> s c = c)
        ==> ?lc un. lc IN local_layer_field k mm p f /\ ~(lc = ring_0 k) /\
                    ring_unit (subring_generated k v) un /\
                    ring_mul k c lc = un`,
  let lemma5 = prove
   (`!f a u:A. field f /\ a IN ring_carrier f /\ u IN ring_carrier f /\
               ~(a = ring_0 f)
               ==> ring_mul f (ring_mul f a u) (ring_inv f a) = u`,
    FIELD_TAC)
  and lemma6 = prove
   (`!f c a u:A. field f /\ c IN ring_carrier f /\ a IN ring_carrier f /\
                 u IN ring_carrier f /\ ~(c = ring_0 f) /\ ~(u = ring_0 f) /\
                 ring_inv f c = ring_mul f a u
                 ==> ring_mul f c a = ring_inv f u`,
    FIELD_TAC)
  and lemma10 = prove
   (`!f a:A. field f /\ a IN ring_carrier f /\ ~(a = ring_0 f)
             ==> ~(ring_inv f a = ring_0 f)`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_LAYER_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `z:A`] LOCAL_LAYER_LAMBDA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "lp" o el 5 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`]
    LOCAL_LAYER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(local_layer_inertia (k:A ring) v mm p)
        ==> s (ring_inv k c) = ring_inv k c`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`]
      LOCAL_LAYER_INERTIA_NORMAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `s:A->A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                   `s:A->A`] LOCAL_LAYER_GROUP_FIELD_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `s:A->A`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `c:A`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(c:A) IN v` THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `z:A`;
                   `c:A`] LOCAL_LAYER_INERTIA_FIXED_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `u:A`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `u:A`]
      RING_UNIT_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `ring_unit k (u:A)` THEN ASM_SIMP_TAC[FIELD_UNIT] THEN
    STRIP_TAC THEN KUMMER_INST_TAC "lp" [`n:num`] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`ring_inv k (ring_pow k (ring_sub k z (ring_1 k)) n):A`; `u:A`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC lemma10 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC lemma5 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (c:A) IN mm` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (c:A) IN v /\ ~(ring_inv k c:A = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(mm:A->bool) SUBSET v` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC lemma10 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `z:A`;
                 `ring_inv k c:A`] LOCAL_LAYER_INERTIA_FIXED_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `u:A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `u:A`]
    RING_UNIT_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `ring_unit k (u:A)` THEN ASM_SIMP_TAC[FIELD_UNIT] THEN
  STRIP_TAC THEN KUMMER_INST_TAC "lp" [`n:num`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`ring_pow k (ring_sub k z (ring_1 k)) n:A`; `ring_inv k u:A`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o
      MATCH_MP RING_INV_SUBRING_GENERATED_GEN) THEN
    MATCH_MP_TAC RING_UNIT_INV THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC lemma6 THEN ASM_REWRITE_TAC[]]);;

let LOCAL_LAYER_UNRAMIFIED_UNIT = prove
 (`!(k:A ring) v mm p f z (chi:(A->A)->A) b.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,mm) p /\
        1 <= f /\ z IN ring_carrier k /\ ring_order k z = p /\
        (!s. s IN group_carrier(local_layer_group k mm p f)
             ==> chi s IN ring_carrier k /\
                 ring_pow k (chi s) p = ring_1 k) /\
        (!s s'. s IN group_carrier(local_layer_group k mm p f) /\
                s' IN group_carrier(local_layer_group k mm p f)
                ==> chi(s o s') = ring_mul k (chi s) (chi s')) /\
        krull_open_in k (group_carrier(local_layer_group k mm p f))
          {s | s IN group_carrier(local_layer_group k mm p f) /\
               chi s = ring_1 k} /\
        b IN ring_carrier k /\
        ring_unit (local_layer_ring k v mm p f) (ring_pow k b p) /\
        (!s. s IN group_carrier(local_layer_inertia k v mm p)
             ==> chi s = ring_div k (s b) b)
        ==> ?b'. b' IN ring_carrier k /\
                 ring_unit (local_layer_ring k v mm p f) (ring_pow k b' p) /\
                 !s. s IN group_carrier(local_layer_group k mm p f)
                     ==> chi s = ring_div k (s b') b'`,
  let lemma3 = prove
   (`!f a b l:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
                 l IN ring_carrier f /\ ~(b = ring_0 f) /\ ~(l = ring_0 f)
                 ==> ring_div f (ring_mul f a l) (ring_mul f b l) =
                     ring_div f a b`,
    FIELD_TAC)
  and lemma4 = prove
   (`!f sa a sb b:A.
        field f /\ sa IN ring_carrier f /\ a IN ring_carrier f /\
        sb IN ring_carrier f /\ b IN ring_carrier f /\
        ~(a = ring_0 f) /\ ~(b = ring_0 f) /\ ~(sb = ring_0 f) /\
        ring_div f sa a = ring_div f sb b
        ==> ring_div f sa sb = ring_div f a b`,
    FIELD_TAC)
  and lemma7 = prove
   (`!f a b l u:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        l IN ring_carrier f /\ u IN ring_carrier f /\ ~(b = ring_0 f) /\
        ring_mul f (ring_div f a b) l = u
        ==> ring_mul f a l = ring_mul f b u`,
    FIELD_TAC)
  and lemma12 = prove
   (`!f a b:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
               ~(a = ring_0 f) /\ ~(b = ring_0 f)
               ==> ~(ring_div f a b = ring_0 f)`,
    FIELD_TAC)
  and lemma_nz = prove
   (`!f a b:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
               ~(a = ring_0 f) /\ ~(b = ring_0 f)
               ==> ~(ring_mul f a b = ring_0 f)`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY (fun i -> ASSUME_TAC(el i l)) [0; 1; 2; 3; 4; 5; 8; 9; 10] THEN
    LABEL_TAC "x1" (el 6 l) THEN LABEL_TAC "x2" (el 7 l) THEN
    LABEL_TAC "xi" (el 11 l)) THEN
  LOCAL_LAYER_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `chi:(A->A)->A`] LOCAL_LAYER_HILBERT_90) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h90")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `ring_pow k b p:A`] LOCAL_LAYER_RING_UNIT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(b:A = ring_0 k)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_UNIT_POW_ROOT THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(local_layer_inertia (k:A ring) v mm p)
        ==> s IN group_carrier(local_layer_group k mm p f)`
  (LABEL_TAC "ig") THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`]
      LOCAL_LAYER_INERTIA_NORMAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k b0 b:A IN ring_carrier k /\
    ~(ring_div k b0 b:A = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV] THEN MATCH_MP_TAC lemma12 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `c:A = ring_div k b0 b` THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(local_layer_inertia (k:A ring) v mm p)
        ==> s (c:A) = c`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    KUMMER_INST_TAC "ig" [`s:A->A`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                   `s:A->A`] LOCAL_LAYER_GROUP_FIELD_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      let l = CONJUNCTS th in
      LABEL_TAC "sc" (el 1 l) THEN LABEL_TAC "su" (el 4 l) THEN
      LABEL_TAC "sd" (el 6 l)) THEN
    KUMMER_INST_TAC "xi" [`s:A->A`] THEN DISCH_TAC THEN
    KUMMER_INST_TAC "h90" [`s:A->A`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~((s:A->A) b = ring_0 k)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `(s:A->A) b`] FIELD_UNIT) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_unit k ((s:A->A) b)`
       (fun th -> REWRITE_TAC[th]) THENL
       [USE_THEN "su" MATCH_MP_TAC THEN ASM_SIMP_TAC[FIELD_UNIT];
        SIMP_TAC[]];
      ALL_TAC] THEN
    UNDISCH_THEN `ring_div k b0 b:A = c` (SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `(s:A->A) (ring_div k b0 b) = ring_div k (s b0) (s b)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC lemma4 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `z:A`; `c:A`] LOCAL_LAYER_INERTIA_FIXED_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lc:A` (X_CHOOSE_THEN `un:A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `un:A`]
    RING_UNIT_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(un:A) IN ring_carrier k /\ ~(un = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit k (un:A)` THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(lc:A) IN ring_carrier k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`]
      LOCAL_LAYER_FIELD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k b0 lc:A = ring_mul k b un` ASSUME_TAC THENL
   [MATCH_MP_TAC lemma7 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k b un:A IN ring_carrier k /\
    ~(ring_mul k b un:A = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL] THEN MATCH_MP_TAC lemma_nz THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul k b un:A` THEN
  ABBREV_TAC `b1:A = ring_mul k b un` THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(local_layer_group (k:A ring) mm p f)
        ==> (chi:(A->A)->A) s = ring_div k (s b1) b1`
  (LABEL_TAC "cb") THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    KUMMER_INST_TAC "h90" [`s:A->A`] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                   `s:A->A`] LOCAL_LAYER_GROUP_FIELD_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      let l = CONJUNCTS th in
      LABEL_TAC "sc" (el 1 l) THEN LABEL_TAC "sf" (el 2 l) THEN
      LABEL_TAC "sm" (el 5 l)) THEN
    UNDISCH_THEN `ring_mul k b0 lc:A = b1` (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC lemma3 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `ring_pow k b1 p:A`] LOCAL_LAYER_RING_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC LOCAL_LAYER_KUMMER_POW_FIXED THEN
    EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    KUMMER_INST_TAC "cb" [`s:A->A`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    KUMMER_INST_TAC "x1" [`s:A->A`] THEN SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_THEN `ring_mul k b un:A = b1` (SUBST_ALL_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_MUL_POW] THEN
  MP_TAC(ISPECL
   [`subring_generated k (v:A->bool)`; `ring_pow k b p:A`;
    `ring_pow k un p:A`] RING_UNIT_MUL) THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `un:A`; `p:num`]
    RING_UNIT_POW) THEN
  ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* The norm of a Kummer generator. A nonzero element of a layer is a unit of *)
(* that layer divided by a nonzero element of the layer f (a power of lam);  *)
(* the product over e < n of the ph^e x of a nonzero x of the layer n f lies *)
(* in the layer f, and is a unit of the valuation ring when x is one. Hence  *)
(* for bt <> 0 with bt^p in the layer p f the product Nm of the ph^e bt      *)
(* (e < p) has the character of some b with b^p a unit of the layer f.       *)
(* ------------------------------------------------------------------------- *)

let LOCAL_LAYER_FIELD_UNIT_MULTIPLE = prove
 (`!(k:A ring) v mm p f n z c.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,mm) p /\
        1 <= f /\ 1 <= n /\ z IN ring_carrier k /\ ring_order k z = p /\
        c IN local_layer_field k mm p (n * f) /\ ~(c = ring_0 k)
        ==> ?lc un. lc IN local_layer_field k mm p f /\ ~(lc = ring_0 k) /\
                    ring_unit (local_layer_ring k v mm p (n * f)) un /\
                    ring_mul k c lc = un`,
  let lemma5 = prove
   (`!f a u:A. field f /\ a IN ring_carrier f /\ u IN ring_carrier f /\
               ~(a = ring_0 f)
               ==> ring_mul f (ring_mul f a u) (ring_inv f a) = u`,
    FIELD_TAC)
  and lemma10 = prove
   (`!f a:A. field f /\ a IN ring_carrier f /\ ~(a = ring_0 f)
             ==> ~(ring_inv f a = ring_0 f)`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_LAYER_PLACE_TAC THEN
  SUBGOAL_THEN `1 <= n * f` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= m <=> ~(m = 0)`; MULT_EQ_0] THEN
    UNDISCH_TAC `1 <= f` THEN UNDISCH_TAC `1 <= n` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `n * f`;
                 `z:A`; `c:A`] LOCAL_LAYER_FIELD_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `u:A`
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `z:A`] LOCAL_LAYER_LAMBDA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o SPEC `i:num` o el 5 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`]
    LOCAL_LAYER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `n * f`;
                 `u:A`] LOCAL_LAYER_RING_UNIT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`ring_inv k (ring_pow k (ring_sub k z (ring_1 k)) i):A`; `u:A`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC lemma10 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC lemma5 THEN ASM_REWRITE_TAC[]];
    MAP_EVERY EXISTS_TAC
     [`ring_pow k (ring_sub k z (ring_1 k)) i:A`; `u:A`] THEN
    ASM_REWRITE_TAC[]]);;

let LOCAL_LAYER_UNIT_NORM = prove
 (`!(k:A ring) v mm p f n ph x.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,mm) p /\
        1 <= f /\ 1 <= n /\
        ph IN group_carrier(local_layer_group k mm p f) /\
        (!c. c IN v ==> ring_sub k (ph c) (ring_pow k c (p EXP f)) IN mm) /\
        x IN local_layer_field k mm p (n * f) /\ ~(x = ring_0 k)
        ==> group_sum (unit_group k) {e | e < n}
              (\e. group_pow (local_layer_group k mm p f) ph e x)
            IN local_layer_field k mm p f /\
            (ring_unit (subring_generated k v) x
             ==> ring_unit (subring_generated k v)
                  (group_sum (unit_group k) {e | e < n}
                    (\e. group_pow (local_layer_group k mm p f) ph e x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_LAYER_PLACE_TAC THEN
  SUBGOAL_THEN
   `!e. group_pow (local_layer_group (k:A ring) mm p f) ph e IN
        group_carrier(local_layer_group k mm p f)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(local_layer_group (k:A ring) mm p f)
        ==> (!y. y IN ring_carrier k ==> s y IN ring_carrier k) /\
            (!y. ring_unit k y ==> ring_unit k (s y)) /\
            (!y y'. y IN ring_carrier k /\ y' IN ring_carrier k
                    ==> s (ring_mul k y y') = ring_mul k (s y) (s y')) /\
            s (ring_1 k) = ring_1 k /\
            (!y. ring_unit (subring_generated k v) y
                 ==> ring_unit (subring_generated k v) (s y))`
  (LABEL_TAC "fm") THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                   `s:A->A`] LOCAL_LAYER_GROUP_FIELD_MAP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `n * f`]
      LOCAL_LAYER_FIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit k (x:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. ring_unit k
         (group_pow (local_layer_group (k:A ring) mm p f) ph e x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:num` THEN
    KUMMER_INST_TAC "fm"
     [`group_pow (local_layer_group (k:A ring) mm p f) ph e`] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit k
     (group_sum (unit_group (k:A ring)) {e | e < n}
       (\e. group_pow (local_layer_group k mm p f) ph e (x:A)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`unit_group (k:A ring)`; `group_carrier(unit_group (k:A ring))`;
      `\e:num. group_pow (local_layer_group (k:A ring) mm p f) ph e (x:A)`;
      `n:num`] ABELIAN_GROUP_SUM_NUMSEG_LT_IN) THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF; UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `nm = group_sum (unit_group (k:A ring)) {e | e < n}
          (\e. group_pow (local_layer_group k mm p f) ph e (x:A))` THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(local_layer_group (k:A ring) mm p f)
        ==> s (nm:A) = nm`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`; `n:num`;
      `ph:A->A`; `unit_group (k:A ring)`;
      `group_carrier(unit_group (k:A ring))`;
      `\(s:A->A) (y:A). s y`; `x:A`] LOCAL_LAYER_NORM_INVARIANT) THEN
    ASM_REWRITE_TAC[local_layer_norm; ABELIAN_UNIT_GROUP;
                    CARRIER_SUBGROUP_OF; UNIT_GROUP; IN_ELIM_THM; o_THM;
                    I_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`s:A->A`; `y:A`] THEN STRIP_TAC THEN
      KUMMER_INST_TAC "fm" [`s:A->A`] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
      MAP_EVERY X_GEN_TAC [`s:A->A`; `y:A`; `y':A`] THEN STRIP_TAC THEN
      KUMMER_INST_TAC "fm" [`s:A->A`] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_UNIT_IN_CARRIER]);
      X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
      KUMMER_INST_TAC "fm" [`s:A->A`] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
      MAP_EVERY X_GEN_TAC [`hh:A->A`; `e:num`] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`; `n:num`;
        `group_pow (local_layer_group (k:A ring) mm p f) ph e`; `x:A`]
       LOCAL_LAYER_FIELD_STABLE) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[local_layer_field; IN_FIXED_FIELD] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[local_layer_field; IN_FIXED_FIELD] THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  DISCH_TAC THEN EXPAND_TAC "nm" THEN
  MP_TAC(ISPECL
   [`unit_group (k:A ring)`;
    `{y:A | ring_unit (subring_generated k v) y}`;
    `\e:num. group_pow (local_layer_group (k:A ring) mm p f) ph e (x:A)`;
    `n:num`] ABELIAN_GROUP_SUM_NUMSEG_LT_IN) THEN
  REWRITE_TAC[UNIT_GROUP_SUBRING_GENERATED; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `e:num` THEN
  KUMMER_INST_TAC "fm"
   [`group_pow (local_layer_group (k:A ring) mm p f) ph e`] THEN
  DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[]);;

let LOCAL_LAYER_NORM_KUMMER = prove
 (`!(k:A ring) v mm p f z ph bt.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,mm) p /\
        1 <= f /\ z IN ring_carrier k /\ ring_order k z = p /\
        ph IN group_carrier(local_layer_group k mm p f) /\
        (!c. c IN v ==> ring_sub k (ph c) (ring_pow k c (p EXP f)) IN mm) /\
        bt IN ring_carrier k /\ ~(bt = ring_0 k) /\
        ring_pow k bt p IN local_layer_field k mm p (p * f)
        ==> ?b. b IN ring_carrier k /\
                ring_unit (local_layer_ring k v mm p f) (ring_pow k b p) /\
                !s. s IN group_carrier(local_layer_group k mm p f)
                    ==> ring_div k (s b) b =
                        ring_div k
                         (s (group_sum (unit_group k) {e | e < p}
                              (\e. group_pow (local_layer_group k mm p f)
                                             ph e bt)))
                         (group_sum (unit_group k) {e | e < p}
                           (\e. group_pow (local_layer_group k mm p f)
                                          ph e bt))`,
  let lemma3 = prove
   (`!f a b l:A. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
                 l IN ring_carrier f /\ ~(b = ring_0 f) /\ ~(l = ring_0 f)
                 ==> ring_div f (ring_mul f a l) (ring_mul f b l) =
                     ring_div f a b`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_LAYER_PLACE_TAC THEN
  SUBGOAL_THEN `1 <= p` ASSUME_TAC THENL
   [UNDISCH_TAC `2 <= p` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_pow k bt p:A = ring_0 k) /\ ring_pow k bt p IN ring_carrier k /\
    ring_unit k (bt:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_POW_EQ_0; RING_POW; FIELD_UNIT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `p:num`; `z:A`; `ring_pow k bt p:A`]
    LOCAL_LAYER_FIELD_UNIT_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lc:A` (X_CHOOSE_THEN `un:A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `p * f`;
                 `un:A`] LOCAL_LAYER_RING_UNIT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(lc:A) IN ring_carrier k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`]
      LOCAL_LAYER_FIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit k (lc:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `p:num`; `ph:A->A`; `un:A`] LOCAL_LAYER_UNIT_NORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!e. ring_unit k
         (group_pow (local_layer_group (k:A ring) mm p f) ph e bt) /\
        ring_mul k
         (ring_pow k (group_pow (local_layer_group k mm p f) ph e bt) p)
         lc =
        group_pow (local_layer_group k mm p f) ph e un`
  (LABEL_TAC "pe") THENL
   [X_GEN_TAC `e:num` THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
      `group_pow (local_layer_group (k:A ring) mm p f) ph e`]
     LOCAL_LAYER_GROUP_FIELD_MAP) THEN
    ASM_SIMP_TAC[GROUP_POW] THEN
    ABBREV_TAC
     `pe = group_pow (local_layer_group (k:A ring) mm p f) ph e` THEN
    STRIP_TAC THEN
    UNDISCH_THEN `ring_mul k (ring_pow k bt p) lc:A = un`
     (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit k
     (group_sum (unit_group (k:A ring)) {e | e < p}
       (\e. group_pow (local_layer_group k mm p f) ph e (bt:A)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`unit_group (k:A ring)`; `group_carrier(unit_group (k:A ring))`;
      `\e:num. group_pow (local_layer_group (k:A ring) mm p f) ph e (bt:A)`;
      `p:num`] ABELIAN_GROUP_SUM_NUMSEG_LT_IN) THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF; UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k
     (ring_pow k
       (group_sum (unit_group (k:A ring)) {e | e < p}
         (\e. group_pow (local_layer_group k mm p f) ph e (bt:A))) p)
     (ring_pow k lc p) =
    group_sum (unit_group k) {e | e < p}
     (\e. group_pow (local_layer_group k mm p f) ph e un)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`unit_group (k:A ring)`;
      `\e:num. group_pow (unit_group k)
                (group_pow (local_layer_group (k:A ring) mm p f) ph e bt)
                p`;
      `\e:num. lc:A`; `p:num`] ABELIAN_GROUP_SUM_NUMSEG_LT_MUL) THEN
    MP_TAC(ISPECL
     [`unit_group (k:A ring)`;
      `\e:num. group_pow (local_layer_group (k:A ring) mm p f) ph e bt`;
      `p:num`; `p:num`] ABELIAN_GROUP_SUM_NUMSEG_LT_POW) THEN
    MP_TAC(ISPECL [`unit_group (k:A ring)`; `lc:A`; `p:num`]
      ABELIAN_GROUP_SUM_NUMSEG_LT_CONST) THEN
    REWRITE_TAC[ABELIAN_UNIT_GROUP; UNIT_GROUP; UNIT_GROUP_POW;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_UNIT_POW] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `nm = group_sum (unit_group (k:A ring)) {e | e < p}
          (\e. group_pow (local_layer_group k mm p f) ph e (bt:A))` THEN
  ABBREV_TAC
   `nu = group_sum (unit_group (k:A ring)) {e | e < p}
          (\e. group_pow (local_layer_group k mm p f) ph e (un:A))` THEN
  SUBGOAL_THEN `(nm:A) IN ring_carrier k /\ ~(nm = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit k (nm:A)` THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul k nm lc:A` THEN
  ASM_SIMP_TAC[RING_MUL; RING_MUL_POW] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                   `nu:A`] LOCAL_LAYER_RING_UNIT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `s:A->A`] LOCAL_LAYER_GROUP_FIELD_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC lemma3 THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The transfer. Let w in H with w^p fixed by G_(p f), and Tr w the product  *)
(* of the act ph^e w, e < p. For s in the inertia group fixing the p-th      *)
(* roots of 1 the conjugates s_e = ph^-e s ph^e lie in that group, and       *)
(* act s (act ph^e w) / act ph^e w = act s_e w / w; so the coordinate of     *)
(* act s (Tr w) / Tr w is the product of the s_e bt / bt = s (ph^e bt) /     *)
(* ph^e bt for a Kummer generator bt of w over the layer p f, that is s Nm / *)
(* Nm for the product Nm of the ph^e bt, which is s b / b with b^p a unit of *)
(* the layer f.                                                              *)
(* ------------------------------------------------------------------------- *)

let KUMMER_TRANSFER = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act io ph w j.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act /\
        kummer_root_coordinates k p (J,H) t io /\
        ph IN group_carrier(local_layer_group k mm p f) /\
        (!c. c IN v ==> ring_sub k (ph c) (ring_pow k c (p EXP f)) IN mm) /\
        w IN H /\
        group_pow J w p IN kummer_fixed (k,mm) (p,p * f) (H,act) /\ j < t
        ==> ?b. b IN ring_carrier k /\
                ring_unit (local_layer_ring k v mm p f) (ring_pow k b p) /\
                !s. s IN group_carrier(local_layer_inertia k v mm p)
                    ==> io (group_div J
                             (act s (local_layer_norm (k,mm) (p,f) J act
                                                      ph p w))
                             (local_layer_norm (k,mm) (p,f) J act ph p w))
                           j =
                        ring_div k (s b) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_BASE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP KUMMER_LAYER_ACTION_LE) THEN
  SUBGOAL_THEN `1 <= p /\ 1 <= p * f` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_IMP_NZ) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `1 <= m <=> ~(m = 0)`; MULT_EQ_0] THEN
    UNDISCH_TAC `1 <= f` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN H ==> y IN group_carrier J` ASSUME_TAC THENL
   [UNDISCH_TAC `(H:B->bool) SUBSET group_carrier J` THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  KUMMER_USE_TAC KUMMER_LAYER_ACTION_HOMOMORPHISM_ALT (fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "hi" (el 0 l) THEN LABEL_TAC "hc" (el 1 l) THEN
    LABEL_TAC "hm" (el 2 l) THEN LABEL_TAC "hd" (el 3 l)) THEN
  KUMMER_USE_TAC KUMMER_LAYER_ACTION_COMPOSE (LABEL_TAC "co" o CONJUNCT1) THEN
  FIRST_ASSUM(LABEL_TAC "to" o MATCH_MP KUMMER_LAYER_ACTION_TORSION) THEN
  MP_TAC(ISPECL
   (kummer_setting_terms @ [`f:num`; `p:num`; `act:(A->A)->B->B`])
   KUMMER_LAYER_ACTION_MONO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   (kummer_setting_terms @ [`p * f:num`; `act:(A->A)->B->B`; `w:B`])
   KUMMER_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "c2" o CONJUNCT1) THEN
  MP_TAC(ISPECL
   (kummer_setting_terms @
    [`p * f:num`; `act:(A->A)->B->B`; `io:B->num->A`; `w:B`; `j:num`])
   KUMMER_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "v2")
   (CONJUNCTS_THEN2 (LABEL_TAC "m2") ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `p * f`;
    `\hh:A->A. (io:B->num->A) (group_div J (act hh w) w) j`]
   LOCAL_LAYER_HILBERT_90) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bt:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h2")))) THEN
  SUBGOAL_THEN `ring_pow k bt p:A IN local_layer_field k mm p (p * f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LOCAL_LAYER_KUMMER_POW_FIXED THEN
    EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    KUMMER_INST_TAC "h2" [`s:A->A`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    KUMMER_INST_TAC "v2" [`s:A->A`] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `z:A`; `ph:A->A`; `bt:A`] LOCAL_LAYER_NORM_KUMMER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nk")))) THEN
  EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`]
    LOCAL_LAYER_INERTIA_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "ig1" (REWRITE_RULE[SUBSET]
     (MATCH_MP SUBGROUP_OF_IMP_SUBSET
       (MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP th))) THEN
    LABEL_TAC "nc"
     (CONJUNCT2(REWRITE_RULE[NORMAL_SUBGROUP_CONJUGATION] th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `p * f`]
    LOCAL_LAYER_INERTIA_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "ig2" (REWRITE_RULE[SUBSET]
     (MATCH_MP SUBGROUP_OF_IMP_SUBSET
       (MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP th)))) THEN
  SUBGOAL_THEN
   `!e. group_pow (local_layer_group (k:A ring) mm p f) ph e IN
        group_carrier(local_layer_group k mm p f)`
  (LABEL_TAC "pg") THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(local_layer_group (k:A ring) mm p f)
        ==> (!y. ring_unit k y ==> ring_unit k (s y)) /\
            (!y y'. y IN ring_carrier k /\ y' IN ring_carrier k
                    ==> s (ring_mul k y y') = ring_mul k (s y) (s y')) /\
            s (ring_1 k) = ring_1 k`
  (LABEL_TAC "fm") THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                   `s:A->A`] LOCAL_LAYER_GROUP_FIELD_MAP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit k (bt:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. ring_unit k
         (group_pow (local_layer_group (k:A ring) mm p f) ph e bt)`
  (LABEL_TAC "ub") THENL
   [X_GEN_TAC `e:num` THEN
    KUMMER_INST_TAC "fm"
     [`group_pow (local_layer_group (k:A ring) mm p f) ph e`] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. (act:(A->A)->B->B)
          (group_pow (local_layer_group k mm p f) ph e) w IN H`
  (LABEL_TAC "aw") THENL
   [GEN_TAC THEN USE_THEN "hc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
  KUMMER_INST_TAC "ig1" [`s:A->A`] THEN DISCH_TAC THEN
  KUMMER_INST_TAC "fm" [`s:A->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "su")
   (CONJUNCTS_THEN2 (LABEL_TAC "sm") ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!e. group_div J
         ((act:(A->A)->B->B) s
           (act (group_pow (local_layer_group k mm p f) ph e) w))
         (act (group_pow (local_layer_group k mm p f) ph e) w) IN H /\
        group_pow J
         (group_div J
           (act s (act (group_pow (local_layer_group k mm p f) ph e) w))
           (act (group_pow (local_layer_group k mm p f) ph e) w)) p =
        group_id J /\
        (io:B->num->A)
         (group_div J
           (act s (act (group_pow (local_layer_group k mm p f) ph e) w))
           (act (group_pow (local_layer_group k mm p f) ph e) w)) j =
        ring_div k (s (group_pow (local_layer_group k mm p f) ph e bt))
                   (group_pow (local_layer_group k mm p f) ph e bt)`
  (LABEL_TAC "ke") THENL
   [X_GEN_TAC `e:num` THEN USE_THEN "pg" (ASSUME_TAC o SPEC `e:num`) THEN
    ABBREV_TAC
     `pe = group_pow (local_layer_group (k:A ring) mm p f) ph e` THEN
    SUBGOAL_THEN
     `inverse (pe:A->A) o (s:A->A) o pe IN
      group_carrier(local_layer_inertia (k:A ring) v mm p)`
    ASSUME_TAC THENL
     [REMOVE_THEN "nc" (MP_TAC o
        SPEC `group_inv (local_layer_group (k:A ring) mm p f) pe`) THEN
      ASM_SIMP_TAC[GROUP_INV; SUBSET; FORALL_IN_IMAGE; group_conjugation;
                   GROUP_INV_INV] THEN
      REWRITE_TAC[LOCAL_LAYER_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->A) o (pe:A->A) = pe o inverse pe o s o pe`
    MP_TAC THENL
     [REWRITE_TAC[o_ASSOC] THEN
      KUMMER_USE_AT_TAC `f:num` KUMMER_LAYER_ELEMENT
       (MP_TAC o SPEC `pe:A->A`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o el 10 o CONJUNCTS) THEN
      REWRITE_TAC[I_O_ID];
      ALL_TAC] THEN
    ABBREV_TAC `se:A->A = inverse (pe:A->A) o (s:A->A) o pe` THEN
    DISCH_TAC THEN
    KUMMER_INST_TAC "ig1" [`se:A->A`] THEN DISCH_TAC THEN
    KUMMER_INST_TAC "ig2" [`se:A->A`] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(act:(A->A)->B->B) s (act pe w) = act pe (act se w)`
    ASSUME_TAC THENL
     [KUMMER_INST_TAC "co" [`s:A->A`; `pe:A->A`; `w:B`] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "co" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    KUMMER_INST_TAC "c2" [`se:A->A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(act:(A->A)->B->B) se w IN H` ASSUME_TAC THENL
     [USE_THEN "hc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_div J ((act:(A->A)->B->B) pe (act se w)) (act pe w) =
      group_div J (act se w) w`
    SUBST1_TAC THENL
     [KUMMER_INST_TAC "hd" [`pe:A->A`; `(act:(A->A)->B->B) se w`; `w:B`] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "to" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    KUMMER_INST_TAC "h2" [`se:A->A`] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `ring_div k ((se:A->A) bt) bt IN ring_carrier k /\
      ring_pow k (ring_div k (se bt) bt) p = ring_1 k`
    STRIP_ASSUME_TAC THENL
     [KUMMER_INST_TAC "h2" [`se:A->A`] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "v2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                   `pe:A->A`] LOCAL_LAYER_GROUP_FIELD_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      let l = CONJUNCTS th in
      LABEL_TAC "pr" (el 3 l) THEN LABEL_TAC "pd" (el 6 l)) THEN
    SUBGOAL_THEN `(se:A->A) bt IN ring_carrier k` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`;
                     `f:num`; `se:A->A`] LOCAL_LAYER_GROUP_FIELD_MAP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o el 1 o CONJUNCTS) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->A) ((pe:A->A) bt) = pe ((se:A->A) bt)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `(s:A->A) o (pe:A->A) = pe o (se:A->A)` THEN
      DISCH_THEN(MP_TAC o C AP_THM `bt:A`) THEN REWRITE_TAC[o_THM];
      ALL_TAC] THEN
    KUMMER_INST_TAC "pd" [`(se:A->A) bt`; `bt:A`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    USE_THEN "pr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[local_layer_norm] THEN
  MP_TAC(ISPECL
   [`J:B group`; `H:B->bool`; `(act:(A->A)->B->B) s`;
    `\e:num. (act:(A->A)->B->B)
              (group_pow (local_layer_group k mm p f) ph e) w`;
    `p:num`] ABELIAN_GROUP_SUM_NUMSEG_LT_MAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`J:B group`;
    `\e:num. (act:(A->A)->B->B) s
              (act (group_pow (local_layer_group k mm p f) ph e) w)`;
    `\e:num. (act:(A->A)->B->B)
              (group_pow (local_layer_group k mm p f) ph e) w`;
    `p:num`] ABELIAN_GROUP_SUM_NUMSEG_LT_DIV) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[];
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   (kummer_setting_terms @
    [`io:B->num->A`;
     `\e:num. group_div J
               ((act:(A->A)->B->B) s
                 (act (group_pow (local_layer_group k mm p f) ph e) w))
               (act (group_pow (local_layer_group k mm p f) ph e) w)`;
     `j:num`; `p:num`]) KUMMER_ROOT_COORDINATES_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "ke" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`unit_group (k:A ring)`;
    `\e:num. (s:A->A)
              (group_pow (local_layer_group (k:A ring) mm p f) ph e bt)`;
    `\e:num. group_pow (local_layer_group (k:A ring) mm p f) ph e bt`;
    `p:num`] ABELIAN_GROUP_SUM_NUMSEG_LT_DIV) THEN
  REWRITE_TAC[ABELIAN_UNIT_GROUP; UNIT_GROUP; IN_ELIM_THM; group_div;
              GSYM ring_div] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`unit_group (k:A ring)`; `group_carrier(unit_group (k:A ring))`;
    `s:A->A`;
    `\e:num. group_pow (local_layer_group (k:A ring) mm p f) ph e bt`;
    `p:num`] ABELIAN_GROUP_SUM_NUMSEG_LT_MAP) THEN
  REWRITE_TAC[ABELIAN_UNIT_GROUP; CARRIER_SUBGROUP_OF; UNIT_GROUP;
              IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  KUMMER_INST_TAC "nk" [`s:A->A`] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* Every Kummer character is unit-Kummer: for w in H with w^p fixed by G_f   *)
(* the character s |-> io (act s w / w) j is s |-> s b / b with b^p a unit   *)
(* of the layer f. (w^p is Tr x times a p-th power of a fixed point; with    *)
(* w'^p = x the cocycles of w and of Tr w' agree on G_f; the transfer gives  *)
(* the form on the inertia group, and the character has open kernel.)        *)
(* ------------------------------------------------------------------------- *)

let KUMMER_UNIT_KUMMER = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act io w j.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act /\
        kummer_root_coordinates k p (J,H) t io /\
        w IN H /\ group_pow J w p IN kummer_fixed (k,mm) (p,f) (H,act) /\
        j < t
        ==> ?b. b IN ring_carrier k /\
                ring_unit (local_layer_ring k v mm p f) (ring_pow k b p) /\
                !s. s IN group_carrier(local_layer_group k mm p f)
                    ==> io (group_div J (act s w) w) j = ring_div k (s b) b`,
  let lemma = prove
   (`!G a b c d e:B.
        abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G /\
        c IN group_carrier G /\ d IN group_carrier G /\
        e IN group_carrier G /\
        group_mul G a (group_mul G b e) = group_mul G d (group_mul G c e)
        ==> group_mul G a b = group_mul G c d`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:B group`; `group_mul G a b:B`; `group_mul G c d:B`;
                   `e:B`] GROUP_MUL_RCANCEL) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_BASE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP KUMMER_LAYER_ACTION_LE) THEN
  SUBGOAL_THEN `!y:B. y IN H ==> y IN group_carrier J` ASSUME_TAC THENL
   [UNDISCH_TAC `(H:B->bool) SUBSET group_carrier J` THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  KUMMER_USE_TAC KUMMER_LAYER_ACTION_HOMOMORPHISM_ALT (fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "hc" (el 1 l) THEN LABEL_TAC "hm" (el 2 l) THEN
    LABEL_TAC "hd" (el 3 l)) THEN
  FIRST_ASSUM(LABEL_TAC "to" o MATCH_MP KUMMER_LAYER_ACTION_TORSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`]
    LOCAL_LAYER_FROBENIUS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph:A->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   (kummer_setting_terms @
    [`f:num`; `act:(A->A)->B->B`; `ph:A->A`; `group_pow J (w:B) p`])
   KUMMER_FIXED_TRACE_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `w1:B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))))) THEN
  SUBGOAL_THEN
   `(x:B) IN H /\ (w1:B) IN H /\
    (!s. s IN group_carrier(local_layer_group (k:A ring) mm p f)
         ==> (act:(A->A)->B->B) s w1 = w1)`
  (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f1"))) THENL
   [UNDISCH_TAC `(x:B) IN kummer_fixed (k:A ring,mm) (p,p * f) (H,act)` THEN
    UNDISCH_TAC `(w1:B) IN kummer_fixed (k:A ring,mm) (p,f) (H,act)` THEN
    REWRITE_TAC[kummer_fixed; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:B` o
    MATCH_MP KUMMER_COORDINATES_DIVISIBLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w':B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   (kummer_setting_terms @
    [`f:num`; `act:(A->A)->B->B`; `io:B->num->A`; `ph:A->A`; `w':B`;
     `j:num`]) KUMMER_TRANSFER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tf")))) THEN
  MP_TAC(ISPECL
   (kummer_setting_terms @
    [`f:num`; `act:(A->A)->B->B`; `p:num`; `ph:A->A`])
   KUMMER_TRACE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MP_TAC(SPEC `w':B` (el 0 l)) THEN
    MP_TAC(SPECL [`w':B`; `p:num`] (el 3 l))) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `tr = local_layer_norm (k:A ring,mm) (p,f) (J:B group) act ph p w'` THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_mul J (tr:B) w1 IN H` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow J (group_mul J (tr:B) w1) p = group_pow J w p`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div J (w:B) (group_mul J tr w1) IN H /\
    group_pow J (group_div J w (group_mul J tr w1)) p = group_id J`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_div] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_INV; GSYM GROUP_INV_POW] THEN
    MATCH_MP_TAC GROUP_MUL_RINV THEN ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(local_layer_group (k:A ring) mm p f)
        ==> group_div J ((act:(A->A)->B->B) s w) w =
            group_div J (act s tr) tr`
  (LABEL_TAC "cc") THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(act:(A->A)->B->B) s w IN H /\ act s tr IN H`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "hc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    KUMMER_INST_TAC "to"
     [`s:A->A`; `group_div J (w:B) (group_mul J tr w1)`] THEN
    KUMMER_INST_TAC "hd" [`s:A->A`; `w:B`; `group_mul J (tr:B) w1`] THEN
    DISCH_THEN SUBST1_TAC THEN
    KUMMER_INST_TAC "hm" [`s:A->A`; `tr:B`; `w1:B`] THEN
    DISCH_THEN SUBST1_TAC THEN
    KUMMER_INST_TAC "f1" [`s:A->A`] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_DIV_EQ_DIV; GROUP_MUL] THEN
    DISCH_TAC THEN MATCH_MP_TAC lemma THEN EXISTS_TAC `w1:B` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   (kummer_setting_terms @
    [`f:num`; `act:(A->A)->B->B`; `io:B->num->A`; `w:B`; `j:num`])
   KUMMER_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`]
    LOCAL_LAYER_INERTIA_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "ig1" (REWRITE_RULE[SUBSET]
     (MATCH_MP SUBGROUP_OF_IMP_SUBSET
       (MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP th)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`; `z:A`;
    `\s:A->A. (io:B->num->A) (group_div J (act s w) w) j`; `b1:A`]
   LOCAL_LAYER_UNRAMIFIED_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
  KUMMER_INST_TAC "ig1" [`s:A->A`] THEN DISCH_TAC THEN
  KUMMER_INST_TAC "cc" [`s:A->A`] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "tf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Kummer map is onto the unit-Kummer characters. A character chi of G_f *)
(* is in the class of a unit x of the layer when chi s = s b / b with        *)
(* b^p = x y^p, y a unit of the layer (kummer_unit_class); a character has   *)
(* at most one class in a set of representatives of the units modulo p-th    *)
(* powers. The fixed points modulo p-th powers inject into the t-tuples of   *)
(* representatives; the two finite sets have p^t q^((p - 1) t) and at most   *)
(* (p q^(p - 1))^t elements (q = p^f), so the injection is onto.             *)
(* ------------------------------------------------------------------------- *)

let kummer_unit_class = new_definition
 `kummer_unit_class (k:A ring,v:A->bool,mm:A->bool) (p:num,f:num)
        (chi:(A->A)->A) (x:A) <=>
   ?b y. b IN ring_carrier k /\
         ring_unit (local_layer_ring k v mm p f) y /\
         ring_pow k b p = ring_mul k x (ring_pow k y p) /\
         !s. s IN group_carrier(local_layer_group k mm p f)
             ==> chi s = ring_div k (s b) b`;;

let KUMMER_UNIT_CLASS_UNIQUE = prove
 (`!(k:A ring) v mm p f chi chi' x.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,mm) p /\
        ring_unit (local_layer_ring k v mm p f) x /\
        kummer_unit_class (k,v,mm) (p,f) chi x /\
        kummer_unit_class (k,v,mm) (p,f) chi' x
        ==> !s. s IN group_carrier(local_layer_group k mm p f)
                ==> chi s = chi' s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[kummer_unit_class] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b2:A` (X_CHOOSE_THEN `y2:A`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b1:A` (X_CHOOSE_THEN `y1:A`
    STRIP_ASSUME_TAC)) THEN
  X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
                 `b1:A`; `b2:A`; `x:A`; `y1:A`; `y2:A`]
    LOCAL_LAYER_KUMMER_SAME_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let KUMMER_UNIT_CLASS_EXISTS = prove
 (`!(k:A ring) v mm p f r chi b.
        (!u. ring_unit (local_layer_ring k v mm p f) u
             ==> ?x w. x IN r /\
                       ring_unit (local_layer_ring k v mm p f) w /\
                       u = ring_mul k x (ring_pow k w p)) /\
        b IN ring_carrier k /\
        ring_unit (local_layer_ring k v mm p f) (ring_pow k b p) /\
        (!s. s IN group_carrier(local_layer_group k mm p f)
             ==> chi s = ring_div k (s b) b)
        ==> ?x. x IN r /\ kummer_unit_class (k,v,mm) (p,f) chi x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_pow k b p:A`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[kummer_unit_class] THEN
  MAP_EVERY EXISTS_TAC [`b:A`; `y:A`] THEN ASM_REWRITE_TAC[]);;

let KUMMER_SAME_CHARACTERS = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act io w1 w2.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act /\
        kummer_root_coordinates k p (J,H) t io /\
        w1 IN H /\ group_pow J w1 p IN kummer_fixed (k,mm) (p,f) (H,act) /\
        w2 IN H /\ group_pow J w2 p IN kummer_fixed (k,mm) (p,f) (H,act) /\
        (!s j. s IN group_carrier(local_layer_group k mm p f) /\ j < t
               ==> io (group_div J (act s w1) w1) j =
                   io (group_div J (act s w2) w2) j)
        ==> group_div J w1 w2 IN kummer_fixed (k,mm) (p,f) (H,act) /\
            group_pow J w1 p =
            group_mul J (group_pow J w2 p)
                        (group_pow J (group_div J w1 w2) p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY (fun i -> ASSUME_TAC(el i l)) [0; 1; 2; 3; 4; 5; 6] THEN
    LABEL_TAC "eq" (el 7 l)) THEN
  KUMMER_CLAUSES_TAC [8; 9] THEN
  SUBGOAL_THEN `!y:B. y IN H ==> y IN group_carrier J` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  KUMMER_USE_TAC KUMMER_LAYER_ACTION_HOMOMORPHISM_ALT (fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "hc" (el 1 l) THEN LABEL_TAC "hd" (el 3 l)) THEN
  MP_TAC(ISPECL
   (kummer_setting_terms @ [`f:num`; `act:(A->A)->B->B`; `w1:B`])
   KUMMER_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "k1" o CONJUNCT1) THEN
  MP_TAC(ISPECL
   (kummer_setting_terms @ [`f:num`; `act:(A->A)->B->B`; `w2:B`])
   KUMMER_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "k2" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(local_layer_group (k:A ring) mm p f)
        ==> group_div J ((act:(A->A)->B->B) s w1) w1 =
            group_div J (act s w2) w2`
  (LABEL_TAC "ce") THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL (kummer_setting_terms @ [`io:B->num->A`])
      KUMMER_ROOT_COORDINATES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o el 2 o CONJUNCTS) THEN
    KUMMER_INST_TAC "k1" [`s:A->A`] THEN STRIP_TAC THEN
    KUMMER_INST_TAC "k2" [`s:A->A`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "eq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[kummer_fixed; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    KUMMER_INST_TAC "hd" [`s:A->A`; `w1:B`; `w2:B`] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(act:(A->A)->B->B) s w1 IN H /\ act s w2 IN H`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "hc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "ce" (MP_TAC o SPEC `s:A->A`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_DIV_EQ_DIV] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow J (group_mul J (w2:B) (group_div J w1 w2)) p =
    group_pow J w1 p`
  MP_TAC THENL [ASM_SIMP_TAC[ABELIAN_GROUP_MUL_DIV_CANCEL]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_DIV] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let KUMMER_ONTO = prove
 (`!(k:A ring) v mm abv p z (J:B group) H t d rho f act io bt.
        kummer_coordinates (k,v,mm,abv) (p,z) (J,H) (t,d,rho) /\
        kummer_layer_action (k,mm) (p,f) (J,H) (t,d) act /\
        kummer_root_coordinates k p (J,H) t io /\
        (!j. j < t
             ==> bt j IN ring_carrier k /\
                 ring_unit (local_layer_ring k v mm p f)
                           (ring_pow k (bt j) p))
        ==> ?w. w IN H /\
                group_pow J w p IN kummer_fixed (k,mm) (p,f) (H,act) /\
                !s j. s IN group_carrier(local_layer_group k mm p f) /\
                      j < t
                      ==> io (group_div J (act s w) w) j =
                          ring_div k (s (bt j)) (bt j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bt")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KUMMER_COORDINATES_BASE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP KUMMER_LAYER_ACTION_LE) THEN
  SUBGOAL_THEN `!y:B. y IN H ==> y IN group_carrier J` ASSUME_TAC THENL
   [UNDISCH_TAC `(H:B->bool) SUBSET group_carrier J` THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  KUMMER_USE_TAC KUMMER_FIXED_SUBGROUP (fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    LABEL_TAC "fh" (REWRITE_RULE[SUBSET] (CONJUNCT2 th))) THEN
  KUMMER_USE_TAC KUMMER_FIXED_REPRESENTATIVES
   (X_CHOOSE_THEN `reps:B->bool` (fun th ->
      let l = CONJUNCTS th in
      MP_TAC(REWRITE_RULE[HAS_SIZE] (el 0 l)) THEN
      LABEL_TAC "rs" (REWRITE_RULE[SUBSET] (el 1 l)) THEN
      LABEL_TAC "ru" (el 3 l))) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`]
    LOCAL_LAYER_UNITS_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "r1") (LABEL_TAC "r2"))))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP KUMMER_COORDINATES_DIVISIBLE) THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `wf:B->B` (LABEL_TAC "wf")) THEN
  SUBGOAL_THEN
   `!a j. a IN reps /\ j < t
          ==> ?x. x IN r /\
                  kummer_unit_class (k:A ring,v,mm) (p,f)
                   (\s. (io:B->num->A)
                         (group_div J (act s ((wf:B->B) a)) (wf a)) j) x`
  MP_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:B`; `j:num`] THEN STRIP_TAC THEN
    KUMMER_INST_TAC "rs" [`a:B`] THEN DISCH_TAC THEN
    KUMMER_INST_TAC "fh" [`a:B`] THEN DISCH_TAC THEN
    KUMMER_INST_TAC "wf" [`a:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     (kummer_setting_terms @
      [`f:num`; `act:(A->A)->B->B`; `io:B->num->A`; `(wf:B->B) a`;
       `j:num`]) KUMMER_UNIT_KUMMER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC KUMMER_UNIT_CLASS_EXISTS THEN EXISTS_TAC `b:A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONV_TAC(LAND_CONV(REWRITE_CONV[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
  DISCH_THEN(X_CHOOSE_THEN `xf:B->num->A` (LABEL_TAC "xf")) THEN
  SUBGOAL_THEN
   `{c:num->A | (!j. j < t ==> c j IN r) /\
                (!j. ~(j < t) ==> c j = ring_0 k)}
    HAS_SIZE CARD(r:A->bool) EXP t`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`ring_0 k:A`; `CARD(r:A->bool)`; `r:A->bool`; `t:num`;
      `{j:num | j < t}`] HAS_SIZE_FUNSPACE) THEN
    REWRITE_TAC[HAS_SIZE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[HAS_SIZE];
    ALL_TAC] THEN
  ABBREV_TAC
   `tup = {c:num->A | (!j. j < t ==> c j IN r) /\
                      (!j. ~(j < t) ==> c j = ring_0 k)}` THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `CARD(r:A->bool) EXP t <= p EXP t * (p EXP f) EXP ((p - 1) * t)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `(p * (p EXP f) EXP (p - 1)) EXP t` THEN CONJ_TAC THENL
     [MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[MULT_EXP; EXP_EXP; GSYM MULT_ASSOC; LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\a:B. \j:num. if j < t then (xf:B->num->A) a j else ring_0 k)
          reps = tup`
  MP_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `a:B` THEN
      DISCH_TAC THEN EXPAND_TAC "tup" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN
      KUMMER_INST_TAC "xf" [`a:B`; `j:num`] THEN SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `CARD(IMAGE (\a:B. \j:num. if j < t then (xf:B->num->A) a j
                                else ring_0 k) reps) =
      p EXP t * (p EXP f) EXP ((p - 1) * t)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`\a:B. \j:num. if j < t then (xf:B->num->A) a j else ring_0 k`;
        `reps:B->bool`] CARD_IMAGE_INJ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MAP_EVERY X_GEN_TAC [`a:B`; `a':B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `!j. j < t ==> (xf:B->num->A) a j = xf a' j`
      (LABEL_TAC "xe") THENL
       [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o C AP_THM `j:num`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      KUMMER_INST_TAC "rs" [`a:B`] THEN DISCH_TAC THEN
      KUMMER_INST_TAC "rs" [`a':B`] THEN DISCH_TAC THEN
      KUMMER_INST_TAC "fh" [`a:B`] THEN DISCH_TAC THEN
      KUMMER_INST_TAC "fh" [`a':B`] THEN DISCH_TAC THEN
      KUMMER_INST_TAC "wf" [`a:B`] THEN STRIP_TAC THEN
      KUMMER_INST_TAC "wf" [`a':B`] THEN STRIP_TAC THEN
      ABBREV_TAC `w1 = (wf:B->B) a` THEN
      ABBREV_TAC `w2 = (wf:B->B) a'` THEN
      MP_TAC(ISPECL
       (kummer_setting_terms @
        [`f:num`; `act:(A->A)->B->B`; `io:B->num->A`; `w1:B`; `w2:B`])
       KUMMER_SAME_CHARACTERS) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [MAP_EVERY X_GEN_TAC [`s:A->A`; `j:num`] THEN STRIP_TAC THEN
        KUMMER_INST_TAC "xe" [`j:num`] THEN DISCH_TAC THEN
        KUMMER_INST_TAC "xf" [`a:B`; `j:num`] THEN STRIP_TAC THEN
        KUMMER_INST_TAC "xf" [`a':B`; `j:num`] THEN STRIP_TAC THEN
        KUMMER_INST_TAC "r1" [`(xf:B->num->A) a' j`] THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
          `\s:A->A. (io:B->num->A) (group_div J (act s w1) w1) j`;
          `\s:A->A. (io:B->num->A) (group_div J (act s w2) w2) j`;
          `(xf:B->num->A) a' j`] KUMMER_UNIT_CLASS_UNIQUE) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `s:A->A`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
      USE_THEN "ru" MATCH_MP_TAC THEN EXISTS_TAC `group_div J (w1:B) w2` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(ARITH_RULE `m <= n /\ n <= m ==> m:num = n`) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`IMAGE (\a:B. \j:num. if j < t then (xf:B->num->A) a j
                              else ring_0 k) reps`;
        `tup:(num->A)->bool`] CARD_SUBSET) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "onto") THEN
  SUBGOAL_THEN
   `!j. j < t
        ==> ?x. x IN r /\
                kummer_unit_class (k:A ring,v,mm) (p,f)
                 (\s:A->A. ring_div k (s ((bt:num->A) j)) (bt j)) x`
  MP_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    KUMMER_INST_TAC "bt" [`j:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC KUMMER_UNIT_CLASS_EXISTS THEN
    EXISTS_TAC `(bt:num->A) j` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONV_TAC(LAND_CONV(REWRITE_CONV[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
  DISCH_THEN(X_CHOOSE_THEN `xb:num->A` (LABEL_TAC "xb")) THEN
  SUBGOAL_THEN
   `(\j:num. if j < t then (xb:num->A) j else ring_0 k) IN tup`
  MP_TAC THENL
   [REMOVE_THEN "onto" (K ALL_TAC) THEN EXPAND_TAC "tup" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    KUMMER_INST_TAC "xb" [`j:num`] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "onto" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B`
   (CONJUNCTS_THEN2 (LABEL_TAC "fe") ASSUME_TAC)) THEN
  SUBGOAL_THEN `!j. j < t ==> (xb:num->A) j = (xf:B->num->A) a j`
  (LABEL_TAC "xe") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REMOVE_THEN "fe" (MP_TAC o C AP_THM `j:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  KUMMER_INST_TAC "rs" [`a:B`] THEN DISCH_TAC THEN
  KUMMER_INST_TAC "fh" [`a:B`] THEN DISCH_TAC THEN
  KUMMER_INST_TAC "wf" [`a:B`] THEN STRIP_TAC THEN
  EXISTS_TAC `(wf:B->B) a` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`s:A->A`; `j:num`] THEN STRIP_TAC THEN
  KUMMER_INST_TAC "xe" [`j:num`] THEN DISCH_TAC THEN
  KUMMER_INST_TAC "xf" [`a:B`; `j:num`] THEN STRIP_TAC THEN
  KUMMER_INST_TAC "xb" [`j:num`] THEN STRIP_TAC THEN
  KUMMER_INST_TAC "r1" [`(xf:B->num->A) a j`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `mm:A->bool`; `p:num`; `f:num`;
    `\s:A->A. (io:B->num->A) (group_div J (act s ((wf:B->B) a)) (wf a)) j`;
    `\s:A->A. ring_div k (s ((bt:num->A) j)) (bt j)`;
    `(xf:B->num->A) a j`] KUMMER_UNIT_CLASS_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `s:A->A`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_kummer_trace_saved_interface;;
type_invention_error := mg_cover_kummer_trace_saved_tie;;
