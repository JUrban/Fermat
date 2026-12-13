(* ========================================================================= *)
(* THE INERTIA GROUP OF A PLACE OVER q OF AN ALGEBRAIC CLOSURE OF THE        *)
(* RATIONALS: THE FIXED FIELD, AND THE FUNCTIONS OF X_0(N q) DEFINED OVER    *)
(* IT.                                                                       *)
(*                                                                           *)
(* k0 is an algebraic closure of the rationals (through hq), (v,m) a         *)
(* valuation ring of k0 with its maximal ideal over the prime q, red a       *)
(* residue map of v into a field k (a ring homomorphism with kernel m).      *)
(*                                                                           *)
(*  - QBAR_RATIONAL_SETTING: the Galois group, the decomposition groups and  *)
(*    the inertia groups of k0 over the rationals are those over the prime   *)
(*    subfield, and k0 is Galois over its prime subfield.                    *)
(*  - X0NQ_GROUP_BASE: q is a uniformizer of the field fixed by the inertia  *)
(*    group (a nonzero element of v fixed by inertia is a unit of v times a  *)
(*    power of q), and that field has the full residue field (every residue  *)
(*    class of v has a representative fixed by inertia). Both are theorems   *)
(*    of the tree for the inertia group in its form over the ring of         *)
(*    integers (QBAR_INERTIA_GROUP_FIXED_UNIT, QBAR_INERTIA_GROUP_FIXED_     *)
(*    RESIDUE); the two forms of the group have the same elements            *)
(*    (QBAR_DECOMPOSITION_GROUP_FORMS).                                      *)
(*  - X0NQ_INERTIA_BASE: the same for the set of the pairs (coefficient map  *)
(*    of sg, sg), sg in the inertia group: the base clauses of a group of    *)
(*    automorphisms of a covering by two charts with its inertia subgroup    *)
(*    (curve_cover_group), with pv = q.                                      *)
(*  - X0NQ_ORBIT_FUNCTION: a function of the field generated over a          *)
(*    subfield Kf of k0 by j(q) and j(q^n) is fixed by the coefficient map   *)
(*    of every automorphism of k0 that fixes Kf.                             *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0inst_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0inst_charts.ml";;
type_invention_error := false;;
needs "FLT/qbar.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/valuation_dim.ml";;
type_invention_error := false;;
needs "FLT/nodelocalized.ml";;
type_invention_error := true;;

let mg_x0inst_base_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* An algebraic closure of the rationals (through hq) over its prime         *)
(* subfield: it is Galois, and the Galois group, the decomposition groups    *)
(* and the inertia groups over the rationals are those over the prime        *)
(* subfield.                                                                 *)
(* ------------------------------------------------------------------------- *)

let QBAR_RATIONAL_SETTING = prove
 (`!(k0:B ring) (hq:real->B).
        algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq
        ==> qbar_setting k0 /\
            galois_group (rational_field,k0) hq =
            galois_group (subfield_generated k0 {},k0) I /\
            (!m. decomposition_group (rational_field,k0) hq m =
                 decomposition_group (subfield_generated k0 {},k0) I m) /\
            (!b m. inertia_group (rational_field,k0) hq b m =
                   inertia_group (subfield_generated k0 {},k0) I b m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[field_extension; ring_monomorphism] o
    CONJUNCT1 o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(rational_field,subfield_generated k0 {}) (hq:real->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[field_extension; FIELD_RATIONAL_FIELD;
                 FIELD_SUBFIELD_GENERATED] THEN
    ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension(subfield_generated k0 {},k0) (I:B->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_CLOSURE_CHAR_0_GALOIS THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`hq:real->B`; `I:B->B`; `rational_field`;
                   `subfield_generated (k0:B ring) {}`; `k0:B ring`]
      ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
    ASM_REWRITE_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`] GALOIS_GROUP_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[qbar_setting; decomposition_group; inertia_group]);;

(* ------------------------------------------------------------------------- *)
(* The field fixed by the inertia group: q is a uniformizer, and the residue *)
(* field is the full residue field of v.                                     *)
(* ------------------------------------------------------------------------- *)

let X0NQ_GROUP_BASE = prove
 (`
    !(k:A ring) (k0:B ring) (hq:real->B) q v m (red:B->A).
       field k0 /\ algebraically_closed_field k0 /\
           algebraic_extension(rational_field,k0) hq /\ prime q /\
           valuation_lies_over k0 (v,m) q /\ field k /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       (!a. a IN v ==> (red a = ring_0 k <=> a = ring_0 k0 \/ ~(ring_inv
           k0 a IN v)))
       ==> (!c. c IN v /\ ~(c = ring_0 k0) /\ (!sg. sg IN
           group_carrier(inertia_group (rational_field,k0) hq
           (subring_generated k0 v) m) ==> sg c = c)
                ==> ?j u. u IN v /\ ~(u = ring_0 k0) /\ ring_inv k0 u IN v
                    /\
                c = ring_mul k0 u (ring_pow k0 (ring_of_num k0 q) j)) /\
           (!a. a IN v ==> ?b. b IN v /\ (!sg. sg IN
               group_carrier(inertia_group (rational_field,k0) hq
               (subring_generated k0 v) m) ==> sg b = b) /\ red b = red a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`] QBAR_RATIONAL_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `m:B->bool`; `q:num`]
    QBAR_DECOMPOSITION_GROUP_FORMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `m:B->bool`; `q:num`]
    LOCAL_PLACE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `c:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `q:num`; `v:B->bool`; `m:B->bool`; `c:B`]
      QBAR_INERTIA_GROUP_FIXED_UNIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `u:B`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`j:num`; `u:B`] THEN
    SUBGOAL_THEN `(u:B) IN v /\ ~(u IN m)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `m:B->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW; RING_OF_NUM] THEN
    ASM_SMT_TAC[SUBSET];
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `q:num`; `v:B->bool`; `m:B->bool`; `a:B`]
      QBAR_INERTIA_GROUP_FIXED_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `b:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `m:B->bool`;
                   `red:B->A`] VALUATION_SUBRING_RESIDUE_MAP_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`a:B`; `b:B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* ------------------------------------------------------------------------- *)
(* The pairs (coefficient map of sg, sg) for sg in the inertia group: a      *)
(* statement on all pairs of this set is a statement on all sg.              *)
(* ------------------------------------------------------------------------- *)

let X0NQ_INERTIA_PAIRS_FORALL = prove
 (`!(k0:B ring) (hq:real->B) v m
    (R:((((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool))->(B->B)->bool).
        (!f tg. (f,tg) IN
                {(laurent_coeffmap (k0,k0) sg,sg) | sg |
                 sg IN group_carrier(inertia_group (rational_field,k0) hq
                                       (subring_generated k0 v) m)}
                ==> R f tg) <=>
        (!sg. sg IN group_carrier(inertia_group (rational_field,k0) hq
                                    (subring_generated k0 v) m)
              ==> R (laurent_coeffmap (k0,k0) sg) sg)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `sg:B->B` THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `sg:B->B` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The base clauses of a group of automorphisms of a covering with its       *)
(* inertia subgroup, for the pairs of the inertia group at (v,m) and pv = q. *)
(* ------------------------------------------------------------------------- *)

let X0NQ_INERTIA_BASE = prove
 (`
    !(k:A ring) (k0:B ring) (hq:real->B) q v m (red:B->A).
       field k0 /\ algebraically_closed_field k0 /\
           algebraic_extension(rational_field,k0) hq /\ prime q /\
           valuation_lies_over k0 (v,m) q /\ field k /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       (!a. a IN v ==> (red a = ring_0 k <=> a = ring_0 k0 \/ ~(ring_inv
           k0 a IN v)))
       ==> (!f tg. (f,tg) IN {(laurent_coeffmap (k0,k0) sg,sg) | sg | sg
           IN group_carrier(inertia_group (rational_field,k0) hq
           (subring_generated k0 v) m)} ==> tg(ring_of_num k0 q) = ring_of_num
           k0 q) /\
           (!c. c IN v /\ ~(c = ring_0 k0) /\ (!f tg. (f,tg) IN
               {(laurent_coeffmap (k0,k0) sg,sg) | sg | sg IN
               group_carrier(inertia_group (rational_field,k0) hq
               (subring_generated k0 v) m)} ==> tg c = c)
                ==> ?j u. u IN v /\ ~(u = ring_0 k0) /\ ring_inv k0 u IN v
                    /\
                c = ring_mul k0 u (ring_pow k0 (ring_of_num k0 q) j)) /\
           (!a. a IN v
                ==> ?b. b IN v /\ (!f tg. (f,tg) IN {(laurent_coeffmap
                    (k0,k0) sg,sg) | sg | sg IN group_carrier(inertia_group
                    (rational_field,k0) hq (subring_generated k0 v) m)} ==> tg
                    b = b) /\
                (laurent_const k o red) b = (laurent_const k o red) a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL X0NQ_GROUP_BASE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[X0NQ_INERTIA_PAIRS_FORALL; o_THM] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [valuation_lies_over]) THEN
    MP_TAC(ISPECL [`hq:real->B`; `rational_field`; `k0:B ring`; `k:A ring`;
                   `v:B->bool`; `m:B->bool`; `red:B->A`; `sg:B->B`]
      INERTIA_GROUP_RESIDUE_MAP_FIXED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`hq:real->B`; `rational_field`; `k0:B ring`; `v:B->bool`;
                   `m:B->bool`; `sg:B->B`]
      DECOMPOSITION_GROUP_VALUATION_SUBRING_STABLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM];
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:B`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A function of the field generated over a subfield Kf of k0 by j(q) and    *)
(* j(q^n), n = N q, is fixed by the coefficient map of every automorphism of *)
(* k0 that fixes Kf.                                                         *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ORBIT_FUNCTION = prove
 (`
    !(k0:B ring) (hq:real->B) N q Kf sg f.
       field k0 /\ algebraically_closed_field k0 /\
           algebraic_extension(rational_field,k0) hq /\ Kf subfield_of k0 /\
       sg IN group_carrier(galois_group (rational_field,k0) hq) /\
       (!z. z IN Kf ==> sg z = z) /\ f IN node_field_over k0 (N * q) Kf
       ==> laurent_coeffmap (k0,k0) sg f = f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[node_field_over; IN_GALOIS_GROUP] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k0,k0) (sg:B->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k0:B ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  (* A series whose coefficients are fixed by sg is fixed.                 *)
  SUBGOAL_THEN
   `!x. x IN ring_carrier(laurent_field k0) /\
        (!i. (sg:B->B) (laurent_coeff k0 i x) = laurent_coeff k0 i x)
        ==> laurent_coeffmap (k0,k0) sg x = x`
  (LABEL_TAC "fix") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN
    EXISTS_TAC `k0:B ring` THEN
    MP_TAC(ISPECL [`k0:B ring`; `k0:B ring`; `sg:B->B`;
                   `x:((1->num)->B)#((1->num)->B)->bool`]
      LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. (sg:B->B) (laurent_coeff k0 t (modular_jq k0)) =
        laurent_coeff k0 t (modular_jq k0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_coeffmap (k0:B ring,k0) sg`;
    `\x:((1->num)->B)#((1->num)->B)->bool. x`;
    `laurent_field (k0:B ring)`; `laurent_field (k0:B ring)`;
    `IMAGE (laurent_const (k0:B ring)) Kf UNION
     {modular_jq k0, laurent_qexpand k0 (N * q) (modular_jq k0)}`]
   RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
  ASM_SIMP_TAC[LAURENT_FIELD; RING_HOMOMORPHISM_LAURENT_COEFFMAP;
               RING_HOMOMORPHISM_ID] THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `f:((1->num)->B)#((1->num)->B)->bool`) THEN
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE; IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2
   (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)
   (DISJ_CASES_THEN SUBST_ALL_TAC))) THENL
   [SUBGOAL_THEN `(z:B) IN ring_carrier k0` ASSUME_TAC THENL
     [UNDISCH_TAC `(Kf:B->bool) subfield_of k0` THEN
      REWRITE_TAC[subfield_of; subring_of; SUBSET] THEN ASM_SMT_TAC[];
      ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST]];
    MATCH_MP_TAC MODULAR_JQ_COEFFMAP THEN ASM_REWRITE_TAC[];
    ASM_CASES_TAC `N * q = 0` THENL
     [ALL_TAC;
      ASM_SIMP_TAC[LAURENT_COEFFMAP_QEXPAND; MODULAR_JQ_COEFFMAP]] THEN
    USE_THEN "fix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[laurent_qexpand] THEN
    MP_TAC(ISPECL
     [`k0:B ring`;
      `\i:int. if &0 divides i
               then laurent_coeff (k0:B ring) (i div &0) (modular_jq k0)
               else ring_0 k0`; `&0:int`] LAURENT_OF) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN GEN_TAC THENL
       [REPEAT COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_0; RING_OF_INT; LAURENT_COEFF_IN_CARRIER];
        REWRITE_TAC[INT_DIVIDES_ZERO] THEN DISCH_TAC THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        UNDISCH_TAC `(i:int) < &0` THEN ASM_REWRITE_TAC[INT_LT_REFL]];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0]]);;

the_interface := mg_x0inst_base_saved_interface;;
type_invention_error := mg_x0inst_base_saved_tie;;
