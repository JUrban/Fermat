(* ========================================================================= *)
(* The Hecke correspondence at q on data of classes of J_1(M).               *)
(*                                                                           *)
(* A class y of J_1(M) over k has the data (d,f) at the level n over a       *)
(* subfield kr of c when n d = div f for a divisor d of degree 0 of the      *)
(* function field of X_1(M) over kr whose lift to c is linearly equivalent   *)
(* to the lift of a divisor of y (jone_level_data). The main theorem         *)
(* (JONE_LEVEL_DATA_HECKE): then T_q y has the data (T_q d, N f), T_q d the  *)
(* Hecke correspondence on divisors over kr and N f the norm, along the      *)
(* inclusion of the field of X_1(M) in the field of the group Gamma_1(M)     *)
(* INTER Gamma_0(M q), of the function f(t^q).                               *)
(*                                                                           *)
(* Section 1: trace and norm commute with a base change of a finite field    *)
(* extension when the degree is kept and the image spans.                    *)
(* Section 2: the divisor of a norm under a correspondence of curves: if a   *)
(* d = div x then a (j2_* j1^* d) is the divisor of the norm along j2 of j1  *)
(* x.                                                                        *)
(* Section 3: the Hecke correspondence at q on divisors of X_1(M) over any   *)
(* field with a homomorphism from the rationals.                             *)
(* Section 4: the correspondence and the lift of divisors: along an          *)
(* algebraic extension of the constants (on divisors with a multiple that    *)
(* is principal: both sides are the divisor of one norm, and divisors have   *)
(* no torsion), and along a homomorphism of algebraically closed fields.     *)
(* Section 5: the data of T_q y; data of the unit class from a function.     *)
(*                                                                           *)
(* The texts are read under prioritize_num with type_invention_error on;     *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)

let mg_g6_tq_hecke_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_dict_mul.ml";;
type_invention_error := false;;
needs "FLT/mg_lat_compare.ml";;
type_invention_error := false;;
needs "FLT/mg_ops_inputs.ml";;
type_invention_error := false;;
needs "FLT/mg_ops_degree_beta.ml";;
type_invention_error := mg_g6_tq_hecke_saved_tie;;

let mg_g6_tq_hecke_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. Trace and norm under base change.                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let l be a finite extension of the field k through h, and let u : k -> k' *)
(* and f : l -> l' be ring homomorphisms into a field k' and a ring l' over  *)
(* it through h', with f o h = h' o u. If l' has the degree of l and is      *)
(* spanned over k' by the image of f, then a basis of l goes to a basis of   *)
(* l', so trace and norm commute with u and f.                               *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_TRACE_NORM_BASE_CHANGE_SPAN = prove
 (`!(h:A->B) (h':C->D) (u:A->C) (f:B->D) k l k' l' x.
        finite_extension (k,l) h /\
        field k' /\ ring_homomorphism (k',l') h' /\
        ring_homomorphism (k,k') u /\ ring_homomorphism (l,l') f /\
        (!a. a IN ring_carrier k ==> f (h a) = h' (u a)) /\
        extension_degree (k',l') h' = extension_degree (k,l) h /\
        ring_carrier l' SUBSET
        ring_span (k',l') h' (IMAGE f (ring_carrier l)) /\
        x IN ring_carrier l
        ==> algebra_trace (k',l') h' (f x) = u (algebra_trace (k,l) h x) /\
            algebra_norm (k',l') h' (f x) = u (algebra_norm (k,l) h x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `bs:num->B` o
    MATCH_MP FINITE_EXTENSION_FREE_BASIS) THEN
  ABBREV_TAC `n = extension_degree (k,l) (h:A->B)` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  SUBGOAL_THEN `!i. i < n ==> (f:B->D) ((bs:num->B) i) IN ring_carrier l'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `bs:num->B`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FREE_BASIS_SPANNING_DEGREE THEN ASM_REWRITE_TAC[o_THM] THEN
  X_GEN_TAC `y:D` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(y:D) IN ring_span (k',l') (h':C->D) (IMAGE (f:B->D) (ring_carrier l))`
  MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  POP_ASSUM(K ALL_TAC) THEN SPEC_TAC(`y:D`,`y:D`) THEN
  MATCH_MP_TAC ring_span_INDUCT THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `\i:num. ring_0 (k':C ring)` THEN REWRITE_TAC[RING_0] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(h':C->D) (ring_0 k') = ring_0 l'` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ASM_SIMP_TAC[RING_MUL_LZERO]];
    REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN X_GEN_TAC `z:B` THEN
    DISCH_TAC THEN DISCH_TAC THEN
    EXISTS_TAC
     `\i:num. (u:A->C) (basis_coordinates (k,l) (h:A->B) n bs z i)` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!i. basis_coordinates (k,l) (h:A->B) n bs z i IN ring_carrier k`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[BASIS_COORDINATES_IN_CARRIER]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\i:num. ring_mul l ((h:A->B) (basis_coordinates (k,l) h n bs z i))
                         ((bs:num->B) i)`;
      `{i:num | i < n}`]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (ASSUME `ring_homomorphism (l,l') (f:B->D)`))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `bs:num->B`;
                   `z:B`] BASIS_COORDINATES_EXPAND) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM; o_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(h:A->B) (basis_coordinates (k,l) h n bs z i) IN ring_carrier l`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`(h:A->B) (basis_coordinates (k,l) h n bs z i)`; `(bs:num->B) i`]
     (MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism (l,l') (f:B->D)`))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`y1:D`; `y2:D`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `c1:num->C` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
     (X_CHOOSE_THEN `c2:num->C` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    EXISTS_TAC `\i:num. ring_add k' ((c1:num->C) i) (c2 i)` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`h':C->D`; `k':C ring`; `l':D ring`; `{i:num | i < n}`;
                   `c1:num->C`; `c2:num->C`; `\i:num. (f:B->D) (bs i)`]
      EXTENSION_LINCOMB_ADD) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    MAP_EVERY X_GEN_TAC [`a:C`; `y1:D`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `c1:num->C` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    EXISTS_TAC `\i:num. ring_mul k' (a:C) ((c1:num->C) i)` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`h':C->D`; `k':C ring`; `l':D ring`; `{i:num | i < n}`;
                   `a:C`; `c1:num->C`; `\i:num. (f:B->D) (bs i)`]
      EXTENSION_LINCOMB_LMUL) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The same when l' is generated as a ring by the images of k' and of l (l'  *)
(* is a compositum): the span over k' of the image of f is then a subring    *)
(* that holds both images.                                                   *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_TRACE_NORM_BASE_CHANGE = prove
 (`!(h:A->B) (h':C->D) (u:A->C) (f:B->D) k l k' l' x.
        finite_extension (k,l) h /\
        field k' /\ ring_homomorphism (k',l') h' /\
        ring_homomorphism (k,k') u /\ ring_homomorphism (l,l') f /\
        (!a. a IN ring_carrier k ==> f (h a) = h' (u a)) /\
        extension_degree (k',l') h' = extension_degree (k,l) h /\
        ring_carrier l' SUBSET
        ring_carrier
         (subring_generated l'
           (IMAGE h' (ring_carrier k') UNION IMAGE f (ring_carrier l))) /\
        x IN ring_carrier l
        ==> algebra_trace (k',l') h' (f x) = u (algebra_trace (k,l) h x) /\
            algebra_norm (k',l') h' (f x) = u (algebra_norm (k,l) h x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ALGEBRA_TRACE_NORM_BASE_CHANGE_SPAN THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC SUBSET_TRANS
   `ring_carrier
     (subring_generated l'
       (IMAGE (h':C->D) (ring_carrier k') UNION
        IMAGE (f:B->D) (ring_carrier l)))` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l
        ==> (f:B->D) y IN
            ring_span (k',l') (h':C->D) (IMAGE f (ring_carrier l))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SPAN_INC THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_1 l' IN
    ring_span (k',l') (h':C->D) (IMAGE (f:B->D) (ring_carrier l))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_1 l' = (f:B->D) (ring_1 l)` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_1]; ASM_SIMP_TAC[RING_1]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h':C->D) a IN ring_carrier l'` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `(h':C->D) a = ring_mul l' (h' a) (ring_1 l')` SUBST1_TAC
    THENL [ASM_SIMP_TAC[RING_MUL_RID]; ALL_TAC] THEN
    MATCH_MP_TAC RING_SPAN_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[subring_of; RING_SPAN_SUBSET; RING_SPAN_0] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SPAN_NEG THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[RING_SPAN_ADD];
    MATCH_MP_TAC RING_SPAN_MUL_CLOSED_GENERATORS THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y1:B` THEN DISCH_TAC THEN X_GEN_TAC `y2:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul l' ((f:B->D) y1) (f y2) = f (ring_mul l y1 y2)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]; ASM_SIMP_TAC[RING_MUL]]]);;

(* ========================================================================= *)
(* Section 2. A correspondence of curves on divisors. Two maps j1, j2 : l    *)
(* -> l' of function fields over k that agree on the constants give the      *)
(* correspondence d |-> j2_* (j1^* d): the pushforward along j2 of the       *)
(* pullback along j1.                                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* It carries divisors to divisors and multiplies degrees by the degree of   *)
(* j1.                                                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_CORRESPONDENCE_DIVISOR = prove
 (`!k l l' (h:A->B) (j1:B->C) (j2:B->C) d.
        field_extension (k,l) h /\ finite_extension (l,l') j1 /\
        algebraic_extension (l,l') j2 /\
        (!c. c IN ring_carrier k ==> j2 (h c) = j1 (h c)) /\
        (!v. curve_place (k,l) h v
             ==> nsum {w | curve_place (k,l') (j1 o h) w /\
                           !x. x IN ring_carrier l ==> (j1 x IN w <=> x IN v)}
                      (\w. ramification_index
                            (subring_generated l v,subring_generated l' w) j1
                            {y | y IN w /\
                                 (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                           curve_place_degree (k,l') (j1 o h) w) =
                 extension_degree (l,l') j1 * curve_place_degree (k,l) h v) /\
        d IN group_carrier (free_abelian_group {v | curve_place (k,l) h v})
        ==> curve_divisor_pushforward (l,l') j2
              (curve_divisor_pullback (k,l,l') h j1 d) IN
            group_carrier (free_abelian_group {v | curve_place (k,l) h v}) /\
            curve_divisor_degree (k,l) h
              (curve_divisor_pushforward (l,l') j2
                (curve_divisor_pullback (k,l,l') h j1 d)) =
            &(extension_degree (l,l') j1) * curve_divisor_degree (k,l) h d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j2:B->C) o (h:A->B)`;
                 `(j1:B->C) o (h:A->B)`] CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                 `d:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                 `d:(B->bool)frag`] CURVE_DIVISOR_DEGREE_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j2:B->C`;
                 `curve_divisor_pullback (k,l,l') (h:A->B) (j1:B->C) d`]
    CURVE_DIVISOR_PUSHFORWARD_DIVISOR) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j2:B->C`;
                 `curve_divisor_pullback (k,l,l') (h:A->B) (j1:B->C) d`]
    CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The divisor of a norm: if a d is the divisor of x, then a times the image *)
(* of d is the divisor of the norm along j2 of j1 x, for j2 separable: the   *)
(* pullback of the divisor of x is the divisor of j1 x                       *)
(* (CURVE_DIVISOR_PULLBACK_ORD) and the pushforward of a divisor of y is the *)
(* divisor of the norm of y (CURVE_DIVISOR_PUSHFORWARD_NORM).                *)
(* ------------------------------------------------------------------------- *)

let CURVE_CORRESPONDENCE_NORM_ORD = prove
 (`!k l l' (h:A->B) (j1:B->C) (j2:B->C) a x d.
        field_extension (k,l) h /\ finite_extension (l,l') j1 /\
        finite_extension (l,l') j2 /\ separable_extension (l,l') j2 /\
        (!c. c IN ring_carrier k ==> j2 (h c) = j1 (h c)) /\
        x IN ring_carrier l /\
        (!v. curve_place (k,l) h v ==> a * dest_frag d v = curve_ord l v x)
        ==> !v. curve_place (k,l) h v
                ==> a * dest_frag
                          (curve_divisor_pushforward (l,l') j2
                            (curve_divisor_pullback (k,l,l') h j1 d)) v =
                    curve_ord l v (algebra_norm (l,l') j2 (j1 x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!v. a * dest_frag (curve_divisor_pushforward (l,l') (j2:B->C)
                 (curve_divisor_pullback (k,l,l') (h:A->B) (j1:B->C) d)) v =
        dest_frag (curve_divisor_pushforward (l,l') j2
                 (curve_divisor_pullback (k,l,l') h j1 (frag_cmul a d))) v`
   (fun th -> REWRITE_TAC[th]) THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`]
      CURVE_DIVISOR_PULLBACK_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[th; CURVE_DIVISOR_PUSHFORWARD_LINEAR; DEST_FRAG_CMUL]);
    ALL_TAC] THEN
  ABBREV_TAC `da = frag_cmul a (d:(B->bool)frag)` THEN
  SUBGOAL_THEN
   `!v. curve_place (k,l) (h:A->B) v
        ==> dest_frag (da:(B->bool)frag) v = curve_ord l v x`
  ASSUME_TAC THENL
   [EXPAND_TAC "da" THEN ASM_SIMP_TAC[DEST_FRAG_CMUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j2:B->C) o (h:A->B)`;
                 `(j1:B->C) o (h:A->B)`] CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[o_THM]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN `(j1:B->C) x IN ring_carrier l'` ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j2:B->C`; `(j1:B->C) x`;
    `curve_divisor_pullback (k,l,l') (h:A->B) (j1:B->C) da`]
   CURVE_DIVISOR_PUSHFORWARD_NORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                   `da:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_DIVISOR_PULLBACK_ORD THEN ASM_REWRITE_TAC[];
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

(* ========================================================================= *)
(* Section 3. The Hecke correspondence at q on divisors of X_1(M) over a     *)
(* field k with a homomorphism h from the rationals.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The roof in the form of the proofs: the two fields are the q-expansion    *)
(* fields of Gamma_1(M) and of Gamma_1(M) INTER Gamma_0(M q), the first map  *)
(* is the inclusion and the second is z(t) |-> z(t^q); with the properties   *)
(* of X1_HECKE_CORRESPONDENCE_MAPS, separability of the inclusion, and the   *)
(* degree of the inclusion, which is the degree over the rationals.          *)
(* ------------------------------------------------------------------------- *)

let X1_HECKE_ROOF_FACTS = prove
 (`!(k:B ring) (h:real->B) M q.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
     ~(q = 0)
     ==> x1_function_field_bar k h M =
         qexp_function_field_c k (congruence_subgroup_1 M) /\
         laurent_base_change (rational_field,k) h
          (x1x0_function_field_c rational_field M (M * q)) =
         qexp_function_field_c k
             (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)) /\
         (!d. hecke_div_one_bar k h M q d =
              curve_divisor_pushforward
               (qexp_function_field_c k (congruence_subgroup_1 M),
                qexp_function_field_c k
                    (congruence_subgroup_1 M INTER
                     congruence_subgroup_0 (M * q))) I
               (curve_divisor_pullback
                 (k,qexp_function_field_c k (congruence_subgroup_1 M),
                  qexp_function_field_c k
                      (congruence_subgroup_1 M INTER
                       congruence_subgroup_0 (M * q)))
                 (laurent_const k) (laurent_qexpand k q) d)) /\
         field_extension (k,qexp_function_field_c k (congruence_subgroup_1 M))
                         (laurent_const k) /\
         separable_extension
          (qexp_function_field_c k (congruence_subgroup_1 M),
           qexp_function_field_c k
               (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))) I
                   /\
         extension_degree
          (qexp_function_field_c k (congruence_subgroup_1 M),
           qexp_function_field_c k
               (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))) I
                   =
         extension_degree
          (qexp_function_field_c rational_field (congruence_subgroup_1 M),
           qexp_function_field_c rational_field
            (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))) I /\
         finite_extension
          (qexp_function_field_c k (congruence_subgroup_1 M),
           qexp_function_field_c k
               (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))
          (laurent_qexpand k q) /\
         algebraic_extension
          (qexp_function_field_c k (congruence_subgroup_1 M),
           qexp_function_field_c k
               (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))
          (laurent_qexpand k q) /\
         finite_extension
          (qexp_function_field_c k (congruence_subgroup_1 M),
           qexp_function_field_c k
               (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))) I
                   /\
         algebraic_extension
          (qexp_function_field_c k (congruence_subgroup_1 M),
           qexp_function_field_c k
               (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))) I
                   /\
         (!c. c IN ring_carrier k
              ==> laurent_qexpand k q (laurent_const k c) =
                  laurent_const k c) /\
         (!c. c IN ring_carrier k
              ==> I (laurent_const k c) = laurent_const k c) /\
         (!v. curve_place (k,qexp_function_field_c k (congruence_subgroup_1 M))
                (laurent_const k) v
              ==> nsum {w | curve_place
                             (k,qexp_function_field_c k
                                 (congruence_subgroup_1 M INTER
                                  congruence_subgroup_0 (M * q)))
                             (laurent_qexpand k q o laurent_const k) w /\
                            !x. x IN ring_carrier
                                      (qexp_function_field_c k
                                       (congruence_subgroup_1 M))
                                ==> (laurent_qexpand k q x IN w <=>
                                     x IN v)}
                       (\w. ramification_index
                             (subring_generated
                               (qexp_function_field_c k
                                (congruence_subgroup_1 M)) v,
                              subring_generated
                               (qexp_function_field_c k
                                 (congruence_subgroup_1 M INTER
                                  congruence_subgroup_0 (M * q))) w)
                             (laurent_qexpand k q)
                             {y | y IN w /\
                                  (y = ring_0
                                        (qexp_function_field_c k
                                          (congruence_subgroup_1 M INTER
                                              congruence_subgroup_0 (M * q)))
                                                  \/
                                   ~(ring_inv
                                      (qexp_function_field_c k
                                        (congruence_subgroup_1 M INTER
                                            congruence_subgroup_0 (M * q))) y
                                                IN
                                     w))} *
                            curve_place_degree
                             (k,qexp_function_field_c k
                                 (congruence_subgroup_1 M INTER
                                  congruence_subgroup_0 (M * q)))
                             (laurent_qexpand k q o laurent_const k) w) =
                  extension_degree
                   (qexp_function_field_c k (congruence_subgroup_1 M),
                    qexp_function_field_c k
                        (congruence_subgroup_1 M INTER
                         congruence_subgroup_0 (M * q)))
                   (laurent_qexpand k q) *
                  curve_place_degree
                      (k,qexp_function_field_c k (congruence_subgroup_1 M))
                   (laurent_const k) v) /\
         (!d. d IN curve_principal_divisors
                    (k,qexp_function_field_c k
                        (congruence_subgroup_1 M INTER
                         congruence_subgroup_0 (M * q)))
                    (I o laurent_const k)
              ==> curve_divisor_pushforward
                   (qexp_function_field_c k (congruence_subgroup_1 M),
                    qexp_function_field_c k
                        (congruence_subgroup_1 M INTER
                         congruence_subgroup_0 (M * q)))
                   I d IN
                  curve_principal_divisors
                   (k,qexp_function_field_c k (congruence_subgroup_1 M))
                       (laurent_const k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `hecke_beta_one_defined M q` ASSUME_TAC THENL
   [ASM_SIMP_TAC[HECKE_BETA_ONE_DEFINED_OF_NE_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_alpha_one_bar (k:B ring) M q = I /\
    hecke_beta_one_bar (k:B ring) M q = laurent_qexpand k q`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; hecke_alpha_one_bar; hecke_beta_one_bar;
                    hecke_beta_one_bar_of; hecke_beta_one_bar_ring_hom_of;
                    I_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`]
    X1_HECKE_CORRESPONDENCE_MAPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `q:num`]
    LAURENT_BASE_CHANGE_X1_HECKE_DEGREES) THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `field_extension
       (k:B ring,qexp_function_field_c k (congruence_subgroup_1 M))
                    (laurent_const k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `separable_extension
     (qexp_function_field_c (k:B ring) (congruence_subgroup_1 M),
      qexp_function_field_c k
          (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL
     [`k:B ring`; `qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)`;
      `laurent_const (k:B ring)`] RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 FIELD_IMP_NONTRIVIAL_RING] THEN
    MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[hecke_div_one_bar; x1_function_field_bar;
                  x1_function_field; x1_function_field_c;
                  x1x0_function_field_c] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C]);;

(* ------------------------------------------------------------------------- *)
(* The correspondence carries divisors to divisors and degree 0 to degree 0. *)
(* ------------------------------------------------------------------------- *)

let HECKE_DIV_ONE_BAR_DIVISOR = prove
 (`!(k:B ring) (h:real->B) M q d.
        field k /\ ring_homomorphism (rational_field,k) h /\
        ~(M = 0) /\ ~(q = 0) /\
        d IN group_carrier
              (free_abelian_group
                {v | curve_place (k,x1_function_field_bar k h M)
                                 (laurent_const k) v})
        ==> hecke_div_one_bar k h M q d IN
            group_carrier
             (free_abelian_group
               {v | curve_place (k,x1_function_field_bar k h M)
                                (laurent_const k) v}) /\
            (curve_divisor_degree (k,x1_function_field_bar k h M)
               (laurent_const k) d = &0
             ==> curve_divisor_degree (k,x1_function_field_bar k h M)
                   (laurent_const k) (hecke_div_one_bar k h M q d) = &0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`]
    X1_HECKE_ROOF_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th] THEN STRIP_ASSUME_TAC th) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)`;
    `qexp_function_field_c (k:B ring)
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`;
    `laurent_const (k:B ring)`; `laurent_qexpand (k:B ring) q`;
    `I:g6d_lb->g6d_lb`; `d:(g6d_lb->bool)frag`]
   CURVE_CORRESPONDENCE_DIVISOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The divisor of a norm: if a d is the divisor of f, then a T_q d is the    *)
(* divisor of the norm along the inclusion of f(t^q).                        *)
(* ------------------------------------------------------------------------- *)

let HECKE_DIV_ONE_BAR_NORM_ORD = prove
 (`!(k:B ring) (h:real->B) M q a d f.
        field k /\ ring_homomorphism (rational_field,k) h /\
        ~(M = 0) /\ ~(q = 0) /\
        f IN ring_carrier (x1_function_field_bar k h M) /\
        (!v. curve_place (k,x1_function_field_bar k h M) (laurent_const k) v
             ==> a * dest_frag d v =
                 curve_ord (x1_function_field_bar k h M) v f)
        ==> !v. curve_place (k,x1_function_field_bar k h M)
                            (laurent_const k) v
                ==> a * dest_frag (hecke_div_one_bar k h M q d) v =
                    curve_ord (x1_function_field_bar k h M) v
                      (algebra_norm
                        (x1_function_field_bar k h M,
                         laurent_base_change (rational_field,k) h
                          (x1x0_function_field_c rational_field M (M * q)))
                        I (laurent_qexpand k q f))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`]
    X1_HECKE_ROOF_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th] THEN STRIP_ASSUME_TAC th) THEN
  STRIP_TAC THEN MATCH_MP_TAC CURVE_CORRESPONDENCE_NORM_ORD THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The correspondence is additive: differences.                              *)
(* ------------------------------------------------------------------------- *)

let HECKE_DIV_ONE_BAR_SUB = prove
 (`!(k:B ring) (h:real->B) M q d1 d2.
        field k /\ ring_homomorphism (rational_field,k) h /\
        ~(M = 0) /\ ~(q = 0)
        ==> hecke_div_one_bar k h M q (frag_sub d1 d2) =
            frag_sub (hecke_div_one_bar k h M q d1)
                     (hecke_div_one_bar k h M q d2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`]
    X1_HECKE_ROOF_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th] THEN STRIP_ASSUME_TAC th) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)`;
    `qexp_function_field_c (k:B ring)
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`;
    `laurent_const (k:B ring)`; `laurent_qexpand (k:B ring) q`]
   CURVE_DIVISOR_PULLBACK_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[th; CURVE_DIVISOR_PUSHFORWARD_LINEAR]));;

(* ========================================================================= *)
(* Section 4. The correspondence and extensions of the field of constants.   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Along an algebraic extension f : k -> k' of the constants, the norm of    *)
(* the roof (along the inclusion) commutes with the coefficient map: the     *)
(* degree of the inclusion is the rational degree over both fields, and the  *)
(* upper field over k' is the ring generated by the image of the upper field *)
(* over k and the constants (G6D_QEXP_EXTENSION).                            *)
(* ------------------------------------------------------------------------- *)

let X1_HECKE_NORM_COEFFMAP = prove
 (`!(k:A ring) (k':B ring) (h:real->A) (f:A->B) M q x.
        field k /\ field k' /\ ring_homomorphism (rational_field,k) h /\
        ring_homomorphism (k,k') f /\ algebraic_extension (k,k') f /\
        ~(M = 0) /\ ~(q = 0) /\
        x IN ring_carrier
              (qexp_function_field_c k
               (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))
        ==> algebra_norm
             (qexp_function_field_c k' (congruence_subgroup_1 M),
              qexp_function_field_c k'
                  (congruence_subgroup_1 M INTER
                   congruence_subgroup_0 (M * q))) I
             (laurent_coeffmap (k,k') f x) =
            laurent_coeffmap (k,k') f
             (algebra_norm
               (qexp_function_field_c k (congruence_subgroup_1 M),
                qexp_function_field_c k
                    (congruence_subgroup_1 M INTER
                     congruence_subgroup_0 (M * q))) I
               x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (rational_field,k') ((f:A->B) o (h:real->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`; `q:num`]
    X1_HECKE_ROOF_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 5 ths; el 8 ths]) THEN
  MP_TAC(ISPECL [`k':B ring`; `(f:A->B) o (h:real->A)`; `M:num`; `q:num`]
    X1_HECKE_ROOF_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 3 ths; el 5 ths; el 8 ths]) THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `f:A->B`; `congruence_subgroup_1 M`]
    G6D_QEXP_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o el 3 o CONJUNCTS) THEN
  SUBGOAL_THEN `field
      (qexp_function_field_c (k':B ring) (congruence_subgroup_1 M))`
  ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (qexp_function_field_c (k':B ring) (congruence_subgroup_1 M),
      qexp_function_field_c k'
          (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))
     (I:g6d_lb->g6d_lb) /\
    ring_homomorphism
     (qexp_function_field_c (k:A ring) (congruence_subgroup_1 M),
      qexp_function_field_c (k':B ring) (congruence_subgroup_1 M))
     (laurent_coeffmap (k,k') (f:A->B))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `f:A->B`;
                 `congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)`]
                 G6D_QEXP_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
     (CONJUNCT2(CONJUNCT2(REWRITE_RULE[field_extension] (el 3 ths))))) THEN
    SUBGOAL_THEN
     `ring_carrier
       (qexp_function_field_c (k':B ring)
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))
      SUBSET
      ring_carrier
       (subring_generated
         (qexp_function_field_c k'
          (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))
         (IMAGE (I:g6d_lb->g6d_lb)
                (ring_carrier
                 (qexp_function_field_c k' (congruence_subgroup_1 M))) UNION
          IMAGE (laurent_coeffmap (k,k') (f:A->B))
                (ring_carrier
                  (qexp_function_field_c (k:A ring)
                    (congruence_subgroup_1 M INTER
                     congruence_subgroup_0 (M * q))))))`
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM(el 6 ths)] THEN
      MATCH_MP_TAC SUBRING_GENERATED_MONO THEN REWRITE_TAC[IMAGE_I] THEN
      SUBGOAL_THEN
       `IMAGE (laurent_const (k':B ring)) (ring_carrier k') SUBSET
        ring_carrier (qexp_function_field_c k' (congruence_subgroup_1 M))`
      MP_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                      RING_HOMOMORPHISM_IN_CARRIER];
        SET_TAC[]];
      ALL_TAC]) THEN
  MP_TAC(ISPECL
   [`I:g6d_la->g6d_la`; `I:g6d_lb->g6d_lb`;
    `laurent_coeffmap (k:A ring,k':B ring) f`;
    `laurent_coeffmap (k:A ring,k':B ring) f`;
    `qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)`;
    `qexp_function_field_c (k:A ring)
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`;
    `qexp_function_field_c (k':B ring) (congruence_subgroup_1 M)`;
    `qexp_function_field_c (k':B ring)
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`;
    `x:g6d_la`] ALGEBRA_TRACE_NORM_BASE_CHANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[I_THM]; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The same for the norm of x(t^q), x in the function field of X_1(M), in    *)
(* the forms of the Hecke correspondence.                                    *)
(* ------------------------------------------------------------------------- *)

let X1_HECKE_NORM_QEXPAND_COEFFMAP = prove
 (`!(k:A ring) (k':B ring) (h:real->A) (f:A->B) M q x.
        field k /\ field k' /\ ring_homomorphism (rational_field,k) h /\
        ring_homomorphism (k,k') f /\ algebraic_extension (k,k') f /\
        ~(M = 0) /\ ~(q = 0) /\
        x IN ring_carrier (x1_function_field_bar k h M)
        ==> algebra_norm
             (x1_function_field_bar k' (f o h) M,
              laurent_base_change (rational_field,k') (f o h)
               (x1x0_function_field_c rational_field M (M * q))) I
             (laurent_qexpand k' q (laurent_coeffmap (k,k') f x)) =
            laurent_coeffmap (k,k') f
             (algebra_norm
               (x1_function_field_bar k h M,
                laurent_base_change (rational_field,k) h
                 (x1x0_function_field_c rational_field M (M * q))) I
               (laurent_qexpand k q x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (rational_field,k') ((f:A->B) o (h:real->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`; `q:num`]
    X1_HECKE_ROOF_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    RULE_ASSUM_TAC(REWRITE_RULE[el 0 ths]) THEN
    REWRITE_TAC[el 0 ths; el 1 ths] THEN ASSUME_TAC(el 6 ths)) THEN
  MP_TAC(ISPECL [`k':B ring`; `(f:A->B) o (h:real->A)`; `M:num`; `q:num`]
    X1_HECKE_ROOF_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    REWRITE_TAC[el 0 ths; el 1 ths]) THEN
  SUBGOAL_THEN `(x:g6d_la) IN ring_carrier (laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(x:g6d_la) IN
      ring_carrier
          (qexp_function_field_c (k:A ring) (congruence_subgroup_1 M))` THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `f:A->B`; `q:num`; `x:g6d_la`]
    LAURENT_COEFFMAP_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC X1_HECKE_NORM_COEFFMAP THEN EXISTS_TAC `h:real->A` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[finite_extension; field_extension;
                RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The correspondence commutes with the lift of divisors along an algebraic  *)
(* extension f : k -> k' of the constants, on a divisor d with a d = div x,  *)
(* a not 0. At a place w of the field over k' with the place v below it, a   *)
(* times the value of T_q (lift d) at w and a times the value of T_q d at v  *)
(* are the orders at w and at v of the norm of x(t^q) over k' and over k:    *)
(* the norm commutes with the coefficient map, and orders are kept along a   *)
(* constant field extension (G6D_X1_LIFT).                                   *)
(* ------------------------------------------------------------------------- *)

let HECKE_DIV_ONE_BAR_LIFTS_ALGEBRAIC = prove
 (`!(k:A ring) (k':B ring) (h:real->A) (f:A->B) M q a d dc x.
        field k /\ field k' /\ ring_homomorphism (rational_field,k) h /\
        ring_homomorphism (k,k') f /\ algebraic_extension (k,k') f /\
        ~(M = 0) /\ ~(q = 0) /\ ~(a = &0) /\
        x IN ring_carrier (x1_function_field_bar k h M) /\
        (!v. curve_place (k,x1_function_field_bar k h M) (laurent_const k) v
             ==> a * dest_frag d v =
                 curve_ord (x1_function_field_bar k h M) v x) /\
        curve_divisor_lifts (k',x1_function_field_bar k' (f o h) M)
          (laurent_const k')
          (x1_function_field_bar k h M,laurent_coeffmap (k,k') f) d dc
        ==> curve_divisor_lifts (k',x1_function_field_bar k' (f o h) M)
              (laurent_const k')
              (x1_function_field_bar k h M,laurent_coeffmap (k,k') f)
              (hecke_div_one_bar k h M q d)
              (hecke_div_one_bar k' (f o h) M q dc)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "ord" o check (is_forall o concl)) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dcv") o
    GEN_REWRITE_RULE I [curve_divisor_lifts]) THEN
  SUBGOAL_THEN
   `ring_homomorphism (rational_field,k') ((f:A->B) o (h:real->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:real->A`; `f:A->B`; `M:num`]
    G6D_X1_LIFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "la" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:real->A`; `f:A->B`; `M:num`]
    G6D_X1_COEFFMAP_HOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  REWRITE_TAC[curve_divisor_lifts] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k':B ring`; `(f:A->B) o (h:real->A)`; `M:num`; `q:num`;
                   `dc:(g6d_lb->bool)frag`] HECKE_DIV_ONE_BAR_DIVISOR) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:g6d_lb->bool` THEN DISCH_TAC THEN
  USE_THEN "la" (MP_TAC o SPEC `w:g6d_lb->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `v = {y | y IN ring_carrier (x1_function_field_bar (k:A ring) h M) /\
             laurent_coeffmap (k,k') (f:A->B) y IN w}` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`; `q:num`; `a:int`;
                 `d:(g6d_la->bool)frag`; `x:g6d_la`]
    HECKE_DIV_ONE_BAR_NORM_ORD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o SPEC `v:g6d_la->bool`)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k':B ring`; `(f:A->B) o (h:real->A)`; `M:num`; `q:num`;
                 `a:int`; `dc:(g6d_lb->bool)frag`;
                 `laurent_coeffmap (k:A ring,k':B ring) f x`]
    HECKE_DIV_ONE_BAR_NORM_ORD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    X_GEN_TAC `w':g6d_lb->bool` THEN DISCH_TAC THEN
    USE_THEN "la" (MP_TAC o SPEC `w':g6d_lb->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `x:g6d_la`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "dcv" (MP_TAC o SPEC `w':g6d_lb->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ord" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `w:g6d_lb->bool`)] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:real->A`; `f:A->B`; `M:num`;
                 `q:num`; `x:g6d_la`] X1_HECKE_NORM_QEXPAND_COEFFMAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN DISCH_TAC THEN
  W(fun (_,gl) ->
     MP_TAC(ISPECL [`a:int`; lhs gl; rhs gl] INT_EQ_MUL_LCANCEL)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The correspondence commutes with the lift of divisors along a             *)
(* homomorphism em : k -> c of algebraically closed fields: pullback and     *)
(* pushforward of a divisor that lies over a divisor lie over its pullback   *)
(* and pushforward (CURVE_BASE_CHANGE_PULLBACK_LIES_OVER,                    *)
(* CURVE_BASE_CHANGE_PUSHFORWARD_LIES_OVER), for the two maps of the roof,   *)
(* which commute with the coefficient map.                                   *)
(* ------------------------------------------------------------------------- *)

let HECKE_DIV_ONE_BAR_LIFTS_ALGCLOSED = prove
 (`!(k:B ring) (c:C ring) (h:real->B) (em:B->C) M q e ec.
        algebraically_closed_field k /\ algebraically_closed_field c /\
        ring_homomorphism (rational_field,k) h /\
        ring_homomorphism (k,c) em /\ ~(M = 0) /\ ~(q = 0) /\
        e IN group_carrier
              (free_abelian_group
                {v | curve_place (k,x1_function_field_bar k h M)
                                 (laurent_const k) v}) /\
        curve_divisor_lifts (c,x1_function_field_bar c (em o h) M)
          (laurent_const c)
          (x1_function_field_bar k h M,laurent_coeffmap (k,c) em) e ec
        ==> curve_divisor_lifts (c,x1_function_field_bar c (em o h) M)
              (laurent_const c)
              (x1_function_field_bar k h M,laurent_coeffmap (k,c) em)
              (hecke_div_one_bar k h M q e)
              (hecke_div_one_bar c (em o h) M q ec)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))))) THEN
  SUBGOAL_THEN `field (k:B ring) /\ field (c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (rational_field,c) ((em:B->C) o (h:real->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`]
    X1_HECKE_ROOF_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    REWRITE_TAC[el 0 ths; el 1 ths; el 2 ths] THEN
    MAP_EVERY (fun i -> ASSUME_TAC(el i ths)) [6;7;8;9;10;11]) THEN
  MP_TAC(ISPECL [`c:C ring`; `(em:B->C) o (h:real->B)`; `M:num`; `q:num`]
    X1_HECKE_ROOF_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    REWRITE_TAC[el 0 ths; el 1 ths; el 2 ths] THEN
    MAP_EVERY (fun i -> ASSUME_TAC(el i ths)) [6;7;8;9;10;11]) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `c:C ring`; `h:real->B`;
                 `(em:B->C) o
                     (h:real->B)`; `em:B->C`; `congruence_subgroup_1 M`;
                     `M:num`]
    QEXP_FIELD_CONSTANT_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; GAMMAN_SUBSET_GAMMA1;
                    SL2_T_IN_CONGRUENCE_SUBGROUP_1];
    DISCH_THEN(LABEL_TAC "set1")] THEN
  MP_TAC(ISPECL [`k:B ring`; `c:C ring`; `h:real->B`;
                 `(em:B->C) o (h:real->B)`; `em:B->C`;
                 `congruence_subgroup_1 M INTER
                     congruence_subgroup_0 (M * q)`; `M * q:num`]
    QEXP_FIELD_CONSTANT_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_INTER; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                 GAMMAN_SUBSET_GAMMA1_INTER_GAMMA0; MULT_EQ_0; IN_INTER;
                 GSYM MAT2_TPOW_1; CONGRUENCE_SUBGROUP_1_TRANSLATION;
                 CONGRUENCE_SUBGROUP_0_TRANSLATION];
    DISCH_THEN(LABEL_TAC "set2")] THEN
  ABBREV_TAC `f1 =
      qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)` THEN
  ABBREV_TAC
   `f2 =
       qexp_function_field_c (k:B ring)
           (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`
  THEN
  ABBREV_TAC `g1 =
      qexp_function_field_c (c:C ring) (congruence_subgroup_1 M)` THEN
  ABBREV_TAC
   `g2 =
       qexp_function_field_c (c:C ring)
           (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`
  THEN
  MP_TAC(ISPECL
   [`k:B ring`; `f1:g6d_lb ring`; `laurent_const (k:B ring)`; `c:C ring`;
    `g1:g6d_lc ring`; `laurent_const (c:C ring)`;
    `laurent_coeffmap (k:B ring,c:C ring) em`; `e:(g6d_lb->bool)frag`;
    `ec:(g6d_lc->bool)frag`] G6D_DIVISOR_LIFTS_VALUES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `curve_has_principal_divisors (k:B ring,f2:g6d_lb ring)
      (laurent_const k) /\
    curve_has_principal_divisors (c:C ring,g2:g6d_lc ring)
      (laurent_const c)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "set2" (fun th -> SMT_TAC[th; CURVE_OVER_IMP]); ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN ring_carrier (f1:g6d_lb ring)
         ==> laurent_qexpand (c:C ring) q
               (laurent_coeffmap (k:B ring,c) em z) =
             laurent_coeffmap (k,c) em (laurent_qexpand k q z)) /\
    (!z. z IN ring_carrier (f1:g6d_lb ring)
         ==> I (laurent_coeffmap (k:B ring,c:C ring) em z) =
             laurent_coeffmap (k,c) em (I z))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[I_THM] THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC LAURENT_COEFFMAP_QEXPAND THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(z:g6d_lb) IN ring_carrier (f1:g6d_lb ring)` THEN
    EXPAND_TAC "f1" THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `f1:g6d_lb ring`; `f2:g6d_lb ring`; `c:C ring`;
    `g1:g6d_lc ring`; `g2:g6d_lc ring`; `laurent_const (k:B ring)`;
    `laurent_const (k:B ring)`; `laurent_qexpand (k:B ring) q`; `em:B->C`;
    `laurent_const (c:C ring)`; `laurent_const (c:C ring)`;
    `laurent_coeffmap (k:B ring,c:C ring) em`;
    `laurent_coeffmap (k:B ring,c:C ring) em`;
    `laurent_qexpand (c:C ring) q`; `e:(g6d_lb->bool)frag`;
    `ec:(g6d_lc->bool)frag`] CURVE_BASE_CHANGE_PULLBACK_LIES_OVER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC
   `pe = curve_divisor_pullback (k:B ring,f1:g6d_lb ring,f2:g6d_lb ring)
           (laurent_const k) (laurent_qexpand k q) e` THEN
  ABBREV_TAC
   `pc = curve_divisor_pullback (c:C ring,g1:g6d_lc ring,g2:g6d_lc ring)
           (laurent_const c) (laurent_qexpand c q) ec` THEN
  SUBGOAL_THEN
   `(pe:(g6d_lb->bool)frag) IN
    group_carrier
     (free_abelian_group
       {w | curve_place (k:B ring,f2:g6d_lb ring) (laurent_const k) w}) /\
    (pc:(g6d_lc->bool)frag) IN
    group_carrier
     (free_abelian_group
       {w | curve_place (c:C ring,g2:g6d_lc ring) (laurent_const c) w})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:B ring`; `f2:g6d_lb ring`;
                     `laurent_qexpand (k:B ring) q o laurent_const k`;
                     `laurent_const (k:B ring)`] CURVE_PLACE_CONG) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[o_THM];
        DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th)])] THEN
      MP_TAC(ISPECL [`k:B ring`; `f1:g6d_lb ring`; `f2:g6d_lb ring`;
                     `laurent_const (k:B ring)`;
                     `laurent_qexpand (k:B ring) q`; `e:(g6d_lb->bool)frag`]
        CURVE_DIVISOR_PULLBACK) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MP_TAC(ISPECL [`c:C ring`; `g2:g6d_lc ring`;
                     `laurent_qexpand (c:C ring) q o laurent_const c`;
                     `laurent_const (c:C ring)`] CURVE_PLACE_CONG) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[o_THM];
        DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th)])] THEN
      MP_TAC(ISPECL [`c:C ring`; `g1:g6d_lc ring`; `g2:g6d_lc ring`;
                     `laurent_const (c:C ring)`;
                     `laurent_qexpand (c:C ring) q`; `ec:(g6d_lc->bool)frag`]
        CURVE_DIVISOR_PULLBACK) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `f1:g6d_lb ring`; `f2:g6d_lb ring`; `c:C ring`;
    `g1:g6d_lc ring`; `g2:g6d_lc ring`; `laurent_const (k:B ring)`;
    `laurent_const (k:B ring)`; `I:g6d_lb->g6d_lb`; `em:B->C`;
    `laurent_const (c:C ring)`; `laurent_const (c:C ring)`;
    `laurent_coeffmap (k:B ring,c:C ring) em`;
    `laurent_coeffmap (k:B ring,c:C ring) em`;
    `I:g6d_lc->g6d_lc`; `pe:(g6d_lb->bool)frag`;
    `pc:(g6d_lc->bool)frag`] CURVE_BASE_CHANGE_PUSHFORWARD_LIES_OVER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `curve_divisor_pushforward (g1:g6d_lc ring,g2:g6d_lc ring) I
      (pc:(g6d_lc->bool)frag) IN
    group_carrier
     (free_abelian_group
       {w | curve_place (c:C ring,g1) (laurent_const c) w}) /\
    curve_divisor_pushforward (f1:g6d_lb ring,f2:g6d_lb ring) I
      (pe:(g6d_lb->bool)frag) IN
    group_carrier
     (free_abelian_group
       {w | curve_place (k:B ring,f1) (laurent_const k) w})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `g1:g6d_lc ring`; `g2:g6d_lc ring`;
                     `laurent_const (c:C ring)`; `I:g6d_lc->g6d_lc`;
                     `pc:(g6d_lc->bool)frag`]
        CURVE_DIVISOR_PUSHFORWARD_DIVISOR) THEN
      ASM_REWRITE_TAC[I_O_ID];
      MP_TAC(ISPECL [`k:B ring`; `f1:g6d_lb ring`; `f2:g6d_lb ring`;
                     `laurent_const (k:B ring)`; `I:g6d_lb->g6d_lb`;
                     `pe:(g6d_lb->bool)frag`]
        CURVE_DIVISOR_PUSHFORWARD_DIVISOR) THEN
      ASM_REWRITE_TAC[I_O_ID]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[curve_divisor_lifts] THEN
  X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `curve_place (k:B ring,f1:g6d_lb ring) (laurent_const k)
      {y | y IN ring_carrier f1 /\
           laurent_coeffmap (k,c:C ring) (em:B->C) y IN w}`
  THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:B ring`; `f1:g6d_lb ring`; `laurent_const (k:B ring)`;
      `curve_divisor_pushforward (f1:g6d_lb ring,f2:g6d_lb ring) I
         (pe:(g6d_lb->bool)frag)`] G6D_DIVISOR_SUPPORT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `{y | y IN ring_carrier (f1:g6d_lb ring) /\
           laurent_coeffmap (k:B ring,c:C ring) (em:B->C) y IN w}` o
      CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[]]);;

(* ========================================================================= *)
(* Section 5. The Hecke operator at q on data of classes.                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The norm of f(t^q) is not 0 for f not 0.                                  *)
(* ------------------------------------------------------------------------- *)

let X1_HECKE_NORM_QEXPAND_NONZERO = prove
 (`!(k:B ring) (h:real->B) M q f.
        field k /\ ring_homomorphism (rational_field,k) h /\
        ~(M = 0) /\ ~(q = 0) /\
        f IN ring_carrier (x1_function_field_bar k h M) /\
        ~(f = ring_0 (x1_function_field_bar k h M))
        ==> ~(algebra_norm
               (x1_function_field_bar k h M,
                laurent_base_change (rational_field,k) h
                 (x1x0_function_field_c rational_field M (M * q)))
               I (laurent_qexpand k q f) =
              ring_0 (x1_function_field_bar k h M))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`]
    X1_HECKE_ROOF_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    REWRITE_TAC[el 0 ths; el 1 ths] THEN
    MAP_EVERY (fun i -> ASSUME_TAC(el i ths)) [6;8]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism
     (qexp_function_field_c (k:B ring) (congruence_subgroup_1 M),
      qexp_function_field_c k
          (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))
     (laurent_qexpand k q)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand (k:B ring) q f IN
    ring_carrier
        (qexp_function_field_c k
         (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:g6d_lb->g6d_lb`; `qexp_function_field_c (k:B ring)
    (congruence_subgroup_1 M)`;
    `qexp_function_field_c (k:B ring)
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`;
    `laurent_qexpand (k:B ring) q f`] ALGEBRA_NORM_EQ_0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)`;
    `qexp_function_field_c (k:B ring)
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`;
    `laurent_qexpand (k:B ring) q`; `f:g6d_lb`] RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operator at q on a class y of J_1(M): its value is a class, and *)
(* it holds T_q e for every divisor e of y.                                  *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_ONE_BAR_CLASS = prove
 (`!(k:B ring) (h:real->B) M q y e.
        field k /\ ring_homomorphism (rational_field,k) h /\
        ~(M = 0) /\ ~(q = 0) /\
        y IN group_carrier (jone k h M) /\ e IN y
        ==> hecke_operator_one_bar k h M q y IN group_carrier (jone k h M) /\
            hecke_div_one_bar k h M q e IN hecke_operator_one_bar k h M q y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`]
    HECKE_INPUTS_ONE_ALONG_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`]
    HECKE_PIC0_ONE_BAR_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[hecke_operator_one_bar; HECKE_OPERATOR_ONE_ALONG_EQ] THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`]
    X1_HECKE_ROOF_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    RULE_ASSUM_TAC(REWRITE_RULE[jone; el 0 ths]) THEN
    REWRITE_TAC[hecke_pic0_one_bar; GSYM x1_function_field_bar;
                el 0 ths; el 2 ths] THEN
    MAP_EVERY (fun i -> ASSUME_TAC(el i ths)) [3;6;9;10;11;12;13]) THEN
  SUBGOAL_THEN `field
      (qexp_function_field_c (k:B ring) (congruence_subgroup_1 M))`
  ASSUME_TAC THENL
   [EVERY_ASSUM(fun th ->
      try MP_TAC(GEN_REWRITE_RULE I [field_extension] th)
      with Failure _ -> ALL_TAC) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)`;
    `laurent_const (k:B ring)`; `y:(g6d_lb->bool)frag->bool`;
    `e:(g6d_lb->bool)frag`] G6D_PIC0_CLASS_MEMBER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)`;
    `qexp_function_field_c (k:B ring)
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`;
    `laurent_const (k:B ring)`; `laurent_qexpand (k:B ring) q`;
    `I:g6d_lb->g6d_lb`] CURVE_PIC0_CORRESPONDENCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `e:(g6d_lb->bool)frag` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_PIC0_SUBGROUP THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:B ring`; `qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)`;
      `qexp_function_field_c (k:B ring)
          (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`;
      `laurent_const (k:B ring)`; `laurent_qexpand (k:B ring) q`;
      `I:g6d_lb->g6d_lb`; `e:(g6d_lb->bool)frag`]
     CURVE_CORRESPONDENCE_DIVISOR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The main theorem: if y has the data (d,f) at the level n over kr, then    *)
(* T_q y has the data (T_q d, N), N the norm along the inclusion of f(t^q).  *)
(* Here k and c are algebraically closed, c is algebraic over its subfield   *)
(* kr, and n is not 0. The divisor of N is n T_q d                           *)
(* (HECKE_DIV_ONE_BAR_NORM_ORD); for the class, with e in y and its lift ec  *)
(* to c, dc the lift of d and dc = ec + div u: T_q e lies in T_q y, T_q ec   *)
(* is its lift (HECKE_DIV_ONE_BAR_LIFTS_ALGCLOSED), T_q dc is the lift of    *)
(* T_q d (HECKE_DIV_ONE_BAR_LIFTS_ALGEBRAIC), and T_q dc = T_q ec + div of   *)
(* the norm of u(t^q).                                                       *)
(* ------------------------------------------------------------------------- *)

let JONE_LEVEL_DATA_HECKE = prove
 (`!(k:B ring) (h:real->B) (c:C ring) (em:B->C) M q n kr y d f.
        algebraically_closed_field k /\ algebraically_closed_field c /\
        ring_homomorphism (rational_field,k) h /\
        ring_homomorphism (k,c) em /\
        field kr /\ ring_homomorphism (rational_field,kr) (em o h) /\
        ring_homomorphism (kr,c) I /\ algebraic_extension (kr,c) I /\
        ~(M = 0) /\ ~(q = 0) /\ ~(n = 0) /\
        jone_level_data (k,h) (c,em) M n kr (y,d,f)
        ==> jone_level_data (k,h) (c,em) M n kr
              (hecke_operator_one_bar k h M q y,
               hecke_div_one_bar kr (em o h) M q d,
               algebra_norm
                (x1_function_field_bar kr (em o h) M,
                 laurent_base_change (rational_field,kr) (em o h)
                  (x1x0_function_field_c rational_field M (M * q)))
                I (laurent_qexpand kr q f))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[jone_level_data; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "ord" o check (is_forall o concl)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:(g6d_lb->bool)frag`
   (X_CHOOSE_THEN `dc:(g6d_lc->bool)frag`
     (X_CHOOSE_THEN `ec:(g6d_lc->bool)frag`
       (X_CHOOSE_THEN `u:g6d_lc`
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "equ"))))))))) o
    check (is_exists o concl)) THEN
  SUBGOAL_THEN `field (k:B ring) /\ field (c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (rational_field,c) ((em:B->C) o (h:real->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (x1_function_field_bar (k:B ring) h M)` ASSUME_TAC
  THENL
   [MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
      X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
    ASM_SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`;
                 `y:(g6d_lb->bool)frag->bool`; `e:(g6d_lb->bool)frag`]
    HECKE_OPERATOR_ONE_BAR_CLASS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`kr:C ring`; `(em:B->C) o (h:real->B)`; `M:num`; `q:num`;
                 `d:(g6d_lc->bool)frag`] HECKE_DIV_ONE_BAR_DIVISOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`kr:C ring`; `(em:B->C) o (h:real->B)`; `M:num`; `q:num`;
                 `f:g6d_lc`] X1_HECKE_NORM_QEXPAND_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`kr:C ring`; `(em:B->C) o (h:real->B)`; `M:num`; `q:num`;
                 `&n:int`; `d:(g6d_lc->bool)frag`; `f:g6d_lc`]
    HECKE_DIV_ONE_BAR_NORM_ORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
  MAP_EVERY EXISTS_TAC
   [`hecke_div_one_bar (k:B ring) h M q e`;
    `hecke_div_one_bar (c:C ring) ((em:B->C) o (h:real->B)) M q dc`;
    `hecke_div_one_bar (c:C ring) ((em:B->C) o (h:real->B)) M q ec`;
    `algebra_norm
      (x1_function_field_bar (c:C ring) ((em:B->C) o (h:real->B)) M,
       laurent_base_change (rational_field,c) (em o h)
        (x1x0_function_field_c rational_field M (M * q)))
      I (laurent_qexpand c q u)`] THEN
  ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(REWRITE_RULE[I_O_ID] (ISPECL
     [`kr:C ring`; `c:C ring`; `(em:B->C) o (h:real->B)`; `I:C->C`;
      `M:num`; `q:num`; `&n:int`; `d:(g6d_lc->bool)frag`;
      `dc:(g6d_lc->bool)frag`; `f:g6d_lc`]
     HECKE_DIV_ONE_BAR_LIFTS_ALGEBRAIC)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ];
    MATCH_MP_TAC HECKE_DIV_ONE_BAR_LIFTS_ALGCLOSED THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:B ring`; `x1_function_field_bar (k:B ring) h M`;
      `laurent_const (k:B ring)`; `y:(g6d_lb->bool)frag->bool`;
      `e:(g6d_lb->bool)frag`] G6D_PIC0_CLASS_MEMBER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM jone]; SIMP_TAC[]];
    MATCH_MP_TAC X1_HECKE_NORM_QEXPAND_NONZERO THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`c:C ring`; `(em:B->C) o (h:real->B)`; `M:num`; `q:num`; `&1:int`;
      `frag_sub (dc:(g6d_lc->bool)frag) ec`; `u:g6d_lc`]
     HECKE_DIV_ONE_BAR_NORM_ORD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[DEST_FRAG_SUB] THEN X_GEN_TAC `v:g6d_lc->bool` THEN
      DISCH_TAC THEN USE_THEN "equ" (MP_TAC o SPEC `v:g6d_lc->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; INT_ARITH_TAC];
      DISCH_THEN(MP_TAC o SPEC `w:g6d_lc->bool`)] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`c:C ring`; `(em:B->C) o (h:real->B)`; `M:num`; `q:num`;
      `dc:(g6d_lc->bool)frag`; `ec:(g6d_lc->bool)frag`]
     HECKE_DIV_ONE_BAR_SUB) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[DEST_FRAG_SUB] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Data of the unit class from a function: for a nonzero constant a of kr    *)
(* and a nonzero function b over kr, the unit class has the data             *)
(* (div b, a b^n) at the level n: the lift of div b to c is the divisor of   *)
(* the coefficient image of b (G6D_X1_LIFT).                                 *)
(* ------------------------------------------------------------------------- *)

let JONE_LEVEL_DATA_PRINCIPAL = prove
 (`!(k:B ring) (h:real->B) (c:C ring) (em:B->C) M n kr a b.
        field k /\ field c /\ field kr /\
        ring_homomorphism (rational_field,kr) (em o h) /\
        ring_homomorphism (kr,c) I /\ algebraic_extension (kr,c) I /\
        ~(M = 0) /\
        a IN ring_carrier kr /\ ~(a = ring_0 kr) /\
        b IN ring_carrier (x1_function_field_bar kr (em o h) M) /\
        ~(b = ring_0 (x1_function_field_bar kr (em o h) M))
        ==> ?db. jone_level_data (k,h) (c,em) M n kr
                  (group_id (jone k h M),db,
                   ring_mul (x1_function_field_bar kr (em o h) M)
                     (laurent_const kr a)
                     (ring_pow (x1_function_field_bar kr (em o h) M) b n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`kr:C ring`; `c:C ring`; `(em:B->C) o (h:real->B)`;
                 `I:C->C`; `M:num`] G6D_X1_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[I_O_ID]] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    MAP_EVERY (fun i -> ASSUME_TAC(el i ths)) [0;1;3;8]) THEN
  MP_TAC(REWRITE_RULE[I_O_ID] (ISPECL
   [`kr:C ring`; `c:C ring`; `(em:B->C) o (h:real->B)`; `I:C->C`; `M:num`]
   G6D_X1_LIFT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "la") (LABEL_TAC "lb")) THEN
  SUBGOAL_THEN `field (x1_function_field_bar (k:B ring) h M)` ASSUME_TAC
  THENL
   [MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
      X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
    ASM_SIMP_TAC[field_extension];
    ALL_TAC] THEN
  ABBREV_TAC
   `fk = x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M` THEN
  ABBREV_TAC
   `fc = x1_function_field_bar (c:C ring) ((em:B->C) o (h:real->B)) M` THEN
  SUBGOAL_THEN
   `field (fk:g6d_lc ring) /\ field (fc:g6d_lc ring) /\
    ring_monomorphism (kr,fk) (laurent_const (kr:C ring)) /\
    ring_monomorphism (fk,fc) (laurent_coeffmap (kr:C ring,c:C ring) I)`
  STRIP_ASSUME_TAC THENL
   [EVERY_ASSUM(fun th ->
      try MP_TAC(GEN_REWRITE_RULE I [field_extension] th)
      with Failure _ -> ALL_TAC) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const (kr:C ring) a IN ring_carrier (fk:g6d_lc ring) /\
    ~(laurent_const (kr:C ring) a = ring_0 fk) /\
    ring_pow fk (b:g6d_lc) n IN ring_carrier fk /\
    ~(ring_pow fk b n = ring_0 fk)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN
    MP_TAC(ISPECL [`kr:C ring`; `fk:g6d_lc ring`; `laurent_const (kr:C ring)`;
                   `a:C`] RING_MONOMORPHISM_EQ_0) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `kr:C ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kr:C ring`; `fk:g6d_lc ring`; `laurent_const (kr:C ring)`]
    CURVE_OVER_IMP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `b:g6d_lc` o
    REWRITE_RULE[curve_has_principal_divisors] o CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `db:(g6d_lc->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "dbv") ASSUME_TAC))) THEN
  EXISTS_TAC `db:(g6d_lc->bool)frag` THEN
  ASM_REWRITE_TAC[jone_level_data; LET_DEF; LET_END_DEF; GROUP_ID] THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`kr:C ring`; `fk:g6d_lc ring`; `laurent_const (kr:C ring)`;
      `w:g6d_lc->bool`; `laurent_const (kr:C ring) a`;
      `ring_pow (fk:g6d_lc ring) b n`] CURVE_ORD_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`kr:C ring`; `fk:g6d_lc ring`; `laurent_const (kr:C ring)`;
      `w:g6d_lc->bool`; `a:C`] CURVE_ORD_CONST) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`kr:C ring`; `fk:g6d_lc ring`; `laurent_const (kr:C ring)`;
      `w:g6d_lc->bool`; `b:g6d_lc`; `n:num`] CURVE_ORD_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "dbv" (MP_TAC o SPEC `w:g6d_lc->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INT_ADD_LID];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`frag_0:(g6d_lb->bool)frag`;
    `curve_divisor_pullback (kr:C ring,fk:g6d_lc ring,fc:g6d_lc ring)
       (laurent_const kr) (laurent_coeffmap (kr,c:C ring) I) db`;
    `frag_0:(g6d_lc->bool)frag`;
    `laurent_coeffmap (kr:C ring,c:C ring) I b`] THEN
  REWRITE_TAC[CURVE_DIVISOR_LIFTS_0; DEST_FRAG_0; INT_ADD_LID] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[jone] THEN
    MP_TAC(ISPECL [`k:B ring`; `x1_function_field_bar (k:B ring) h M`;
                   `laurent_const (k:B ring)`] CURVE_PIC0_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
    ASM_SIMP_TAC[CURVE_PIC0_ID; FREE_ABELIAN_GROUP; IN_INTER; IN_ELIM_THM];
    USE_THEN "lb" (MP_TAC o SPEC `db:(g6d_lc->bool)frag`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `fk:g6d_lc ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    MP_TAC(ISPECL
     [`fk:g6d_lc ring`; `fc:g6d_lc ring`;
      `laurent_coeffmap (kr:C ring,c:C ring) I`; `b:g6d_lc`]
     RING_MONOMORPHISM_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
    USE_THEN "lb" (MP_TAC o SPEC `db:(g6d_lc->bool)frag`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `w:g6d_lc->bool` o CONJUNCT2 o
      REWRITE_RULE[curve_divisor_lifts] o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "la" (MP_TAC o SPEC `w:g6d_lc->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `b:g6d_lc`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "dbv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Hence the function of a datum may be multiplied by a nonzero constant and *)
(* by the n-th power of a nonzero function over kr: the class keeps a datum  *)
(* (the divisor changes by div b).                                           *)
(* ------------------------------------------------------------------------- *)

let JONE_LEVEL_DATA_SCALE = prove
 (`!(k:B ring) (h:real->B) (c:C ring) (em:B->C) M n kr y d f a b.
        field k /\ field c /\ field kr /\
        ring_homomorphism (rational_field,kr) (em o h) /\
        ring_homomorphism (kr,c) I /\ algebraic_extension (kr,c) I /\
        ~(M = 0) /\
        a IN ring_carrier kr /\ ~(a = ring_0 kr) /\
        b IN ring_carrier (x1_function_field_bar kr (em o h) M) /\
        ~(b = ring_0 (x1_function_field_bar kr (em o h) M)) /\
        jone_level_data (k,h) (c,em) M n kr (y,d,f)
        ==> ?d'. jone_level_data (k,h) (c,em) M n kr
                   (y,d',
                    ring_mul (x1_function_field_bar kr (em o h) M)
                      (laurent_const kr a)
                      (ring_mul (x1_function_field_bar kr (em o h) M)
                        (ring_pow (x1_function_field_bar kr (em o h) M) b n)
                        f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `y IN group_carrier (jone (k:B ring) h M) /\
    (f:g6d_lc) IN
    ring_carrier
     (x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [jone_level_data]) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const (kr:C ring) a IN
    ring_carrier (x1_function_field_bar kr ((em:B->C) o (h:real->B)) M)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kr:C ring`; `(em:B->C) o (h:real->B)`; `M:num`]
      X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[field_extension] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      CONJUNCT2) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `kr:C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `c:C ring`; `em:B->C`; `M:num`; `n:num`;
    `kr:C ring`; `a:C`; `b:g6d_lc`] JONE_LEVEL_DATA_PRINCIPAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `db:(g6d_lc->bool)frag`) THEN
  EXISTS_TAC `frag_add (db:(g6d_lc->bool)frag) d` THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `c:C ring`; `em:B->C`; `M:num`; `n:num`;
    `kr:C ring`; `group_id (jone (k:B ring) h M)`;
    `db:(g6d_lc->bool)frag`;
    `ring_mul (x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M)
       (laurent_const kr a)
       (ring_pow (x1_function_field_bar kr (em o h) M) b n)`;
    `y:(g6d_lb->bool)frag->bool`; `d:(g6d_lc->bool)frag`; `f:g6d_lc`]
   G6D_LEVEL_DATA_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M`;
    `laurent_const (kr:C ring) a`;
    `ring_pow (x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M)
       b n`;
    `f:g6d_lc`] RING_MUL_ASSOC) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_LID]);;

the_interface := mg_g6_tq_hecke_saved_interface;;
type_invention_error := mg_g6_tq_hecke_saved_tie;;
