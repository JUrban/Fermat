(* ========================================================================= *)
(* ORTHOGONAL COMPLEMENTS FOR THE WEIL PAIRING ON THE TORSION OF THE         *)
(* JACOBIAN OF A CURVE.                                                      *)
(*                                                                           *)
(* Let l be the function field of a curve over an algebraically closed field *)
(* k of characteristic 0, J = curve_pic0 (k,l) h its group of divisor        *)
(* classes of degree 0, n a nonzero number, J[n] the classes killed by n and *)
(* e a divisorial Weil pairing of the level n (curve_divisorial_weil_pairing *)
(* of FLT/curveweilpair.ml). For a set f of classes the (left)               *)
(* orthogonal of f is the set of the u in J[n] with e u a = 1 for all a in   *)
(* f. An automorphism sg of l over an automorphism tg of k acts on the       *)
(* classes by IMAGE (frag_extend (frag_of o IMAGE sg)). The file proves:     *)
(*  - CURVE_WEIL_ORTHOGONAL_DOUBLE: a subgroup f of J[n] is its own double   *)
(*    orthogonal: a class x of J[n] with e y x = 1 for every y in the        *)
(*    orthogonal of f lies in f. (The pairing is nondegenerate on the finite *)
(*    group J[n]; NONDEGENERATE_PAIRING_DOUBLE_ANNIHILATOR of FLT/           *)
(*    finabelian.ml.)                                                        *)
(*  - CURVE_WEIL_ORTHOGONAL_SEMILINEAR: if tg raises the n-th roots of unity *)
(*    of k to the power c and sg x / x lies in f for every x in J[n], then   *)
(*    sg u = u^c for every u in the orthogonal of f: for x in J[n] one has   *)
(*    e (sg u) (sg x) = (e u x)^c = (e u (sg x))^c = e (u^c) (sg x), and sg  *)
(*    maps J[n] onto itself.                                                 *)
(*  - CURVE_WEIL_ORTHOGONAL_ISOTROPIC: if moreover c * (c - 1) is prime to   *)
(*    n, the orthogonal of f is isotropic: e u u' = 1 for u, u' in it (the   *)
(*    value z has z^(c * c) = z^c and z^n = 1).                              *)
(*  - CURVE_WEIL_ORTHOGONAL_SUBSET: then, for a subgroup f of J[n], the      *)
(*    orthogonal of f lies in f.                                             *)
(*  - CURVE_WEIL_ORTHOGONAL_SUBGROUP: the orthogonal of a subset of J[n] is  *)
(*    a subgroup. CURVE_WEIL_ORTHOGONAL_IMAGE: a semilinear automorphism     *)
(*    that maps a subset f of J[n] into itself maps its orthogonal into      *)
(*    itself (it permutes the finite set f).                                 *)
(*  - CURVE_WEIL_ORTHOGONAL_SWAP: let ws be an automorphism of l over k that *)
(*    maps the subset f of J[n] into itself, and let ws x * sg x lie in f    *)
(*    for every x in J[n], with (sg,tg) and c as above; then sg u * (ws      *)
(*    u)^c = 1 for every u in the orthogonal of f.                           *)
(* Also: the values of e on J[n] are n-th roots of unity, e is nondegenerate *)
(* on both sides (CURVE_DIVISORIAL_WEIL_PAIRING_ROOT_OF_UNITY, _LEFT_        *)
(* NONDEGENERATE, _RIGHT_NONDEGENERATE, _RIGHT_SHIFT); a semilinear          *)
(* automorphism maps J[n] onto itself (CURVE_PIC0_TORSION_IMAGE_SURJ).       *)
(*                                                                           *)
(* The file needs FLT/curvetaterank.ml and FLT/finabelian.ml; its            *)
(* text is read with num on top, then real, then int, and the interface and  *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)

let mg_weil_orth_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/curvetaterank.ml";;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/finabelian.ml";;
type_invention_error := true;;

let mg_weil_orth_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The values of a divisorial Weil pairing of the level n on the classes     *)
(* killed by n are n-th roots of unity.                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISORIAL_WEIL_PAIRING_ROOT_OF_UNITY = prove
 (`!k l (h:A->B) n e x y.
        field_extension (k,l) h /\ curve_divisorial_weil_pairing (k,l) h n e /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        y IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h)
        ==> e x y IN ring_carrier k /\ ~(e x y = ring_0 k) /\
            ring_pow k (e x y) n = ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `x:(B->bool)frag->bool`; `y:(B->bool)frag->bool`]
    CURVE_DIVISORIAL_WEIL_PAIRING_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `x:(B->bool)frag->bool`; `y:(B->bool)frag->bool`; `n:num`]
    CURVE_DIVISORIAL_WEIL_PAIRING_POW_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_ID_RIGHT THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* If e u (y / x) = 1 then e u y = e u x.                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISORIAL_WEIL_PAIRING_RIGHT_SHIFT = prove
 (`!k l (h:A->B) n e u x y.
        field_extension (k,l) h /\ curve_divisorial_weil_pairing (k,l) h n e /\
        u IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) u n = group_id(curve_pic0 (k,l) h) /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        y IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h) /\
        e u (group_mul (curve_pic0 (k,l) h) y
               (group_inv (curve_pic0 (k,l) h) x)) = ring_1 k
        ==> e u y = e u x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `x:(B->bool)frag->bool`; `x:(B->bool)frag->bool`]
    CURVE_PIC0_TORSION_MUL_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `y:(B->bool)frag->bool`;
    `group_inv (curve_pic0 (k:A ring,l:B ring) h) x`]
    CURVE_PIC0_TORSION_MUL_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `u:(B->bool)frag->bool`;
    `group_mul (curve_pic0 (k:A ring,l:B ring) h) y
       (group_inv (curve_pic0 (k,l) h) x)`;
    `x:(B->bool)frag->bool`]
    CURVE_DIVISORIAL_WEIL_PAIRING_MUL_RIGHT) THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_MUL_LID THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `u:(B->bool)frag->bool`; `x:(B->bool)frag->bool`]
    CURVE_DIVISORIAL_WEIL_PAIRING_NONZERO) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pairing is nondegenerate on both sides.                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISORIAL_WEIL_PAIRING_LEFT_NONDEGENERATE = prove
 (`!k l (h:A->B) n e x.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_over (k,l) h /\ ~(n = 0) /\
        curve_divisorial_weil_pairing (k,l) h n e /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        (!y. y IN group_carrier(curve_pic0 (k,l) h) /\
             group_pow (curve_pic0 (k,l) h) y n =
             group_id(curve_pic0 (k,l) h)
             ==> e x y = ring_1 k)
        ==> x = group_id(curve_pic0 (k,l) h)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac chz fex ex co nz pe xc xt hyp" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `{x | x IN group_carrier(curve_pic0 (k:A ring,l:B ring) h) /\
          group_pow (curve_pic0 (k,l) h) x n =
          group_id(curve_pic0 (k,l) h)}`]
    CURVE_DIVISORIAL_WEIL_PAIRING_INJECTIVE_CURVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`x:(B->bool)frag->bool`;
    `group_id(curve_pic0 (k:A ring,l:B ring) h)`]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[GROUP_ID; GROUP_POW_ID] THEN
  X_GEN_TAC `y:(B->bool)frag->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_ID_LEFT THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]);;

let CURVE_DIVISORIAL_WEIL_PAIRING_RIGHT_NONDEGENERATE = prove
 (`!k l (h:A->B) n e y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_over (k,l) h /\ ~(n = 0) /\
        curve_divisorial_weil_pairing (k,l) h n e /\
        y IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h) /\
        (!x. x IN group_carrier(curve_pic0 (k,l) h) /\
             group_pow (curve_pic0 (k,l) h) x n =
             group_id(curve_pic0 (k,l) h)
             ==> e x y = ring_1 k)
        ==> y = group_id(curve_pic0 (k,l) h)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac chz fex ex co nz pe yc yt hyp" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `y:(B->bool)frag->bool`]
    CURVE_DIVISORIAL_WEIL_PAIRING_LEFT_NONDEGENERATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `x:(B->bool)frag->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `x:(B->bool)frag->bool`; `y:(B->bool)frag->bool`]
    CURVE_DIVISORIAL_WEIL_PAIRING_SWAP_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_INV_1]);;

(* ------------------------------------------------------------------------- *)
(* A semilinear automorphism maps the classes killed by n onto themselves.   *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_TORSION_IMAGE_SURJ = prove
 (`!k l (h:A->B) s t n y.
        field_extension (k,l) h /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        y IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h)
        ==> ?x. x IN group_carrier(curve_pic0 (k,l) h) /\
                group_pow (curve_pic0 (k,l) h) x n =
                group_id(curve_pic0 (k,l) h) /\
                IMAGE (frag_extend (frag_of o IMAGE s)) x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`]
    CURVE_PIC0_IMAGE) THEN
  ASM_REWRITE_TAC[group_automorphism; GROUP_ISOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom")
    (CONJUNCTS_THEN2 (LABEL_TAC "sur") (LABEL_TAC "inj"))) THEN
  REMOVE_THEN "sur" (MP_TAC o SPEC `y:(B->bool)frag->bool` o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(B->bool)frag->bool`
    (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
  EXISTS_TAC `x:(B->bool)frag->bool` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "inj" MATCH_MP_TAC THEN
  USE_THEN "hom" (fun th ->
    ASM_SIMP_TAC[GROUP_POW; GROUP_ID; MATCH_MP GROUP_HOMOMORPHISM_POW th] THEN
    MP_TAC th) THEN
  SIMP_TAC[group_homomorphism]);;

(* ------------------------------------------------------------------------- *)
(* The action of a semilinear automorphism on the classes killed by n, in    *)
(* one statement: it maps classes to classes, keeps the classes killed by n, *)
(* is onto them, and the pairing is semilinear for it.                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_TORSION_SEMILINEAR_FACTS = prove
 (`!k l (h:A->B) n e s t.
        field_extension (k,l) h /\ ~(n = 0) /\
        curve_has_principal_divisors (k,l) h /\
        curve_divisorial_weil_pairing (k,l) h n e /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c))
        ==> (!x. x IN group_carrier(curve_pic0 (k,l) h)
                 ==> IMAGE (frag_extend (frag_of o IMAGE s)) x IN
                     group_carrier(curve_pic0 (k,l) h)) /\
            (!x. x IN group_carrier(curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) x n =
                 group_id(curve_pic0 (k,l) h)
                 ==> group_pow (curve_pic0 (k,l) h)
                       (IMAGE (frag_extend (frag_of o IMAGE s)) x) n =
                     group_id(curve_pic0 (k,l) h)) /\
            (!y. y IN group_carrier(curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) y n =
                 group_id(curve_pic0 (k,l) h)
                 ==> ?x. x IN group_carrier(curve_pic0 (k,l) h) /\
                         group_pow (curve_pic0 (k,l) h) x n =
                         group_id(curve_pic0 (k,l) h) /\
                         IMAGE (frag_extend (frag_of o IMAGE s)) x = y) /\
            (!x y. x IN group_carrier(curve_pic0 (k,l) h) /\
                   group_pow (curve_pic0 (k,l) h) x n =
                   group_id(curve_pic0 (k,l) h) /\
                   y IN group_carrier(curve_pic0 (k,l) h) /\
                   group_pow (curve_pic0 (k,l) h) y n =
                   group_id(curve_pic0 (k,l) h)
                   ==> e (IMAGE (frag_extend (frag_of o IMAGE s)) x)
                         (IMAGE (frag_extend (frag_of o IMAGE s)) y) =
                       t (e x y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`]
      CURVE_PIC0_IMAGE_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC CURVE_PIC0_TORSION_IMAGE THEN
    EXISTS_TAC `t:A->A` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_PIC0_TORSION_IMAGE_SURJ THEN
    EXISTS_TAC `t:A->A` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
      `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
      `s:B->B`; `t:A->A`; `x:(B->bool)frag->bool`;
      `y:(B->bool)frag->bool`]
      CURVE_DIVISORIAL_WEIL_PAIRING_SEMILINEAR) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A subgroup of the classes killed by n is its own double orthogonal.       *)
(* ------------------------------------------------------------------------- *)

let CURVE_WEIL_ORTHOGONAL_DOUBLE = prove
 (`!k l (h:A->B) n e f x.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_over (k,l) h /\ ~(n = 0) /\
        curve_divisorial_weil_pairing (k,l) h n e /\
        f subgroup_of curve_pic0 (k,l) h /\
        (!a. a IN f
             ==> group_pow (curve_pic0 (k,l) h) a n =
                 group_id(curve_pic0 (k,l) h)) /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        (!y. y IN group_carrier(curve_pic0 (k,l) h) /\
             group_pow (curve_pic0 (k,l) h) y n =
             group_id(curve_pic0 (k,l) h) /\
             (!a. a IN f ==> e y a = ring_1 k)
             ==> e y x = ring_1 k)
        ==> x IN f`,
  let pvs = [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`] in
  let a = `a:(B->bool)frag->bool` and a' = `a':(B->bool)frag->bool`
  and b = `b:(B->bool)frag->bool` and b' = `b':(B->bool)frag->bool` in
  let root_tac =
    ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [a; b] THEN STRIP_TAC THEN
    MP_TAC(ISPECL (pvs @ [b; a])
      CURVE_DIVISORIAL_WEIL_PAIRING_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[] in
  REPEAT GEN_TAC THEN
  INTRO_TAC "ac chz fex ex co nz pe fs ft xc xt orth" THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  ABBREV_TAC
   `t = {x | x IN group_carrier(curve_pic0 (k:A ring,l:B ring) h) /\
             group_pow (curve_pic0 (k,l) h) x n =
             group_id(curve_pic0 (k,l) h)}` THEN
  SUBGOAL_THEN
   `!y. y IN t <=>
        y IN group_carrier(curve_pic0 (k:A ring,l:B ring) h) /\
        group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h)`
  (LABEL_TAC "tin") THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:((B->bool)frag->bool)->bool) subgroup_of
    curve_pic0 (k:A ring,l:B ring) h`
  (LABEL_TAC "ts") THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC CURVE_PIC0_TORSION_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(t:((B->bool)frag->bool)->bool)` (LABEL_TAC "tf") THENL
   [USE_THEN "ex" (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    EXPAND_TAC "t" THEN MATCH_MP_TAC CURVE_PIC0_TORSION_FINITE THEN
    EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (curve_pic0 (k:A ring,l:B ring) h)
       (t:((B->bool)frag->bool)->bool)`;
    `k:A ring`; `n:num`;
    `\(a:(B->bool)frag->bool) (b:(B->bool)frag->bool).
        (e:((B->bool)frag->bool)->((B->bool)frag->bool)->A) b a`;
    `f:((B->bool)frag->bool)->bool`; `x:(B->bool)frag->bool`]
   NONDEGENERATE_PAIRING_DOUBLE_ANNIHILATOR) THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  USE_THEN "ts" (fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED; ABELIAN_CURVE_PIC0];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ASM_REWRITE_TAC[];
    root_tac;
    root_tac;
    ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [a; a'; b] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL (pvs @ [b; a; a'])
      CURVE_DIVISORIAL_WEIL_PAIRING_MUL_RIGHT) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [a; b; b'] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL (pvs @ [b; b'; a])
      CURVE_DIVISORIAL_WEIL_PAIRING_MUL_LEFT) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN X_GEN_TAC a THEN STRIP_TAC THEN
    MP_TAC(ISPECL (pvs @ [a])
      CURVE_DIVISORIAL_WEIL_PAIRING_RIGHT_NONDEGENERATE) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN X_GEN_TAC b THEN STRIP_TAC THEN
    MP_TAC(ISPECL (pvs @ [b])
      CURVE_DIVISORIAL_WEIL_PAIRING_LEFT_NONDEGENERATE) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    ASM_REWRITE_TAC[SUBSET] THEN X_GEN_TAC a THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "fs" (MP_TAC o CONJUNCT1 o REWRITE_RULE[subgroup_of]) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN X_GEN_TAC b THEN STRIP_TAC THEN
    REMOVE_THEN "orth" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A semilinear automorphism that displaces the classes killed by n into f   *)
(* acts on the orthogonal of f by the exponent of the n-th roots of unity.   *)
(* ------------------------------------------------------------------------- *)

let CURVE_WEIL_ORTHOGONAL_SEMILINEAR = prove
 (`!k l (h:A->B) n e f sg tg c u.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_over (k,l) h /\ ~(n = 0) /\
        curve_divisorial_weil_pairing (k,l) h n e /\
        ring_automorphism l sg /\ ring_automorphism k tg /\
        (!b. b IN ring_carrier k ==> sg(h b) = h(tg b)) /\
        (!z. z IN ring_carrier k /\ ring_pow k z n = ring_1 k
             ==> tg z = ring_pow k z c) /\
        (!x. x IN group_carrier(curve_pic0 (k,l) h) /\
             group_pow (curve_pic0 (k,l) h) x n =
             group_id(curve_pic0 (k,l) h)
             ==> group_mul (curve_pic0 (k,l) h)
                   (IMAGE (frag_extend (frag_of o IMAGE sg)) x)
                   (group_inv (curve_pic0 (k,l) h) x) IN f) /\
        u IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) u n = group_id(curve_pic0 (k,l) h) /\
        (!a. a IN f ==> e u a = ring_1 k)
        ==> IMAGE (frag_extend (frag_of o IMAGE sg)) u =
            group_pow (curve_pic0 (k,l) h) u c`,
  let pvs = [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`] in
  let u = `u:(B->bool)frag->bool` and x = `x:(B->bool)frag->bool`
  and phx = `(ph:((B->bool)frag->bool)->(B->bool)frag->bool) x` in
  REPEAT GEN_TAC THEN
  INTRO_TAC "ac chz fex ex co nz pe sa ta st tc disp uc ut uo" THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_has_principal_divisors (k:A ring,l:B ring) h`
  ASSUME_TAC THENL [ASM_SMT_TAC[curve_over]; ALL_TAC] THEN
  MP_TAC(ISPECL (pvs @ [`sg:B->B`; `tg:A->A`])
    CURVE_PIC0_TORSION_SEMILINEAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ph = IMAGE (frag_extend (frag_of o IMAGE (sg:B->B)))` THEN
  INTRO_TAC "phc pht phs phe" THEN
  SUBGOAL_THEN
   `group_pow (curve_pic0 (k:A ring,l:B ring) h) u c IN
    group_carrier(curve_pic0 (k,l) h) /\
    group_pow (curve_pic0 (k,l) h) (group_pow (curve_pic0 (k,l) h) u c) n =
    group_id(curve_pic0 (k,l) h)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW; GROUP_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_POW; GROUP_POW_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL (pvs @
   [`{x | x IN group_carrier(curve_pic0 (k:A ring,l:B ring) h) /\
          group_pow (curve_pic0 (k,l) h) x n =
          group_id(curve_pic0 (k,l) h)}`])
    CURVE_DIVISORIAL_WEIL_PAIRING_INJECTIVE_CURVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(ph:((B->bool)frag->bool)->(B->bool)frag->bool) u`;
    `group_pow (curve_pic0 (k:A ring,l:B ring) h) u c`]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `y:(B->bool)frag->bool` THEN STRIP_TAC THEN
  USE_THEN "phs" (MP_TAC o SPEC `y:(B->bool)frag->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN x (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))) THEN
  SUBGOAL_THEN
   `(e:((B->bool)frag->bool)->((B->bool)frag->bool)->A) u
      ((ph:((B->bool)frag->bool)->(B->bool)frag->bool) x) = e u x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL (pvs @ [u; x; phx])
      CURVE_DIVISORIAL_WEIL_PAIRING_RIGHT_SHIFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "uo" MATCH_MP_TAC THEN USE_THEN "disp" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "phe" (MP_TAC o SPECL [u; x]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL (pvs @ [u; phx; `c:num`])
    CURVE_DIVISORIAL_WEIL_PAIRING_POW_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "tc" MATCH_MP_TAC THEN
  MP_TAC(ISPECL (pvs @ [u; x])
    CURVE_DIVISORIAL_WEIL_PAIRING_ROOT_OF_UNITY) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* If moreover c * (c - 1) is prime to n, the orthogonal of f is isotropic.  *)
(* ------------------------------------------------------------------------- *)

let CURVE_WEIL_ORTHOGONAL_ISOTROPIC = prove
 (`!k l (h:A->B) n e f sg tg c u u'.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_over (k,l) h /\ ~(n = 0) /\
        curve_divisorial_weil_pairing (k,l) h n e /\
        ring_automorphism l sg /\ ring_automorphism k tg /\
        (!b. b IN ring_carrier k ==> sg(h b) = h(tg b)) /\
        (!z. z IN ring_carrier k /\ ring_pow k z n = ring_1 k
             ==> tg z = ring_pow k z c) /\
        coprime(c * (c - 1),n) /\
        (!x. x IN group_carrier(curve_pic0 (k,l) h) /\
             group_pow (curve_pic0 (k,l) h) x n =
             group_id(curve_pic0 (k,l) h)
             ==> group_mul (curve_pic0 (k,l) h)
                   (IMAGE (frag_extend (frag_of o IMAGE sg)) x)
                   (group_inv (curve_pic0 (k,l) h) x) IN f) /\
        u IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) u n = group_id(curve_pic0 (k,l) h) /\
        (!a. a IN f ==> e u a = ring_1 k) /\
        u' IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) u' n = group_id(curve_pic0 (k,l) h) /\
        (!a. a IN f ==> e u' a = ring_1 k)
        ==> e u u' = ring_1 k`,
  let pvs = [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`] in
  let fvs = [`f:((B->bool)frag->bool)->bool`; `sg:B->B`; `tg:A->A`;
    `c:num`] in
  let u = `u:(B->bool)frag->bool` and u' = `u':(B->bool)frag->bool` in
  REPEAT GEN_TAC THEN INTRO_TAC
   "ac chz fex ex co nz pe sa ta st tc cop disp uc ut uo vc vt vo" THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_has_principal_divisors (k:A ring,l:B ring) h`
  ASSUME_TAC THENL [ASM_SMT_TAC[curve_over]; ALL_TAC] THEN
  MP_TAC(ISPECL (pvs @ fvs @ [u]) CURVE_WEIL_ORTHOGONAL_SEMILINEAR) THEN
  MP_TAC(ISPECL (pvs @ fvs @ [u']) CURVE_WEIL_ORTHOGONAL_SEMILINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_pow (curve_pic0 (k:A ring,l:B ring) h) u' c IN
    group_carrier(curve_pic0 (k,l) h) /\
    group_pow (curve_pic0 (k,l) h) (group_pow (curve_pic0 (k,l) h) u' c) n =
    group_id(curve_pic0 (k,l) h)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW; GROUP_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_POW; GROUP_POW_ID];
    ALL_TAC] THEN
  ABBREV_TAC
   `z = (e:((B->bool)frag->bool)->((B->bool)frag->bool)->A) u u'` THEN
  MP_TAC(ISPECL (pvs @ [u; u'])
    CURVE_DIVISORIAL_WEIL_PAIRING_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_pow k (z:A) (c * c) = ring_pow k z c` ASSUME_TAC THENL
   [MP_TAC(ISPECL (pvs @ [`sg:B->B`; `tg:A->A`; u; u'])
      CURVE_DIVISORIAL_WEIL_PAIRING_SEMILINEAR) THEN
    MP_TAC(ISPECL (pvs @
      [u; `group_pow (curve_pic0 (k:A ring,l:B ring) h) u' c`; `c:num`])
      CURVE_DIVISORIAL_WEIL_PAIRING_POW_LEFT) THEN
    MP_TAC(ISPECL (pvs @ [u; u'; `c:num`])
      CURVE_DIVISORIAL_WEIL_PAIRING_POW_RIGHT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_POW_POW] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "tc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (z:A) (c * (c - 1)) = ring_1 k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_pow k (z:A) c`;
      `ring_pow k (z:A) (c * (c - 1))`; `ring_1 k:A`]
      INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_1; RING_MUL_RID;
                 GSYM RING_POW_ADD; FIELD_POW_EQ_0] THEN
    SUBGOAL_THEN `c + c * (c - 1) = c * c` SUBST1_TAC THENL
     [SPEC_TAC(`c:num`,`c:num`) THEN INDUCT_TAC THEN
      REWRITE_TAC[SUC_SUB1; MULT_CLAUSES; ADD_CLAUSES; SUB_0] THEN
      ARITH_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `c * (c - 1)`; `n:num`]
    RING_POW_COPRIME_EQ_1) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Then the orthogonal of a subgroup f of the classes killed by n lies in f. *)
(* ------------------------------------------------------------------------- *)

let CURVE_WEIL_ORTHOGONAL_SUBSET = prove
 (`!k l (h:A->B) n e f sg tg c u.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_over (k,l) h /\ ~(n = 0) /\
        curve_divisorial_weil_pairing (k,l) h n e /\
        f subgroup_of curve_pic0 (k,l) h /\
        (!a. a IN f
             ==> group_pow (curve_pic0 (k,l) h) a n =
                 group_id(curve_pic0 (k,l) h)) /\
        ring_automorphism l sg /\ ring_automorphism k tg /\
        (!b. b IN ring_carrier k ==> sg(h b) = h(tg b)) /\
        (!z. z IN ring_carrier k /\ ring_pow k z n = ring_1 k
             ==> tg z = ring_pow k z c) /\
        coprime(c * (c - 1),n) /\
        (!x. x IN group_carrier(curve_pic0 (k,l) h) /\
             group_pow (curve_pic0 (k,l) h) x n =
             group_id(curve_pic0 (k,l) h)
             ==> group_mul (curve_pic0 (k,l) h)
                   (IMAGE (frag_extend (frag_of o IMAGE sg)) x)
                   (group_inv (curve_pic0 (k,l) h) x) IN f) /\
        u IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) u n = group_id(curve_pic0 (k,l) h) /\
        (!a. a IN f ==> e u a = ring_1 k)
        ==> u IN f`,
  let pvs = [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`] in
  let fvs = [`f:((B->bool)frag->bool)->bool`; `sg:B->B`; `tg:A->A`;
    `c:num`] in
  let u = `u:(B->bool)frag->bool` and y = `y:(B->bool)frag->bool` in
  REPEAT GEN_TAC THEN INTRO_TAC
   "ac chz fex ex co nz pe fs ft sa ta st tc cop disp uc ut uo" THEN
  MP_TAC(ISPECL (pvs @ [`f:((B->bool)frag->bool)->bool`; u])
    CURVE_WEIL_ORTHOGONAL_DOUBLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC y THEN STRIP_TAC THEN
  MP_TAC(ISPECL (pvs @ fvs @ [y; u]) CURVE_WEIL_ORTHOGONAL_ISOTROPIC) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The orthogonal of a set of classes killed by n is a subgroup.             *)
(* ------------------------------------------------------------------------- *)

let CURVE_WEIL_ORTHOGONAL_SUBGROUP = prove
 (`!k l (h:A->B) n e f.
        field_extension (k,l) h /\
        curve_divisorial_weil_pairing (k,l) h n e /\
        (!a. a IN f
             ==> a IN group_carrier(curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) a n =
                 group_id(curve_pic0 (k,l) h))
        ==> {u | u IN group_carrier(curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) u n =
                 group_id(curve_pic0 (k,l) h) /\
                 !a. a IN f ==> e u a = ring_1 k}
            subgroup_of curve_pic0 (k,l) h`,
  let pvs = [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`] in
  let u = `u:(B->bool)frag->bool` and v = `v:(B->bool)frag->bool`
  and a = `a:(B->bool)frag->bool`
  and iu = `group_inv (curve_pic0 (k:A ring,l:B ring) h) u` in
  REPEAT GEN_TAC THEN INTRO_TAC "fex pe ft" THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUP_ID; GROUP_POW_ID] THEN X_GEN_TAC a THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_ID_LEFT THEN
    EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC u THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`; u; u]
      CURVE_PIC0_TORSION_MUL_INV) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC a THEN DISCH_TAC THEN
    MP_TAC(ISPECL (pvs @ [iu; a]) CURVE_DIVISORIAL_WEIL_PAIRING_NONZERO) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL (pvs @ [a]) CURVE_DIVISORIAL_WEIL_PAIRING_ID_LEFT) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL (pvs @ [u; iu; a])
      CURVE_DIVISORIAL_WEIL_PAIRING_MUL_LEFT) THEN
    ASM_SIMP_TAC[GROUP_MUL_RINV; RING_MUL_LID] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC [u; v] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`; u; v]
      CURVE_PIC0_TORSION_MUL_INV) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC a THEN DISCH_TAC THEN
    MP_TAC(ISPECL (pvs @ [u; v; a])
      CURVE_DIVISORIAL_WEIL_PAIRING_MUL_LEFT) THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_1]]);;

(* ------------------------------------------------------------------------- *)
(* A semilinear automorphism that maps a set f of classes killed by n into   *)
(* itself maps the orthogonal of f into itself: it is one to one on the      *)
(* classes and f is finite, so it maps f onto f.                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_WEIL_ORTHOGONAL_IMAGE = prove
 (`!k l (h:A->B) n e f sg tg u.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_over (k,l) h /\ ~(n = 0) /\
        curve_divisorial_weil_pairing (k,l) h n e /\
        ring_automorphism l sg /\ ring_automorphism k tg /\
        (!b. b IN ring_carrier k ==> sg(h b) = h(tg b)) /\
        (!a. a IN f
             ==> a IN group_carrier(curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) a n =
                 group_id(curve_pic0 (k,l) h) /\
                 IMAGE (frag_extend (frag_of o IMAGE sg)) a IN f) /\
        u IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) u n = group_id(curve_pic0 (k,l) h) /\
        (!a. a IN f ==> e u a = ring_1 k)
        ==> !a. a IN f
                ==> e (IMAGE (frag_extend (frag_of o IMAGE sg)) u) a =
                    ring_1 k`,
  let pvs = [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`] in
  let u = `u:(B->bool)frag->bool` and a = `a:(B->bool)frag->bool`
  and b = `b:(B->bool)frag->bool` in
  REPEAT GEN_TAC THEN
  INTRO_TAC "ac chz fex ex co nz pe sa ta st ft uc ut uo" THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_has_principal_divisors (k:A ring,l:B ring) h`
  ASSUME_TAC THENL [ASM_SMT_TAC[curve_over]; ALL_TAC] THEN
  SUBGOAL_THEN `(tg:A->A) (ring_1 k) = ring_1 k` (LABEL_TAC "t1") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
    ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `tg:A->A`]
    CURVE_PIC0_IMAGE) THEN
  ASM_REWRITE_TAC[group_automorphism; GROUP_ISOMORPHISM] THEN
  DISCH_THEN(LABEL_TAC "inj" o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL (pvs @ [`sg:B->B`; `tg:A->A`])
    CURVE_PIC0_TORSION_SEMILINEAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ph = IMAGE (frag_extend (frag_of o IMAGE (sg:B->B)))` THEN
  INTRO_TAC "phc pht phs phe" THEN
  SUBGOAL_THEN `FINITE(f:((B->bool)frag->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC
     `{x | x IN group_carrier(curve_pic0 (k:A ring,l:B ring) h) /\
           group_pow (curve_pic0 (k,l) h) x n =
           group_id(curve_pic0 (k,l) h)}` THEN
    CONJ_TAC THENL
     [USE_THEN "ex" (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC CURVE_PIC0_TORSION_FINITE THEN
      EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ph:((B->bool)frag->bool)->(B->bool)frag->bool) f = f`
  (LABEL_TAC "pf") THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC a THEN DISCH_TAC THEN
  REMOVE_THEN "pf" (MP_TAC o SPEC a o GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN b (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  USE_THEN "phe" (MP_TAC o SPECL [u; b]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Let ws be an automorphism of l over k that maps the set f of classes      *)
(* killed by n into itself, (sg,tg) a semilinear automorphism with the       *)
(* exponent c on the n-th roots of unity, and let ws x * sg x lie in f for   *)
(* every class x killed by n. Then sg u * (ws u)^c = 1 on the orthogonal of  *)
(* f: for x killed by n, e u x * e (ws u) (sg x) = e (ws u) (ws x * sg x) =  *)
(* 1, so e (sg u * (ws u)^c) (sg x) = (e u x * e (ws u) (sg x))^c = 1.       *)
(* ------------------------------------------------------------------------- *)

let CURVE_WEIL_ORTHOGONAL_SWAP = prove
 (`!k l (h:A->B) n e f ws sg tg c u.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_over (k,l) h /\ ~(n = 0) /\
        curve_divisorial_weil_pairing (k,l) h n e /\
        ring_automorphism l ws /\
        (!b. b IN ring_carrier k ==> ws(h b) = h b) /\
        ring_automorphism l sg /\ ring_automorphism k tg /\
        (!b. b IN ring_carrier k ==> sg(h b) = h(tg b)) /\
        (!z. z IN ring_carrier k /\ ring_pow k z n = ring_1 k
             ==> tg z = ring_pow k z c) /\
        (!a. a IN f
             ==> a IN group_carrier(curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) a n =
                 group_id(curve_pic0 (k,l) h) /\
                 IMAGE (frag_extend (frag_of o IMAGE ws)) a IN f) /\
        (!x. x IN group_carrier(curve_pic0 (k,l) h) /\
             group_pow (curve_pic0 (k,l) h) x n =
             group_id(curve_pic0 (k,l) h)
             ==> group_mul (curve_pic0 (k,l) h)
                   (IMAGE (frag_extend (frag_of o IMAGE ws)) x)
                   (IMAGE (frag_extend (frag_of o IMAGE sg)) x) IN f) /\
        u IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) u n = group_id(curve_pic0 (k,l) h) /\
        (!a. a IN f ==> e u a = ring_1 k)
        ==> group_mul (curve_pic0 (k,l) h)
              (IMAGE (frag_extend (frag_of o IMAGE sg)) u)
              (group_pow (curve_pic0 (k,l) h)
                 (IMAGE (frag_extend (frag_of o IMAGE ws)) u) c) =
            group_id(curve_pic0 (k,l) h)`,
  let pvs = [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`] in
  let u = `u:(B->bool)frag->bool` and x = `x:(B->bool)frag->bool`
  and y = `y:(B->bool)frag->bool`
  and pwu = `(pw:((B->bool)frag->bool)->(B->bool)frag->bool) u`
  and psu = `(ps:((B->bool)frag->bool)->(B->bool)frag->bool) u`
  and pwx = `(pw:((B->bool)frag->bool)->(B->bool)frag->bool) x`
  and psx = `(ps:((B->bool)frag->bool)->(B->bool)frag->bool) x` in
  let pwuc = mk_comb(mk_comb
   (`group_pow (curve_pic0 (k:A ring,l:B ring) h)`,pwu),`c:num`) in
  REPEAT GEN_TAC THEN INTRO_TAC
   "ac chz fex ex co nz pe wa wk sa ta st tc ft swp uc ut uo" THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_has_principal_divisors (k:A ring,l:B ring) h`
  ASSUME_TAC THENL [ASM_SMT_TAC[curve_over]; ALL_TAC] THEN
  MP_TAC(ISPECL (pvs @
    [`f:((B->bool)frag->bool)->bool`; `ws:B->B`; `I:A->A`; u])
    CURVE_WEIL_ORTHOGONAL_IMAGE) THEN
  ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM] THEN
  DISCH_THEN(LABEL_TAC "wo") THEN
  MP_TAC(ISPECL (pvs @ [`ws:B->B`; `I:A->A`])
    CURVE_PIC0_TORSION_SEMILINEAR_FACTS) THEN
  ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM] THEN
  MP_TAC(ISPECL (pvs @ [`sg:B->B`; `tg:A->A`])
    CURVE_PIC0_TORSION_SEMILINEAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `pw = IMAGE (frag_extend (frag_of o IMAGE (ws:B->B)))` THEN
  ABBREV_TAC `ps = IMAGE (frag_extend (frag_of o IMAGE (sg:B->B)))` THEN
  INTRO_TAC "psc pst pss pse" THEN INTRO_TAC "pwc pwt pws pwe" THEN
  SUBGOAL_THEN
   `(pw:((B->bool)frag->bool)->(B->bool)frag->bool) u IN
    group_carrier(curve_pic0 (k:A ring,l:B ring) h) /\
    group_pow (curve_pic0 (k,l) h) (pw u) n = group_id(curve_pic0 (k,l) h) /\
    (ps:((B->bool)frag->bool)->(B->bool)frag->bool) u IN
    group_carrier(curve_pic0 (k,l) h) /\
    group_pow (curve_pic0 (k,l) h) (ps u) n = group_id(curve_pic0 (k,l) h)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (curve_pic0 (k:A ring,l:B ring) h)
      ((pw:((B->bool)frag->bool)->(B->bool)frag->bool) u) c IN
    group_carrier(curve_pic0 (k,l) h) /\
    group_pow (curve_pic0 (k,l) h)
      (group_pow (curve_pic0 (k,l) h) (pw u) c) n =
    group_id(curve_pic0 (k,l) h)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW; GROUP_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_POW; GROUP_POW_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`; psu; pwuc]
    CURVE_PIC0_TORSION_MUL_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL (pvs @
    [mk_comb(mk_comb(`group_mul (curve_pic0 (k:A ring,l:B ring) h)`,psu),
             pwuc)])
    CURVE_DIVISORIAL_WEIL_PAIRING_LEFT_NONDEGENERATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC y THEN STRIP_TAC THEN
  USE_THEN "pss" (MP_TAC o SPEC y) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN x (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))) THEN
  SUBGOAL_THEN
   `(pw:((B->bool)frag->bool)->(B->bool)frag->bool) x IN
    group_carrier(curve_pic0 (k:A ring,l:B ring) h) /\
    group_pow (curve_pic0 (k,l) h) (pw x) n = group_id(curve_pic0 (k,l) h)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k
     ((e:((B->bool)frag->bool)->((B->bool)frag->bool)->A) u x)
     (e ((pw:((B->bool)frag->bool)->(B->bool)frag->bool) u)
        ((ps:((B->bool)frag->bool)->(B->bool)frag->bool) x)) = ring_1 k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL (pvs @ [pwu; pwx; psx])
      CURVE_DIVISORIAL_WEIL_PAIRING_MUL_RIGHT) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "pwe" (MP_TAC o SPECL [u; x]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "wo" MATCH_MP_TAC THEN USE_THEN "swp" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL (pvs @ [psu; pwuc; psx])
    CURVE_DIVISORIAL_WEIL_PAIRING_MUL_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "pse" (MP_TAC o SPECL [u; x]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL (pvs @ [pwu; psx; `c:num`])
    CURVE_DIVISORIAL_WEIL_PAIRING_POW_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL (pvs @ [u; x])
    CURVE_DIVISORIAL_WEIL_PAIRING_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL (pvs @ [pwu; psx])
    CURVE_DIVISORIAL_WEIL_PAIRING_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_ONE]);;

the_interface := mg_weil_orth_saved_interface;;
type_invention_error := mg_weil_orth_saved_tie;;
