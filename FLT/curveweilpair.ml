(* ========================================================================= *)
(* Weil data and the divisorial Weil pairing on the n-torsion of the Picard  *)
(* group of degree 0 of the function field of a curve: symmetry,             *)
(* nonvanishing and additivity of the pairing value of a Weil datum, its     *)
(* invariance under principal changes, bilinearity and antisymmetry of the   *)
(* pairing, semilinearity under compatible automorphisms, change of level,   *)
(* existence of the pairing over an algebraically closed field, its          *)
(* nondegeneracy when the Picard groups of the Kummer covers are divisible,  *)
(* and its compatibility with pullback and pushforward along finite          *)
(* extensions and with correspondences.                                      *)
(*                                                                           *)
(* The route: the pairing value of a Weil datum (d1,d2,f1,f2), with div f1 = *)
(* n d1, div f2 = n d2 and disjoint supports, is f1(d2) / f2(d1); by Weil    *)
(* reciprocity (FLT/curveweilrec.ml) it does not change when d1 or d2        *)
(* changes by a principal divisor (CURVE_WEIL_DATUM_PAIRING_PRINCIPAL_SUB),  *)
(* so it induces a pairing on the n-torsion classes                          *)
(* (CURVE_DIVISORIAL_WEIL_PAIRING_EXISTS_GEN).                               *)
(*                                                                           *)
(* The bilinearity of the pairing and its nondegeneracy: for an n-torsion    *)
(* class x other than 0 with div f = n d, a Kummer cover l' of l contains an *)
(* n-th root c of f and an automorphism s with s c = u c for an n-th root of *)
(* unity u other than 1, and the pairing of x with the class of a            *)
(* pushforward is the inverse of u                                           *)
(* (CURVE_DIVISORIAL_WEIL_PAIRING_KUMMER_NONTRIVIAL).                        *)
(*                                                                           *)
(* Functoriality: the pairing value of a Weil datum is the pairing value of  *)
(* its pullback and pushforward along a finite separable or purely           *)
(* inseparable extension, and the divisorial Weil pairing is compatible with *)
(* correspondences and with pullback against pushforward of Picard classes.  *)
(* The purely inseparable form of the pairing statement takes the norm       *)
(* formula hypothesis (the pushforward of the divisor of f is the divisor of *)
(* the norm of f) as an antecedent.                                          *)
(*                                                                           *)
(* New constants: curve_weil_datum and curve_divisorial_weil_pairing. The    *)
(* file needs FLT/curveweilrec.ml, FLT/curvepic0.ml,                         *)
(* FLT/curvekummergcd.ml, FLT/curveevalinsep.ml and                          *)
(* FLT/curvecorrespondence.ml.                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 39 of the 41 theorems of this file are kept.  *)

needs "FLT/curveweilrec.ml";;
needs "FLT/curvepic0.ml";;
needs "FLT/curvekummergcd.ml";;
needs "Library/ringtheory_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* Weil data                                                                 *)
(* ------------------------------------------------------------------------- *)

(* The data d1, d2, f1, f2 and the six properties.                           *)
let curve_weil_datum = new_definition
 `curve_weil_datum (k:A ring,l:B ring) (h:A->B) n
                   (d1:(B->bool)frag,d2:(B->bool)frag,f1:B,f2:B) <=>
        d1 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        d2 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        f1 IN ring_carrier l /\ ~(f1 = ring_0 l) /\
        f2 IN ring_carrier l /\ ~(f2 = ring_0 l) /\
        (!w. curve_place (k,l) h w
             ==> curve_ord l w f1 = &n * dest_frag d1 w) /\
        (!w. curve_place (k,l) h w
             ==> curve_ord l w f2 = &n * dest_frag d2 w) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag d1 w = &0 \/ dest_frag d2 w = &0) /\
        (!w. w IN frag_support d1 \/ w IN frag_support d2
             ==> curve_place_degree (k,l) h w = 1)`;;

(* Exchanging the two halves of a Weil datum. *)
let CURVE_WEIL_DATUM_SYM = prove
 (`!k l (h:A->B) n d1 d2 f1 f2.
        curve_weil_datum (k,l) h n (d1,d2,f1,f2) <=>
        curve_weil_datum (k,l) h n (d2,d1,f2,f1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_weil_datum] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

(* The places on the support of d2 are rational, and f1 is a unit there. *)
let CURVE_WEIL_DATUM_SUPPORT_PLACE = prove
 (`!k l (h:A->B) n d1 d2 f1 f2.
        field_extension (k,l) h /\ curve_weil_datum (k,l) h n (d1,d2,f1,f2)
        ==> !w. w IN frag_support d2
                ==> curve_place (k,l) h w /\
                    curve_place_degree (k,l) h w = 1 /\
                    curve_ord l w f1 = &0 /\ f1 IN w /\
                    ~(curve_eval (k,l) h w f1 = ring_0 k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_weil_datum] THEN STRIP_TAC THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET]) THEN
  SUBGOAL_THEN `curve_place (k:A ring,l:B ring) (h:A->B) (w:B->bool)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place_degree (k:A ring,l:B ring) (h:A->B) (w:B->bool) = 1`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(dest_frag (d2:(B->bool)frag) (w:B->bool) = &0)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(w:B->bool) IN frag_support (d2:(B->bool)frag)` THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `dest_frag (d1:(B->bool)frag) (w:B->bool) = &0`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord (l:B ring) (w:B->bool) (f1:B) = &0`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `curve_ord (l:B ring) (w:B->bool) (f1:B) =
      (&(n:num):int) * dest_frag (d1:(B->bool)frag) w`
    SUBST1_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[INT_MUL_RZERO]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f1:B`]
      CURVE_PLACE_MEM_ORD) THEN ASM_REWRITE_TAC[INT_LE_REFL];
    MATCH_MP_TAC CURVE_EVAL_NONZERO THEN ASM_REWRITE_TAC[]]);;

(* The two values in the pairing of a Weil datum are nonzero. *)
let CURVE_WEIL_DATUM_DIVISOR_EVAL_NONZERO = prove
 (`!k l (h:A->B) n d1 d2 f1 f2.
        field_extension (k,l) h /\ curve_weil_datum (k,l) h n (d1,d2,f1,f2)
        ==> ~(curve_divisor_eval (k,l) h f1 d2 = ring_0 k) /\
            ~(curve_divisor_eval (k,l) h f2 d1 = ring_0 k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_weil_datum] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET]) THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  CONJ_TAC THEN
  (MATCH_MP_TAC CURVE_DIVISOR_EVAL_NONZERO THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `curve_place (k:A ring,l:B ring) (h:A->B) (w:B->bool)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CURVE_EVAL_NONZERO THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[frag_support; IN_ELIM_THM]) THEN
  ASM_SMT_TAC[INT_MUL_RZERO]));;

(* The conditions on each half (d1,f1) and (d2,f2) of a Weil datum. *)
let CURVE_WEIL_DATUM_HALVES = prove
 (`!k l (h:A->B) n d1 d2 f1 f2.
        curve_weil_datum (k,l) h n (d1,d2,f1,f2)
        ==> (d1 IN group_carrier
                    (free_abelian_group {w | curve_place (k,l) h w}) /\
             f1 IN ring_carrier l /\ ~(f1 = ring_0 l) /\
             (!w. curve_place (k,l) h w
                  ==> curve_ord l w f1 = &n * dest_frag d1 w) /\
             (!w. w IN frag_support d1
                  ==> curve_place_degree (k,l) h w = 1)) /\
            (d2 IN group_carrier
                    (free_abelian_group {w | curve_place (k,l) h w}) /\
             f2 IN ring_carrier l /\ ~(f2 = ring_0 l) /\
             (!w. curve_place (k,l) h w
                  ==> curve_ord l w f2 = &n * dest_frag d2 w) /\
             (!w. w IN frag_support d2
                  ==> curve_place_degree (k,l) h w = 1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_weil_datum] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pairing value of a Weil datum                                         *)
(* ------------------------------------------------------------------------- *)

let CURVE_WEIL_DATUM_SYMM_PAIRING =
  let field_div_sym = prove
 (`!k (a:A) b. field k /\ a IN ring_carrier k /\ b IN ring_carrier k
               ==> ring_div k b a = ring_inv k (ring_div k a b)`,
  FIELD_TAC) in
  prove
 (`!k l (h:A->B) n d1 d2 f1 f2.
        field k /\ curve_weil_datum (k,l) h n (d1,d2,f1,f2)
        ==> ring_div k (curve_divisor_eval (k,l) h f2 d1)
                       (curve_divisor_eval (k,l) h f1 d2) =
            ring_inv k (ring_div k (curve_divisor_eval (k,l) h f1 d2)
                                   (curve_divisor_eval (k,l) h f2 d1))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC field_div_sym THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_EVAL_IN_CARRIER]);;

let CURVE_WEIL_DATUM_PAIRING_NONZERO =
  let field_div_nonzero = prove
 (`!k (a:A) b. field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
               ~(a = ring_0 k) /\ ~(b = ring_0 k)
               ==> ~(ring_div k a b = ring_0 k)`,
  FIELD_TAC) in
  prove
 (`!k l (h:A->B) n d1 d2 f1 f2.
        field_extension (k,l) h /\ curve_weil_datum (k,l) h n (d1,d2,f1,f2)
        ==> ~(ring_div k (curve_divisor_eval (k,l) h f1 d2)
                         (curve_divisor_eval (k,l) h f2 d1) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`]
         CURVE_WEIL_DATUM_DIVISOR_EVAL_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC field_div_nonzero THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_EVAL_IN_CARRIER] THEN
  ASM_MESON_TAC[field_extension]);;

let CURVE_WEIL_DATUM_ADD_LEFT_PAIRING = prove
 (`!k l (h:A->B) n d1 d1' d2 f1 f1' f2.
        field_extension (k,l) h /\
        curve_weil_datum (k,l) h n (d1,d2,f1,f2) /\
        curve_weil_datum (k,l) h n (d1',d2,f1',f2)
        ==> ring_div k (curve_divisor_eval (k,l) h (ring_mul l f1 f1') d2)
                       (curve_divisor_eval (k,l) h f2 (frag_add d1 d1')) =
            ring_mul k
             (ring_div k (curve_divisor_eval (k,l) h f1 d2)
                         (curve_divisor_eval (k,l) h f2 d1))
             (ring_div k (curve_divisor_eval (k,l) h f1' d2)
                         (curve_divisor_eval (k,l) h f2 d1'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_weil_datum (k:A ring,l:B ring) (h:A->B) n (d2,d1,f2,f1) /\
    curve_weil_datum (k,l) h n (d2,d1',f2,f1')`
  STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[CURVE_WEIL_DATUM_SYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(d2:(B->bool)frag) IN
    group_carrier
     (free_abelian_group {w | curve_place (k:A ring,l:B ring) (h:A->B) w})`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `curve_weil_datum (k:A ring,l:B ring) (h:A->B) n (d1,d2,f1,f2)` THEN
    SIMP_TAC[curve_weil_datum]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`]
         CURVE_WEIL_DATUM_SUPPORT_PLACE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d1':(B->bool)frag`; `d2:(B->bool)frag`; `f1':B`; `f2:B`]
         CURVE_WEIL_DATUM_SUPPORT_PLACE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d2:(B->bool)frag`; `d1:(B->bool)frag`; `f2:B`; `f1:B`]
         CURVE_WEIL_DATUM_SUPPORT_PLACE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d2:(B->bool)frag`; `d1':(B->bool)frag`; `f2:B`; `f1':B`]
         CURVE_WEIL_DATUM_SUPPORT_PLACE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`]
         CURVE_WEIL_DATUM_DIVISOR_EVAL_NONZERO) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d1':(B->bool)frag`; `d2:(B->bool)frag`; `f1':B`; `f2:B`]
         CURVE_WEIL_DATUM_DIVISOR_EVAL_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_divisor_eval (k,l) (h:A->B) (ring_mul l f1 f1') d2 =
    ring_mul k (curve_divisor_eval (k,l) h f1 d2)
               (curve_divisor_eval (k,l) h f1' d2)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_EVAL_MUL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_divisor_eval (k,l) (h:A->B) f2 (frag_add d1 d1') =
    ring_mul k (curve_divisor_eval (k,l) h f2 d1)
               (curve_divisor_eval (k,l) h f2 d1')`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_EVAL_ADD THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(GSYM FIELD_FRACTION_MUL) THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_EVAL_IN_CARRIER]);;

(* Divisors with the same class in Pic0 differ by a principal divisor. *)
let CURVE_PIC0_COSET_EQ_PRINCIPAL = prove
 (`!k l (h:A->B) a b.
        field l /\
        a IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        b IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        right_coset (free_abelian_group {w | curve_place (k,l) h w})
         (curve_principal_divisors (k,l) h INTER
          {z | curve_divisor_degree (k,l) h z = &0}) a =
        right_coset (free_abelian_group {w | curve_place (k,l) h w})
         (curve_principal_divisors (k,l) h INTER
          {z | curve_divisor_degree (k,l) h z = &0}) b
        ==> frag_sub a b IN curve_principal_divisors (k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`free_abelian_group {w | curve_place (k:A ring,l:B ring) (h:A->B) w}`;
    `curve_principal_divisors (k:A ring,l:B ring) (h:A->B) INTER
     {z | curve_divisor_degree (k,l) h z = &0}`;
    `a:(B->bool)frag`; `b:(B->bool)frag`] RIGHT_COSET_EQ) THEN
  ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP] THEN
  REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; IN_INTER] THEN
  REWRITE_TAC[FRAG_MODULE
   `!a b:A frag. frag_add a (frag_neg b) = frag_sub a b`] THEN
  MESON_TAC[]);;

let CURVE_WEIL_DATUM_PAIRING_PRINCIPAL_SUB =
  let field_div_mul_cancel = prove
 (`!k (a:A) b x.
        field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> ring_div k (ring_mul k a x) (ring_mul k b x) = ring_div k a b`,
  FIELD_TAC) in
  let datum_add_support = prove
 (`!k l (h:A->B) n d1 d2 f1 f2 e f1'.
        curve_weil_datum (k,l) h n (d1,d2,f1,f2) /\
        curve_weil_datum (k,l) h n (frag_add d1 e,d2,f1',f2) /\
        e IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> (!w. curve_place (k,l) h w /\ ~(dest_frag d2 w = &0)
                 ==> dest_frag e w = &0) /\
            (!w. w IN frag_support e
                 ==> curve_place (k,l) h w /\
                     curve_place_degree (k,l) h w = 1 /\
                     dest_frag d2 w = &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_weil_datum] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET]) THEN
  SUBGOAL_THEN
   `!w. curve_place (k:A ring,l:B ring) (h:A->B) w /\
        ~(dest_frag (d2:(B->bool)frag) w = &0)
        ==> dest_frag (e:(B->bool)frag) w = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `dest_frag (d1:(B->bool)frag) (w:B->bool) = &0 /\
      dest_frag (frag_add d1 (e:(B->bool)frag)) w = &0`
    MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[DEST_FRAG_ADD] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `curve_place (k:A ring,l:B ring) (h:A->B) (w:B->bool)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(dest_frag (e:(B->bool)frag) (w:B->bool) = &0)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(w:B->bool) IN frag_support (e:(B->bool)frag)` THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `dest_frag (d2:(B->bool)frag) (w:B->bool) = &0`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `dest_frag (d1:(B->bool)frag) (w:B->bool) = &0` THENL
   [SUBGOAL_THEN
     `(w:B->bool) IN frag_support (frag_add d1 (e:(B->bool)frag))`
    ASSUME_TAC THENL
     [REWRITE_TAC[frag_support; IN_ELIM_THM; DEST_FRAG_ADD] THEN
      ASM_REWRITE_TAC[INT_ADD_LID];
      ASM_MESON_TAC[]];
    SUBGOAL_THEN `(w:B->bool) IN frag_support (d1:(B->bool)frag)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[frag_support; IN_ELIM_THM]; ASM_SMT_TAC[]]]) in
  let datum_add_principal_left = prove
 (`!k l (h:A->B) n d1 d2 f1 f2 e u.
        field_extension (k,l) h /\ curve_weil_reciprocity (k,l) h /\
        curve_weil_datum (k,l) h n (d1,d2,f1,f2) /\
        curve_weil_datum (k,l) h n
         (frag_add d1 e,d2,ring_mul l f1 (ring_pow l u n),f2) /\
        u IN ring_carrier l /\ ~(u = ring_0 l) /\
        e IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag e w = curve_ord l w u)
        ==> ring_div k
             (curve_divisor_eval (k,l) h (ring_mul l f1 (ring_pow l u n)) d2)
             (curve_divisor_eval (k,l) h f2 (frag_add d1 e)) =
            ring_div k (curve_divisor_eval (k,l) h f1 d2)
                       (curve_divisor_eval (k,l) h f2 d1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`;
                 `e:(B->bool)frag`; `ring_mul l (f1:B) (ring_pow l u n)`]
         datum_add_support) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_weil_datum (k:A ring,l:B ring) (h:A->B) n (d2,d1,f2,f1)`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[CURVE_WEIL_DATUM_SYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`]
         CURVE_WEIL_DATUM_SUPPORT_PLACE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d2:(B->bool)frag`; `d1:(B->bool)frag`; `f2:B`; `f1:B`]
         CURVE_WEIL_DATUM_SUPPORT_PLACE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  UNDISCH_TAC
   `curve_weil_datum (k:A ring,l:B ring) (h:A->B) n (d1,d2,f1,f2)` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[curve_weil_datum] th)) THEN
  SUBGOAL_THEN
   `!w. w IN frag_support d2
        ==> curve_ord (l:B ring) w (u:B) = &0 /\ u IN w /\
            ring_pow l u n IN w /\
            ~(curve_eval (k:A ring,l) (h:A->B) w u = ring_0 k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_place (k:A ring,l:B ring) (h:A->B) (w:B->bool) /\
      curve_place_degree (k,l) h w = 1`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `curve_ord (l:B ring) (w:B->bool) (u:B) = &0`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `dest_frag (e:(B->bool)frag) (w:B->bool) = &0`
      MP_TAC THENL
       [UNDISCH_TAC `(w:B->bool) IN frag_support (d2:(B->bool)frag)` THEN
        REWRITE_TAC[frag_support; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u:B) IN (w:B->bool)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `u:B`]
        CURVE_PLACE_MEM_ORD) THEN ASM_REWRITE_TAC[INT_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow l (u:B) n IN (w:B->bool)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `ring_pow l (u:B) n`] CURVE_PLACE_MEM_ORD) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `u:B`;
                     `n:num`] CURVE_ORD_POW) THEN
      ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; INT_MUL_RZERO; INT_LE_REFL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_EVAL_NONZERO THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN frag_support e
        ==> ~(curve_eval (k:A ring,l:B ring) (h:A->B) w f2 = ring_0 k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_place (k:A ring,l:B ring) (h:A->B) (w:B->bool) /\
      curve_place_degree (k,l) h w = 1 /\
      dest_frag (d2:(B->bool)frag) w = &0`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC CURVE_EVAL_NONZERO THEN ASM_SIMP_TAC[INT_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(curve_divisor_eval (k,l) (h:A->B) f2 e = ring_0 k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_EVAL_NONZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_divisor_eval (k,l) (h:A->B) (ring_pow l u n) d2 =
    curve_divisor_eval (k,l) h f2 e`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_pow k (curve_divisor_eval (k,l) (h:A->B) u d2) n` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:B`;
                     `d2:(B->bool)frag`; `&(n:num):int`]
        CURVE_DIVISOR_EVAL_ZPOW) THEN
      REWRITE_TAC[GROUP_ZPOW_POW; UNIT_GROUP_POW] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `curve_divisor_eval (k,l) (h:A->B) u
        (frag_cmul (&(n:num)) (d2:(B->bool)frag))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[CURVE_DIVISOR_EVAL_CMUL; GROUP_ZPOW_POW; UNIT_GROUP_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `frag_cmul (&(n:num)) (d2:(B->bool)frag) IN
      group_carrier
       (free_abelian_group {w | curve_place (k:A ring,l:B ring) (h:A->B) w})`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`&(n:num):int`; `d2:(B->bool)frag`] FRAG_SUPPORT_CMUL) THEN
      UNDISCH_TAC
       `(d2:(B->bool)frag) IN
        group_carrier
         (free_abelian_group {w | curve_place (k:A ring,l:B ring) (h:A->B) w})`
      THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
      MESON_TAC[SUBSET_TRANS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. curve_place (k:A ring,l:B ring) (h:A->B) w
          ==> dest_frag (frag_cmul (&(n:num)) (d2:(B->bool)frag)) w =
              curve_ord l w (f2:B)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[DEST_FRAG_CMUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. curve_place (k:A ring,l:B ring) (h:A->B) w
          ==> curve_ord l w (f2:B) = &0 \/ curve_ord l w (u:B) = &0`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      ASM_CASES_TAC `dest_frag (d2:(B->bool)frag) (w:B->bool) = &0` THENL
       [DISJ1_TAC THEN ASM_SIMP_TAC[INT_MUL_RZERO];
        DISJ2_TAC THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. w IN frag_support (frag_cmul (&(n:num)) (d2:(B->bool)frag))
          ==> curve_place_degree (k:A ring,l:B ring) (h:A->B) w = 1`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`&(n:num):int`; `d2:(B->bool)frag`] FRAG_SUPPORT_CMUL) THEN
      REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. w IN frag_support (e:(B->bool)frag)
          ==> curve_place_degree (k:A ring,l:B ring) (h:A->B) w = 1`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN
    UNDISCH_TAC `curve_weil_reciprocity (k:A ring,l:B ring) (h:A->B)` THEN
    REWRITE_TAC[curve_weil_reciprocity] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_divisor_eval (k,l) (h:A->B) (ring_mul l f1 (ring_pow l u n)) d2 =
    ring_mul k (curve_divisor_eval (k,l) h f1 d2)
               (curve_divisor_eval (k,l) h (ring_pow l u n) d2)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_EVAL_MUL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_divisor_eval (k,l) (h:A->B) f2 (frag_add d1 e) =
    ring_mul k (curve_divisor_eval (k,l) h f2 d1)
               (curve_divisor_eval (k,l) h f2 e)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_EVAL_ADD THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC field_div_mul_cancel THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_EVAL_IN_CARRIER]) in
  let frag_add_sub =
  FRAG_MODULE `!d1 d1':A frag. frag_add d1 (frag_sub d1' d1) = d1'` in
  let datum_degree_left = prove
 (`!k l (h:A->B) n d1 d2 f1 f2.
        curve_has_principal_divisors (k,l) h /\ ~(n = 0) /\
        curve_weil_datum (k,l) h n (d1,d2,f1,f2)
        ==> curve_divisor_degree (k,l) h d1 = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_weil_datum] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_cmul (&(n:num)) (d1:(B->bool)frag)`]
         CURVE_PRINCIPAL_DIVISOR_DEGREE) THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL; INT_ENTIRE; INT_OF_NUM_EQ] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`&(n:num):int`; `d1:(B->bool)frag`]
        FRAG_SUPPORT_CMUL) THEN
      UNDISCH_TAC
       `(d1:(B->bool)frag) IN
        group_carrier
         (free_abelian_group {w | curve_place (k:A ring,l:B ring) (h:A->B) w})`
      THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
      MESON_TAC[SUBSET_TRANS];
      EXISTS_TAC `f1:B` THEN ASM_SIMP_TAC[DEST_FRAG_CMUL]];
    SIMP_TAC[]]) in
  let datum_degree = prove
 (`!k l (h:A->B) n d1 d2 f1 f2.
        curve_has_principal_divisors (k,l) h /\ ~(n = 0) /\
        curve_weil_datum (k,l) h n (d1,d2,f1,f2)
        ==> curve_divisor_degree (k,l) h d1 = &0 /\
            curve_divisor_degree (k,l) h d2 = &0`,
  SMT_TAC[datum_degree_left; CURVE_WEIL_DATUM_SYM]) in
  let field_mul_inv_eq = prove
 (`!l (x:B) v c.
        field l /\ x IN ring_carrier l /\ v IN ring_carrier l /\
        ~(v = ring_0 l) /\ ring_mul l x (ring_inv l v) = c
        ==> x = ring_mul l c v`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_RID]) in
  let field_inv_inj = prove
 (`!k (x:A) y.
        field k /\ x IN ring_carrier k /\ ~(x = ring_0 k) /\
        y IN ring_carrier k /\ ~(y = ring_0 k) /\
        ring_inv k x = ring_inv k y
        ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`] RING_INV_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `y:A`] RING_INV_INV) THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN MESON_TAC[]) in
  let principal_sub_trans = prove
 (`!k l (h:A->B) a b c.
        field l /\
        frag_sub a b IN curve_principal_divisors (k,l) h /\
        frag_sub b c IN curve_principal_divisors (k,l) h
        ==> frag_sub a c IN curve_principal_divisors (k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_PRINCIPAL_DIVISORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[subgroup_of; FREE_ABELIAN_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `frag_sub (a:(B->bool)frag) c = frag_add (frag_sub a b) (frag_sub b c)`
  SUBST1_TAC THENL
   [MATCH_ACCEPT_TAC(FRAG_MODULE
     `!a b c:A frag. frag_sub a c = frag_add (frag_sub a b) (frag_sub b c)`);
    ASM_SIMP_TAC[]]) in
  let datum_cmul_principal = prove
 (`!k l (h:A->B) n d1 d2 f1 f2.
        curve_weil_datum (k,l) h n (d1,d2,f1,f2)
        ==> frag_cmul (&n) d1 IN curve_principal_divisors (k,l) h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_weil_datum] THEN STRIP_TAC THEN
  REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`&(n:num):int`; `d1:(B->bool)frag`]
      FRAG_SUPPORT_CMUL) THEN
    UNDISCH_TAC
     `(d1:(B->bool)frag) IN
      group_carrier
       (free_abelian_group {w | curve_place (k:A ring,l:B ring) (h:A->B) w})`
    THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[SUBSET_TRANS];
    EXISTS_TAC `f1:B` THEN ASM_SIMP_TAC[DEST_FRAG_CMUL]]) in
  let datum_class_torsion_left = prove
 (`!k l (h:A->B) n d1 d2 f1 f2.
        field l /\ curve_has_principal_divisors (k,l) h /\ ~(n = 0) /\
        curve_weil_datum (k,l) h n (d1,d2,f1,f2)
        ==> right_coset (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {z | curve_divisor_degree (k,l) h z = &0}) d1
            IN group_carrier(curve_pic0 (k,l) h) /\
            group_pow (curve_pic0 (k,l) h)
             (right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {z | curve_divisor_degree (k,l) h z = &0}) d1) n =
            group_id(curve_pic0 (k,l) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`]
         datum_degree) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`]
         datum_cmul_principal) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(d1:(B->bool)frag) IN
    group_carrier
     (free_abelian_group {w | curve_place (k:A ring,l:B ring) (h:A->B) w})`
  ASSUME_TAC THENL [ASM_SMT_TAC[curve_weil_datum]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[CURVE_PIC0] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `d1:(B->bool)frag` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_PIC0_POW_EQ_ID THEN ASM_REWRITE_TAC[]]) in
  let datum_class_torsion = prove
 (`!k l (h:A->B) n d1 d2 f1 f2.
        field l /\ curve_has_principal_divisors (k,l) h /\ ~(n = 0) /\
        curve_weil_datum (k,l) h n (d1,d2,f1,f2)
        ==> (right_coset (free_abelian_group {w | curve_place (k,l) h w})
              (curve_principal_divisors (k,l) h INTER
               {z | curve_divisor_degree (k,l) h z = &0}) d1
             IN group_carrier(curve_pic0 (k,l) h) /\
             group_pow (curve_pic0 (k,l) h)
              (right_coset (free_abelian_group {w | curve_place (k,l) h w})
                (curve_principal_divisors (k,l) h INTER
                 {z | curve_divisor_degree (k,l) h z = &0}) d1) n =
             group_id(curve_pic0 (k,l) h)) /\
            (right_coset (free_abelian_group {w | curve_place (k,l) h w})
              (curve_principal_divisors (k,l) h INTER
               {z | curve_divisor_degree (k,l) h z = &0}) d2
             IN group_carrier(curve_pic0 (k,l) h) /\
             group_pow (curve_pic0 (k,l) h)
              (right_coset (free_abelian_group {w | curve_place (k,l) h w})
                (curve_principal_divisors (k,l) h INTER
                 {z | curve_divisor_degree (k,l) h z = &0}) d2) n =
             group_id(curve_pic0 (k,l) h))`,
  SMT_TAC[datum_class_torsion_left; CURVE_WEIL_DATUM_SYM]) in
  let datum_intro = prove
 (`!k l (h:A->B) n d1 d2 f1 f2.
        (d1 IN group_carrier
                (free_abelian_group {w | curve_place (k,l) h w}) /\
         f1 IN ring_carrier l /\ ~(f1 = ring_0 l) /\
         (!w. curve_place (k,l) h w
              ==> curve_ord l w f1 = &n * dest_frag d1 w) /\
         (!w. w IN frag_support d1
              ==> curve_place_degree (k,l) h w = 1)) /\
        (d2 IN group_carrier
                (free_abelian_group {w | curve_place (k,l) h w}) /\
         f2 IN ring_carrier l /\ ~(f2 = ring_0 l) /\
         (!w. curve_place (k,l) h w
              ==> curve_ord l w f2 = &n * dest_frag d2 w) /\
         (!w. w IN frag_support d2
              ==> curve_place_degree (k,l) h w = 1)) /\
        (!w. w IN frag_support d1 ==> ~(w IN frag_support d2))
        ==> curve_weil_datum (k,l) h n (d1,d2,f1,f2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[curve_weil_datum] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[frag_support; IN_ELIM_THM]) THEN
    ASM_MESON_TAC[];
    ASM_SMT_TAC[]]) in
  let datum_principal_sub_left = prove
 (`!k l (h:A->B) n d1 d2 f1 f2 d1' f1'.
        field_extension (k,l) h /\ ~(n = 0) /\
        curve_has_principal_divisors (k,l) h /\
        curve_weil_reciprocity (k,l) h /\
        (!u. u IN ring_carrier l /\ ~(u = ring_0 l) /\
             (!w. curve_place (k,l) h w ==> curve_ord l w u = &0)
             ==> ?c. c IN ring_carrier k /\ u = h c) /\
        curve_weil_datum (k,l) h n (d1,d2,f1,f2) /\
        curve_weil_datum (k,l) h n (d1',d2,f1',f2) /\
        frag_sub d1' d1 IN curve_principal_divisors (k,l) h
        ==> ring_div k (curve_divisor_eval (k,l) h f1' d2)
                       (curve_divisor_eval (k,l) h f2 d1') =
            ring_div k (curve_divisor_eval (k,l) h f1 d2)
                       (curve_divisor_eval (k,l) h f2 d1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  UNDISCH_TAC
   `frag_sub (d1':(B->bool)frag) d1 IN
    curve_principal_divisors (k:A ring,l:B ring) (h:A->B)` THEN
  REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC)) THEN
  MP_TAC(REWRITE_RULE[curve_weil_datum] (ASSUME
   `curve_weil_datum (k:A ring,l:B ring) (h:A->B) n
     (d1:(B->bool)frag,d2:(B->bool)frag,f1:B,f2:B)`)) THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[curve_weil_datum] (ASSUME
   `curve_weil_datum (k:A ring,l:B ring) (h:A->B) n
     (d1':(B->bool)frag,d2:(B->bool)frag,f1':B,f2:B)`)) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow l (u:B) n IN ring_carrier l /\ ~(ring_pow l u n = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (f1:B) (ring_pow l (u:B) n) IN ring_carrier l /\
    ~(ring_mul l f1 (ring_pow l u n) = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> curve_ord l w (ring_mul l (f1:B) (ring_pow l (u:B) n)) =
            &n * dest_frag (d1':(B->bool)frag) w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f1:B`;
                   `ring_pow l (u:B) n`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `u:B`;
                   `n:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(MATCH_MP (ASSUME
     `!w. curve_place (k,l) (h:A->B) w
          ==> dest_frag (frag_sub (d1':(B->bool)frag) d1) w =
              curve_ord l w (u:B)`)
     (ASSUME `curve_place (k,l) (h:A->B) w`)) THEN
    MP_TAC(MATCH_MP (ASSUME
     `!w. curve_place (k,l) (h:A->B) w
          ==> curve_ord l w (f1:B) = &n * dest_frag (d1:(B->bool)frag) w`)
     (ASSUME `curve_place (k,l) (h:A->B) w`)) THEN
    REWRITE_TAC[DEST_FRAG_SUB] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_weil_datum (k,l) (h:A->B) n
     (d1',d2,ring_mul l (f1:B) (ring_pow l (u:B) n),f2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[curve_weil_datum] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`;
                 `frag_sub (d1':(B->bool)frag) d1`; `u:B`]
         datum_add_principal_left) THEN
  ASM_REWRITE_TAC[frag_add_sub] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_inv l (ring_mul l (f1:B) (ring_pow l (u:B) n)) IN ring_carrier l /\
    ~(ring_inv l (ring_mul l f1 (ring_pow l u n)) = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (f1':B) (ring_inv l (ring_mul l (f1:B) (ring_pow l (u:B) n)))
    IN ring_carrier l /\
    ~(ring_mul l f1' (ring_inv l (ring_mul l f1 (ring_pow l u n))) =
      ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ring_mul l (f1':B) (ring_inv l (ring_mul l (f1:B) (ring_pow l (u:B) n)))`)
  THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f1':B`;
                   `ring_inv l (ring_mul l (f1:B) (ring_pow l (u:B) n))`]
           CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_mul l (f1:B) (ring_pow l (u:B) n)`]
           CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(MATCH_MP (ASSUME
     `!w. curve_place (k,l) (h:A->B) w
          ==> curve_ord l w (f1':B) = &n * dest_frag (d1':(B->bool)frag) w`)
     (ASSUME `curve_place (k,l) (h:A->B) w`)) THEN
    MP_TAC(MATCH_MP (ASSUME
     `!w. curve_place (k,l) (h:A->B) w
          ==> curve_ord l w (ring_mul l (f1:B) (ring_pow l (u:B) n)) =
              &n * dest_frag (d1':(B->bool)frag) w`)
     (ASSUME `curve_place (k,l) (h:A->B) w`)) THEN
    INT_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `~(ring_mul l (f1':B)
         (ring_inv l (ring_mul l (f1:B) (ring_pow l (u:B) n))) = ring_0 l)`
    THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `f1' = ring_mul l ((h:A->B) c) (ring_mul l (f1:B) (ring_pow l (u:B) n))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC field_mul_inv_eq THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\ ~(h c = ring_0 l)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_divisor_eval (k,l) (h:A->B) f1' d2 =
    curve_divisor_eval (k,l) h (ring_mul l (f1:B) (ring_pow l (u:B) n)) d2`
  SUBST1_TAC THENL
   [SUBST1_TAC(ASSUME
     `f1' = ring_mul l ((h:A->B) c)
                      (ring_mul l (f1:B) (ring_pow l (u:B) n))`) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                   `d1':(B->bool)frag`; `d2:(B->bool)frag`;
                   `ring_mul l (f1:B) (ring_pow l (u:B) n)`; `f2:B`]
           CURVE_WEIL_DATUM_SUPPORT_PLACE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(h:A->B) c`;
                   `ring_mul l (f1:B) (ring_pow l (u:B) n)`;
                   `d2:(B->bool)frag`] CURVE_DIVISOR_EVAL_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `(h:A->B) c`] CURVE_PLACE_MEM_ORD) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `c:A`] CURVE_ORD_CONST) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[INT_LE_REFL];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A`;
                   `d2:(B->bool)frag`] CURVE_DIVISOR_EVAL_CONST_GEN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                   `d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`]
           datum_degree) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[GROUP_ZPOW_0; UNIT_GROUP] THEN
    MATCH_MP_TAC RING_MUL_LID THEN
    REWRITE_TAC[CURVE_DIVISOR_EVAL_IN_CARRIER];
    ASM_REWRITE_TAC[]]) in
  let datum_principal_sub_right = prove
 (`!k l (h:A->B) n d1 d2 f1 f2 d2' f2'.
        field_extension (k,l) h /\ ~(n = 0) /\
        curve_has_principal_divisors (k,l) h /\
        curve_weil_reciprocity (k,l) h /\
        (!u. u IN ring_carrier l /\ ~(u = ring_0 l) /\
             (!w. curve_place (k,l) h w ==> curve_ord l w u = &0)
             ==> ?c. c IN ring_carrier k /\ u = h c) /\
        curve_weil_datum (k,l) h n (d1,d2,f1,f2) /\
        curve_weil_datum (k,l) h n (d1,d2',f1,f2') /\
        frag_sub d2' d2 IN curve_principal_divisors (k,l) h
        ==> ring_div k (curve_divisor_eval (k,l) h f1 d2')
                       (curve_divisor_eval (k,l) h f2' d1) =
            ring_div k (curve_divisor_eval (k,l) h f1 d2)
                       (curve_divisor_eval (k,l) h f2 d1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d2:(B->bool)frag`; `d1:(B->bool)frag`; `f2:B`; `f1:B`;
                 `d2':(B->bool)frag`; `f2':B`]
         datum_principal_sub_left) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[CURVE_WEIL_DATUM_SYM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`]
         CURVE_WEIL_DATUM_SYMM_PAIRING) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d1:(B->bool)frag`; `d2':(B->bool)frag`; `f1:B`; `f2':B`]
         CURVE_WEIL_DATUM_SYMM_PAIRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`]
         CURVE_WEIL_DATUM_PAIRING_NONZERO) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d1:(B->bool)frag`; `d2':(B->bool)frag`; `f1:B`; `f2':B`]
         CURVE_WEIL_DATUM_PAIRING_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC field_inv_inj THEN EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[RING_DIV; CURVE_DIVISOR_EVAL_IN_CARRIER]) in
  prove
 (`!k l (h:A->B) n d1 d2 f1 f2 d1' d2' f1' f2'.
        field_extension (k,l) h /\ ~(n = 0) /\
        curve_has_principal_divisors (k,l) h /\
        curve_weil_reciprocity (k,l) h /\
        (!u. u IN ring_carrier l /\ ~(u = ring_0 l) /\
             (!w. curve_place (k,l) h w ==> curve_ord l w u = &0)
             ==> ?c. c IN ring_carrier k /\ u = h c) /\
        (!x s. x IN group_carrier(curve_pic0 (k,l) h) /\
               group_pow (curve_pic0 (k,l) h) x n =
               group_id(curve_pic0 (k,l) h) /\
               FINITE s
               ==> ?d. d IN group_carrier
                        (free_abelian_group {w | curve_place (k,l) h w}) /\
                       curve_divisor_degree (k,l) h d = &0 /\
                       right_coset
                        (free_abelian_group {w | curve_place (k,l) h w})
                        (curve_principal_divisors (k,l) h INTER
                         {z | curve_divisor_degree (k,l) h z = &0}) d = x /\
                       (!w. w IN frag_support d
                            ==> curve_place_degree (k,l) h w = 1) /\
                       (!w. w IN frag_support d ==> ~(w IN s))) /\
        curve_weil_datum (k,l) h n (d1,d2,f1,f2) /\
        curve_weil_datum (k,l) h n (d1',d2',f1',f2') /\
        frag_sub d1' d1 IN curve_principal_divisors (k,l) h /\
        frag_sub d2' d2 IN curve_principal_divisors (k,l) h
        ==> ring_div k (curve_divisor_eval (k,l) h f1' d2')
                       (curve_divisor_eval (k,l) h f2' d1') =
            ring_div k (curve_divisor_eval (k,l) h f1 d2)
                       (curve_divisor_eval (k,l) h f2 d1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`]
         CURVE_WEIL_DATUM_HALVES) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d1':(B->bool)frag`; `d2':(B->bool)frag`; `f1':B`; `f2':B`]
         CURVE_WEIL_DATUM_HALVES) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`]
         datum_class_torsion) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`right_coset (free_abelian_group
                   {w | curve_place (k:A ring,l:B ring) (h:A->B) w})
      (curve_principal_divisors (k,l) h INTER
       {z | curve_divisor_degree (k,l) h z = &0}) (d1:(B->bool)frag)`;
    `frag_support (d2:(B->bool)frag)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FINITE_FRAG_SUPPORT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`right_coset (free_abelian_group
                   {w | curve_place (k:A ring,l:B ring) (h:A->B) w})
      (curve_principal_divisors (k,l) h INTER
       {z | curve_divisor_degree (k,l) h z = &0}) (d2:(B->bool)frag)`;
    `frag_support (m1:(B->bool)frag) UNION
     frag_support (d1':(B->bool)frag)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_FRAG_SUPPORT; FINITE_UNION]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m2:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
   `right_coset (free_abelian_group
                   {w | curve_place (k:A ring,l:B ring) (h:A->B) w})
      (curve_principal_divisors (k,l) h INTER
       {z | curve_divisor_degree (k,l) h z = &0}) (d1:(B->bool)frag)`;
   `m1:(B->bool)frag`] CURVE_PIC0_TORSION_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a1:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
   `right_coset (free_abelian_group
                   {w | curve_place (k:A ring,l:B ring) (h:A->B) w})
      (curve_principal_divisors (k,l) h INTER
       {z | curve_divisor_degree (k,l) h z = &0}) (d2:(B->bool)frag)`;
   `m2:(B->bool)frag`] CURVE_PIC0_TORSION_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a2:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `curve_weil_datum (k,l) (h:A->B) n (m1,d2,a1,f2) /\
    curve_weil_datum (k,l) h n (m1,m2,a1,a2) /\
    curve_weil_datum (k,l) h n (d1',m2,f1',a2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC datum_intro THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[IN_UNION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_sub m1 d1 IN curve_principal_divisors (k,l) (h:A->B) /\
    frag_sub d1 m1 IN curve_principal_divisors (k,l) h /\
    frag_sub m2 d2 IN curve_principal_divisors (k,l) h /\
    frag_sub d2 m2 IN curve_principal_divisors (k,l) h`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC CURVE_PIC0_COSET_EQ_PRINCIPAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_sub d1' m1 IN curve_principal_divisors (k,l) (h:A->B) /\
    frag_sub d2' m2 IN curve_principal_divisors (k,l) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[principal_sub_trans]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`;
                 `m1:(B->bool)frag`; `a1:B`]
         datum_principal_sub_left) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `m1:(B->bool)frag`; `d2:(B->bool)frag`; `a1:B`; `f2:B`;
                 `m2:(B->bool)frag`; `a2:B`]
         datum_principal_sub_right) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `m1:(B->bool)frag`; `m2:(B->bool)frag`; `a1:B`; `a2:B`;
                 `d1':(B->bool)frag`; `f1':B`]
         datum_principal_sub_left) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d1':(B->bool)frag`; `m2:(B->bool)frag`; `f1':B`; `a2:B`;
                 `d2':(B->bool)frag`; `f2':B`]
         datum_principal_sub_right) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Divisorial Weil pairings                                                  *)
(* ------------------------------------------------------------------------- *)

(* e is the pairing; compatible (e at the classes of a Weil datum is its     *)
(* pairing value) and move.                                                  *)
let curve_divisorial_weil_pairing = new_definition
 `curve_divisorial_weil_pairing (k:A ring,l:B ring) (h:A->B) n
    (e:((B->bool)frag->bool)->((B->bool)frag->bool)->A) <=>
        (!d1 d2 f1 f2.
            curve_weil_datum (k,l) h n (d1,d2,f1,f2)
            ==> e (right_coset
                    (free_abelian_group {w | curve_place (k,l) h w})
                    (curve_principal_divisors (k,l) h INTER
                     {z | curve_divisor_degree (k,l) h z = &0}) d1)
                  (right_coset
                    (free_abelian_group {w | curve_place (k,l) h w})
                    (curve_principal_divisors (k,l) h INTER
                     {z | curve_divisor_degree (k,l) h z = &0}) d2) =
                ring_div k (curve_divisor_eval (k,l) h f1 d2)
                           (curve_divisor_eval (k,l) h f2 d1)) /\
        (!x s. x IN group_carrier(curve_pic0 (k,l) h) /\
               group_pow (curve_pic0 (k,l) h) x n =
               group_id(curve_pic0 (k,l) h) /\
               FINITE s
               ==> ?d. d IN group_carrier
                        (free_abelian_group {w | curve_place (k,l) h w}) /\
                       curve_divisor_degree (k,l) h d = &0 /\
                       right_coset
                        (free_abelian_group {w | curve_place (k,l) h w})
                        (curve_principal_divisors (k,l) h INTER
                         {z | curve_divisor_degree (k,l) h z = &0}) d = x /\
                       (!w. w IN frag_support d
                            ==> curve_place_degree (k,l) h w = 1) /\
                       (!w. w IN frag_support d ==> ~(w IN s)))`;;

(* ------------------------------------------------------------------------- *)
(* Bilinearity and antisymmetry of divisorial Weil pairings                  *)
(* ------------------------------------------------------------------------- *)

(* Products and inverses of n-torsion classes of Pic0 are n-torsion. *)
let CURVE_PIC0_TORSION_MUL_INV = prove
 (`!k l (h:A->B) n x y.
        field l /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        y IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h)
        ==> group_mul (curve_pic0 (k,l) h) x y
              IN group_carrier(curve_pic0 (k,l) h) /\
            group_pow (curve_pic0 (k,l) h)
              (group_mul (curve_pic0 (k,l) h) x y) n =
            group_id(curve_pic0 (k,l) h) /\
            group_inv (curve_pic0 (k,l) h) x
              IN group_carrier(curve_pic0 (k,l) h) /\
            group_pow (curve_pic0 (k,l) h)
              (group_inv (curve_pic0 (k,l) h) x) n =
            group_id(curve_pic0 (k,l) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`]
    CURVE_PIC0_TORSION_SUBGROUP) THEN
  ASM_REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

let CURVE_DIVISORIAL_WEIL_PAIRING_DATUM_PAIR = prove
 (`!k l (h:A->B) n e x x' y.
        field_extension (k,l) h /\ curve_divisorial_weil_pairing (k,l) h n e /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        x' IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x' n = group_id(curve_pic0 (k,l) h) /\
        y IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h)
        ==> ?d1 d1' d2 f1 f1' f2.
                curve_weil_datum (k,l) h n (d1,d2,f1,f2) /\
                curve_weil_datum (k,l) h n (d1',d2,f1',f2) /\
                curve_divisor_degree (k,l) h d1 = &0 /\
                curve_divisor_degree (k,l) h d1' = &0 /\
                curve_divisor_degree (k,l) h d2 = &0 /\
                right_coset (free_abelian_group {w | curve_place (k,l) h w})
                 (curve_principal_divisors (k,l) h INTER
                  {z | curve_divisor_degree (k,l) h z = &0}) d1 = x /\
                right_coset (free_abelian_group {w | curve_place (k,l) h w})
                 (curve_principal_divisors (k,l) h INTER
                  {z | curve_divisor_degree (k,l) h z = &0}) d1' = x' /\
                right_coset (free_abelian_group {w | curve_place (k,l) h w})
                 (curve_principal_divisors (k,l) h INTER
                  {z | curve_divisor_degree (k,l) h z = &0}) d2 = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
    [curve_divisorial_weil_pairing]) THEN
  DISCH_THEN(fun mv ->
    MP_TAC(SPECL [`y:(B->bool)frag->bool`; `{}:(B->bool)->bool`] mv) THEN
    ASM_REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_THEN `d2:(B->bool)frag` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL
      [`x:(B->bool)frag->bool`; `frag_support(d2:(B->bool)frag)`] mv) THEN
    MP_TAC(SPECL
      [`x':(B->bool)frag->bool`; `frag_support(d2:(B->bool)frag)`] mv)) THEN
  ASM_REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1':(B->bool)frag` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `y:(B->bool)frag->bool`; `d2:(B->bool)frag`]
    CURVE_PIC0_TORSION_ORD) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `x':(B->bool)frag->bool`; `d1':(B->bool)frag`]
    CURVE_PIC0_TORSION_ORD) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `x:(B->bool)frag->bool`; `d1:(B->bool)frag`]
    CURVE_PIC0_TORSION_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:B` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `f1':B` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `f2:B` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`d1:(B->bool)frag`; `d1':(B->bool)frag`; `d2:(B->bool)frag`;
    `f1:B`; `f1':B`; `f2:B`] THEN
  ASM_REWRITE_TAC[curve_weil_datum] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[frag_support; IN_ELIM_THM]) THEN
  REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let CURVE_DIVISORIAL_WEIL_PAIRING_NONZERO = prove
 (`!k l (h:A->B) n e x y.
        field_extension (k,l) h /\ curve_divisorial_weil_pairing (k,l) h n e /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        y IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h)
        ==> e x y IN ring_carrier k /\ ~(e x y = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `x:(B->bool)frag->bool`; `x:(B->bool)frag->bool`;
    `y:(B->bool)frag->bool`] CURVE_DIVISORIAL_WEIL_PAIRING_DATUM_PAIR) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`d1:(B->bool)frag`; `d1':(B->bool)frag`; `d2:(B->bool)frag`;
    `f1:B`; `f1':B`; `f2:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_weil_datum (k,l) (h:A->B) n (d2,d1,f2,f1)`
  ASSUME_TAC THENL [ASM_SMT_TAC[CURVE_WEIL_DATUM_SYM]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [curve_divisorial_weil_pairing]) THEN
  DISCH_THEN(fun cp ->
    MP_TAC(SPECL [`d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`]
      cp) THEN
    MP_TAC(SPECL [`d2:(B->bool)frag`; `d1:(B->bool)frag`; `f2:B`; `f1:B`]
      cp)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`]
    CURVE_WEIL_DATUM_DIVISOR_EVAL_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_divisor_eval (k,l) (h:A->B) f1 d2 IN ring_carrier k /\
    curve_divisor_eval (k,l) (h:A->B) f2 d1 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[curve_divisor_eval; RING_PRODUCT]; ALL_TAC] THEN
  ABBREV_TAC `a = curve_divisor_eval (k,l) (h:A->B) f1 d2` THEN
  ABBREV_TAC `b = curve_divisor_eval (k,l) (h:A->B) f2 d1` THEN
  MP_TAC(prove
   (`!r (u:A) v. field r /\ u IN ring_carrier r /\ v IN ring_carrier r /\
                 ~(u = ring_0 r) /\ ~(v = ring_0 r)
                 ==> ring_mul r (ring_div r u v) (ring_div r v u) = ring_1 r`,
    FIELD_TAC)) THEN
  DISCH_THEN(MP_TAC o SPECL [`k:A ring`; `a:A`; `b:A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `ring_mul k (ring_div k a b) (ring_div k (b:A) a) = ring_1 k` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_DIV] THEN
  ASM_SMT_TAC[FIELD_NONTRIVIAL]);;

let CURVE_DIVISORIAL_WEIL_PAIRING_MUL_LEFT =
  let pvs = [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`] in
  let datum_add = prove
 (`!k l (h:A->B) n d1 d1' d2 f1 f1' f2.
        field l /\
        curve_weil_datum (k,l) h n (d1,d2,f1,f2) /\
        curve_weil_datum (k,l) h n (d1',d2,f1',f2)
        ==> curve_weil_datum (k,l) h n
             (frag_add d1 d1',d2,ring_mul l f1 f1',f2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_weil_datum] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `frag_add (d1:(B->bool)frag) d1' =
      group_mul (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
       d1 d1'`
    SUBST1_TAC THENL [REWRITE_TAC[FREE_ABELIAN_GROUP]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_MUL];
    ASM_SIMP_TAC[FIELD_MUL_EQ_0];
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `f1:B`; `f1':B`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[DEST_FRAG_ADD; INT_ADD_LDISTRIB];
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN REWRITE_TAC[DEST_FRAG_ADD] THEN
    ASM_CASES_TAC `dest_frag (d2:(B->bool)frag) w = &0` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `dest_frag (d1:(B->bool)frag) w = &0 /\
      dest_frag (d1':(B->bool)frag) w = &0`
    (fun th -> REWRITE_TAC[th; INT_ADD_LID]) THEN ASM_SMT_TAC[];
    MP_TAC(ISPECL [`d1:(B->bool)frag`; `d1':(B->bool)frag`]
      FRAG_SUPPORT_ADD) THEN
    REWRITE_TAC[SUBSET; IN_UNION] THEN ASM_SMT_TAC[]]) in
  prove
 (`!k l (h:A->B) n e x x' y.
        field_extension (k,l) h /\ curve_divisorial_weil_pairing (k,l) h n e /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        x' IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x' n = group_id(curve_pic0 (k,l) h) /\
        y IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h)
        ==> e (group_mul (curve_pic0 (k,l) h) x x') y =
            ring_mul k (e x y) (e x' y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL (pvs @ [`x:(B->bool)frag->bool`;
    `x':(B->bool)frag->bool`; `y:(B->bool)frag->bool`])
      CURVE_DIVISORIAL_WEIL_PAIRING_DATUM_PAIR) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`d1:(B->bool)frag`; `d1':(B->bool)frag`; `d2:(B->bool)frag`;
    `f1:B`; `f1':B`; `f2:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(d1:(B->bool)frag) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    (d1':(B->bool)frag) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`curve_weil_datum (k,l) (h:A->B) n (d1,d2,f1,f2)`;
      `curve_weil_datum (k,l) (h:A->B) n (d1',d2,f1',f2)`] THEN
    SIMP_TAC[curve_weil_datum]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_weil_datum (k,l) (h:A->B) n
     (frag_add d1 d1',d2,ring_mul l f1 f1',f2)` ASSUME_TAC THENL
   [MATCH_MP_TAC datum_add THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (curve_pic0 (k,l) (h:A->B)) x x' =
    right_coset (free_abelian_group {w | curve_place (k,l) h w})
     (curve_principal_divisors (k,l) h INTER
      {z | curve_divisor_degree (k,l) h z = &0}) (frag_add d1 d1')`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["x"; "x'"] THEN
    MATCH_MP_TAC CURVE_PIC0_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [curve_divisorial_weil_pairing]) THEN
  DISCH_THEN(fun cp ->
    MP_TAC(SPECL [`d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`]
      cp) THEN
    MP_TAC(SPECL [`d1':(B->bool)frag`; `d2:(B->bool)frag`; `f1':B`; `f2:B`]
      cp) THEN
    MP_TAC(SPECL [`frag_add (d1:(B->bool)frag) d1'`; `d2:(B->bool)frag`;
                  `ring_mul (l:B ring) f1 f1'`; `f2:B`] cp)) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `d1:(B->bool)frag`; `d1':(B->bool)frag`; `d2:(B->bool)frag`;
    `f1:B`; `f1':B`; `f2:B`] CURVE_WEIL_DATUM_ADD_LEFT_PAIRING) THEN
  ASM_REWRITE_TAC[]);;

let CURVE_DIVISORIAL_WEIL_PAIRING_SWAP = prove
 (`!k l (h:A->B) n e x y.
        field_extension (k,l) h /\ curve_divisorial_weil_pairing (k,l) h n e /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        y IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h)
        ==> ring_mul k (e x y) (e y x) = ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `x:(B->bool)frag->bool`; `x:(B->bool)frag->bool`;
    `y:(B->bool)frag->bool`] CURVE_DIVISORIAL_WEIL_PAIRING_DATUM_PAIR) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`d1:(B->bool)frag`; `d1':(B->bool)frag`; `d2:(B->bool)frag`;
    `f1:B`; `f1':B`; `f2:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_weil_datum (k,l) (h:A->B) n (d2,d1,f2,f1)`
  ASSUME_TAC THENL [ASM_SMT_TAC[CURVE_WEIL_DATUM_SYM]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [curve_divisorial_weil_pairing]) THEN
  DISCH_THEN(fun cp ->
    MP_TAC(SPECL [`d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`]
      cp) THEN
    MP_TAC(SPECL [`d2:(B->bool)frag`; `d1:(B->bool)frag`; `f2:B`; `f1:B`]
      cp)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`]
    CURVE_WEIL_DATUM_DIVISOR_EVAL_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_divisor_eval (k,l) (h:A->B) f1 d2 IN ring_carrier k /\
    curve_divisor_eval (k,l) (h:A->B) f2 d1 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[curve_divisor_eval; RING_PRODUCT]; ALL_TAC] THEN
  ABBREV_TAC `a = curve_divisor_eval (k,l) (h:A->B) f1 d2` THEN
  ABBREV_TAC `b = curve_divisor_eval (k,l) (h:A->B) f2 d1` THEN
  MP_TAC(prove
   (`!r (u:A) v. field r /\ u IN ring_carrier r /\ v IN ring_carrier r /\
                 ~(u = ring_0 r) /\ ~(v = ring_0 r)
                 ==> ring_mul r (ring_div r u v) (ring_div r v u) = ring_1 r`,
    FIELD_TAC)) THEN
  DISCH_THEN(MP_TAC o SPECL [`k:A ring`; `a:A`; `b:A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let CURVE_DIVISORIAL_WEIL_PAIRING_ID_LEFT =
  let pvs = [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`] in
  let nzsw tms =
    MATCH_MP (TAUT `(p ==> q /\ r) /\ (p ==> s) ==> p ==> q /\ r /\ s`)
    (CONJ (ISPECL (pvs @ tms) CURVE_DIVISORIAL_WEIL_PAIRING_NONZERO)
          (ISPECL (pvs @ tms) CURVE_DIVISORIAL_WEIL_PAIRING_SWAP)) in
  let field_idem = prove
 (`!r (a:A). field r /\ a IN ring_carrier r /\ ~(a = ring_0 r) /\
             a = ring_mul r a a ==> a = ring_1 r`,
  FIELD_TAC) in
  prove
 (`!k l (h:A->B) n e y.
        field_extension (k,l) h /\ curve_divisorial_weil_pairing (k,l) h n e /\
        y IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h)
        ==> e (group_id(curve_pic0 (k,l) h)) y = ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(nzsw [`group_id(curve_pic0 (k,l) (h:A->B))`;
    `y:(B->bool)frag->bool`]) THEN
  MP_TAC(ISPECL (pvs @ [`group_id(curve_pic0 (k,l) (h:A->B))`;
    `group_id(curve_pic0 (k,l) (h:A->B))`; `y:(B->bool)frag->bool`])
    CURVE_DIVISORIAL_WEIL_PAIRING_MUL_LEFT) THEN
  ASM_REWRITE_TAC[GROUP_ID; GROUP_POW_ID] THEN
  SUBGOAL_THEN
   `group_mul (curve_pic0 (k,l) (h:A->B)) (group_id(curve_pic0 (k,l) h))
     (group_id(curve_pic0 (k,l) h)) = group_id(curve_pic0 (k,l) h)`
  (fun th -> REWRITE_TAC[th]) THENL
   [SIMP_TAC[GROUP_MUL_LID; GROUP_ID]; ALL_TAC] THEN
  DISCH_TAC THEN STRIP_TAC THEN MATCH_MP_TAC field_idem THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let CURVE_DIVISORIAL_WEIL_PAIRING_ID_RIGHT =
  let pvs = [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`] in
  let nzsw tms =
    MATCH_MP (TAUT `(p ==> q /\ r) /\ (p ==> s) ==> p ==> q /\ r /\ s`)
    (CONJ (ISPECL (pvs @ tms) CURVE_DIVISORIAL_WEIL_PAIRING_NONZERO)
          (ISPECL (pvs @ tms) CURVE_DIVISORIAL_WEIL_PAIRING_SWAP)) in
  prove
 (`!k l (h:A->B) n e x.
        field_extension (k,l) h /\ curve_divisorial_weil_pairing (k,l) h n e /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h)
        ==> e x (group_id(curve_pic0 (k,l) h)) = ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(nzsw [`x:(B->bool)frag->bool`;
    `group_id(curve_pic0 (k,l) (h:A->B))`]) THEN
  MP_TAC(ISPECL (pvs @ [`x:(B->bool)frag->bool`])
    CURVE_DIVISORIAL_WEIL_PAIRING_ID_LEFT) THEN
  ASM_REWRITE_TAC[GROUP_ID; GROUP_POW_ID] THEN
  DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
  THEN ASM_SIMP_TAC[RING_MUL_RID]);;

let CURVE_DIVISORIAL_WEIL_PAIRING_SWAP_INV =
  let pvs = [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`] in
  let nzsw tms =
    MATCH_MP (TAUT `(p ==> q /\ r) /\ (p ==> s) ==> p ==> q /\ r /\ s`)
    (CONJ (ISPECL (pvs @ tms) CURVE_DIVISORIAL_WEIL_PAIRING_NONZERO)
          (ISPECL (pvs @ tms) CURVE_DIVISORIAL_WEIL_PAIRING_SWAP)) in
  let field_inv_unique = prove
 (`!r (a:A) b. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
               ~(a = ring_0 r) /\ ring_mul r a b = ring_1 r
               ==> b = ring_inv r a`,
  FIELD_TAC) in
  prove
 (`!k l (h:A->B) n e x y.
        field_extension (k,l) h /\ curve_divisorial_weil_pairing (k,l) h n e /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        y IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h)
        ==> e y x = ring_inv k (e x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(nzsw [`y:(B->bool)frag->bool`;
    `x:(B->bool)frag->bool`]) THEN
  MP_TAC(nzsw [`x:(B->bool)frag->bool`;
    `y:(B->bool)frag->bool`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC field_inv_unique THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let CURVE_DIVISORIAL_WEIL_PAIRING_MUL_RIGHT =
  let pvs = [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`] in
  let nzsw tms =
    MATCH_MP (TAUT `(p ==> q /\ r) /\ (p ==> s) ==> p ==> q /\ r /\ s`)
    (CONJ (ISPECL (pvs @ tms) CURVE_DIVISORIAL_WEIL_PAIRING_NONZERO)
          (ISPECL (pvs @ tms) CURVE_DIVISORIAL_WEIL_PAIRING_SWAP)) in
  let field_inv_mul_inv = prove
 (`!r (a:A) b. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
               ~(a = ring_0 r) /\ ~(b = ring_0 r)
               ==> ring_inv r (ring_mul r (ring_inv r a) (ring_inv r b)) =
                   ring_mul r a b`,
  FIELD_TAC) in
  prove
 (`!k l (h:A->B) n e x y y'.
        field_extension (k,l) h /\ curve_divisorial_weil_pairing (k,l) h n e /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        y IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h) /\
        y' IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y' n = group_id(curve_pic0 (k,l) h)
        ==> e x (group_mul (curve_pic0 (k,l) h) y y') =
            ring_mul k (e x y) (e x y')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `y:(B->bool)frag->bool`; `y':(B->bool)frag->bool`]
    CURVE_PIC0_TORSION_MUL_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL (pvs @
    [`group_mul (curve_pic0 (k,l) (h:A->B)) y y'`;
     `x:(B->bool)frag->bool`]) CURVE_DIVISORIAL_WEIL_PAIRING_SWAP_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL (pvs @ [`y:(B->bool)frag->bool`;
    `y':(B->bool)frag->bool`; `x:(B->bool)frag->bool`])
      CURVE_DIVISORIAL_WEIL_PAIRING_MUL_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL (pvs @ [`x:(B->bool)frag->bool`;
    `y:(B->bool)frag->bool`]) CURVE_DIVISORIAL_WEIL_PAIRING_SWAP_INV) THEN
  MP_TAC(ISPECL (pvs @ [`x:(B->bool)frag->bool`;
    `y':(B->bool)frag->bool`]) CURVE_DIVISORIAL_WEIL_PAIRING_SWAP_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(nzsw [`x:(B->bool)frag->bool`;
    `y:(B->bool)frag->bool`]) THEN
  MP_TAC(nzsw [`x:(B->bool)frag->bool`;
    `y':(B->bool)frag->bool`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC field_inv_mul_inv THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Semilinearity under compatible automorphisms                              *)
(* ------------------------------------------------------------------------- *)

(* Each place is the image of a place under a compatible automorphism. *)
let CURVE_PLACE_IMAGE_SURJ = prove
 (`!k l (h:A->B) s t w.
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        curve_place (k,l) h w
        ==> ?w0. curve_place (k,l) h w0 /\ w = IMAGE s w0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?s':B->B. ring_isomorphisms (l,l) (s,s')`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_automorphism l (s:B->B)` THEN
    REWRITE_TAC[ring_automorphism; ring_isomorphism] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (s':B->B) w` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_IMAGE_INVERSE THEN
    MAP_EVERY EXISTS_TAC [`s:B->B`; `t:A->A`] THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `s':B->B`; `w:B->bool`]
      RING_ISOMORPHISMS_IMAGE_INVERSE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* Evaluation on the image of a divisor under compatible automorphisms. *)
let CURVE_DIVISOR_EVAL_IMAGE = prove
 (`!k l (h:A->B) s t d x.
        field_extension (k,l) h /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. w IN frag_support d ==> curve_place_degree (k,l) h w = 1) /\
        x IN ring_carrier l /\
        (!w. w IN frag_support d ==> ~(curve_eval (k,l) h w x = ring_0 k))
        ==> curve_divisor_eval (k,l) h (s x)
             (frag_extend (frag_of o IMAGE s) d) =
            t(curve_divisor_eval (k,l) h x d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `?s':B->B. ring_isomorphisms (l,l) (s,s')`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_automorphism l (s:B->B)` THEN
    REWRITE_TAC[ring_automorphism; ring_isomorphism] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k,k) (t:A->A)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_automorphism k (t:A->A)` THEN
    REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN frag_support (d:(B->bool)frag)
        ==> curve_place (k,l) (h:A->B) w`
  (LABEL_TAC "sp") THENL
   [UNDISCH_TAC `(d:(B->bool)frag) IN
      group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})` THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN frag_support (d:(B->bool)frag) ==> w SUBSET ring_carrier l`
  (LABEL_TAC "ss") THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    USE_THEN "sp" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP CURVE_PLACE_IMP) THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `ring_product k (IMAGE (IMAGE (s:B->B)) (frag_support (d:(B->bool)frag)))
     (\w. group_zpow (unit_group k) (curve_eval (k,l) (h:A->B) w (s x))
                     (dest_frag (frag_extend (frag_of o IMAGE s) d) w))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_EVAL_SUPERSET THEN
    REWRITE_TAC[FRAG_SUPPORT_EXTEND_OF_SUBSET];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`w1:B->bool`; `w2:B->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `s:B->B`; `s':B->B`; `w1:B->bool`;
                   `w2:B->bool`] RING_ISOMORPHISMS_IMAGE_INJ) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[curve_divisor_eval] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP RING_HOMOMORPHISM_PRODUCT
      (ASSUME `ring_homomorphism (k,k) (t:A->A)`)) o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN BETA_TAC THEN
    SIMP_TAC[UNIT_GROUP_ZPOW_IN_CARRIER; CURVE_EVAL_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN BETA_TAC THEN
  USE_THEN "sp" (MP_TAC o SPEC `w:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `curve_eval (k,l) (h:A->B) w x IN group_carrier(unit_group k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_IN_UNIT_GROUP THEN
    ASM_SIMP_TAC[CURVE_EVAL_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`;
                 `w:B->bool`; `x:B`] CURVE_EVAL_IMAGE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`;
                 `d:(B->bool)frag`; `w:B->bool`] CURVE_DIVISOR_IMAGE_APPLY) THEN
  MP_TAC(ISPECL [`unit_group(k:A ring)`; `unit_group(k:A ring)`; `t:A->A`]
         GROUP_HOMOMORPHISM_ZPOW) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP]);;

(* The image of a Weil datum under compatible automorphisms. *)
let CURVE_WEIL_DATUM_IMAGE = prove
 (`!k l (h:A->B) n s t d1 d2 f1 f2.
        field_extension (k,l) h /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        curve_weil_datum (k,l) h n (d1,d2,f1,f2)
        ==> curve_weil_datum (k,l) h n
             (frag_extend (frag_of o IMAGE s) d1,
              frag_extend (frag_of o IMAGE s) d2,s f1,s f2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_weil_datum] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> ?w0. curve_place (k,l) h w0 /\ w = IMAGE (s:B->B) w0`
  (LABEL_TAC "su") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_IMAGE_SURJ THEN
    EXISTS_TAC `t:A->A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN frag_support (d1:(B->bool)frag) \/
        w IN frag_support (d2:(B->bool)frag)
        ==> curve_place (k,l) (h:A->B) w`
  (LABEL_TAC "sp") THENL
   [UNDISCH_TAC `(d1:(B->bool)frag) IN
      group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})` THEN
    UNDISCH_TAC `(d2:(B->bool)frag) IN
      group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})` THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> curve_ord l w ((s:B->B) f1) =
            &(n:num) * dest_frag (frag_extend (frag_of o IMAGE s) d1) w /\
            curve_ord l w (s f2) =
            &n * dest_frag (frag_extend (frag_of o IMAGE s) d2) w /\
            (dest_frag (frag_extend (frag_of o IMAGE s) d1) w = &0 \/
             dest_frag (frag_extend (frag_of o IMAGE s) d2) w = &0)`
  (LABEL_TAC "ow") THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    USE_THEN "su" (MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w0:B->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`;
                   `w0:B->bool`; `f1:B`] CURVE_ORD_IMAGE) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`;
                   `w0:B->bool`; `f2:B`] CURVE_ORD_IMAGE) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`;
                   `d1:(B->bool)frag`; `w0:B->bool`]
                  CURVE_DIVISOR_IMAGE_APPLY) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`;
                   `d2:(B->bool)frag`; `w0:B->bool`]
                  CURVE_DIVISOR_IMAGE_APPLY) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN frag_support (frag_extend (frag_of o IMAGE (s:B->B))
                            (d1:(B->bool)frag)) \/
        w IN frag_support (frag_extend (frag_of o IMAGE s)
                            (d2:(B->bool)frag))
        ==> curve_place_degree (k,l) (h:A->B) w = 1`
  (LABEL_TAC "dg") THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?w0. (w0 IN frag_support (d1:(B->bool)frag) \/
            w0 IN frag_support (d2:(B->bool)frag)) /\
           w = IMAGE (s:B->B) w0`
    (X_CHOOSE_THEN `w0:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
    THENL
     [POP_ASSUM MP_TAC THEN
      MP_TAC(ISPECL [`IMAGE (s:B->B)`; `d1:(B->bool)frag`]
             FRAG_SUPPORT_EXTEND_OF_SUBSET) THEN
      MP_TAC(ISPECL [`IMAGE (s:B->B)`; `d2:(B->bool)frag`]
             FRAG_SUPPORT_EXTEND_OF_SUBSET) THEN
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`;
                   `w0:B->bool`] CURVE_PLACE_DEGREE_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "sp" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_extend (frag_of o IMAGE (s:B->B)) d1 IN
      group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    frag_extend (frag_of o IMAGE (s:B->B)) d2 IN
      group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CURVE_DIVISOR_IMAGE THEN
    EXISTS_TAC `t:A->A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_AUTOMORPHISM_NONZERO]);;

(* Weil data with given n-torsion classes, by the move field. *)
let CURVE_WEIL_DATUM_EXISTS = prove
 (`!k l (h:A->B) n e x y.
        field_extension (k,l) h /\
        curve_divisorial_weil_pairing (k,l) h n e /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        y IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h)
        ==> ?d1 d2 f1 f2.
              curve_weil_datum (k,l) h n (d1,d2,f1,f2) /\
              curve_divisor_degree (k,l) h d1 = &0 /\
              curve_divisor_degree (k,l) h d2 = &0 /\
              right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {z | curve_divisor_degree (k,l) h z = &0}) d1 = x /\
              right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {z | curve_divisor_degree (k,l) h z = &0}) d2 = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_divisorial_weil_pairing] THEN
  DISCH_THEN(fun th -> EVERY (map2 (fun s c -> LABEL_TAC s c)
    ["fe"; "c1"; "m1"; "xc"; "xt"; "yc"; "yt"] (CONJUNCTS th))) THEN
  USE_THEN "fe" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  USE_THEN "m1" (MP_TAC o SPECL
   [`y:(B->bool)frag->bool`; `{}:(B->bool)->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FINITE_EMPTY]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:(B->bool)frag` (fun th ->
    EVERY (map2 (fun s c -> LABEL_TAC s c)
      ["d2c"; "d2g"; "d2y"; "d2r"; "d2a"] (CONJUNCTS th)))) THEN
  USE_THEN "m1" (MP_TAC o SPECL
   [`x:(B->bool)frag->bool`; `frag_support(d2:(B->bool)frag)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FINITE_FRAG_SUPPORT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:(B->bool)frag` (fun th ->
    EVERY (map2 (fun s c -> LABEL_TAC s c)
      ["d1c"; "d1g"; "d1x"; "d1r"; "d1a"] (CONJUNCTS th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d1:(B->bool)frag`;
                 `n:num`] CURVE_PIC0_POW_EQ_ID_ORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d2:(B->bool)frag`;
                 `n:num`] CURVE_PIC0_POW_EQ_ID_ORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f2:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> dest_frag (d1:(B->bool)frag) w = &0 \/
            dest_frag (d2:(B->bool)frag) w = &0`
  ASSUME_TAC THENL
   [USE_THEN "d1a" MP_TAC THEN REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN frag_support (d1:(B->bool)frag) \/
        w IN frag_support (d2:(B->bool)frag)
        ==> curve_place_degree (k,l) (h:A->B) w = 1`
  ASSUME_TAC THENL
   [USE_THEN "d1r" (fun t1 -> USE_THEN "d2r" (fun t2 -> MESON_TAC[t1; t2]));
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`d1:(B->bool)frag`; `d2:(B->bool)frag`;
                        `f1:B`; `f2:B`] THEN
  ASM_REWRITE_TAC[curve_weil_datum]);;

let CURVE_DIVISORIAL_WEIL_PAIRING_SEMILINEAR = prove
 (`!k l (h:A->B) n e s t x y.
        field_extension (k,l) h /\ ~(n = 0) /\
        curve_has_principal_divisors (k,l) h /\
        curve_divisorial_weil_pairing (k,l) h n e /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        y IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h)
        ==> e (IMAGE (frag_extend (frag_of o IMAGE s)) x)
              (IMAGE (frag_extend (frag_of o IMAGE s)) y) =
            t (e x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `x:(B->bool)frag->bool`; `y:(B->bool)frag->bool`]
    CURVE_WEIL_DATUM_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:(B->bool)frag` (X_CHOOSE_THEN
    `d2:(B->bool)frag` (X_CHOOSE_THEN `f1:B` (X_CHOOSE_THEN `f2:B`
    STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_weil_datum]) THEN
  SUBGOAL_THEN
   `curve_weil_datum (k,l) (h:A->B) n
     (frag_extend (frag_of o IMAGE (s:B->B)) d1,
      frag_extend (frag_of o IMAGE s) d2,s f1,s f2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_WEIL_DATUM_IMAGE THEN EXISTS_TAC `t:A->A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_weil_datum (k,l) (h:A->B) n (d2,d1,f2,f1)`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[CURVE_WEIL_DATUM_SYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
     (curve_principal_divisors (k,l) h INTER
      {z | curve_divisor_degree (k,l) h z = &0})
     (frag_extend (frag_of o IMAGE (s:B->B)) d1) =
    IMAGE (frag_extend (frag_of o IMAGE s)) x /\
    right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
     (curve_principal_divisors (k,l) h INTER
      {z | curve_divisor_degree (k,l) h z = &0})
     (frag_extend (frag_of o IMAGE (s:B->B)) d2) =
    IMAGE (frag_extend (frag_of o IMAGE s)) y`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`;
                   `d1:(B->bool)frag`] CURVE_PIC0_IMAGE_COSET) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`;
                   `d2:(B->bool)frag`] CURVE_PIC0_IMAGE_COSET) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun t2 -> DISCH_THEN(fun t1 ->
      CONJ_TAC THENL [ACCEPT_TAC(SYM t1); ACCEPT_TAC(SYM t2)]));
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`] o
   CONJUNCT1 o GEN_REWRITE_RULE I [curve_divisorial_weil_pairing]) THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`frag_extend (frag_of o IMAGE (s:B->B)) d1`;
    `frag_extend (frag_of o IMAGE (s:B->B)) d2`; `(s:B->B) f1`;
    `(s:B->B) f2`] o
   CONJUNCT1 o GEN_REWRITE_RULE I [curve_divisorial_weil_pairing]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`]
         CURVE_WEIL_DATUM_SUPPORT_PLACE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `d2:(B->bool)frag`; `d1:(B->bool)frag`; `f2:B`; `f1:B`]
         CURVE_WEIL_DATUM_SUPPORT_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`;
                 `d2:(B->bool)frag`; `f1:B`] CURVE_DIVISOR_EVAL_IMAGE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`;
                 `d1:(B->bool)frag`; `f2:B`] CURVE_DIVISOR_EVAL_IMAGE) THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `t:A->A`] FIELD_HOMOMORPHISM_DIV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_automorphism k (t:A->A)` THEN
    REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
    MESON_TAC[];
    DISCH_THEN(fun th -> SIMP_TAC[CURVE_DIVISOR_EVAL_IN_CARRIER; th])]);;

(* ------------------------------------------------------------------------- *)
(* Change of level                                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISORIAL_WEIL_PAIRING_MUL_LEVEL = prove
 (`!k l (h:A->B) m n e e' x y.
        field_extension (k,l) h /\ ~(m = 0) /\ ~(n = 0) /\
        curve_has_principal_divisors (k,l) h /\
        curve_divisorial_weil_pairing (k,l) h (m * n) e /\
        curve_divisorial_weil_pairing (k,l) h m e' /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x (m * n) =
        group_id(curve_pic0 (k,l) h) /\
        y IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y m = group_id(curve_pic0 (k,l) h)
        ==> e x y = e' (group_pow (curve_pic0 (k,l) h) x n) y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_divisorial_weil_pairing] THEN
  DISCH_THEN(fun th -> EVERY (map2 (fun s c -> LABEL_TAC s c)
    ["fe"; "m0"; "n0"; "pd"; "c1"; "m1"; "c2"; "m2";
     "xc"; "xt"; "yc"; "yt"] (CONJUNCTS th))) THEN
  USE_THEN "fe" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  USE_THEN "m2" (MP_TAC o SPECL
   [`y:(B->bool)frag->bool`; `{}:(B->bool)->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FINITE_EMPTY]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:(B->bool)frag` (fun th ->
    EVERY (map2 (fun s c -> LABEL_TAC s c)
      ["d2c"; "d2g"; "d2y"; "d2r"; "d2a"] (CONJUNCTS th)))) THEN
  USE_THEN "m1" (MP_TAC o SPECL
   [`x:(B->bool)frag->bool`; `frag_support(d2:(B->bool)frag)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FINITE_FRAG_SUPPORT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:(B->bool)frag` (fun th ->
    EVERY (map2 (fun s c -> LABEL_TAC s c)
      ["d1c"; "d1g"; "d1x"; "d1r"; "d1a"] (CONJUNCTS th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d1:(B->bool)frag`;
                 `(m:num) * n`] CURVE_PIC0_POW_EQ_ID_ORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d2:(B->bool)frag`;
                 `m:num`] CURVE_PIC0_POW_EQ_ID_ORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u2:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!w. w IN frag_support (d1:(B->bool)frag)
        ==> dest_frag (d2:(B->bool)frag) w = &0`
  (LABEL_TAC "d2z") THENL
   [USE_THEN "d1a" MP_TAC THEN REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> dest_frag (d1:(B->bool)frag) w = &0 \/
            dest_frag (d2:(B->bool)frag) w = &0`
  (LABEL_TAC "f2d") THENL
   [USE_THEN "d2z" MP_TAC THEN REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN frag_support (d1:(B->bool)frag) \/
        w IN frag_support (d2:(B->bool)frag)
        ==> curve_place_degree (k,l) (h:A->B) w = 1`
  (LABEL_TAC "f3") THENL
   [USE_THEN "d1r" (fun t1 -> USE_THEN "d2r" (fun t2 -> MESON_TAC[t1; t2]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> curve_ord l w (ring_pow l (u2:B) n) =
            &((m:num) * n) * dest_frag (d2:(B->bool)frag) w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `u2:B`;
                   `n:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_weil_datum (k,l) (h:A->B) ((m:num) * n)
     (d1,d2,f1,ring_pow l (u2:B) n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[curve_weil_datum] THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_cmul (&(n:num):int) (d1:(B->bool)frag) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FREE_ABELIAN_GROUP_CMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> curve_ord l w (f1:B) =
            &(m:num) * dest_frag (frag_cmul (&(n:num):int)
                                  (d1:(B->bool)frag)) w`
  ASSUME_TAC THENL
   [REWRITE_TAC[DEST_FRAG_CMUL] THEN X_GEN_TAC `w:B->bool` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> dest_frag (frag_cmul (&(n:num):int) (d1:(B->bool)frag)) w = &0 \/
            dest_frag (d2:(B->bool)frag) w = &0`
  ASSUME_TAC THENL
   [REWRITE_TAC[DEST_FRAG_CMUL; INT_ENTIRE] THEN
    USE_THEN "f2d" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN frag_support (frag_cmul (&(n:num):int) (d1:(B->bool)frag)) \/
        w IN frag_support (d2:(B->bool)frag)
        ==> curve_place_degree (k,l) (h:A->B) w = 1`
  ASSUME_TAC THENL
   [USE_THEN "f3" (fun th -> MESON_TAC[th; FRAG_SUPPORT_CMUL; SUBSET]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_weil_datum (k,l) (h:A->B) m
     (frag_cmul (&(n:num):int) d1,d2,f1,u2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[curve_weil_datum] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
     (curve_principal_divisors (k,l) h INTER
      {z | curve_divisor_degree (k,l) h z = &0})
     (frag_cmul (&(n:num):int) d1) =
    group_pow (curve_pic0 (k,l) h) x n`
  (LABEL_TAC "cx") THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d1:(B->bool)frag`;
                   `&(n:num):int`] CURVE_PIC0_ZPOW) THEN
    ASM_REWRITE_TAC[GROUP_ZPOW_POW] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  USE_THEN "c1" (MP_TAC o SPECL
   [`d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`;
    `ring_pow l (u2:B) n`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "d1x" (fun t1 -> USE_THEN "d2y" (fun t2 ->
    REWRITE_TAC[t1; t2])) THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "c2" (MP_TAC o SPECL
   [`frag_cmul (&(n:num):int) (d1:(B->bool)frag)`; `d2:(B->bool)frag`;
    `f1:B`; `u2:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "cx" (fun t1 -> USE_THEN "d2y" (fun t2 ->
    REWRITE_TAC[t1; t2])) THEN
  DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN
   `ring_pow l (u2:B) n = group_zpow (unit_group l) u2 (&n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GROUP_ZPOW_POW; UNIT_GROUP_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u2:B`;
                 `d1:(B->bool)frag`; `&(n:num):int`]
    CURVE_DIVISOR_EVAL_ZPOW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) w` ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_DIVISOR_SUPPORT_PLACE THEN
      EXISTS_TAC `d1:(B->bool)frag` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[INT_MUL_RZERO]];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[CURVE_DIVISOR_EVAL_CMUL]);;

(* ------------------------------------------------------------------------- *)
(* Existence of divisorial Weil pairings                                     *)
(* ------------------------------------------------------------------------- *)

(* From Weil reciprocity, principal divisors, the units of l without         *)
(* zeros or poles being constants, and the move property.                    *)
let CURVE_DIVISORIAL_WEIL_PAIRING_EXISTS_GEN = prove
 (`!k l (h:A->B) n.
        field_extension (k,l) h /\ ~(n = 0) /\
        curve_has_principal_divisors (k,l) h /\
        curve_weil_reciprocity (k,l) h /\
        (!u. u IN ring_carrier l /\ ~(u = ring_0 l) /\
             (!w. curve_place (k,l) h w ==> curve_ord l w u = &0)
             ==> ?c. c IN ring_carrier k /\ u = h c) /\
        (!x s. x IN group_carrier(curve_pic0 (k,l) h) /\
               group_pow (curve_pic0 (k,l) h) x n =
               group_id(curve_pic0 (k,l) h) /\
               FINITE s
               ==> ?d. d IN group_carrier
                        (free_abelian_group {w | curve_place (k,l) h w}) /\
                       curve_divisor_degree (k,l) h d = &0 /\
                       right_coset
                        (free_abelian_group {w | curve_place (k,l) h w})
                        (curve_principal_divisors (k,l) h INTER
                         {z | curve_divisor_degree (k,l) h z = &0}) d = x /\
                       (!w. w IN frag_support d
                            ==> curve_place_degree (k,l) h w = 1) /\
                       (!w. w IN frag_support d ==> ~(w IN s)))
        ==> ?e. curve_divisorial_weil_pairing (k,l) h n e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC
   `\x y. @c:A. ?d1' d2' f1' f2'.
       curve_weil_datum (k,l) (h:A->B) n (d1',d2',f1',f2') /\
       right_coset (free_abelian_group {w | curve_place (k,l) h w})
        (curve_principal_divisors (k,l) h INTER
         {z | curve_divisor_degree (k,l) h z = &0}) d1' = x /\
       right_coset (free_abelian_group {w | curve_place (k,l) h w})
        (curve_principal_divisors (k,l) h INTER
         {z | curve_divisor_degree (k,l) h z = &0}) d2' = y /\
       c = ring_div k (curve_divisor_eval (k,l) h f1' d2')
                      (curve_divisor_eval (k,l) h f2' d1')` THEN
  REWRITE_TAC[curve_divisorial_weil_pairing] THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`] THEN
  DISCH_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `c:A` THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `d1':(B->bool)frag`
     (X_CHOOSE_THEN `d2':(B->bool)frag`
     (X_CHOOSE_THEN `f1':B` (X_CHOOSE_THEN `f2':B` STRIP_ASSUME_TAC)))) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_WEIL_DATUM_PAIRING_PRINCIPAL_SUB THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP CURVE_WEIL_DATUM_HALVES)) THEN
    CONJ_TAC THEN MATCH_MP_TAC CURVE_PIC0_COSET_EQ_PRINCIPAL THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`d1:(B->bool)frag`; `d2:(B->bool)frag`; `f1:B`; `f2:B`] THEN
    ASM_REWRITE_TAC[]]);;

let CURVE_DIVISORIAL_WEIL_PAIRING_EXISTS = prove
 (`!k l (h:A->B) n.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_over (k,l) h /\ ~(n = 0)
        ==> ?e. curve_divisorial_weil_pairing (k,l) h n e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w ==> curve_place_degree (k,l) h w = 1`
  (LABEL_TAC "deg1") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l:B ring`; `h:A->B`; `I:B->B`;
                   `z:B`; `w:B->bool`]
      CURVE_PLACE_DEGREE_ONE_FINITE_ALGCLOSED) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    REWRITE_TAC[RING_ISOMORPHISM_I] THEN ASM_MESON_TAC[field_extension];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_EXISTS_GEN THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_WEIL_RECIPROCITY THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`; `u:B`]
      CURVE_ORD_ZERO_CONSTANT_ALGCLOSED) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `x:(B->bool)frag->bool`; `s:(B->bool)->bool`]
      CURVE_PIC0_AVOID_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    USE_THEN "deg1" MATCH_MP_TAC THEN
    MATCH_MP_TAC CURVE_DIVISOR_SUPPORT_PLACE THEN
    EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[]]);;

let CURVE_DIVISORIAL_WEIL_PAIRING_EXISTS_CHAR_ZERO = prove
 (`!k l (h:A->B) n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_over (k,l) h /\ ~(n = 0)
        ==> ?e. curve_divisorial_weil_pairing (k,l) h n e`,
  SMT_TAC[CURVE_DIVISORIAL_WEIL_PAIRING_EXISTS]);;

(* ------------------------------------------------------------------------- *)
(* Kummer covers                                                             *)
(* ------------------------------------------------------------------------- *)

(* If c^n = j f and div f = n d, ord_w c is the pullback of d at w. *)
let CURVE_ORD_POW_ROOT_PULLBACK = prove
 (`!k l l' (h:A->B) (j:B->C) n f d c.
        field_extension (k,l) h /\ finite_extension (l,l') j /\ ~(n = 0) /\
        f IN ring_carrier l /\
        (!v. curve_place (k,l) h v ==> curve_ord l v f = &n * dest_frag d v) /\
        c IN ring_carrier l' /\ ring_pow l' c n = j f
        ==> !w. curve_place (k,l') (j o h) w
                ==> curve_ord l' w c =
                    dest_frag (curve_divisor_pullback (k,l,l') h j d) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `w:C->bool` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `frag_cmul (&(n:num):int) (d:(B->bool)frag)`; `f:B`;
                 `w:C->bool`] CURVE_DIVISOR_PULLBACK_ORD) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[DEST_FRAG_CMUL]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check
   (fun th -> is_eq(concl th) && rhs(concl th) = `(j:B->C) f`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                 `w:C->bool`; `c:C`; `n:num`] CURVE_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[CURVE_DIVISOR_PULLBACK; DEST_FRAG_CMUL] THEN
  REWRITE_TAC[INT_ARITH
   `(a:int) * b * x = b * y <=> b * y = b * (a * x)`] THEN
  ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ]);;

(* A root c of X^n - f and an automorphism with s c = j(h u) * c, u <> 1. *)
let KUMMER_SPLITTING_ROOT_MOVED =
  let field_div_mul = prove
 (`!r (a:C) c. field r /\ a IN ring_carrier r /\ c IN ring_carrier r /\
               ~(c = ring_0 r)
               ==> ring_mul r (ring_div r a c) c = a`,
  FIELD_TAC) in
  let field_mul_eq_self = prove
 (`!r (x:C) y. field r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
               ~(y = ring_0 r) /\ ring_mul r x y = y
               ==> x = ring_1 r`,
  FIELD_TAC) in
  let field_div_pow = prove
 (`!r (a:C) b n. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                 ~(b = ring_0 r) /\ ring_pow r a n = ring_pow r b n
                 ==> ring_pow r (ring_div r a b) n = ring_1 r`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC field_mul_eq_self THEN
  EXISTS_TAC `ring_pow r (b:C) n` THEN
  ASM_SIMP_TAC[RING_POW; RING_DIV; GSYM RING_MUL_POW; field_div_mul;
               INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN]) in
  prove
 (`!k l l' (h:A->B) (j:B->C) n f.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        field_extension (k,l') (j o h) /\
        ~(ring_of_num k n = ring_0 k) /\
        f IN ring_carrier l /\ ~(f = ring_0 l) /\
        (!b. b IN ring_carrier l ==> ~(ring_pow l b n = f)) /\
        splitting_extension (l,l') j
         (poly_sub l (poly_pow l (poly_var l one) n) (poly_const l f))
        ==> ?c s u. c IN ring_carrier l' /\ ~(c = ring_0 l') /\
                    ring_pow l' c n = j f /\
                    finite_extension (l,l') j /\ galois_extension (l,l') j /\
                    ring_automorphism l' s /\
                    (!y. y IN ring_carrier l ==> s(j y) = j y) /\
                    u IN ring_carrier k /\ ~(u = ring_1 k) /\
                    s c = ring_mul l' (j(h u)) c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                `n:num`; `f:B`] KUMMER_SPLITTING_ROOT_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:C` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `field (l':C ring) /\ ring_monomorphism(l:B ring,l') (j:B->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(l:B ring,l':C ring) (j:B->C)` ASSUME_TAC
  THENL [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `~((c:C) IN IMAGE (j:B->C) (ring_carrier l))` ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE; NOT_EXISTS_THM] THEN X_GEN_TAC `b:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_pow l (b:B) n = f` (fun th -> ASM_MESON_TAC[th]) THEN
    SUBGOAL_THEN `!x y. x IN ring_carrier l /\ y IN ring_carrier l /\
                        (j:B->C) x = j y ==> x = y` MATCH_MP_TAC THENL
     [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_POW]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?s. s IN group_carrier(galois_group(l,l') (j:B->C)) /\ ~(s(c:C) = c)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`]
      GALOIS_EXTENSION_EQ_FIXED_FIELD) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    DISCH_THEN(fun th -> UNDISCH_TAC
     `~((c:C) IN IMAGE (j:B->C) (ring_carrier l))` THEN REWRITE_TAC[th]) THEN
    REWRITE_TAC[fixed_field; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    REWRITE_TAC[IN_GALOIS_GROUP] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:C->C` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `s:C->C` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_homomorphism(l',l') (s:C->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:C->C) c IN ring_carrier l'` ASSUME_TAC THENL
   [ASM_SMT_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l' ((s:C->C) c) n = ring_pow l' c n` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l':C ring`; `l':C ring`; `s:C->C`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(c:C) IN ring_carrier l'`))]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `m = ring_div l' ((s:C->C) c) c` THEN
  SUBGOAL_THEN `(m:C) IN ring_carrier l' /\ ring_mul l' m c = (s:C->C) c /\
                ring_pow l' m n = ring_1 l'` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_DIV];
      MATCH_MP_TAC field_div_mul THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC field_div_pow THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `n:num`]
    ALGEBRAICALLY_CLOSED_ROOTS_OF_UNITY_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `m:C` o GEN_REWRITE_RULE I [EXTENSION] o
             CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(j:B->C)((h:A->B)(ring_1 k)) = ring_1 l'` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`]
      RING_HOMOMORPHISM_1) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[field_extension; ring_monomorphism];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_MUL_LID]);;

(* If l is finite over k(z), a finite extension l' is finite over k(j z). *)
let TRANSCENDENTAL_FINITE_EXTENSION_TOWER = prove
 (`!k l l' (h:A->B) (j:B->C) z.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        z IN ring_carrier l /\ transcendental_over (k,l) h z /\
        finite_extension
         (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l) I
        ==> j z IN ring_carrier l' /\
            transcendental_over (k,l') (j o h) (j z) /\
            finite_extension
             (subfield_generated l' (j z INSERT IMAGE (j o h) (ring_carrier k)),
              l') I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (l:B ring,l':C ring) (j:B->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field (l:B ring) /\ field (l':C ring) /\
    ring_monomorphism(k:A ring,l) (h:A->B) /\ ring_monomorphism(l,l') (j:B->C)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(k:A ring,l:B ring) (h:A->B) /\
    ring_homomorphism(l,l') (j:B->C)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier l ==> (j:B->C) x IN ring_carrier l'`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `ring_homomorphism(l:B ring,l':C ring) (j:B->C)`) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[transcendental_over] THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `j:B->C`; `k:A ring`; `l:B ring`; `l':C ring`;
                   `z:B`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SMT_TAC[transcendental_over];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated l'
      ((j:B->C) z INSERT IMAGE (j o (h:A->B)) (ring_carrier k))) =
    IMAGE j (ring_carrier(subfield_generated l
      (z INSERT IMAGE h (ring_carrier k))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_o] THEN
    REWRITE_TAC[GSYM(CONJUNCT2 IMAGE_CLAUSES)] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; INSERT_SUBSET] THEN
    ASM_SMT_TAC[ring_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (subfield_generated l ((z:B) INSERT IMAGE (h:A->B) (ring_carrier k)),
      l':C ring) (j:B->C)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`; `j:B->C`;
      `subfield_generated l ((z:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `l:B ring`; `l':C ring`] FINITE_EXTENSION_TRANS) THEN
    ASM_REWRITE_TAC[I_O_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `I:C->C`;
    `subfield_generated l ((z:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `subfield_generated l'
      ((j:B->C) z INSERT IMAGE (j o (h:A->B)) (ring_carrier k))`;
    `l':C ring`] FINITE_EXTENSION_EQ_IMAGE) THEN
  ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION; IMAGE_I;
               FIELD_EXTENSION_SUBFIELD_GENERATED]);;

(* The splitting field of X^n - f is a separable curve extension of l. *)
let CURVE_KUMMER_COVER_EXISTS =
  let kummer_poly = prove
 (`!l n (f:B).
        field l /\ ~(n = 0) /\ f IN ring_carrier l /\ ~(f = ring_0 l)
        ==> poly_sub l (poly_pow l (poly_var l one) n) (poly_const l f) IN
            ring_carrier(poly_ring l (:1)) /\
            ~(poly_sub l (poly_pow l (poly_var l one) n) (poly_const l f) =
              poly_0 l)`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
                 RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_POW;
                 RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST];
    FIRST_X_ASSUM(MP_TAC o
      AP_TERM `\q. poly_eval l (q:(1->num)->B) (ring_0 l)`) THEN
    ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_POW; POLY_EVAL_VAR;
                 POLY_EVAL_CONST; POLY_EVAL_0; RING_POLYNOMIAL_POW;
                 RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST; RING_0;
                 RING_POW_ZERO; RING_SUB_LZERO; RING_NEG_EQ_0]]) in
  let kummer_cover = prove
 (`!k l (h:A->B) n f.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        curve_has_principal_divisors (k,l) h /\
        ~(ring_of_num k n = ring_0 k) /\
        f IN ring_carrier l /\ ~(f = ring_0 l)
        ==> ?(l':B ring) (j:B->B).
                splitting_extension (l,l') j
                 (poly_sub l (poly_pow l (poly_var l one) n)
                             (poly_const l f)) /\
                field_extension (k,l') (j o h) /\
                finite_extension (l,l') j /\ separable_extension (l,l') j /\
                curve_has_principal_divisors (k,l') (j o h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring) /\ ~(n = 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num k n = ring_0 (k:A ring))` THEN
    ASM_REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `n:num`; `f:B`] kummer_poly) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`;
    `poly_sub l (poly_pow l (poly_var l one) n) (poly_const l (f:B))`]
    SPLITTING_EXTENSION_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC INFINITE_SUPERSET THEN
      EXISTS_TAC `ring_carrier(l:B ring)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
      MATCH_MP_TAC INFINITE_SUPERSET THEN
      EXISTS_TAC `IMAGE (h:A->B) (ring_carrier k)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC INFINITE_IMAGE THEN
        ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_INFINITE] THEN
        ASM_SMT_TAC[field_extension; ring_monomorphism];
        ASM_SMT_TAC[field_extension; ring_monomorphism; ring_homomorphism]];
      MATCH_MP_TAC CARD_LE_SUBSET THEN REWRITE_TAC[SUBSET_UNIV]];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l':B ring`; `j:B->B`] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`l':B ring`; `j:B->B`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `field_extension (k:A ring,l':B ring) ((j:B->B) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l:B ring` THEN
    ASM_MESON_TAC[SPLITTING_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':B ring`; `h:A->B`; `j:B->B`;
                `n:num`; `f:B`] KUMMER_SPLITTING_ROOT_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GALOIS_IMP_SEPARABLE_EXTENSION] THEN
  MATCH_MP_TAC CURVE_HAS_PRINCIPAL_DIVISORS_SEPARABLE THEN
  EXISTS_TAC `l:B ring` THEN ASM_SIMP_TAC[GALOIS_IMP_SEPARABLE_EXTENSION]) in
  prove
 (`!k l (h:A->B) n f.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_has_principal_divisors (k,l) h /\
        ~(ring_of_num k n = ring_0 k) /\
        f IN ring_carrier l /\ ~(f = ring_0 l)
        ==> ?(l':B ring) (j:B->B).
                splitting_extension (l,l') j
                 (poly_sub l (poly_pow l (poly_var l one) n)
                             (poly_const l f)) /\
                field_extension (k,l') (j o h) /\
                finite_extension (l,l') j /\ separable_extension (l,l') j /\
                (?z. z IN ring_carrier l' /\
                     transcendental_over (k,l') (j o h) z /\
                     finite_extension
                      (subfield_generated l'
                        (z INSERT IMAGE (j o h) (ring_carrier k)),l') I) /\
                curve_has_principal_divisors (k,l') (j o h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`; `f:B`]
    kummer_cover) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l':B ring`; `j:B->B`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`l':B ring`; `j:B->B`] THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `(j:B->B) z` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':B ring`; `h:A->B`; `j:B->B`;
                 `z:B`] TRANSCENDENTAL_FINITE_EXTENSION_TOWER) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Nondegeneracy of divisorial Weil pairings                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISORIAL_WEIL_PAIRING_INJECTIVE_OF_NONTRIVIAL =
  let pvs = [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`] in
  let nzsw tms =
    MATCH_MP (TAUT `(p ==> q /\ r) /\ (p ==> s) ==> p ==> q /\ r /\ s`)
    (CONJ (ISPECL (pvs @ tms) CURVE_DIVISORIAL_WEIL_PAIRING_NONZERO)
          (ISPECL (pvs @ tms) CURVE_DIVISORIAL_WEIL_PAIRING_SWAP)) in
  let field_inv_unique = prove
 (`!r (a:A) b. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
               ~(a = ring_0 r) /\ ring_mul r a b = ring_1 r
               ==> b = ring_inv r a`,
  FIELD_TAC) in
  let pair_inv_left = prove
 (`!k l (h:A->B) n e x y.
        field_extension (k,l) h /\ curve_divisorial_weil_pairing (k,l) h n e /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        y IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h)
        ==> e (group_inv (curve_pic0 (k,l) h) x) y = ring_inv k (e x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `x:(B->bool)frag->bool`; `x:(B->bool)frag->bool`]
    CURVE_PIC0_TORSION_MUL_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL (pvs @ [`x:(B->bool)frag->bool`;
    `group_inv (curve_pic0 (k,l) (h:A->B)) x`; `y:(B->bool)frag->bool`])
    CURVE_DIVISORIAL_WEIL_PAIRING_MUL_LEFT) THEN
  ASM_SIMP_TAC[GROUP_MUL_RINV] THEN
  MP_TAC(ISPECL (pvs @ [`y:(B->bool)frag->bool`])
    CURVE_DIVISORIAL_WEIL_PAIRING_ID_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(nzsw [`x:(B->bool)frag->bool`;
    `y:(B->bool)frag->bool`]) THEN
  MP_TAC(nzsw [`group_inv (curve_pic0 (k,l) (h:A->B)) x`;
    `y:(B->bool)frag->bool`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC field_inv_unique THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  FIRST_ASSUM(ACCEPT_TAC o SYM)) in
  prove
 (`!k l (h:A->B) n e t.
        field_extension (k,l) h /\ curve_divisorial_weil_pairing (k,l) h n e /\
        t = {x | x IN group_carrier(curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) x n =
                 group_id(curve_pic0 (k,l) h)} /\
        (!x. x IN t /\ ~(x = group_id(curve_pic0 (k,l) h))
             ==> ?y. y IN t /\ ~(e x y = ring_1 k))
        ==> !x x'. x IN t /\ x' IN t /\ (!y. y IN t ==> e x y = e x' y)
                   ==> x = x'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nt")))) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:(B->bool)frag->bool`; `x':(B->bool)frag->bool`]
  THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `x':(B->bool)frag->bool`; `x':(B->bool)frag->bool`]
    CURVE_PIC0_TORSION_MUL_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `x:(B->bool)frag->bool`; `group_inv (curve_pic0 (k,l) (h:A->B)) x'`]
    CURVE_PIC0_TORSION_MUL_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`curve_pic0 (k,l) (h:A->B)`; `x:(B->bool)frag->bool`;
    `x':(B->bool)frag->bool`] GROUP_DIV_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[group_div] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(curve_pic0 (k,l) (h:A->B)) /\
        group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h)
        ==> (e:((B->bool)frag->bool)->((B->bool)frag->bool)->A)
             (group_mul (curve_pic0 (k,l) h) x
               (group_inv (curve_pic0 (k,l) h) x')) y = ring_1 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:(B->bool)frag->bool` THEN STRIP_TAC THEN
    MP_TAC(nzsw [`x':(B->bool)frag->bool`;
      `y:(B->bool)frag->bool`]) THEN
    MP_TAC(ISPECL (pvs @ [`x':(B->bool)frag->bool`;
      `y:(B->bool)frag->bool`]) pair_inv_left) THEN
    MP_TAC(ISPECL (pvs @ [`x:(B->bool)frag->bool`;
      `group_inv (curve_pic0 (k,l) (h:A->B)) x'`; `y:(B->bool)frag->bool`])
      CURVE_DIVISORIAL_WEIL_PAIRING_MUL_LEFT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(e:((B->bool)frag->bool)->((B->bool)frag->bool)->A) x y = e x' y`
    SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "nt" (MP_TAC o SPEC
   `group_mul (curve_pic0 (k,l) (h:A->B)) x
     (group_inv (curve_pic0 (k,l) h) x')`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

(* A divisor whose class is nontrivial has a nonzero coefficient. *)
let CURVE_PIC0_NONTRIVIAL_SUPPORT = prove
 (`!k l (h:A->B) d.
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0 /\
        ~(right_coset (free_abelian_group {w | curve_place (k,l) h w})
           (curve_principal_divisors (k,l) h INTER
            {z | curve_divisor_degree (k,l) h z = &0}) d =
          group_id(curve_pic0 (k,l) h))
        ==> ?w. curve_place (k,l) h w /\ ~(dest_frag d w = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REFUTE_THEN(ASSUME_TAC o REWRITE_RULE
    [NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
  SUBGOAL_THEN `d = frag_0:(B->bool)frag` SUBST_ALL_TAC THENL
   [REWRITE_TAC[FRAG_EQ; DEST_FRAG_0; FUN_EQ_THM] THEN
    X_GEN_TAC `w:B->bool` THEN
    ASM_CASES_TAC `curve_place (k,l) (h:A->B) w` THENL
     [ASM_SIMP_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE
        [FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support]) THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  ASM_SIMP_TAC[CURVE_PIC0_EQ_ID] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_PIC0_SUBGROUP) THEN
  ASM_REWRITE_TAC[subgroup_of; FREE_ABELIAN_GROUP; IN_INTER] THEN
  SMT_TAC[]);;

let CURVE_DIVISORIAL_WEIL_PAIRING_KUMMER_NONTRIVIAL =
  let field_mul_div = prove
 (`!r (a:A) b. field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
               ~(b = ring_0 r)
               ==> ring_div r (ring_mul r a b) b = a`,
  FIELD_TAC) in
  let field_inv_eq_1 = prove
 (`!r (a:A). field r /\ a IN ring_carrier r /\ ~(a = ring_0 r) /\
             ring_inv r a = ring_1 r
             ==> a = ring_1 r`,
  FIELD_TAC) in
  let eval_diff = prove
 (`!k L (H:A->C) s w x u.
        field_extension (k,L) H /\ ring_automorphism L s /\
        (!c. c IN ring_carrier k ==> s(H c) = H c) /\
        curve_place (k,L) H w /\ curve_place_degree (k,L) H w = 1 /\
        x IN ring_carrier L /\ ~(x = ring_0 L) /\
        curve_ord L w x = &0 /\ curve_ord L (IMAGE s w) x = &0 /\
        u IN ring_carrier k /\ s x = ring_mul L (H u) x
        ==> ~(u = ring_0 k) /\
            curve_divisor_eval (k,L) H x
             (frag_sub (frag_of w) (frag_of (IMAGE s w))) = u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (s:C->C)(H c) = (H:A->C)(I c)`
  ASSUME_TAC THENL [ASM_SMT_TAC[I_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k,L) (H:A->C) (IMAGE (s:C->C) w)` ASSUME_TAC
  THENL
   [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN EXISTS_TAC `I:A->A` THEN
    ASM_REWRITE_TAC[RING_AUTOMORPHISM_I];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_place_degree (k,L) (H:A->C) (IMAGE (s:C->C) w) = 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `L:C ring`; `H:A->C`; `s:C->C`; `I:A->A`;
                   `w:C->bool`] CURVE_PLACE_DEGREE_IMAGE) THEN
    ASM_REWRITE_TAC[RING_AUTOMORPHISM_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. curve_place (k,L) (H:A->C) v /\ curve_ord L v (x:C) = &0
        ==> x IN v`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> ONCE_REWRITE_TAC[MATCH_MP CURVE_PLACE_ORD_SET
      th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(curve_eval (k,L) (H:A->C) w x = ring_0 k) /\
    ~(curve_eval (k,L) H (IMAGE (s:C->C) w) x = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CURVE_EVAL_NONZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_DIVISOR_EVAL_SUB_OF] THEN
  MP_TAC(ISPECL [`k:A ring`; `L:C ring`; `H:A->C`; `s:C->C`; `I:A->A`;
                 `w:C->bool`; `x:C`] CURVE_EVAL_IMAGE) THEN
  ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `L:C ring`; `H:A->C`; `IMAGE (s:C->C) w`;
                 `(H:A->C) u`; `x:C`] CURVE_EVAL_MUL) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[CURVE_PLACE_IMP]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `L:C ring`; `H:A->C`; `IMAGE (s:C->C) w`;
                 `u:A`] CURVE_EVAL_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    ASM_SMT_TAC[RING_MUL_LZERO; CURVE_EVAL_IN_CARRIER];
    UNDISCH_TAC
     `ring_mul k u (curve_eval (k,L) (H:A->C) (IMAGE (s:C->C) w) x) =
      curve_eval (k,L) H w x` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC field_mul_div THEN
    ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER]]) in
  let frag_neg_cmul = prove
   (`!x:A frag. frag_neg x = frag_cmul (--(&1)) x`,
    GEN_TAC THEN REWRITE_TAC[FRAG_EQ; FUN_EQ_THM; DEST_FRAG_NEG;
      DEST_FRAG_CMUL] THEN BETA_TAC THEN INT_ARITH_TAC) in
  let field_k1 = prove
   (`!r (u:A) y. field r /\ u IN ring_carrier r /\ y IN ring_carrier r /\
                 ~(u = ring_0 r) /\ ~(y = ring_0 r)
                 ==> ring_div r (ring_inv r y) (ring_mul r u (ring_inv r y)) =
                     ring_inv r u`,
    FIELD_TAC) in
  let value_key = prove
   (`!r (x:A) u n.
       field r /\ x IN ring_carrier r /\ ~(x = ring_0 r) /\
       u IN ring_carrier r /\ ~(u = ring_0 r) /\ ~(u = ring_1 r)
       ==> ~(ring_div r (group_zpow (unit_group r) (ring_pow r x n) (--(&1)))
             (ring_mul r u (group_zpow (unit_group r) (ring_pow r x n)
               (--(&1)))) = ring_1 r)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_pow r (x:A) n IN ring_carrier r /\
                  ~(ring_pow r x n = ring_0 r)` STRIP_ASSUME_TAC THENL
    [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                  FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    SUBGOAL_THEN `group_zpow (unit_group r) (ring_pow r (x:A) n) (--(&1)) =
                  ring_inv r (ring_pow r x n)` SUBST1_TAC THENL
    [ASM_SIMP_TAC[GROUP_ZPOW_NEG; GROUP_ZPOW_1; FIELD_UNIT_GROUP; IN_DIFF;
                  IN_SING] THEN REWRITE_TAC[UNIT_GROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[field_k1] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `u:A`] field_inv_eq_1) THEN
    ASM_REWRITE_TAC[]) in
  let degp_tac = USE_THEN "dl'" MATCH_MP_TAC THEN
    MATCH_MP_TAC CURVE_DIVISOR_SUPPORT_PLACE THEN EXISTS_TAC
      `b:(C->bool)frag` THEN
    ASM_REWRITE_TAC[] in
  let deg_tac = USE_THEN "dl" MATCH_MP_TAC THEN USE_THEN "rs" MATCH_MP_TAC THEN
    MATCH_MP_TAC CURVE_DIVISOR_SUPPORT_PLACE THEN EXISTS_TAC
      `b:(C->bool)frag` THEN
    ASM_REWRITE_TAC[] in
  let ordf_tac = SUBGOAL_THEN
     `curve_place (k:A ring,l:B ring) (h:A->B)
        {y | y IN ring_carrier l /\ (j:B->C) y IN (wv:C->bool)}`
     (fun pth -> USE_THEN "fo" (fun fo -> REWRITE_TAC[MATCH_MP fo pth])) THENL
    [USE_THEN "rs" MATCH_MP_TAC THEN MATCH_MP_TAC
      CURVE_DIVISOR_SUPPORT_PLACE THEN
     EXISTS_TAC `b:(C->bool)frag` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "avoid" (MP_TAC o SPEC `wv:C->bool`) THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[IN_INSERT]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INT_MUL_RZERO] in
  let ordc_tac = USE_THEN "ev" (MP_TAC o SPEC `wv:C->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_INSERT]; MESON_TAC[]] in
  prove(`!k l l' (h:A->B) (j:B->C) n e x d f c s u z0.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        z0 IN ring_carrier l /\
        finite_extension
         (subfield_generated l (z0 INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_has_principal_divisors (k,l) h /\
        finite_extension (l,l') j /\ separable_extension (l,l') j /\
        curve_has_principal_divisors (k,l') (j o h) /\
        curve_weil_reciprocity (k,l') (j o h) /\
        (!y. y IN group_carrier(curve_pic0 (k,l') (j o h))
             ==> ?y'. y' IN group_carrier(curve_pic0 (k,l') (j o h)) /\
                      group_pow (curve_pic0 (k,l') (j o h)) y' n = y) /\
        ~(n = 0) /\ curve_divisorial_weil_pairing (k,l) h n e /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        ~(x = group_id(curve_pic0 (k,l) h)) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0 /\
        right_coset (free_abelian_group {w | curve_place (k,l) h w})
         (curve_principal_divisors (k,l) h INTER
          {z | curve_divisor_degree (k,l) h z = &0}) d = x /\
        f IN ring_carrier l /\ ~(f = ring_0 l) /\
        (!v. curve_place (k,l) h v
             ==> curve_ord l v f = &n * dest_frag d v) /\
        c IN ring_carrier l' /\ ~(c = ring_0 l') /\ ring_pow l' c n = j f /\
        ring_automorphism l' s /\
        (!y. y IN ring_carrier l ==> s(j y) = j y) /\
        u IN ring_carrier k /\ ~(u = ring_1 k) /\
        s c = ring_mul l' (j(h u)) c
        ==> ?y. y IN group_carrier(curve_pic0 (k,l) h) /\
                group_pow (curve_pic0 (k,l) h) y n =
                group_id(curve_pic0 (k,l) h) /\
                ~(e x y = ring_1 k)`,
  (* step S1 *)
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (* step S2a *)
  (SUBGOAL_THEN
 `field_extension (l:B ring,l':C ring) j /\ algebraic_extension (l,l') j`
 STRIP_ASSUME_TAC THENL
 [MP_TAC(ASSUME `finite_extension (l:B ring,l':C ring) j`) THEN
  SIMP_TAC[FINITE_IMP_FIELD_EXTENSION; FINITE_IMP_ALGEBRAIC_EXTENSION];
  ALL_TAC]) THEN
  (* step S2b *)
  (SUBGOAL_THEN
 `field_extension (k:A ring,l':C ring) ((j:B->C) o (h:A->B))`
 ASSUME_TAC THENL
 [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l:B ring` THEN
  ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (* step S2c *)
  (SUBGOAL_THEN
 `field (k:A ring) /\ field (l:B ring) /\ field (l':C ring) /\
  ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (l,l') (j:B->C) /\
  ring_monomorphism (l,l') j`
 STRIP_ASSUME_TAC THENL
 [MP_TAC(ASSUME `field_extension (k:A ring,l:B ring) h`) THEN
  MP_TAC(ASSUME `field_extension (l:B ring,l':C ring) j`) THEN
  REWRITE_TAC[field_extension; ring_monomorphism] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (* step S3 *)
  (SUBGOAL_THEN
 `(!a. a IN ring_carrier (k:A ring)
       ==> (h:A->B) a IN ring_carrier (l:B ring)) /\
  (!y. y IN ring_carrier l ==> (j:B->C) y IN ring_carrier (l':C ring))`
 STRIP_ASSUME_TAC THENL
 [MP_TAC(ASSUME `ring_homomorphism (k:A ring,l:B ring) h`) THEN
  MP_TAC(ASSUME `ring_homomorphism (l:B ring,l':C ring) j`) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (* step S4a *)
  (SUBGOAL_THEN
 `!w. curve_place (k:A ring,l:B ring) (h:A->B) w
      ==> curve_place_degree (k,l) h w = 1`
 (LABEL_TAC "dl") THENL
 [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_RATIONAL_ALGCLOSED THEN
  EXISTS_TAC `z0:B` THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (* step S4b *)
  (SUBGOAL_THEN
 `!w. curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) w
      ==> curve_place_degree (k,l') (j o h) w = 1`
 (LABEL_TAC "dl'") THENL
 [REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CURVE_PLACE_DEGREE_ONE_FINITE_ALGCLOSED THEN
  MAP_EVERY EXISTS_TAC [`l:B ring`; `z0:B`] THEN ASM_REWRITE_TAC[];
  ALL_TAC]) THEN
  (* step S4c *)
  (SUBGOAL_THEN
 `!w. curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) w
      ==> curve_place (k,l) h {y | y IN ring_carrier (l:B ring) /\ j y IN w}`
 (LABEL_TAC "rs") THENL
 [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN
  EXISTS_TAC `l':C ring` THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (* step S5 *)
  (SUBGOAL_THEN
 `!a. a IN ring_carrier (k:A ring)
      ==> (s:C->C)(((j:B->C) o (h:A->B)) a) = (j o h) a`
 (LABEL_TAC "sfix") THENL
 [REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[]; ALL_TAC]) THEN
  (* step S6a *)
  (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
  `d:(B->bool)frag`] CURVE_PIC0_NONTRIVIAL_SUPPORT) THEN ASM_REWRITE_TAC[] THEN
 DISCH_THEN(X_CHOOSE_THEN `v0:B->bool` STRIP_ASSUME_TAC)) THEN
  (* step S6b *)
  (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
  `j:B->C`; `v0:B->bool`] CURVE_PLACE_RESTRICT_EXISTS) THEN
 ASM_REWRITE_TAC[] THEN
 DISCH_THEN(X_CHOOSE_THEN `w0:C->bool` STRIP_ASSUME_TAC)) THEN
  (* step S6c *)
  (SUBGOAL_THEN
 `curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B))
   (IMAGE (s:C->C) w0)`
 ASSUME_TAC THENL
 [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN EXISTS_TAC `I:A->A` THEN
  ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM]; ALL_TAC]) THEN
  (* step S7 *)
  (SUBGOAL_THEN
 `frag_sub (frag_of (w0:C->bool)) (frag_of (IMAGE (s:C->C) w0)) IN
  group_carrier (free_abelian_group
   {w | curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) w}) /\
  curve_divisor_degree (k,l') (j o h)
   (frag_sub (frag_of w0) (frag_of (IMAGE s w0))) = &0`
 STRIP_ASSUME_TAC THENL
 [CONJ_TAC THENL
  [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
   MP_TAC(ISPECL [`frag_of (w0:C->bool)`; `frag_of (IMAGE (s:C->C) w0)`]
     FRAG_SUPPORT_SUB) THEN
   REWRITE_TAC[FRAG_SUPPORT_OF; SUBSET; IN_UNION; IN_SING; IN_ELIM_THM] THEN
   DISCH_TAC THEN X_GEN_TAC `wv:C->bool` THEN
   DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
   STRIP_TAC THEN ASM_REWRITE_TAC[];
   REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_OF] THEN
   ASM_SIMP_TAC[INT_SUB_REFL]];
  ALL_TAC]) THEN
  (* step S8a *)
  (FIRST_X_ASSUM(MP_TAC o SPEC
 `right_coset (free_abelian_group
   {w | curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) w})
  (curve_principal_divisors (k,l') (j o h) INTER
   {z | curve_divisor_degree (k,l') (j o h) z = &0})
  (frag_sub (frag_of (w0:C->bool)) (frag_of (IMAGE (s:C->C) w0)))`) THEN
 ANTS_TAC THENL
 [ASM_SIMP_TAC[CURVE_PIC0] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC
   `frag_sub (frag_of (w0:C->bool)) (frag_of (IMAGE (s:C->C) w0))` THEN
  ASM_REWRITE_TAC[]; ALL_TAC] THEN
 DISCH_THEN(X_CHOOSE_THEN `y1:(C->bool)frag->bool` STRIP_ASSUME_TAC)) THEN
  (* step S8b *)
  (SUBGOAL_THEN
 `?b:(C->bool)frag.
    b IN group_carrier (free_abelian_group
     {w | curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) w}) /\
    curve_divisor_degree (k,l') (j o h) b = &0 /\
    right_coset (free_abelian_group {w | curve_place (k,l') (j o h) w})
     (curve_principal_divisors (k,l') (j o h) INTER
      {e | curve_divisor_degree (k,l') (j o h) e = &0}) b =
    (y1:(C->bool)frag->bool)`
 STRIP_ASSUME_TAC THENL
 [UNDISCH_TAC `(y1:(C->bool)frag->bool) IN group_carrier
    (curve_pic0 (k:A ring,l':C ring) ((j:B->C) o (h:A->B)))` THEN
  ASM_SIMP_TAC[CURVE_PIC0] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(C->bool)frag` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:(C->bool)frag` THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (* step S8c *)
  (SUBGOAL_THEN
 `right_coset (free_abelian_group
   {w | curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) w})
  (curve_principal_divisors (k,l') (j o h) INTER
   {z | curve_divisor_degree (k,l') (j o h) z = &0})
  (frag_sub (frag_of (w0:C->bool)) (frag_of (IMAGE (s:C->C) w0))) =
  right_coset (free_abelian_group {w | curve_place (k,l') (j o h) w})
  (curve_principal_divisors (k,l') (j o h) INTER
   {z | curve_divisor_degree (k,l') (j o h) z = &0})
  (frag_cmul (&(n:num)) (b:(C->bool)frag))`
 ASSUME_TAC THENL
 [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
    `b:(C->bool)frag`; `&(n:num):int`] CURVE_PIC0_ZPOW) THEN
  ASM_REWRITE_TAC[GROUP_ZPOW_POW] THEN DISCH_THEN ACCEPT_TAC; ALL_TAC]) THEN
  (* step S9 *)
  (MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
  `frag_sub (frag_of (w0:C->bool)) (frag_of (IMAGE (s:C->C) w0))`;
  `frag_cmul (&(n:num)) (b:(C->bool)frag)`]
  CURVE_PIC0_COSET_EQ_PRINCIPAL) THEN
 ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CMUL] THEN
 REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN
 DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "anf")
  (X_CHOOSE_THEN `q:C` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qd")))))) THEN
  (* step S10 *)
  (SUBGOAL_THEN
 `!w. w IN frag_support
       (frag_sub (frag_sub (frag_of (w0:C->bool)) (frag_of (IMAGE (s:C->C) w0)))
                 (frag_cmul (&(n:num)) (b:(C->bool)frag)))
      ==> w IN w0 INSERT IMAGE s w0 INSERT frag_support b`
 (LABEL_TAC "sA") THENL
 [MP_TAC(ISPECL
   [`frag_sub (frag_of (w0:C->bool)) (frag_of (IMAGE (s:C->C) w0))`;
    `frag_cmul (&(n:num)) (b:(C->bool)frag)`] FRAG_SUPPORT_SUB) THEN
  MP_TAC(ISPECL [`frag_of (w0:C->bool)`; `frag_of (IMAGE (s:C->C) w0)`]
     FRAG_SUPPORT_SUB) THEN
  MP_TAC(ISPECL [`&(n:num):int`; `b:(C->bool)frag`] FRAG_SUPPORT_CMUL) THEN
  REWRITE_TAC[FRAG_SUPPORT_OF; SUBSET; IN_UNION; IN_SING; IN_INSERT] THEN
  MESON_TAC[]; ALL_TAC]) THEN
  (* step S11 *)
  (MP_TAC(CONJUNCT2(GEN_REWRITE_RULE I
   [curve_divisorial_weil_pairing]
   (ASSUME `curve_divisorial_weil_pairing (k:A ring,l:B ring) (h:A->B) n e`)))
 THEN DISCH_THEN(MP_TAC o SPECL
  [`x:(B->bool)frag->bool`;
   `IMAGE (\w. {y | y IN ring_carrier (l:B ring) /\ (j:B->C) y IN w})
     ((w0:C->bool) INSERT IMAGE (s:C->C) w0 INSERT
      frag_support (b:(C->bool)frag))`]) THEN
 ANTS_TAC THENL
 [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_INSERT; FINITE_FRAG_SUPPORT];
  ALL_TAC] THEN
 DISCH_THEN(X_CHOOSE_THEN `d1:(B->bool)frag` (CONJUNCTS_THEN2 ASSUME_TAC
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "d1deg") (LABEL_TAC "d1T"))))))) THEN
  (* step S12 *)
  (SUBGOAL_THEN
 `!w. w IN (w0:C->bool) INSERT IMAGE (s:C->C) w0 INSERT
           frag_support (b:(C->bool)frag)
      ==> dest_frag (d1:(B->bool)frag)
           {y | y IN ring_carrier (l:B ring) /\ (j:B->C) y IN w} = &0`
 (LABEL_TAC "avoid") THENL
 [X_GEN_TAC `wv:C->bool` THEN DISCH_TAC THEN
  USE_THEN "d1T" (MP_TAC o SPEC
   `{y | y IN ring_carrier (l:B ring) /\ (j:B->C) y IN wv}`) THEN
  SUBGOAL_THEN
   `{y | y IN ring_carrier (l:B ring) /\ (j:B->C) y IN wv} IN
    IMAGE (\w. {y | y IN ring_carrier l /\ j y IN w})
     ((w0:C->bool) INSERT IMAGE (s:C->C) w0 INSERT
      frag_support (b:(C->bool)frag))`
   (fun th -> REWRITE_TAC[th]) THENL
  [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `wv:C->bool` THEN BETA_TAC THEN
   ASM_REWRITE_TAC[];
   REWRITE_TAC[frag_support; IN_ELIM_THM]];
  ALL_TAC]) THEN
  (* step S13 *)
  (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
   `d1:(B->bool)frag`; `d:(B->bool)frag`] CURVE_PIC0_COSET_EQ_PRINCIPAL) THEN
 ASM_REWRITE_TAC[] THEN
 REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN
 DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `r:B`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "rd")))))) THEN
  (* step S14a *)
  (SUBGOAL_THEN
 `integral_domain (l:B ring) /\ integral_domain (l':C ring)`
 STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC]) THEN
  (* step S14b *)
  (SUBGOAL_THEN
 `ring_pow (l:B ring) r n IN ring_carrier l /\
  ~(ring_pow l (r:B) n = ring_0 l)`
 STRIP_ASSUME_TAC THENL
 [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC]) THEN
  (* step S14c *)
  (SUBGOAL_THEN
 `(j:B->C) r IN ring_carrier (l':C ring) /\ ~(j r = ring_0 l') /\
  j ((h:A->B) u) IN ring_carrier l'`
 STRIP_ASSUME_TAC THENL
 [MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `r:B`]
    RING_MONOMORPHISM_EQ_0) THEN ASM_SIMP_TAC[]; ALL_TAC]) THEN
  (* step S14d *)
  (SUBGOAL_THEN
 `ring_mul (l:B ring) f (ring_pow l r n) IN ring_carrier l /\
  ~(ring_mul l f (ring_pow l (r:B) n) = ring_0 l) /\
  (!w. curve_place (k:A ring,l) (h:A->B) w
       ==> curve_ord l w (ring_mul l f (ring_pow l r n)) =
           &n * dest_frag (d1:(B->bool)frag) w)`
 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fo")))
 THENL
 [REPEAT CONJ_TAC THENL
  [ASM_SIMP_TAC[RING_MUL]; ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0];
   ALL_TAC] THEN
  X_GEN_TAC `wv:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `wv:B->bool`; `f:B`;
    `ring_pow (l:B ring) r n`] CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `wv:B->bool`; `r:B`;
    `n:num`] CURVE_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[] THEN
  USE_THEN "rd" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
   (ASSUME `curve_place (k:A ring,l:B ring) (h:A->B) wv`))]) THEN
  REWRITE_TAC[DEST_FRAG_SUB] THEN BETA_TAC THEN CONV_TAC INT_RING;
    ALL_TAC]) THEN
  (* step S15 *)
  (SUBGOAL_THEN
 `ring_mul (l':C ring) c ((j:B->C) r) IN ring_carrier l' /\
  ~(ring_mul l' c (j r) = ring_0 l') /\
  ring_pow l' (ring_mul l' c (j r)) n =
  j (ring_mul (l:B ring) f (ring_pow l r n)) /\
  (s:C->C) (ring_mul l' c (j r)) =
  ring_mul l' (j((h:A->B) u)) (ring_mul l' c (j r))`
 STRIP_ASSUME_TAC THENL
 [REPEAT CONJ_TAC THENL
  [ASM_SIMP_TAC[RING_MUL];
   ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0];
   ASM_SIMP_TAC[RING_MUL_POW; MATCH_MP RING_HOMOMORPHISM_MUL
     (ASSUME `ring_homomorphism (l:B ring,l':C ring) j`);
     MATCH_MP RING_HOMOMORPHISM_POW
     (ASSUME `ring_homomorphism (l:B ring,l':C ring) j`)];
   ASM_SIMP_TAC[RING_MUL_ASSOC; MATCH_MP RING_HOMOMORPHISM_MUL
     (REWRITE_RULE[ring_endomorphism] (MATCH_MP
       RING_AUTOMORPHISM_IMP_ENDOMORPHISM
       (ASSUME `ring_automorphism (l':C ring) s`)))]];
  ALL_TAC]) THEN
  (* step S16a *)
  (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`;
   `h:A->B`; `j:B->C`; `n:num`; `ring_mul (l:B ring) f (ring_pow l r n)`;
   `d1:(B->bool)frag`; `ring_mul (l':C ring) c ((j:B->C) r)`]
   CURVE_ORD_POW_ROOT_PULLBACK) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC
     "pb")) THEN
  (* step S16b *)
  (SUBGOAL_THEN
 `!w. curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) w /\
      dest_frag (d1:(B->bool)frag)
       {y | y IN ring_carrier (l:B ring) /\ j y IN w} = &0
      ==> curve_ord l' w (ring_mul l' c (j (r:B))) = &0`
 (LABEL_TAC "cz") THENL
 [X_GEN_TAC `wv:C->bool` THEN STRIP_TAC THEN
  USE_THEN "pb" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
   `curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) wv`)]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
   `d1:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO]; ALL_TAC]) THEN
  (* step S16c *)
  (SUBGOAL_THEN
 `!w. curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) w /\
      ~(dest_frag (d1:(B->bool)frag)
         {y | y IN ring_carrier (l:B ring) /\ j y IN w} = &0)
      ==> curve_ord l' w (q:C) = &0`
 (LABEL_TAC "qz") THENL
 [X_GEN_TAC `wv:C->bool` THEN STRIP_TAC THEN
  USE_THEN "qd" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (ASSUME
   `curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) wv`))]) THEN
  USE_THEN "sA" (MP_TAC o SPEC `wv:C->bool`) THEN
  USE_THEN "avoid" (MP_TAC o SPEC `wv:C->bool`) THEN
  REWRITE_TAC[ASSUME `~(dest_frag (d1:(B->bool)frag)
   {y | y IN ring_carrier (l:B ring) /\ (j:B->C) y IN wv} = &0)`] THEN
  REWRITE_TAC[frag_support; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC]) THEN
  (* step S16d *)
  (SUBGOAL_THEN
 `!w. w IN (w0:C->bool) INSERT IMAGE (s:C->C) w0 INSERT
           frag_support (b:(C->bool)frag)
      ==> curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) w /\
          curve_ord l' w (ring_mul l' c (j (r:B))) = &0 /\
          ~(curve_eval (k,l') (j o h) w (ring_mul l' c (j r)) = ring_0 k)`
 (LABEL_TAC "ev") THENL
 [X_GEN_TAC `wv:C->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) wv`
   ASSUME_TAC THENL
  [UNDISCH_TAC `(wv:C->bool) IN w0 INSERT IMAGE (s:C->C) w0 INSERT
     frag_support (b:(C->bool)frag)` THEN
   REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC CURVE_DIVISOR_SUPPORT_PLACE THEN EXISTS_TAC
     `b:(C->bool)frag` THEN
   ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord (l':C ring) wv (ring_mul l' c ((j:B->C) (r:B))) =
    &0` ASSUME_TAC THENL
  [USE_THEN "cz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
   USE_THEN "avoid" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_EVAL_NONZERO THEN
  ASM_SIMP_TAC[]; ALL_TAC]) THEN
  (* step S17 *)
  (SUBGOAL_THEN
 `curve_divisor_pushforward (l:B ring,l':C ring) (j:B->C)
   (frag_of (IMAGE (s:C->C) w0)) =
  curve_divisor_pushforward (l,l') j (frag_of w0)`
 ASSUME_TAC THENL
 [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
   `j:B->C`; `I:B->B`; `I:A->A`; `s:C->C`; `frag_of (w0:C->bool)`]
   CURVE_DIVISOR_PUSHFORWARD_IMAGE) THEN
  ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM; FRAG_EXTEND_OF; o_THM;
   FRAG_EXTEND_IMAGE_I; FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_OF;
   SING_SUBSET]; ALL_TAC]) THEN
  (* step S18 *)
  (SUBGOAL_THEN
 `!v. curve_place (k:A ring,l:B ring) (h:A->B) v
      ==> curve_ord l v (algebra_norm (l,l':C ring) (j:B->C) q) =
          &n * dest_frag (frag_neg (curve_divisor_pushforward (l,l') j
                                     (b:(C->bool)frag))) v`
 (LABEL_TAC "np") THENL
 [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
   `q:C`; `frag_sub (frag_sub (frag_of (w0:C->bool))
     (frag_of (IMAGE (s:C->C) w0))) (frag_cmul (&(n:num)) (b:(C->bool)frag))`]
   CURVE_DIVISOR_PUSHFORWARD_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_LINEAR] THEN
  REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_CMUL; DEST_FRAG_NEG] THEN BETA_TAC THEN
  DISCH_TAC THEN X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC INT_RING; ALL_TAC]) THEN
  (* step S19a *)
  (SUBGOAL_THEN
 `frag_neg (curve_divisor_pushforward (l:B ring,l':C ring) (j:B->C)
   (b:(C->bool)frag)) IN group_carrier
   (free_abelian_group {w | curve_place (k:A ring,l) (h:A->B) w}) /\
  curve_divisor_degree (k,l) h
   (frag_neg (curve_divisor_pushforward (l,l') j b)) = &0`
 STRIP_ASSUME_TAC THENL
 [CONJ_TAC THENL
  [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
     `b:(C->bool)frag`] CURVE_DIVISOR_PUSHFORWARD_DIVISOR) THEN
   ASM_REWRITE_TAC[] THEN
   REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; FRAG_SUPPORT_NEG];
   MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
     `b:(C->bool)frag`] CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
   ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_NEG] THEN
   DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_NEG_0]];
  ALL_TAC]) THEN
  (* step S19b *)
  (SUBGOAL_THEN
 `algebra_norm (l:B ring,l':C ring) (j:B->C) q IN ring_carrier l /\
  ~(algebra_norm (l,l') j q = ring_0 l)`
 STRIP_ASSUME_TAC THENL
 [REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `q:C`]
    ALGEBRA_NORM_EQ_0) THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (* step S19c *)
  (SUBGOAL_THEN
 `group_pow (curve_pic0 (k:A ring,l:B ring) (h:A->B))
   (right_coset (free_abelian_group {w | curve_place (k,l) h w})
    (curve_principal_divisors (k,l) h INTER
     {z | curve_divisor_degree (k,l) h z = &0})
    (frag_neg (curve_divisor_pushforward (l,l':C ring) (j:B->C)
      (b:(C->bool)frag)))) n =
  group_id (curve_pic0 (k,l) h)`
 ASSUME_TAC THENL
 [MATCH_MP_TAC CURVE_PIC0_POW_EQ_ID THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CMUL] THEN
  EXISTS_TAC `algebra_norm (l:B ring,l':C ring) (j:B->C) q` THEN
  ASM_REWRITE_TAC[DEST_FRAG_CMUL] THEN
  X_GEN_TAC `wv:B->bool` THEN DISCH_TAC THEN BETA_TAC THEN
  USE_THEN "np" (fun th -> REWRITE_TAC[MATCH_MP th
   (ASSUME `curve_place (k:A ring,l:B ring) (h:A->B) wv`)]); ALL_TAC]) THEN
  (* step S19d *)
  (EXISTS_TAC
 `right_coset (free_abelian_group
   {w | curve_place (k:A ring,l:B ring) (h:A->B) w})
  (curve_principal_divisors (k,l) h INTER
   {z | curve_divisor_degree (k,l) h z = &0})
  (frag_neg (curve_divisor_pushforward (l,l':C ring) (j:B->C)
    (b:(C->bool)frag)))` THEN
 ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
 [ASM_SIMP_TAC[CURVE_PIC0] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC `frag_neg (curve_divisor_pushforward (l:B ring,l':C ring)
    (j:B->C) (b:(C->bool)frag))` THEN
  ASM_REWRITE_TAC[] THEN REFL_TAC; ALL_TAC]) THEN
  (* step S20a *)
  (SUBGOAL_THEN
 `curve_weil_datum (k:A ring,l:B ring) (h:A->B) n
   (d1:(B->bool)frag,
    frag_neg (curve_divisor_pushforward (l,l':C ring) (j:B->C)
     (b:(C->bool)frag)),
    ring_mul l f (ring_pow l (r:B) n), algebra_norm (l,l') j q)`
 ASSUME_TAC THENL
 [REWRITE_TAC[curve_weil_datum] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
  [X_GEN_TAC `wv:B->bool` THEN DISCH_TAC THEN
   ASM_CASES_TAC `dest_frag (frag_neg (curve_divisor_pushforward
     (l:B ring,l':C ring) (j:B->C) (b:(C->bool)frag))) wv = &0` THEN
   ASM_REWRITE_TAC[] THEN
   MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `b:(C->bool)frag`]
     CURVE_DIVISOR_PUSHFORWARD_SUPPORT) THEN
   REWRITE_TAC[SUBSET; IN_IMAGE] THEN DISCH_THEN(MP_TAC o SPEC `wv:B->bool`)
   THEN ANTS_TAC THENL
   [UNDISCH_TAC `~(dest_frag (frag_neg (curve_divisor_pushforward
     (l:B ring,l':C ring) (j:B->C) (b:(C->bool)frag))) wv = &0)` THEN
    REWRITE_TAC[DEST_FRAG_NEG] THEN BETA_TAC THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM; INT_NEG_EQ_0]; ALL_TAC] THEN
   DISCH_THEN(X_CHOOSE_THEN `w1:C->bool` STRIP_ASSUME_TAC) THEN
   ASM_REWRITE_TAC[] THEN BETA_TAC THEN
   USE_THEN "avoid" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT];
   X_GEN_TAC `wv:B->bool` THEN STRIP_TAC THENL
   [USE_THEN "d1deg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "dl" MATCH_MP_TAC THEN MATCH_MP_TAC
      CURVE_DIVISOR_SUPPORT_PLACE THEN
    EXISTS_TAC `frag_neg (curve_divisor_pushforward (l:B ring,l':C ring)
      (j:B->C) (b:(C->bool)frag))` THEN ASM_REWRITE_TAC[]]];
  ALL_TAC]) THEN
  (* step S20b *)
  (MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I
   [curve_divisorial_weil_pairing]
   (ASSUME `curve_divisorial_weil_pairing (k:A ring,l:B ring) (h:A->B) n e`)))
 THEN DISCH_THEN(MP_TAC o SPECL
  [`d1:(B->bool)frag`;
   `frag_neg (curve_divisor_pushforward (l:B ring,l':C ring) (j:B->C)
     (b:(C->bool)frag))`;
   `ring_mul (l:B ring) f (ring_pow l (r:B) n)`;
   `algebra_norm (l:B ring,l':C ring) (j:B->C) q`]) THEN
 ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC) THEN
  (* step S21 *)
  (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`;
   `h:A->B`; `j:B->C`; `q:C`; `d1:(B->bool)frag`]
   CURVE_DIVISOR_EVAL_PULLBACK) THEN
 ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
 [CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
  [USE_THEN "dl'" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
   USE_THEN "qz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
   UNDISCH_TAC `(v:B->bool) IN frag_support (d1:(B->bool)frag)` THEN
   ASM_REWRITE_TAC[frag_support; IN_ELIM_THM]]; ALL_TAC] THEN
 DISCH_THEN(SUBST1_TAC o SYM)) THEN
  (* step S22 *)
  (MP_TAC(ISPECL [`k:A ring`; `l':C ring`;
   `(j:B->C) o (h:A->B)`] curve_weil_reciprocity) THEN
 ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL
  [`ring_mul (l':C ring) c ((j:B->C) (r:B))`; `q:C`;
   `curve_divisor_pullback (k:A ring,l:B ring,l':C ring) (h:A->B) (j:B->C)
     d1`;
   `frag_sub (frag_sub (frag_of (w0:C->bool))
     (frag_of (IMAGE (s:C->C) w0))) (frag_cmul (&(n:num)) (b:(C->bool)frag))`])
 THEN MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
   `j:B->C`; `d1:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
 ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
 ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
 [REPEAT CONJ_TAC THENL
  [X_GEN_TAC `wv:C->bool` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
   USE_THEN "pb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
   X_GEN_TAC `wv:C->bool` THEN DISCH_TAC THEN
   ASM_CASES_TAC `dest_frag (d1:(B->bool)frag)
     {y | y IN ring_carrier (l:B ring) /\ (j:B->C) y IN wv} = &0` THENL
   [DISJ1_TAC THEN USE_THEN "cz" MATCH_MP_TAC;
    DISJ2_TAC THEN USE_THEN "qz" MATCH_MP_TAC] THEN
   ASM_REWRITE_TAC[];
   X_GEN_TAC `wv:C->bool` THEN DISCH_TAC THEN
   USE_THEN "dl'" MATCH_MP_TAC THEN MATCH_MP_TAC
     CURVE_DIVISOR_SUPPORT_PLACE THEN
   EXISTS_TAC `curve_divisor_pullback (k:A ring,l:B ring,l':C ring)
     (h:A->B) (j:B->C) d1` THEN ASM_REWRITE_TAC[];
   X_GEN_TAC `wv:C->bool` THEN DISCH_TAC THEN
   USE_THEN "dl'" MATCH_MP_TAC THEN MATCH_MP_TAC
     CURVE_DIVISOR_SUPPORT_PLACE THEN
   EXISTS_TAC `frag_sub (frag_sub (frag_of (w0:C->bool))
     (frag_of (IMAGE (s:C->C) w0))) (frag_cmul (&(n:num)) (b:(C->bool)frag))`
   THEN ASM_REWRITE_TAC[]];
  ALL_TAC] THEN
 DISCH_THEN(SUBST1_TAC o SYM)) THEN
  (* step S23a *)
  (SUBGOAL_THEN
   `curve_place_degree (k:A ring,l':C ring) ((j:B->C) o (h:A->B))
      (w0:C->bool) = 1` ASSUME_TAC THENL
 [USE_THEN "dl'" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
 USE_THEN "ev" (MP_TAC o SPEC `w0:C->bool`) THEN
 REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN
 USE_THEN "ev" (MP_TAC o SPEC `IMAGE (s:C->C) w0`) THEN
 REWRITE_TAC[IN_INSERT] THEN STRIP_TAC) THEN
  (* step S23b *)
  (MP_TAC(ISPECL [`k:A ring`; `l':C ring`;
   `(j:B->C) o (h:A->B)`; `ring_mul (l':C ring) c ((j:B->C) (r:B))`;
   `frag_sub (frag_of (w0:C->bool)) (frag_of (IMAGE (s:C->C) w0))`;
   `frag_cmul (&(n:num)) (b:(C->bool)frag)`] CURVE_DIVISOR_EVAL_SUB) THEN
 ANTS_TAC THENL
 [REPEAT CONJ_TAC THENL
  [ASM_REWRITE_TAC[];
   X_GEN_TAC `wv:C->bool` THEN
   DISCH_THEN(MP_TAC o MATCH_MP
     (REWRITE_RULE[SUBSET] FRAG_SUPPORT_SUB)) THEN
   REWRITE_TAC[FRAG_SUPPORT_OF; IN_UNION; IN_SING] THEN
   DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[];
   X_GEN_TAC `wv:C->bool` THEN
   DISCH_THEN(MP_TAC o MATCH_MP
     (REWRITE_RULE[SUBSET] FRAG_SUPPORT_CMUL)) THEN
   DISCH_TAC THEN USE_THEN "ev" (MP_TAC o SPEC `wv:C->bool`) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[IN_INSERT]; MESON_TAC[]]];
  DISCH_THEN SUBST1_TAC]) THEN
  (* step S23c *)
  (MP_TAC(ISPECL [`k:A ring`; `l':C ring`;
   `(j:B->C) o (h:A->B)`; `s:C->C`; `w0:C->bool`;
   `ring_mul (l':C ring) c ((j:B->C) (r:B))`; `u:A`] eval_diff) THEN
 ANTS_TAC THENL
 [ASM_REWRITE_TAC[o_THM];
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)]) THEN
  (* step S23d *)
  (MP_TAC(ISPECL [`k:A ring`; `l':C ring`;
   `(j:B->C) o (h:A->B)`; `ring_mul (l':C ring) c ((j:B->C) (r:B))`;
   `b:(C->bool)frag`; `&(n:num):int`] CURVE_DIVISOR_EVAL_CMUL) THEN
 ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
 REWRITE_TAC[CONJUNCT1 GROUP_ZPOW_POW; UNIT_GROUP_POW]) THEN
  (* step S24a *)
  (REWRITE_TAC[frag_neg_cmul] THEN
 MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
   `ring_mul (l:B ring) f (ring_pow l (r:B) (n:num))`;
   `curve_divisor_pushforward (l:B ring,l':C ring) (j:B->C)
     (b:(C->bool)frag)`; `(--(&1)):int`] CURVE_DIVISOR_EVAL_CMUL) THEN
 ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
  (* step S24b *)
  (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`;
   `h:A->B`; `j:B->C`; `ring_mul (l:B ring) f (ring_pow l (r:B) (n:num))`;
   `b:(C->bool)frag`] CURVE_DIVISOR_EVAL_PUSHFORWARD) THEN
 ANTS_TAC THENL
 [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  X_GEN_TAC `wv:C->bool` THEN DISCH_TAC THEN
  FIRST [degp_tac THEN NO_TAC; deg_tac THEN NO_TAC;
         ordf_tac THEN NO_TAC];
  DISCH_THEN(SUBST1_TAC o SYM)]) THEN
  (* step S24c *)
  (SUBGOAL_THEN
   `curve_divisor_eval (k:A ring,l':C ring) ((j:B->C) o (h:A->B))
      (j (ring_mul (l:B ring) f (ring_pow l (r:B) (n:num))))
      (b:(C->bool)frag) =
    ring_pow k (curve_divisor_eval (k,l') (j o h)
      (ring_mul l' (c:C) (j r)) b) n` SUBST1_TAC THENL
 [UNDISCH_TAC `ring_pow (l':C ring) (ring_mul l' (c:C) ((j:B->C) (r:B)))
     (n:num) = j (ring_mul (l:B ring) f (ring_pow l r n))` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM UNIT_GROUP_POW; GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
  MATCH_MP_TAC CURVE_DIVISOR_EVAL_ZPOW THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `wv:C->bool` THEN DISCH_TAC THEN
  FIRST [degp_tac THEN NO_TAC; ordc_tac THEN NO_TAC];
  ALL_TAC]) THEN
  (* step S25 *)
  (MATCH_MP_TAC value_key THEN ASM_REWRITE_TAC[] THEN
 CONJ_TAC THENL
 [REWRITE_TAC[curve_divisor_eval; RING_PRODUCT];
  MATCH_MP_TAC CURVE_DIVISOR_EVAL_NONZERO THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `wv:C->bool` THEN DISCH_TAC THEN ordc_tac]));;

let CURVE_DIVISORIAL_WEIL_PAIRING_INJECTIVE = prove
 (`!k l (h:A->B) n e t.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_has_principal_divisors (k,l) h /\ ~(n = 0) /\
        ~(ring_of_num k n = ring_0 k) /\
        (!l2 (h2:A->B).
            field_extension (k,l2) h2 /\
            (?z. z IN ring_carrier l2 /\ transcendental_over (k,l2) h2 z /\
                 finite_extension
                  (subfield_generated l2
                    (z INSERT IMAGE h2 (ring_carrier k)),l2) I)
            ==> !m x. ~(ring_of_int k m = ring_0 k) /\
                      x IN group_carrier(curve_pic0 (k,l2) h2)
                      ==> ?y. y IN group_carrier(curve_pic0 (k,l2) h2) /\
                              group_zpow (curve_pic0 (k,l2) h2) y m = x) /\
        curve_divisorial_weil_pairing (k,l) h n e /\
        t = {x | x IN group_carrier(curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) x n =
                 group_id(curve_pic0 (k,l) h)}
        ==> !x x'. x IN t /\ x' IN t /\ (!y. y IN t ==> e x y = e x' y)
                   ==> x = x'`,
  MP_TAC(INST_TYPE [`:B`,`:C`]
    CURVE_DIVISORIAL_WEIL_PAIRING_KUMMER_NONTRIVIAL) THEN
  (DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
                 `t:((B->bool)frag->bool)->bool`]
                   CURVE_DIVISORIAL_WEIL_PAIRING_INJECTIVE_OF_NONTRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `x:(B->bool)frag->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `x:(B->bool)frag->bool`] CURVE_PIC0_TORSION_NOT_POW) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:(B->bool)frag`; `f:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`; `f:B`]
    CURVE_KUMMER_COVER_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l':B ring`; `j:B->B`] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC th) THEN
  SUBGOAL_THEN
   `curve_weil_reciprocity (k:A ring,l':B ring) ((j:B->B) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_WEIL_RECIPROCITY THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(curve_pic0 (k,l') ((j:B->B) o (h:A->B)))
        ==> ?y'. y' IN group_carrier(curve_pic0 (k,l') (j o h)) /\
                 group_pow (curve_pic0 (k,l') (j o h)) y' n = y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:(B->bool)frag->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`l':B ring`; `(j:B->B) o (h:A->B)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`&(n:num):int`; `y:(B->bool)frag->bool`]) THEN
    ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; GROUP_ZPOW_POW] THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':B ring`; `h:A->B`; `j:B->B`;
                 `n:num`; `f:B`] KUMMER_SPLITTING_ROOT_MOVED) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:B`; `s:B->B`; `u:A`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o ISPECL
   [`k:A ring`; `l:B ring`; `l':B ring`; `h:A->B`; `j:B->B`; `n:num`;
    `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `x:(B->bool)frag->bool`; `d:(B->bool)frag`; `f:B`; `c:B`; `s:B->B`;
    `u:A`; `z:B`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:(B->bool)frag->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `y:(B->bool)frag->bool` THEN ASM_REWRITE_TAC[]));;

let CURVE_DIVISORIAL_WEIL_PAIRING_INJECTIVE_CHAR_ZERO = prove
 (`!k l (h:A->B) n e t.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_has_principal_divisors (k,l) h /\ ~(n = 0) /\
        (!l2 (h2:A->B).
            field_extension (k,l2) h2 /\
            (?z. z IN ring_carrier l2 /\ transcendental_over (k,l2) h2 z /\
                 finite_extension
                  (subfield_generated l2
                    (z INSERT IMAGE h2 (ring_carrier k)),l2) I)
            ==> !m x. ~(m = &0) /\ x IN group_carrier(curve_pic0 (k,l2) h2)
                      ==> ?y. y IN group_carrier(curve_pic0 (k,l2) h2) /\
                              group_zpow (curve_pic0 (k,l2) h2) y m = x) /\
        curve_divisorial_weil_pairing (k,l) h n e /\
        t = {x | x IN group_carrier(curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) x n =
                 group_id(curve_pic0 (k,l) h)}
        ==> !x x'. x IN t /\ x' IN t /\ (!y. y IN t ==> e x y = e x' y)
                   ==> x = x'`,
  MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_INJECTIVE THEN
  (DISCH_THEN(LABEL_TAC "b12") THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC th) THEN
  REMOVE_THEN "b12" (MP_TAC o SPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `n:num`; `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`;
    `t:((B->bool)frag->bool)->bool`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0;
                    NUMBER_RULE `!n:num. 0 divides n <=> n = 0`];
    ALL_TAC] THEN
  X_GEN_TAC `l2:B ring` THEN X_GEN_TAC `h2:A->B` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `x:(B->bool)frag->bool`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l2:B ring`; `h2:A->B`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INT_0]) THEN ASM_MESON_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* Pullback and pushforward of the Weil pairing                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_WEIL_DATUM_PAIRING_PULLBACK_PUSHFORWARD_SEPARABLE = prove
 (`!k l l' (h:A->B) (j:B->C) n d1 d2 f1 f2 d01 d02 f01 f02.
        field_extension (k,l) h /\ field_extension (l,l') j /\
        curve_has_principal_divisors (k,l) h /\
        curve_has_principal_divisors (k,l') (j o h) /\
        finite_extension (l,l') j /\ separable_extension (l,l') j /\
        (!v. curve_place (k,l) h v ==> curve_place_degree (k,l) h v = 1) /\
        (!w. curve_place (k,l') (j o h) w
             ==> curve_place_degree (k,l') (j o h) w = 1) /\
        curve_weil_datum (k,l') (j o h) n (d1,d2,f1,f2) /\
        curve_weil_datum (k,l) h n (d01,d02,f01,f02) /\
        d1 = curve_divisor_pullback (k,l,l') h j d01 /\ f1 = j f01 /\
        d02 = curve_divisor_pushforward (l,l') j d2 /\
        f02 = algebra_norm (l,l') j f2
        ==> ring_div k (curve_divisor_eval (k,l') (j o h) f1 d2)
                       (curve_divisor_eval (k,l') (j o h) f2 d1) =
            ring_div k (curve_divisor_eval (k,l) h f01 d02)
                       (curve_divisor_eval (k,l) h f02 d01)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_weil_datum] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `algebraic_extension (l:B ring,l':C ring) (j:B->C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:C->bool.
      curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) w
      ==> curve_place (k,l) h {x | x IN ring_carrier l /\ j x IN w}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `w:C->bool`] CURVE_PLACE_RESTRICT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!w:C->bool.
       w IN frag_support (d2:(C->bool)frag)
       ==> curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) w) /\
    (!v:B->bool.
       v IN frag_support (d01:(B->bool)frag) ==> curve_place (k,l) h v)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:C->bool.
      curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) w
      ==> (dest_frag (curve_divisor_pullback (k,l,l') h j
                       (d01:(B->bool)frag)) w = &0 <=>
           dest_frag d01 {x | x IN ring_carrier l /\ j x IN w} = &0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `{x | x IN ring_carrier (l:B ring) /\ (j:B->C) x IN w}`;
                   `w:C->bool`] CURVE_RAMIFICATION_INDEX_POS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `!n:num. 0 < n <=> ~(n = 0)`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `d01:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `w:C->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_EVAL_PUSHFORWARD THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    (SUBGOAL_THEN `curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) w`
     ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
     SUBGOAL_THEN
      `dest_frag (d01:(B->bool)frag)
         {x | x IN ring_carrier (l:B ring) /\ (j:B->C) x IN w} = &0`
     ASSUME_TAC THENL
      [SUBGOAL_THEN
        `dest_frag (curve_divisor_pullback (k:A ring,l:B ring,l':C ring)
                     (h:A->B) (j:B->C) d01) w = &0`
       MP_TAC THENL
        [UNDISCH_TAC `(w:C->bool) IN frag_support (d2:(C->bool)frag)` THEN
         REWRITE_TAC[frag_support; IN_ELIM_THM] THEN ASM_SMT_TAC[];
         ASM_SIMP_TAC[]];
       ASM_SIMP_TAC[INT_MUL_RZERO]]);
    MATCH_MP_TAC CURVE_DIVISOR_EVAL_PULLBACK THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY(ASM_SIMP_TAC[] THEN NO_TAC) THEN
    (MAP_EVERY X_GEN_TAC [`v:B->bool`; `w:C->bool`] THEN STRIP_TAC THEN
     FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
     SUBGOAL_THEN
      `~(dest_frag (curve_divisor_pullback (k:A ring,l:B ring,l':C ring)
                     (h:A->B) (j:B->C) (d01:(B->bool)frag)) w = &0)`
     ASSUME_TAC THENL
      [ASM_SIMP_TAC[] THEN
       UNDISCH_TAC
        `{y | y IN ring_carrier (l:B ring) /\ (j:B->C) y IN w} IN
         frag_support (d01:(B->bool)frag)` THEN
       REWRITE_TAC[frag_support; IN_ELIM_THM] THEN DISCH_THEN ACCEPT_TAC;
       ALL_TAC] THEN
     SUBGOAL_THEN `dest_frag (d2:(C->bool)frag) w = &0` ASSUME_TAC THENL
      [ASM_SMT_TAC[]; ASM_SIMP_TAC[INT_MUL_RZERO]])]);;

let CURVE_DIVISORIAL_WEIL_PAIRING_CORRESPONDENCE =
  let base_cong = prove
 (`!k (l':C ring) (h1:A->C) h2.
        (!c. c IN ring_carrier k ==> h1 c = h2 c)
        ==> curve_place (k,l') h1 = curve_place (k,l') h2 /\
            curve_place_degree (k,l') h1 = curve_place_degree (k,l') h2 /\
            curve_divisor_degree (k,l') h1 =
            curve_divisor_degree (k,l') h2 /\
            curve_principal_divisors (k,l') h1 =
            curve_principal_divisors (k,l') h2 /\
            curve_divisor_eval (k,l') h1 = curve_divisor_eval (k,l') h2 /\
            curve_weil_datum (k,l') h1 = curve_weil_datum (k,l') h2 /\
            (curve_has_principal_divisors (k,l') h1 <=>
             curve_has_principal_divisors (k,l') h2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `h1:A->C`; `h2:A->C`]
    CURVE_PLACE_CONG) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `h1:A->C`; `h2:A->C`]
    CURVE_EVAL_BASE_CONG_FUN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; curve_divisor_eval;
              curve_weil_datum; curve_has_principal_divisors] THEN
  ASM_REWRITE_TAC[]) in
  let field_div_swap = prove
 (`!r (a:A) b c d.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        ~(a = ring_0 r) /\ ~(b = ring_0 r) /\ ~(c = ring_0 r) /\
        ~(d = ring_0 r) /\ ring_div r a b = ring_div r c d
        ==> ring_div r d c = ring_div r b a`,
  FIELD_TAC) in
  prove
 (`!k l l' (h:A->B) (j1:B->C) (j2:B->C) n e x y x1 y1.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\ curve_over (k,l) h /\
        field_extension (l,l') j1 /\ field_extension (l,l') j2 /\
        (!c. c IN ring_carrier k ==> j2(h c) = j1(h c)) /\
        curve_has_principal_divisors (k,l') (j1 o h) /\
        finite_extension (l,l') j1 /\ finite_extension (l,l') j2 /\
        (!v. curve_place (k,l) h v
             ==> nsum {w | curve_place (k,l') (j1 o h) w /\
                           !z. z IN ring_carrier l ==> (j1 z IN w <=> z IN v)}
                      (\w. ramification_index
                            (subring_generated l v,subring_generated l' w) j1
                            {y | y IN w /\
                                 (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                           curve_place_degree (k,l') (j1 o h) w) =
                 extension_degree (l,l') j1 * curve_place_degree (k,l) h v) /\
        (!v. curve_place (k,l) h v
             ==> nsum {w | curve_place (k,l') (j2 o h) w /\
                           !z. z IN ring_carrier l ==> (j2 z IN w <=> z IN v)}
                      (\w. ramification_index
                            (subring_generated l v,subring_generated l' w) j2
                            {y | y IN w /\
                                 (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                           curve_place_degree (k,l') (j2 o h) w) =
                 extension_degree (l,l') j2 * curve_place_degree (k,l) h v) /\
        (!d. d IN curve_principal_divisors (k,l') (j1 o h)
             ==> curve_divisor_pushforward (l,l') j1 d IN
                 curve_principal_divisors (k,l) h) /\
        (!d. d IN curve_principal_divisors (k,l') (j2 o h)
             ==> curve_divisor_pushforward (l,l') j2 d IN
                 curve_principal_divisors (k,l) h) /\
        ~(n = 0) /\ curve_divisorial_weil_pairing (k,l) h n e /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        y IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y n = group_id(curve_pic0 (k,l) h) /\
        x1 = right_coset (free_abelian_group {v | curve_place (k,l) h v})
              (curve_principal_divisors (k,l) h INTER
               {z | curve_divisor_degree (k,l) h z = &0})
              (curve_divisor_pushforward (l,l') j2
                (curve_divisor_pullback (k,l,l') h j1 (@d. d IN x))) /\
        y1 = right_coset (free_abelian_group {v | curve_place (k,l) h v})
              (curve_principal_divisors (k,l) h INTER
               {z | curve_divisor_degree (k,l) h z = &0})
              (curve_divisor_pushforward (l,l') j1
                (curve_divisor_pullback (k,l,l') h j2 (@d. d IN y))) /\
        group_pow (curve_pic0 (k,l) h) x1 n = group_id(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) y1 n = group_id(curve_pic0 (k,l) h)
        ==> e x1 y = e x y1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring) /\ field (l':C ring)`
    STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `field_extension (k:A ring,l:B ring) (h:A->B)`) THEN
    MP_TAC(ASSUME `field_extension (l:B ring,l':C ring) (j1:B->C)`) THEN
    SIMP_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_extension (l:B ring,l':C ring) (j1:B->C) /\
                algebraic_extension (l,l') (j2:B->C)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k:A ring,l':C ring) ((j1:B->C) o (h:A->B))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `separable_extension (l:B ring,l':C ring) (j1:B->C) /\
                separable_extension (l,l') (j2:B->C)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j2:B->C) o (h:A->B)`;
                 `(j1:B->C) o (h:A->B)`] base_cong) THEN
  ANTS_TAC THENL [REWRITE_TAC[o_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun cth -> RULE_ASSUM_TAC(REWRITE_RULE[cth]) THEN
                        LABEL_TAC "cong" cth) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_OVER_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!v:B->bool. curve_place (k:A ring,l:B ring) (h:A->B) v
                            ==> curve_place_degree (k,l) h v = 1`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!w:C->bool. curve_place (k:A ring,l':C ring)
                              ((j1:B->C) o (h:A->B)) w
                            ==> curve_place_degree (k,l') (j1 o h) w = 1`
    ASSUME_TAC THENL
   [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `curve_place (k:A ring,l:B ring) (h:A->B)
                    {x | x IN ring_carrier l /\ (j1:B->C) x IN w}`
      ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `l':C ring` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
      `j1:B->C`; `{x | x IN ring_carrier (l:B ring) /\ (j1:B->C) x IN w}`;
      `w:C->bool`] CURVE_PLACE_DEGREE_RESTRICT) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
      `j1:B->C`; `{x | x IN ring_carrier (l:B ring) /\ (j1:B->C) x IN w}`;
      `w:C->bool`] CURVE_INERTIA_DEGREE_POS) THEN
    ASM_SIMP_TAC[IN_ELIM_THM] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(CONJUNCT2(GEN_REWRITE_RULE I [curve_divisorial_weil_pairing]
   (ASSUME `curve_divisorial_weil_pairing (k:A ring,l:B ring) (h:A->B) n
     (e:((B->bool)frag->bool)->((B->bool)frag->bool)->A)`))) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`y:(B->bool)frag->bool`; `{}:(B->bool)->bool`]) THEN
  ASM_REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `dy:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!v:B->bool. v IN frag_support (dy:(B->bool)frag)
                            ==> curve_place (k:A ring,l:B ring) (h:A->B) v`
    (LABEL_TAC "dypl") THENL
   [MP_TAC(ASSUME `(dy:(B->bool)frag) IN group_carrier
     (free_abelian_group {w | curve_place (k:A ring,l:B ring) (h:A->B) w})`)
    THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
    MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(CONJUNCT2(GEN_REWRITE_RULE I [curve_divisorial_weil_pairing]
   (ASSUME `curve_divisorial_weil_pairing (k:A ring,l:B ring) (h:A->B) n
     (e:((B->bool)frag->bool)->((B->bool)frag->bool)->A)`))) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`x:(B->bool)frag->bool`;
    `IMAGE (\w:C->bool. {x | x IN ring_carrier (l:B ring) /\
                             (j1:B->C) x IN w})
      {w | curve_place (k:A ring,l':C ring) ((j1:B->C) o (h:A->B)) w /\
           {x | x IN ring_carrier l /\ (j2:B->C) x IN w} IN
           frag_support (dy:(B->bool)frag)}`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `UNIONS (IMAGE (\v:B->bool.
      {w | curve_place (k:A ring,l':C ring) ((j1:B->C) o (h:A->B)) w /\
           !x. x IN ring_carrier (l:B ring) ==> ((j2:B->C) x IN w <=> x IN v)})
      (frag_support (dy:(B->bool)frag)))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE] THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_FRAG_SUPPORT] THEN
      X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
        `j2:B->C`; `v:B->bool`] CURVE_PLACE_RESTRICT_FIBER_FINITE) THEN
      USE_THEN "cong" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
      EXISTS_TAC `{x | x IN ring_carrier (l:B ring) /\ (j2:B->C) x IN w}` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dx:(B->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "dxav")))))) THEN
  SUBGOAL_THEN
   `!w:C->bool. curve_place (k:A ring,l':C ring) ((j1:B->C) o (h:A->B)) w /\
                {x | x IN ring_carrier (l:B ring) /\ (j2:B->C) x IN w} IN
                frag_support (dy:(B->bool)frag)
                ==> ~({x | x IN ring_carrier l /\ j1 x IN w} IN
                      frag_support (dx:(B->bool)frag))`
   (LABEL_TAC "avoid") THENL
   [X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN DISCH_TAC THEN
    USE_THEN "dxav" (fun th -> MP_TAC(MP (SPEC
      `{x | x IN ring_carrier (l:B ring) /\ (j1:B->C) x IN w}` th)
      (ASSUME `{x | x IN ring_carrier (l:B ring) /\ (j1:B->C) x IN w} IN
               frag_support (dx:(B->bool)frag)`))) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `w:C->bool` THEN BETA_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `x:(B->bool)frag->bool`; `dx:(B->bool)frag`] CURVE_PIC0_TORSION_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fx:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `y:(B->bool)frag->bool`; `dy:(B->bool)frag`] CURVE_PIC0_TORSION_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fy:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!d. curve_divisor_pullback (k:A ring,l:B ring,l':C ring) (h:A->B)
           (j1:B->C) d IN group_carrier
         (free_abelian_group {w | curve_place (k,l') (j1 o h) w})) /\
    (!d. curve_divisor_pullback (k:A ring,l:B ring,l':C ring) (h:A->B)
           (j2:B->C) d IN group_carrier
         (free_abelian_group {w | curve_place (k,l') ((j1:B->C) o h) w}))`
   STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
        `j1:B->C`; `d:(B->bool)frag`] CURVE_DIVISOR_PULLBACK);
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
        `j2:B->C`; `d:(B->bool)frag`] CURVE_DIVISOR_PULLBACK)] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_divisor_pushforward (l:B ring,l':C ring) (j1:B->C)
     (curve_divisor_pullback (k:A ring,l,l') (h:A->B) (j2:B->C) dy) IN
    group_carrier(free_abelian_group {v | curve_place (k,l) h v}) /\
    curve_divisor_pushforward (l,l') j2
     (curve_divisor_pullback (k,l,l') h j1 dx) IN
    group_carrier(free_abelian_group {v | curve_place (k,l) h v})`
   STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CURVE_DIVISOR_PUSHFORWARD_DIVISOR THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!w:C->bool. w IN frag_support (curve_divisor_pullback
       (k:A ring,l:B ring,l':C ring) (h:A->B) (j1:B->C) dx)
       ==> curve_place (k,l') (j1 o h) w) /\
    (!w:C->bool. w IN frag_support (curve_divisor_pullback
       (k,l,l') h (j2:B->C) dy) ==> curve_place (k,l') (j1 o h) w) /\
    (!v:B->bool. v IN frag_support (dx:(B->bool)frag)
       ==> curve_place (k,l) h v) /\
    (!v:B->bool. v IN frag_support (curve_divisor_pushforward (l,l') j1
       (curve_divisor_pullback (k,l,l') h j2 dy)) ==> curve_place (k,l) h v) /\
    (!v:B->bool. v IN frag_support (curve_divisor_pushforward (l,l') j2
       (curve_divisor_pullback (k,l,l') h j1 dx)) ==> curve_place (k,l) h v)`
   STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET]) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!w:C->bool. curve_place (k:A ring,l':C ring)
      ((j1:B->C) o (h:A->B)) w ==> curve_ord l' w (j1 fx) =
      &(n:num) * dest_frag (curve_divisor_pullback (k,l,l') h j1 dx) w`
    (LABEL_TAC "ordx") THENL
   [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
      `frag_cmul (&(n:num)) (dx:(B->bool)frag)`; `fx:B`; `w:C->bool`]
      CURVE_DIVISOR_PULLBACK_ORD) THEN
    ASM_SIMP_TAC[DEST_FRAG_CMUL; CURVE_DIVISOR_PULLBACK_LINEAR] THEN
    DISCH_THEN(ACCEPT_TAC o SYM); ALL_TAC] THEN
  SUBGOAL_THEN `!w:C->bool. curve_place (k:A ring,l':C ring)
      ((j1:B->C) o (h:A->B)) w ==> curve_ord l' w ((j2:B->C) fy) =
      &(n:num) * dest_frag (curve_divisor_pullback (k,l,l') h j2 dy) w`
    (LABEL_TAC "ordy") THENL
   [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j2:B->C`;
      `frag_cmul (&(n:num)) (dy:(B->bool)frag)`; `fy:B`; `w:C->bool`]
      CURVE_DIVISOR_PULLBACK_ORD) THEN
    ASM_SIMP_TAC[DEST_FRAG_CMUL; CURVE_DIVISOR_PULLBACK_LINEAR] THEN
    DISCH_THEN(ACCEPT_TAC o SYM); ALL_TAC] THEN
  SUBGOAL_THEN `(j1:B->C) fx IN ring_carrier l' /\ ~(j1 fx = ring_0 l') /\
                (j2:B->C) fy IN ring_carrier l' /\ ~(j2 fy = ring_0 l')`
    STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_CARRIER THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j1:B->C`; `fx:B`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM];
      MATCH_MP_TAC FIELD_EXTENSION_CARRIER THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j2:B->C`; `fy:B`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM]]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_weil_datum (k:A ring,l':C ring) ((j1:B->C) o (h:A->B)) n
     (curve_divisor_pullback (k,l:B ring,l') h j1 dx,
      curve_divisor_pullback (k,l,l') h (j2:B->C) dy,j1 fx,j2 fy)`
    ASSUME_TAC THENL
   [REWRITE_TAC[curve_weil_datum] THEN REPEAT CONJ_TAC THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THENL
     [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
      ASM_CASES_TAC `{x | x IN ring_carrier (l:B ring) /\ (j2:B->C) x IN w} IN
                     frag_support (dy:(B->bool)frag)` THENL
       [DISJ1_TAC THEN
        SUBGOAL_THEN `dest_frag (dx:(B->bool)frag)
            {x | x IN ring_carrier (l:B ring) /\ (j1:B->C) x IN w} = &0`
          ASSUME_TAC THENL
         [USE_THEN "avoid" (fun th -> MP_TAC(MP (SPEC `w:C->bool` th)
           (CONJ (ASSUME `curve_place (k:A ring,l':C ring)
                    ((j1:B->C) o (h:A->B)) w`)
                 (ASSUME `{x | x IN ring_carrier (l:B ring) /\
                               (j2:B->C) x IN w} IN
                          frag_support (dy:(B->bool)frag)`)))) THEN
          REWRITE_TAC[frag_support; IN_ELIM_THM]; ALL_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
          `j1:B->C`; `dx:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC `w:C->bool` o CONJUNCT2) THEN
        ASM_REWRITE_TAC[INT_MUL_RZERO];
        DISJ2_TAC THEN
        SUBGOAL_THEN `dest_frag (dy:(B->bool)frag)
            {x | x IN ring_carrier (l:B ring) /\ (j2:B->C) x IN w} = &0`
          ASSUME_TAC THENL
         [POP_ASSUM MP_TAC THEN REWRITE_TAC[frag_support; IN_ELIM_THM];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
          `j2:B->C`; `dy:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC `w:C->bool` o CONJUNCT2) THEN
        ASM_REWRITE_TAC[INT_MUL_RZERO]];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_weil_datum (k:A ring,l:B ring) (h:A->B) n
      (dx,curve_divisor_pushforward (l,l':C ring) (j1:B->C)
           (curve_divisor_pullback (k,l,l') h (j2:B->C) dy),
       fx,algebra_norm (l,l') j1 (j2 fy))`
  ASSUME_TAC THENL
   [REWRITE_TAC[curve_weil_datum] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
      ASM_SIMP_TAC[ALGEBRA_NORM_EQ_0];
      ASM_SIMP_TAC[];
      X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                     `j1:B->C`; `(j2:B->C) fy`;
                     `frag_cmul (&(n:num))
                        (curve_divisor_pullback (k:A ring,l:B ring,l':C ring)
                          (h:A->B) (j2:B->C) dy)`]
        CURVE_DIVISOR_PUSHFORWARD_NORM) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CMUL; DEST_FRAG_CMUL]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `v:B->bool` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_LINEAR; DEST_FRAG_CMUL] THEN
      BETA_TAC THEN DISCH_THEN(ACCEPT_TAC o SYM);
      X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
      ASM_CASES_TAC
       `(v:B->bool) IN frag_support
          (curve_divisor_pushforward (l:B ring,l':C ring) (j1:B->C)
            (curve_divisor_pullback (k:A ring,l,l') (h:A->B) (j2:B->C)
              dy))` THENL
       [DISJ1_TAC;
        DISJ2_TAC THEN POP_ASSUM MP_TAC THEN
        REWRITE_TAC[frag_support; IN_ELIM_THM] THEN MESON_TAC[]] THEN
      MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j1:B->C`;
        `curve_divisor_pullback (k:A ring,l:B ring,l':C ring) (h:A->B)
           (j2:B->C) dy`] CURVE_DIVISOR_PUSHFORWARD_SUPPORT) THEN
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `v:B->bool`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:C->bool`
        (CONJUNCTS_THEN2 (SUBST_ALL_TAC o BETA_RULE) ASSUME_TAC)) THEN
      SUBGOAL_THEN
       `curve_place (k:A ring,l':C ring) ((j1:B->C) o (h:A->B)) w`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `{x | x IN ring_carrier (l:B ring) /\ (j2:B->C) x IN w} IN
        frag_support (dy:(B->bool)frag)` ASSUME_TAC THENL
       [UNDISCH_TAC
         `(w:C->bool) IN frag_support
            (curve_divisor_pullback (k:A ring,l:B ring,l':C ring) (h:A->B)
              (j2:B->C) dy)` THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
          `j2:B->C`; `dy:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[frag_support; IN_ELIM_THM;
                                         CONJUNCT2 th]) THEN
        ASM_REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[INT_MUL_RZERO];
        ALL_TAC] THEN
      USE_THEN "avoid" (fun th -> MP_TAC(MP (SPEC `w:C->bool` th)
        (CONJ (ASSUME `curve_place (k:A ring,l':C ring)
                         ((j1:B->C) o (h:A->B)) w`)
              (ASSUME `{x | x IN ring_carrier (l:B ring) /\
                            (j2:B->C) x IN w} IN
                       frag_support (dy:(B->bool)frag)`)))) THEN
      REWRITE_TAC[frag_support; IN_ELIM_THM];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_weil_datum (k:A ring,l:B ring) (h:A->B) n
      (dy,curve_divisor_pushforward (l,l':C ring) (j2:B->C)
           (curve_divisor_pullback (k,l,l') h (j1:B->C) dx),
       fy,algebra_norm (l,l') j2 (j1 fx))`
  ASSUME_TAC THENL
   [REWRITE_TAC[curve_weil_datum] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
      ASM_SIMP_TAC[ALGEBRA_NORM_EQ_0];
      ASM_SIMP_TAC[];
      X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                     `j2:B->C`; `(j1:B->C) fx`;
                     `frag_cmul (&(n:num))
                        (curve_divisor_pullback (k:A ring,l:B ring,l':C ring)
                          (h:A->B) (j1:B->C) dx)`]
        CURVE_DIVISOR_PUSHFORWARD_NORM) THEN
      USE_THEN "cong" (fun th -> REWRITE_TAC[th]) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CMUL; DEST_FRAG_CMUL]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `v:B->bool` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_LINEAR; DEST_FRAG_CMUL] THEN
      BETA_TAC THEN DISCH_THEN(ACCEPT_TAC o SYM);
      X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
      ASM_CASES_TAC
       `(v:B->bool) IN frag_support
          (curve_divisor_pushforward (l:B ring,l':C ring) (j2:B->C)
            (curve_divisor_pullback (k:A ring,l,l') (h:A->B) (j1:B->C)
              dx))` THENL
       [DISJ1_TAC;
        DISJ2_TAC THEN POP_ASSUM MP_TAC THEN
        REWRITE_TAC[frag_support; IN_ELIM_THM] THEN MESON_TAC[]] THEN
      MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j2:B->C`;
        `curve_divisor_pullback (k:A ring,l:B ring,l':C ring) (h:A->B)
           (j1:B->C) dx`] CURVE_DIVISOR_PUSHFORWARD_SUPPORT) THEN
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `v:B->bool`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:C->bool`
        (CONJUNCTS_THEN2 (SUBST_ALL_TAC o BETA_RULE) ASSUME_TAC)) THEN
      SUBGOAL_THEN
       `curve_place (k:A ring,l':C ring) ((j1:B->C) o (h:A->B)) w`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `{x | x IN ring_carrier (l:B ring) /\ (j1:B->C) x IN w} IN
        frag_support (dx:(B->bool)frag)` ASSUME_TAC THENL
       [UNDISCH_TAC
         `(w:C->bool) IN frag_support
            (curve_divisor_pullback (k:A ring,l:B ring,l':C ring) (h:A->B)
              (j1:B->C) dx)` THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
          `j1:B->C`; `dx:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[frag_support; IN_ELIM_THM;
                                         CONJUNCT2 th]) THEN
        ASM_REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[INT_MUL_RZERO];
        ALL_TAC] THEN
      ASM_CASES_TAC
       `{x | x IN ring_carrier (l:B ring) /\ (j2:B->C) x IN w} IN
        frag_support (dy:(B->bool)frag)` THENL
       [USE_THEN "avoid" (fun th -> MP_TAC(MP (SPEC `w:C->bool` th)
          (CONJ (ASSUME `curve_place (k:A ring,l':C ring)
                           ((j1:B->C) o (h:A->B)) w`)
                (ASSUME `{x | x IN ring_carrier (l:B ring) /\
                              (j2:B->C) x IN w} IN
                         frag_support (dy:(B->bool)frag)`)))) THEN
        ASM_REWRITE_TAC[];
        POP_ASSUM MP_TAC THEN REWRITE_TAC[frag_support; IN_ELIM_THM]];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset (free_abelian_group {v | curve_place (k:A ring,l:B ring)
                                          (h:A->B) v})
      (curve_principal_divisors (k,l) h INTER
       {z | curve_divisor_degree (k,l) h z = &0})
      (curve_divisor_pushforward (l,l':C ring) (j1:B->C)
        (curve_divisor_pullback (k,l,l') h (j2:B->C)
          (@d. d IN (y:(B->bool)frag->bool)))) =
    right_coset (free_abelian_group {v | curve_place (k,l) h v})
      (curve_principal_divisors (k,l) h INTER
       {z | curve_divisor_degree (k,l) h z = &0})
      (curve_divisor_pushforward (l,l') j1
        (curve_divisor_pullback (k,l,l') h j2 dy))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `k:A ring`;
      `l:B ring`; `h:A->B`;
      `\d:(B->bool)frag. curve_divisor_pushforward (l:B ring,l':C ring)
         (j1:B->C) (curve_divisor_pullback (k:A ring,l,l') (h:A->B)
                     (j2:B->C) d)`] CURVE_PIC0_MAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN
         `(\d:(B->bool)frag. curve_divisor_pushforward (l:B ring,l':C ring)
            (j1:B->C) (curve_divisor_pullback (k:A ring,l,l') (h:A->B)
                        (j2:B->C) d)) =
          curve_divisor_pushforward (l,l') j1 o
          curve_divisor_pullback (k,l,l') h j2`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `free_abelian_group {w | curve_place (k:A ring,l':C ring)
                                             ((j1:B->C) o (h:A->B)) w}` THEN
        CONJ_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
            `j2:B->C`] CURVE_DIVISOR_PULLBACK_HOMOMORPHISM) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
            `j1:B->C`] CURVE_DIVISOR_PUSHFORWARD_HOMOMORPHISM) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC];
        X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN BETA_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
          `j1:B->C`; `curve_divisor_pullback (k:A ring,l:B ring,l':C ring)
                        (h:A->B) (j2:B->C) d`]
          CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
          `j2:B->C`; `d:(B->bool)frag`] CURVE_DIVISOR_DEGREE_PULLBACK) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[INT_MUL_RZERO];
        X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN BETA_TAC THEN
        MATCH_MP_TAC(ASSUME
         `!d. d IN curve_principal_divisors (k:A ring,l':C ring)
                     ((j1:B->C) o (h:A->B))
              ==> curve_divisor_pushforward (l:B ring,l') j1 d IN
                  curve_principal_divisors (k,l) h`) THEN
        UNDISCH_TAC
         `(d:(B->bool)frag) IN
          curve_principal_divisors (k:A ring,l:B ring) (h:A->B)` THEN
        REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `u0:B` STRIP_ASSUME_TAC)) THEN
        ASM_REWRITE_TAC[] THEN EXISTS_TAC `(j2:B->C) u0` THEN
        REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC FIELD_EXTENSION_CARRIER THEN EXISTS_TAC `l:B ring` THEN
          ASM_REWRITE_TAC[];
          MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j2:B->C`; `u0:B`]
            RING_MONOMORPHISM_EQ_0) THEN
          ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM];
          X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
            `j2:B->C`; `d:(B->bool)frag`; `u0:B`; `w:C->bool`]
            CURVE_DIVISOR_PULLBACK_ORD) THEN
          ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `dy:(B->bool)frag` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset (free_abelian_group {v | curve_place (k:A ring,l:B ring)
                                          (h:A->B) v})
      (curve_principal_divisors (k,l) h INTER
       {z | curve_divisor_degree (k,l) h z = &0})
      (curve_divisor_pushforward (l,l':C ring) (j2:B->C)
        (curve_divisor_pullback (k,l,l') h (j1:B->C)
          (@d. d IN (x:(B->bool)frag->bool)))) =
    right_coset (free_abelian_group {v | curve_place (k,l) h v})
      (curve_principal_divisors (k,l) h INTER
       {z | curve_divisor_degree (k,l) h z = &0})
      (curve_divisor_pushforward (l,l') j2
        (curve_divisor_pullback (k,l,l') h j1 dx))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `k:A ring`;
      `l:B ring`; `h:A->B`;
      `\d:(B->bool)frag. curve_divisor_pushforward (l:B ring,l':C ring)
         (j2:B->C) (curve_divisor_pullback (k:A ring,l,l') (h:A->B)
                     (j1:B->C) d)`] CURVE_PIC0_MAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN
         `(\d:(B->bool)frag. curve_divisor_pushforward (l:B ring,l':C ring)
            (j2:B->C) (curve_divisor_pullback (k:A ring,l,l') (h:A->B)
                        (j1:B->C) d)) =
          curve_divisor_pushforward (l,l') j2 o
          curve_divisor_pullback (k,l,l') h j1`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `free_abelian_group {w | curve_place (k:A ring,l':C ring)
                                             ((j1:B->C) o (h:A->B)) w}` THEN
        CONJ_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
            `j1:B->C`] CURVE_DIVISOR_PULLBACK_HOMOMORPHISM) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
            `j2:B->C`] CURVE_DIVISOR_PUSHFORWARD_HOMOMORPHISM) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC];
        X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN BETA_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
          `j2:B->C`; `curve_divisor_pullback (k:A ring,l:B ring,l':C ring)
                        (h:A->B) (j1:B->C) d`]
          CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
          `j1:B->C`; `d:(B->bool)frag`] CURVE_DIVISOR_DEGREE_PULLBACK) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[INT_MUL_RZERO];
        X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN BETA_TAC THEN
        MATCH_MP_TAC(ASSUME
         `!d. d IN curve_principal_divisors (k:A ring,l':C ring)
                     ((j1:B->C) o (h:A->B))
              ==> curve_divisor_pushforward (l:B ring,l') j2 d IN
                  curve_principal_divisors (k,l) h`) THEN
        UNDISCH_TAC
         `(d:(B->bool)frag) IN
          curve_principal_divisors (k:A ring,l:B ring) (h:A->B)` THEN
        REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `u0:B` STRIP_ASSUME_TAC)) THEN
        ASM_REWRITE_TAC[] THEN EXISTS_TAC `(j1:B->C) u0` THEN
        REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC FIELD_EXTENSION_CARRIER THEN EXISTS_TAC `l:B ring` THEN
          ASM_REWRITE_TAC[];
          MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j1:B->C`; `u0:B`]
            RING_MONOMORPHISM_EQ_0) THEN
          ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM];
          X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
            `j1:B->C`; `d:(B->bool)frag`; `u0:B`; `w:C->bool`]
            CURVE_DIVISOR_PULLBACK_ORD) THEN
          ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `dx:(B->bool)frag` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o
    check (fun th -> aconv (rhs(concl th)) `x:(B->bool)frag->bool`)) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o
    check (fun th -> aconv (rhs(concl th)) `y:(B->bool)frag->bool`)) THEN
  MP_TAC(MATCH_MP (CONJUNCT1(GEN_REWRITE_RULE I
    [curve_divisorial_weil_pairing]
    (ASSUME `curve_divisorial_weil_pairing (k:A ring,l:B ring) (h:A->B) n
              (e:((B->bool)frag->bool)->((B->bool)frag->bool)->A)`)))
   (ONCE_REWRITE_RULE[CURVE_WEIL_DATUM_SYM] (ASSUME
    `curve_weil_datum (k:A ring,l:B ring) (h:A->B) n
      (dy,curve_divisor_pushforward (l,l':C ring) (j2:B->C)
           (curve_divisor_pullback (k,l,l') h (j1:B->C) dx),
       fy,algebra_norm (l,l') j2 (j1 fx))`))) THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(MATCH_MP (CONJUNCT1(GEN_REWRITE_RULE I
    [curve_divisorial_weil_pairing]
    (ASSUME `curve_divisorial_weil_pairing (k:A ring,l:B ring) (h:A->B) n
              (e:((B->bool)frag->bool)->((B->bool)frag->bool)->A)`)))
   (ASSUME
    `curve_weil_datum (k:A ring,l:B ring) (h:A->B) n
      (dx,curve_divisor_pushforward (l,l':C ring) (j1:B->C)
           (curve_divisor_pullback (k,l,l') h (j2:B->C) dy),
       fx,algebra_norm (l,l') j1 (j2 fy))`)) THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
    `n:num`;
    `curve_divisor_pullback (k:A ring,l:B ring,l':C ring) (h:A->B)
       (j1:B->C) dx`;
    `curve_divisor_pullback (k:A ring,l:B ring,l':C ring) (h:A->B)
       (j2:B->C) dy`;
    `(j1:B->C) fx`; `(j2:B->C) fy`; `dx:(B->bool)frag`;
    `curve_divisor_pushforward (l:B ring,l':C ring) (j1:B->C)
       (curve_divisor_pullback (k:A ring,l,l') (h:A->B) (j2:B->C) dy)`;
    `fx:B`; `algebra_norm (l:B ring,l':C ring) (j1:B->C) ((j2:B->C) fy)`]
    CURVE_WEIL_DATUM_PAIRING_PULLBACK_PUSHFORWARD_SEPARABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j2:B->C`;
    `n:num`;
    `curve_divisor_pullback (k:A ring,l:B ring,l':C ring) (h:A->B)
       (j2:B->C) dy`;
    `curve_divisor_pullback (k:A ring,l:B ring,l':C ring) (h:A->B)
       (j1:B->C) dx`;
    `(j2:B->C) fy`; `(j1:B->C) fx`; `dy:(B->bool)frag`;
    `curve_divisor_pushforward (l:B ring,l':C ring) (j2:B->C)
       (curve_divisor_pullback (k:A ring,l,l') (h:A->B) (j1:B->C) dx)`;
    `fy:B`; `algebra_norm (l:B ring,l':C ring) (j2:B->C) ((j1:B->C) fx)`]
    CURVE_WEIL_DATUM_PAIRING_PULLBACK_PUSHFORWARD_SEPARABLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[CURVE_WEIL_DATUM_SYM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "cong" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j1:B->C) o (h:A->B)`; `n:num`;
    `curve_divisor_pullback (k:A ring,l:B ring,l':C ring) (h:A->B)
       (j1:B->C) dx`;
    `curve_divisor_pullback (k:A ring,l:B ring,l':C ring) (h:A->B)
       (j2:B->C) dy`;
    `(j1:B->C) fx`; `(j2:B->C) fy`]
    CURVE_WEIL_DATUM_DIVISOR_EVAL_NONZERO) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
    `dy:(B->bool)frag`;
    `curve_divisor_pushforward (l:B ring,l':C ring) (j2:B->C)
       (curve_divisor_pullback (k:A ring,l,l') (h:A->B) (j1:B->C) dx)`;
    `fy:B`; `algebra_norm (l:B ring,l':C ring) (j2:B->C) ((j1:B->C) fx)`]
    CURVE_WEIL_DATUM_DIVISOR_EVAL_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC field_div_swap THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_EVAL_IN_CARRIER]);;

let CURVE_DIVISORIAL_WEIL_PAIRING_PULLBACK_PUSHFORWARD = prove
 (`!k l l' (h:A->B) (j:B->C) n e e' x y d0 x' y0.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\ curve_over (k,l) h /\
        field_extension (l,l') j /\ curve_over (k,l') (j o h) /\
        finite_extension (l,l') j /\
        (!v. curve_place (k,l) h v
             ==> nsum {w | curve_place (k,l') (j o h) w /\
                           !z. z IN ring_carrier l ==> (j z IN w <=> z IN v)}
                      (\w. ramification_index
                            (subring_generated l v,subring_generated l' w) j
                            {y | y IN w /\
                                 (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                           curve_place_degree (k,l') (j o h) w) =
                 extension_degree (l,l') j * curve_place_degree (k,l) h v) /\
        (!d. d IN curve_principal_divisors (k,l') (j o h)
             ==> curve_divisor_pushforward (l,l') j d IN
                 curve_principal_divisors (k,l) h) /\
        ~(n = 0) /\
        curve_divisorial_weil_pairing (k,l') (j o h) n e' /\
        curve_divisorial_weil_pairing (k,l) h n e /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        y IN group_carrier(curve_pic0 (k,l') (j o h)) /\
        group_pow (curve_pic0 (k,l') (j o h)) y n =
        group_id(curve_pic0 (k,l') (j o h)) /\
        d0 IN group_carrier(free_abelian_group {v | curve_place (k,l) h v}) /\
        curve_divisor_degree (k,l) h d0 = &0 /\
        right_coset (free_abelian_group {v | curve_place (k,l) h v})
         (curve_principal_divisors (k,l) h INTER
          {z | curve_divisor_degree (k,l) h z = &0}) d0 = x /\
        x' = right_coset
              (free_abelian_group {w | curve_place (k,l') (j o h) w})
              (curve_principal_divisors (k,l') (j o h) INTER
               {z | curve_divisor_degree (k,l') (j o h) z = &0})
              (curve_divisor_pullback (k,l,l') h j d0) /\
        group_pow (curve_pic0 (k,l') (j o h)) x' n =
        group_id(curve_pic0 (k,l') (j o h)) /\
        y0 = right_coset (free_abelian_group {v | curve_place (k,l) h v})
              (curve_principal_divisors (k,l) h INTER
               {z | curve_divisor_degree (k,l) h z = &0})
              (curve_divisor_pushforward (l,l') j (@d. d IN y)) /\
        group_pow (curve_pic0 (k,l) h) y0 n = group_id(curve_pic0 (k,l) h)
        ==> e' x' y = e x y0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `field (l:B ring) /\ field (l':C ring)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `field_extension (l:B ring,l':C ring) (j:B->C)`) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_extension (l:B ring,l':C ring) (j:B->C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k:A ring,l':C ring) ((j:B->C) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `separable_extension (l:B ring,l':C ring) (j:B->C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_OVER_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`]
    CURVE_OVER_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!v:B->bool. curve_place (k:A ring,l:B ring) (h:A->B) v
                 ==> curve_place_degree (k,l) h v = 1) /\
    (!w:C->bool. curve_place (k:A ring,l':C ring) ((j:B->C) o h) w
                 ==> curve_place_degree (k,l') (j o h) w = 1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:B->bool. v IN frag_support (d0:(B->bool)frag)
                ==> curve_place (k:A ring,l:B ring) (h:A->B) v`
  (LABEL_TAC "d0pl") THENL
   [MP_TAC(ASSUME `(d0:(B->bool)frag) IN group_carrier
      (free_abelian_group {v | curve_place (k:A ring,l:B ring) (h:A->B) v})`)
    THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(CONJUNCT2(GEN_REWRITE_RULE I [curve_divisorial_weil_pairing]
    (ASSUME `curve_divisorial_weil_pairing (k:A ring,l':C ring)
              ((j:B->C) o (h:A->B)) n
              (e':((C->bool)frag->bool)->((C->bool)frag->bool)->A)`))) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`y:(C->bool)frag->bool`;
    `{w | curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) w /\
          {x | x IN ring_carrier (l:B ring) /\ j x IN w} IN
          frag_support (d0:(B->bool)frag)}`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `UNIONS (IMAGE (\v:B->bool.
        {w | curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) w /\
             !x. x IN ring_carrier (l:B ring) ==> (j x IN w <=> x IN v)})
        (frag_support (d0:(B->bool)frag)))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE] THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_FRAG_SUPPORT] THEN
      X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC CURVE_PLACE_RESTRICT_FIBER_FINITE THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
      EXISTS_TAC `{x | x IN ring_carrier (l:B ring) /\ (j:B->C) x IN w}` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:(C->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "c2av" o REWRITE_RULE[IN_ELIM_THM])))))) THEN
  SUBGOAL_THEN
   `!w:C->bool. w IN frag_support (c2:(C->bool)frag)
                ==> curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) w`
  (LABEL_TAC "c2pl") THENL
   [MP_TAC(ASSUME `(c2:(C->bool)frag) IN group_carrier
      (free_abelian_group {w | curve_place (k:A ring,l':C ring)
                                 ((j:B->C) o (h:A->B)) w})`)
    THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `x:(B->bool)frag->bool`; `d0:(B->bool)frag`]
    CURVE_PIC0_TORSION_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `n:num`;
                 `y:(C->bool)frag->bool`; `c2:(C->bool)frag`]
    CURVE_PIC0_TORSION_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f2:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `curve_divisor_pullback (k:A ring,l:B ring,l':C ring) (h:A->B) (j:B->C)
      d0 IN group_carrier
             (free_abelian_group {w | curve_place (k,l') (j o h) w}) /\
    curve_divisor_pushforward (l,l') j c2 IN
      group_carrier(free_abelian_group {v | curve_place (k,l) h v})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CURVE_DIVISOR_PULLBACK; CURVE_DIVISOR_PUSHFORWARD_DIVISOR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!w:C->bool. w IN frag_support
                   (curve_divisor_pullback (k:A ring,l:B ring,l':C ring)
                     (h:A->B) (j:B->C) d0)
                 ==> curve_place (k,l') (j o h) w) /\
    (!v:B->bool. v IN frag_support (curve_divisor_pushforward (l,l') j c2)
                 ==> curve_place (k,l) h v)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_weil_datum (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) n
      (curve_divisor_pullback (k,l,l') h j d0,c2,j f0,f2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[curve_weil_datum] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC FIELD_EXTENSION_CARRIER THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `f0:B`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                     `j:B->C`; `frag_cmul (&(n:num)) (d0:(B->bool)frag)`;
                     `f0:B`; `w:C->bool`] CURVE_DIVISOR_PULLBACK_ORD) THEN
      ASM_SIMP_TAC[DEST_FRAG_CMUL; CURVE_DIVISOR_PULLBACK_LINEAR] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ASM_SIMP_TAC[];
      X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(w:C->bool) IN frag_support (c2:(C->bool)frag)` THENL
       [DISJ1_TAC;
        DISJ2_TAC THEN POP_ASSUM MP_TAC THEN
        REWRITE_TAC[frag_support; IN_ELIM_THM] THEN MESON_TAC[]] THEN
      SUBGOAL_THEN
       `dest_frag (d0:(B->bool)frag)
          {x | x IN ring_carrier (l:B ring) /\ (j:B->C) x IN w} = &0`
      ASSUME_TAC THENL
       [USE_THEN "c2av" (fun th -> MP_TAC(MP (SPEC `w:C->bool` th)
          (ASSUME `(w:C->bool) IN frag_support (c2:(C->bool)frag)`))) THEN
        ASM_REWRITE_TAC[frag_support; IN_ELIM_THM] THEN MESON_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                     `j:B->C`; `d0:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `w:C->bool` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[INT_MUL_RZERO];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_weil_datum (k:A ring,l:B ring) (h:A->B) n
      (d0,curve_divisor_pushforward (l,l':C ring) (j:B->C) c2,f0,
       algebra_norm (l,l') j f2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[curve_weil_datum] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
      ASM_SIMP_TAC[ALGEBRA_NORM_EQ_0];
      ASM_SIMP_TAC[];
      X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                     `j:B->C`; `f2:C`;
                     `frag_cmul (&(n:num)) (c2:(C->bool)frag)`]
        CURVE_DIVISOR_PUSHFORWARD_NORM) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CMUL; DEST_FRAG_CMUL]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `v:B->bool` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_LINEAR; DEST_FRAG_CMUL] THEN
      BETA_TAC THEN DISCH_THEN(ACCEPT_TAC o SYM);
      X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
      ASM_CASES_TAC
       `(v:B->bool) IN frag_support
          (curve_divisor_pushforward (l,l':C ring) (j:B->C)
            (c2:(C->bool)frag))` THENL
       [DISJ1_TAC;
        DISJ2_TAC THEN POP_ASSUM MP_TAC THEN
        REWRITE_TAC[frag_support; IN_ELIM_THM] THEN MESON_TAC[]] THEN
      MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `c2:(C->bool)frag`]
        CURVE_DIVISOR_PUSHFORWARD_SUPPORT) THEN
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `v:B->bool`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:C->bool`
        (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
      USE_THEN "c2av" (fun th -> MP_TAC(MP (SPEC `w:C->bool` th)
        (ASSUME `(w:C->bool) IN frag_support (c2:(C->bool)frag)`))) THEN
      SUBGOAL_THEN
       `curve_place (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) w`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[frag_support; IN_ELIM_THM] THEN MESON_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP (CONJUNCT1(GEN_REWRITE_RULE I
    [curve_divisorial_weil_pairing]
    (ASSUME `curve_divisorial_weil_pairing (k:A ring,l':C ring)
              ((j:B->C) o (h:A->B)) n
              (e':((C->bool)frag->bool)->((C->bool)frag->bool)->A)`)))
   (ASSUME `curve_weil_datum (k:A ring,l':C ring) ((j:B->C) o (h:A->B)) n
      (curve_divisor_pullback (k,l,l') h j d0,c2,j f0,f2)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `right_coset (free_abelian_group {v | curve_place (k:A ring,l:B ring)
                                          (h:A->B) v})
      (curve_principal_divisors (k,l) h INTER
       {z | curve_divisor_degree (k,l) h z = &0})
      (curve_divisor_pushforward (l,l':C ring) (j:B->C)
        (@d. d IN (y:(C->bool)frag->bool))) =
    right_coset (free_abelian_group {v | curve_place (k,l) h v})
      (curve_principal_divisors (k,l) h INTER
       {z | curve_divisor_degree (k,l) h z = &0})
      (curve_divisor_pushforward (l,l') j c2)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
                   `j:B->C`] CURVE_PIC0_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `c2:(C->bool)frag` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(MATCH_MP (CONJUNCT1(GEN_REWRITE_RULE I
    [curve_divisorial_weil_pairing]
    (ASSUME `curve_divisorial_weil_pairing (k:A ring,l:B ring) (h:A->B) n
              (e:((B->bool)frag->bool)->((B->bool)frag->bool)->A)`)))
   (ASSUME `curve_weil_datum (k:A ring,l:B ring) (h:A->B) n
      (d0,curve_divisor_pushforward (l,l':C ring) (j:B->C) c2,f0,
       algebra_norm (l,l') j f2)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `n:num`;
                 `curve_divisor_pullback (k:A ring,l:B ring,l':C ring)
                    (h:A->B) (j:B->C) d0`;
                 `c2:(C->bool)frag`; `(j:B->C) f0`; `f2:C`;
                 `d0:(B->bool)frag`;
                 `curve_divisor_pushforward (l:B ring,l':C ring) (j:B->C) c2`;
                 `f0:B`; `algebra_norm (l:B ring,l':C ring) (j:B->C) f2`]
    CURVE_WEIL_DATUM_PAIRING_PULLBACK_PUSHFORWARD_SEPARABLE) THEN
  ASM_REWRITE_TAC[]);;
