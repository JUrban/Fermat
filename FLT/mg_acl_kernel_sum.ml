(* ========================================================================= *)
(* Approximations of a function with a power series expansion, modulo a      *)
(* nonzero element of a valuation ring of rank one, and the coordinates of a *)
(* sum in the kernel of the reduction of J_0(N).                             *)
(*                                                                           *)
(* Setting: k a field, v a valuation subring with maximal ideal m, of rank   *)
(* one (every nonzero element of k divides in v a power of every element of  *)
(* m), d a subring of k inside v (the coefficients), ts a finite set, ot a   *)
(* ring of functions ts -> k with values in v that holds the constants of d, *)
(* c a nonzero element of v. Call a function y : ts -> k APPROXIMABLE when   *)
(* some f in ot has y t - f t in c v for every t of ts.                      *)
(*                                                                           *)
(*  - VALUATION_SUBRING_FINITE_POW_DIV: one exponent serves a finite subset  *)
(*    of m: c divides in v the n-th power of each of its elements.           *)
(*  - POLY_EVALUATE_SUBRING_GENERATED_EXTEND: the value in the ring v of a   *)
(*    polynomial at a tuple from v is its value in k (poly_extend from any   *)
(*    subring that holds the coefficients).                                  *)
(*  - POWSER_EXPANSION_APPROXIMABLE: if yc t has, for every t, the expansion *)
(*    p (a series over d in the finitely many variables s) at the tuple      *)
(*    (ya i t), i in s, of elements of m, and every ya i is approximable,    *)
(*    then yc is approximable. Proof: one degree n serves all t (the entries *)
(*    are finitely many elements of m; the error of degree n is the (n+1)-th *)
(*    power of an entry times an element of v, by                            *)
(*    VALUATION_SUBRING_POWSER_EXPANSION_BOUND); the part of p of degree     *)
(*    <= n, a polynomial over d, at the approximants of the ya i is an       *)
(*    element of ot, and its values are congruent modulo c v to the values   *)
(*    at the ya i t (POLY_EVALUATE_CONGRUENT_IDEAL). No composition of       *)
(*    series is used, and v need not be complete.                            *)
(*  - JZERO_KERNEL_SUM_APPROXIMABLE: the instance for coordinates x i,       *)
(*    i in s, on the kernel of a map red on J_0(N) with values in m, whose   *)
(*    sum has the expansions La i over the ring of inertia of a place over   *)
(*    p in two copies of the variables: if the coordinates of pa t and of    *)
(*    pb t are approximable, so are those of pa t + pb t.                    *)
(* ========================================================================= *)

let mg_acl_kernel_sum_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_pa_defs.ml";;
type_invention_error := false;;
needs "FLT/flatcoords.ml";;
type_invention_error := false;;
needs "FLT/mg_powser_expansion.ml";;
type_invention_error := false;;
needs "FLT/mg_abv_exists.ml";;
type_invention_error := mg_acl_kernel_sum_saved_tie;;

let mg_acl_kernel_sum_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* In a valuation ring of rank one, one exponent serves a finite set of      *)
(* elements of the maximal ideal.                                            *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_FINITE_POW_DIV = prove
 (`!(k:A ring) v m c.
        v subring_of k /\ m SUBSET v /\ c IN ring_carrier k /\
        (!y. y IN m ==> ?n. ring_div k (ring_pow k y n) c IN v)
        ==> !s. FINITE s /\ s SUBSET m
                ==> ?n. !a. a IN s ==> ring_div k (ring_pow k a n) c IN v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "arch")))) THEN
  SUBGOAL_THEN `!x:A. x IN v ==> x IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN m ==> x IN v` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:A) n n'.
        x IN v /\ ring_div k (ring_pow k x n) c IN v
        ==> ring_div k (ring_pow k x (n + n')) c IN v /\
            ring_div k (ring_pow k x (n' + n)) c IN v`
  (LABEL_TAC "mono") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_pow k (x:A) (n' + n) = ring_pow k x (n + n')`
    SUBST1_TAC THENL [AP_TERM_TAC THEN ARITH_TAC; REWRITE_TAC[]] THEN
    UNDISCH_TAC `ring_div k (ring_pow k (x:A) n) c IN v` THEN
    REWRITE_TAC[ring_div] THEN ASM_SIMP_TAC[RING_POW_ADD] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `ring_pow k (x:A) n`; `ring_pow k (x:A) n'`;
      `ring_inv k (c:A)`]
     (RING_RULE
       `!r (a:A) b e.
            a IN ring_carrier r /\ b IN ring_carrier r /\
            e IN ring_carrier r
            ==> ring_mul r (ring_mul r a b) e =
                ring_mul r b (ring_mul r a e)`)) THEN
    ASM_SIMP_TAC[RING_POW; RING_INV] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_SIMP_TAC[IN_SUBRING_POW];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; INSERT_SUBSET; FORALL_IN_INSERT; SUBSET] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n1:num`) THEN
  USE_THEN "arch" (MP_TAC o SPEC `a:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `n2:num`) THEN
  EXISTS_TAC `n1 + n2:num` THEN CONJ_TAC THENL
   [USE_THEN "mono" (MP_TAC o SPECL [`a:A`; `n2:num`; `n1:num`]) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    USE_THEN "mono" (MP_TAC o SPECL [`b:A`; `n1:num`; `n2:num`]) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The value of a polynomial at a tuple from a subring v, computed in the    *)
(* ring v, is its value in k; there the coefficients may be read in any      *)
(* subring (poly_extend does not depend on the smaller ring).                *)
(* ------------------------------------------------------------------------- *)

let POLY_EVALUATE_SUBRING_GENERATED_EXTEND = prove
 (`!(k:A ring) v d (s:V->bool) q y.
        v subring_of k /\
        q IN ring_carrier(poly_ring (subring_generated k v) s) /\
        (!i. i IN s ==> y i IN v)
        ==> poly_evaluate (subring_generated k v) q y =
            poly_extend (subring_generated k d,k) (\x. x) y q`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[poly_evaluate; POLY_EXTEND_FROM_SUBRING_GENERATED;
              GSYM I_DEF] THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated k v,k) (I:A->A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated k (v:A->bool)`; `subring_generated k (v:A->bool)`;
    `k:A ring`; `I:A->A`; `s:V->bool`; `y:V->A`; `I:A->A`;
    `q:(V->num)->A`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_I; CARRIER_SUBRING_GENERATED_SUBRING;
               SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[I_THM; I_O_ID; POLY_EXTEND_FROM_SUBRING_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* The approximation lemma. A function yc on ts that has at every t the      *)
(* expansion p at the tuple (ya i t), i in s, of elements of m, is           *)
(* approximable when the ya i are.                                           *)
(* ------------------------------------------------------------------------- *)

let POWSER_EXPANSION_APPROXIMABLE = prove
 (`!(k:A ring) v m d (s:V->bool) (ts:U->bool) ot c (ya:V->U->A)
    (yc:U->A) p.
        valuation_subring k v /\
        maximal_ideal (subring_generated k v) m /\
        (!x y. x IN ring_carrier k /\ ~(x = ring_0 k) /\ y IN m
               ==> ?n. ring_div k (ring_pow k y n) x IN v) /\
        d subring_of k /\ d SUBSET v /\
        FINITE s /\ ~(s = {}) /\ FINITE ts /\
        ot subring_of product_ring ts (\t. k) /\
        (!e. e IN d ==> RESTRICTION ts (\t. e) IN ot) /\
        (!f t. f IN ot /\ t IN ts ==> f t IN v) /\
        c IN v /\ ~(c = ring_0 k) /\
        p IN ring_carrier(powser_ring (subring_generated k d) s) /\
        (!i t. i IN s /\ t IN ts ==> ya i t IN m) /\
        (!t. t IN ts
             ==> powser_expansion (subring_generated k v) s
                  {(\i. ya i t)} (\x. yc t) p) /\
        (!i. i IN s
             ==> ?f. f IN ot /\
                     !t. t IN ts
                         ==> ?z. z IN v /\
                                 ring_sub k (ya i t) (f t) = ring_mul k c z)
        ==> ?f. f IN ot /\
                !t. t IN ts
                    ==> ?z. z IN v /\
                            ring_sub k (yc t) (f t) = ring_mul k c z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["val"; "max"; "arch"; "dsub"; "dv"; "fins"; "sne"; "fint"; "ot";
           "cst"; "otv"; "cv"; "cnz"; "pd"; "yam"; "exp"; "app"]
          (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_GENERATED_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!a:A. a IN v ==> a IN ring_carrier k) /\ (!a:A. a IN m ==> a IN v) /\
    (!a:A. a IN d ==> a IN v) /\
    ring_carrier(subring_generated k (d:A->bool)) = d`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(v:A->bool) subring_of k` THEN
      REWRITE_TAC[subring_of; SUBSET] THEN MESON_TAC[];
      UNDISCH_TAC `(m:A->bool) SUBSET v` THEN REWRITE_TAC[SUBSET];
      USE_THEN "dv" MP_TAC THEN REWRITE_TAC[SUBSET];
      MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "app" (MP_TAC o
    GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `fa:V->U->A` (LABEL_TAC "fa")) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `c:A`]
    VALUATION_SUBRING_FINITE_POW_DIV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    USE_THEN "arch" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `IMAGE (\z:V#U. (ya:V->U->A) (FST z) (SND z)) (s CROSS ts)`) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
              FST; SND] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:num` (LABEL_TAC "deg")) THEN
  ABBREV_TAC
   `q = powser_trunc (subring_generated k (d:A->bool)) n0
                     (p:(V->num)->A)` THEN
  SUBGOAL_THEN
   `powser_trunc (subring_generated k (v:A->bool)) n0 (p:(V->num)->A) = q`
  (LABEL_TAC "qeq") THENL
   [EXPAND_TAC "q" THEN
    REWRITE_TAC[powser_trunc; CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(q:(V->num)->A) IN ring_carrier(poly_ring (subring_generated k d) s)`
  (LABEL_TAC "qd") THENL
   [MP_TAC(ISPECL
     [`subring_generated k (d:A->bool)`; `n0:num`; `p:(V->num)->A`;
      `s:V->bool`] POWSER_TRUNC_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(p:(V->num)->A) IN ring_carrier(powser_ring (subring_generated k v) s)`
  (LABEL_TAC "pv") THENL
   [USE_THEN "pd" MP_TAC THEN
    REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM;
                CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(q:(V->num)->A) IN ring_carrier(poly_ring (subring_generated k v) s)`
  (LABEL_TAC "qv") THENL
   [MP_TAC(ISPECL
     [`subring_generated k (v:A->bool)`; `n0:num`; `p:(V->num)->A`;
      `s:V->bool`] POWSER_TRUNC_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION ts
     (\t:U. poly_extend (subring_generated k (d:A->bool),k) (\x:A. x)
                        (\i:V. (fa:V->U->A) i t) q) IN ot`
  (LABEL_TAC "G") THENL
   [MP_TAC(ISPECL
     [`subring_generated k (d:A->bool)`; `k:A ring`; `\x:A. x`;
      `ts:U->bool`; `ot:(U->A)->bool`; `fa:V->U->A`; `s:V->bool`;
      `q:(V->num)->A`] POLY_EXTEND_PRODUCT_RING_SUBRING_GENERATED) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INCLUSION;
                 CARRIER_SUBRING_GENERATED_SUBRING; SUBRING_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ideal_generated (subring_generated k v) {c} <=>
          ?z. z IN v /\ x = ring_mul k c z`
  (LABEL_TAC "jc") THENL
   [X_GEN_TAC `x:A` THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM; ring_divides;
                 CONJUNCT2 SUBRING_GENERATED] THEN
    EQ_TAC THENL
     [MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[];
        EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  EXISTS_TAC
   `RESTRICTION ts
     (\t:U. poly_extend (subring_generated k (d:A->bool),k) (\x:A. x)
                        (\i:V. (fa:V->U->A) i t) q)` THEN
  CONJ_TAC THENL [USE_THEN "G" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `t:U` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN
   `!i:V. i IN s ==> (ya:V->U->A) i t IN v /\ (fa:V->U->A) i t IN v`
  (LABEL_TAC "vals") THENL
   [X_GEN_TAC `i:V` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "yam" (MP_TAC o SPECL [`i:V`; `t:U`]) THEN ASM_SIMP_TAC[];
      USE_THEN "otv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "fa" (MP_TAC o SPEC `i:V`) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(yc:U->A) t IN v` ASSUME_TAC THENL
   [USE_THEN "exp" (MP_TAC o SPEC `t:U`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [powser_expansion] THEN
    DISCH_THEN(MP_TAC o SPEC `\i:V. (ya:V->U->A) i t` o
      CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_SING] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `s:V->bool`; `{(\i:V. (ya:V->U->A) i t)}`;
    `\x:V->A. (yc:U->A) t`; `p:(V->num)->A`; `\i:V. (ya:V->U->A) i t`;
    `n0:num`] VALUATION_SUBRING_POWSER_EXPANSION_BOUND) THEN
  ASM_SIMP_TAC[IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:V` (X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`subring_generated k (v:A->bool)`; `s:V->bool`;
    `ideal_generated (subring_generated k (v:A->bool)) {c:A}`;
    `q:(V->num)->A`; `\i:V. (ya:V->U->A) i t`; `\i:V. (fa:V->U->A) i t`]
   POLY_EVALUATE_CONGRUENT_IDEAL) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; RING_SUB_SUBRING_GENERATED] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    USE_THEN "fa" (MP_TAC o SPEC `i:V`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z2:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `d:A->bool`; `s:V->bool`; `q:(V->num)->A`;
    `\i:V. (fa:V->U->A) i t`] POLY_EVALUATE_SUBRING_GENERATED_EXTEND) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`subring_generated k (v:A->bool)`; `q:(V->num)->A`;
    `\i:V. (ya:V->U->A) i t`] POLY_EVALUATE) THEN
  MP_TAC(ISPECL
   [`subring_generated k (v:A->bool)`; `q:(V->num)->A`;
    `\i:V. (fa:V->U->A) i t`] POLY_EVALUATE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(ya:V->U->A) j t IN v /\
    ring_div k (ring_pow k ((ya:V->U->A) j t) n0) c IN v`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC
   `ring_add k
     (ring_mul k (ring_div k (ring_pow k ((ya:V->U->A) j t) n0) c)
                 (ring_mul k (ya j t) e)) z2` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL]; ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  MATCH_MP_TAC(RING_RULE
   `!r (u0:A) b0 w0 c0 ci an a0 e0 z0.
        u0 IN ring_carrier r /\ b0 IN ring_carrier r /\
        w0 IN ring_carrier r /\ c0 IN ring_carrier r /\
        ci IN ring_carrier r /\ an IN ring_carrier r /\
        a0 IN ring_carrier r /\ e0 IN ring_carrier r /\
        z0 IN ring_carrier r /\
        ring_mul r c0 ci = ring_1 r /\
        ring_sub r u0 b0 = ring_mul r (ring_mul r an a0) e0 /\
        ring_sub r b0 w0 = ring_mul r c0 z0
        ==> ring_sub r u0 w0 =
            ring_mul r c0
             (ring_add r (ring_mul r (ring_mul r an ci)
                                     (ring_mul r a0 e0)) z0)`) THEN
  EXISTS_TAC
   `poly_evaluate (subring_generated k (v:A->bool)) (q:(V->num)->A)
                  (\i:V. (ya:V->U->A) i t)` THEN
  ASM_SIMP_TAC[RING_POW; RING_INV; FIELD_MUL_RINV; RING_POW_ADD;
               RING_POW_1]);;

(* ------------------------------------------------------------------------- *)
(* The instance: coordinates x i, i in s, on the kernel of a map red on      *)
(* J_0(N) with values in m, whose sum has the expansions La i (series over   *)
(* the ring of inertia of the place in two copies of the variables). If the  *)
(* coordinates of pa t and of pb t are approximable, so are those of the sum *)
(* pa t + pb t. The series La i is taken at the tuple that holds the         *)
(* coordinates of pa t in the first copy and those of pb t in the second.    *)
(* ------------------------------------------------------------------------- *)

let JZERO_KERNEL_SUM_APPROXIMABLE = prove
 (`!(k:B ring) (h:real->B) N p v m red (s:num->bool) x La
   (ts:U->bool) ot c pa pb.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     prime p /\ valuation_lies_over k (v,m) p /\
     (FINITE s) /\
      (!i P. i IN s /\
             P IN group_carrier(jzero k h N) /\
             red P =
             group_id(jzero_c (quotient_ring (subring_generated k v) m) N)
             ==> x i P IN m) /\
      ((!i. i IN s
            ==> La i IN
                ring_carrier
                 (powser_ring
                   (subring_generated k
                     (v INTER
                      fixed_field k
                       (group_carrier
                         (inertia_group(rational_field,k) h
                            (subring_generated k v) m))))
                   {w:num#num | FST w < 2 /\ SND w IN s}) /\
                La i monomial_1 = ring_0 k) /\
       (!i P Q.
           i IN s /\
           P IN group_carrier(jzero k h N) /\
           red P =
           group_id(jzero_c (quotient_ring (subring_generated k v) m) N) /\
           Q IN group_carrier(jzero k h N) /\
           red Q =
           group_id(jzero_c (quotient_ring (subring_generated k v) m) N)
           ==> powser_expansion (subring_generated k v)
                {w:num#num | FST w < 2 /\ SND w IN s}
                {(\w. if FST w = 0 then x (SND w) P else x (SND w) Q)}
                (\t. x i (group_mul (jzero k h N) P Q))
                (La i))) /\
     FINITE ts /\
     ot subring_of product_ring ts (\t. k) /\
     (!e. e IN v INTER
               fixed_field k
                (group_carrier
                  (inertia_group(rational_field,k) h
                     (subring_generated k v) m))
          ==> RESTRICTION ts (\t. e) IN ot) /\
     (!f t. f IN ot /\ t IN ts ==> f t IN v) /\
     c IN v /\ ~(c = ring_0 k) /\
     (!t. t IN ts
          ==> pa t IN group_carrier(jzero k h N) /\
              red (pa t) =
              group_id
               (jzero_c (quotient_ring (subring_generated k v) m) N) /\
              pb t IN group_carrier(jzero k h N) /\
              red (pb t) =
              group_id
               (jzero_c (quotient_ring (subring_generated k v) m) N)) /\
     (!i. i IN s
          ==> ?f. f IN ot /\
                  !t. t IN ts
                      ==> ?z. z IN v /\
                              ring_sub k (x i (pa t)) (f t) =
                              ring_mul k c z) /\
     (!i. i IN s
          ==> ?f. f IN ot /\
                  !t. t IN ts
                      ==> ?z. z IN v /\
                              ring_sub k (x i (pb t)) (f t) =
                              ring_mul k c z)
     ==> !i. i IN s
             ==> ?f. f IN ot /\
                     !t. t IN ts
                         ==> ?z. z IN v /\
                                 ring_sub k
                                  (x i (group_mul (jzero k h N)
                                          (pa t) (pb t)))
                                  (f t) =
                                 ring_mul k c z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["ac"; "alg"; "pr"; "vlo"; "fins"; "a3"; "la"; "a6"; "fint";
           "ot"; "cst"; "otv"; "cv"; "cnz"; "pab"; "appa"; "appb"]
          (CONJUNCTS th))) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  USE_THEN "vlo" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`]
    RATIONAL_ALGEBRAIC_EXTENSION_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`; `p:num`]
    VALUATION_LIES_OVER_RANK_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "arch") THEN
  SUBGOAL_THEN
   `(v INTER
     fixed_field k
      (group_carrier
        (inertia_group(rational_field,k) (h:real->B)
           (subring_generated k v) m))) subring_of k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_INTER THEN CONJ_TAC THENL
     [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    MATCH_MP_TAC SUBFIELD_IMP_SUBRING_OF THEN
    MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_AUTOMORPHISM_IMP_ENDOMORPHISM THEN
    MATCH_MP_TAC(ISPECL
     [`h:real->B`; `f:B->B`; `rational_field`; `k:B ring`]
     GALOIS_GROUP_RING_AUTOMORPHISM) THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[inertia_group] THEN
    MATCH_MP_TAC(SET_RULE
     `(s:A->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
    REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {w:num#num | FST w < 2 /\ SND w IN s} /\
    ~({w:num#num | FST w < 2 /\ SND w IN s} = {})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `{w:num#num | FST w < 2 /\ SND w IN s} = {n | n < 2} CROSS s`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
                    FST; SND];
        ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT]];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `(0,i:num)` THEN ASM_REWRITE_TAC[FST; SND] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `v:B->bool`; `m:B->bool`;
    `v INTER
     fixed_field k
      (group_carrier
        (inertia_group(rational_field,k) (h:real->B)
           (subring_generated k v) m))`;
    `{w:num#num | FST w < 2 /\ SND w IN s}`;
    `ts:U->bool`; `ot:(U->B)->bool`; `c:B`;
    `\(w:num#num) (t:U).
        if FST w = 0
        then (x:num->
                (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->B)
               (SND w) (pa t)
        else x (SND w)
               ((pb:U->
                 ((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)
                t)`;
    `\t:U. (x:num->
              (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->B)
             i (group_mul (jzero (k:B ring) h N) (pa t) (pb t))`;
    `(La:num->(num#num->num)->B) i`]
   POWSER_EXPANSION_APPROXIMABLE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[INTER_SUBSET] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "la" (MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`w:num#num`; `t:U`] THEN STRIP_TAC THEN
      USE_THEN "pab" (MP_TAC o SPEC `t:U`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN COND_CASES_TAC THEN
      USE_THEN "a3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `t:U` THEN DISCH_TAC THEN
      USE_THEN "pab" (MP_TAC o SPEC `t:U`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN USE_THEN "a6" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `w:num#num` THEN
      STRIP_TAC THEN ASM_CASES_TAC `FST (w:num#num) = 0` THEN
      ASM_REWRITE_TAC[] THENL
       [USE_THEN "appa" MATCH_MP_TAC; USE_THEN "appb" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_acl_kernel_sum_saved_interface;;
type_invention_error := mg_acl_kernel_sum_saved_tie;;
