(* ========================================================================= *)
(* MODULARITY LIFTING ON RINGS OF TRACES: THE TYPE OF A LIFT ALONG MAPS, FOR *)
(* CONJUGATES AND FOR THE TRACE ALGEBRA OF TWO LIFTS WITH LINES.             *)
(*                                                                           *)
(* The definitions are those of FLT/ml_rt_defs.ml. One more:                 *)
(*   ml_hecke_pairing k (l,pl) (Th,hT,pT) (Mo,eT) Bp piT                     *)
(*       a point of a Hecke ring and a perfect self-adjoint pairing of its   *)
(*       module: the clauses of ml_hecke_point without the eigenspace and    *)
(*       the ranks (ML_HECKE_POINT_PAIRING). It is what the lower of two     *)
(*       levels has.                                                         *)
(*                                                                           *)
(* The lemmas on ml_lift_type:                                               *)
(*   ML_LIFT_TYPE_FORGET_LINES   a lift of a type has the type in which      *)
(*       nothing is asked at the primes with a line;                         *)
(*   ML_LIFT_LINES_OF_PLACES     the frame of the types with lines (at every *)
(*       place over a prime t with a line the determinant of r at a          *)
(*       Frobenius element is not the square of zl t) from the same at one   *)
(*       place over every t;                                                 *)
(*   ML_LIFT_TYPE_PAIR_LINES     two lifts of one type over finite local     *)
(*       l-algebras give a lift of that type over their trace algebra, for   *)
(*       the types with lines under that frame (ML_LIFT_TYPE_PAIR and        *)
(*       TRACE_PAIR_ALGEBRA_LINE of FLT/tracelifts_line.ml);                 *)
(*   ML_LIFT_TYPE_BASE_CHANGE    the type passes along a ring homomorphism   *)
(*       that is compatible with the residue maps;                           *)
(*   ML_LIFT_TYPE_EQUIV          the type passes to a conjugate that reduces *)
(*       to r;                                                               *)
(*   ML_LIFT_TYPE_CHAIN          the type at a level of two chains of primes *)
(*       with its clauses written out on the indices;                        *)
(*   ML_LIFT_TYPE_UNRAMIFIED_INSERT, ML_LIFT_TYPE_UNRAMIFIED_LINE            *)
(*       a lift that is unramified at a prime without a condition, or with a *)
(*       line, has the type without that prime;                              *)
(*   ML_LIFT_TYPE_AT_P           the condition at p exchanged for another    *)
(*       that holds;                                                         *)
(*   ML_LIFT_TYPE_LINE_OF_UNRAMIFIED   a lift over a complete local ring of  *)
(*       a type at which the prime t is unramified has the type with a line  *)
(*       at t, when zl t is a simple root of the characteristic polynomial   *)
(*       of r at a Frobenius element at t.                                   *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the overloading interface at its end.                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 11 theorems of this file are kept.  *)

let ml_rt_types_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* ml_lift_type, ml_hecke_point, ML_LIFT_TYPE_PAIR; in its closure the base
   change theorems and the theorems on conjugates of FLT/galrep.ml,
   galrepcond.ml, flatrep.ml, ml_rt_type2.ml, tracelifts.ml *)
needs "FLT/ml_rt_defs.ml";;
type_invention_error := false;;
(* TRACE_PAIR_ALGEBRA_LINE, GALOIS_REP_FROBENIUS_PLACES,
   ML_GALOIS_REP_LINE_AT_EQUIV, ML_GALOIS_REP_LINE_AT_OF_UNRAMIFIED,
   RESIDUE_MAP_QUADRATIC_ROOT_LIFT, RING_QUADRATIC_ROOT_OTHER *)
needs "FLT/tracelifts_line.ml";;
type_invention_error := true;;

let ml_rt_types_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* A POINT OF A HECKE RING WITH ITS PAIRING.                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The clauses of a point of a Hecke datum that the lower level of two       *)
(* levels has: a homomorphism piT of Th onto l over l and over k with        *)
(* nonzero congruence ideal, and a perfect pairing Bp of Mo over l for which *)
(* Th is self-adjoint. A point with its pairing in the sense of              *)
(* ml_hecke_point is this together with a nonzero eigenspace and the         *)
(* inequality of the ranks (ML_HECKE_POINT_PAIRING).                         *)
(* ------------------------------------------------------------------------- *)

let ml_hecke_pairing = new_definition
 `ml_hecke_pairing (k:K ring) (l:L ring,pl:L->K) (Th:T ring,hT:L->T,pT:T->K)
                   (Mo:X group,eT:T->X->X) (Bp:X->X->L) (piT:T->L) <=>
        ring_homomorphism(Th,l) piT /\
        (!c. c IN ring_carrier l ==> piT(hT c) = c) /\
        (!t. t IN ring_carrier Th ==> pl(piT t) = pT t) /\
        ~(IMAGE piT
            {a | a IN ring_carrier Th /\
                 !b. b IN ring_kernel(Th,l) piT
                     ==> ring_mul Th a b = ring_0 Th} = {ring_0 l}) /\
        (!x. x IN group_carrier Mo
             ==> module_homomorphism l
                   ((Mo,\c x. eT (hT c) x),ring_module l) (Bp x)) /\
        (!y. y IN group_carrier Mo
             ==> module_homomorphism l
                   ((Mo,\c x. eT (hT c) x),ring_module l) (\x. Bp x y)) /\
        (!a x y. a IN ring_carrier Th /\ x IN group_carrier Mo /\
                 y IN group_carrier Mo
                 ==> Bp (eT a x) y = Bp x (eT a y)) /\
        (!x. x IN group_carrier Mo /\
             (!y. y IN group_carrier Mo ==> Bp x y = ring_0 l)
             ==> x = group_id Mo) /\
        (!h. module_homomorphism l
               ((Mo,\c x. eT (hT c) x),ring_module l) h
             ==> ?x. x IN group_carrier Mo /\
                     !y. y IN group_carrier Mo ==> Bp x y = h y)`;;

(* ========================================================================= *)
(* THE TYPE OF A LIFT: THE PRIMES WITH A LINE.                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A lift of a type is a lift of the type in which nothing is asked at the   *)
(* primes with a line.                                                       *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_TYPE_FORGET_LINES = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl cp
    (a:B ring) pa rho.
        ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (a,pa) rho
        ==> ml_lift_type qb (k,r) p (Smin,ins UNION lin,{},zl,cp) (a,pa) rho`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ml_lift_type; IN_UNION; NOT_IN_EMPTY; DE_MORGAN_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The frame of the types with lines: at a prime t with a line the           *)
(* determinant of r at a Frobenius element is not the square of the residual *)
(* scalar zl t, at every place over t. It follows from the same at one place *)
(* (V t,M t) for every t, with the Frobenius elements of that place given on *)
(* the ring of integers (GALOIS_REP_FROBENIUS_PLACES).                       *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_LINES_OF_PLACES = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (zl:num->K) (lin:num->bool)
    (V:num->A->bool) (M:num->A->bool).
        qbar_setting qb /\
        group_homomorphism
         (galois_group (subfield_generated qb {},qb) I,
          general_linear_group k) r /\
        (!t. t IN lin
             ==> prime t /\ valuation_lies_over qb (V t,M t) t /\
                 !f. f IN group_carrier
                            (decomposition_group
                               (subfield_generated qb {},qb) I
                               (M t INTER
                                ring_carrier(ring_of_integers qb))) /\
                     (!x. x IN ring_carrier(ring_of_integers qb)
                          ==> ring_sub qb (f x) (ring_pow qb x t) IN M t)
                     ==> ~(ring_matrix_det k (r f) =
                           ring_mul k (zl t) (zl t)))
        ==> !t. t IN lin
                ==> prime t /\
                    !v m f. valuation_lies_over qb (v,m) t /\
                            is_frobenius_at (subfield_generated qb {},qb) I
                              (v,m) t f
                            ==> ~(ring_matrix_det k (r f) =
                                  ring_mul k (zl t) (zl t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  X_GEN_TAC `t:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(t:num) IN lin`)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `f:A->A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `t:num`;
    `(V:num->A->bool) t`; `(M:num->A->bool) t`; `v:A->bool`; `m:A->bool`;
    `f:A->A`] GALOIS_REP_FROBENIUS_PLACES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:A->A` (CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)))) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `t:num`; `(V:num->A->bool) t`; `(M:num->A->bool) t`; `t:num`;
    `f0:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE TYPE PASSES TO THE TRACE ALGEBRA OF TWO LIFTS, WITH LINES. As         *)
(* ML_LIFT_TYPE_PAIR of FLT/ml_rt_defs.ml, for the types with lines,         *)
(* when at every prime t with a line and every place over t the determinant  *)
(* of r at a Frobenius element is not the square of zl t: the lift of the    *)
(* type without the lines (ML_LIFT_TYPE_FORGET_LINES, ML_LIFT_TYPE_PAIR) has *)
(* the line at t with a scalar over zl t (TRACE_PAIR_ALGEBRA_LINE of         *)
(* FLT/tracelifts_line.ml).                                                  *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_TYPE_PAIR_LINES = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl cp
    (l:L ring) pl
    (b1:S ring) (h1:L->S) (p1:S->K) (rho1:(A->A)->S^2^2)
    (b2:U ring) (h2:L->U) (p2:U->K) (rho2:(A->A)->U^2^2).
        qbar_setting qb /\ prime p /\ ~(p = 2) /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        residual_galois_rep (subfield_generated qb {},qb) I k r /\
        galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k
          r /\
        galois_rep_odd (subfield_generated qb {},qb) I k r /\
        residue_map (l,k) pl /\ noetherian_ring l /\
        adically_complete l (ring_kernel (l,k) pl) /\
        residue_map (b1,k) p1 /\ finite_algebra (l,b1) h1 /\
        (!c. c IN ring_carrier l ==> p1(h1 c) = pl c) /\
        ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (b1,p1) rho1 /\
        residue_map (b2,k) p2 /\ finite_algebra (l,b2) h2 /\
        (!c. c IN ring_carrier l ==> p2(h2 c) = pl c) /\
        ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (b2,p2) rho2 /\
        (!t. t IN lin
             ==> prime t /\
                 !v m f. valuation_lies_over qb (v,m) t /\
                         is_frobenius_at (subfield_generated qb {},qb) I
                           (v,m) t f
                         ==> ~(ring_matrix_det k (r f) =
                               ring_mul k (zl t) (zl t))) /\
        (cp = 0 \/ cp = 1 \/ cp = 2)
        ==> ?rho. ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp)
                    (trace_pair_algebra l
                      (galois_group (subfield_generated qb {},qb) I)
                      (b1,h1,rho1) (b2,h2,rho2),p1 o FST) rho /\
                  galois_rep_equiv (subfield_generated qb {},qb) I b1 rho1
                    (\s. ring_matrix_map FST (rho s)) /\
                  galois_rep_equiv (subfield_generated qb {},qb) I b2 rho2
                    (\s. ring_matrix_map SND (rho s)) /\
                  !f. f IN group_carrier
                             (galois_group (subfield_generated qb {},qb) I)
                      ==> ring_matrix_trace
                           (trace_pair_algebra l
                             (galois_group (subfield_generated qb {},qb) I)
                             (b1,h1,rho1) (b2,h2,rho2)) (rho f) =
                          (ring_matrix_trace b1 (rho1 f),
                           ring_matrix_trace b2 (rho2 f))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["qs"; "pp"; "p2"; "fk"; "fink"; "chk"; "res"; "irr"; "odd"; "resl";
    "noe"; "cpl"; "res1"; "f1"; "v1"; "t1"; "res2"; "f2"; "v2"; "t2";
    "lines"; "cp0"]) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `p:num`; `Smin:num->bool`;
    `(ins:num->bool) UNION lin`; `{}:num->bool`; `zl:num->K`; `cp:num`;
    `l:L ring`; `pl:L->K`; `b1:S ring`; `h1:L->S`; `p1:S->K`;
    `rho1:(A->A)->S^2^2`; `b2:U ring`; `h2:L->U`; `p2:U->K`;
    `rho2:(A->A)->U^2^2`] ML_LIFT_TYPE_PAIR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC ML_LIFT_TYPE_FORGET_LINES THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:(A->A)->(S#U)^2^2`
   (mlxb_label_conjuncts ["tw"; "eq1"; "eq2"; "trr"])) THEN
  EXISTS_TAC `rho:(A->A)->(S#U)^2^2` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  USE_THEN "t1" (mlxb_label_conjuncts
    ["a1"; "l1"; "u1"; "d1"; "n1"; "ln1"; "c1"] o
    GEN_REWRITE_RULE I [ml_lift_type]) THEN
  USE_THEN "t2" (mlxb_label_conjuncts
    ["a2"; "l2"; "u2"; "d2"; "n2"; "ln2"; "c2"] o
    GEN_REWRITE_RULE I [ml_lift_type]) THEN
  REMOVE_THEN "tw" (mlxb_label_conjuncts
    ["wa"; "wl"; "wu"; "wd"; "wn"; "wline"; "w0"; "w1"; "w2"] o
    GEN_REWRITE_RULE I [ml_lift_type]) THEN
  USE_THEN "a1" (LABEL_TAC "hr1" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  USE_THEN "a2" (LABEL_TAC "hr2" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  USE_THEN "wa" (LABEL_TAC "hr" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  SUBGOAL_THEN
   `ring_homomorphism (b1:S ring,k:K ring) p1 /\
    ring_homomorphism (b2:U ring,k) p2`
  (CONJUNCTS_THEN2 (LABEL_TAC "hp1") (LABEL_TAC "hp2")) THENL
   [USE_THEN "res1" MP_TAC THEN USE_THEN "res2" MP_TAC THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier
              (galois_group (subfield_generated (qb:A ring) {},qb) I)
        ==> (p1:S->K) (ring_matrix_trace b1 ((rho1:(A->A)->S^2^2) s)) =
            (p2:U->K) (ring_matrix_trace b2 ((rho2:(A->A)->U^2^2) s))`
  (LABEL_TAC "trq") THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`b1:S ring`; `k:K ring`; `p1:S->K`;
                   `(rho1:(A->A)->S^2^2) s`] RING_MATRIX_TRACE_MAP) THEN
    MP_TAC(ISPECL [`b2:U ring`; `k:K ring`; `p2:U->K`;
                   `(rho2:(A->A)->U^2^2) s`] RING_MATRIX_TRACE_MAP) THEN
    SUBGOAL_THEN
     `ring_matrix b1 ((rho1:(A->A)->S^2^2) s) /\
      ring_matrix b2 ((rho2:(A->A)->U^2^2) s)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC
       `galois_group (subfield_generated (qb:A ring) {},qb) I` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN REFL_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ml_lift_type] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "wa" ACCEPT_TAC;
    USE_THEN "wl" ACCEPT_TAC;
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN USE_THEN "wu" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_UNION; NOT_IN_EMPTY];
    USE_THEN "wd" ACCEPT_TAC;
    USE_THEN "wn" ACCEPT_TAC;
    ALL_TAC;
    USE_THEN "w0" ACCEPT_TAC;
    USE_THEN "w1" ACCEPT_TAC;
    USE_THEN "w2" ACCEPT_TAC] THEN
  X_GEN_TAC `t:num` THEN DISCH_TAC THEN
  USE_THEN "lines" (fun th ->
    MP_TAC(MATCH_MP th (ASSUME `(t:num) IN lin`))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pt") (LABEL_TAC "two")) THEN
  USE_THEN "ln1" (fun th ->
    MP_TAC(MATCH_MP th (ASSUME `(t:num) IN lin`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `z1:S`
   (mlxb_label_conjuncts ["zb1"; "zr1"; "ll1"])) THEN
  USE_THEN "ln2" (fun th ->
    MP_TAC(MATCH_MP th (ASSUME `(t:num) IN lin`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `z2:U`
   (mlxb_label_conjuncts ["zb2"; "zr2"; "ll2"])) THEN
  MATCH_MP_TAC TRACE_PAIR_ALGEBRA_LINE THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `pl:L->K`; `p2:U->K`; `r:(A->A)->K^2^2`; `z1:S`; `z2:U`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* THE TYPE OF A LIFT ALONG A HOMOMORPHISM AND FOR CONJUGATES.               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The type passes along a ring homomorphism f of a to b that is compatible  *)
(* with the residue maps onto the finite field k: the clauses by the base    *)
(* change theorems of FLT/galrep.ml, galrepcond.ml, flatrep.ml and           *)
(* ml_rt_type2.ml; the scalar of a line is carried by f.                     *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_TYPE_BASE_CHANGE = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl cp
    (a:B ring) pa (b:D ring) pb (f:B->D) rho.
        qbar_setting qb /\ prime p /\ FINITE(ring_carrier k) /\
        residue_map (a,k) pa /\ residue_map (b,k) pb /\
        ring_homomorphism (a,b) f /\
        (!x. x IN ring_carrier a ==> pb (f x) = pa x) /\
        ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (a,pa) rho
        ==> ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (b,pb)
              (\s. ring_matrix_map f (rho s))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["qs"; "pp"; "fink"; "resa"; "resb"; "hf"; "cmp"; "ty"]) THEN
  USE_THEN "qs" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  REMOVE_THEN "ty" (mlxb_label_conjuncts
    ["ad"; "lf"; "un"; "dc"; "up"; "ln"; "c0"; "c1"; "c2"] o
    GEN_REWRITE_RULE I [ml_lift_type]) THEN
  USE_THEN "ad" (LABEL_TAC "hr" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  SUBGOAL_THEN
   `ring_homomorphism (a:B ring,k:K ring) pa /\
    ring_homomorphism (b:D ring,k) pb`
  (CONJUNCTS_THEN2 (LABEL_TAC "hpa") (LABEL_TAC "hpb")) THENL
   [USE_THEN "resa" MP_TAC THEN USE_THEN "resb" MP_TAC THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (f:B->D) (ring_kernel (a,k:K ring) pa) SUBSET
    ring_kernel (b,k) pb`
  (LABEL_TAC "sub") THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ring_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    USE_THEN "cmp" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `a:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier
              (galois_group (subfield_generated (qb:A ring) {},qb) I)
        ==> ring_matrix (a:B ring) ((rho:(A->A)->B^2^2) s)`
  (LABEL_TAC "mat") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group (subfield_generated (qb:A ring) {},qb) I` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ml_lift_type] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_ADIC_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC
     [`a:B ring`; `ring_kernel (a:B ring,k:K ring) pa`] THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL];
    X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    USE_THEN "lf" (fun th -> SUBST1_TAC(SYM(MATCH_MP th (ASSUME
     `(s:A->A) IN group_carrier
        (galois_group (subfield_generated (qb:A ring) {},qb) I)`)))) THEN
    USE_THEN "mat" (fun th -> MP_TAC(MATCH_MP th (ASSUME
     `(s:A->A) IN group_carrier
        (galois_group (subfield_generated (qb:A ring) {},qb) I)`))) THEN
    REWRITE_TAC[ring_matrix] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC GALOIS_REP_UNRAMIFIED_AT_BASE_CHANGE THEN
    EXISTS_TAC `a:B ring` THEN
    USE_THEN "hf" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "un" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC
     [`a:B ring`; `ring_kernel (a:B ring,k:K ring) pa`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_BASE_CHANGE THEN
    EXISTS_TAC `a:B ring` THEN
    USE_THEN "hf" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "hr" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "up" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    USE_THEN "ln" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(t:num) IN lin`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(f:B->D) z` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `a:B ring` THEN ASM_REWRITE_TAC[];
      USE_THEN "cmp" (fun th -> ASM_SIMP_TAC[th]);
      MATCH_MP_TAC ML_GALOIS_REP_LINE_AT_BASE_CHANGE THEN
      EXISTS_TAC `a:B ring` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_TAC THEN
    MATCH_MP_TAC GALOIS_REP_FLAT_AT_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC
     [`a:B ring`; `ring_kernel (a:B ring,k:K ring) pa`] THEN
    MP_TAC(ISPECL [`qb:A ring`; `p:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    DISCH_THEN(K ALL_TAC) THEN
    REPEAT CONJ_TAC THEN
    TRY(USE_THEN "c0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC MLXB_RESIDUE_FINITE_QUOTIENT THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MATCH_MP_TAC GALOIS_REP_STRICT_ORDINARY_AT_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC
     [`a:B ring`; `ring_kernel (a:B ring,k:K ring) pa`] THEN
    USE_THEN "hf" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sub" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "hr" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "c1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN
    MATCH_MP_TAC GALOIS_REP_ORDINARY_AT_BASE_CHANGE THEN
    EXISTS_TAC `a:B ring` THEN
    USE_THEN "hf" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "hr" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "c2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The type passes to a conjugate that still reduces to r: the clauses by    *)
(* the theorems on conjugates of FLT/galrep.ml, galrepcond.ml and            *)
(* tracelifts.ml; the line keeps its scalar (ML_GALOIS_REP_LINE_AT_EQUIV).   *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_TYPE_EQUIV = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl cp
    (a:B ring) pa rho rho'.
        qbar_setting qb /\ prime p /\ residue_map (a,k) pa /\
        ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (a,pa) rho /\
        group_homomorphism
         (galois_group (subfield_generated qb {},qb) I,
          general_linear_group a) rho' /\
        galois_rep_equiv (subfield_generated qb {},qb) I a rho rho' /\
        (!s. s IN group_carrier
                   (galois_group (subfield_generated qb {},qb) I)
             ==> ring_matrix_map pa (rho' s) = r s)
        ==> ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (a,pa) rho'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["qs"; "pp"; "resa"; "ty"; "hr'"; "eqv"; "lf'"]) THEN
  USE_THEN "qs" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  REMOVE_THEN "ty" (mlxb_label_conjuncts
    ["ad"; "lf"; "un"; "dc"; "up"; "ln"; "c0"; "c1"; "c2"] o
    GEN_REWRITE_RULE I [ml_lift_type]) THEN
  USE_THEN "ad" (LABEL_TAC "hr" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  SUBGOAL_THEN `ring_ideal (a:B ring) (ring_kernel (a,k:K ring) pa)`
  (LABEL_TAC "idl") THENL
   [MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN USE_THEN "resa" MP_TAC THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  REWRITE_TAC[ml_lift_type] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MLXB_GALOIS_REP_ADIC_EQUIV THEN
    EXISTS_TAC `rho:(A->A)->B^2^2` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "lf'" ACCEPT_TAC;
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC GALOIS_REP_UNRAMIFIED_AT_EQUIV THEN
    EXISTS_TAC `rho:(A->A)->B^2^2` THEN
    USE_THEN "eqv" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "un" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GALOIS_REP_DET_CYCLOTOMIC_EQUIV THEN
    EXISTS_TAC `rho:(A->A)->B^2^2` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_EQUIV THEN
    EXISTS_TAC `rho:(A->A)->B^2^2` THEN
    USE_THEN "hr" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "eqv" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "up" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    USE_THEN "ln" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(t:num) IN lin`))) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ML_GALOIS_REP_LINE_AT_EQUIV THEN
    EXISTS_TAC `rho:(A->A)->B^2^2` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN MATCH_MP_TAC MLXB_GALOIS_REP_FLAT_AT_EQUIV THEN
    EXISTS_TAC `rho:(A->A)->B^2^2` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "c0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN MATCH_MP_TAC GALOIS_REP_STRICT_ORDINARY_AT_EQUIV THEN
    EXISTS_TAC `rho:(A->A)->B^2^2` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "c1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN MATCH_MP_TAC GALOIS_REP_ORDINARY_AT_EQUIV THEN
    EXISTS_TAC `rho:(A->A)->B^2^2` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "c2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The type of a lift at a level of two chains of primes, with its clauses   *)
(* written out on the indices: the inserted primes qi j, ki <= j < ni, and   *)
(* the primes with a line tl j, jx <= j < nl, with the residual scalars      *)
(* zl (tl j).                                                                *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_TYPE_CHAIN = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin (qi:num->num) ni ki
    (tl:num->num) nl jx zl cp (a:B ring) pa rho.
        ml_lift_type qb (k,r) p
          (Smin,{qi j | j | ki <= j /\ j < ni},
           {tl j | j | jx <= j /\ j < nl},zl,cp) (a,pa) rho <=>
        galois_rep_adic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rho /\
        (!f. f IN group_carrier
                   (galois_group (subfield_generated qb {},qb) I)
             ==> ring_matrix_map pa (rho f) = r f) /\
        (!q. prime q /\ ~(q IN Smin) /\
             (!j. ki <= j /\ j < ni ==> ~(q = qi j)) /\
             (!j. jx <= j /\ j < nl ==> ~(q = tl j))
             ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
                   (general_linear_group a) rho q) /\
        galois_rep_det_cyclotomic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rho p /\
        (!q. q IN Smin /\ ~(q = p)
             ==> galois_rep_unipotent_on_inertia_at
                   (subfield_generated qb {},qb) I a rho q) /\
        (!j. jx <= j /\ j < nl
             ==> ?z. z IN ring_carrier a /\ pa z = zl (tl j) /\
                     ml_galois_rep_line_at (subfield_generated qb {},qb) I
                       a rho (tl j) z) /\
        (cp = 0 ==> galois_rep_flat_at (subfield_generated qb {},qb) I a
                      (ring_kernel (a,k) pa) rho p) /\
        (cp = 1 ==> galois_rep_strict_ordinary_at
                      (subfield_generated qb {},qb) I a
                      (ring_kernel (a,k) pa) rho p) /\
        (cp = 2 ==> galois_rep_ordinary_at (subfield_generated qb {},qb) I
                      a rho p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_lift_type; IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT
   `(c3 <=> c3') /\ (c6 <=> c6')
    ==> (c1 /\ c2 /\ c3 /\ c4 /\ c5 /\ c6 /\ c7 <=>
         c1 /\ c2 /\ c3' /\ c4 /\ c5 /\ c6' /\ c7)`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> (a ==> ~b)`];
    EQ_TAC THENL
     [DISCH_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `j:num` THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN X_GEN_TAC `t:num` THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* THE TYPE OF A LIFT: CHANGES OF THE TYPE.                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A lift of a type that is unramified at a prime q at which nothing is      *)
(* asked has the type without q; the same at a prime t with a line; and the  *)
(* condition at p of a type can be exchanged for another that holds.         *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_TYPE_UNRAMIFIED_INSERT = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl cp
    (a:B ring) pa rho q.
        ml_lift_type qb (k,r) p (Smin,q INSERT ins,lin,zl,cp) (a,pa) rho /\
        galois_rep_unramified_at (subfield_generated qb {},qb) I
          (general_linear_group a) rho q
        ==> ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (a,pa) rho`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ml_lift_type; IN_INSERT; DE_MORGAN_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `q':num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `q':num = q` THENL
   [ASM_REWRITE_TAC[]; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let ML_LIFT_TYPE_UNRAMIFIED_LINE = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl cp
    (a:B ring) pa rho t.
        ml_lift_type qb (k,r) p (Smin,ins,t INSERT lin,zl,cp) (a,pa) rho /\
        galois_rep_unramified_at (subfield_generated qb {},qb) I
          (general_linear_group a) rho t
        ==> ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (a,pa) rho`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ml_lift_type; IN_INSERT; DE_MORGAN_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN ASM_CASES_TAC `q:num = t` THENL
     [ASM_REWRITE_TAC[]; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `t':num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

let ML_LIFT_TYPE_AT_P = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl cp cp'
    (a:B ring) pa rho.
        ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (a,pa) rho /\
        (cp' = 0 ==> galois_rep_flat_at (subfield_generated qb {},qb) I a
                       (ring_kernel (a,k) pa) rho p) /\
        (cp' = 1 ==> galois_rep_strict_ordinary_at
                       (subfield_generated qb {},qb) I a
                       (ring_kernel (a,k) pa) rho p) /\
        (cp' = 2 ==> galois_rep_ordinary_at (subfield_generated qb {},qb) I
                       a rho p)
        ==> ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp') (a,pa) rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_lift_type] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A lift over a complete local ring that is unramified at the prime t has   *)
(* the line at t, when zl t is a root of the characteristic polynomial of r  *)
(* at a Frobenius element g0 at t and the determinant of r g0 is not the     *)
(* square of zl t: the scalar is the root over zl t of the characteristic    *)
(* polynomial of rho g0 (RESIDUE_MAP_QUADRATIC_ROOT_LIFT, ML_GALOIS_REP_     *)
(* LINE_AT_OF_UNRAMIFIED of FLT/tracelifts_line.ml). So a lift of a          *)
(* type at which t is unramified has the type with a line at t.              *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_TYPE_LINE_OF_UNRAMIFIED = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl cp
    (a:B ring) pa rho t v0 m0 g0.
        qbar_setting qb /\ prime t /\
        residue_map (a,k) pa /\ adically_complete a (ring_kernel (a,k) pa) /\
        ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (a,pa) rho /\
        ~(t IN Smin) /\ ~(t IN ins) /\ ~(t IN lin) /\
        valuation_lies_over qb (v0,m0) t /\
        is_frobenius_at (subfield_generated qb {},qb) I (v0,m0) t g0 /\
        zl t IN ring_carrier k /\
        ring_add k
          (ring_sub k (ring_mul k (zl t) (zl t))
             (ring_mul k (ring_matrix_trace k (r g0)) (zl t)))
          (ring_matrix_det k (r g0)) = ring_0 k /\
        ~(ring_matrix_det k (r g0) = ring_mul k (zl t) (zl t))
        ==> ml_lift_type qb (k,r) p (Smin,ins,t INSERT lin,zl,cp) (a,pa) rho`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["qs"; "pt"; "resa"; "cpa"; "ty"; "ts"; "ti"; "tl"; "pl0"; "fr0"; "zk";
    "rk"; "ne"]) THEN
  USE_THEN "qs" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  USE_THEN "ty" (mlxb_label_conjuncts
    ["ad"; "lf"; "un"; "dc"; "up"; "ln"; "c0"; "c1"; "c2"] o
    GEN_REWRITE_RULE I [ml_lift_type]) THEN
  USE_THEN "ad" (LABEL_TAC "hr" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  SUBGOAL_THEN `ring_homomorphism (a:B ring,k:K ring) pa`
  (LABEL_TAC "hpa") THENL
   [USE_THEN "resa" MP_TAC THEN SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  USE_THEN "resa" (LABEL_TAC "loc" o MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING) THEN
  SUBGOAL_THEN
   `(g0:A->A) IN group_carrier
      (galois_group (subfield_generated (qb:A ring) {},qb) I)`
  (LABEL_TAC "g0in") THENL
   [MATCH_MP_TAC MLRF_FROBENIUS_IN_GALOIS_GROUP THEN
    MAP_EVERY EXISTS_TAC [`v0:A->bool`; `m0:A->bool`; `t:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (a:B ring) ((rho:(A->A)->B^2^2) g0)`
  (LABEL_TAC "mat") THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group (subfield_generated (qb:A ring) {},qb) I` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(pa:B->K) (ring_matrix_trace a ((rho:(A->A)->B^2^2) g0)) =
    ring_matrix_trace k ((r:(A->A)->K^2^2) g0) /\
    pa (ring_matrix_det a (rho g0)) = ring_matrix_det k (r g0)`
  (CONJUNCTS_THEN2 (LABEL_TAC "tk") (LABEL_TAC "dk")) THENL
   [USE_THEN "lf" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (ASSUME
     `(g0:A->A) IN group_carrier
        (galois_group (subfield_generated (qb:A ring) {},qb) I)`))]) THEN
    CONJ_TAC THEN CONV_TAC SYM_CONV THENL
     [MATCH_MP_TAC RING_MATRIX_TRACE_MAP;
      MATCH_MP_TAC RING_MATRIX_DET_MAP] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`a:B ring`; `k:K ring`; `pa:B->K`;
    `ring_matrix_trace (a:B ring) ((rho:(A->A)->B^2^2) g0)`;
    `ring_matrix_det (a:B ring) ((rho:(A->A)->B^2^2) g0)`; `(zl:num->K) t`]
   RESIDUE_MAP_QUADRATIC_ROOT_LIFT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET] THEN
    USE_THEN "tk" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "dk" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:B` (X_CHOOSE_THEN `be:B`
   (mlxb_label_conjuncts ["ala"; "bea"; "sum"; "prd"; "alr"; "ber"]))) THEN
  SUBGOAL_THEN `(pa:B->K) be IN ring_carrier k` (LABEL_TAC "bek") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `a:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_unramified_at (subfield_generated qb {},qb) I
      (general_linear_group (a:B ring)) (rho:(A->A)->B^2^2) t`
  (LABEL_TAC "unt") THENL
   [USE_THEN "un" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ml_galois_rep_line_at (subfield_generated qb {},qb) I (a:B ring)
      (rho:(A->A)->B^2^2) t al`
  (LABEL_TAC "line") THENL
   [MATCH_MP_TAC ML_GALOIS_REP_LINE_AT_OF_UNRAMIFIED THEN
    MAP_EVERY EXISTS_TAC [`v0:A->bool`; `m0:A->bool`; `g0:A->A`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "sum" (SUBST1_TAC o SYM) THEN
      USE_THEN "prd" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC(RING_RULE
       `ring_add r (ring_sub r (ring_mul r x x)
                               (ring_mul r (ring_add r x y) x))
                   (ring_mul (r:B ring) x y) = ring_0 r`) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`a:B ring`; `k:K ring`; `pa:B->K`;
        `ring_sub a (ring_matrix_trace a ((rho:(A->A)->B^2^2) g0))
                    (ring_add a (al:B) al)`]
       RESIDUE_MAP_UNIT) THEN
      ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_MATRIX_TRACE_IN_CARRIER] THEN
      DISCH_THEN SUBST1_TAC THEN
      USE_THEN "hpa" (fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                     MATCH_MP RING_HOMOMORPHISM_ADD th; RING_ADD;
                     RING_MATRIX_TRACE_IN_CARRIER]) THEN
      MP_TAC(ISPECL
       [`k:K ring`; `(zl:num->K) t`;
        `ring_matrix_trace k ((r:(A->A)->K^2^2) g0)`;
        `ring_matrix_det k ((r:(A->A)->K^2^2) g0)`]
       RING_QUADRATIC_ROOT_OTHER) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET] THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
        REWRITE_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[ml_lift_type; IN_INSERT; DE_MORGAN_THM] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN USE_THEN "un" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `t':num` THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
     [EXISTS_TAC `al:B` THEN ASM_REWRITE_TAC[];
      USE_THEN "ln" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

the_interface := ml_rt_types_saved_interface;;
type_invention_error := ml_rt_types_saved_tie;;
