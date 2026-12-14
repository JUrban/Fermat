(* ========================================================================= *)
(* Modularity lifting: ONE RUNG OF LINE TYPE ON THE SIDE OF THE HECKE RINGS, *)
(* in the letters of the R = T theorems for a chain of primes of line type   *)
(* (level N to N t for a prime t that does not divide N; at t the systems of *)
(* the upper level have the value zl jx at U_t, a root of X^2 - T_t X + t    *)
(* modulo the maximal ideal that is not a double root).                      *)
(*                                                                           *)
(* The rings of the rung are THE IMAGE RINGS of the local Hecke algebras in  *)
(* the endomorphisms of the localized modules: for a level with the local    *)
(* algebra Th acting on Mo by eT, an image ring is (Ti, sT, eI) with sT a    *)
(* ring epimorphism of Th onto Ti whose kernel is the annihilator of Mo and  *)
(* eI (sT a) x = eT a x. The data of a level are                             *)
(*   Ti with the structure map c |-> sT (hT c), a residue map pTi with       *)
(*      pTi (sT a) = pT a;                                                   *)
(*   Mo with the action eI and the pairing bT of a corner realization;       *)
(*   the representation g |-> ring_matrix_map sT (rT g) for a representation *)
(*      rT over Th with the clauses of the conclusion of ML_T1_RHO;          *)
(*   a point piTi of Ti over the coefficient ring l.                         *)
(*                                                                           *)
(* MAIN STATEMENTS                                                           *)
(*  MLRLNT_RUNG_CLAUSES: the 60 clauses of the rung of line type at the      *)
(*    index jx (the index SUC jx carries the level N, the index jx the level *)
(*    N * tl jx) for these data, with witnesses io, jo (the maps of          *)
(*    MLRLN_RUNG_MAPS), dl = sT of the element of that theorem and al =      *)
(*    piTi (sT a), from: the hypotheses of ML_T1_CORNER_RANK_LN at both      *)
(*    levels, the clauses that tie the two systems, the clauses of           *)
(*    ML_T1_RHO at both levels, two compatible points that reduce to the     *)
(*    residual characters, the frame of the chain, the line of the residual  *)
(*    representation at tl jx, the clause on the lines over the upper image  *)
(*    ring, and elements tq, a of Th: tq acts as T_t and is the trace of rT  *)
(*    at the Frobenius elements at t; a a + t = tq a on Mo; the residue of a *)
(*    is zl jx.                                                              *)
(*  ML_RUNG_LN_TSIDE: the same without tq and a: tq is the Hecke element at  *)
(*    t (ML_T1_HECKE_AT_Q) and a is the root of X^2 - tq X + t over zl jx    *)
(*    (QH_LOCAL_MODULE_QUADRATIC_ROOT).                                      *)
(*                                                                           *)
(* The file defines no constant, pins the numeral priorities after its needs *)
(* lines and restores the interface at its end.                              *)
(* ========================================================================= *)

let ml_aut_rungln_tside_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* MLRLN_RUNG_MAPS, MLRLN_DELTA_IDEAL; in its closure ML_T1_CORNER_RANK_LN   *)
(* and MLCL_IMAGE_RING_FACTS (FLT/ml_aut_cornermult_ln.ml).                  *)
needs "FLT/ml_aut_rungln.ml";;
(* The text of the insert rung and the tools of its derivation               *)
(* (FLT/ml_aut_rungsq_tside.ml); ML_T1_HECKE_AT_Q, ML_T1_HECKE_AT_Q_NE,      *)
(* ML_T1_RING, ML_T1_RHO, MLT1B_POINT_CLAUSES in its closure.                *)
type_invention_error := false;;
needs "FLT/ml_aut_rungsq_tside_step.ml";;
(* ml_galois_rep_line_at *)
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/ml_rt_type2.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
(* QH_LOCAL_MODULE_QUADRATIC_ROOT *)
type_invention_error := false;;
needs "FLT/heckedatamlprod.ml";;
(* MLPR_FINITE_ALGEBRA_FINITE_FREE *)
type_invention_error := false;;
needs "FLT/ml_p_pointrank.ml";;
(* MG_ES0_OF_G1_LEVEL: the Galois representations at the points of the Hecke *)
(* algebras, on which ML_T1_HECKE_AT_Q rests.                                *)
type_invention_error := false;;
needs "FLT/mg_es0_of_g1.ml";;

let ml_aut_rungln_tside_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. GENERAL LEMMAS.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Divisors of N t for a prime t.                                            *)
(* ------------------------------------------------------------------------- *)

let MLRLNT_PRIME_DIVIDES_MUL = prove
 (`!N t q:num. prime q /\ prime t /\ q divides N * t
               ==> q divides N \/ q = t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `N:num`; `t:num`] PRIME_DIVPROD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISJ2_TAC] THEN
  ASM_MESON_TAC[DIVIDES_PRIME_PRIME]);;

let MLRLNT_LEVEL_NONZERO = prove
 (`!N t:num. ~(N = 0) /\ prime t ==> ~(N * t = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
  ASM_MESON_TAC[PRIME_0]);;

let MLRLNT_LEVEL_NOT_DIVIDES = prove
 (`!N p t:num. prime p /\ prime t /\ ~(t = p) /\ ~(p divides N)
               ==> ~(p divides N * t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `t:num`; `p:num`] MLRLNT_PRIME_DIVIDES_MUL) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let MLRLNT_SQ_DIVIDES_MUL = prove
 (`!N t q:num. prime q /\ prime t /\ ~(q = t) /\ q EXP 2 divides N * t
               ==> q EXP 2 divides N`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COPRIME_DIVPROD THEN
  EXISTS_TAC `t:num` THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`q:num`; `t:num`] DISTINCT_PRIME_COPRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[COPRIME_LEXP]]);;

(* ------------------------------------------------------------------------- *)
(* The frame of a chain of primes of line type above a chain of inserted     *)
(* primes: the primes of the level N t, the primes that divide it exactly    *)
(* once, and the form of the clause "unramified outside the level".          *)
(* ------------------------------------------------------------------------- *)

let MLRLNT_FRAME_UP_PRIMES = prove
 (`!N (Smin:num->bool) ni (qi:num->num) nl (tl:num->num) jx.
        jx < nl /\ prime (tl jx) /\
        (!q. prime q /\ q divides N
             ==> q IN Smin \/ (?j. j < ni /\ q = qi j) \/
                 (?j. SUC jx <= j /\ j < nl /\ q = tl j))
        ==> !q. prime q /\ q divides N * tl jx
                ==> q IN Smin \/ (?j. j < ni /\ q = qi j) \/
                    (?j. jx <= j /\ j < nl /\ q = tl j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `(tl:num->num) jx`; `q:num`]
    MLRLNT_PRIME_DIVIDES_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THENL
     [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN DISJ1_TAC THEN EXISTS_TAC `j:num` THEN
      ASM_REWRITE_TAC[];
      DISJ2_TAC THEN DISJ2_TAC THEN EXISTS_TAC `j:num` THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `SUC jx <= j` THEN ARITH_TAC];
    DISJ2_TAC THEN DISJ2_TAC THEN EXISTS_TAC `jx:num` THEN
    ASM_REWRITE_TAC[LE_REFL]]);;

let MLRLNT_FRAME_UP_ONCE = prove
 (`!N (Smin:num->bool) p t.
        prime t /\ ~(t divides N) /\
        (!q. q IN Smin /\ ~(q = p)
             ==> prime q /\ q divides N /\ ~(q EXP 2 divides N))
        ==> !q. q IN Smin /\ ~(q = p)
                ==> prime q /\ q divides N * t /\
                    ~(q EXP 2 divides N * t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC DIVIDES_RMUL THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN UNDISCH_TAC `~(q EXP 2 divides N)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC MLRLNT_SQ_DIVIDES_MUL THEN
    EXISTS_TAC `t:num` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]]);;

let MLRLNT_UNRAMIFIED_FORM = prove
 (`!(qb:Q ring) (a:T ring) (rT:(Q->Q)->T^2^2) N p (Smin:num->bool) ni
    (qi:num->num) ix nl (tl:num->num).
     (!q. prime q /\ ~(q divides N) /\ ~(q = p)
          ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
                (general_linear_group a) rT q) /\
     p IN Smin /\
     (!q. prime q /\ q divides N
          ==> q IN Smin \/ (?j. j < ni /\ q = qi j) \/
              (?j. ix <= j /\ j < nl /\ q = tl j))
     ==> !q. prime q /\ ~(q IN Smin) /\ (!j. j < ni ==> ~(q = qi j)) /\
             (!j. ix <= j /\ j < nl ==> ~(q = tl j))
             ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
                   (general_linear_group a) rT q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An image ring: b the image of a local algebra a over l under an           *)
(* epimorphism f, with a map pb to the residue field such that               *)
(* pb (f x) = pa x. The kernel of pb is the image of the kernel of pa, and   *)
(* the clauses on a (residue map, structure map, noetherian, complete) pass  *)
(* to b.                                                                     *)
(* ------------------------------------------------------------------------- *)

let MLRLNT_IMAGE_KERNEL = prove
 (`!(a:T ring) (b:Z ring) (k:K ring) (f:T->Z) (pa:T->K) (pb:Z->K).
        ring_epimorphism (a,b) f /\
        (!x. x IN ring_carrier a ==> pb (f x) = pa x)
        ==> IMAGE f (ring_kernel (a,k) pa) = ring_kernel (b,k) pb`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_epimorphism] THEN STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; ring_kernel; IN_ELIM_THM] THEN
  X_GEN_TAC `y:Z` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:T`
     (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    STRIP_TAC THEN
    SUBGOAL_THEN `?x:T. x IN ring_carrier a /\ (f:T->Z) x = y`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `x:T` THEN ASM_MESON_TAC[]]);;

let MLRLNT_IMAGE_RING_CLAUSES = prove
 (`!(l:L ring) (k:K ring) (pl:L->K) (a:T ring) (h:L->T) (pa:T->K)
    (b:Z ring) (f:T->Z) (pb:Z->K).
        residue_map (a,k) pa /\ ring_homomorphism (l,a) h /\
        (!c. c IN ring_carrier l ==> pa (h c) = pl c) /\
        noetherian_ring a /\
        adically_complete a (ring_kernel (a,k) pa) /\
        ring_epimorphism (a,b) f /\
        (!x. x IN ring_carrier a ==> pb (f x) = pa x)
        ==> residue_map (b,k) pb /\
            ring_homomorphism (l,b) (\c. f (h c)) /\
            (!c. c IN ring_carrier l ==> pb (f (h c)) = pl c) /\
            noetherian_ring b /\
            adically_complete b (ring_kernel (b,k) pb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (a,b) (f:T->Z)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_EPIMORPHISM_IMP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `residue_map (b,k) (pb:Z->K)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:T ring`; `b:Z ring`; `k:K ring`; `pa:T->K`;
                   `pb:Z->K`; `f:T->Z`] RESIDUE_MAP_EPIMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `a:T ring`; `b:Z ring`; `h:L->T`; `f:T->Z`]
      RING_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF];
    X_GEN_TAC `c:L` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `a:T ring`; `h:L->T`] MLRLN_HOM_IN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `c:L`) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`a:T ring`; `b:Z ring`; `f:T->Z`]
      NOETHERIAN_RING_EPIMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`a:T ring`; `b:Z ring`; `f:T->Z`;
                   `ring_kernel (a,k) (pa:T->K)`]
      ADICALLY_COMPLETE_EPIMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN
      UNDISCH_TAC `residue_map (a,k) (pa:T->K)` THEN
      SIMP_TAC[residue_map; ring_epimorphism];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`a:T ring`; `b:Z ring`; `k:K ring`; `f:T->Z`;
                   `pa:T->K`; `pb:Z->K`] MLRLNT_IMAGE_KERNEL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    MATCH_MP_TAC IDEAL_GENERATED_RING_IDEAL THEN
    MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN
    UNDISCH_TAC `residue_map (b,k) (pb:Z->K)` THEN
    SIMP_TAC[residue_map; ring_epimorphism]]);;

(* ------------------------------------------------------------------------- *)
(* The module of an image ring: a acts on G by s, its image b under f by s'  *)
(* with s' (f x) y = s x y. The clauses on the module over l (a basis, a     *)
(* pairing B that is linear in both arguments, self-adjoint and perfect)     *)
(* pass from the action through a to the action through b.                   *)
(* ------------------------------------------------------------------------- *)

let MLRLNT_MODULE_CLAUSES = prove
 (`!(l:L ring) (a:T ring) (b:Z ring) (f:T->Z) (h:L->T) (G:X group)
    (s:T->X->X) (s':Z->X->X) (B:X->X->L).
        ring_epimorphism (a,b) f /\ ring_homomorphism (l,a) h /\
        module a (G,s) /\
        (!x y. x IN ring_carrier a /\ y IN group_carrier G
               ==> s' (f x) y = s x y) /\
        (?bs. FINITE bs /\ module_basis l (G,(\c x. s (h c) x)) bs) /\
        (!x. x IN group_carrier G
             ==> module_homomorphism l
                  ((G,(\c x. s (h c) x)),ring_module l) (B x)) /\
        (!y. y IN group_carrier G
             ==> module_homomorphism l
                  ((G,(\c x. s (h c) x)),ring_module l) (\x. B x y)) /\
        (!z x y. z IN ring_carrier a /\ x IN group_carrier G /\
                 y IN group_carrier G
                 ==> B (s z x) y = B x (s z y)) /\
        (!hh. module_homomorphism l
               ((G,(\c x. s (h c) x)),ring_module l) hh
              ==> ?x. x IN group_carrier G /\
                      !y. y IN group_carrier G ==> B x y = hh y)
        ==> (?bs. FINITE bs /\
                  module_basis l (G,(\c x. s' (f (h c)) x)) bs) /\
            (!x. x IN group_carrier G
                 ==> module_homomorphism l
                      ((G,(\c x. s' (f (h c)) x)),ring_module l) (B x)) /\
            (!y. y IN group_carrier G
                 ==> module_homomorphism l
                      ((G,(\c x. s' (f (h c)) x)),ring_module l)
                      (\x. B x y)) /\
            (!z x y. z IN ring_carrier b /\ x IN group_carrier G /\
                     y IN group_carrier G
                     ==> B (s' z x) y = B x (s' z y)) /\
            (!hh. module_homomorphism l
                   ((G,(\c x. s' (f (h c)) x)),ring_module l) hh
                  ==> ?x. x IN group_carrier G /\
                          !y. y IN group_carrier G ==> B x y = hh y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["epi",0; "hh",1; "mod",2; "tie",3; "bas",4; "b1",5; "b2",6; "sa",7;
      "pf",8]) THEN
  USE_THEN "epi" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [ring_epimorphism] th) in
    LABEL_TAC "fh" (el 0 cs) THEN LABEL_TAC "fs" (el 1 cs)) THEN
  USE_THEN "hh" (fun th -> LABEL_TAC "hin" (MATCH_MP MLRLN_HOM_IN th)) THEN
  SUBGOAL_THEN
   `!c x. c IN ring_carrier l /\ x IN group_carrier (G:X group)
          ==> (\c x. (s:T->X->X) ((h:L->T) c) x) c x =
              (\c x. (s':Z->X->X) ((f:T->Z) (h c)) x) c x`
  (LABEL_TAC "K") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    USE_THEN "tie" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "hin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module l (G:X group,(\c x. (s:T->X->X) ((h:L->T) c) x))`
  (LABEL_TAC "m1") THENL
   [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `a:T ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "bas" (X_CHOOSE_THEN `bs:X->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `bs:X->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_BASIS_SCALAR_CONG THEN
    EXISTS_TAC `(\c x. (s:T->X->X) ((h:L->T) c) x)` THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "K" ACCEPT_TAC;
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR_CONG THEN
    EXISTS_TAC `(\c x. (s:T->X->X) ((h:L->T) c) x)` THEN
    USE_THEN "b1" (fun th -> ASM_SIMP_TAC[th]) THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "K" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `y:X` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR_CONG THEN
    EXISTS_TAC `(\c x. (s:T->X->X) ((h:L->T) c) x)` THEN
    USE_THEN "b2" (fun th -> ASM_SIMP_TAC[th]) THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "K" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`z:Z`; `x:X`; `y:X`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `?z0:T. z0 IN ring_carrier a /\ (f:T->Z) z0 = z`
    (X_CHOOSE_THEN `z0:T` (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))
    THENL
     [USE_THEN "fs" MP_TAC THEN
      UNDISCH_TAC `(z:Z) IN ring_carrier b` THEN SET_TAC[];
      ALL_TAC] THEN
    USE_THEN "tie" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "sa" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `hh:X->L` THEN DISCH_TAC THEN
    USE_THEN "pf" MATCH_MP_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR_CONG THEN
    EXISTS_TAC `(\c x. (s':Z->X->X) ((f:T->Z) ((h:L->T) c)) x)` THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "K" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Matrices of a representation, and the reduction of a pushed matrix.       *)
(* ------------------------------------------------------------------------- *)

let MLRLNT_REP_MATRIX = prove
 (`!(G:B group) (a:T ring) (r1:B->T^2^2) g.
        group_homomorphism (G,general_linear_group a) r1 /\
        g IN group_carrier G
        ==> ring_matrix a (r1 g)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `g:B` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[]);;

let MLRLNT_MATRIX_MAP_TIE = prove
 (`!(a:T ring) (f:T->Z) (pa:T->K) (pb:Z->K) (m:T^2^2).
        (!x. x IN ring_carrier a ==> pb (f x) = pa x) /\ ring_matrix a m
        ==> ring_matrix_map pb (ring_matrix_map f m) = ring_matrix_map pa m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix] THEN STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT] THEN ASM_SIMP_TAC[]);;

let MLRLNT_MATRIX_MAP_MAP = prove
 (`!(f:B->C) (g:A->B) (m:A^N^M).
        ring_matrix_map f (ring_matrix_map g m) =
        ring_matrix_map (\x. f (g x)) m`,
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT]);;

(* ------------------------------------------------------------------------- *)
(* A point pt of an image ring b of a reduces to the residue map of b when   *)
(* the point pt o f of a reduces to the residue map of a.                    *)
(* ------------------------------------------------------------------------- *)

let MLRLNT_POINT_REDUCTION = prove
 (`!(a:T ring) (b:Z ring) (f:T->Z) (pa:T->K) (pb:Z->K) (pt:Z->L) (pl:L->K).
        ring_epimorphism (a,b) f /\
        (!x. x IN ring_carrier a ==> pb (f x) = pa x) /\
        (!t. t IN ring_carrier a ==> pl (pt (f t)) = pa t)
        ==> !z. z IN ring_carrier b ==> pl (pt z) = pb z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_epimorphism] THEN STRIP_TAC THEN
  X_GEN_TAC `z:Z` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?t:T. t IN ring_carrier a /\ (f:T->Z) t = z`
  (X_CHOOSE_THEN `t:T` (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))
  THENL [ASM SET_TAC[]; ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The annihilator of the kernel of a point pt of an image ring b of a: if   *)
(* its image under the point pt o f of a is not 0, so is its image under pt. *)
(* ------------------------------------------------------------------------- *)

let MLRLNT_IMAGE_ANNIHILATOR = prove
 (`!(a:T ring) (b:Z ring) (l:L ring) (f:T->Z) (pt:Z->L).
        ring_epimorphism (a,b) f /\ ring_homomorphism (b,l) pt /\
        ~(IMAGE (\x. pt (f x))
            {x | x IN ring_carrier a /\
                 (!y. y IN ring_kernel (a,l) (\x. pt (f x))
                      ==> ring_mul a x y = ring_0 a)} = {ring_0 l})
        ==> ~(IMAGE pt
               {x | x IN ring_carrier b /\
                    (!y. y IN ring_kernel (b,l) pt
                         ==> ring_mul b x y = ring_0 b)} = {ring_0 l})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_epimorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?x0:T. x0 IN {x | x IN ring_carrier a /\
                      (!y. y IN ring_kernel (a,l) (\x. (pt:Z->L) ((f:T->Z) x))
                           ==> ring_mul a x y = ring_0 a)} /\
           ~((\x. pt (f x)) x0 = ring_0 l)`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    MATCH_MP_TAC(SET_RULE
     `!(g:A->B) s z x1.
        x1 IN s ==> ~(IMAGE g s = {z}) ==> ?x. x IN s /\ ~(g x = z)`)
    THEN EXISTS_TAC `ring_0 (a:T ring)` THEN
    REWRITE_TAC[IN_ELIM_THM; RING_0; ring_kernel] THEN
    SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:T` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(SET_RULE
   `!(g:A->B) s z x. x IN s /\ ~(g x = z) ==> ~(IMAGE g s = {z})`) THEN
  EXISTS_TAC `(f:T->Z) x0` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN X_GEN_TAC `y':Z` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?y:T. y IN ring_carrier a /\ (f:T->Z) y = y'`
  (X_CHOOSE_THEN `y:T` (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))
  THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:T` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o AP_TERM `f:T->Z`) THEN
  MP_TAC(ISPECL [`a:T ring`; `b:Z ring`; `f:T->Z`] RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`a:T ring`; `b:Z ring`; `f:T->Z`] RING_HOMOMORPHISM_0) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A ring a generated by the image of l and the traces of the matrices rr g, *)
(* g in fr: its image b under f is generated by the image of l and the       *)
(* traces of the pushed matrices.                                            *)
(* ------------------------------------------------------------------------- *)

let MLRLNT_TRACES_GENERATE_IMAGE = prove
 (`!(a:T ring) (b:Z ring) (f:T->Z) (l:L ring) (h:L->T) (rr:G->T^2^2)
    (fr:G->bool).
        ring_epimorphism (a,b) f /\ ring_homomorphism (l,a) h /\
        (!g. g IN fr ==> ring_matrix a (rr g)) /\
        ring_carrier
         (subring_generated a
           (IMAGE h (ring_carrier l) UNION
            {ring_add a (rr g$1$1) (rr g$2$2) | g | g IN fr})) =
        ring_carrier a
        ==> ring_carrier
             (subring_generated b
               (IMAGE (\c. f (h c)) (ring_carrier l) UNION
                {ring_add b (ring_matrix_map f (rr g)$1$1)
                            (ring_matrix_map f (rr g)$2$2) | g | g IN fr})) =
            ring_carrier b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_epimorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN fr
        ==> ((rr:G->T^2^2) g)$1$1 IN ring_carrier a /\
            (rr g)$2$2 IN ring_carrier a`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:G` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:G` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPECL [`1`; `1`] th) THEN MP_TAC(SPECL [`2`; `2`] th)) THEN
    REWRITE_TAC[ARITH] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\c. (f:T->Z) ((h:L->T) c)) (ring_carrier l) UNION
    {ring_add b (ring_matrix_map f ((rr:G->T^2^2) g)$1$1)
                (ring_matrix_map f (rr g)$2$2) | g | g IN fr} =
    IMAGE f (IMAGE h (ring_carrier l) UNION
             {ring_add a (rr g$1$1) (rr g$2$2) | g | g IN fr})`
  SUBST1_TAC THENL
   [REWRITE_TAC[IMAGE_UNION; SIMPLE_IMAGE; GSYM IMAGE_o; o_DEF] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC(SET_RULE
     `(!x. x IN s ==> (u:A->B) x = v x) ==> IMAGE u s = IMAGE v s`) THEN
    X_GEN_TAC `g:G` THEN DISCH_TAC THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`a:T ring`; `b:Z ring`; `f:T->Z`]
      RING_HOMOMORPHISM_ADD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`a:T ring`; `b:Z ring`; `f:T->Z`;
    `IMAGE (h:L->T) (ring_carrier l) UNION
     {ring_add a ((rr:G->T^2^2) g$1$1) (rr g$2$2) | g | g IN fr}`]
   SUBRING_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `a:T ring`; `h:L->T`] MLRLN_HOM_IN) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `g:G` THEN DISCH_TAC THEN MATCH_MP_TAC RING_ADD THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A quadratic relation on a module passes to a point of the image ring: if  *)
(* x x + q and tq x act alike on G, then pt (f x) is a root of               *)
(* X^2 - pt (f tq) X + q.                                                    *)
(* ------------------------------------------------------------------------- *)

let MLRLNT_POINT_QUADRATIC = prove
 (`!(a:T ring) (b:Z ring) (l:L ring) (f:T->Z) (pt:Z->L) (G:X group)
    (s:T->X->X) x tq q.
        ring_epimorphism (a,b) f /\ ring_homomorphism (b,l) pt /\
        module a (G,s) /\
        (!u. u IN ring_carrier a
             ==> (f u = ring_0 b <=>
                  !y. y IN group_carrier G ==> s u y = group_id G)) /\
        x IN ring_carrier a /\ tq IN ring_carrier a /\
        (!y. y IN group_carrier G
             ==> s (ring_add a (ring_mul a x x) (ring_of_num a q)) y =
                 s (ring_mul a tq x) y)
        ==> ring_add l (ring_mul l (pt (f x)) (pt (f x))) (ring_of_num l q) =
            ring_mul l (pt (f tq)) (pt (f x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["epi",0; "pth",1; "mod",2; "ker",3; "xin",4; "tin",5; "quad",6]) THEN
  USE_THEN "epi" (fun th ->
    LABEL_TAC "fh" (MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM th)) THEN
  USE_THEN "fh" (fun th -> LABEL_TAC "fin" (MATCH_MP MLRLN_HOM_IN th)) THEN
  USE_THEN "fh" (fun fh -> USE_THEN "pth" (fun ph ->
    LABEL_TAC "ev" (REWRITE_RULE[o_DEF]
      (MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ fh ph))))) THEN
  SUBGOAL_THEN
   `ring_mul a x x IN ring_carrier a /\
    ring_of_num a q IN ring_carrier a /\
    ring_add a (ring_mul a x x) (ring_of_num a q) IN ring_carrier a /\
    ring_mul a tq (x:T) IN ring_carrier a`
  STRIP_ASSUME_TAC THENL [MLRLN_RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:T->Z) (ring_add a (ring_mul a x x) (ring_of_num a q)) =
    f (ring_mul a tq x)`
  MP_TAC THENL
   [MATCH_MP_TAC(ISPEC `b:Z ring` (MESON[RING_SUB_EQ_0]
     `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r /\
                ring_sub r x y = ring_0 r ==> x = y`)) THEN
    USE_THEN "fin" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "fh" (fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th)]) THEN
    USE_THEN "ker" (fun th -> ASM_SIMP_TAC[th; RING_SUB]) THEN
    X_GEN_TAC `y:X` THEN DISCH_TAC THEN
    USE_THEN "mod" (fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL th]) THEN
    USE_THEN "quad" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC GROUP_DIV_REFL THEN
    USE_THEN "mod" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `pt:Z->L`) THEN
  USE_THEN "ev" (fun th -> ASM_SIMP_TAC
   [BETA_RULE(MATCH_MP RING_HOMOMORPHISM_ADD th);
    BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th);
    BETA_RULE(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]));;

(* ------------------------------------------------------------------------- *)
(* A root x of X^2 - y X + c: the form of the rung clause; x^2 = 1 forces    *)
(* y^2 = (c + 1)^2.                                                          *)
(* ------------------------------------------------------------------------- *)

let MLRLNT_QUAD_ROOT_FORM = prove
 (`!(r:A ring) x y c.
        x IN ring_carrier r /\ y IN ring_carrier r /\ c IN ring_carrier r /\
        ring_add r (ring_mul r x x) c = ring_mul r y x
        ==> ring_add r (ring_sub r (ring_pow r x 2) (ring_mul r y x)) c =
            ring_0 r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN RING_TAC);;

let MLRLNT_ALPHA_NE = prove
 (`!(r:A ring) x y c.
        x IN ring_carrier r /\ y IN ring_carrier r /\ c IN ring_carrier r /\
        ring_add r (ring_mul r x x) c = ring_mul r y x /\
        ~(ring_mul r (ring_sub r c (ring_1 r))
            (ring_sub r (ring_pow r y 2)
                        (ring_pow r (ring_add r c (ring_1 r)) 2)) =
          ring_0 r)
        ==> ~(ring_sub r (ring_pow r x 2) (ring_1 r) = ring_0 r)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Units of a local ring l from the residue field: x and x^2 - q are units   *)
(* when the residue of x is not 0 and its square is not q.                   *)
(* ------------------------------------------------------------------------- *)

let MLRLNT_UNITS = prove
 (`!(l:L ring) (k:K ring) (pl:L->K) x q.
        residue_map (l,k) pl /\ x IN ring_carrier l /\
        ~(pl x = ring_0 k) /\ ~(ring_pow k (pl x) 2 = ring_of_num k q)
        ==> ring_unit l x /\
            ring_unit l (ring_sub l (ring_pow l x 2) (ring_of_num l q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (l,k) (pl:L->K)` ASSUME_TAC THENL
   [UNDISCH_TAC `residue_map (l,k) (pl:L->K)` THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l x 2 IN ring_carrier l /\
    ring_of_num l q IN ring_carrier l /\
    ring_sub l (ring_pow l x 2) (ring_of_num l q) IN ring_carrier l /\
    (pl:L->K) x IN ring_carrier k /\
    ring_pow k (pl x) 2 IN ring_carrier k /\
    ring_of_num k q IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW; RING_OF_NUM;
                  RING_SUB];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`] RESIDUE_MAP_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC
   [MATCH_MP RING_HOMOMORPHISM_SUB th; MATCH_MP RING_HOMOMORPHISM_POW th;
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th; RING_SUB_EQ_0]));;

(* ------------------------------------------------------------------------- *)
(* The part of a module killed by the kernel of a point: the same for a      *)
(* point pt of the image ring b and for the point pt o f of a.               *)
(* ------------------------------------------------------------------------- *)

let MLRLNT_EIGENSPACE_EQ = prove
 (`!(a:T ring) (b:Z ring) (l:L ring) (f:T->Z) (pt:Z->L) (G:X group)
    (s:T->X->X) (s':Z->X->X).
        ring_epimorphism (a,b) f /\
        (!x y. x IN ring_carrier a /\ y IN group_carrier G
               ==> s' (f x) y = s x y)
        ==> {x | x IN group_carrier G /\
                 (!z. z IN ring_kernel (a,l) (\x. pt (f x))
                      ==> s z x = group_id G)} =
            {x | x IN group_carrier G /\
                 (!z. z IN ring_kernel (b,l) pt ==> s' z x = group_id G)}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_epimorphism] THEN STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; ring_kernel] THEN X_GEN_TAC `x:X` THEN
  ASM_CASES_TAC `(x:X) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `z:Z` THEN STRIP_TAC THEN
    SUBGOAL_THEN `?z0:T. z0 IN ring_carrier a /\ (f:T->Z) z0 = z`
    (X_CHOOSE_THEN `z0:T`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))
    THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `z0:T` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(f:T->Z) z0`) THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A linear map between modules of two image rings: linear for the actions   *)
(* through the rings a, a1, hence for the actions through their images.      *)
(* ------------------------------------------------------------------------- *)

let MLRLNT_RUNG_HOM = prove
 (`!(l:L ring) (a:T ring) (h:L->T) (f:T->Z) (G:X group) (s:T->X->X)
    (s':Z->X->X) (a1:T1 ring) (h1:L->T1) (f1:T1->Z1) (G1:Y group)
    (t:T1->Y->Y) (t':Z1->Y->Y) (u:X->Y).
        ring_homomorphism (l,a) h /\ ring_homomorphism (l,a1) h1 /\
        (!x y. x IN ring_carrier a /\ y IN group_carrier G
               ==> s' (f x) y = s x y) /\
        (!x y. x IN ring_carrier a1 /\ y IN group_carrier G1
               ==> t' (f1 x) y = t x y) /\
        module_homomorphism l
         ((G,(\c x. s (h c) x)),(G1,(\c x. t (h1 c) x))) u
        ==> module_homomorphism l
             ((G,(\c x. s' (f (h c)) x)),(G1,(\c x. t' (f1 (h1 c)) x))) u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_homomorphism] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier l ==> (h:L->T) c IN ring_carrier a) /\
    (!c. c IN ring_carrier l ==> (h1:L->T1) c IN ring_carrier a1) /\
    (!x. x IN group_carrier G ==> (u:X->Y) x IN group_carrier G1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MLRLN_HOM_IN; group_homomorphism; SUBSET; IN_IMAGE];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let MLRLNT_DL_CARRIER = prove
 (`!(t:T ring) a tq q.
        a IN ring_carrier t /\ tq IN ring_carrier t
        ==> ring_sub t
             (ring_sub t (ring_mul t (ring_mul t a tq) a)
                         (ring_mul t a (ring_of_num t (q + 1))))
             (ring_sub t (ring_mul t (ring_of_num t (q + 1)) a) tq) IN
            ring_carrier t`,
  REPEAT STRIP_TAC THEN MLRLN_RING_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* A 2 x 2 matrix m such that m - z maps every vector into the line of the   *)
(* first column of an invertible matrix P: z is a root of the characteristic *)
(* polynomial of m.                                                          *)
(* ------------------------------------------------------------------------- *)

let MLRLNT_MATRIX_LINE_ROOT = prove
 (`!(r:A ring) (P:A^2^2) (m:A^2^2) z.
        ring_matrix r P /\ ring_unit r (ring_matrix_det r P) /\
        ring_matrix r m /\ z IN ring_carrier r /\
        (!x:A^2. ring_vector r x
                 ==> ((lambda i. ring_sub r (ring_matrix_vector_mul r m x$i)
                                            (ring_mul r z (x$i))):A^2) IN
                     ring_vector_line r (lambda i. P$i$1))
        ==> ring_add r
              (ring_sub r (ring_mul r z z)
                          (ring_mul r (ring_matrix_trace r m) z))
              (ring_matrix_det r m) = ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(P:A^2^2)$1$1 IN ring_carrier r /\ P$1$2 IN ring_carrier r /\
    P$2$1 IN ring_carrier r /\ P$2$2 IN ring_carrier r /\
    (m:A^2^2)$1$1 IN ring_carrier r /\ m$1$2 IN ring_carrier r /\
    m$2$1 IN ring_carrier r /\ m$2$2 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_unit r (ring_matrix_det r (P:A^2^2))` THEN
  ASM_SIMP_TAC[ring_matrix_det; DIMINDEX_2; RING_DET_NUMSEG_2;
               TRA_RING_MATRIX_TRACE_2] THEN
  REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A representation r1 over a ring a with the line at t for the scalar z: at *)
(* every Frobenius element s at a place over t, z is a root of the           *)
(* characteristic polynomial of r1 s.                                        *)
(* ------------------------------------------------------------------------- *)

let MLRLNT_LINE_FROBENIUS_ROOT = prove
 (`!(qb:A ring) (a:R ring) (r1:(A->A)->R^2^2) t z v m s.
        valuation_lies_over qb (v,m) t /\
        ml_galois_rep_line_at (subfield_generated qb {},qb) I a r1 t z /\
        z IN ring_carrier a /\ ring_matrix a (r1 s) /\
        is_frobenius_at (subfield_generated qb {},qb) I (v,m) t s
        ==> ring_add a
              (ring_sub a (ring_mul a z z)
                          (ring_mul a (ring_matrix_trace a (r1 s)) z))
              (ring_matrix_det a (r1 s)) = ring_0 a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ml_galois_rep_line_at (subfield_generated qb {},qb) (I:A->A) (a:R ring)
      (r1:(A->A)->R^2^2) t z` THEN
  REWRITE_TAC[ml_galois_rep_line_at] THEN
  DISCH_THEN(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:R^2^2` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MLRLNT_MATRIX_LINE_ROOT THEN EXISTS_TAC `P:R^2^2` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:R^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The residue of the trace at a Frobenius element at t and the scalar z0 of *)
(* the line of the residual representation: z0 is a root of                  *)
(* X^2 - (pa tq) X + t in the residue field.                                 *)
(* ------------------------------------------------------------------------- *)

let MLRLNT_RESIDUAL_ROOT = prove
 (`!(qb:A ring) (k:K ring) (a:T ring) (pa:T->K) (rT:(A->A)->T^2^2)
    (r:(A->A)->K^2^2) p t z0 v m tq.
        ring_char qb = 0 /\
        galois_extension (subfield_generated qb {},qb) I /\
        (!n. ?z. z IN ring_carrier qb /\ ring_order qb z = p EXP n) /\
        prime p /\ prime t /\ ~(t = p) /\
        valuation_lies_over qb (v,m) t /\
        residue_map (a,k) pa /\ noetherian_ring a /\
        group_homomorphism
         (galois_group (subfield_generated qb {},qb) I,
          general_linear_group a) rT /\
        (!g. g IN group_carrier
                   (galois_group (subfield_generated qb {},qb) I)
             ==> ring_matrix_map pa (rT g) = r g) /\
        galois_rep_det_cyclotomic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rT p /\
        (!v m f. valuation_lies_over qb (v,m) t /\
                 is_frobenius_at (subfield_generated qb {},qb) I (v,m) t f
                 ==> ring_matrix_trace a (rT f) = tq) /\
        z0 IN ring_carrier k /\
        ml_galois_rep_line_at (subfield_generated qb {},qb) I k r t z0
        ==> ring_add k
             (ring_sub k (ring_mul k z0 z0) (ring_mul k (pa tq) z0))
             (ring_of_num k t) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `t:num`; `v:A->bool`; `m:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:A->A` (LABEL_TAC "fr")) THEN
  SUBGOAL_THEN
   `(f0:A->A) IN group_carrier
      (galois_group (subfield_generated qb {},qb) I)`
  ASSUME_TAC THENL
   [USE_THEN "fr" MP_TAC THEN
    REWRITE_TAC[is_frobenius_at; decomposition_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (a,k) (pa:T->K)` ASSUME_TAC THENL
   [UNDISCH_TAC `residue_map (a,k) (pa:T->K)` THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix a ((rT:(A->A)->T^2^2) f0)` ASSUME_TAC THENL
   [MATCH_MP_TAC MLRLNT_REP_MATRIX THEN
    EXISTS_TAC `galois_group (subfield_generated (qb:A ring) {},qb) I` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det a ((rT:(A->A)->T^2^2) f0) = ring_of_num a t /\
    ring_matrix_trace a (rT f0) = tq`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GALOIS_REP_DET_CYCLOTOMIC_FROBENIUS THEN
      MAP_EVERY EXISTS_TAC
       [`qb:A ring`; `ring_kernel (a,k) (pa:T->K)`; `p:num`; `v:A->bool`;
        `m:A->bool`] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RESIDUE_MAP_IMP_LOCAL_RING; RESIDUE_MAP_MAXIMAL_IDEAL;
                    maximal_ideal];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `t:num`;
                 `z0:K`; `v:A->bool`; `m:A->bool`; `f0:A->A`]
    MLRLNT_LINE_FROBENIUS_ROOT) THEN
  FIRST_X_ASSUM(fun th ->
    SUBST1_TAC(SYM(MATCH_MP th (ASSUME
     `(f0:A->A) IN group_carrier
        (galois_group (subfield_generated qb {},qb) I)`)))) THEN
  MP_TAC(ISPECL [`a:T ring`; `k:K ring`; `pa:T->K`;
                 `(rT:(A->A)->T^2^2) f0`] RING_MATRIX_MAP) THEN
  MP_TAC(ISPECL [`a:T ring`; `k:K ring`; `pa:T->K`;
                 `(rT:(A->A)->T^2^2) f0`] RING_MATRIX_TRACE_MAP) THEN
  MP_TAC(ISPECL [`a:T ring`; `k:K ring`; `pa:T->K`;
                 `(rT:(A->A)->T^2^2) f0`] RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]));;

(* ------------------------------------------------------------------------- *)
(* Two elements a, b of a ring acting on a module with a + b acting as tq    *)
(* and a b as n: then a a + n acts as tq a.                                  *)
(* ------------------------------------------------------------------------- *)

let MLRLNT_ROOT_OF_PAIR = prove
 (`!(t:T ring) (G:X group) (s:T->X->X) a b tq n.
        module t (G,s) /\ a IN ring_carrier t /\ b IN ring_carrier t /\
        tq IN ring_carrier t /\ n IN ring_carrier t /\
        (!z. z IN group_carrier G
             ==> s (ring_add t a b) z = s tq z /\
                 s (ring_mul t a b) z = s n z)
        ==> !z. z IN group_carrier G
                ==> s (ring_add t (ring_mul t a a) n) z =
                    s (ring_mul t tq a) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:X` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(s:T->X->X) a z IN group_carrier G /\
    ring_mul t a a IN ring_carrier t`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_SMUL; RING_MUL]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `z:X` th) THEN MP_TAC(SPEC `(s:T->X->X) a z` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`t:T ring`; `G:X group`; `s:T->X->X`] MODULE_ADD_SMUL) THEN
  MP_TAC(ISPECL [`t:T ring`; `G:X group`; `s:T->X->X`] MODULE_MUL_SMUL) THEN
  MP_TAC(ISPECL [`t:T ring`; `G:X group`; `s:T->X->X`]
    MODULE_SMUL_SMUL_SYM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun lsym -> DISCH_THEN(fun lmul -> DISCH_THEN(fun ladd ->
    let ain = ASSUME `(a:T) IN ring_carrier t`
    and bin = ASSUME `(b:T) IN ring_carrier t`
    and tin = ASSUME `(tq:T) IN ring_carrier t`
    and nin = ASSUME `(n:T) IN ring_carrier t`
    and zin = ASSUME `(z:X) IN group_carrier G`
    and azin = ASSUME `(s:T->X->X) a z IN group_carrier G`
    and aain = ASSUME `ring_mul t (a:T) a IN ring_carrier t` in
    let i1 = MP (SPECL [`ring_mul t (a:T) a`; `n:T`; `z:X`] ladd)
                (CONJ aain (CONJ nin zin))
    and i2 = MP (SPECL [`a:T`; `a:T`; `z:X`] lmul) (CONJ ain (CONJ ain zin))
    and i3 = MP (SPECL [`a:T`; `b:T`; `z:X`] lmul) (CONJ ain (CONJ bin zin))
    and i4 = MP (SPECL [`tq:T`; `a:T`; `z:X`] lmul)
                (CONJ tin (CONJ ain zin))
    and i5 = MP (SPECL [`a:T`; `b:T`; `(s:T->X->X) a z`] ladd)
                (CONJ ain (CONJ bin azin))
    and i6 = MP (SPECL [`a:T`; `b:T`; `z:X`] lsym)
                (CONJ ain (CONJ bin zin)) in
    REWRITE_TAC[i1; i2; i4] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `(s:T->X->X) tq (s a z)`)) THEN
    REWRITE_TAC[i5] THEN REWRITE_TAC[GSYM i6] THEN
    REWRITE_TAC[GSYM i3] THEN ASM_REWRITE_TAC[]))));;

(* Three identities on the residues of the root and of its partner.          *)

let MLRLNT_ROOT_RESIDUES = prove
 (`!(r:A ring) P z c.
        P IN ring_carrier r /\ z IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_sub r P (ring_add r z (ring_sub r P z)) = ring_0 r /\
            (ring_add r (ring_sub r (ring_mul r z z) (ring_mul r P z)) c =
             ring_0 r
             ==> ring_sub r c (ring_mul r z (ring_sub r P z)) = ring_0 r) /\
            (ring_add r (ring_sub r (ring_mul r z z) (ring_mul r P z)) c =
             ring_0 r /\
             ring_sub r z (ring_sub r P z) = ring_0 r
             ==> ring_pow r z 2 = c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [RING_TAC;
    DISCH_TAC THEN RING_TAC;
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* THE ROOT IN THE LOCAL ALGEBRA: a local algebra a over a complete local    *)
(* ring l acts on a nonzero module G that is finitely generated over l; tq   *)
(* in a; z0 a simple root of X^2 - (pa tq) X + t in the residue field. Then  *)
(* there is x in a with residue z0 such that x x + t acts on G as tq x.      *)
(* ------------------------------------------------------------------------- *)

let MLRLNT_HECKE_ROOT = prove
 (`!(l:L ring) (k:K ring) (pl:L->K) (a:T ring) (pa:T->K) (h:L->T)
    (G:X group) (s:T->X->X) t z0 tq.
        noetherian_ring l /\ residue_map (l,k) pl /\
        adically_complete l (ring_kernel (l,k) pl) /\
        residue_map (a,k) pa /\ ring_homomorphism (l,a) h /\
        (!c. c IN ring_carrier l ==> pa (h c) = pl c) /\
        module a (G,s) /\ finitely_generated_module l (G,(\c. s (h c))) /\
        ~trivial_group G /\
        tq IN ring_carrier a /\ z0 IN ring_carrier k /\
        ring_add k (ring_sub k (ring_mul k z0 z0) (ring_mul k (pa tq) z0))
                   (ring_of_num k t) = ring_0 k /\
        ~(ring_pow k z0 2 = ring_of_num k t)
        ==> ?x. x IN ring_carrier a /\ pa x = z0 /\
                !y. y IN group_carrier G
                    ==> s (ring_add a (ring_mul a x x) (ring_of_num a t)) y =
                        s (ring_mul a tq x) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (l,k) (pl:L->K) /\
    IMAGE pl (ring_carrier l) = ring_carrier k /\
    ring_homomorphism (a,k) (pa:T->K)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `residue_map (l,k) (pl:L->K)` THEN
    UNDISCH_TAC `residue_map (a,k) (pa:T->K)` THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `(pa:T->K) tq IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC `P = (pa:T->K) tq` THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier (k:K ring)
        ==> ?c:L. c IN ring_carrier l /\ (pl:L->K) c = y`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?c1 c2:L. c1 IN ring_carrier l /\ c2 IN ring_carrier l /\
              (pl:L->K) c1 = z0 /\ pl c2 = ring_sub k P z0`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:L->T) c1 IN ring_carrier a /\ h c2 IN ring_carrier a /\
    ring_of_num a t IN ring_carrier a /\
    ring_of_num (k:K ring) t IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(pa:T->K) (h (c1:L)) = z0 /\ pa (h c2) = ring_sub k P z0 /\
    pa (ring_of_num a t) = ring_of_num k t`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:T ring`; `k:K ring`; `pa:T->K`] RESIDUE_MAP_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ru") THEN
  MP_TAC(ISPECL [`k:K ring`; `P:K`; `z0:K`; `ring_of_num (k:K ring) t`]
    MLRLNT_ROOT_RESIDUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:L ring`; `ring_kernel (l,k) (pl:L->K)`; `a:T ring`; `G:X group`;
    `s:T->X->X`; `h:L->T`; `tq:T`; `ring_of_num a t:T`; `(h:L->T) c1`;
    `(h:L->T) c2`] QH_LOCAL_MODULE_QUADRATIC_ROOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> if is_conj(concl th) then failwith "" else
      let hs = MATCH_MP RING_HOMOMORPHISM_SUB th
      and ha = MATCH_MP RING_HOMOMORPHISM_ADD th
      and hm = MATCH_MP RING_HOMOMORPHISM_MUL th in
      if fst(dest_var(rand(concl th))) <> "pa" then failwith "" else
      USE_THEN "ru" (fun ru ->
        ASM_SIMP_TAC[ru; hs; ha; hm; RING_SUB; RING_ADD; RING_MUL])) THEN
    ASM_SMT_TAC[RESIDUE_MAP_MAXIMAL_IDEAL; RESIDUE_MAP_IMP_LOCAL_RING];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:T` (X_CHOOSE_THEN `b0:T`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `a0:T` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `~ring_unit a (ring_sub a a0 ((h:L->T) c1))` THEN
    USE_THEN "ru" (fun th -> ASM_SIMP_TAC[th; RING_SUB]) THEN
    MP_TAC(ISPECL [`a:T ring`; `k:K ring`; `pa:T->K`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    SUBGOAL_THEN `(pa:T->K) a0 IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0];
    MATCH_MP_TAC MLRLNT_ROOT_OF_PAIR THEN EXISTS_TAC `b0:T` THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Section 2. THE TEXT OF THE RUNG OF LINE TYPE: the 56 clauses of the       *)
(* insert rung (mlrsqt_rung_text of FLT/ml_aut_rungsq_tside.ml) in the       *)
(* letters of the line chain (ThL, hTL, pTL, rL, FrL, piTL, MoL, eTL, BL,    *)
(* ioL, joL, dlL; the index jx; tl for qi; the rings of a type Z), with      *)
(* these changes. The representations are unramified outside Smin, all       *)
(* inserted primes qi and the tl j with jx <= j (SUC jx <= j for the lower   *)
(* level). After the clauses on the type of rL jx stands the clause on the   *)
(* lines: at every tl j, jx <= j < nl, the representation has                *)
(* ml_galois_rep_line_at for a z of the ring with residue zl j. The rank     *)
(* clause is an inequality. In the place of the inequality at the trace      *)
(* stand four clauses on alpha = alL jx (in l; residue zl jx; a root of      *)
(* X^2 - a X + tl jx, a the trace of the lower point at a Frobenius          *)
(* element; alpha^2 - 1 not 0), and the ideal of the value of dlL jx at the  *)
(* lower point is the ideal of alpha^2 - 1. Sixty clauses.                   *)
(* ========================================================================= *)

let mlrlnt_jx = `jx:num`;;
let mlrlnt_tjx = `(tl:num->num) jx`;;

let mlrlnt_tpl_unram =
 `!q. prime q /\ ~(q IN (Smin:num->bool)) /\
      (!j. j < ni ==> ~(q = (qi:num->num) j)) /\
      (!j. ix <= j /\ j < nl ==> ~(q = (tl:num->num) j))
      ==> galois_rep_unramified_at (subfield_generated (qb:A ring) {},qb)
            (I:A->A) (general_linear_group (a:Z ring))
            (rho:(A->A)->Z^2^2) q`;;

let mlrlnt_tpl_line =
 `!j. ix <= j /\ j < nl
      ==> ?z. z IN ring_carrier (a:Z ring) /\
              (pa:Z->K) z = (zl:num->K) j /\
              ml_galois_rep_line_at (subfield_generated (qb:A ring) {},qb)
                (I:A->A) a (rho:(A->A)->Z^2^2) ((tl:num->num) j) z`;;

let mlrlnt_rung_text =
  let cl0 = conjuncts mlrsqt_rung_text in
  if length cl0 <> 56 then failwith "mlrlnt_rung_text: 56 clauses" else
  let fv0 = frees mlrsqt_rung_text in
  let tyz = [`:Z`,`:T`] in
  let ren = map (fun (old,nw) ->
      let ty = type_subst tyz (type_of(mlrsqt_var fv0 old)) in
      mk_var(nw,ty),mk_var(old,ty))
    ["ThI","ThL"; "hTI","hTL"; "pTI","pTL"; "rT","rL"; "FrI","FrL";
     "piTI","piTL"; "MoI","MoL"; "eTI","eTL"; "BI","BL"; "imI","ioL";
     "jmI","joL"; "dlI","dlL"] in
  let ls tm =
    vsubst (ren @ [mlrlnt_jx,mlrsqt_kk; `tl:num->num`,`qi:num->num`])
           (inst tyz tm) in
  let c n = ls(el (n - 1) cl0) in
  let fl = frees(ls mlrsqt_rung_text) in
  let at nm ix = mk_comb(mlrsqt_var fl nm,ix) in
  let sj = mk_comb(`SUC`,mlrlnt_jx) in
  let tpl_at ix tpl =
    vsubst [at "ThL" ix,`a:Z ring`; at "pTL" ix,`pa:Z->K`;
            at "rL" ix,`rho:(A->A)->Z^2^2`; ix,`ix:num`] tpl in
  let unram ix = tpl_at ix mlrlnt_tpl_unram in
  let line = tpl_at mlrlnt_jx mlrlnt_tpl_line in
  let fv,b48 = dest_forall(c 48) in
  let frob = lhand b48 in
  let tr = find_term (fun s ->
    match strip_comb s with
      Const("ring_matrix_trace",_),[_;_] -> true
    | _ -> false) b48 in
  let al = `(alL:num->L) jx` in
  let sq = vsubst [al,`al:L`] `ring_pow (l:L ring) al 2` in
  let unit = vsubst [sq,`sq:L`] `ring_sub (l:L ring) sq (ring_1 l)` in
  let alpha =
   [vsubst [al,`al:L`] `(al:L) IN ring_carrier (l:L ring)`;
    vsubst [al,`al:L`] `(pl:L->K) al = (zl:num->K) jx`;
    mk_forall(fv,mk_imp(frob,
      vsubst [al,`al:L`; sq,`sq:L`; tr,`tr:L`]
       `ring_add (l:L ring) (ring_sub l sq (ring_mul l tr al))
                 (ring_of_num l ((tl:num->num) jx)) = ring_0 l`));
    mk_neg(mk_eq(unit,`ring_0 (l:L ring)`))] in
  let _,b54 = dest_forall(c 54) in
  let i100 = mk_eq(lhs(rand b54),
               vsubst [unit,`u:L`] `ideal_generated (l:L ring) {u}`) in
  let rank_le t = mk_binop `(<=):num->num->bool` (lhs t) (rhs t) in
  let cls =
    map c (1--7) @ [unram mlrlnt_jx] @ map c (9--12) @ [line] @
    map c (13--26) @ [rank_le (c 27)] @ map c (28--34) @ [unram sj] @
    map c (36--47) @ alpha @ map c (49--53) @ [i100; c 55; c 56] in
  if length cls <> 60 then failwith "mlrlnt_rung_text: 60 clauses" else cls;;

(* ========================================================================= *)
(* Section 3. The statement. Letters: l the coefficient ring, k its residue  *)
(* field, pl the residue map; N the lower level, N * tl jx the upper level;  *)
(* primed letters belong to the upper level; (Ti, sT, eI) the image ring of  *)
(* a level, pTi its residue map, piTi its point.                             *)
(* ========================================================================= *)

(* The clauses that tie the level N to the two chains. *)

let mlrlnt_frame =
 [`jx < nl`;
  `(p:num) IN Smin`;
  `~(p divides N)`;
  `~((tl:num->num) jx = p)`;
  `!q. prime q /\ q divides N
       ==> q IN Smin \/ (?j. j < ni /\ q = (qi:num->num) j) \/
           (?j. SUC jx <= j /\ j < nl /\ q = (tl:num->num) j)`;
  `!q. q IN Smin /\ ~(q = p)
       ==> prime q /\ q divides N /\ ~(q EXP 2 divides N)`;
  `!q. prime q
       ==> valuation_lies_over (qb:A ring)
             ((Vq:num->A->bool) q,(M:num->A->bool) q) q`];;

(* The residue map pb of an image ring; a point x of an image ring reduces  *)
(* to the residual character; two points agree on the T_l.                  *)

let mlrlnt_tie_tpl =
 `!x. x IN ring_carrier (a:TT ring)
      ==> (pb:Z->K) ((f:TT->Z) x) = (pa:TT->K) x`;;

let mlrlnt_red_tpl =
 `!t. t IN ring_carrier (ha:((complex->complex)->complex->complex)ring)
      ==> (pl:L->K) ((x:Z->L) ((f:TT->Z)
            ((pj:((complex->complex)->complex->complex)->TT) t))) =
          (th:((complex->complex)->complex->complex)->K) t`;;

let mlrlnt_compat_tpl =
 `!l1. prime l1 /\ ~(l1 IN (sp:num->bool))
       ==> (x':Z->L) ((f':TT->Z)
             ((pj':((complex->complex)->complex->complex)->TT)
              (heckerest (N * (tl:num->num) jx) (hecke l1 2)))) =
           (x:Z->L) ((f:TT->Z)
             ((pj:((complex->complex)->complex->complex)->TT)
              (heckerest N (hecke l1 2))))`;;

let mlrlnt_outer_names =
  ["qb"; "k"; "r"; "Smin"; "p"; "Vq"; "M"; "l"; "pl"; "ni"; "qi"; "nl";
   "tl"; "zl"; "jx"; "N"; "sp"; "theta"; "thetabar"; "l0"; "theta'";
   "thetabar'"; "eT"; "bT"; "n"; "es"; "ms"; "i0"; "pik"; "e";
   "eT'"; "bT'"; "n'"; "es'"; "ms'"; "i0'"; "pik'"; "e'"; "LT"; "LT'";
   "Ti"; "sT"; "eI"; "pTi"; "piTi"; "Ti'"; "sT'"; "eI'"; "pTi'"; "piTi'";
   "rT"; "rT'"];;

(* A list of terms without repetitions up to alpha (the first stays). *)

let rec mlrlnt_uniq (l:term list) =
  match l with
    [] -> []
  | h::t -> h :: mlrlnt_uniq (filter (fun x -> not(aconv x h)) t);;

(* The redexes whose operator is one of the terms lams are reduced. *)

let mlrlnt_beta_at (lams:term list) (tm:term) =
  let conv t =
    match t with
      Comb(f,_) when exists (fun x -> aconv x f) lams -> BETA_CONV t
    | _ -> failwith "mlrlnt_beta_at" in
  rand(concl(TOP_DEPTH_CONV conv tm));;

(* ------------------------------------------------------------------------- *)
(* The hypotheses and the 60 clauses from the statements of the theorems on  *)
(* the maps (maps_tm), on the ranks (rank_tm) and on the representation      *)
(* (rho_tm). Result: the outer variables (tq and a last), the blocks of the  *)
(* hypotheses, the two witnesses, the 60 clauses at the data with variables  *)
(* dl and al, the seven clauses of the maps, the conclusions of the rank     *)
(* theorem at the two levels, and (dl, its value, al, its value).            *)
(* ------------------------------------------------------------------------- *)

let mlrlnt_core_build (maps_tm:term) (rank_tm:term) (rho_tm:term) =
  let jx = mlrlnt_jx and tj = mlrlnt_tjx in
  let lv = `l:L ring` in
  let ren = mlrsqt_rename_bound "l" "l1" in
  let ringty tm s =
    hd(snd(dest_type(type_of(mlrsqt_var (fst(strip_forall tm)) s)))) in
  (* the maps at O := l, q := tl jx *)
  let maps1 = inst [`:L`,ringty maps_tm "O"; `:K`,ringty maps_tm "k"]
                   maps_tm in
  let bvs,bbod = strip_forall maps1 in
  let bv = mlrsqt_var bvs in
  let bsub = vsubst [lv,bv "O"; tj,bv "q"] in
  let bcs = map (ren o bsub) (conjuncts(lhand bbod)) in
  if length bcs <> 70 then failwith "mlrlnt_core_build: the maps" else
  let link = map (fun i -> el i bcs) (17--26)
  and mextra = map (fun i -> el i bcs) (65--69) in
  let ims,mbody = strip_exists(ren(bsub(rand bbod))) in
  let im = el 0 ims and jm = el 1 ims in
  let mcls = conjuncts mbody in
  if length mcls <> 7 then failwith "mlrlnt_core_build: seven clauses" else
  let av = lhand(el 0 mextra) and tq = lhand(el 1 mextra) in
  (* the two levels: the antecedents of the rank theorem *)
  let rk1 = inst [`:L`,ringty rank_tm "O"; `:K`,ringty rank_tm "k"]
                 rank_tm in
  let kvs,kbod = strip_forall rk1 in
  let kv = mlrsqt_var kvs in
  let ksub = ren o vsubst [lv,kv "O"] in
  let lev = map ksub (conjuncts(lhand kbod))
  and rkc = map ksub (conjuncts(rand kbod)) in
  if length lev <> 47 || length rkc <> 3
  then failwith "mlrlnt_core_build: the rank theorem" else
  let primed = map (fun s -> let x = kv s in mk_var(s ^ "'",type_of x),x)
    ["theta"; "thetabar"; "eT"; "bT"; "n"; "es"; "ms"; "i0"; "pik"; "e";
     "LT"; "Ti"; "sT"; "eI"; "piTi"] in
  let up = vsubst
    ((mk_binop `( * ):num->num->num` `N:num` tj,`N:num`) :: primed) in
  let lev' = map up lev and rkc' = map up rkc in
  let v' s = fst(find (fun (_,x) -> fst(dest_var x) = s) primed) in
  let ti = kv "Ti" and st = kv "sT" and ei = kv "eI"
  and piti = kv "piTi" in
  let ti' = v' "Ti" and st' = v' "sT" and ei' = v' "eI"
  and piti' = v' "piTi" in
  let tyz = hd(snd(dest_type(type_of ti))) in
  let pti = mk_var("pTi",mk_fun_ty tyz `:K`)
  and pti' = mk_var("pTi'",mk_fun_ty tyz `:K`) in
  let tpl tm = inst [mlrsqt_ty_th,`:TT`; tyz,`:Z`] tm in
  let tv tm s = mlrsqt_var (frees tm) s in
  let th = mlrsqt_th_n and ht = mlrsqt_ht_n and pt = mlrsqt_pt_n
  and pj = mlrsqt_pj_n and ha = mlrsqt_ha_n and mo = mlrsqt_mo_n in
  let thetav = `theta:((complex->complex)->complex->complex)->K` in
  (* the residue maps of the image rings *)
  let tie0 = tpl mlrlnt_tie_tpl in
  let tie = vsubst [th,tv tie0 "a"; pti,tv tie0 "pb"; st,tv tie0 "f";
                    pt,tv tie0 "pa"] tie0 in
  let tie' = vsubst [pti',pti] (up tie) in
  (* the clauses on the representations *)
  let rho1 = inst [`:A`,ringty rho_tm "k"; `:L`,ringty rho_tm "O";
                   `:K`,ringty rho_tm "kf"] rho_tm in
  let rvs,rbod = strip_forall rho1 in
  let rv = mlrsqt_var rvs in
  let rT,rcl = dest_exists(rand rbod) in
  let rT' = mk_var("rT'",type_of rT) in
  let rsub = vsubst [`qb:A ring`,rv "k"; lv,rv "O"; `k:K ring`,rv "kf";
                     `r:(A->A)->K^2^2`,rv "rbar"; `p:num`,rv "lam"] in
  let rho = map ren (conjuncts(rsub rcl)) in
  let rho' = map (vsubst [rT',rT] o up) rho in
  (* the points *)
  let red0 = tpl mlrlnt_red_tpl in
  let red = vsubst [ha,tv red0 "ha"; piti,tv red0 "x"; st,tv red0 "f";
                    pj,tv red0 "pj"; thetav,tv red0 "th"] red0 in
  let red' = up red in
  let cp0 = tpl mlrlnt_compat_tpl in
  let compat = vsubst
    [piti',tv cp0 "x'"; st',tv cp0 "f'"; up pj,tv cp0 "pj'";
     piti,tv cp0 "x"; st,tv cp0 "f"; pj,tv cp0 "pj"] cp0 in
  (* the 60 clauses at the data; dl and al are variables *)
  let body1 = inst [tyz,`:Z`; mlrsqt_ty_x,`:X`]
                   (list_mk_conj mlrlnt_rung_text) in
  let fv = mlrsqt_var (frees body1) in
  let suc = mk_comb(`SUC`,jx) in
  let at nm ix = mk_comb(fv nm,ix) in
  let cv = `c:L` and gv = `g:A->A` in
  let hti = mk_abs(cv,mk_comb(st,mk_comb(ht,cv))) in
  let hti' = up hti in
  let rI = mk_abs(gv,list_mk_icomb "ring_matrix_map" [st; mk_comb(rT,gv)]) in
  let rI' = vsubst [rT',rT] (up rI) in
  let dl = mk_var("dl",tyz) and al = `al:L` in
  let sub =
    [ti',at "ThL" jx; ti,at "ThL" suc;
     hti',at "hTL" jx; hti,at "hTL" suc;
     pti',at "pTL" jx; pti,at "pTL" suc;
     rI',at "rL" jx; rI,at "rL" suc;
     mlrsqt_frobset,at "FrL" jx;
     piti',at "piTL" jx; piti,at "piTL" suc;
     up mo,at "MoL" jx; mo,at "MoL" suc;
     ei',at "eTL" jx; ei,at "eTL" suc;
     v' "bT",at "BL" jx; kv "bT",at "BL" suc;
     im,at "ioL" jx; jm,at "joL" jx; dl,at "dlL" jx; al,at "alL" jx] in
  let clauses = map (mlrlnt_beta_at [hti; hti'; rI; rI'])
                    (conjuncts(subst sub body1)) in
  if length clauses <> 60 then failwith "mlrlnt_core_build: 60" else
  (* the values of dl and of alpha *)
  let dlx = rand(rator(rand(rand(snd(dest_forall(el 4 mcls)))))) in
  let dlt = mk_comb(st,dlx) and alt = mk_comb(piti,mk_comb(st,av)) in
  (* tq is the trace of rT at the Frobenius elements at tl jx *)
  let tr0 = inst [mlrsqt_ty_th,`:T`] mlrsqt_trace_tpl in
  let tq3 = vsubst [tj,tv tr0 "q0"; th,tv tr0 "a"; rT,tv tr0 "rr";
                    tq,tv tr0 "tq"] tr0 in
  (* the blocks *)
  let setting =
    [`qbar_setting (qb:A ring)`; `FINITE (sp:num->bool)`; `(p:num) IN sp`;
     `FINITE (ring_carrier (k:K ring))`] in
  let lineh =
    [mk_comb(mk_comb(`(IN):num->(num->bool)->bool`,tj),v' "LT");
     mk_eq(mk_comb(v' "thetabar",mk_comb(`INL:num->num+int`,tj)),
           `(zl:num->K) jx`);
     el 12 clauses] in
  let blocks =
    [setting; lev; lev'; link; [tie; tie']; rho; rho';
     [red; red'; compat]; mlrlnt_frame; lineh; mextra @ [tq3];
     map (fun i -> el i bcs) ((0--16) @ (27--64))] in
  let allv = freesl (flat blocks @ clauses) in
  let outer = map (mlrsqt_var allv) mlrlnt_outer_names @ [tq; av] in
  let left = subtract allv (outer @ [im; jm; dl; al]) in
  if left <> [] then
    failwith ("mlrlnt_core_build: free " ^ fst(dest_var(hd left))) else
  outer,blocks,(im,jm),clauses,mcls,(rkc,rkc'),(dl,dlt,al,alt);;

let mlrlnt_core_statement
      (outer,blocks,(im,jm),clauses,mcls,rks,(dl,dlt,al,alt)) =
  list_mk_forall(outer,
    mk_imp(list_mk_conj(mlrlnt_uniq(flat blocks)),
           list_mk_exists([im; jm],
             vsubst [dlt,dl; alt,al] (list_mk_conj clauses))));;

(* ========================================================================= *)
(* Section 4. The derivation of the statement from the conjunction of its    *)
(* hypotheses: every cited theorem is specialized at the letters by the      *)
(* names of its variables and its antecedents are found, up to alpha, among  *)
(* the hypotheses and the facts derived so far (the tools of                 *)
(* FLT/ml_aut_rungsq_tside.ml).                                              *)
(* ========================================================================= *)

(* |- s = t gives |- s SUBSET t. *)

let mlrlnt_subset_of_eq (th:thm) =
  GEN_REWRITE_RULE LAND_CONV [SYM th] (ISPEC (rand(concl th)) SUBSET_REFL);;

(* |- !x. P x ==> Q x gives |- !x. P x ==> R x by a rule that makes R x    *)
(* from the variable, |- P x and |- Q x.                                    *)

let mlrlnt_under (th:thm) (rule:term->thm->thm->thm) =
  let x,b = dest_forall(concl th) in
  let x' = genvar(type_of x) in
  let asm = vsubst [x',x] (lhand b) in
  let ha = ASSUME asm in
  GEN x' (DISCH asm (rule x' ha (MP (SPEC x' th) ha)));;

(* The passage of a term to the upper level. *)

let mlrlnt_upt =
  vsubst [`N * (tl:num->num) jx`,`N:num`;
          `theta':((complex->complex)->complex->complex)->K`,
          `theta:((complex->complex)->complex->complex)->K`;
          `thetabar':num+int->K`,`thetabar:num+int->K`];;


(* ------------------------------------------------------------------------- *)
(* The clauses of ONE LEVEL for its image ring (up = false: the level N,     *)
(* the clauses 29 to 48; up = true: the level N * tl jx, the clauses 1 to 7, *)
(* 9, 14 to 24, 27 and the equation behind 28). pool = the hypotheses and    *)
(* the facts of the setting; blocks = the blocks of the statement.           *)
(* ------------------------------------------------------------------------- *)

let mlrlnt_level (up:bool) (outer:term list) (blocks:term list list)
                 (pool:thm list) =
  let ov = mlrsqt_var outer in
  let l = ov "l" and k = ov "k" and pl = ov "pl" and qb = ov "qb" in
  let pr s = if up then ov (s ^ "'") else ov s in
  let upt tm = if up then mlrlnt_upt tm else tm in
  let th = upt mlrsqt_th_n and ht = upt mlrsqt_ht_n and pt = upt mlrsqt_pt_n
  and mo = upt mlrsqt_mo_n in
  let ti = pr "Ti" and st = pr "sT" and ei = pr "eI" and pti = pr "pTi"
  and piti = pr "piTi" and rt = pr "rT" in
  let lb = if up then 2 else 1 and rb = if up then 6 else 5 in
  let hy i j = mlrsqt_from_pool pool (el j (el i blocks)) in
  let nsub = ["O",l] @
    (if up then
       ["N",upt `N:num`] @
       map (fun s -> s,ov (s ^ "'"))
        ["theta"; "thetabar"; "eT"; "bT"; "n"; "es"; "ms"; "i0"; "pik"; "e";
         "LT"; "Ti"; "sT"; "eI"; "piTi"]
     else []) in
  let use = mlrsqt_use outer and useb = mlrsqt_use_beta outer in
  (* the local algebra and its image ring: clauses 1 to 6 *)
  let ring = CONJUNCTS(use pool nsub ML_T1_RING) in
  let epi = hy lb 42 and tie = hy 4 (if up then 1 else 0) in
  let sth = MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM epi in
  let irc = CONJUNCTS(use (ring @ pool)
    ["l",l; "k",k; "pl",pl; "a",th; "h",ht; "pa",pt; "b",ti; "f",st;
     "pb",pti] MLRLNT_IMAGE_RING_CLAUSES) in
  let facts = CONJUNCTS(use pool nsub MLCL_IMAGE_RING_FACTS) in
  let pid = CONJUNCT1(REWRITE_RULE[DVR]
              (mlrsqt_from_pool pool (mk_comb(`DVR:L ring->bool`,l)))) in
  let hti = rand(concl(el 1 irc)) in
  let ff = BETA_RULE(ISPECL [l; ti; hti] MLPR_FINITE_ALGEBRA_FINITE_FREE) in
  let basis = REWRITE_RULE[finite_free_module; algebra_module]
                (mlrsqt_mp (pid :: facts) ff) in
  (* the representation: clauses 7 and 9, the unramified primes *)
  let adic = hy rb 0 in
  let hom = MATCH_MP MLRSQT_ADIC_HOMOMORPHISM adic in
  let gg = fst(dest_pair(rand(rator(concl hom)))) in
  let k0,idm =
    let kq = rand(rator(gg)) in fst(dest_pair kq),rand gg in
  let kid = MATCH_MP MLRSQT_KERNEL_IDEAL (el 0 ring)
  and kid' = MATCH_MP MLRSQT_KERNEL_IDEAL (el 0 irc) in
  let jt = rand(concl kid) and ji = rand(concl kid') in
  let kim = mlrlnt_subset_of_eq (use pool
    ["a",th; "b",ti; "k",k; "f",st; "pa",pt; "pb",pti]
    MLRLNT_IMAGE_KERNEL) in
  let adici = mlrsqt_mp [adic; sth; kid; kid'; kim]
    (ISPECL [k0; qb; idm; th; jt; ti; ji; st; rt]
      GALOIS_REP_ADIC_BASE_CHANGE) in
  let unri = mlrlnt_under (hy rb 3) (fun q _ uq ->
    MP (ISPECL [k0; qb; idm; th; ti; st; rt; q]
         GALOIS_REP_UNRAMIFIED_AT_BASE_CHANGE) (CONJ sth uq)) in
  let resi = mlrlnt_under (hy rb 1) (fun f ha rf ->
    let m = MP (ISPECL [gg; th; rt; f] MLRLNT_REP_MATRIX) (CONJ hom ha) in
    TRANS (MP (ISPECL [th; st; pt; pti; mk_comb(rt,f)]
                MLRLNT_MATRIX_MAP_TIE) (CONJ tie m)) rf) in
  (* the point: clauses 14 to 17 *)
  let pthom = hy lb 45 and ptstr = hy lb 46 in
  let red = hy 7 (if up then 1 else 0) in
  let comp = REWRITE_RULE[o_DEF]
    (MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ sth pthom)) in
  let ptl = rand(concl comp) in
  let pc = CONJUNCTS(useb (comp :: pool) (nsub @ ["piT",ptl])
             MLT1B_POINT_CLAUSES) in
  let c16 = use (el 0 pc :: pool)
    ["a",th; "b",ti; "f",st; "pa",pt; "pb",pti; "pt",piti; "pl",pl]
    MLRLNT_POINT_REDUCTION in
  let c17 = use (el 1 pc :: pool)
    ["a",th; "b",ti; "l",l; "f",st; "pt",piti] MLRLNT_IMAGE_ANNIHILATOR in
  (* the module and the pairing: clauses 18 to 24; the ranks *)
  let mc = CONJUNCTS(use (el 1 ring :: pool)
    ["l",l; "a",th; "b",ti; "f",st; "h",ht; "G",mo; "s",pr "eT";
     "s'",ei; "B",pr "bT"] MLRLNT_MODULE_CLAUSES) in
  let rk = CONJUNCTS(use pool nsub ML_T1_CORNER_RANK_LN) in
  let cls =
    irc @ [basis; adici; resi; pthom; ptstr; c16; c17; el 4 facts;
           el 0 mc; el 1 mc; el 2 mc; el 3 mc; hy lb 40; el 4 mc] in
  cls,(ring,irc,facts,sth,hom,kid,kid',kim,unri,comp,pc,rk),
  (th,ht,pt,mo,ti,st,ei,pti,piti,rt,gg,k0,idm,jt,ji);;

(* ------------------------------------------------------------------------- *)
(* The setting, the two levels and the clauses on the types and the ranks.   *)
(* Result: the pool, the 28 clauses of the upper level, the 20 of the lower  *)
(* level, and the facts and letters of the two levels.                       *)
(* ------------------------------------------------------------------------- *)

let mlrlnt_levels (outer:term list) (blocks:term list list) (pool0:thm list) =
  let ov = mlrsqt_var outer in
  let jx = ov "jx" and l = ov "l" and k = ov "k" and pl = ov "pl"
  and qb = ov "qb" and p = ov "p" in
  let tj = mk_comb(ov "tl",jx) in
  let use = mlrsqt_use outer in
  let hy i j = mlrsqt_from_pool pool0 (el j (el i blocks)) in
  (* the setting and the frame of the upper level *)
  let qbs = CONJUNCTS(REWRITE_RULE[qbar_setting] (hy 0 0)) in
  let coeff = CONJUNCTS(use pool0 ["l",l; "k",k; "pl",pl]
                MLRSQT_COEFF_FACTS) in
  let place = MP (SPEC tj (hy 8 6)) (hy 3 0) in
  let places = use pool0 ["qb",qb; "pv",ov "Vq"; "pm",ov "M"]
                 MLRSQT_PLACES in
  let d1 = use pool0 [] MLRLNT_FRAME_UP_PRIMES in
  let d2 = use pool0 ["t",tj] MLRLNT_FRAME_UP_ONCE in
  let d3 = use pool0 ["t",tj] MLRLNT_LEVEL_NOT_DIVIDES in
  let fld = MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD (el 0 qbs) in
  let pool = [place; places; d1; d2; d3; fld] @ coeff @ qbs @ pool0 in
  (* the two levels *)
  let lo,lof,lot = mlrlnt_level false outer blocks pool
  and up,upf,upt = mlrlnt_level true outer blocks pool in
  let (ring,irc,facts,sth,hom,kid,kidi,kim,unri,comp,pc,rk) = lof
  and (ring',irc',facts',sth',hom',kid',kidi',kim',unri',comp',pc',rk') =
    upf in
  let (th,ht,pt,mo,ti,st,ei,pti,piti,rt,gg,k0,idm,jt,ji) = lot
  and (th',ht',pt',mo',ti',st',ei',pti',piti',rt',_,_,_,jt',ji') = upt in
  let n' = mlrlnt_upt `N:num` in
  let ri = rand(concl(el 6 lo)) and ri' = rand(concl(el 6 up)) in
  (* unramified outside the levels *)
  let c8 = use (unri' :: pool) ["a",ti'; "rT",ri'; "N",n'; "ix",jx]
             MLRLNT_UNRAMIFIED_FORM
  and c36 = use (unri :: pool) ["a",ti; "rT",ri; "ix",mk_comb(`SUC`,jx)]
              MLRLNT_UNRAMIFIED_FORM in
  (* the determinant, flat at p, unipotent on Smin *)
  let c10 = mlrsqt_mp (sth' :: kim' :: hom' :: pool)
    (ISPECL [k0; qb; idm; th'; jt'; ti'; ji'; st'; rt'; p]
      GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE) in
  let fin' = REWRITE_RULE[MATCH_MP IDEAL_POW_1 kidi']
    (use (el 0 irc' :: el 3 irc' :: pool)
       ["r",ti'; "p",pti'; "n",`1`] RESIDUE_MAP_FINITE_QUOTIENT_IDEAL_POW) in
  let gal =
    let g' = genvar(type_of idm) in
    let asm = mk_comb(mk_icomb(`(IN):A->(A->bool)->bool`,g'),
                      mk_icomb(`group_carrier:A group->A->bool`,gg)) in
    let mg = GEN g' (DISCH asm (MP (ISPECL [gg; th'; rt'; g']
               MLRLNT_REP_MATRIX) (CONJ hom' (ASSUME asm)))) in
    let e = use pool ["k",qb] RAT_LOCALIZED_AT_GALOIS_GROUP in
    SUBS [SYM e] mg in
  let c11 = mlrsqt_mp ([sth'; fin'; gal; MP (hy 6 7) d3] @ pool)
    (ISPECL [k0; qb; idm; th'; jt'; ti'; ji'; st'; rt'; p]
      GALOIS_REP_FLAT_AT_BASE_CHANGE) in
  let uni' = mlrlnt_under (hy 6 5) (fun q _ uq ->
    MP (ISPECL [k0; qb; idm; th'; ti'; st'; rt'; q]
         GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_BASE_CHANGE)
       (end_itlist CONJ [sth'; hom'; uq])) in
  let c12 = use (uni' :: pool) ["a",ti'; "rT",ri'; "N",n']
              MLT1B_UNIPOTENT_FORM in
  (* the traces generate; the ranks *)
  let tr' = mlrsqt_first_consequent (hy 6 2) in
  let gen' = CONJUNCTS(use (hom' :: tr' :: pool)
    ["N",n'; "k",qb; "O",l; "kf",k; "theta",ov "theta'"; "rT",rt']
    MLT1_RHO_TRACES_GENERATE) in
  let matfr =
    let g' = genvar(type_of idm) in
    let sub = SPEC g' (REWRITE_RULE[SUBSET] (el 0 gen')) in
    let asm = lhand(concl sub) in
    GEN g' (DISCH asm (MP (ISPECL [gg; th'; rt'; g'] MLRLNT_REP_MATRIX)
      (CONJ hom' (MP sub (ASSUME asm))))) in
  let c26 = use (matfr :: el 1 ring' :: el 1 gen' :: pool)
    ["a",th'; "b",ti'; "f",st'; "h",ht'; "rr",rt'; "fr",mlrsqt_frobset]
    MLRLNT_TRACES_GENERATE_IMAGE in
  let c28 =
    let e = el 1 rk' in
    GEN_REWRITE_RULE LAND_CONV [SYM e] (SPEC (rand(concl e)) LE_REFL) in
  let upper =
    map (fun i -> el i up) (0--6) @ [c8; el 7 up; c10; c11; c12; hy 9 2] @
    map (fun i -> el i up) (8--18) @ [el 0 gen'; c26; el 0 rk'; c28]
  and lower =
    map (fun i -> el i lo) (0--6) @ [c36] @ map (fun i -> el i lo) (7--18) in
  pool,upper,lower,(lof,lot),(upf,upt);;

(* ------------------------------------------------------------------------- *)
(* The clauses 49 to 58 and 60 of the rung: alpha = piTi (sT a), the         *)
(* quadratic relation at the lower point, the maps, the ideal of the value   *)
(* of dl, the equal traces. rths = the seven clauses of the maps.            *)
(* ------------------------------------------------------------------------- *)

let mlrlnt_rung (outer:term list) (blocks:term list list) (pool:thm list)
                (rths:thm list) (cl:int->term) (im,jm,dlt,alt)
                ((lof,lot),(upf,upt)) =
  let ov = mlrsqt_var outer in
  let jx = ov "jx" and l = ov "l" and k = ov "k" and pl = ov "pl"
  and qb = ov "qb" in
  let tj = mk_comb(ov "tl",jx) in
  let tq = el (length outer - 2) outer and av = last outer in
  let use = mlrsqt_use outer and useb = mlrsqt_use_beta outer in
  let hy i j = mlrsqt_from_pool pool (el j (el i blocks)) in
  let (ring,irc,facts,sth,hom,kid,kidi,kim,unri,comp,pc,rk) = lof
  and (ring',irc',facts',sth',hom',kid',kidi',kim',unri',comp',pc',rk') =
    upf in
  let (th,ht,pt,mo,ti,st,ei,pti,piti,rt,gg,k0,idm,jt,ji) = lot
  and (th',ht',pt',mo',ti',st',ei',pti',piti',rt',_,_,_,jt',ji') = upt in
  let ain = hy 10 0 and tqin = hy 10 1 in
  let ptl = rand(concl comp) and ptl' = rand(concl comp') in
  let hin = MATCH_MP MLRLN_HOM_IN comp in
  (* alpha: clauses 49 and 50; the quadratic relation at the point *)
  let c49 = BETA_RULE(MP (SPEC av hin) ain)
  and tin = BETA_RULE(MP (SPEC tq hin) tqin) in
  let plal = TRANS (MP (SPEC av (el 0 pc)) ain) (hy 10 4) in
  let c50 = TRANS plal (hy 9 1) in
  let quadp = use pool
    ["a",th; "b",ti; "f",st; "pt",piti; "G",mo; "s",ov "eT"; "x",av;
     "tq",tq; "q",tj] MLRLNT_POINT_QUADRATIC in
  let evtq = rand(rator(concl tin)) in
  let nin = ISPECL [l; tj] RING_OF_NUM in
  let ntm = rand(rator(concl nin)) in
  (* clause 51: at the Frobenius elements at tl jx *)
  let q51 = MP (ISPECL [l; alt; evtq; ntm] MLRLNT_QUAD_ROOT_FORM)
               (end_itlist CONJ [c49; tin; nin; quadp]) in
  let mm = GSYM(ISPECL [piti; st] MLRLNT_MATRIX_MAP_MAP)
  and mm' = GSYM(ISPECL [piti'; st'] MLRLNT_MATRIX_MAP_MAP) in
  let trf = REWRITE_RULE[mm] (useb (comp :: hom :: pool)
    ["a",th; "pt",ptl; "r1",rt; "q",tj; "v",mk_comb(ov "Vq",tj);
     "m",mk_comb(ov "M",tj); "tq",tq] MLRSQT_TRACE_AT_FROBENIUS) in
  let c51 = mlrsqt_at_frobenius trf q51 (cl 51) in
  (* clause 52: alpha^2 is not 1 *)
  let eig = PURE_ONCE_REWRITE_RULE
    [SYM(use pool ["a",th; "b",ti; "f",st; "pt",piti; "G",mo;
                   "s",ov "eT"; "s'",ei] MLRLNT_EIGENSPACE_EQ)] (el 0 rk) in
  let ne = useb (comp :: eig :: pool)
    ["O",l; "q",tj; "tq",tq; "piT",ptl] ML_T1_HECKE_AT_Q_NE in
  let c52 = MP (ISPECL [l; alt; evtq; ntm] MLRLNT_ALPHA_NE)
               (end_itlist CONJ [c49; tin; nin; quadp; ne]) in
  (* the maps: clauses 53 to 57 *)
  let pool1 = el 1 ring :: el 1 ring' :: pool in
  let c53 = use (el 0 rths :: pool1)
    ["a",th; "h",ht; "f",st; "G",mo; "s",ov "eT"; "s'",ei; "a1",th';
     "h1",ht'; "f1",st'; "G1",mo'; "t",ov "eT'"; "t'",ei'; "u",im]
    MLRLNT_RUNG_HOM
  and c54 = use (el 1 rths :: pool1)
    ["a",th'; "h",ht'; "f",st'; "G",mo'; "s",ov "eT'"; "s'",ei'; "a1",th;
     "h1",ht; "f1",st; "G1",mo; "t",ov "eT"; "t'",ei; "u",jm]
    MLRLNT_RUNG_HOM in
  let dlx = rand dlt in
  let dlin = MP (ISPECL [th; av; tq; tj] MLRLNT_DL_CARRIER)
                (CONJ ain tqin) in
  let c56 = MP (SPEC dlx (MATCH_MP MLRLN_HOM_IN sth)) dlin in
  let c57 = mlrlnt_under (el 4 rths) (fun x hx e ->
    TRANS e (SYM(MP (SPECL [dlx; x] (hy 1 44)) (CONJ dlin hx)))) in
  (* clause 58: the ideal of the value of dl *)
  let ltc = CONJUNCTS(MP (SPEC tj (hy 2 22)) (hy 9 0)) in
  let nz = SUBS [SYM plal] (el 3 ltc)
  and nsq = SUBS [SYM plal] (MP (el 4 ltc) (hy 8 3)) in
  let units = CONJUNCTS(MP (ISPECL [l; k; pl; alt; tj] MLRLNT_UNITS)
    (end_itlist CONJ
      [mlrsqt_from_pool pool (el 6 (el 1 blocks)); c49; nz; nsq])) in
  let c58 = MP (BETA_RULE(ISPECL [th; l; ptl; av; tq; tj]
                 MLRLN_DELTA_IDEAL))
    (end_itlist CONJ [comp; ain; tqin; quadp; el 0 units; el 1 units]) in
  (* clause 60: equal traces *)
  let pk = useb (comp :: el 0 pc :: pool)
    ["a",th; "rs",pt; "pt",ptl] MLRSQT_POINT_KERNEL
  and pk' = useb (comp' :: el 0 pc' :: pool)
    ["a",th'; "rs",pt'; "pt",ptl'] MLRSQT_POINT_KERNEL in
  let ttl = mlrsqt_compat_ttl (hy 7 2) (ov "N") (mlrlnt_upt `N:num`)
              (ov "sp") in
  let lam_of th0 =
    let vs,bod = strip_forall(concl th0) in
    mk_abs(hd vs,rand(lhand(rand bod))) in
  let c60 = REWRITE_RULE[mm; mm']
    (useb ([kid; kid'; pk; pk'; ttl; comp; comp'] @ pool)
      ["a1",th'; "j1",jt'; "a2",th; "j2",jt; "jl",rand(concl pk);
       "pt1",ptl'; "pt2",ptl; "r1",rt'; "r2",rt; "sx",ov "sp";
       "t1",lam_of (hy 6 2); "t2",lam_of (hy 5 2)] MLRSQT_TRACES_EQ) in
  [c49; c50; c51; c52; c53; c54; el 2 rths; c56; c57; c58],c60,
  (quadp,c53);;

(* ------------------------------------------------------------------------- *)
(* Clause 59: io maps the part of the lower module killed by the kernel of   *)
(* the lower point onto the part of the upper module killed by the kernel of *)
(* the upper point (MLRSQ_EIGENSPACE_IMAGE for the image rings; the upper    *)
(* ring is generated by l and the images of the T_l1, and the partner of     *)
(* such a generator is the image of T_m for a prime m with the same image).  *)
(* facts = thirty theorems, in the order of the labels below.                *)
(* ------------------------------------------------------------------------- *)

let mlrlnt_eigen_labels =
  ["dvr"; "res"; "adc"; "hi"; "hi'"; "mi"; "mi'"; "bi"; "bi'"; "ioh"; "ph";
   "ph'"; "ps"; "ps'"; "sat"; "tie"; "tie'"; "hT"; "hT'"; "gen'"; "cmp";
   "tl"; "epi"; "epi'"; "pj"; "pj'"; "rk"; "rk'"; "pr"; "pr'"];;

let mlrlnt_eigen (outer:term list) (facts:thm list) (c59:term)
                 (th,ht,mo,ti,st,ei,piti) (th',ht',mo',ti',st',ei',piti')
                 (im:term) =
  let ov = mlrsqt_var outer in
  let l = ov "l" and k = ov "k" and pl = ov "pl" in
  let pj = mlrsqt_pj_n and pj' = mlrlnt_upt mlrsqt_pj_n in
  let tyz = hd(snd(dest_type(type_of ti))) in
  let tyx = hd(snd(dest_type(type_of mo))) in
  let wv = `w:L` and mv = `m:num` and l1 = `l1:num` in
  let tm n = vsubst [n,`n:num`] `heckerest n (hecke (m:num) 2)` in
  let gm = mk_comb(st,mk_comb(pj,tm `N:num`))
  and gm' = mk_comb(st',mk_comb(pj',tm (mlrlnt_upt `N:num`))) in
  let av = mk_var("a",tyz) in
  let sel a = mk_select(mv,list_mk_conj
    [`prime m`; `~(m IN (sp:num->bool))`; mk_eq(a,gm')]) in
  let ptn = mk_abs(av,vsubst [sel av,mv] gm) in
  let gen = el 19 facts in
  let gs = rand(rand(rand(lhand(concl gen)))) in
  let hti = rand(concl(el 3 facts)) and hti' = rand(concl(el 4 facts)) in
  let vv = mk_var("v",tyx) and xx = mk_var("x",tyx)
  and v1 = mk_var("v1",tyx) in
  let a1 = vsubst [l1,mv] gm' in
  let goal = mk_imp(list_mk_conj(map concl facts),c59) in
  let hw = mk_comb(ht,wv) and hw' = mk_comb(ht',wv) in
  let inr x r = mk_comb(mk_icomb(`(IN):A->(A->bool)->bool`,x),
                        mk_icomb(`ring_carrier:A ring->A->bool`,r)) in
  let ing x g = mk_comb(mk_icomb(`(IN):A->(A->bool)->bool`,x),
                        mk_icomb(`group_carrier:A group->A->bool`,g)) in
  let pjm = mk_comb(pj,tm `N:num`)
  and pjm' = mk_comb(pj',tm (mlrlnt_upt `N:num`)) in
  let th0 = prove(goal,
    DISCH_THEN(fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
      (zip mlrlnt_eigen_labels (CONJUNCTS th))) THEN
    MP_TAC(ISPECL [l; k; pl] DVR_RESIDUE_MAP_UNIFORMIZER_DATA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN wv (fun th ->
      let cs = CONJUNCTS th in
      LABEL_TAC "win" (el 0 cs) THEN LABEL_TAC "wmax" (el 3 cs))) THEN
    SUBGOAL_THEN (mk_conj(inr hw th,inr hw' th')) STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "hT" (fun th -> MATCH_MP_TAC(MATCH_MP MLRLN_HOM_IN th));
        USE_THEN "hT'" (fun th -> MATCH_MP_TAC(MATCH_MP MLRLN_HOM_IN th))]
      THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN
    MP_TAC(ISPECL [l; ti; hti; mo; ei; ti'; hti'; mo'; ei'; im; piti;
                   piti'; wv; gs; ptn] MLRSQ_EIGENSPACE_IMAGE) THEN
    REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[LE_REFL] THEN
    ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [vv; xx] THEN STRIP_TAC THEN
      USE_THEN "sat" (MP_TAC o SPECL [wv; vv; xx]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "tie'" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC v1 THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      USE_THEN "tie" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
    X_GEN_TAC l1 THEN STRIP_TAC THEN
    ABBREV_TAC (mk_eq(mv,sel a1)) THEN
    SUBGOAL_THEN (list_mk_conj
      [`prime m`; `~(m IN (sp:num->bool))`; mk_eq(a1,gm')])
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "m" THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC l1 THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_conj(inr pjm th,inr pjm' th')) STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "pj" (fun th -> MATCH_MP_TAC(MATCH_MP MLRLN_HOM_IN th));
        USE_THEN "pj'" (fun th -> MATCH_MP_TAC(MATCH_MP MLRLN_HOM_IN th))]
      THEN MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "epi'" (fun th -> MATCH_MP_TAC(MATCH_MP MLRLN_HOM_IN
        (MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM th))) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "epi" (fun th -> MATCH_MP_TAC(MATCH_MP MLRLN_HOM_IN
        (MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM th))) THEN
      ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN USE_THEN "cmp" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC xx THEN DISCH_TAC THEN
      SUBGOAL_THEN (ing (mk_comb(im,xx)) mo') ASSUME_TAC THENL
       [USE_THEN "ioh" (fun th ->
          MATCH_MP_TAC(REWRITE_RULE[FST; SND]
            (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "tie" (fun t1 -> USE_THEN "tie'" (fun t2 ->
        USE_THEN "tl" (fun t3 -> ASM_SIMP_TAC[t1; t2; t3])))]) in
  MP th0 (end_itlist CONJ facts);;

(* ------------------------------------------------------------------------- *)
(* THE DERIVATION of the statement built by mlrlnt_core_build: the 48        *)
(* clauses of the two levels, the 12 clauses of the rung for the maps of     *)
(* maps_th, the two witnesses.                                               *)
(* ------------------------------------------------------------------------- *)

let mlrlnt_report_clauses (clauses:term list) (ths:thm list) =
  print_string ("@@MLRLNT clauses: " ^ string_of_int ((length clauses)) ^ " asked, " ^ string_of_int ((length ths)) ^ " derived@@\n");
  let m = min (length clauses) (length ths) in
  do_list (fun i ->
    if not(aconv (el i clauses) (concl(el i ths))) then
      print_string ("@@MLRLNT clause " ^ string_of_int ((i + 1)) ^ " differs@@\n"))
    (0--(m - 1));;

let mlrlnt_core_prove (maps_th:thm)
      ((outer,blocks,(im,jm),clauses,mcls,rks,(dl,dlt,al,alt)) as parts) =
  let stm = mlrlnt_core_statement parts in
  let hyp_tm = list_mk_conj(mlrlnt_uniq(flat blocks)) in
  let pool0 = CONJUNCTS(ASSUME hyp_tm) in
  let ov = mlrsqt_var outer in
  let tj = mk_comb(ov "tl",ov "jx") in
  let cls = map (vsubst [dlt,dl; alt,al]) clauses in
  let cl i = el (i - 1) cls in
  let pool,upper,lower,lv,lv' = mlrlnt_levels outer blocks pool0 in
  let hy i j = mlrsqt_from_pool pool (el j (el i blocks)) in
  (* the maps *)
  let maps = mlrsqt_use outer pool ["O",ov "l"; "q",tj] maps_th in
  let rbody = list_mk_conj mcls in
  let rths = CONJUNCTS(ASSUME rbody) in
  let r1,c60,(quadp,c53) =
    mlrlnt_rung outer blocks pool rths cl (im,jm,dlt,alt) (lv,lv') in
  (* clause 59 *)
  let (lof,lot) = lv and (upf,upt) = lv' in
  let (ring,irc,facts,sth,hom,kid,kidi,kim,unri,comp,pc,rk) = lof
  and (ring',irc',facts',sth',hom',kid',kidi',kim',unri',comp',pc',rk') =
    upf in
  let (th,ht,pt,mo,ti,st,ei,pti,piti,rt,gg,k0,idm,jt,ji) = lot
  and (th',ht',pt',mo',ti',st',ei',pti',piti',rt',_,_,_,jt',ji') = upt in
  let efacts =
   [hy 1 4; hy 1 6; hy 1 7; el 1 irc; el 1 irc'; el 4 facts; el 4 facts';
    el 14 lower; el 18 upper; c53; hy 1 45; hy 2 45; hy 1 46; hy 2 46;
    el 5 rths; hy 1 44; hy 2 44; el 1 ring; el 1 ring'; el 3 facts';
    hy 7 2; el 3 rths; hy 1 42; hy 2 42; el 6 ring; el 6 ring'; el 2 rk;
    el 2 rk'; hy 1 3; hy 2 3] in
  let c59 = mlrlnt_eigen outer efacts (cl 59)
              (th,ht,mo,ti,st,ei,piti) (th',ht',mo',ti',st',ei',piti') im in
  (* the assembly *)
  let all_ths = upper @ lower @ r1 @ [c59; c60] in
  let cbody = list_mk_conj cls in
  let all = end_itlist CONJ all_ths in
  if not(aconv (concl all) cbody) then
    (mlrlnt_report_clauses cls all_ths;
     failwith "mlrlnt_core_prove: clauses") else
  let ex2 = mk_exists(jm,cbody) in
  let ex1 = mk_exists(im,ex2) in
  let th1 = EXISTS (ex1,im) (EXISTS (ex2,jm)
              (EQ_MP (ALPHA (concl all) cbody) all)) in
  let th2 = CHOOSE (jm,ASSUME(mk_exists(jm,rbody))) th1 in
  let th3 = CHOOSE (im,maps) th2 in
  let th4 = GENL outer (DISCH hyp_tm th3) in
  if hyp th4 = [] && aconv (concl th4) stm then th4
  else failwith "mlrlnt_core_prove: the statement";;

(* ========================================================================= *)
(* Section 5. The theorem on the 60 clauses, for given elements tq and a.    *)
(* ========================================================================= *)

let mlrlnt_parts =
  mlrlnt_core_build (concl MLRLN_RUNG_MAPS) (concl ML_T1_CORNER_RANK_LN)
                    (concl ML_T1_RHO);;

let MLRLNT_RUNG_CLAUSES = mlrlnt_core_prove MLRLN_RUNG_MAPS mlrlnt_parts;;

(* ========================================================================= *)
(* Section 6. THE RUNG THEOREM: tq is the Hecke element at tl jx, a the root *)
(* of X^2 - tq X + tl jx over zl jx.                                         *)
(* ========================================================================= *)

let MLRLNT_ROOTS_OF_UNITY = prove
 (`!(qb:A ring) p.
        algebraically_closed_field qb /\ ring_char qb = 0 /\ prime p
        ==> !n. ?z. z IN ring_carrier qb /\ ring_order qb z = p EXP n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `(p:num) EXP n`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_ZERO; EXP_EQ_0] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    SIMP_TAC[]]);;

(* The statement: the outer variables without tq and a; the hypotheses of   *)
(* the first ten blocks, zl jx in k and the line of the residual            *)
(* representation at tl jx; four witnesses.                                 *)

let mlrlnt_step_build (outer,blocks,(im,jm),clauses,mcls,rks,
                       (dl,dlt,al,alt)) =
  let resline =
   [`(zl:num->K) jx IN ring_carrier (k:K ring)`;
    `ml_galois_rep_line_at (subfield_generated (qb:A ring) {},qb) (I:A->A)
       (k:K ring) (r:(A->A)->K^2^2) ((tl:num->num) jx) ((zl:num->K) jx)`] in
  let hblocks = map (fun i -> el i blocks) (0--9) @ [resline] in
  let outer' = butlast(butlast outer) in
  let stm = list_mk_forall(outer',
    mk_imp(list_mk_conj(mlrlnt_uniq(flat hblocks)),
      list_mk_exists([im; jm; dl; al],list_mk_conj clauses))) in
  if frees stm <> [] then failwith "mlrlnt_step_build: not closed" else
  outer',hblocks,stm;;

(* THE DERIVATION: the Hecke element at tl jx (ML_T1_HECKE_AT_Q), the root   *)
(* (MLRLNT_RESIDUAL_ROOT, MLRLNT_HECKE_ROOT), the theorem of Section 5.      *)

let mlrlnt_step_prove (core_th:thm)
      ((outer,blocks,(im,jm),clauses,mcls,rks,(dl,dlt,al,alt)) as parts) =
  let outer',hblocks,stm = mlrlnt_step_build parts in
  let hyp_tm = list_mk_conj(mlrlnt_uniq(flat hblocks)) in
  let pool0 = CONJUNCTS(ASSUME hyp_tm) in
  let ov = mlrsqt_var outer' in
  let jx = ov "jx" and l = ov "l" and k = ov "k" and pl = ov "pl"
  and qb = ov "qb" and p = ov "p" in
  let tj = mk_comb(ov "tl",jx) and zj = mk_comb(ov "zl",jx) in
  let tq = el (length outer - 2) outer and av = last outer in
  let use = mlrsqt_use outer' in
  let hy i j = mlrsqt_from_pool pool0 (el j (el i hblocks)) in
  let th = mlrsqt_th_n and ht = mlrsqt_ht_n and pt = mlrsqt_pt_n
  and mo = mlrsqt_mo_n in
  (* the setting *)
  let qbs = CONJUNCTS(REWRITE_RULE[qbar_setting] (hy 0 0)) in
  let coeff = CONJUNCTS(use pool0 ["l",l; "k",k; "pl",pl]
                MLRSQT_COEFF_FACTS) in
  let place = MP (SPEC tj (hy 8 6)) (hy 3 0) in
  let pool = [place] @ coeff @ qbs @ pool0 in
  let ring = CONJUNCTS(use pool ["O",l] ML_T1_RING) in
  let hom = MATCH_MP MLRSQT_ADIC_HOMOMORPHISM (hy 5 0) in
  (* the Hecke element at tl jx *)
  let unr = mlrsqt_mp pool (SPEC tj (hy 5 3)) in
  let a1 = mlrsqt_spec outer' ["qb",qb; "O",l; "q",tj] ML_T1_HECKE_AT_Q in
  let a2 = mlrsqt_mp (unr :: pool) a1 in
  let tq0,tqb = dest_exists(concl a2) in
  let tqths = CONJUNCTS(ASSUME(vsubst [tq,tq0] tqb)) in
  (* the root over zl jx *)
  let roots = use pool ["qb",qb; "p",p] MLRLNT_ROOTS_OF_UNITY in
  let root_eq = use (roots :: hom :: ring @ tqths @ pool)
    ["a",th; "pa",pt; "t",tj; "z0",zj; "v",mk_comb(ov "Vq",tj);
     "m",mk_comb(ov "M",tj); "tq",tq] MLRLNT_RESIDUAL_ROOT in
  let ltc = CONJUNCTS(MP (SPEC tj (hy 2 22)) (hy 9 0)) in
  let nsq = SUBS [hy 9 1] (MP (el 4 ltc) (hy 8 3)) in
  let bas = hy 1 24 in
  let fgt = mk_icomb(mk_icomb(`finitely_generated_module:
              L ring->X group#(L->X->X)->bool`,l),
     mk_pair(mo,mk_abs(`c:L`,mk_comb(ov "eT",mk_comb(ht,`c:L`))))) in
  let fg = MP (prove(mk_imp(concl bas,fgt),
      REWRITE_TAC[ETA_AX] THEN
      MESON_TAC[MODULE_BASIS_IMP_FINITELY_GENERATED])) bas in
  let ntriv = REWRITE_RULE[GSYM trivial_group] (el 8 ring) in
  let rt = use (fg :: ntriv :: root_eq :: nsq :: ring @ tqths @ pool)
    ["a",th; "pa",pt; "h",ht; "G",mo; "s",ov "eT"; "t",tj; "z0",zj;
     "tq",tq] MLRLNT_HECKE_ROOT in
  let x0,xb = dest_exists(concl rt) in
  let xths = CONJUNCTS(ASSUME(vsubst [av,x0] xb)) in
  let ares = TRANS (el 1 xths) (SYM(hy 9 1)) in
  (* the theorem of Section 5 *)
  let core = mlrsqt_mp ([el 0 xths; el 2 xths; ares] @ tqths @ pool0)
               (SPECL outer core_th) in
  (* the four witnesses *)
  let ims,cb = strip_exists(concl core) in
  let im0 = el 0 ims and jm0 = el 1 ims in
  let target = vsubst [im0,im; jm0,jm] (list_mk_conj clauses) in
  if not(aconv (vsubst [dlt,dl; alt,al] target) cb) then
    failwith "mlrlnt_step_prove: the clauses" else
  let e4 = mk_exists(al,vsubst [dlt,dl] target) in
  let e3 = mk_exists(dl,mk_exists(al,target)) in
  let e2 = mk_exists(jm0,e3) in
  let e1 = mk_exists(im0,e2) in
  let th1 = EXISTS (e1,im0) (EXISTS (e2,jm0) (EXISTS (e3,dlt)
              (EXISTS (e4,alt) (ASSUME cb)))) in
  let th2 = CHOOSE (jm0,ASSUME(mk_exists(jm0,cb))) th1 in
  let th3 = CHOOSE (im0,core) th2 in
  let th4 = CHOOSE (av,rt) th3 in
  let th5 = CHOOSE (tq,a2) th4 in
  let th6 = GENL outer' (DISCH hyp_tm th5) in
  if hyp th6 = [] && aconv (concl th6) stm then th6
  else failwith "mlrlnt_step_prove: the statement";;

let ML_RUNG_LN_TSIDE = mlrlnt_step_prove MLRLNT_RUNG_CLAUSES mlrlnt_parts;;

the_interface := ml_aut_rungln_tside_saved_interface;;
type_invention_error := ml_aut_rungln_tside_saved_tie;;
