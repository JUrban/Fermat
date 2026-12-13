(* ========================================================================= *)
(* The eigen-span over the complex numbers (modularity lifting, the          *)
(* automorphic side): on H^1 of Gamma_H(L) with complex coefficients the     *)
(* operator                                                                  *)
(*     (T_l0 - (l0 + 1)) * prod over q in qs of (U_q^2 - q <dq q>)^2         *)
(* maps every class to a finite sum of common eigenvectors of the Hecke      *)
(* operators T_l, the diamonds and the operators U_q with q in qs.           *)
(*                                                                           *)
(* Notions. H^1 of Gamma_H(L) is the carrier cohcarrier_h1 L H (ring_module  *)
(* complex_ring): functions on cohcarrier_gamma_h L H with pointwise         *)
(* operations. The operators are cohcarrier_op_family L H: INL l is          *)
(* cohcarrier_hecke_t (T_l for a prime l not dividing L, U_q for a prime q   *)
(* dividing L), INR d the diamond of the unit d; cohcarrier_gens L sp is     *)
(* the set of the indices (the primes outside sp that do not divide L, the   *)
(* primes dividing L, the units), and the polynomial ring on it acts on      *)
(* H^1 by cohcarrier_heckedata_op_alg_hom. The constants mlcar_sums,         *)
(* mlcar_gens, mlcar_eigen, mlcar_epoly and mlcar_eigenspan are those of     *)
(* FLT/ml_aut_reducedtq.ml: mlcar_eigen is the set of the classes that       *)
(* are eigenvectors of every operator of mlcar_gens L sp qs (all indices     *)
(* except the U_q with q outside qs), mlcar_epoly the polynomial above and   *)
(* mlcar_eigenspan the statement that its operator maps H^1 to the sums of   *)
(* members of mlcar_eigen.                                                   *)
(*                                                                           *)
(* Main theorem.                                                             *)
(*                                                                           *)
(*   MLCAR_EIGENSPAN_COMPLEX                                                 *)
(*     Let p be an odd prime, L a nonzero level, vs a set of primes that     *)
(*     divide L exactly once, H = cohcarrier_tw_units p L vs the subgroup    *)
(*     of the units modulo L of a Taylor-Wiles level, l0 a prime outside sp  *)
(*     with l0 = 1 modulo L, qs a finite set of primes that divide L         *)
(*     exactly once and dq q a unit modulo L with dq q = q modulo L / q.     *)
(*     Then mlcar_eigenspan complex_ring L H sp l0 dq qs.                    *)
(*                                                                           *)
(*   MLES_PARABOLIC_SUMS is the same for the product over qs alone, on a     *)
(*   parabolic class, for any subgroup H such that every Dirichlet           *)
(*   character modulo L that is trivial on H has odd order and is trivial    *)
(*   on the residues = 1 modulo a divisor m of L all of whose primes divide  *)
(*   L exactly once; MLES_TW_UNITS_CHARACTER says that the group of the      *)
(*   Taylor-Wiles level has this property.                                   *)
(*                                                                           *)
(* The proof.                                                                *)
(*                                                                           *)
(* 1. T_l0 - (l0 + 1) maps every class to a parabolic class                  *)
(*    (COHCARRIER_HECKE_T_SUB_SMUL_MEM_PARABOLIC_HOMS_GAMMA_H).              *)
(* 2. The diamond of a unit d is f |-> f o kp with kp the conjugation by a   *)
(*    matrix of Gamma_0(L) (MLES_DIAMOND_SUBST), so it passes through        *)
(*    pointwise combinations. For a Dirichlet character c modulo L the class *)
(*    yc = (1 / phi L) sum over d of cnj(c d) <d> y of a parabolic class y   *)
(*    is parabolic with <e> yc = c(e) yc (MLES_CHI_PART), and y is the sum   *)
(*    of the yc (MLES_CHI_PART_SUM, by the orthogonality of the characters). *)
(* 3. A nonzero yc forces c to be trivial on H                               *)
(*    (MLCHI_CHARACTER_TRIVIAL_ON_H); then c has odd order and is trivial    *)
(*    modulo m, and MLCHI_PARABOLIC_CHI_EIGENBASIS writes yc as a            *)
(*    combination of period classes of eigenfunctions h of all T_m, m prime  *)
(*    to L, with character c, plus the conjugate of such a combination for   *)
(*    the character cnj c.                                                   *)
(* 4. Each such h is a combination of dilations f(e z) of its newform f of   *)
(*    a level l with l e dividing L                                          *)
(*    (CUSP_FORMS_CHARACTER_EIGENFUNCTION_HECKE_NEWFORMS). For g = f(e z)    *)
(*    and a prime q that divides L exactly once: U_q U_q g = a U_q g - b g,  *)
(*    and when a^2 = 4 b then q does not divide l and b = q c'(q), c' the    *)
(*    character of f (MLES_DILATION_UQ, from                                 *)
(*    HECKE_OPERATOR_LEVEL_PRIME_MULTIPLE and _PRIME_DILATION). The period   *)
(*    map carries this to the class w of g (MLES_DILATION_CLASS): w is an    *)
(*    eigenvector of the T_l and of the diamonds, and                        *)
(*    U_q^2 w + b w = a U_q w with <dq q> w = c w, and b = q c when          *)
(*    a^2 = 4 b.                                                             *)
(* 5. Annihilators (MLES_EIGEN_INDUCT, in a module over a ring with a        *)
(*    homomorphism from a field, by induction on the finite set): if         *)
(*    X^2 - a X + b has two roots al <> be, the class splits into the two    *)
(*    classes (U_q - be) w, (U_q - al) w, which are eigenvectors of U_q; if  *)
(*    al = be, then (U_q^2 - q <dq q>)^2 kills w (MLES_SQUARE_ANN). So the   *)
(*    product over qs maps w to a sum of members of mlcar_eigen              *)
(*    (MLES_GOOD_SUMS).                                                      *)
(* 6. The set of the classes that the product maps to such sums is closed    *)
(*    under pointwise combinations (MLES_SS_VSUM) and under conjugation      *)
(*    (MLES_SS_CNJ: the coefficient map of cnj commutes with the operators   *)
(*    up to cnj on the coefficients, MLLIFT_REDUCTION, and cnj fixes the     *)
(*    coefficients of the product, MLES_EPROD_CNJ). This gives               *)
(*    MLES_EIGENFORM_CLASS, MLES_PARABOLIC_SUMS and the theorem.             *)
(*                                                                           *)
(* The needs lines and what is cited from each file.                         *)
(*                                                                           *)
(*   FLT/ml_aut_chi.ml        MLCHI_PARABOLIC_CHI_EIGENBASIS,                *)
(*                                 MLCHI_CHARACTER_TRIVIAL_ON_H,             *)
(*                                 MLCHI_PERIOD_VSUM, MLCHI_PARABOLIC_HOMS,  *)
(*                                 MLCHI_IN_UNITS,                           *)
(*                                 MLCHI_CNJ_GROUP_HOMOMORPHISM.             *)
(*   FLT/ml_aut_chiperiod.ml  ml_period_hom and the period map:              *)
(*                                 MLCHP_PERIOD_HOM_HECKE_T, _HECKE_U,       *)
(*                                 _DIAMOND_CHARACTER, _LINEAR, _IN_H1.      *)
(*   FLT/ml_aut_lift.ml       MLLIFT_REDUCTION, MLLIFT_HECKEDATA_HYPS,       *)
(*                                 MLLIFT_GENS, MLLIFT_H1_OPS,               *)
(*                                 MLLIFT_COEFF_MAP_IN_H1.                   *)
(*   FLT/ml_aut_reducedtq.ml  mlcar_sums, mlcar_gens, mlcar_eigen,           *)
(*                                 mlcar_epoly, mlcar_eigenspan;             *)
(*                                 MLCAR_SUMS_ID, _SING, _MUL, _IMAGE,       *)
(*                                 _MONO, MLCAR_GENS_SUBSET.                 *)
(*   Modular/newform_basis.ml      CUSP_FORMS_CHARACTER_EIGENFUNCTION_       *)
(*                                 HECKE_NEWFORMS, HECKE_OPERATOR_LEVEL_     *)
(*                                 HECKE_NEWFORMS_DILATION_GEN.              *)
(*                                                                           *)
(* The second and the third line name files that the first line has loaded.  *)
(* One more line, marked "order", names a file of the closure of             *)
(* FLT/ml_aut_reducedtq.ml (it adds no file to the closure). These           *)
(* files do not pin their numeral priorities; with this line and the calls   *)
(* of prioritize_<type> between the lines a fresh load of this file reads    *)
(* every file of its closure under the priorities of a fresh load of the     *)
(* needs line that brings it (for two files that load has not yet met the    *)
(* complex numbers: the same order with complex last). type_invention_error  *)
(* is switched off before every needs line.                                  *)
(*                                                                           *)
(* The first section holds the general lemmas. The file introduces no        *)
(* constant. It pins the numeral priorities after its needs lines (num,      *)
(* real, complex: complex on top) and restores the interface at its end.     *)
(* ========================================================================= *)

let ml_aut_eigenspan_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* MLCHI_PARABOLIC_CHI_EIGENBASIS, MLCHI_CHARACTER_TRIVIAL_ON_H *)
needs "FLT/ml_aut_chi.ml";;
type_invention_error := false;;
(* MLCHP_PERIOD_HOM_HECKE_T, MLCHP_PERIOD_HOM_HECKE_U (loaded by) *)
needs "FLT/ml_aut_chiperiod.ml";;
type_invention_error := false;;
(* MLLIFT_REDUCTION, MLLIFT_HECKEDATA_HYPS, MLLIFT_GENS (loaded by) *)
needs "FLT/ml_aut_lift.ml";;
(* priorities for the next line: num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* order: a file of the closure of FLT/ml_aut_reducedtq.ml *)
needs "FLT/exterior.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* mlcar_eigenspan, mlcar_epoly, mlcar_eigen, mlcar_sums, MLCAR_SUMS_MUL *)
needs "FLT/ml_aut_reducedtq.ml";;
(* priorities for the next line: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* CUSP_FORMS_CHARACTER_EIGENFUNCTION_HECKE_NEWFORMS *)
needs "Modular/newform_basis.ml";;
needs "100/dirichlet_lemmas.ml";;
type_invention_error := true;;

let ml_aut_eigenspan_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Four identities in a commutative ring.                                    *)
(* ------------------------------------------------------------------------- *)

let MLES_RING_SPLIT = RING_RULE
 `!r (p1:A) p2 ga ri pr.
        p1 IN ring_carrier r /\ p2 IN ring_carrier r /\
        ga IN ring_carrier r /\ ri IN ring_carrier r /\
        pr IN ring_carrier r /\
        ring_mul r ga (ring_sub r p1 p2) = ring_1 r
        ==> ring_mul r ri pr =
            ring_add r
             (ring_mul r (ring_mul r ri ga) (ring_mul r pr p1))
             (ring_mul r (ring_mul r ri (ring_neg r ga)) (ring_mul r pr p2))`;;

let MLES_RING_SUB_SUB = RING_RULE
 `!r (xu:A) ka kb.
        xu IN ring_carrier r /\ ka IN ring_carrier r /\ kb IN ring_carrier r
        ==> ring_sub r (ring_sub r xu kb) (ring_sub r xu ka) =
            ring_sub r ka kb`;;

let MLES_RING_QUADRATIC = RING_RULE
 `!r (xu:A) ka kb.
        xu IN ring_carrier r /\ ka IN ring_carrier r /\ kb IN ring_carrier r
        ==> ring_mul r (ring_sub r xu ka) (ring_sub r xu kb) =
            ring_sub r (ring_add r (ring_mul r xu xu) (ring_mul r ka kb))
                       (ring_mul r (ring_add r ka kb) xu)`;;

let MLES_RING_SQUARE = RING_RULE
 `!r (xu:A) yu ka kq kc.
        xu IN ring_carrier r /\ yu IN ring_carrier r /\
        ka IN ring_carrier r /\ kq IN ring_carrier r /\
        kc IN ring_carrier r /\
        ring_mul r ka ka = ring_mul r kq kc
        ==> ring_pow r (ring_sub r (ring_pow r xu 2) (ring_mul r kq yu)) 2 =
            ring_add r
             (ring_mul r (ring_pow r (ring_add r xu ka) 2)
                (ring_mul r (ring_sub r xu ka) (ring_sub r xu ka)))
             (ring_mul r
                (ring_sub r
                   (ring_mul r (ring_pow r kq 2) (ring_sub r yu kc))
                   (ring_mul r (ring_add r kq kq)
                      (ring_mul r (ring_sub r xu ka) (ring_add r xu ka))))
                (ring_sub r yu kc))`;;

(* ------------------------------------------------------------------------- *)
(* Annihilators in a module over a commutative ring: if q kills w, it kills  *)
(* p w.                                                                      *)
(* ------------------------------------------------------------------------- *)

let MLES_ANN_COMM = prove
 (`!(a:A ring) (G:B group) (m:A->B->B) p q w.
        module a (G,m) /\ p IN ring_carrier a /\ q IN ring_carrier a /\
        w IN group_carrier G /\ m q w = group_id G
        ==> m q (m p w) = group_id G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th)]) THEN
  SUBGOAL_THEN `ring_mul a (q:A) p = ring_mul a p q` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th]) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_ID th]));;

(* ------------------------------------------------------------------------- *)
(* The action of a product, the factors applied in the other order.          *)
(* ------------------------------------------------------------------------- *)

let MLES_SMUL_SWAP = prove
 (`!(a:A ring) (G:B group) (m:A->B->B).
        module a (G,m)
        ==> !p q w. p IN ring_carrier a /\ q IN ring_carrier a /\
                    w IN group_carrier G
                    ==> m (ring_mul a p q) w = m q (m p w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul a (p:A) q = ring_mul a q p` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th]));;

(* ------------------------------------------------------------------------- *)
(* Sums of elements of a set es that the ring maps to itself: if             *)
(* ga (p1 - p2) = 1 and pr (p1 w), pr (p2 w) are such sums, then so is       *)
(* (ri pr) w, for every ri.                                                  *)
(* ------------------------------------------------------------------------- *)

let MLES_SUMS_SPLIT = prove
 (`!(a:A ring) (G:B group) (m:A->B->B) es p1 p2 ga ri pr w.
        module a (G,m) /\ es SUBSET group_carrier G /\
        (!q v. q IN ring_carrier a /\ v IN es ==> m q v IN es) /\
        p1 IN ring_carrier a /\ p2 IN ring_carrier a /\
        ga IN ring_carrier a /\ ri IN ring_carrier a /\
        pr IN ring_carrier a /\ w IN group_carrier G /\
        ring_mul a ga (ring_sub a p1 p2) = ring_1 a /\
        mlcar_sums G es (m pr (m p1 w)) /\
        mlcar_sums G es (m pr (m p2 w))
        ==> mlcar_sums G es (m (ring_mul a ri pr) w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps
   ["mod"; "sub"; "st"; "p1"; "p2"; "ga"; "ri"; "pr"; "w"; "i1"; "s1";
    "s2"]) THEN
  USE_THEN "mod" (LABEL_TAC "smin" o MATCH_MP MODULE_SMUL) THEN
  MP_TAC(ISPECL [`a:A ring`; `p1:A`; `p2:A`; `ga:A`; `ri:A`; `pr:A`]
    MLES_RING_SPLIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_mul a (ri:A) ga IN ring_carrier a /\
    ring_mul a ri (ring_neg a ga) IN ring_carrier a /\
    ring_mul a pr p1 IN ring_carrier a /\
    ring_mul a pr p2 IN ring_carrier a /\
    (m:A->B->B) p1 w IN group_carrier G /\
    m p2 w IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_NEG]; ALL_TAC] THEN
  ABBREV_TAC `c1 = ring_mul a (ri:A) ga` THEN
  ABBREV_TAC `c2 = ring_mul a (ri:A) (ring_neg a ga)` THEN
  USE_THEN "mod" (fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_ADD_SMUL th; MATCH_MP MODULE_MUL_SMUL th;
                 RING_MUL]) THEN
  MATCH_MP_TAC MLCAR_SUMS_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`G:B group`; `G:B group`; `(m:A->B->B) c1`; `es:B->bool`;
      `es:B->bool`; `(m:A->B->B) pr (m p1 w)`] MLCAR_SUMS_IMAGE);
    MP_TAC(ISPECL
     [`G:B group`; `G:B group`; `(m:A->B->B) c2`; `es:B->bool`;
      `es:B->bool`; `(m:A->B->B) pr (m p2 w)`] MLCAR_SUMS_IMAGE)] THEN
  (ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
   ASM_SIMP_TAC[] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
   EXISTS_TAC `a:A ring` THEN ASM_REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* Simultaneous eigenvectors by induction over a finite set of operators.    *)
(* Let (G,m) be a module over a commutative ring a that contains the scalars *)
(* kap c of a field k, and let x t be elements of a ("operators"). If w is   *)
(* an eigenvector of the x t, t in ts (x t - kap c kills w for some c), and  *)
(* for each i of a finite set s some (x (u i) - kap al) (x (u i) - kap be)   *)
(* kills w, where rp i kills w if al = be, then the product of the rp i maps *)
(* w to a sum of common eigenvectors of the x t, t in ts or t = u i. (For    *)
(* al <> be, w is split into the two eigenvectors (x (u i) - kap be) w and   *)
(* (x (u i) - kap al) w, to which the induction hypothesis applies.)         *)
(* ------------------------------------------------------------------------- *)

let MLES_EIGEN_INDUCT = prove
 (`!(k:K ring) (a:A ring) (kap:K->A) (G:B group) (m:A->B->B)
    (x:J->A) (u:Q->J) (rp:Q->A).
        field k /\ ring_homomorphism (k,a) kap /\ module a (G,m)
        ==> !s. FINITE s
                ==> !ts w.
                      (!t. t IN ts ==> x t IN ring_carrier a) /\
                      (!i. i IN s
                           ==> x (u i) IN ring_carrier a /\
                               rp i IN ring_carrier a) /\
                      w IN group_carrier G /\
                      (!t. t IN ts
                           ==> ?c. c IN ring_carrier k /\
                                   m (ring_sub a (x t) (kap c)) w =
                                   group_id G) /\
                      (!i. i IN s
                           ==> ?al be.
                                 al IN ring_carrier k /\
                                 be IN ring_carrier k /\
                                 m (ring_mul a
                                      (ring_sub a (x (u i)) (kap al))
                                      (ring_sub a (x (u i)) (kap be))) w =
                                 group_id G /\
                                 (al = be ==> m (rp i) w = group_id G))
                      ==> mlcar_sums G
                           {v | v IN group_carrier G /\
                                !t. t IN ts UNION IMAGE u s
                                    ==> ?c. c IN ring_carrier k /\
                                            m (ring_sub a (x t) (kap c)) v =
                                            group_id G}
                           (m (ring_product a s rp) w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps ["fld"; "kh"; "mod"]) THEN
  USE_THEN "mod" (LABEL_TAC "smin" o MATCH_MP MODULE_SMUL) THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (kap:K->A) c IN ring_carrier a`
  (LABEL_TAC "kin") THENL
   [USE_THEN "kh" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[CONJUNCT1 RING_PRODUCT_CLAUSES; IMAGE_CLAUSES; UNION_EMPTY;
                NOT_IN_EMPTY] THEN
    MAP_EVERY X_GEN_TAC [`ts:J->bool`; `w:B`] THEN STRIP_TAC THEN
    USE_THEN "mod" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL th]) THEN
    MATCH_MP_TAC MLCAR_SUMS_SING THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:Q`; `s:Q->bool`] THEN
  DISCH_THEN(mlcar_label_hyps ["ih"; "ni"; "fin"]) THEN
  MAP_EVERY X_GEN_TAC [`ts:J->bool`; `w:B`] THEN
  DISCH_THEN(mlcar_label_hyps ["tx"; "sx"; "w"; "eig"; "quad"]) THEN
  USE_THEN "sx" (MP_TAC o SPEC `i:Q`) THEN REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xu") (LABEL_TAC "ru")) THEN
  SUBGOAL_THEN
   `ring_product a (i INSERT s) (rp:Q->A) =
    ring_mul a (rp i) (ring_product a s rp)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RING_PRODUCT_CLAUSES]; ALL_TAC] THEN
  ABBREV_TAC `pr = ring_product a s (rp:Q->A)` THEN
  SUBGOAL_THEN `(pr:A) IN ring_carrier a` (LABEL_TAC "pr") THENL
   [EXPAND_TAC "pr" THEN REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?es. es = {v | v IN group_carrier G /\
                   !t. t IN ts UNION IMAGE (u:Q->J) (i INSERT s)
                       ==> ?c. c IN ring_carrier k /\
                               (m:A->B->B)
                                (ring_sub a ((x:J->A) t) ((kap:K->A) c)) v =
                               group_id G}`
  (X_CHOOSE_THEN `es:B->bool` (LABEL_TAC "esd")) THENL
   [SMT_TAC[]; ALL_TAC] THEN
  USE_THEN "esd" (fun th -> REWRITE_TAC[SYM th]) THEN
  SUBGOAL_THEN
   `!v. v IN es <=>
        v IN group_carrier G /\
        !t. t IN ts UNION IMAGE (u:Q->J) (i INSERT s)
            ==> ?c. c IN ring_carrier k /\
                    (m:A->B->B) (ring_sub a ((x:J->A) t) ((kap:K->A) c)) v =
                    group_id G`
  (LABEL_TAC "esm") THENL
   [USE_THEN "esd" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(es:B->bool) SUBSET group_carrier G` (LABEL_TAC "ee1") THENL
   [REWRITE_TAC[SUBSET] THEN USE_THEN "esm" (fun th -> SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ts UNION IMAGE (u:Q->J) (i INSERT s)
        ==> (x:J->A) t IN ring_carrier a`
  (LABEL_TAC "tsx") THENL
   [REWRITE_TAC[IN_UNION; IN_IMAGE] THEN X_GEN_TAC `t:J` THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `j:Q` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THENL
     [USE_THEN "tx" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "sx" (MP_TAC o SPEC `j:Q`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q v. q IN ring_carrier a /\ v IN es ==> (m:A->B->B) q v IN es`
  (LABEL_TAC "st") THENL
   [MAP_EVERY X_GEN_TAC [`q:A`; `v:B`] THEN
    USE_THEN "esm" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "q")
     (CONJUNCTS_THEN2 (LABEL_TAC "v") (LABEL_TAC "ve"))) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `t:J` THEN DISCH_TAC THEN
    USE_THEN "ve" (MP_TAC o SPEC `t:J`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:K` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLES_ANN_COMM THEN
    EXISTS_TAC `a:A ring` THEN ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p c0. p IN ring_carrier a /\ c0 IN ring_carrier k /\
           (m:A->B->B)
            (ring_mul a (ring_sub a ((x:J->A) ((u:Q->J) i)) ((kap:K->A) c0))
                        p) w =
           group_id G
           ==> mlcar_sums G es (m pr (m p w))`
  (LABEL_TAC "half") THENL
   [MAP_EVERY X_GEN_TAC [`p:A`; `c0:K`] THEN
    DISCH_THEN(mlcar_label_hyps ["p"; "c0"; "pc"]) THEN
    SUBGOAL_THEN `(m:A->B->B) p w IN group_carrier G` (LABEL_TAC "pw") THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "ih" (MP_TAC o SPECL
     [`(u:Q->J) i INSERT ts`; `(m:A->B->B) p w`]) THEN
    SUBGOAL_THEN
     `((u:Q->J) i INSERT ts) UNION IMAGE u s =
      ts UNION IMAGE u (i INSERT s)`
    SUBST1_TAC THENL [REWRITE_TAC[IMAGE_CLAUSES] THEN SET_TAC[]; ALL_TAC] THEN
    USE_THEN "esd" (fun th -> REWRITE_TAC[SYM th]) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_INSERT] THEN X_GEN_TAC `t:J` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `j:Q` THEN DISCH_TAC THEN USE_THEN "sx" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_INSERT];
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[IN_INSERT] THEN X_GEN_TAC `t:J` THEN STRIP_TAC THENL
       [EXISTS_TAC `c0:K` THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "mod" (fun th ->
          ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th); RING_SUB]);
        USE_THEN "eig" (MP_TAC o SPEC `t:J`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:K` THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLES_ANN_COMM THEN
        EXISTS_TAC `a:A ring` THEN ASM_SIMP_TAC[RING_SUB]];
      X_GEN_TAC `j:Q` THEN DISCH_TAC THEN
      USE_THEN "sx" (MP_TAC o SPEC `j:Q`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[IN_INSERT]; STRIP_TAC] THEN
      USE_THEN "quad" (MP_TAC o SPEC `j:Q`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `al':K` THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `be':K` THEN
      DISCH_THEN(mlcar_label_hyps ["al'"; "be'"; "ab'"; "eq'"]) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MLES_ANN_COMM THEN EXISTS_TAC `a:A ring` THEN
        ASM_SIMP_TAC[RING_SUB; RING_MUL];
        DISCH_TAC THEN REMOVE_THEN "eq'" MP_TAC THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        MATCH_MP_TAC MLES_ANN_COMM THEN EXISTS_TAC `a:A ring` THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  USE_THEN "quad" (MP_TAC o SPEC `i:Q`) THEN REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:K` (X_CHOOSE_THEN `be:K`
    (mlcar_label_hyps ["al"; "be"; "ab"; "eq"]))) THEN
  ASM_CASES_TAC `al:K = be` THENL
   [REMOVE_THEN "eq" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "mod" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th]) THEN
    SUBGOAL_THEN `(m:A->B->B) (rp (i:Q)) (m pr w) = group_id G`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MLES_ANN_COMM THEN EXISTS_TAC `a:A ring` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[MLCAR_SUMS_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (al:K) be IN ring_carrier k /\
    ~(ring_sub k al be = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(kap:K->A) al IN ring_carrier a /\ kap be IN ring_carrier a /\
    kap (ring_inv k (ring_sub k al be)) IN ring_carrier a`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  MATCH_MP_TAC MLES_SUMS_SPLIT THEN
  MAP_EVERY EXISTS_TAC
   [`ring_sub a ((x:J->A) ((u:Q->J) i)) ((kap:K->A) be)`;
    `ring_sub a ((x:J->A) ((u:Q->J) i)) ((kap:K->A) al)`;
    `(kap:K->A) (ring_inv k (ring_sub k al be))`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    ASM_SIMP_TAC[RING_SUB]; ASM_SIMP_TAC[RING_SUB];
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    ASM_SIMP_TAC[MLES_RING_SUB_SUB] THEN
    SUBGOAL_THEN
     `ring_sub a ((kap:K->A) al) (kap be) = kap (ring_sub k al be)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      USE_THEN "kh" (MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul a ((kap:K->A) (ring_inv k (ring_sub k al be)))
                 (kap (ring_sub k al be)) =
      kap (ring_mul k (ring_inv k (ring_sub k al be)) (ring_sub k al be))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      USE_THEN "kh" (MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
      ASM_SIMP_TAC[RING_INV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_MUL_LINV] THEN
    USE_THEN "kh" (ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_1);
    USE_THEN "half" MATCH_MP_TAC THEN EXISTS_TAC `al:K` THEN
    ASM_SIMP_TAC[RING_SUB];
    USE_THEN "half" MATCH_MP_TAC THEN EXISTS_TAC `be:K` THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    SUBGOAL_THEN
     `ring_mul a (ring_sub a ((x:J->A) ((u:Q->J) i)) ((kap:K->A) be))
                 (ring_sub a (x (u i)) (kap al)) =
      ring_mul a (ring_sub a (x (u i)) (kap al))
                 (ring_sub a (x (u i)) (kap be))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_SUB];
      FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Complex numbers: X^2 - a X + b has two roots.                             *)
(* ------------------------------------------------------------------------- *)

let MLES_COMPLEX_ROOTS = prove
 (`!a b:complex. ?al be. al + be = a /\ al * be = b`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC `(a + csqrt(a pow 2 - Cx(&4) * b)) / Cx(&2)` THEN
  EXISTS_TAC `(a - csqrt(a pow 2 - Cx(&4) * b)) / Cx(&2)` THEN
  MP_TAC(SPEC `a pow 2 - Cx(&4) * b` CSQRT) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ========================================================================= *)
(* H^1 OF Gamma_H(L) OVER THE COMPLEX NUMBERS. The operations are pointwise  *)
(* on Gamma_H(L); a finite pointwise combination of members of a set that    *)
(* holds 0 and is closed under addition and scalars lies in the set; H^1 is  *)
(* a module over the polynomial ring on the generators, the variables act as *)
(* the operators and the constants as the scalars.                           *)
(* ========================================================================= *)

let MLES_H1_OPS = prove
 (`!L (H:int->bool).
        group_id(FST(cohcarrier_h1 L H (ring_module complex_ring))) =
        RESTRICTION (cohcarrier_gamma_h L H) (\z. Cx(&0)) /\
        group_mul(FST(cohcarrier_h1 L H (ring_module complex_ring))) =
        (\v v'. RESTRICTION (cohcarrier_gamma_h L H) (\z. v z + v' z)) /\
        SND(cohcarrier_h1 L H (ring_module complex_ring)) =
        (\b v. RESTRICTION (cohcarrier_gamma_h L H) (\z. b * v z))`,
  REWRITE_TAC[MLLIFT_H1_OPS; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
              COMPLEX_RING_CLAUSES]);;

let MLES_H1_VSUM_CLOSED = prove
 (`!L (H:int->bool) (nn:(int^2^2->complex)->bool) (s:Q->bool)
    (a:Q->complex) (u:Q->int^2^2->complex).
        group_id(FST(cohcarrier_h1 L H (ring_module complex_ring))) IN nn /\
        (!v v'. v IN nn /\ v' IN nn
                ==> group_mul
                     (FST(cohcarrier_h1 L H (ring_module complex_ring)))
                     v v' IN nn) /\
        (!b v. v IN nn
               ==> SND(cohcarrier_h1 L H (ring_module complex_ring)) b v IN
                   nn) /\
        FINITE s /\ (!i. i IN s ==> u i IN nn)
        ==> RESTRICTION (cohcarrier_gamma_h L H)
              (\z. vsum s (\i. a i * u i z)) IN nn`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MLES_H1_OPS] THEN
  DISCH_THEN(mlcar_label_hyps ["id"; "mul"; "smul"; "fin"; "un"]) THEN
  REMOVE_THEN "un" MP_TAC THEN REMOVE_THEN "fin" MP_TAC THEN
  SPEC_TAC(`s:Q->bool`,`s:Q->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:Q`; `s1:Q->bool`] THEN REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(LABEL_TAC "un") THEN ASM_SIMP_TAC[VSUM_CLAUSES] THEN
  SUBGOAL_THEN
   `RESTRICTION (cohcarrier_gamma_h L H)
      (\z. (a:Q->complex) j * (u:Q->int^2^2->complex) j z +
           vsum s1 (\i. a i * u i z)) =
    RESTRICTION (cohcarrier_gamma_h L H)
      (\z. RESTRICTION (cohcarrier_gamma_h L H) (\z. a j * u j z) z +
           RESTRICTION (cohcarrier_gamma_h L H)
             (\z. vsum s1 (\i. a i * u i z)) z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  USE_THEN "mul" MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
   [USE_THEN "smul" MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
    USE_THEN "un" MATCH_MP_TAC THEN REWRITE_TAC[];
    USE_THEN "ih" MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    USE_THEN "un" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let MLES_H1_HECKE_MODULE = prove
 (`!L (H:int->bool) (sp:num->bool).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L)
        ==> module complex_ring
             (FST(cohcarrier_h1 L H (ring_module complex_ring)),
              SND(cohcarrier_h1 L H (ring_module complex_ring))) /\
            module (poly_ring complex_ring (cohcarrier_gens L sp))
             (FST(cohcarrier_h1 L H (ring_module complex_ring)),
              cohcarrier_heckedata_op_alg_hom complex_ring
               (FST(cohcarrier_h1 L H (ring_module complex_ring)),
                SND(cohcarrier_h1 L H (ring_module complex_ring)))
               (cohcarrier_gens L sp)
               (cohcarrier_op_family L H (ring_module complex_ring))) /\
            (!t v. t IN cohcarrier_gens L sp /\
                   v IN group_carrier
                         (FST(cohcarrier_h1 L H (ring_module complex_ring)))
                   ==> cohcarrier_heckedata_op_alg_hom complex_ring
                        (FST(cohcarrier_h1 L H (ring_module complex_ring)),
                         SND(cohcarrier_h1 L H (ring_module complex_ring)))
                        (cohcarrier_gens L sp)
                        (cohcarrier_op_family L H (ring_module complex_ring))
                        (poly_var complex_ring t) v =
                       cohcarrier_op_family L H (ring_module complex_ring)
                        t v) /\
            (!c v. v IN group_carrier
                         (FST(cohcarrier_h1 L H (ring_module complex_ring)))
                   ==> cohcarrier_heckedata_op_alg_hom complex_ring
                        (FST(cohcarrier_h1 L H (ring_module complex_ring)),
                         SND(cohcarrier_h1 L H (ring_module complex_ring)))
                        (cohcarrier_gens L sp)
                        (cohcarrier_op_family L H (ring_module complex_ring))
                        (poly_const complex_ring c) v =
                       SND(cohcarrier_h1 L H (ring_module complex_ring))
                        c v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `L:num`; `H:int->bool`; `sp:num->bool`]
    MLLIFT_HECKEDATA_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "hyps")] THEN
  CONJ_TAC THENL [USE_THEN "hyps" (ACCEPT_TAC o CONJUNCT1); ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`complex_ring`;
      `FST(cohcarrier_h1 L H (ring_module complex_ring))`;
      `SND(cohcarrier_h1 L H (ring_module complex_ring))`;
      `cohcarrier_gens L sp`;
      `cohcarrier_op_family L H (ring_module complex_ring)`]
     MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
    PURE_REWRITE_TAC[cohcarrier_heckedata_module] THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "hyps" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `FST(cohcarrier_h1 L H (ring_module complex_ring))`;
    `SND(cohcarrier_h1 L H (ring_module complex_ring))`;
    `cohcarrier_gens L sp`;
    `cohcarrier_op_family L H (ring_module complex_ring)`]
   COHCARRIER_HECKEDATA_OP_ALG_HOM_MODULE_HOMOMORPHISM_VAR_CONST) THEN
  ANTS_TAC THENL [USE_THEN "hyps" ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* THE CHI-PARTS OF A PARABOLIC CLASS. The diamond of a unit d is the map    *)
(* f |-> f o kp on Gamma_H(L), kp the conjugation by a matrix of Gamma_0(L)  *)
(* (by definition); so it passes through pointwise combinations. For a       *)
(* Dirichlet character c modulo L the class                                  *)
(*   yc = (1 / phi L) * sum over d < L prime to L of cnj(c d) <d> y          *)
(* of a parabolic class y is parabolic, the diamond of e acts on it as       *)
(* c(e), and the sum of the yc over the characters c is y.                   *)
(* ========================================================================= *)

let MLES_DIAMOND_SUBST = prove
 (`!L (H:int->bool) d.
        ~(L = 0) /\ d IN group_carrier(unit_group(integer_mod_ring L))
        ==> ?kp. (!x. x IN cohcarrier_gamma_h L H
                      ==> kp x IN cohcarrier_gamma_h L H) /\
                 (!f:int^2^2->complex.
                      cohcarrier_diamond L H d f =
                      RESTRICTION (cohcarrier_gamma_h L H) (\x. f (kp x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `d:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  ABBREV_TAC
   `s0 = @s:int^2^2. s IN congruence_subgroup_0 L /\
                     ring_of_int (integer_mod_ring L) (s$2$2) = d` THEN
  STRIP_TAC THEN
  EXISTS_TAC
   `\x:int^2^2. group_mul (special_linear_group integer_ring) s0
                 (group_mul (special_linear_group integer_ring) x
                    (group_inv (special_linear_group integer_ring) s0))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_GAMMA_H_NORMAL THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[cohcarrier_diamond; cohcarrier_diamond_raw]]);;

let MLES_DIAMOND_PARABOLIC = prove
 (`!L (H:int->bool) d (y:int^2^2->complex).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        d IN group_carrier(unit_group(integer_mod_ring L)) /\
        y IN period_parabolic_homs (cohcarrier_gamma_h L H)
                                   (ring_module complex_ring)
        ==> cohcarrier_diamond L H d y IN
            period_parabolic_homs (cohcarrier_gamma_h L H)
                                  (ring_module complex_ring)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `d:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN STRIP_TAC THEN
  REWRITE_TAC[cohcarrier_diamond; ring_module] THEN
  MATCH_MP_TAC COHCARRIER_DIAMOND_RAW_MEM_PARABOLIC_HOMS THEN
  EXISTS_TAC `complex_ring` THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE]);;

(* The residues below L prime to L are units of Z/L. *)
let MLES_RESIDUE_UNIT = prove
 (`!L d. ~(L = 0) /\ d < L /\ coprime(d,L)
         ==> (&d:int) IN group_carrier(unit_group(integer_mod_ring L))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MLCHI_IN_UNITS; INT_POS; INT_OF_NUM_LT; GSYM num_coprime]);;

let MLES_CHI_PART = prove
 (`!L (H:int->bool) (c:num->complex) (y:int^2^2->complex) yc.
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        dirichlet_character L c /\
        y IN period_parabolic_homs (cohcarrier_gamma_h L H)
                                   (ring_module complex_ring) /\
        yc = RESTRICTION (cohcarrier_gamma_h L H)
              (\z. vsum {d | d < L /\ coprime(d,L)}
                        (\d. (inv(Cx(&(phi L))) * cnj(c d)) *
                             cohcarrier_diamond L H (&d) y z))
        ==> yc IN period_parabolic_homs (cohcarrier_gamma_h L H)
                                        (ring_module complex_ring) /\
            (!e. e IN group_carrier(unit_group(integer_mod_ring L))
                 ==> cohcarrier_diamond L H e yc =
                     SND(cohcarrier_h1 L H (ring_module complex_ring))
                        (c(num_of_int e)) yc)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps ["L"; "H"; "chi"; "par"; "yc"]) THEN
  SUBGOAL_THEN `FINITE {d:num | d < L /\ coprime(d,L)}` ASSUME_TAC THENL
   [REWRITE_TAC[FINITE_REDUCED_RESIDUES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:int^2^2->complex.
        f IN period_parabolic_homs (cohcarrier_gamma_h L H)
                                   (ring_module complex_ring) <=>
        f IN group_carrier
              (FST(cohcarrier_h1 L H (ring_module complex_ring))) /\
        !x. x IN cohcarrier_gamma_h L H /\
            ring_matrix_trace integer_ring x pow 2 = &4
            ==> f x = Cx(&0)`
  (LABEL_TAC "ph") THENL
   [GEN_TAC THEN MATCH_MP_TAC MLCHI_PARABOLIC_HOMS THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(y:int^2^2->complex) IN
    group_carrier(FST(cohcarrier_h1 L H (ring_module complex_ring)))`
  (LABEL_TAC "yh") THENL
   [USE_THEN "par" MP_TAC THEN
    USE_THEN "ph" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN {d | d < L /\ coprime(d,L)}
        ==> (&d:int) IN group_carrier(unit_group(integer_mod_ring L)) /\
            cohcarrier_diamond L H (&d) (y:int^2^2->complex) IN
            period_parabolic_homs (cohcarrier_gamma_h L H)
                                  (ring_module complex_ring)`
  (LABEL_TAC "zd") THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC MLES_RESIDUE_UNIT THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC MLES_DIAMOND_PARABOLIC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `rr = {d:num | d < L /\ coprime(d,L)}` THEN
  CONJ_TAC THENL
   [USE_THEN "ph" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [USE_THEN "yc" SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`L:num`; `H:int->bool`;
        `group_carrier(FST(cohcarrier_h1 L H (ring_module complex_ring)))`;
        `rr:num->bool`; `\d:num. inv(Cx(&(phi L))) * cnj(c d)`;
        `\d:num. cohcarrier_diamond L H (&d) (y:int^2^2->complex)`]
       MLES_H1_VSUM_CLOSED) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`L:num`; `H:int->bool`; `{}:num->bool`]
        MLES_H1_HECKE_MODULE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      REWRITE_TAC[GROUP_ID] THEN REPEAT CONJ_TAC THENL
       [SIMP_TAC[GROUP_MUL];
        REPEAT STRIP_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
        ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `d:num` THEN DISCH_TAC THEN
        USE_THEN "zd" (MP_TAC o SPEC `d:num`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        USE_THEN "ph" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[]];
      X_GEN_TAC `x:int^2^2` THEN STRIP_TAC THEN
      USE_THEN "yc" SUBST1_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      X_GEN_TAC `d:num` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
      USE_THEN "zd" (MP_TAC o SPEC `d:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "ph" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(MP_TAC o SPEC `x:int^2^2` o CONJUNCT2 o CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  X_GEN_TAC `e:int` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`; `e:int`] MLES_DIAMOND_SUBST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `kp:int^2^2->int^2^2`
   (CONJUNCTS_THEN2 (LABEL_TAC "k1") (LABEL_TAC "k2"))) THEN
  USE_THEN "k2" (fun th -> REWRITE_TAC[th; MLES_H1_OPS]) THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:int^2^2` THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`L:num`; `e:int`] MLCHI_IN_UNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&(num_of_int e):int) = e` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `ne = num_of_int e` THEN
  SUBGOAL_THEN `coprime(ne:num,L)` ASSUME_TAC THENL
   [REWRITE_TAC[num_coprime] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((c:num->complex) ne = Cx(&0))` ASSUME_TAC THENL
   [USE_THEN "chi" (fun th ->
      REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_0 th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "k1" (MP_TAC o SPEC `x:int^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN rr
        ==> cohcarrier_diamond L H (&d) (y:int^2^2->complex)
              ((kp:int^2^2->int^2^2) x) =
            cohcarrier_diamond L H (&((ne * d) MOD L)) y x`
  (LABEL_TAC "sh") THENL
   [X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    USE_THEN "zd" (MP_TAC o SPEC `d:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "ph" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(&((ne * d) MOD L):int) = ring_mul (integer_mod_ring L) e (&d)`
    SUBST1_TAC THENL
     [REWRITE_TAC[INTEGER_MOD_RING; GSYM INT_OF_NUM_REM;
                  GSYM INT_OF_NUM_MUL] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`complex_ring`; `L:num`; `H:int->bool`;
      `ring_additive_group complex_ring`; `ring_mul complex_ring`;
      `e:int`; `(&d):int`; `y:int^2^2->complex`]
     COHCARRIER_DIAMOND_MUL) THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "k2" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  USE_THEN "yc" SUBST1_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  TRANS_TAC EQ_TRANS
   `vsum rr (\d. (c:num->complex) ne *
                 ((inv(Cx(&(phi L))) * cnj(c((ne * d) MOD L))) *
                  cohcarrier_diamond L H (&((ne * d) MOD L))
                    (y:int^2^2->complex) x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN USE_THEN "sh" (MP_TAC o SPEC `d:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `(c:num->complex) ((ne * d) MOD L) = c ne * c d`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `(c:num->complex) (ne * d)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `L:num` THEN
        ASM_REWRITE_TAC[CONG_MOD];
        USE_THEN "chi" (fun th ->
          REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_MUL th])];
      ALL_TAC] THEN
    MP_TAC(SPECL [`L:num`; `c:num->complex`; `ne:num`]
      DIRICHLET_CHARACTER_MUL_CNJ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CNJ_MUL] THEN
    SPEC_TAC(`inv(Cx(&(phi L)))`,`ip:complex`) THEN GEN_TAC THEN
    CONV_TAC COMPLEX_RING;
    MP_TAC(ISPECL
     [`L:num`; `ne:num`;
      `\m:num. (c:num->complex) ne *
               ((inv(Cx(&(phi L))) * cnj(c m)) *
                cohcarrier_diamond L H (&m) (y:int^2^2->complex) x)`]
     VSUM_REDUCED_RESIDUES_MUL) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[VSUM_COMPLEX_LMUL]]);;

let MLES_CHI_PART_SUM = prove
 (`!L (H:int->bool) (y:int^2^2->complex).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        y IN group_carrier(FST(cohcarrier_h1 L H (ring_module complex_ring)))
        ==> y = RESTRICTION (cohcarrier_gamma_h L H)
                 (\z. vsum {c | dirichlet_character L c}
                        (\c. Cx(&1) *
                             RESTRICTION (cohcarrier_gamma_h L H)
                              (\z. vsum {d | d < L /\ coprime(d,L)}
                                     (\d. (inv(Cx(&(phi L))) * cnj(c d)) *
                                          cohcarrier_diamond L H (&d) y z))
                              z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `L:num`; `H:int->bool`;
                 `ring_module complex_ring`] MLLIFT_IN_H1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MODULE_RING_MODULE]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `y:int^2^2->complex`) THEN
  ASM_REWRITE_TAC[IN_EXTENSIONAL] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `z:int^2^2` THEN
  COND_CASES_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  REWRITE_TAC[COMPLEX_MUL_LID] THEN CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o lhs o snd) THEN
  REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS; FINITE_REDUCED_RESIDUES] THEN
  DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum {d | d < L /\ coprime(d,L)}
         (\d. if d = 1 MOD L then (y:int^2^2->complex) z else vec 0)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM] THEN
    SUBGOAL_THEN `1 MOD L < L /\ coprime(1 MOD L,L)`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[MOD_LT_EQ] THEN
    MP_TAC(SPECL [`1`; `L:num`] CONG_MOD) THEN CONV_TAC NUMBER_RULE] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `vsum {c | dirichlet_character L c}
         (\c. (inv(Cx(&(phi L))) * cnj(c d)) *
              cohcarrier_diamond L H (&d) (y:int^2^2->complex) z) =
    (inv(Cx(&(phi L))) * cohcarrier_diamond L H (&d) y z) *
    cnj(vsum {c | dirichlet_character L c} (\c. c d))`
  SUBST1_TAC THENL
   [SIMP_TAC[CNJ_VSUM; FINITE_DIRICHLET_CHARACTERS;
             GSYM VSUM_COMPLEX_LMUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS; LE_1] THEN
  SUBGOAL_THEN `(d == 1) (mod L) <=> d = 1 MOD L` SUBST1_TAC THENL
   [REWRITE_TAC[CONG] THEN ASM_SIMP_TAC[MOD_LT]; ALL_TAC] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[CNJ_CX; COMPLEX_MUL_RZERO; COMPLEX_VEC_0] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_diamond L H (&(1 MOD L)) (y:int^2^2->complex) = y`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(&(1 MOD L):int) = ring_1(integer_mod_ring L)`
    SUBST1_TAC THENL
     [REWRITE_TAC[INTEGER_MOD_RING; INT_OF_NUM_REM]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `complex_ring` COHCARRIER_DIAMOND_ONE) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_additive_group complex_ring`; `ring_mul complex_ring`] THEN
    ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(&(phi L)) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; PHI_EQ_0];
    CONV_TAC COMPLEX_FIELD]);;

(* ========================================================================= *)
(* CHARACTERS THAT ARE TRIVIAL ON THE TAYLOR-WILES GROUP                     *)
(* H = cohcarrier_tw_units p L vs (the units that are p'-elements modulo     *)
(* every v in vs): for an odd prime p and primes v that divide L exactly     *)
(* once, such a Dirichlet character modulo L has odd order (a power of p)    *)
(* and is trivial on the residues = 1 modulo a divisor m of L that is a      *)
(* multiple of the v and has no other prime factors.                         *)
(* ========================================================================= *)

let MLES_SQUAREFREE_MULTIPLE = prove
 (`!L (s:num->bool).
        ~(L = 0) /\ (!v. v IN s ==> prime v /\ v divides L)
        ==> ?m. m divides L /\
                (!v. prime v /\ v divides m ==> v IN s) /\
                (!v. v IN s ==> v divides m)`,
  GEN_TAC THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN
   `!s. FINITE s
        ==> (!v. v IN s ==> prime v /\ v divides L)
            ==> ?m. m divides L /\
                    (!v. prime v /\ v divides m ==> v IN s) /\
                    (!v. v IN s ==> v divides m)`
  (LABEL_TAC "ind") THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY] THEN EXISTS_TAC `1` THEN
      REWRITE_TAC[DIVIDES_1; DIVIDES_ONE] THEN MESON_TAC[PRIME_1];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`v0:num`; `s:num->bool`] THEN
    REWRITE_TAC[IN_INSERT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    DISCH_THEN(LABEL_TAC "all") THEN
    USE_THEN "ih" MP_TAC THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `prime v0 /\ v0 divides L` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(v0:num) divides m` THENL
     [EXISTS_TAC `m:num` THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `v0 * m:num` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_MUL THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      ASM_MESON_TAC[PRIME_DIVPROD; DIVIDES_PRIME_PRIME];
      ASM_MESON_TAC[DIVIDES_LMUL; DIVIDES_RMUL; DIVIDES_REFL]];
    ALL_TAC] THEN
  DISCH_TAC THEN USE_THEN "ind" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{d:num | d divides L}` THEN
  ASM_SIMP_TAC[FINITE_DIVISORS; SUBSET; IN_ELIM_THM]);;

let MLES_TW_UNITS_TRIVIAL = prove
 (`!p L (vs:num->bool) (chi:num->complex) u.
        ~(L = 0) /\ (!v. v IN vs ==> v divides L) /\
        dirichlet_character L chi /\
        (!d. d IN cohcarrier_tw_units p L vs
             ==> chi(num_of_int d) = Cx(&1)) /\
        coprime(u,L) /\
        (!v. v IN vs
             ==> ?c. coprime(c,p) /\ ((&u:int) pow c == &1) (mod &v))
        ==> chi u = Cx(&1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps ["L"; "vs"; "chi"; "tr"; "cop"; "cv"]) THEN
  SUBGOAL_THEN
   `u MOD L < L /\ coprime(u MOD L,L) /\ (u MOD L == u) (mod L)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MOD_LT_EQ; CONG_MOD] THEN
    MP_TAC(SPECL [`u:num`; `L:num`] CONG_MOD) THEN
    USE_THEN "cop" MP_TAC THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `(chi:num->complex) (u MOD L)` THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN
    EXISTS_TAC `L:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "tr" (MP_TAC o SPEC `(&(u MOD L)):int`) THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[cohcarrier_tw_units; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MLES_RESIDUE_UNIT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `v:num` THEN DISCH_TAC THEN
  USE_THEN "cv" (MP_TAC o SPEC `v:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uc")) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `((&(u MOD L):int) pow c == &u pow c) (mod &L)` MP_TAC THENL
   [MATCH_MP_TAC INT_CONG_POW THEN ASM_REWRITE_TAC[GSYM num_congruent];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&v:int) divides &L` MP_TAC THENL
   [REWRITE_TAC[GSYM num_divides] THEN USE_THEN "vs" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "uc" MP_TAC THEN CONV_TAC INTEGER_RULE);;

let MLES_TW_UNITS_CHARACTER = prove
 (`!p L (vs:num->bool) (chi:num->complex).
        prime p /\ ~(p = 2) /\ ~(L = 0) /\
        (!v. v IN vs ==> prime v /\ v divides L /\ ~(v EXP 2 divides L)) /\
        dirichlet_character L chi /\
        (!d. d IN cohcarrier_tw_units p L vs
             ==> chi(num_of_int d) = Cx(&1))
        ==> (?n. ODD n /\ !d. coprime(d,L) ==> chi d pow n = Cx(&1)) /\
            (?m. m divides L /\
                 (!v. prime v /\ v divides m ==> ~(v EXP 2 divides L)) /\
                 (!d. coprime(d,L) /\ (d == 1) (mod m)
                      ==> chi d = Cx(&1)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps ["p"; "p2"; "L"; "vs"; "chi"; "tr"]) THEN
  SUBGOAL_THEN `!v. v IN vs ==> v divides L` (LABEL_TAC "vd") THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "vs" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. coprime(u,L) /\
        (!v. v IN vs
             ==> ?c. coprime(c,p) /\ ((&u:int) pow c == &1) (mod &v))
        ==> (chi:num->complex) u = Cx(&1)`
  (LABEL_TAC "key") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLES_TW_UNITS_TRIVIAL THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `L:num`; `vs:num->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`phi L`; `p:num`] INDEX_DECOMPOSITION_PRIME) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[PHI_EQ_0] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `p EXP (index p (phi L))` THEN CONJ_TAC THENL
     [REWRITE_TAC[ODD_EXP] THEN DISJ1_TAC THEN
      USE_THEN "p" (MP_TAC o MATCH_MP PRIME_ODD) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    USE_THEN "chi" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_POW th)]) THEN
    USE_THEN "key" MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[COPRIME_LEXP]; ALL_TAC] THEN
    X_GEN_TAC `v:num` THEN DISCH_TAC THEN EXISTS_TAC `m:num` THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[COPRIME_SYM] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_OF_NUM_POW; GSYM num_congruent; EXP_EXP] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN
    EXISTS_TAC `L:num` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC FERMAT_LITTLE THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL [`L:num`; `vs:num->bool`] MLES_SQUAREFREE_MULTIPLE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN
    DISCH_THEN(mlcar_label_hyps ["mL"; "mp"; "vm"]) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `v:num` THEN STRIP_TAC THEN
      USE_THEN "vs" (MP_TAC o SPEC `v:num`) THEN
      ANTS_TAC THENL
       [USE_THEN "mp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; SIMP_TAC[]];
      X_GEN_TAC `d:num` THEN STRIP_TAC THEN USE_THEN "key" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      EXISTS_TAC `1` THEN REWRITE_TAC[INT_POW_1; GSYM num_congruent] THEN
      CONJ_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
      MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `m:num` THEN
      ASM_SIMP_TAC[]]]);;

(* ========================================================================= *)
(* FORMS: the operator U_q of level L on the dilations f(e z) of a newform f *)
(* of a level l dividing L, for a prime q that divides L exactly once. If q  *)
(* divides l, f(e z) is an eigenfunction of U_q. If not, with e = e' or      *)
(* e = e' q, q not dividing e': U_q f(e' q z) = f(e' z) and                  *)
(* U_q f(e' z) = a_q f(e' z) - q c'(q) f(e' q z), so that                    *)
(* U_q (U_q g) = a_q U_q g - q c'(q) g for both g = f(e' z) and              *)
(* g = f(e' q z).                                                            *)
(* ========================================================================= *)

let MLES_HECKE_OPERATOR_LEVEL_LINEAR = prove
 (`!n m k a b f1 f2 z.
        ~(m = 0)
        ==> hecke_operator_level n m k (\w. a * f1 w - b * f2 w) z =
            a * hecke_operator_level n m k f1 z -
            b * hecke_operator_level n m k f2 z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`n:num`; `m:num`; `k:int`; `\w:complex. a * (f1:complex->complex) w`;
    `\w:complex. b * (f2:complex->complex) w`]
   HECKE_OPERATOR_LEVEL_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CMUL]);;

(* An operator uu on functions that is linear and depends only on the        *)
(* values on s: from uu g2 = g1 and uu g1 = a g1 - b g2 on s, both g1 and g2 *)
(* satisfy uu (uu g) = a uu g - b g on s.                                    *)
let MLES_QUADRATIC = prove
 (`!(uu:(complex->complex)->complex->complex) s a b g1 g2.
        (!c1 c2 f1 f2 z.
              z IN s
              ==> uu (\w. c1 * f1 w - c2 * f2 w) z =
                  c1 * uu f1 z - c2 * uu f2 z) /\
        (!f f' z. (!w. w IN s ==> f' w = f w) /\ z IN s
                  ==> uu f' z = uu f z) /\
        (!z. z IN s ==> uu g2 z = g1 z) /\
        (!z. z IN s ==> uu g1 z = a * g1 z - b * g2 z)
        ==> (!z. z IN s ==> uu (uu g1) z = a * uu g1 z - b * g1 z) /\
            (!z. z IN s ==> uu (uu g2) z = a * uu g2 z - b * g2 z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps ["lin"; "ext"; "u2"; "u1"]) THEN
  CONJ_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(uu:(complex->complex)->complex->complex)
        (\w. a * g1 w - b * g2 w) z` THEN
    CONJ_TAC THENL
     [USE_THEN "ext" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
    TRANS_TAC EQ_TRANS
     `(uu:(complex->complex)->complex->complex) g1 z` THEN
    CONJ_TAC THENL
     [USE_THEN "ext" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]]);;

let MLES_PRIME_EXACT = prove
 (`!L l q. prime q /\ l divides L /\ ~(q EXP 2 divides L) /\ q divides l
           ==> coprime(q,L DIV l)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN DISCH_TAC THEN
  UNDISCH_TAC `~(q EXP 2 divides L)` THEN REWRITE_TAC[EXP_2] THEN
  MP_TAC(SPECL [`l:num`; `L:num`] DIVIDES_DIV_MULT) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `q divides L DIV l` THEN UNDISCH_TAC `(q:num) divides l` THEN
  SPEC_TAC(`L DIV l`,`d0:num`) THEN CONV_TAC NUMBER_RULE);;

let MLES_DILATION_PAIR = prove
 (`!L l e q f (c':num->complex).
        ~(L = 0) /\ (l * e) * q divides L /\ f IN hecke_newforms (&2) l /\
        dirichlet_character l c' /\ f IN cusp_forms_character (&2) l c' /\
        prime q /\ ~(q divides l) /\ ~(q divides e)
        ==> (!z. z IN upper_halfplane
                 ==> hecke_operator_level L q (&2)
                       (\z. f(Cx(&e) * (Cx(&q) * z))) z =
                     f(Cx(&e) * z)) /\
            (!z. z IN upper_halfplane
                 ==> hecke_operator_level L q (&2) (\z. f(Cx(&e) * z)) z =
                     qcoefficient (&1) f q * f(Cx(&e) * z) -
                     (Cx(&q) * c' q) * f(Cx(&e) * (Cx(&q) * z)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps
   ["L"; "leq"; "new"; "chc"; "fch"; "q"; "ql"; "qe"]) THEN
  SUBGOAL_THEN `~((l * e) * q = 0)` MP_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "leq" MP_TAC THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `l * e divides L /\ q divides L /\ ~(l * e = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN USE_THEN "leq" MP_TAC THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. (f:complex->complex)(Cx(&e) * z)) IN
    cusp_forms (&2) (congruence_subgroup_1 (l * e))`
  (LABEL_TAC "g1c") THENL
   [MATCH_MP_TAC CUSP_FORMS_CONGRUENCE_SUBGROUP_1_DILATION THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HECKE_NEWFORMS_IMP_CUSP_FORMS THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "g1c" (LABEL_TAC "inv" o BETA_RULE o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [IN_CUSP_FORMS]) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l * e:num`; `L:num`; `q:num`; `&2:int`;
      `\z. (f:complex->complex)(Cx(&e) * z)`; `z:complex`]
     HECKE_OPERATOR_LEVEL_PRIME_DILATION) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`l * e:num`; `L:num`; `q:num`; `&2:int`;
    `\z. (f:complex->complex)(Cx(&e) * z)`; `z:complex`]
   HECKE_OPERATOR_LEVEL_PRIME_MULTIPLE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[COMPLEX_ZPOW_1] THEN
  MP_TAC(ISPECL
   [`l * e:num`; `l:num`; `e:num`; `q:num`; `&2:int`;
    `f:complex->complex`; `z:complex`]
   HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS_DILATION_GEN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DIVIDES_REFL; DIV_MULT; PRIME_COPRIME_EQ];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `dirichlet_character (l * e)
     (\j. if coprime(j,l * e) then (c':num->complex) j else Cx(&0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DIRICHLET_CHARACTER_INDUCED_MULTIPLE THEN
    EXISTS_TAC `l:num` THEN CONJ_TAC THENL
     [CONV_TAC NUMBER_RULE; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. (f:complex->complex)(Cx(&e) * z)) IN
    cusp_forms_character (&2) (l * e)
     (\j. if coprime(j,l * e) then (c':num->complex) j else Cx(&0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_CHARACTER_DILATION THEN
    MAP_EVERY EXISTS_TAC [`l:num`; `c':num->complex`] THEN
    ASM_REWRITE_TAC[DIVIDES_REFL] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&2:int`; `l * e:num`;
    `\j. if coprime(j,l * e) then (c':num->complex) j else Cx(&0)`;
    `q:num`; `\z. (f:complex->complex)(Cx(&e) * z)`; `Cx(&q) * z`]
   DIAMOND_OPERATOR_CHARACTER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER;
                 DILATION_IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(q,l * e)` ASSUME_TAC THENL
   [REWRITE_TAC[COPRIME_RMUL] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC COMPLEX_RING);;

let MLES_DILATION_UQ = prove
 (`!L l e q f (c':num->complex).
        ~(L = 0) /\ l * e divides L /\ f IN hecke_newforms (&2) l /\
        dirichlet_character l c' /\ f IN cusp_forms_character (&2) l c' /\
        prime q /\ q divides L /\ ~(q EXP 2 divides L)
        ==> ?a b. (!z. z IN upper_halfplane
                       ==> hecke_operator_level L q (&2)
                            (hecke_operator_level L q (&2)
                              (\z. f(Cx(&e) * z))) z =
                           a * hecke_operator_level L q (&2)
                                (\z. f(Cx(&e) * z)) z -
                           b * f(Cx(&e) * z)) /\
                  (a pow 2 = Cx(&4) * b
                   ==> ~(q divides l) /\ b = Cx(&q) * c' q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps
   ["L"; "le"; "new"; "chc"; "fch"; "q"; "qL"; "q2"]) THEN
  SUBGOAL_THEN `l divides L /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "le" MP_TAC THEN CONV_TAC NUMBER_RULE;
      USE_THEN "q" (ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ)];
    ALL_TAC] THEN
  ASM_CASES_TAC `(q:num) divides l` THENL
   [SUBGOAL_THEN
     `!z. z IN upper_halfplane
          ==> hecke_operator_level L q (&2)
                (\z. (f:complex->complex)(Cx(&e) * z)) z =
              qcoefficient (&1) f q * f(Cx(&e) * z)`
    (LABEL_TAC "ev") THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS_DILATION_GEN THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MLES_PRIME_EXACT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`Cx(&2) * qcoefficient (&1) (f:complex->complex) q + Cx(&1)`;
      `qcoefficient (&1) (f:complex->complex) q * qcoefficient (&1) f q +
       qcoefficient (&1) f q`] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `hecke_operator_level L q (&2)
         (hecke_operator_level L q (&2)
           (\z. (f:complex->complex)(Cx(&e) * z))) z =
        hecke_operator_level L q (&2)
         (\w. qcoefficient (&1) f q * f(Cx(&e) * w)) z`
      SUBST1_TAC THENL
       [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`L:num`; `q:num`; `&2:int`;
        `qcoefficient (&1) (f:complex->complex) q`;
        `\w. (f:complex->complex)(Cx(&e) * w)`]
       HECKE_OPERATOR_LEVEL_CMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC(TAUT `~p ==> (p ==> q)`) THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e'. ~(q divides e') /\ (l * e') * q divides L
         ==> (!z. z IN upper_halfplane
                  ==> hecke_operator_level L q (&2)
                       (hecke_operator_level L q (&2)
                         (\z. (f:complex->complex)(Cx(&e') * z))) z =
                      qcoefficient (&1) f q *
                      hecke_operator_level L q (&2)
                       (\z. f(Cx(&e') * z)) z -
                      (Cx(&q) * (c':num->complex) q) * f(Cx(&e') * z)) /\
             (!z. z IN upper_halfplane
                  ==> hecke_operator_level L q (&2)
                       (hecke_operator_level L q (&2)
                         (\z. f(Cx(&e') * (Cx(&q) * z)))) z =
                      qcoefficient (&1) f q *
                      hecke_operator_level L q (&2)
                       (\z. f(Cx(&e') * (Cx(&q) * z))) z -
                      (Cx(&q) * c' q) * f(Cx(&e') * (Cx(&q) * z)))`
  (LABEL_TAC "claim") THENL
   [X_GEN_TAC `e':num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`L:num`; `l:num`; `e':num`; `q:num`; `f:complex->complex`;
      `c':num->complex`] MLES_DILATION_PAIR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`hecke_operator_level L q (&2)`; `upper_halfplane`;
      `qcoefficient (&1) (f:complex->complex) q`;
      `Cx(&q) * (c':num->complex) q`;
      `\z. (f:complex->complex)(Cx(&e') * z)`;
      `\z. (f:complex->complex)(Cx(&e') * (Cx(&q) * z))`]
     MLES_QUADRATIC) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[MLES_HECKE_OPERATOR_LEVEL_LINEAR];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN
      ASM_SIMP_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`qcoefficient (&1) (f:complex->complex) q`;
    `Cx(&q) * (c':num->complex) q`] THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `(q:num) divides e` THENL
   [SUBGOAL_THEN `?e'. (e:num) = e' * q`
     (X_CHOOSE_THEN `e':num` SUBST_ALL_TAC) THENL
     [UNDISCH_TAC `(q:num) divides e` THEN REWRITE_TAC[divides] THEN
      MESON_TAC[MULT_SYM];
      ALL_TAC] THEN
    USE_THEN "claim" (MP_TAC o SPEC `e':num`) THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [DISCH_TAC THEN USE_THEN "q2" MP_TAC THEN REWRITE_TAC[EXP_2] THEN
        USE_THEN "le" MP_TAC THEN UNDISCH_TAC `(q:num) divides e'` THEN
        CONV_TAC NUMBER_RULE;
        USE_THEN "le" MP_TAC THEN REWRITE_TAC[MULT_ASSOC]];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; GSYM COMPLEX_MUL_ASSOC] THEN
    SIMP_TAC[];
    USE_THEN "claim" (MP_TAC o SPEC `e:num`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_MUL THEN
      ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
      REWRITE_TAC[COPRIME_RMUL] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      SIMP_TAC[]]]);;

(* ========================================================================= *)
(* THE PERIOD CLASSES OF THE DILATED NEWFORMS. ES(g) = ml_period_hom of the  *)
(* cusp form g on Gamma_H(L). A relation g0 = a g1 + b g2 on the upper       *)
(* half-plane gives ES(g0) = a ES(g1) + b ES(g2) pointwise; with the         *)
(* equivariance of the period map (FLT/ml_aut_chiperiod.ml) the class        *)
(* w = ES(f(e z)) is an eigenvector of the T_m (m prime, not dividing L) and *)
(* of the diamonds, and U_q (U_q w) + b w = a U_q w for the q of qs.         *)
(* ========================================================================= *)

let MLES_PERIOD_HOM_COMB = prove
 (`!L (H:int->bool) g0 g1 g2 a b.
        H subgroup_of unit_group(integer_mod_ring L) /\
        g0 IN cusp_forms (&2) (cohcarrier_gamma_h L H) /\
        g1 IN cusp_forms (&2) (cohcarrier_gamma_h L H) /\
        g2 IN cusp_forms (&2) (cohcarrier_gamma_h L H) /\
        (!z. z IN upper_halfplane ==> g0 z = a * g1 z + b * g2 z)
        ==> ml_period_hom (cohcarrier_gamma_h L H) g0 =
            RESTRICTION (cohcarrier_gamma_h L H)
              (\x. a * ml_period_hom (cohcarrier_gamma_h L H) g1 x +
                   b * ml_period_hom (cohcarrier_gamma_h L H) g2 x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:num`; `H:int->bool`; `a:complex`; `b:complex`;
    `g1:complex->complex`; `g2:complex->complex`]
   MLCHP_PERIOD_HOM_LINEAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[ml_period_hom; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC EPERIOD_UHP_EQ THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `g0 IN cusp_forms (&2) (cohcarrier_gamma_h L H)` THEN
    SIMP_TAC[IN_CUSP_FORMS];
    MP_TAC(SPECL [`L:num`; `H:int->bool`] MLCHP_GAMMA_H_SUBGROUP) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT1) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let MLES_PERIOD_HOM_SCALAR = prove
 (`!L (H:int->bool) m gf a.
        H subgroup_of unit_group(integer_mod_ring L) /\ ~(m = 0) /\
        gf IN cusp_forms (&2) (cohcarrier_gamma_h L H) /\
        (!z. z IN upper_halfplane
             ==> hecke_operator_level L m (&2) gf z = a * gf z)
        ==> ml_period_hom (cohcarrier_gamma_h L H)
              (hecke_operator_level L m (&2) gf) =
            SND(cohcarrier_h1 L H (ring_module complex_ring)) a
              (ml_period_hom (cohcarrier_gamma_h L H) gf)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:num`; `H:int->bool`; `hecke_operator_level L m (&2) gf`;
    `gf:complex->complex`; `gf:complex->complex`; `a:complex`; `Cx(&0)`]
   MLES_PERIOD_HOM_COMB) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
    MATCH_MP_TAC MLCHP_HECKE_OPERATOR_LEVEL_CUSP_FORMS_GAMMA_H THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MLES_H1_OPS; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]]);;

(* A unit d of Z/L is the residue of the natural number num_of_int d. *)
let MLES_UNIT_NUM = prove
 (`!L d. ~(L = 0) /\ d IN group_carrier(unit_group(integer_mod_ring L))
         ==> &(num_of_int d) = d /\ d rem &L = d /\
             coprime(num_of_int d,L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `d:int`] MLCHI_IN_UNITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&(num_of_int d):int) = d` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[num_coprime; INT_REM_EQ_SELF; INT_ABS_NUM]);;

let MLES_DILATION_CLASS = prove
 (`!L (H:int->bool) (sp:num->bool) (dq:num->int) qs (chi:num->complex)
    l e f (c':num->complex) w.
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        dirichlet_character L chi /\
        (!d. d IN H ==> chi(num_of_int d) = Cx(&1)) /\
        l * e divides L /\ f IN hecke_newforms (&2) l /\
        dirichlet_character l c' /\ f IN cusp_forms_character (&2) l c' /\
        (!j. coprime(j,L) ==> chi j = c' j) /\
        (!q. q IN qs
             ==> prime q /\ q divides L /\ ~(q EXP 2 divides L) /\
                 dq q IN group_carrier(unit_group(integer_mod_ring L)) /\
                 (dq q == &q) (mod &(L DIV q))) /\
        w = ml_period_hom (cohcarrier_gamma_h L H) (\z. f(Cx(&e) * z))
        ==> w IN group_carrier
                  (FST(cohcarrier_h1 L H (ring_module complex_ring))) /\
            (!t. t IN mlcar_gens L sp {}
                 ==> ?c. cohcarrier_op_family L H (ring_module complex_ring)
                          t w =
                         SND(cohcarrier_h1 L H (ring_module complex_ring))
                          c w) /\
            (!q. q IN qs
                 ==> ?a b c.
                        group_mul
                         (FST(cohcarrier_h1 L H (ring_module complex_ring)))
                         (cohcarrier_op_family L H (ring_module complex_ring)
                           (INL q)
                           (cohcarrier_op_family L H
                             (ring_module complex_ring) (INL q) w))
                         (SND(cohcarrier_h1 L H (ring_module complex_ring))
                           b w) =
                        SND(cohcarrier_h1 L H (ring_module complex_ring)) a
                         (cohcarrier_op_family L H (ring_module complex_ring)
                           (INL q) w) /\
                        cohcarrier_op_family L H (ring_module complex_ring)
                         (INR (dq q)) w =
                        SND(cohcarrier_h1 L H (ring_module complex_ring))
                         c w /\
                        (a pow 2 = Cx(&4) * b ==> b = Cx(&q) * c))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps
   ["L"; "H"; "chi"; "triv"; "le"; "new"; "chc"; "fch"; "ind"; "qs";
    "w"]) THEN
  REMOVE_THEN "w" SUBST1_TAC THEN
  SUBGOAL_THEN
   `(\z. (f:complex->complex)(Cx(&e) * z)) IN
    cusp_forms_character (&2) L chi`
  (LABEL_TAC "gch") THENL
   [MATCH_MP_TAC CUSP_FORMS_CHARACTER_DILATION THEN
    MAP_EVERY EXISTS_TAC [`l:num`; `c':num->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. (f:complex->complex)(Cx(&e) * z)) IN
    cusp_forms (&2) (cohcarrier_gamma_h L H)`
  (LABEL_TAC "gc") THENL
   [MATCH_MP_TAC MLCHP_CUSP_FORMS_CHARACTER_GAMMA_H THEN
    EXISTS_TAC `chi:num->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier(unit_group(integer_mod_ring L))
        ==> cohcarrier_diamond L H d
             (ml_period_hom (cohcarrier_gamma_h L H)
               (\z. (f:complex->complex)(Cx(&e) * z))) =
            SND(cohcarrier_h1 L H (ring_module complex_ring))
             ((chi:num->complex)(num_of_int d))
             (ml_period_hom (cohcarrier_gamma_h L H) (\z. f(Cx(&e) * z)))`
  (LABEL_TAC "dia") THENL
   [X_GEN_TAC `d:int` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`L:num`; `d:int`] MLES_UNIT_NUM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPECL
     [`L:num`; `H:int->bool`; `chi:num->complex`; `num_of_int d`;
      `\z. (f:complex->complex)(Cx(&e) * z)`]
     MLCHP_PERIOD_HOM_DIAMOND_CHARACTER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[MLES_H1_OPS];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MLCHP_PERIOD_HOM_IN_H1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[mlcar_gens; cohcarrier_gens; IN_ELIM_THM; IN_UNION;
                NOT_IN_EMPTY] THEN
    X_GEN_TAC `t:num+int` THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "nq")) THEN
    DISCH_THEN(DISJ_CASES_THEN2
     (X_CHOOSE_THEN `m:num`
       (CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1) SUBST_ALL_TAC))
     (X_CHOOSE_THEN `d:int`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
    REWRITE_TAC[COHCARRIER_OP_FAMILY] THENL
     [USE_THEN "nq" (MP_TAC o SPEC `m:num`) THEN REWRITE_TAC[] THEN
      DISCH_TAC THEN
      EXISTS_TAC `qcoefficient (&1) (f:complex->complex) m` THEN
      MP_TAC(SPECL
       [`L:num`; `H:int->bool`; `m:num`;
        `\z. (f:complex->complex)(Cx(&e) * z)`]
       MLCHP_PERIOD_HOM_HECKE_T) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC MLES_PERIOD_HOM_SCALAR THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ); ALL_TAC] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS_DILATION THEN
      EXISTS_TAC `l:num` THEN
      ASM_SIMP_TAC[PRIME_COPRIME_EQ; PRIME_IMP_NZ];
      EXISTS_TAC `(chi:num->complex)(num_of_int d)` THEN
      USE_THEN "dia" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  USE_THEN "qs" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL
   [`L:num`; `l:num`; `e:num`; `q:num`; `f:complex->complex`;
    `c':num->complex`] MLES_DILATION_UQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:complex` (X_CHOOSE_THEN `b:complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "uu") (LABEL_TAC "ab")))) THEN
  MAP_EVERY EXISTS_TAC
   [`a:complex`; `b:complex`;
    `(chi:num->complex)(num_of_int((dq:num->int) q))`] THEN
  REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
  SUBGOAL_THEN
   `~(q = 0) /\
    hecke_operator_level L q (&2) (\z. (f:complex->complex)(Cx(&e) * z)) IN
    cusp_forms (&2) (cohcarrier_gamma_h L H)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ); DISCH_TAC] THEN
    MATCH_MP_TAC MLCHP_HECKE_OPERATOR_LEVEL_CUSP_FORMS_GAMMA_H THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`L:num`; `H:int->bool`; `q:num`;
    `\z. (f:complex->complex)(Cx(&e) * z)`]
   MLCHP_PERIOD_HOM_HECKE_U) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(SPECL
   [`L:num`; `H:int->bool`; `q:num`;
    `hecke_operator_level L q (&2) (\z. (f:complex->complex)(Cx(&e) * z))`]
   MLCHP_PERIOD_HOM_HECKE_U) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`L:num`; `H:int->bool`;
      `hecke_operator_level L q (&2)
        (hecke_operator_level L q (&2)
          (\z. (f:complex->complex)(Cx(&e) * z)))`;
      `hecke_operator_level L q (&2)
        (\z. (f:complex->complex)(Cx(&e) * z))`;
      `\z. (f:complex->complex)(Cx(&e) * z)`; `a:complex`; `--b:complex`]
     MLES_PERIOD_HOM_COMB) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MLCHP_HECKE_OPERATOR_LEVEL_CUSP_FORMS_GAMMA_H THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        CONV_TAC COMPLEX_RING];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[MLES_H1_OPS; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN CONV_TAC COMPLEX_RING;
    USE_THEN "dia" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN USE_THEN "ab" MP_TAC THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`L:num`; `(dq:num->int) q`] MLES_UNIT_NUM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    TRANS_TAC EQ_TRANS `(c':num->complex)(num_of_int((dq:num->int) q))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `l:num` THEN
      ASM_REWRITE_TAC[num_congruent] THEN
      MATCH_MP_TAC(INTEGER_RULE
       `!a b m n:int. (b == a) (mod m) /\ n divides m
                      ==> (a == b) (mod n)`) THEN
      EXISTS_TAC `&(L DIV q):int` THEN ASM_REWRITE_TAC[GSYM num_divides] THEN
      MP_TAC(SPECL [`q:num`; `L:num`] DIVIDES_DIV_MULT) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `coprime(l:num,q)` MP_TAC THENL
       [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
        ALL_TAC] THEN
      USE_THEN "le" MP_TAC THEN SPEC_TAC(`L DIV q`,`d0:num`) THEN
      CONV_TAC NUMBER_RULE;
      CONV_TAC SYM_CONV THEN USE_THEN "ind" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC]]);;

(* ========================================================================= *)
(* FROM THE RELATIONS OF A CLASS TO ANNIHILATORS (a module (G,ph) over a     *)
(* commutative ring pl), and the classes with these relations: the product   *)
(* over qs of the (U_q^2 - q <dq q>)^2 maps them to sums of eigenvectors.    *)
(* ========================================================================= *)

let MLES_EIGEN_ANN = prove
 (`!(pl:A ring) (G:B group) (ph:A->B->B) xx kc w.
        module pl (G,ph) /\ xx IN ring_carrier pl /\ kc IN ring_carrier pl /\
        w IN group_carrier G
        ==> (ph (ring_sub pl xx kc) w = group_id G <=> ph xx w = ph kc w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL th]) THEN
  MATCH_MP_TAC GROUP_DIV_EQ_ID THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]));;

let MLES_QUAD_ANN = prove
 (`!(pl:A ring) (G:B group) (ph:A->B->B) xx ka kb w.
        module pl (G,ph) /\ xx IN ring_carrier pl /\ ka IN ring_carrier pl /\
        kb IN ring_carrier pl /\ w IN group_carrier G /\
        group_mul G (ph xx (ph xx w)) (ph (ring_mul pl ka kb) w) =
        ph (ring_add pl ka kb) (ph xx w)
        ==> ph (ring_mul pl (ring_sub pl xx ka) (ring_sub pl xx kb)) w =
            group_id G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps ["mod"; "x"; "ka"; "kb"; "w"; "rel"]) THEN
  USE_THEN "mod" (LABEL_TAC "smin" o MATCH_MP MODULE_SMUL) THEN
  MP_TAC(ISPECL [`pl:A ring`; `xx:A`; `ka:A`; `kb:A`]
    MLES_RING_QUADRATIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "mod" (MP_TAC o SPECL
   [`ring_add pl (ring_mul pl (xx:A) xx) (ring_mul pl ka kb)`;
    `ring_mul pl (ring_add pl (ka:A) kb) xx`; `w:B`] o
   MATCH_MP MODULE_SUB_SMUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_ADD]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "mod" (MP_TAC o SPECL
   [`ring_mul pl (xx:A) xx`; `ring_mul pl (ka:A) kb`; `w:B`] o
   MATCH_MP MODULE_ADD_SMUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "mod" (MP_TAC o SPECL [`xx:A`; `xx:A`; `w:B`] o
   MATCH_MP MODULE_MUL_SMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "mod" (MP_TAC o SPECL
   [`ring_add pl (ka:A) kb`; `xx:A`; `w:B`] o MATCH_MP MODULE_MUL_SMUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "rel" SUBST1_TAC THEN MATCH_MP_TAC GROUP_DIV_REFL THEN
  ASM_SIMP_TAC[RING_ADD]);;

let MLES_SQUARE_ANN = prove
 (`!(pl:A ring) (G:B group) (ph:A->B->B) xx yy ka kq kc w.
        module pl (G,ph) /\ xx IN ring_carrier pl /\ yy IN ring_carrier pl /\
        ka IN ring_carrier pl /\ kq IN ring_carrier pl /\
        kc IN ring_carrier pl /\ w IN group_carrier G /\
        ring_mul pl ka ka = ring_mul pl kq kc /\
        ph (ring_mul pl (ring_sub pl xx ka) (ring_sub pl xx ka)) w =
        group_id G /\
        ph (ring_sub pl yy kc) w = group_id G
        ==> ph (ring_pow pl
                 (ring_sub pl (ring_pow pl xx 2) (ring_mul pl kq yy)) 2) w =
            group_id G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps
   ["mod"; "x"; "y"; "ka"; "kq"; "kc"; "w"; "sq"; "q0"; "d0"]) THEN
  MP_TAC(ISPECL [`pl:A ring`; `xx:A`; `yy:A`; `ka:A`; `kq:A`; `kc:A`]
    MLES_RING_SQUARE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_sub pl (xx:A) ka IN ring_carrier pl /\
    ring_add pl xx ka IN ring_carrier pl /\
    ring_sub pl yy kc IN ring_carrier pl /\
    ring_add pl kq kq IN ring_carrier pl /\
    ring_pow pl kq 2 IN ring_carrier pl`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_ADD; RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow pl (ring_add pl (xx:A) ka) 2 IN ring_carrier pl /\
    ring_sub pl (ring_mul pl (ring_pow pl kq 2) (ring_sub pl yy kc))
                (ring_mul pl (ring_add pl kq kq)
                   (ring_mul pl (ring_sub pl xx ka) (ring_add pl xx ka))) IN
    ring_carrier pl /\
    ring_mul pl (ring_sub pl xx ka) (ring_sub pl xx ka) IN ring_carrier pl /\
    ring_sub pl yy kc IN ring_carrier pl`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_ADD; RING_SUB; RING_MUL]; ALL_TAC] THEN
  ABBREV_TAC `s1 = ring_pow pl (ring_add pl (xx:A) ka) 2` THEN
  ABBREV_TAC
   `s2 = ring_sub pl (ring_mul pl (ring_pow pl kq 2) (ring_sub pl yy kc))
                (ring_mul pl (ring_add pl kq kq)
                   (ring_mul pl (ring_sub pl xx ka)
                                (ring_add pl (xx:A) ka)))` THEN
  ABBREV_TAC
   `t1 = ring_mul pl (ring_sub pl (xx:A) ka) (ring_sub pl xx ka)` THEN
  ABBREV_TAC `t2 = ring_sub pl (yy:A) kc` THEN
  USE_THEN "mod" (fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_ADD_SMUL th; MATCH_MP MODULE_MUL_SMUL th;
                 MATCH_MP MODULE_SMUL_ID th; RING_MUL; GROUP_MUL_LID;
                 GROUP_ID]));;

(* A tactic of this file: with the labelled assumption "kh" that the         *)
(* constants poly_const complex_ring are a ring homomorphism into a ring pl, *)
(* fold products and sums of constants in pl into constants.                 *)
let mles_const_fold_tac =
  USE_THEN "kh" (fun th ->
    REWRITE_TAC
     [GSYM(REWRITE_RULE[COMPLEX_RING_CLAUSES; IN_UNIV]
            (MATCH_MP RING_HOMOMORPHISM_MUL th));
      GSYM(REWRITE_RULE[COMPLEX_RING_CLAUSES; IN_UNIV]
            (MATCH_MP RING_HOMOMORPHISM_ADD th))]);;

let MLES_GOOD_SUMS = prove
 (`!L (H:int->bool) (sp:num->bool) (dq:num->int) qs w.
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        FINITE qs /\
        (!q. q IN qs
             ==> prime q /\ q divides L /\
                 dq q IN group_carrier(unit_group(integer_mod_ring L))) /\
        w IN group_carrier
              (FST(cohcarrier_h1 L H (ring_module complex_ring))) /\
        (!t. t IN mlcar_gens L sp {}
             ==> ?c. cohcarrier_op_family L H (ring_module complex_ring)
                      t w =
                     SND(cohcarrier_h1 L H (ring_module complex_ring))
                      c w) /\
        (!q. q IN qs
             ==> ?a b c.
                    group_mul
                     (FST(cohcarrier_h1 L H (ring_module complex_ring)))
                     (cohcarrier_op_family L H (ring_module complex_ring)
                       (INL q)
                       (cohcarrier_op_family L H
                         (ring_module complex_ring) (INL q) w))
                     (SND(cohcarrier_h1 L H (ring_module complex_ring))
                       b w) =
                    SND(cohcarrier_h1 L H (ring_module complex_ring)) a
                     (cohcarrier_op_family L H (ring_module complex_ring)
                       (INL q) w) /\
                    cohcarrier_op_family L H (ring_module complex_ring)
                     (INR (dq q)) w =
                    SND(cohcarrier_h1 L H (ring_module complex_ring))
                     c w /\
                    (a pow 2 = Cx(&4) * b ==> b = Cx(&q) * c))
        ==> mlcar_sums (FST(cohcarrier_h1 L H (ring_module complex_ring)))
              (mlcar_eigen complex_ring L H sp qs)
              (cohcarrier_heckedata_op_alg_hom complex_ring
                (FST(cohcarrier_h1 L H (ring_module complex_ring)),
                 SND(cohcarrier_h1 L H (ring_module complex_ring)))
                (cohcarrier_gens L sp)
                (cohcarrier_op_family L H (ring_module complex_ring))
                (ring_product
                  (poly_ring complex_ring (cohcarrier_gens L sp)) qs
                  (\q. ring_pow
                        (poly_ring complex_ring (cohcarrier_gens L sp))
                        (ring_sub
                          (poly_ring complex_ring (cohcarrier_gens L sp))
                          (ring_pow
                            (poly_ring complex_ring (cohcarrier_gens L sp))
                            (poly_var complex_ring (INL q)) 2)
                          (ring_mul
                            (poly_ring complex_ring (cohcarrier_gens L sp))
                            (poly_const complex_ring
                              (ring_of_num complex_ring q))
                            (poly_var complex_ring (INR (dq q)))))
                        2))
                w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps
   ["L"; "H"; "fin"; "qs"; "w"; "eig"; "quad"]) THEN
  MP_TAC(ISPECL [`L:num`; `H:int->bool`; `sp:num->bool`]
    MLES_H1_HECKE_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(mlcar_label_hyps ["m0"; "m1"; "hv"; "hc"]) THEN
  MP_TAC(ISPECL [`complex_ring`; `cohcarrier_gens L (sp:num->bool)`]
    RING_HOMOMORPHISM_POLY_CONST) THEN
  DISCH_THEN(LABEL_TAC "kh") THEN
  SUBGOAL_THEN
   `(!t. t IN cohcarrier_gens L sp
         ==> poly_var complex_ring t IN
             ring_carrier(poly_ring complex_ring (cohcarrier_gens L sp))) /\
    (!c. poly_const complex_ring c IN
         ring_carrier(poly_ring complex_ring (cohcarrier_gens L sp)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "vin") (LABEL_TAC "cin")) THENL
   [SIMP_TAC[POLY_VAR; POLY_CONST; COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!q. q IN qs
         ==> INL q IN cohcarrier_gens L sp /\
             INR ((dq:num->int) q) IN cohcarrier_gens L sp) /\
    (!t. t IN mlcar_gens L sp {} ==> t IN cohcarrier_gens L sp)`
  (CONJUNCTS_THEN2 (LABEL_TAC "gq") (LABEL_TAC "gt")) THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      USE_THEN "qs" (MP_TAC o SPEC `q:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MESON_TAC[MLLIFT_GENS];
      REWRITE_TAC[GSYM SUBSET; MLCAR_GENS_SUBSET]];
    ALL_TAC] THEN
  ABBREV_TAC `gh = FST(cohcarrier_h1 L H (ring_module complex_ring))` THEN
  ABBREV_TAC `sm = SND(cohcarrier_h1 L H (ring_module complex_ring))` THEN
  ABBREV_TAC `opf = cohcarrier_op_family L H (ring_module complex_ring)` THEN
  ABBREV_TAC `gn = cohcarrier_gens L (sp:num->bool)` THEN
  ABBREV_TAC `pl = poly_ring complex_ring (gn:num+int->bool)` THEN
  ABBREV_TAC
   `ph = cohcarrier_heckedata_op_alg_hom complex_ring
          (gh:(int^2^2->complex)group,
           sm:complex->(int^2^2->complex)->(int^2^2->complex))
          (gn:num+int->bool) opf` THEN
  SUBGOAL_THEN
   `!t v. t IN gn /\ v IN group_carrier gh
          ==> (opf:num+int->(int^2^2->complex)->(int^2^2->complex)) t v IN
              group_carrier gh`
  (LABEL_TAC "opin") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "hv" (MP_TAC o SPECL [`t:num+int`; `v:int^2^2->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "m1" (MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `pl:((num+int->num)->complex)ring`;
    `poly_const complex_ring:complex->(num+int->num)->complex`;
    `gh:(int^2^2->complex)group`;
    `ph:((num+int->num)->complex)->(int^2^2->complex)->(int^2^2->complex)`;
    `poly_var complex_ring:num+int->(num+int->num)->complex`;
    `INL:num->num+int`;
    `\q. ring_pow pl
          (ring_sub pl (ring_pow pl (poly_var complex_ring (INL q)) 2)
             (ring_mul pl (poly_const complex_ring
                             (ring_of_num complex_ring q))
                          (poly_var complex_ring (INR ((dq:num->int) q)))))
          2`]
   MLES_EIGEN_INDUCT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FIELD_COMPLEX_RING]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `qs:num->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`mlcar_gens L (sp:num->bool) {}`; `w:int^2^2->complex`]) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `t:num+int` THEN DISCH_TAC THEN
      USE_THEN "vin" MATCH_MP_TAC THEN USE_THEN "gt" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      USE_THEN "gq" (MP_TAC o SPEC `q:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      SUBGOAL_THEN
       `poly_var complex_ring (INL q) IN
        ring_carrier (pl:((num+int->num)->complex)ring) /\
        poly_var complex_ring (INR ((dq:num->int) q)) IN ring_carrier pl`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_POW; RING_SUB; RING_MUL];
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `t:num+int` THEN DISCH_TAC THEN
      USE_THEN "eig" (MP_TAC o SPEC `t:num+int`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(t:num+int) IN gn` ASSUME_TAC THENL
       [USE_THEN "gt" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`pl:((num+int->num)->complex)ring`; `gh:(int^2^2->complex)group`;
        `ph:((num+int->num)->complex)->(int^2^2->complex)->
            (int^2^2->complex)`;
        `poly_var complex_ring (t:num+int):(num+int->num)->complex`;
        `poly_const complex_ring (c:complex):(num+int->num)->complex`;
        `w:int^2^2->complex`] MLES_EIGEN_ANN) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      USE_THEN "gq" (MP_TAC o SPEC `q:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      USE_THEN "quad" (MP_TAC o SPEC `q:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:complex` (X_CHOOSE_THEN `b:complex`
       (X_CHOOSE_THEN `c:complex`
         (mlcar_label_hyps ["rel"; "dia"; "cond"])))) THEN
      MP_TAC(SPECL [`a:complex`; `b:complex`] MLES_COMPLEX_ROOTS) THEN
      DISCH_THEN(X_CHOOSE_THEN `al:complex` (X_CHOOSE_THEN `be:complex`
       (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (SUBST_ALL_TAC o SYM)))) THEN
      MAP_EVERY EXISTS_TAC [`al:complex`; `be:complex`] THEN
      SUBGOAL_THEN
       `(opf:num+int->(int^2^2->complex)->(int^2^2->complex)) (INL q) w IN
        group_carrier gh`
      ASSUME_TAC THENL
       [USE_THEN "opin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(ph:((num+int->num)->complex)->(int^2^2->complex)->
            (int^2^2->complex))
         (ring_mul pl
           (ring_sub pl (poly_var complex_ring (INL (q:num)))
                        (poly_const complex_ring al))
           (ring_sub pl (poly_var complex_ring (INL q))
                        (poly_const complex_ring be))) w =
        group_id gh`
      (LABEL_TAC "Q") THENL
       [MATCH_MP_TAC MLES_QUAD_ANN THEN ASM_SIMP_TAC[] THEN
        mles_const_fold_tac THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      SUBGOAL_THEN `al * al = Cx(&q) * c` ASSUME_TAC THENL
       [USE_THEN "cond" MATCH_MP_TAC THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      MATCH_MP_TAC MLES_SQUARE_ANN THEN
      MAP_EVERY EXISTS_TAC
       [`poly_const complex_ring (al:complex):(num+int->num)->complex`;
        `poly_const complex_ring (c:complex):(num+int->num)->complex`] THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [mles_const_fold_tac THEN REWRITE_TAC[COMPLEX_RING_OF_NUM] THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`pl:((num+int->num)->complex)ring`; `gh:(int^2^2->complex)group`;
          `ph:((num+int->num)->complex)->(int^2^2->complex)->
              (int^2^2->complex)`;
          `poly_var complex_ring (INR ((dq:num->int) q)):
           (num+int->num)->complex`;
          `poly_const complex_ring (c:complex):(num+int->num)->complex`;
          `w:int^2^2->complex`] MLES_EIGEN_ANN) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MLCAR_SUMS_MONO) THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; mlcar_eigen; COMPLEX_RING_CLAUSES;
                  IN_UNIV] THEN
  X_GEN_TAC `v:int^2^2->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vt")) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:num+int` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(t:num+int) IN gn /\
    t IN mlcar_gens L (sp:num->bool) {} UNION IMAGE INL qs`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(t:num+int) IN mlcar_gens L (sp:num->bool) qs` THEN
    ASM_REWRITE_TAC[mlcar_gens; IN_ELIM_THM; IN_UNION; IN_IMAGE;
                    NOT_IN_EMPTY] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "vt" (MP_TAC o SPEC `t:num+int`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:complex` THEN
  MP_TAC(ISPECL
   [`pl:((num+int->num)->complex)ring`; `gh:(int^2^2->complex)group`;
    `ph:((num+int->num)->complex)->(int^2^2->complex)->(int^2^2->complex)`;
    `poly_var complex_ring (t:num+int):(num+int->num)->complex`;
    `poly_const complex_ring (c:complex):(num+int->num)->complex`;
    `v:int^2^2->complex`] MLES_EIGEN_ANN) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* THE CLASSES THAT A POLYNOMIAL pr MAPS TO SUMS OF EIGENVECTORS: they       *)
(* contain 0 and are closed under addition, scalars and finite pointwise     *)
(* combinations; if cnj o pr = pr they are closed under the conjugation of   *)
(* the coefficients (FLT/ml_aut_lift.ml: MLLIFT_REDUCTION). The              *)
(* product polynomial of the (U_q^2 - q <dq q>)^2 has cnj o pr = pr.         *)
(* ========================================================================= *)

let MLES_H1_HECKE_HOM = prove
 (`!L (H:int->bool) (sp:num->bool).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L)
        ==> (!p. p IN ring_carrier
                       (poly_ring complex_ring (cohcarrier_gens L sp))
                 ==> module_homomorphism complex_ring
                      ((FST(cohcarrier_h1 L H (ring_module complex_ring)),
                        SND(cohcarrier_h1 L H (ring_module complex_ring))),
                       (FST(cohcarrier_h1 L H (ring_module complex_ring)),
                        SND(cohcarrier_h1 L H (ring_module complex_ring))))
                      (cohcarrier_heckedata_op_alg_hom complex_ring
                        (FST(cohcarrier_h1 L H (ring_module complex_ring)),
                         SND(cohcarrier_h1 L H (ring_module complex_ring)))
                        (cohcarrier_gens L sp)
                        (cohcarrier_op_family L H (ring_module complex_ring))
                        p)) /\
            (!t. t IN cohcarrier_gens L sp
                 ==> module_homomorphism complex_ring
                      ((FST(cohcarrier_h1 L H (ring_module complex_ring)),
                        SND(cohcarrier_h1 L H (ring_module complex_ring))),
                       (FST(cohcarrier_h1 L H (ring_module complex_ring)),
                        SND(cohcarrier_h1 L H (ring_module complex_ring))))
                      (cohcarrier_op_family L H (ring_module complex_ring)
                        t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `L:num`; `H:int->bool`; `sp:num->bool`]
    MLLIFT_HECKEDATA_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "hyps")] THEN
  CONJ_TAC THENL
   [ALL_TAC; USE_THEN "hyps" (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `FST(cohcarrier_h1 L H (ring_module complex_ring))`;
    `SND(cohcarrier_h1 L H (ring_module complex_ring))`;
    `cohcarrier_gens L sp`;
    `cohcarrier_op_family L H (ring_module complex_ring)`]
   COHCARRIER_HECKEDATA_OP_ALG_HOM_MODULE_HOMOMORPHISM_VAR_CONST) THEN
  ANTS_TAC THENL [USE_THEN "hyps" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> SIMP_TAC[CONJUNCT1 th]));;

let MLES_SS_BASIC = prove
 (`!L (H:int->bool) (sp:num->bool) qs pr.
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        pr IN ring_carrier(poly_ring complex_ring (cohcarrier_gens L sp))
        ==> mlcar_sums (FST(cohcarrier_h1 L H (ring_module complex_ring)))
              (mlcar_eigen complex_ring L H sp qs)
              (cohcarrier_heckedata_op_alg_hom complex_ring
                (FST(cohcarrier_h1 L H (ring_module complex_ring)),
                 SND(cohcarrier_h1 L H (ring_module complex_ring)))
                (cohcarrier_gens L sp)
                (cohcarrier_op_family L H (ring_module complex_ring)) pr
                (group_id
                  (FST(cohcarrier_h1 L H (ring_module complex_ring))))) /\
            (!v v'. v IN group_carrier
                         (FST(cohcarrier_h1 L H (ring_module complex_ring))) /\
                    v' IN group_carrier
                         (FST(cohcarrier_h1 L H (ring_module complex_ring))) /\
                    mlcar_sums
                     (FST(cohcarrier_h1 L H (ring_module complex_ring)))
                     (mlcar_eigen complex_ring L H sp qs)
                     (cohcarrier_heckedata_op_alg_hom complex_ring
                       (FST(cohcarrier_h1 L H (ring_module complex_ring)),
                        SND(cohcarrier_h1 L H (ring_module complex_ring)))
                       (cohcarrier_gens L sp)
                       (cohcarrier_op_family L H (ring_module complex_ring))
                       pr v) /\
                    mlcar_sums
                     (FST(cohcarrier_h1 L H (ring_module complex_ring)))
                     (mlcar_eigen complex_ring L H sp qs)
                     (cohcarrier_heckedata_op_alg_hom complex_ring
                       (FST(cohcarrier_h1 L H (ring_module complex_ring)),
                        SND(cohcarrier_h1 L H (ring_module complex_ring)))
                       (cohcarrier_gens L sp)
                       (cohcarrier_op_family L H (ring_module complex_ring))
                       pr v')
                    ==> mlcar_sums
                         (FST(cohcarrier_h1 L H (ring_module complex_ring)))
                         (mlcar_eigen complex_ring L H sp qs)
                         (cohcarrier_heckedata_op_alg_hom complex_ring
                           (FST(cohcarrier_h1 L H (ring_module complex_ring)),
                            SND(cohcarrier_h1 L H (ring_module complex_ring)))
                           (cohcarrier_gens L sp)
                           (cohcarrier_op_family L H
                             (ring_module complex_ring))
                           pr
                           (group_mul
                             (FST(cohcarrier_h1 L H
                                   (ring_module complex_ring))) v v'))) /\
            (!b v. v IN group_carrier
                         (FST(cohcarrier_h1 L H (ring_module complex_ring))) /\
                   mlcar_sums
                    (FST(cohcarrier_h1 L H (ring_module complex_ring)))
                    (mlcar_eigen complex_ring L H sp qs)
                    (cohcarrier_heckedata_op_alg_hom complex_ring
                      (FST(cohcarrier_h1 L H (ring_module complex_ring)),
                       SND(cohcarrier_h1 L H (ring_module complex_ring)))
                      (cohcarrier_gens L sp)
                      (cohcarrier_op_family L H (ring_module complex_ring))
                      pr v)
                   ==> mlcar_sums
                        (FST(cohcarrier_h1 L H (ring_module complex_ring)))
                        (mlcar_eigen complex_ring L H sp qs)
                        (cohcarrier_heckedata_op_alg_hom complex_ring
                          (FST(cohcarrier_h1 L H (ring_module complex_ring)),
                           SND(cohcarrier_h1 L H (ring_module complex_ring)))
                          (cohcarrier_gens L sp)
                          (cohcarrier_op_family L H
                            (ring_module complex_ring))
                          pr
                          (SND(cohcarrier_h1 L H (ring_module complex_ring))
                            b v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:num`; `H:int->bool`; `sp:num->bool`]
    MLES_H1_HECKE_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "m0" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`L:num`; `H:int->bool`; `sp:num->bool`]
    MLES_H1_HECKE_HOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPEC `pr:(num+int->num)->complex`) (LABEL_TAC "oph")) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "prh")] THEN
  SUBGOAL_THEN
   `mlcar_eigen complex_ring L H sp qs SUBSET
    group_carrier(FST(cohcarrier_h1 L H (ring_module complex_ring)))`
  (LABEL_TAC "esub") THENL
   [REWRITE_TAC[mlcar_eigen; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b u. u IN mlcar_eigen complex_ring L H sp qs
          ==> SND(cohcarrier_h1 L H (ring_module complex_ring)) b u IN
              mlcar_eigen complex_ring L H sp qs`
  (LABEL_TAC "esm") THENL
   [MAP_EVERY X_GEN_TAC [`b:complex`; `u:int^2^2->complex`] THEN
    REWRITE_TAC[mlcar_eigen; IN_ELIM_THM; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ue")) THEN
    CONJ_TAC THENL
     [USE_THEN "m0" (MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      ALL_TAC] THEN
    X_GEN_TAC `t:num+int` THEN DISCH_TAC THEN
    USE_THEN "ue" (MP_TAC o SPEC `t:num+int`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:num+int) IN cohcarrier_gens L sp` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`L:num`; `sp:num->bool`; `qs:num->bool`]
        MLCAR_GENS_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "oph" (MP_TAC o SPEC `t:num+int`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`b:complex`; `u:int^2^2->complex`] o
      MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "m0" (MATCH_MP_TAC o MATCH_MP MODULE_SMUL_SMUL_SYM) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  ABBREV_TAC `gh = FST(cohcarrier_h1 L H (ring_module complex_ring))` THEN
  ABBREV_TAC `sm = SND(cohcarrier_h1 L H (ring_module complex_ring))` THEN
  ABBREV_TAC `es = mlcar_eigen complex_ring L H (sp:num->bool) qs` THEN
  ABBREV_TAC
   `phr = cohcarrier_heckedata_op_alg_hom complex_ring
           (gh:(int^2^2->complex)group,
            sm:complex->(int^2^2->complex)->(int^2^2->complex))
           (cohcarrier_gens L (sp:num->bool))
           (cohcarrier_op_family L H (ring_module complex_ring))
           (pr:(num+int->num)->complex)` THEN
  USE_THEN "prh" (LABEL_TAC "prg" o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "prg" (fun th ->
      REWRITE_TAC[MATCH_MP GROUP_HOMOMORPHISM_OF_ID th; MLCAR_SUMS_ID]);
    REPEAT STRIP_TAC THEN
    USE_THEN "prg" (fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th]) THEN
    MATCH_MP_TAC MLCAR_SUMS_MUL THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    USE_THEN "prh" (MP_TAC o SPECL [`b:complex`; `v:int^2^2->complex`] o
      MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`gh:(int^2^2->complex)group`; `gh:(int^2^2->complex)group`;
      `(sm:complex->(int^2^2->complex)->(int^2^2->complex)) b`;
      `es:(int^2^2->complex)->bool`; `es:(int^2^2->complex)->bool`;
      `(phr:(int^2^2->complex)->(int^2^2->complex)) v`]
     MLCAR_SUMS_IMAGE) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
    EXISTS_TAC `complex_ring` THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]]);;

let MLES_SS_VSUM = prove
 (`!L (H:int->bool) (sp:num->bool) qs pr (s:Q->bool) (a:Q->complex)
    (u:Q->int^2^2->complex).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        pr IN ring_carrier(poly_ring complex_ring (cohcarrier_gens L sp)) /\
        FINITE s /\
        (!i. i IN s
             ==> u i IN group_carrier
                         (FST(cohcarrier_h1 L H (ring_module complex_ring))) /\
                 mlcar_sums
                  (FST(cohcarrier_h1 L H (ring_module complex_ring)))
                  (mlcar_eigen complex_ring L H sp qs)
                  (cohcarrier_heckedata_op_alg_hom complex_ring
                    (FST(cohcarrier_h1 L H (ring_module complex_ring)),
                     SND(cohcarrier_h1 L H (ring_module complex_ring)))
                    (cohcarrier_gens L sp)
                    (cohcarrier_op_family L H (ring_module complex_ring))
                    pr (u i)))
        ==> RESTRICTION (cohcarrier_gamma_h L H)
              (\z. vsum s (\i. a i * u i z)) IN
            group_carrier
             (FST(cohcarrier_h1 L H (ring_module complex_ring))) /\
            mlcar_sums (FST(cohcarrier_h1 L H (ring_module complex_ring)))
             (mlcar_eigen complex_ring L H sp qs)
             (cohcarrier_heckedata_op_alg_hom complex_ring
               (FST(cohcarrier_h1 L H (ring_module complex_ring)),
                SND(cohcarrier_h1 L H (ring_module complex_ring)))
               (cohcarrier_gens L sp)
               (cohcarrier_op_family L H (ring_module complex_ring))
               pr
               (RESTRICTION (cohcarrier_gamma_h L H)
                 (\z. vsum s (\i. a i * u i z))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:num`; `H:int->bool`;
    `{w | w IN group_carrier
                (FST(cohcarrier_h1 L H (ring_module complex_ring))) /\
          mlcar_sums (FST(cohcarrier_h1 L H (ring_module complex_ring)))
           (mlcar_eigen complex_ring L H (sp:num->bool) qs)
           (cohcarrier_heckedata_op_alg_hom complex_ring
             (FST(cohcarrier_h1 L H (ring_module complex_ring)),
              SND(cohcarrier_h1 L H (ring_module complex_ring)))
             (cohcarrier_gens L sp)
             (cohcarrier_op_family L H (ring_module complex_ring))
             pr w)}`;
    `s:Q->bool`; `a:Q->complex`; `u:Q->int^2^2->complex`]
   MLES_H1_VSUM_CLOSED) THEN
  PURE_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`L:num`; `H:int->bool`; `sp:num->bool`; `qs:num->bool`;
    `pr:(num+int->num)->complex`] MLES_SS_BASIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(mlcar_label_hyps ["b0"; "b1"; "b2"]) THEN
  MP_TAC(ISPECL [`L:num`; `H:int->bool`; `sp:num->bool`]
    MLES_H1_HECKE_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_ACCEPT_TAC GROUP_ID;
    USE_THEN "b0" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`v:int^2^2->complex`; `v':int^2^2->complex`] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL];
      USE_THEN "b1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`b:complex`; `v:int^2^2->complex`] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      USE_THEN "b2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

let MLES_EPROD_CNJ = prove
 (`!L (sp:num->bool) (dq:num->int) qs.
        FINITE qs /\
        (!q. q IN qs
             ==> INL q IN cohcarrier_gens L sp /\
                 INR (dq q) IN cohcarrier_gens L sp)
        ==> cnj o
            ring_product (poly_ring complex_ring (cohcarrier_gens L sp)) qs
             (\q. ring_pow (poly_ring complex_ring (cohcarrier_gens L sp))
                   (ring_sub (poly_ring complex_ring (cohcarrier_gens L sp))
                     (ring_pow (poly_ring complex_ring (cohcarrier_gens L sp))
                       (poly_var complex_ring (INL q)) 2)
                     (ring_mul (poly_ring complex_ring (cohcarrier_gens L sp))
                       (poly_const complex_ring (ring_of_num complex_ring q))
                       (poly_var complex_ring (INR (dq q)))))
                   2) =
            ring_product (poly_ring complex_ring (cohcarrier_gens L sp)) qs
             (\q. ring_pow (poly_ring complex_ring (cohcarrier_gens L sp))
                   (ring_sub (poly_ring complex_ring (cohcarrier_gens L sp))
                     (ring_pow (poly_ring complex_ring (cohcarrier_gens L sp))
                       (poly_var complex_ring (INL q)) 2)
                     (ring_mul (poly_ring complex_ring (cohcarrier_gens L sp))
                       (poly_const complex_ring (ring_of_num complex_ring q))
                       (poly_var complex_ring (INR (dq q)))))
                   2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fin") (LABEL_TAC "qg")) THEN
  SUBGOAL_THEN
   `!q. q IN qs
        ==> poly_var complex_ring (INL q) IN
            ring_carrier(poly_ring complex_ring (cohcarrier_gens L sp)) /\
            poly_var complex_ring (INR ((dq:num->int) q)) IN
            ring_carrier(poly_ring complex_ring (cohcarrier_gens L sp)) /\
            poly_const complex_ring (ring_of_num complex_ring q) IN
            ring_carrier(poly_ring complex_ring (cohcarrier_gens L sp))`
  (LABEL_TAC "car") THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "qg" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SIMP_TAC[POLY_VAR; POLY_CONST; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (poly_ring complex_ring (cohcarrier_gens L sp),
      poly_ring complex_ring (cohcarrier_gens L sp))
     (\p:(num+int->num)->complex. cnj o p)`
  (LABEL_TAC "hom") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_RINGS THEN
    REWRITE_TAC[RING_HOMOMORPHISM_CNJ];
    ALL_TAC] THEN
  ABBREV_TAC `pl = poly_ring complex_ring (cohcarrier_gens L sp)` THEN
  USE_THEN "hom" (MP_TAC o ISPECL
   [`\q. ring_pow pl
          (ring_sub pl (ring_pow pl (poly_var complex_ring (INL q)) 2)
             (ring_mul pl (poly_const complex_ring
                             (ring_of_num complex_ring q))
                          (poly_var complex_ring (INR ((dq:num->int) q)))))
          2`;
    `qs:num->bool`] o MATCH_MP RING_HOMOMORPHISM_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "car" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_SIMP_TAC[RING_POW; RING_SUB; RING_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  USE_THEN "car" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "hom" (fun th ->
    ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_POW th);
                 BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB th);
                 BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th);
                 RING_POW; RING_SUB; RING_MUL]) THEN
  REWRITE_TAC[MATCH_MP POLY_COMPOSE_HOMOMORPHISM_VAR
               RING_HOMOMORPHISM_CNJ] THEN
  SIMP_TAC[MATCH_MP (REWRITE_RULE[IMP_CONJ] POLY_COMPOSE_HOMOMORPHISM_CONST)
            RING_HOMOMORPHISM_CNJ;
           RING_OF_NUM;
           MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM RING_HOMOMORPHISM_CNJ]);;

let MLES_SS_CNJ = prove
 (`!L (H:int->bool) (sp:num->bool) qs pr v.
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        pr IN ring_carrier(poly_ring complex_ring (cohcarrier_gens L sp)) /\
        cnj o pr = pr /\
        v IN group_carrier
              (FST(cohcarrier_h1 L H (ring_module complex_ring))) /\
        mlcar_sums (FST(cohcarrier_h1 L H (ring_module complex_ring)))
         (mlcar_eigen complex_ring L H sp qs)
         (cohcarrier_heckedata_op_alg_hom complex_ring
           (FST(cohcarrier_h1 L H (ring_module complex_ring)),
            SND(cohcarrier_h1 L H (ring_module complex_ring)))
           (cohcarrier_gens L sp)
           (cohcarrier_op_family L H (ring_module complex_ring)) pr v)
        ==> cohcarrier_coeff_map L H cnj v IN
            group_carrier
             (FST(cohcarrier_h1 L H (ring_module complex_ring))) /\
            mlcar_sums (FST(cohcarrier_h1 L H (ring_module complex_ring)))
             (mlcar_eigen complex_ring L H sp qs)
             (cohcarrier_heckedata_op_alg_hom complex_ring
               (FST(cohcarrier_h1 L H (ring_module complex_ring)),
                SND(cohcarrier_h1 L H (ring_module complex_ring)))
               (cohcarrier_gens L sp)
               (cohcarrier_op_family L H (ring_module complex_ring)) pr
               (cohcarrier_coeff_map L H cnj v))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps ["L"; "H"; "pr"; "fix"; "v"; "sv"]) THEN
  SUBGOAL_THEN
   `!u. u IN group_carrier
              (FST(cohcarrier_h1 L H (ring_module complex_ring)))
        ==> cohcarrier_coeff_map L H cnj u IN
            group_carrier
             (FST(cohcarrier_h1 L H (ring_module complex_ring)))`
  (LABEL_TAC "cin") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`complex_ring`; `complex_ring`]
      MLLIFT_COEFF_MAP_IN_H1) THEN
    EXISTS_TAC `ring_module complex_ring` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; MLCHI_CNJ_GROUP_HOMOMORPHISM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "cin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `complex_ring`; `cnj`; `L:num`; `H:int->bool`;
    `sp:num->bool`; `pr:(num+int->num)->complex`; `v:int^2^2->complex`]
   MLLIFT_REDUCTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_HOMOMORPHISM_CNJ]; ALL_TAC] THEN
  USE_THEN "fix" (fun th -> PURE_REWRITE_TAC[th]) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`FST(cohcarrier_h1 L H (ring_module complex_ring))`;
    `FST(cohcarrier_h1 L H (ring_module complex_ring))`;
    `cohcarrier_coeff_map L H cnj:(int^2^2->complex)->(int^2^2->complex)`;
    `mlcar_eigen complex_ring L H (sp:num->bool) qs`;
    `mlcar_eigen complex_ring L H (sp:num->bool) qs`;
    `cohcarrier_heckedata_op_alg_hom complex_ring
      (FST(cohcarrier_h1 L H (ring_module complex_ring)),
       SND(cohcarrier_h1 L H (ring_module complex_ring)))
      (cohcarrier_gens L sp)
      (cohcarrier_op_family L H (ring_module complex_ring))
      (pr:(num+int->num)->complex) (v:int^2^2->complex)`]
   MLCAR_SUMS_IMAGE) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`complex_ring`; `complex_ring`]
      MLLIFT_COEFF_MAP_GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; MLCHI_CNJ_GROUP_HOMOMORPHISM];
    REWRITE_TAC[mlcar_eigen; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u:int^2^2->complex` THEN
  REWRITE_TAC[mlcar_eigen; IN_ELIM_THM; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ue")) THEN
  CONJ_TAC THENL
   [USE_THEN "cin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `t:num+int` THEN DISCH_TAC THEN
  USE_THEN "ue" (MP_TAC o SPEC `t:num+int`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN EXISTS_TAC `cnj c` THEN
  SUBGOAL_THEN `(t:num+int) IN cohcarrier_gens L sp` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:num`; `sp:num->bool`; `qs:num->bool`]
      MLCAR_GENS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `complex_ring`; `L:num`; `H:int->bool`; `sp:num->bool`;
    `ring_module complex_ring`; `ring_module complex_ring`; `cnj`;
    `u:int^2^2->complex`; `t:num+int`] MLLIFT_COEFF_MAP_OP_FAMILY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_RING_MODULE; MLCHI_CNJ_GROUP_HOMOMORPHISM];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLLIFT_COEFF_MAP_SMUL THEN
  EXISTS_TAC `complex_ring` THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                  COMPLEX_RING_CLAUSES; CNJ_MUL]);;

(* ========================================================================= *)
(* THE PARABOLIC CLASSES AND THE THEOREM. The period class of an             *)
(* eigenfunction h of the T_m, m prime to L, with a character that is        *)
(* trivial on H, is a combination of the classes of the f(e z), f its        *)
(* newform (the library's CUSP_FORMS_CHARACTER_EIGENFUNCTION_HECKE_NEWFORMS).*)
(* A parabolic class is the sum of its chi-parts, a chi-part is a            *)
(* combination of such period classes and of conjugates of such              *)
(* (MLCHI_PARABOLIC_CHI_EIGENBASIS of FLT/ml_aut_chi.ml), and                *)
(* T_l0 - (l0 + 1) maps every class to a parabolic class.                    *)
(* ========================================================================= *)

let MLES_EIGENFORM_CLASS = prove
 (`!L (H:int->bool) (sp:num->bool) (dq:num->int) qs (chi:num->complex) h.
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        dirichlet_character L chi /\
        (!d. d IN H ==> chi(num_of_int d) = Cx(&1)) /\
        FINITE qs /\
        (!q. q IN qs
             ==> prime q /\ q divides L /\ ~(q EXP 2 divides L) /\
                 dq q IN group_carrier(unit_group(integer_mod_ring L)) /\
                 (dq q == &q) (mod &(L DIV q))) /\
        h IN cusp_forms_character (&2) L chi /\
        ~(!w. w IN upper_halfplane ==> h w = Cx(&0)) /\
        (!m. ~(m = 0) /\ coprime(m,L)
             ==> ?ev. !w. w IN upper_halfplane
                          ==> hecke_operator_level L m (&2) h w = ev * h w)
        ==> ml_period_hom (cohcarrier_gamma_h L H) h IN
            group_carrier
             (FST(cohcarrier_h1 L H (ring_module complex_ring))) /\
            mlcar_sums (FST(cohcarrier_h1 L H (ring_module complex_ring)))
             (mlcar_eigen complex_ring L H sp qs)
             (cohcarrier_heckedata_op_alg_hom complex_ring
               (FST(cohcarrier_h1 L H (ring_module complex_ring)),
                SND(cohcarrier_h1 L H (ring_module complex_ring)))
               (cohcarrier_gens L sp)
               (cohcarrier_op_family L H (ring_module complex_ring))
               (ring_product
                 (poly_ring complex_ring (cohcarrier_gens L sp)) qs
                 (\q. ring_pow
                       (poly_ring complex_ring (cohcarrier_gens L sp))
                       (ring_sub
                         (poly_ring complex_ring (cohcarrier_gens L sp))
                         (ring_pow
                           (poly_ring complex_ring (cohcarrier_gens L sp))
                           (poly_var complex_ring (INL q)) 2)
                         (ring_mul
                           (poly_ring complex_ring (cohcarrier_gens L sp))
                           (poly_const complex_ring
                             (ring_of_num complex_ring q))
                           (poly_var complex_ring (INR (dq q)))))
                       2))
               (ml_period_hom (cohcarrier_gamma_h L H) h))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps
   ["L"; "H"; "chi"; "triv"; "fin"; "qs"; "hch"; "hnz"; "heig"]) THEN
  SUBGOAL_THEN
   `ring_product (poly_ring complex_ring (cohcarrier_gens L sp)) qs
     (\q. ring_pow (poly_ring complex_ring (cohcarrier_gens L sp))
           (ring_sub (poly_ring complex_ring (cohcarrier_gens L sp))
             (ring_pow (poly_ring complex_ring (cohcarrier_gens L sp))
               (poly_var complex_ring (INL q)) 2)
             (ring_mul (poly_ring complex_ring (cohcarrier_gens L sp))
               (poly_const complex_ring (ring_of_num complex_ring q))
               (poly_var complex_ring (INR ((dq:num->int) q)))))
           2) IN
    ring_carrier(poly_ring complex_ring (cohcarrier_gens L sp))`
  (LABEL_TAC "pr") THENL [REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  ABBREV_TAC
   `pr = ring_product (poly_ring complex_ring (cohcarrier_gens L sp)) qs
     (\q. ring_pow (poly_ring complex_ring (cohcarrier_gens L sp))
           (ring_sub (poly_ring complex_ring (cohcarrier_gens L sp))
             (ring_pow (poly_ring complex_ring (cohcarrier_gens L sp))
               (poly_var complex_ring (INL q)) 2)
             (ring_mul (poly_ring complex_ring (cohcarrier_gens L sp))
               (poly_const complex_ring (ring_of_num complex_ring q))
               (poly_var complex_ring (INR ((dq:num->int) q)))))
           2)` THEN
  USE_THEN "heig" (MP_TAC o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:num->complex` (LABEL_TAC "lam")) THEN
  MP_TAC(SPECL
   [`L:num`; `&2:int`; `L:num`; `chi:num->complex`; `h:complex->complex`;
    `lam:num->complex`] CUSP_FORMS_CHARACTER_EIGENFUNCTION_HECKE_NEWFORMS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` (X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `c':num->complex`
     (mlcar_label_hyps
       ["lL"; "new"; "chc"; "fch"; "ind"; "evs"; "exp"])))) THEN
  USE_THEN "exp" (X_CHOOSE_THEN `a:num->complex` (LABEL_TAC "hexp")) THEN
  SUBGOAL_THEN
   `FINITE {e | e divides L DIV l} /\
    (!e. e IN {e | e divides L DIV l} ==> l * e divides L)`
  (CONJUNCTS_THEN2 (LABEL_TAC "fd") (LABEL_TAC "le")) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_DIVISORS THEN DISCH_TAC THEN
      MP_TAC(SPECL [`L:num`; `l:num`] DIVIDES_DIV_SELF) THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO];
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[DIVIDES_DIVIDES_DIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN {e | e divides L DIV l}
        ==> (\z. (f:complex->complex)(Cx(&e) * z)) IN
            cusp_forms (&2) (cohcarrier_gamma_h L H) /\
            ml_period_hom (cohcarrier_gamma_h L H) (\z. f(Cx(&e) * z)) IN
            group_carrier
             (FST(cohcarrier_h1 L H (ring_module complex_ring))) /\
            mlcar_sums (FST(cohcarrier_h1 L H (ring_module complex_ring)))
             (mlcar_eigen complex_ring L H sp qs)
             (cohcarrier_heckedata_op_alg_hom complex_ring
               (FST(cohcarrier_h1 L H (ring_module complex_ring)),
                SND(cohcarrier_h1 L H (ring_module complex_ring)))
               (cohcarrier_gens L sp)
               (cohcarrier_op_family L H (ring_module complex_ring))
               pr
               (ml_period_hom (cohcarrier_gamma_h L H)
                 (\z. f(Cx(&e) * z))))`
  (LABEL_TAC "cls") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "le" (MP_TAC o SPEC `e:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`L:num`; `H:int->bool`; `sp:num->bool`; `dq:num->int`; `qs:num->bool`;
      `chi:num->complex`; `l:num`; `e:num`; `f:complex->complex`;
      `c':num->complex`;
      `ml_period_hom (cohcarrier_gamma_h L H)
        (\z. (f:complex->complex)(Cx(&e) * z))`]
     MLES_DILATION_CLASS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(mlcar_label_hyps ["w1"; "w2"; "w3"]) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MLCHP_CUSP_FORMS_CHARACTER_GAMMA_H THEN
      EXISTS_TAC `chi:num->complex` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CUSP_FORMS_CHARACTER_DILATION THEN
      MAP_EVERY EXISTS_TAC [`l:num`; `c':num->complex`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`L:num`; `H:int->bool`; `sp:num->bool`; `dq:num->int`; `qs:num->bool`;
      `ml_period_hom (cohcarrier_gamma_h L H)
        (\z. (f:complex->complex)(Cx(&e) * z))`]
     MLES_GOOD_SUMS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "qs" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ml_period_hom (cohcarrier_gamma_h L H) h =
    RESTRICTION (cohcarrier_gamma_h L H)
     (\x. vsum {e | e divides L DIV l}
            (\e. (a:num->complex) e *
                 ml_period_hom (cohcarrier_gamma_h L H)
                   (\z. (f:complex->complex)(Cx(&e) * z)) x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ml_period_hom; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `cohcarrier_gamma_h L H SUBSET group_carrier modular_group`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`L:num`; `H:int->bool`] MLCHP_GAMMA_H_SUBGROUP) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT1);
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `eperiod
       (\z. vsum {e | e divides L DIV l}
              (\e. (a:num->complex) e * (f:complex->complex)(Cx(&e) * z)))
       x` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EPERIOD_UHP_EQ THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`&2:int`; `L:num`; `chi:num->complex`; `h:complex->complex`]
         CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[IN_CUSP_FORMS]];
        FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
        FIRST_ASSUM ACCEPT_TAC];
      MP_TAC(ISPECL
       [`{e | e divides L DIV l}`;
        `\e z. (f:complex->complex)(Cx(&e) * z)`; `a:num->complex`;
        `cohcarrier_gamma_h L H`; `x:int^2^2`] MLCHI_PERIOD_VSUM) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `e:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:num`; `H:int->bool`; `sp:num->bool`; `qs:num->bool`;
    `pr:(num+int->num)->complex`; `{e | e divides L DIV l}`;
    `a:num->complex`;
    `\e. ml_period_hom (cohcarrier_gamma_h L H)
          (\z. (f:complex->complex)(Cx(&e) * z))`]
   MLES_SS_VSUM) THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "cls" (MP_TAC o SPEC `e:num`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])]]);;

let MLES_H1_RESTRICTION = prove
 (`!L (H:int->bool) (v:int^2^2->complex).
        H subgroup_of unit_group(integer_mod_ring L) /\
        v IN group_carrier(FST(cohcarrier_h1 L H (ring_module complex_ring)))
        ==> RESTRICTION (cohcarrier_gamma_h L H) v = v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `L:num`; `H:int->bool`;
                 `ring_module complex_ring`] MLLIFT_IN_H1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MODULE_RING_MODULE]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `v:int^2^2->complex`) THEN
  ASM_REWRITE_TAC[IN_EXTENSIONAL] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN GEN_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let MLES_PARABOLIC_SUMS = prove
 (`!L (H:int->bool) (sp:num->bool) (dq:num->int) qs y.
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        (!chi. dirichlet_character L chi /\
               (!d. d IN H ==> chi(num_of_int d) = Cx(&1))
               ==> (?n. ODD n /\ !d. coprime(d,L) ==> chi d pow n = Cx(&1)) /\
                   (?m. m divides L /\
                        (!v. prime v /\ v divides m
                             ==> ~(v EXP 2 divides L)) /\
                        (!d. coprime(d,L) /\ (d == 1) (mod m)
                             ==> chi d = Cx(&1)))) /\
        FINITE qs /\
        (!q. q IN qs
             ==> prime q /\ q divides L /\ ~(q EXP 2 divides L) /\
                 dq q IN group_carrier(unit_group(integer_mod_ring L)) /\
                 (dq q == &q) (mod &(L DIV q))) /\
        y IN period_parabolic_homs (cohcarrier_gamma_h L H)
                                   (ring_module complex_ring)
        ==> mlcar_sums (FST(cohcarrier_h1 L H (ring_module complex_ring)))
             (mlcar_eigen complex_ring L H sp qs)
             (cohcarrier_heckedata_op_alg_hom complex_ring
               (FST(cohcarrier_h1 L H (ring_module complex_ring)),
                SND(cohcarrier_h1 L H (ring_module complex_ring)))
               (cohcarrier_gens L sp)
               (cohcarrier_op_family L H (ring_module complex_ring))
               (ring_product
                 (poly_ring complex_ring (cohcarrier_gens L sp)) qs
                 (\q. ring_pow
                       (poly_ring complex_ring (cohcarrier_gens L sp))
                       (ring_sub
                         (poly_ring complex_ring (cohcarrier_gens L sp))
                         (ring_pow
                           (poly_ring complex_ring (cohcarrier_gens L sp))
                           (poly_var complex_ring (INL q)) 2)
                         (ring_mul
                           (poly_ring complex_ring (cohcarrier_gens L sp))
                           (poly_const complex_ring
                             (ring_of_num complex_ring q))
                           (poly_var complex_ring (INR (dq q)))))
                       2))
               y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps ["L"; "H"; "odd"; "fin"; "qs"; "par"]) THEN
  MP_TAC(ISPECL [`L:num`; `sp:num->bool`; `dq:num->int`; `qs:num->bool`]
    MLES_EPROD_CNJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "qs" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MESON_TAC[MLLIFT_GENS];
    DISCH_THEN(LABEL_TAC "prc")] THEN
  SUBGOAL_THEN
   `ring_product (poly_ring complex_ring (cohcarrier_gens L sp)) qs
     (\q. ring_pow (poly_ring complex_ring (cohcarrier_gens L sp))
           (ring_sub (poly_ring complex_ring (cohcarrier_gens L sp))
             (ring_pow (poly_ring complex_ring (cohcarrier_gens L sp))
               (poly_var complex_ring (INL q)) 2)
             (ring_mul (poly_ring complex_ring (cohcarrier_gens L sp))
               (poly_const complex_ring (ring_of_num complex_ring q))
               (poly_var complex_ring (INR ((dq:num->int) q)))))
           2) IN
    ring_carrier(poly_ring complex_ring (cohcarrier_gens L sp))`
  (LABEL_TAC "pr") THENL [REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  ABBREV_TAC
   `pr = ring_product (poly_ring complex_ring (cohcarrier_gens L sp)) qs
     (\q. ring_pow (poly_ring complex_ring (cohcarrier_gens L sp))
           (ring_sub (poly_ring complex_ring (cohcarrier_gens L sp))
             (ring_pow (poly_ring complex_ring (cohcarrier_gens L sp))
               (poly_var complex_ring (INL q)) 2)
             (ring_mul (poly_ring complex_ring (cohcarrier_gens L sp))
               (poly_const complex_ring (ring_of_num complex_ring q))
               (poly_var complex_ring (INR ((dq:num->int) q)))))
           2)` THEN
  SUBGOAL_THEN
   `(y:int^2^2->complex) IN
    group_carrier(FST(cohcarrier_h1 L H (ring_module complex_ring)))`
  (LABEL_TAC "yh") THENL
   [MP_TAC(ISPECL [`L:num`; `H:int->bool`; `y:int^2^2->complex`]
      MLCHI_PARABOLIC_HOMS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "par" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:num`; `H:int->bool`; `y:int^2^2->complex`]
    MLES_CHI_PART_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
  MP_TAC(ISPECL
   [`L:num`; `H:int->bool`; `sp:num->bool`; `qs:num->bool`;
    `pr:(num+int->num)->complex`; `{c | dirichlet_character L c}`;
    `\c:num->complex. Cx(&1)`;
    `\c:num->complex.
        RESTRICTION (cohcarrier_gamma_h L H)
         (\z. vsum {d | d < L /\ coprime(d,L)}
                (\d. (inv(Cx(&(phi L))) * cnj(c d)) *
                     cohcarrier_diamond L H (&d)
                       (y:int^2^2->complex) z))`]
   MLES_SS_VSUM) THEN
  BETA_TAC THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS];
    ALL_TAC] THEN
  X_GEN_TAC `c:num->complex` THEN PURE_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:num`; `H:int->bool`; `c:num->complex`; `y:int^2^2->complex`;
    `RESTRICTION (cohcarrier_gamma_h L H)
      (\z. vsum {d | d < L /\ coprime(d,L)}
             (\d. (inv(Cx(&(phi L))) * cnj((c:num->complex) d)) *
                  cohcarrier_diamond L H (&d) (y:int^2^2->complex) z))`]
   MLES_CHI_PART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `yc = RESTRICTION (cohcarrier_gamma_h L H)
          (\z. vsum {d | d < L /\ coprime(d,L)}
                 (\d. (inv(Cx(&(phi L))) * cnj((c:num->complex) d)) *
                      cohcarrier_diamond L H (&d)
                        (y:int^2^2->complex) z))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ycp") (LABEL_TAC "ycd")) THEN
  SUBGOAL_THEN
   `(yc:int^2^2->complex) IN
    group_carrier(FST(cohcarrier_h1 L H (ring_module complex_ring)))`
  (LABEL_TAC "ych") THENL
   [MP_TAC(ISPECL [`L:num`; `H:int->bool`; `yc:int^2^2->complex`]
      MLCHI_PARABOLIC_HOMS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "ycp" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_CASES_TAC
   `(yc:int^2^2->complex) =
    group_id(FST(cohcarrier_h1 L H (ring_module complex_ring)))`
  THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`L:num`; `H:int->bool`; `sp:num->bool`; `qs:num->bool`;
      `pr:(num+int->num)->complex`] MLES_SS_BASIC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:num`; `H:int->bool`; `c:num->complex`; `yc:int^2^2->complex`]
   MLCHI_CHARACTER_TRIVIAL_ON_H) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "ctriv")] THEN
  USE_THEN "odd" (MP_TAC o SPEC `c:num->complex`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "od") (LABEL_TAC "ram"))] THEN
  MP_TAC(ISPECL
   [`L:num`; `H:int->bool`; `c:num->complex`; `yc:int^2^2->complex`]
   MLCHI_PARABOLIC_CHI_EIGENBASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:(complex->complex)->bool`
   (X_CHOOSE_THEN `b2:(complex->complex)->bool`
   (X_CHOOSE_THEN `a1:(complex->complex)->complex`
   (X_CHOOSE_THEN `a2:(complex->complex)->complex`
     (mlcar_label_hyps ["fb1"; "fb2"; "e1"; "e2"; "rel"]))))) THEN
  SUBGOAL_THEN
   `!h. h IN b1
        ==> ml_period_hom (cohcarrier_gamma_h L H) h IN
            group_carrier
             (FST(cohcarrier_h1 L H (ring_module complex_ring))) /\
            mlcar_sums (FST(cohcarrier_h1 L H (ring_module complex_ring)))
             (mlcar_eigen complex_ring L H sp qs)
             (cohcarrier_heckedata_op_alg_hom complex_ring
               (FST(cohcarrier_h1 L H (ring_module complex_ring)),
                SND(cohcarrier_h1 L H (ring_module complex_ring)))
               (cohcarrier_gens L sp)
               (cohcarrier_op_family L H (ring_module complex_ring))
               pr (ml_period_hom (cohcarrier_gamma_h L H) h))`
  (LABEL_TAC "c1") THENL
   [X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
    USE_THEN "e1" (MP_TAC o SPEC `h:complex->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`L:num`; `H:int->bool`; `sp:num->bool`; `dq:num->int`; `qs:num->bool`;
      `c:num->complex`; `h:complex->complex`] MLES_EIGENFORM_CLASS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN b2
        ==> ml_period_hom (cohcarrier_gamma_h L H) h IN
            group_carrier
             (FST(cohcarrier_h1 L H (ring_module complex_ring))) /\
            mlcar_sums (FST(cohcarrier_h1 L H (ring_module complex_ring)))
             (mlcar_eigen complex_ring L H sp qs)
             (cohcarrier_heckedata_op_alg_hom complex_ring
               (FST(cohcarrier_h1 L H (ring_module complex_ring)),
                SND(cohcarrier_h1 L H (ring_module complex_ring)))
               (cohcarrier_gens L sp)
               (cohcarrier_op_family L H (ring_module complex_ring))
               pr (ml_period_hom (cohcarrier_gamma_h L H) h))`
  (LABEL_TAC "c2") THENL
   [X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
    USE_THEN "e2" (MP_TAC o SPEC `h:complex->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`L:num`; `H:int->bool`; `sp:num->bool`; `dq:num->int`; `qs:num->bool`;
      `\n. cnj((c:num->complex) n)`; `h:complex->complex`]
     MLES_EIGENFORM_CLASS) THEN
    ASM_SIMP_TAC[DIRICHLET_CHARACTER_CNJ; CNJ_CX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:num`; `H:int->bool`; `sp:num->bool`; `qs:num->bool`;
    `pr:(num+int->num)->complex`; `b1:(complex->complex)->bool`;
    `a1:(complex->complex)->complex`;
    `\h:complex->complex. ml_period_hom (cohcarrier_gamma_h L H) h`]
   MLES_SS_VSUM) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u1h") (LABEL_TAC "u1s"))] THEN
  MP_TAC(ISPECL
   [`L:num`; `H:int->bool`; `sp:num->bool`; `qs:num->bool`;
    `pr:(num+int->num)->complex`; `b2:(complex->complex)->bool`;
    `a2:(complex->complex)->complex`;
    `\h:complex->complex. ml_period_hom (cohcarrier_gamma_h L H) h`]
   MLES_SS_VSUM) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u2h") (LABEL_TAC "u2s"))] THEN
  MP_TAC(ISPECL
   [`L:num`; `H:int->bool`; `sp:num->bool`; `qs:num->bool`;
    `pr:(num+int->num)->complex`;
    `RESTRICTION (cohcarrier_gamma_h L H)
      (\z. vsum b2
             (\h. (a2:(complex->complex)->complex) h *
                  ml_period_hom (cohcarrier_gamma_h L H) h z))`]
   MLES_SS_CNJ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "v2h") (LABEL_TAC "v2s"))] THEN
  SUBGOAL_THEN
   `(yc:int^2^2->complex) =
    group_mul (FST(cohcarrier_h1 L H (ring_module complex_ring)))
     (RESTRICTION (cohcarrier_gamma_h L H)
       (\z. vsum b1
              (\h. (a1:(complex->complex)->complex) h *
                   ml_period_hom (cohcarrier_gamma_h L H) h z)))
     (cohcarrier_coeff_map L H cnj
       (RESTRICTION (cohcarrier_gamma_h L H)
         (\z. vsum b2
                (\h. (a2:(complex->complex)->complex) h *
                     ml_period_hom (cohcarrier_gamma_h L H) h z))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`L:num`; `H:int->bool`; `yc:int^2^2->complex`]
      MLES_H1_RESTRICTION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th])] THEN
    REWRITE_TAC[MLES_H1_OPS; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `z:int^2^2` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[cohcarrier_coeff_map; ml_period_hom; RESTRICTION; o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:num`; `H:int->bool`; `sp:num->bool`; `qs:num->bool`;
    `pr:(num+int->num)->complex`] MLES_SS_BASIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The eigen-span over the complex numbers at a Taylor-Wiles level.          *)
(* ------------------------------------------------------------------------- *)

let MLCAR_EIGENSPAN_COMPLEX = prove
 (`!p L (vs:num->bool) (sp:num->bool) l0 (dq:num->int) qs.
     prime p /\ ~(p = 2) /\ ~(L = 0) /\
     (!v. v IN vs ==> prime v /\ v divides L /\ ~(v EXP 2 divides L)) /\
     prime l0 /\ ~(l0 IN sp) /\ (l0 == 1) (mod L) /\
     FINITE qs /\
     (!q. q IN qs
          ==> prime q /\ q divides L /\ ~(q EXP 2 divides L) /\
              dq q IN group_carrier(unit_group(integer_mod_ring L)) /\
              (dq q == &q) (mod &(L DIV q)))
     ==> mlcar_eigenspan complex_ring L (cohcarrier_tw_units p L vs) sp l0
           dq qs`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlcar_label_hyps
   ["p"; "p2"; "L"; "vs"; "l0"; "l0sp"; "l0c"; "fin"; "qs"]) THEN
  SUBGOAL_THEN
   `cohcarrier_tw_units p L vs subgroup_of unit_group(integer_mod_ring L)`
  (LABEL_TAC "H") THENL
   [MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN GEN_TAC THEN
    DISCH_TAC THEN USE_THEN "vs" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!chi. dirichlet_character L chi /\
          (!d. d IN cohcarrier_tw_units p L vs
               ==> chi(num_of_int d) = Cx(&1))
          ==> (?n. ODD n /\ !d. coprime(d,L) ==> chi d pow n = Cx(&1)) /\
              (?m. m divides L /\
                   (!v. prime v /\ v divides m ==> ~(v EXP 2 divides L)) /\
                   (!d. coprime(d,L) /\ (d == 1) (mod m)
                        ==> chi d = Cx(&1)))`
  (LABEL_TAC "odd") THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC MLES_TW_UNITS_CHARACTER THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `vs:num->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((l0:num) divides L)` (LABEL_TAC "l0L") THENL
   [DISCH_TAC THEN SUBGOAL_THEN `(l0:num) divides 1` MP_TAC THENL
     [USE_THEN "l0c" MP_TAC THEN UNDISCH_TAC `(l0:num) divides L` THEN
      CONV_TAC NUMBER_RULE;
      REWRITE_TAC[DIVIDES_ONE] THEN DISCH_THEN SUBST_ALL_TAC THEN
      USE_THEN "l0" MP_TAC THEN REWRITE_TAC[PRIME_1]];
    ALL_TAC] THEN
  ABBREV_TAC `H = cohcarrier_tw_units p L vs` THEN
  PURE_REWRITE_TAC[mlcar_eigenspan; mlcar_epoly] THEN
  X_GEN_TAC `x:int^2^2->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`L:num`; `H:int->bool`; `sp:num->bool`]
    MLES_H1_HECKE_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(mlcar_label_hyps ["m0"; "m1"; "hv"; "hc"]) THEN
  SUBGOAL_THEN `INL l0 IN cohcarrier_gens L sp` (LABEL_TAC "gl0") THENL
   [MP_TAC(ISPECL [`L:num`; `sp:num->bool`] MLLIFT_GENS) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_var complex_ring (INL l0) IN
    ring_carrier(poly_ring complex_ring (cohcarrier_gens L sp)) /\
    poly_const complex_ring (ring_of_num complex_ring (l0 + 1)) IN
    ring_carrier(poly_ring complex_ring (cohcarrier_gens L sp))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[POLY_VAR; POLY_CONST; RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (poly_ring complex_ring (cohcarrier_gens L sp))
      (poly_var complex_ring (INL l0))
      (poly_const complex_ring (ring_of_num complex_ring (l0 + 1))) IN
    ring_carrier(poly_ring complex_ring (cohcarrier_gens L sp))`
  (LABEL_TAC "dc") THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product (poly_ring complex_ring (cohcarrier_gens L sp)) qs
     (\q. ring_pow (poly_ring complex_ring (cohcarrier_gens L sp))
           (ring_sub (poly_ring complex_ring (cohcarrier_gens L sp))
             (ring_pow (poly_ring complex_ring (cohcarrier_gens L sp))
               (poly_var complex_ring (INL q)) 2)
             (ring_mul (poly_ring complex_ring (cohcarrier_gens L sp))
               (poly_const complex_ring (ring_of_num complex_ring q))
               (poly_var complex_ring (INR ((dq:num->int) q)))))
           2) IN
    ring_carrier(poly_ring complex_ring (cohcarrier_gens L sp))`
  (LABEL_TAC "pr") THENL [REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  ABBREV_TAC
   `pr = ring_product (poly_ring complex_ring (cohcarrier_gens L sp)) qs
     (\q. ring_pow (poly_ring complex_ring (cohcarrier_gens L sp))
           (ring_sub (poly_ring complex_ring (cohcarrier_gens L sp))
             (ring_pow (poly_ring complex_ring (cohcarrier_gens L sp))
               (poly_var complex_ring (INL q)) 2)
             (ring_mul (poly_ring complex_ring (cohcarrier_gens L sp))
               (poly_const complex_ring (ring_of_num complex_ring q))
               (poly_var complex_ring (INR ((dq:num->int) q)))))
           2)` THEN
  USE_THEN "m1" (MP_TAC o SPECL
   [`ring_sub (poly_ring complex_ring (cohcarrier_gens L sp))
      (poly_var complex_ring (INL l0))
      (poly_const complex_ring (ring_of_num complex_ring (l0 + 1)))`;
    `pr:(num+int->num)->complex`; `x:int^2^2->complex`] o
   MATCH_MP MLES_SMUL_SWAP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "m1" (MP_TAC o SPECL
   [`poly_var complex_ring (INL l0:num+int)`;
    `poly_const complex_ring (ring_of_num complex_ring (l0 + 1)):
     (num+int->num)->complex`;
    `x:int^2^2->complex`] o MATCH_MP MODULE_SUB_SMUL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "hv" (MP_TAC o SPECL [`INL l0:num+int`; `x:int^2^2->complex`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "hc" (MP_TAC o SPECL
   [`ring_of_num complex_ring (l0 + 1)`; `x:int^2^2->complex`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  EXPAND_TAC "pr" THEN MATCH_MP_TAC MLES_PARABOLIC_SUMS THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[COHCARRIER_OP_FAMILY; ring_module] THEN
    MATCH_MP_TAC COHCARRIER_HECKE_T_SUB_SMUL_MEM_PARABOLIC_HOMS_GAMMA_H THEN
    ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE]]);;

the_interface := ml_aut_eigenspan_saved_interface;;
type_invention_error := ml_aut_eigenspan_saved_tie;;
