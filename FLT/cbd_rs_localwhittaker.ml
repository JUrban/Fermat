(* ========================================================================= *)
(* The local Whittaker function of GL2 at an unramified place, and the       *)
(* cut-off of a coset of units by additive characters (Langlands-Tunnell).   *)
(*                                                                           *)
(* Setting (as in FLT/localgl2.ml): r a discrete valuation ring, h : r       *)
(* -> k a field of fractions, p an irreducible element of r, c a finite      *)
(* system of representatives of r modulo p, psi a function on k with psi(x + *)
(* y) = psi x * psi y; w a function on the 2 x 2 matrices over k.            *)
(* Write DG(t) = [t 0; 0 1] and NU(x) = [1 x; 0 1], q = CARD c.              *)
(*                                                                           *)
(*   LOCAL_WHITTAKER_UNIPOTENT_RIGHT  k a field, w(NU(x) m) = psi x * w m    *)
(*        for m in GL2(k): then w(DG(a) NU(x)) = psi(a x) * w(DG(a)).        *)
(*   LOCAL_WHITTAKER_UNRAMIFIED  (Shintani; Casselman and Shalika for GL2)   *)
(*        psi trivial on h(r) and not on h(r) / h p; w with the law under    *)
(*        NU on the left, right invariant under GL2(r), with the Hecke       *)
(*        relation w(m [1 0; 0 p]) + sum over y in c of w(m [p y; 0 1]) =    *)
(*        a * w m and with w([p 0; 0 p] m) = b / q * w m; hs 0 = 1, hs 1 =   *)
(*        a, hs(n + 2) = a * hs(n + 1) - b * hs n. Then for units y of r     *)
(*        w(DG(h(p^n y))) = hs n / q^n * w(1), and w(DG(h y / h(p^n))) = 0   *)
(*        for n <> 0.                                                        *)
(*   LOCAL_CHARACTER_COSET_CUTOFF  psi(c0 h(r)) = 1 and psi not 1 on         *)
(*        c0 h(r) / h p; a0, d0 nonzero in k. Then there is n0 such that for *)
(*        every n >= n0 the indicator of the set of the y in r with d0 h(y)  *)
(*        in a0 (1 + h(p^n r)) is a finite combination of the functions      *)
(*        y |-> psi(d0 h(y) x), x in k.                                      *)
(*                                                                           *)
(* Route. (1) The first statement is RING_MAT2_DIAG_UNIPOTENT_COMMUTE of     *)
(* Library/matrix_groups.ml. (2) The second: w(DG(t h(u))) = w(DG(t)) for    *)
(* units u of r (right invariance under DG(u)); w(DG(t)) = 0 if psi(t h(x))  *)
(* is not 1 for some x in r (right invariance under NU(x) and the first      *)
(* statement); the Hecke relation at m = DG(t), t = h(p^n), reads            *)
(* b / q * w(DG(t / h p)) + q * w(DG(t h p)) = a * w(DG(t)), since           *)
(* DG(t) [1 0; 0 p] = [p 0; 0 p] DG(t / h p) and DG(t) [p y; 0 1] =          *)
(* NU(t h y) DG(t h p); induction on n. No completeness and no property of   *)
(* a discrete valuation ring beyond an integral domain is used here. (3) The *)
(* third: if a0 is not in d0 h(r), the coset does not meet d0 h(r) for n >=  *)
(* 1 (1 + p^n z is a unit of r: LOCAL_RING_UNIT_ADD_NONUNIT), and the empty  *)
(* sum does it (n0 = 1); if a0 = d0 h(a1), the condition on y is that a1 p^n *)
(* divides y - a1, for every n (n0 = 0), and the indicator of the multiples  *)
(* of a nonzero m in r is the one for a power of p (DVR_IRREDUCIBLE_UNIT_POW *)
(* of ANT/dedekind_struct.ml), moved by a1. The indicator for p^N is         *)
(* built by induction on N: the indicator for p^(N+1) is the one for p^N     *)
(* times 1 / q times the sum over s in c of psi(d0 h(y) g), g = c0 h(s) /    *)
(* (d0 h(p^(N+1))), because for y = p^N y' this sum is the sum over c of the *)
(* character s |-> psi(c0 h(y' s) / h p) of r / p, which is trivial iff p    *)
(* divides y' (RING_RESIDUE_SYSTEM_CHARACTER_SUM); products of character     *)
(* sums are character sums (VSUM_COMPLEX_COLLECT_PRODUCT).                   *)
(*                                                                           *)
(* The first section has the general lemmas. No new definitions. The file    *)
(* pins the numeral priorities after its needs line and restores the         *)
(* interface at its end; type_invention_error is switched off before the     *)
(* needs line, is on for the text below, and is put back at the end.         *)
(* ========================================================================= *)

let cbd_rs_localwhittaker_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/localgl2.ml";;
type_invention_error := true;;

let cbd_rs_localwhittaker_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* Sums of characters.                                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A finite sum of the cf i * e(f i) is a sum over the image of f with       *)
(* collected coefficients, uniformly in the function e; so is the product of *)
(* two such sums when e turns the operation add into a product.              *)
(* ------------------------------------------------------------------------- *)

let VSUM_COMPLEX_COLLECT_IMAGE = prove
 (`!(f:K->B) (s:K->bool) (cf:K->complex).
        FINITE s
        ==> ?t cf'. FINITE t /\ t SUBSET IMAGE f s /\
                    !e:B->complex.
                        vsum t (\x. cf' x * e x) =
                        vsum s (\i. cf i * e(f i))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE (f:K->B) s` THEN
  EXISTS_TAC `\x:B. vsum {i | i IN s /\ (f:K->B) i = x} (cf:K->complex)` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; SUBSET_REFL] THEN X_GEN_TAC `e:B->complex` THEN
  MP_TAC(ISPECL
   [`f:K->B`; `\i:K. (cf:K->complex) i * (e:B->complex)(f i)`; `s:K->bool`]
   VSUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_RESTRICT] THEN
  MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_ELIM_THM]);;

let VSUM_COMPLEX_COLLECT_PRODUCT = prove
 (`!(add:B->B->B) (gm:A->B) (t:B->bool) (c:A->bool) (cf:B->complex)
    (q:complex).
        FINITE t /\ FINITE c
        ==> ?t' cf'. FINITE t' /\
                     t' SUBSET {add x (gm s) | x IN t /\ s IN c} /\
                     !e:B->complex.
                        (!x s. x IN t /\ s IN c
                               ==> e(add x (gm s)) = e x * e(gm s))
                        ==> vsum t' (\x. cf' x * e x) =
                            vsum t (\x. cf x * e x) *
                            (q * vsum c (\s. e(gm s)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z:B#A. (add:B->B->B) (FST z) ((gm:A->B) (SND z))`;
    `(t:B->bool) CROSS (c:A->bool)`;
    `\z:B#A. (cf:B->complex) (FST z) * (q:complex)`]
   VSUM_COMPLEX_COLLECT_IMAGE) THEN
  ASM_SIMP_TAC[FINITE_CROSS] THEN
  DISCH_THEN(X_CHOOSE_THEN `t':B->bool` (X_CHOOSE_THEN `cf':B->complex`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`t':B->bool`; `cf':B->complex`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `IMAGE (\z:B#A. (add:B->B->B) (FST z) ((gm:A->B) (SND z)))
            (t CROSS c)` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
                IN_ELIM_THM; FST; SND] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `e:B->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[VSUM_CROSS] THEN REWRITE_TAC[FST; SND] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `s:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* A function chi on a ring r that turns sums into products, is 1 on the     *)
(* multiples of p and is not 1 everywhere has sum 0 over a finite system c   *)
(* of representatives of r modulo p.                                         *)
(* ------------------------------------------------------------------------- *)

let RING_RESIDUE_SYSTEM_CHARACTER_SUM = prove
 (`!(r:A ring) (p:A) (c:A->bool) (chi:A->complex).
        FINITE c /\ c SUBSET ring_carrier r /\
        (!x. x IN ring_carrier r
             ==> ?!y. y IN c /\ ring_divides r p (ring_sub r x y)) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> chi(ring_add r x y) = chi x * chi y) /\
        (!x. x IN ring_carrier r ==> chi(ring_mul r p x) = Cx(&1)) /\
        (?x. x IN ring_carrier r /\ ~(chi x = Cx(&1)))
        ==> vsum c chi = Cx(&0)`,
  INTRO_TAC "!r p c chi; fin csub res add triv (@x1. x1c x1chi)" THEN
  SUBGOAL_THEN `!s:A. s IN c ==> s IN ring_carrier r` (LABEL_TAC "cc") THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?rho:A->A. !x. x IN ring_carrier r
                   ==> rho x IN c /\
                       ring_divides r p (ring_sub r x (rho x))`
  (X_CHOOSE_THEN `rho:A->A` (LABEL_TAC "rho")) THENL
   [EXISTS_TAC
     `\x:A. @y. y IN c /\ ring_divides r p (ring_sub r x y)` THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC SELECT_CONV THEN
    USE_THEN "res" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r` ASSUME_TAC THENL
   [USE_THEN "rho" (MP_TAC o SPEC `x1:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[ring_divides] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier r ==> (chi:A->complex)(rho x) = chi x`
  (LABEL_TAC "chirho") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "rho" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN `(rho:A->A) x IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `x:A = ring_add r (rho x) (ring_mul r p z)`
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th])
    THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN RING_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s s':A. s IN c /\ s' IN c /\
             (rho:A->A)(ring_add r s x1) = rho(ring_add r s' x1)
             ==> s = s'`
  (LABEL_TAC "inj") THENL
   [MAP_EVERY X_GEN_TAC [`s:A`; `s':A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    SUBGOAL_THEN `(s:A) IN ring_carrier r /\ (s':A) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "rho" (MP_TAC o SPEC `ring_add r (s':A) x1`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
    USE_THEN "rho" (MP_TAC o SPEC `ring_add r (s:A) x1`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
    STRIP_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(rho:A->A)(ring_add r s' x1) IN ring_carrier r`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "res" (MP_TAC o SPEC `s:A`) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_DIVIDES_0] THEN
    SUBGOAL_THEN
     `ring_sub r (s:A) s' =
      ring_sub r (ring_sub r (ring_add r s x1) (rho(ring_add r s' x1)))
                 (ring_sub r (ring_add r s' x1)
                             ((rho:A->A)(ring_add r s' x1)))`
    SUBST1_TAC THENL
     [RING_TAC; MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`chi:A->complex`; `\s:A. (rho:A->A)(ring_add r s x1)`; `c:A->bool`]
   VSUM_INJECTION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `s:A` THEN DISCH_TAC THEN
      USE_THEN "rho" (MP_TAC o SPEC `ring_add r (s:A) x1`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD]; SIMP_TAC[]];
      USE_THEN "inj" MATCH_ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum c ((chi:A->complex) o (\s:A. (rho:A->A)(ring_add r s x1))) =
    vsum c chi * chi x1`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `s:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    ASM_SIMP_TAC[RING_ADD];
    USE_THEN "x1chi" MP_TAC THEN CONV_TAC COMPLEX_RING]);;

(* ========================================================================= *)
(* The local statements.                                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Identities in a field (FIELD_TAC wants the field f on the type A).        *)
(* ------------------------------------------------------------------------- *)

let CBDRSL_FIELD_MUL_DIV = prove
 (`!f x y:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        ~(y = ring_0 f)
        ==> ring_mul f y (ring_div f x y) = x`,
  FIELD_TAC);;

let CBDRSL_FIELD_DIV_LMUL = prove
 (`!f y z:A.
        field f /\ y IN ring_carrier f /\ z IN ring_carrier f /\
        ~(y = ring_0 f)
        ==> ring_div f (ring_mul f y z) y = z`,
  FIELD_TAC);;

let CBDRSL_FIELD_DIV_MID = prove
 (`!f y p z:A.
        field f /\ y IN ring_carrier f /\ p IN ring_carrier f /\
        z IN ring_carrier f /\ ~(p = ring_0 f)
        ==> ring_div f (ring_mul f y (ring_mul f p z)) p = ring_mul f y z`,
  FIELD_TAC);;

let CBDRSL_FIELD_DIV_ADD = prove
 (`!f c u v p:A.
        field f /\ c IN ring_carrier f /\ u IN ring_carrier f /\
        v IN ring_carrier f /\ p IN ring_carrier f /\ ~(p = ring_0 f)
        ==> ring_mul f c (ring_div f (ring_add f u v) p) =
            ring_add f (ring_mul f c (ring_div f u p))
                       (ring_mul f c (ring_div f v p))`,
  FIELD_TAC);;

let CBDRSL_FIELD_UNIT_CANCEL = prove
 (`!f x y z:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        z IN ring_carrier f /\ ring_mul f y z = ring_1 f
        ==> ring_mul f y (ring_mul f x z) = x`,
  FIELD_TAC);;

let CBDRSL_FIELD_UNIT_QUOTIENT = prove
 (`!f x y z p q:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        z IN ring_carrier f /\ p IN ring_carrier f /\ q IN ring_carrier f /\
        ring_mul f y z = ring_1 f /\ ~(p = ring_0 f) /\ ~(q = ring_0 f)
        ==> ring_mul f (ring_div f y (ring_mul f p q))
                       (ring_mul f x (ring_mul f z q)) =
            ring_div f x p`,
  FIELD_TAC);;

let CBDRSL_FIELD_CUTOFF_STEP = prove
 (`!f c d p q s y:A.
        field f /\ c IN ring_carrier f /\ d IN ring_carrier f /\
        p IN ring_carrier f /\ q IN ring_carrier f /\ s IN ring_carrier f /\
        y IN ring_carrier f /\
        ~(d = ring_0 f) /\ ~(p = ring_0 f) /\ ~(q = ring_0 f)
        ==> ring_mul f (ring_mul f d (ring_mul f q y))
                       (ring_div f (ring_mul f c s)
                                   (ring_mul f d (ring_mul f p q))) =
            ring_mul f c (ring_div f (ring_mul f y s) p)`,
  FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* The standing facts on r, k, h and p.                                      *)
(* ------------------------------------------------------------------------- *)

let CBDRSL_HOM = prove
 (`!(r:A ring) (k:B ring) (h:A->B).
        ring_homomorphism(r,k) h
        ==> h(ring_0 r) = ring_0 k /\ h(ring_1 r) = ring_1 k /\
            (!x. x IN ring_carrier r ==> h x IN ring_carrier k) /\
            (!x y. x IN ring_carrier r /\ y IN ring_carrier r
                   ==> h(ring_mul r x y) = ring_mul k (h x) (h y)) /\
            (!x y. x IN ring_carrier r /\ y IN ring_carrier r
                   ==> h(ring_add r x y) = ring_add k (h x) (h y)) /\
            (!x y. x IN ring_carrier r /\ y IN ring_carrier r
                   ==> h(ring_sub r x y) = ring_sub k (h x) (h y))`,
  SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1;
            RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_MUL;
            RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB]);;

let CBDRSL_SETUP = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A).
        field_of_fractions (r,k) h /\ p IN ring_carrier r /\
        ~(p = ring_0 r)
        ==> integral_domain r /\ field k /\ ring_homomorphism(r,k) h /\
            (!x. x IN ring_carrier r
                 ==> (h x = ring_0 k <=> x = ring_0 r)) /\
            (!x y. x IN ring_carrier r /\ y IN ring_carrier r
                   ==> (h x = h y <=> x = y)) /\
            h p IN ring_carrier k /\ ~(h p = ring_0 k) /\
            (!n. ring_pow r p n IN ring_carrier r /\
                 ~(ring_pow r p n = ring_0 r)) /\
            (!n. h(ring_pow r p n) IN ring_carrier k /\
                 ~(h(ring_pow r p n) = ring_0 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier r
          ==> ((h:A->B) x = ring_0 k <=> x = ring_0 r)`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_pow r (p:A) n IN ring_carrier r /\
        ~(ring_pow r p n = ring_0 r)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  ASM_SMT_TAC[RING_MONOMORPHISM_INJECTIVE_EQ;
                RING_HOMOMORPHISM_IN_CARRIER]);;

let CBDRSL_UNIT_IMAGE = prove
 (`!(r:A ring) (k:B ring) (h:A->B) y.
        integral_domain r /\ ring_homomorphism(r,k) h /\ ring_unit r y
        ==> y IN ring_carrier r /\ ~(y = ring_0 r) /\
            ?z. z IN ring_carrier r /\
                ring_mul k (h y) (h z) = ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDRSL_HOM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_0; INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [ring_unit]) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o AP_TERM `h:A->B`))) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN EXISTS_TAC `z:A` THEN
  ASM_REWRITE_TAC[]);;

let CBDRSL_RESIDUE_SYSTEM_NONEMPTY = prove
 (`!(r:A ring) (p:A) (c:A->bool).
        FINITE c /\
        (!x. x IN ring_carrier r
             ==> ?!y. y IN c /\ ring_divides r p (ring_sub r x y))
        ==> ~(Cx(&(CARD c)) = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_SIMP_TAC[CARD_EQ_0] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_0 r:A`) THEN
  REWRITE_TAC[RING_0; EXISTS_UNIQUE_THM] THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The law of a Whittaker function under the unipotent matrices on the       *)
(* right of a diagonal matrix.                                               *)
(* ------------------------------------------------------------------------- *)

let LOCAL_WHITTAKER_UNIPOTENT_RIGHT = prove
 (`!(k:B ring) (psi:B->complex) (w:B^2^2->complex) a x.
        field k /\
        (!x m. x IN ring_carrier k /\
               m IN group_carrier(general_linear_group k)
               ==> w(ring_matrix_mul k
                       (ring_mat2 (ring_1 k) x (ring_0 k) (ring_1 k):B^2^2)
                       m) =
                   psi x * w m) /\
        a IN ring_carrier k /\ ~(a = ring_0 k) /\ x IN ring_carrier k
        ==> w(ring_matrix_mul k
               (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k):B^2^2)
               (ring_mat2 (ring_1 k) x (ring_0 k) (ring_1 k):B^2^2)) =
            psi(ring_mul k a x) *
            w(ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k):B^2^2)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MAT2_DIAG_UNIPOTENT_COMMUTE] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0; RING_1;
               RING_UNIT_1; FIELD_UNIT; FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* Right invariance under the integral points: units, and vanishing.         *)
(* ------------------------------------------------------------------------- *)

let CBDRSL_WHITTAKER_UNIT = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (w:B^2^2->complex) t u.
        field k /\ ring_homomorphism(r,k) h /\
        (!m y. m IN group_carrier(general_linear_group k) /\
               y IN group_carrier(general_linear_group r)
               ==> w(ring_matrix_mul k m (ring_matrix_map h y)) = w m) /\
        t IN ring_carrier k /\ ~(t = ring_0 k) /\ ring_unit r u
        ==> w(ring_mat2 (ring_mul k t (h u)) (ring_0 k) (ring_0 k)
                        (ring_1 k):B^2^2) =
            w(ring_mat2 t (ring_0 k) (ring_0 k) (ring_1 k):B^2^2)`,
  INTRO_TAC "!r k h w t u; fk hom kinv tc t0 un" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDRSL_HOM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  REMOVE_THEN "kinv" (MP_TAC o SPECL
   [`ring_mat2 (t:B) (ring_0 k) (ring_0 k) (ring_1 k):B^2^2`;
    `ring_mat2 (u:A) (ring_0 r) (ring_0 r) (ring_1 r):A^2^2`]) THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0; RING_1;
               RING_UNIT_1; FIELD_UNIT; FIELD_NONTRIVIAL;
               RING_MATRIX_MAP_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_DIAGONAL; RING_0; RING_1;
               RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL_LID;
               RING_MUL_RID] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let CBDRSL_WHITTAKER_VANISH = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (psi:B->complex) (w:B^2^2->complex)
    t c.
        field k /\ ring_homomorphism(r,k) h /\
        (!x m. x IN ring_carrier k /\
               m IN group_carrier(general_linear_group k)
               ==> w(ring_matrix_mul k
                       (ring_mat2 (ring_1 k) x (ring_0 k) (ring_1 k):B^2^2)
                       m) =
                   psi x * w m) /\
        (!m y. m IN group_carrier(general_linear_group k) /\
               y IN group_carrier(general_linear_group r)
               ==> w(ring_matrix_mul k m (ring_matrix_map h y)) = w m) /\
        t IN ring_carrier k /\ ~(t = ring_0 k) /\ c IN ring_carrier r /\
        ~(psi(ring_mul k t (h c)) = Cx(&1))
        ==> w(ring_mat2 t (ring_0 k) (ring_0 k) (ring_1 k):B^2^2) = Cx(&0)`,
  INTRO_TAC "!r k h psi w t c; fk hom wlaw kinv tc t0 cc cpsi" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDRSL_HOM) THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `psi:B->complex`; `w:B^2^2->complex`; `t:B`;
    `(h:A->B) c`] LOCAL_WHITTAKER_UNIPOTENT_RIGHT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "kinv" (MP_TAC o SPECL
   [`ring_mat2 (t:B) (ring_0 k) (ring_0 k) (ring_1 k):B^2^2`;
    `ring_mat2 (ring_1 r) (c:A) (ring_0 r) (ring_1 r):A^2^2`]) THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0; RING_1;
               RING_UNIT_1; FIELD_UNIT; FIELD_NONTRIVIAL;
               RING_MATRIX_MAP_MAT2] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "cpsi" MP_TAC THEN CONV_TAC COMPLEX_RING);;

let CBDRSL_WHITTAKER_UNITS = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (w:B^2^2->complex).
        field_of_fractions (r,k) h /\ p IN ring_carrier r /\
        ~(p = ring_0 r) /\
        (!m y. m IN group_carrier(general_linear_group k) /\
               y IN group_carrier(general_linear_group r)
               ==> w(ring_matrix_mul k m (ring_matrix_map h y)) = w m)
        ==> !n y. ring_unit r y
                  ==> w(ring_mat2 (h(ring_mul r (ring_pow r p n) y))
                                  (ring_0 k) (ring_0 k) (ring_1 k):B^2^2) =
                      w(ring_mat2 (h(ring_pow r p n))
                                  (ring_0 k) (ring_0 k) (ring_1 k):B^2^2)`,
  INTRO_TAC "!r k h p w; frac pc p0 kinv" THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`] CBDRSL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDRSL_HOM) THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `y:A`] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `(h:A->B)(ring_mul r (ring_pow r p n) y) =
    ring_mul k (h(ring_pow r p n)) (h y)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CBDRSL_WHITTAKER_UNIT THEN EXISTS_TAC `r:A ring` THEN
  ASM_REWRITE_TAC[]);;

let CBDRSL_WHITTAKER_NEGATIVE = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (psi:B->complex)
    (w:B^2^2->complex).
        field_of_fractions (r,k) h /\ p IN ring_carrier r /\
        ~(p = ring_0 r) /\
        (?x. x IN ring_carrier r /\
             ~(psi(ring_div k (h x) (h p)) = Cx(&1))) /\
        (!x m. x IN ring_carrier k /\
               m IN group_carrier(general_linear_group k)
               ==> w(ring_matrix_mul k
                       (ring_mat2 (ring_1 k) x (ring_0 k) (ring_1 k):B^2^2)
                       m) =
                   psi x * w m) /\
        (!m y. m IN group_carrier(general_linear_group k) /\
               y IN group_carrier(general_linear_group r)
               ==> w(ring_matrix_mul k m (ring_matrix_map h y)) = w m)
        ==> !n y. ring_unit r y /\ ~(n = 0)
                  ==> w(ring_mat2 (ring_div k (h y) (h(ring_pow r p n)))
                                  (ring_0 k) (ring_0 k) (ring_1 k):B^2^2) =
                      Cx(&0)`,
  INTRO_TAC "!r k h p psi w; frac pc p0 (@x. xc xpsi) wlaw kinv" THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`] CBDRSL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDRSL_HOM) THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `y:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `y:A`]
    CBDRSL_UNIT_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o MATCH_MP
   (MESON[num_CASES] `~(n = 0) ==> ?m. n = SUC m`)) THEN
  MATCH_MP_TAC CBDRSL_WHITTAKER_VANISH THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `h:A->B`; `psi:B->complex`;
    `ring_mul r (x:A) (ring_mul r z (ring_pow r p m))`] THEN
  ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0; RING_MUL] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_div k ((h:A->B) y) (h(ring_pow r p (SUC m))))
               (ring_mul k (h x) (ring_mul k (h z) (h(ring_pow r p m)))) =
    ring_div k (h x) (h p)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[ring_pow] THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC CBDRSL_FIELD_UNIT_QUOTIENT THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke relation at a diagonal matrix.                                  *)
(* ------------------------------------------------------------------------- *)

let CBDRSL_WHITTAKER_HECKE_STEP = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (c:A->bool) (psi:B->complex)
    (w:B^2^2->complex) a b t.
        field k /\ ring_homomorphism(r,k) h /\ p IN ring_carrier r /\
        ~(h p = ring_0 k) /\ FINITE c /\ c SUBSET ring_carrier r /\
        (!x m. x IN ring_carrier k /\
               m IN group_carrier(general_linear_group k)
               ==> w(ring_matrix_mul k
                       (ring_mat2 (ring_1 k) x (ring_0 k) (ring_1 k):B^2^2)
                       m) =
                   psi x * w m) /\
        (!m. m IN group_carrier(general_linear_group k)
             ==> w(ring_matrix_mul k m
                     (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p))) +
                 vsum c (\y. w(ring_matrix_mul k m
                                 (ring_mat2 (h p) (h y) (ring_0 k)
                                            (ring_1 k)))) =
                 a * w m) /\
        (!m. m IN group_carrier(general_linear_group k)
             ==> w(ring_matrix_mul k
                     (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)) m) =
                 b / Cx(&(CARD c)) * w m) /\
        t IN ring_carrier k /\ ~(t = ring_0 k) /\
        (!y. y IN c ==> psi(ring_mul k t (h y)) = Cx(&1))
        ==> b / Cx(&(CARD c)) *
            w(ring_mat2 (ring_div k t (h p)) (ring_0 k) (ring_0 k)
                        (ring_1 k):B^2^2) +
            Cx(&(CARD c)) *
            w(ring_mat2 (ring_mul k t (h p)) (ring_0 k) (ring_0 k)
                        (ring_1 k):B^2^2) =
            a * w(ring_mat2 t (ring_0 k) (ring_0 k) (ring_1 k):B^2^2)`,
  INTRO_TAC "!r k h p c psi w a b t; fk hom pc hp0 fin csub wlaw hecke \
             central tc t0 psi1" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDRSL_HOM) THEN
  SUBGOAL_THEN `(h:A->B) p IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN ring_carrier k /\ ~(x = ring_0 k)
          ==> ring_mat2 x (ring_0 k) (ring_0 k) (ring_1 k):B^2^2 IN
              group_carrier(general_linear_group k)`
  (LABEL_TAC "dg") THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0; RING_1;
                 RING_UNIT_1; FIELD_UNIT; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  REMOVE_THEN "hecke" (MP_TAC o SPEC
   `ring_mat2 (t:B) (ring_0 k) (ring_0 k) (ring_1 k):B^2^2`) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN BINOP_TAC THENL
   [REMOVE_THEN "central" (MP_TAC o SPEC
     `ring_mat2 (ring_div k (t:B) ((h:A->B) p)) (ring_0 k) (ring_0 k)
                (ring_1 k):B^2^2`) THEN
    ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_DIAGONAL; RING_0; RING_1; RING_DIV;
                 RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL_LID; RING_MUL_RID;
                 RING_MAT2_EQ; CBDRSL_FIELD_MUL_DIV];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum c (\y:A. (w:B^2^2->complex)
                    (ring_mat2 (ring_mul k t ((h:A->B) p)) (ring_0 k)
                               (ring_0 k) (ring_1 k)))` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[VSUM_CONST; COMPLEX_CMUL]; ALL_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
   [USE_THEN "csub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "wlaw" (MP_TAC o SPECL
   [`ring_mul k (t:B) ((h:A->B) y)`;
    `ring_mat2 (ring_mul k (t:B) ((h:A->B) p)) (ring_0 k) (ring_0 k)
               (ring_1 k):B^2^2`]) THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0; COMPLEX_MUL_LID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_DIAGONAL; RING_MATRIX_MUL_MAT2_UNIPOTENT;
               RING_MAT2_EQ; RING_0; RING_1; RING_MUL; RING_MUL_RZERO;
               RING_MUL_LZERO; RING_MUL_LID; RING_MUL_RID; RING_ADD_LZERO;
               RING_ADD_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The recursion q wn(n + 2) = a wn(n + 1) - b / q wn n, q wn 1 = a wn 0.    *)
(* ------------------------------------------------------------------------- *)

let CBDRSL_HECKE_RECURSION_SOLVE = prove
 (`!(wn:num->complex) (hs:num->complex) a b q.
        ~(q = Cx(&0)) /\ hs 0 = Cx(&1) /\ hs 1 = a /\
        (!n. hs(n + 2) = a * hs(n + 1) - b * hs n) /\
        q * wn 1 = a * wn 0 /\
        (!n. b / q * wn n + q * wn(n + 2) = a * wn(n + 1))
        ==> !n. wn n = hs n / q pow n * wn 0`,
  INTRO_TAC "!wn hs a b q; q0 hs0 hs1 hsrec w1 wrec" THEN
  SUBGOAL_THEN
   `!n. (wn:num->complex) n = hs n / q pow n * wn 0 /\
        wn(n + 1) = hs(n + 1) / q pow (n + 1) * wn 0`
   (fun th -> GEN_TAC THEN MATCH_ACCEPT_TAC(CONJUNCT1(SPEC_ALL th))) THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[ADD_CLAUSES; complex_pow; COMPLEX_POW_1] THEN
    USE_THEN "w1" MP_TAC THEN USE_THEN "q0" MP_TAC THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  POP_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[ADD1; GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REMOVE_THEN "wrec" (MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1; COMPLEX_POW_2] THEN
  SUBGOAL_THEN `~(q pow n = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
  USE_THEN "q0" MP_TAC THEN
  SPEC_TAC(`(q:complex) pow n`,`qn:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The unramified Whittaker function on the diagonal.                        *)
(* ------------------------------------------------------------------------- *)

let LOCAL_WHITTAKER_UNRAMIFIED = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (c:A->bool) (psi:B->complex)
    (w:B^2^2->complex) a b (hs:num->complex).
        DVR r /\ field_of_fractions (r,k) h /\ ring_irreducible r p /\
        FINITE c /\ c SUBSET ring_carrier r /\
        (!x. x IN ring_carrier r
             ==> ?!y. y IN c /\ ring_divides r p (ring_sub r x y)) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k
               ==> psi(ring_add k x y) = psi x * psi y) /\
        (!x. x IN ring_carrier r ==> psi(h x) = Cx(&1)) /\
        (?x. x IN ring_carrier r /\
             ~(psi(ring_div k (h x) (h p)) = Cx(&1))) /\
        (!x m. x IN ring_carrier k /\
               m IN group_carrier(general_linear_group k)
               ==> w(ring_matrix_mul k
                       (ring_mat2 (ring_1 k) x (ring_0 k) (ring_1 k):B^2^2)
                       m) =
                   psi x * w m) /\
        (!m y. m IN group_carrier(general_linear_group k) /\
               y IN group_carrier(general_linear_group r)
               ==> w(ring_matrix_mul k m (ring_matrix_map h y)) = w m) /\
        (!m. m IN group_carrier(general_linear_group k)
             ==> w(ring_matrix_mul k m
                     (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p))) +
                 vsum c (\y. w(ring_matrix_mul k m
                                 (ring_mat2 (h p) (h y) (ring_0 k)
                                            (ring_1 k)))) =
                 a * w m) /\
        (!m. m IN group_carrier(general_linear_group k)
             ==> w(ring_matrix_mul k
                     (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)) m) =
                 b / Cx(&(CARD c)) * w m) /\
        hs 0 = Cx(&1) /\ hs 1 = a /\
        (!n. hs(n + 2) = a * hs(n + 1) - b * hs n)
        ==> (!n y. ring_unit r y
                   ==> w(ring_mat2 (h(ring_mul r (ring_pow r p n) y))
                                   (ring_0 k) (ring_0 k) (ring_1 k):B^2^2) =
                       hs n / Cx(&(CARD c)) pow n * w(ring_matrix_1 k)) /\
            (!n y. ring_unit r y /\ ~(n = 0)
                   ==> w(ring_mat2 (ring_div k (h y) (h(ring_pow r p n)))
                                   (ring_0 k) (ring_0 k) (ring_1 k):B^2^2) =
                       Cx(&0))`,
  INTRO_TAC "!r k h p c psi w a b hs; dvr frac irr fin csub res padd ptriv \
             (@x0. x0c x0psi) wlaw kinv hecke central hs0 hs1 hsrec" THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "irr" (MP_TAC o REWRITE_RULE[ring_irreducible]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`] CBDRSL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDRSL_HOM) THEN
  SUBGOAL_THEN `~(Cx(&(CARD(c:A->bool))) = Cx(&0))` (LABEL_TAC "q0") THENL
   [MATCH_MP_TAC CBDRSL_RESIDUE_SYSTEM_NONEMPTY THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `p:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `w:B^2^2->complex`]
   CBDRSL_WHITTAKER_UNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "units")] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `psi:B->complex`;
    `w:B^2^2->complex`] CBDRSL_WHITTAKER_NEGATIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `x0:A` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "neg")] THEN
  SUBGOAL_THEN
   `!n. b / Cx(&(CARD(c:A->bool))) *
        (w:B^2^2->complex)
          (ring_mat2 (ring_div k ((h:A->B)(ring_pow r p n)) (h p))
                     (ring_0 k) (ring_0 k) (ring_1 k)) +
        Cx(&(CARD c)) *
        w(ring_mat2 (h(ring_pow r p (SUC n)))
                    (ring_0 k) (ring_0 k) (ring_1 k)) =
        a * w(ring_mat2 (h(ring_pow r p n))
                        (ring_0 k) (ring_0 k) (ring_1 k))`
  (LABEL_TAC "step") THENL
   [X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `(h:A->B)(ring_pow r p (SUC n)) =
      ring_mul k (h(ring_pow r p n)) (h p)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_pow] THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CBDRSL_WHITTAKER_HECKE_STEP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `psi:B->complex`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
     [USE_THEN "csub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k ((h:A->B)(ring_pow r p n)) (h y) =
      h(ring_mul r (ring_pow r p n) y)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "ptriv" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n. (w:B^2^2->complex)
           (ring_mat2 ((h:A->B)(ring_pow r p n))
                      (ring_0 k) (ring_0 k) (ring_1 k))`;
    `hs:num->complex`; `a:complex`; `b:complex`;
    `Cx(&(CARD(c:A->bool)))`] CBDRSL_HECKE_RECURSION_SOLVE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REMOVE_THEN "step" (MP_TAC o SPEC `0`) THEN
      USE_THEN "neg" (MP_TAC o SPECL [`1`; `ring_1 r:A`]) THEN
      REWRITE_TAC[RING_UNIT_1; ARITH_EQ; ARITH_RULE `SUC 0 = 1`; RING_POW_0;
                  MATCH_MP RING_POW_1 (ASSUME `(p:A) IN ring_carrier r`);
                  ASSUME `(h:A->B)(ring_1 r) = ring_1 k`] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_LID];
      X_GEN_TAC `n:num` THEN
      REMOVE_THEN "step" (MP_TAC o SPEC `n + 1`) THEN
      REWRITE_TAC[ARITH_RULE `SUC(n + 1) = n + 2`] THEN
      SUBGOAL_THEN
       `ring_div k ((h:A->B)(ring_pow r p (n + 1))) (h p) =
        h(ring_pow r p n)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM ADD1; ring_pow] THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC CBDRSL_FIELD_DIV_LMUL THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[]]];
    DISCH_THEN(LABEL_TAC "sol")] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n:num`; `y:A`] THEN DISCH_TAC THEN
    REMOVE_THEN "units" (MP_TAC o SPECL [`n:num`; `y:A`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REMOVE_THEN "sol" (MP_TAC o SPEC `n:num`) THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[RING_POW_0; RING_MATRIX_1_MAT2;
                ASSUME `(h:A->B)(ring_1 r) = ring_1 k`];
    REMOVE_THEN "neg" MATCH_ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The sum over the residue system of the character s |-> psi(c0 h(y s) /    *)
(* h p) of r / p: it is trivial iff p divides y.                             *)
(* ------------------------------------------------------------------------- *)

let CBDRSL_RESIDUE_SUM = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (c:A->bool) (psi:B->complex)
    c0 y.
        DVR r /\ field_of_fractions (r,k) h /\ ring_irreducible r p /\
        FINITE c /\ c SUBSET ring_carrier r /\
        (!x. x IN ring_carrier r
             ==> ?!y. y IN c /\ ring_divides r p (ring_sub r x y)) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k
               ==> psi(ring_add k x y) = psi x * psi y) /\
        c0 IN ring_carrier k /\
        (!x. x IN ring_carrier r ==> psi(ring_mul k c0 (h x)) = Cx(&1)) /\
        (?x. x IN ring_carrier r /\
             ~(psi(ring_mul k c0 (ring_div k (h x) (h p))) = Cx(&1))) /\
        y IN ring_carrier r
        ==> vsum c (\s. psi(ring_mul k c0
                              (ring_div k (h(ring_mul r y s)) (h p)))) =
            if ring_divides r p y then Cx(&(CARD c)) else Cx(&0)`,
  INTRO_TAC "!r k h p c psi c0 y; dvr frac irr fin csub res padd c0c ptriv \
             (@x0. x0c x0psi) yc" THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "irr" (MP_TAC o REWRITE_RULE[ring_irreducible]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`] CBDRSL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDRSL_HOM) THEN
  SUBGOAL_THEN `!s:A. s IN c ==> s IN ring_carrier r` (LABEL_TAC "cc") THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_divides]) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) o CONJUNCT2 o CONJUNCT2) THEN
    TRANS_TAC EQ_TRANS `vsum c (\s:A. Cx(&1))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `s:A` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `(s:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_div k ((h:A->B)(ring_mul r (ring_mul r p z) s)) (h p) =
        h(ring_mul r z s)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL] THEN
        MATCH_MP_TAC CBDRSL_FIELD_DIV_LMUL THEN ASM_SIMP_TAC[RING_MUL];
        USE_THEN "ptriv" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL]];
      ASM_SIMP_TAC[VSUM_CONST; COMPLEX_CMUL; COMPLEX_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit r (y:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A`; `y:A`]
      DVR_NONUNIT_DIVISIBLE_IRREDUCIBLE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `y:A`]
    CBDRSL_UNIT_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC RING_RESIDUE_SYSTEM_CHARACTER_SUM THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `p:A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(h:A->B) y IN ring_carrier k /\ h u IN ring_carrier k /\
      h v IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k c0
        (ring_div k ((h:A->B)(ring_mul r y (ring_add r u v))) (h p)) =
      ring_add k
        (ring_mul k c0 (ring_div k (h(ring_mul r y u)) (h p)))
        (ring_mul k c0 (ring_div k (h(ring_mul r y v)) (h p)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_ADD_LDISTRIB; RING_MUL] THEN
      MATCH_MP_TAC CBDRSL_FIELD_DIV_ADD THEN ASM_SIMP_TAC[RING_MUL];
      USE_THEN "padd" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_DIV]];
    X_GEN_TAC `u:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_div k ((h:A->B)(ring_mul r y (ring_mul r p u))) (h p) =
      h(ring_mul r y u)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL] THEN MATCH_MP_TAC CBDRSL_FIELD_DIV_MID THEN
      ASM_SIMP_TAC[];
      USE_THEN "ptriv" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL]];
    EXISTS_TAC `ring_mul r (x0:A) z` THEN ASM_SIMP_TAC[RING_MUL] THEN
    SUBGOAL_THEN
     `ring_mul k ((h:A->B) y) (ring_mul k (h x0) (h z)) = h x0`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC CBDRSL_FIELD_UNIT_CANCEL THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The indicator of the multiples of p^n as a combination of the characters  *)
(* y |-> psi(d0 h(y) x): one step, the induction, any nonzero modulus.       *)
(* ------------------------------------------------------------------------- *)

let CBDRSL_CUTOFF_STEP = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (c:A->bool) (psi:B->complex)
    c0 d0 n y.
        DVR r /\ field_of_fractions (r,k) h /\ ring_irreducible r p /\
        FINITE c /\ c SUBSET ring_carrier r /\
        (!x. x IN ring_carrier r
             ==> ?!y. y IN c /\ ring_divides r p (ring_sub r x y)) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k
               ==> psi(ring_add k x y) = psi x * psi y) /\
        c0 IN ring_carrier k /\
        (!x. x IN ring_carrier r ==> psi(ring_mul k c0 (h x)) = Cx(&1)) /\
        (?x. x IN ring_carrier r /\
             ~(psi(ring_mul k c0 (ring_div k (h x) (h p))) = Cx(&1))) /\
        d0 IN ring_carrier k /\ ~(d0 = ring_0 k) /\
        y IN ring_carrier r /\ ring_divides r (ring_pow r p n) y
        ==> inv(Cx(&(CARD c))) *
            vsum c (\s. psi(ring_mul k (ring_mul k d0 (h y))
                              (ring_div k (ring_mul k c0 (h s))
                                 (ring_mul k d0
                                    (h(ring_pow r p (SUC n))))))) =
            if ring_divides r (ring_pow r p (SUC n)) y
            then Cx(&1) else Cx(&0)`,
  INTRO_TAC "!r k h p c psi c0 d0 n y; dvr frac irr fin csub res padd c0c \
             ptriv x0 d0c d00 yc div" THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "irr" (MP_TAC o REWRITE_RULE[ring_irreducible]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`] CBDRSL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDRSL_HOM) THEN
  SUBGOAL_THEN `!s:A. s IN c ==> s IN ring_carrier r` (LABEL_TAC "cc") THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  REMOVE_THEN "div" (MP_TAC o GEN_REWRITE_RULE I [ring_divides]) THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `vsum c (\s. (psi:B->complex)
                 (ring_mul k
                   (ring_mul k d0
                      ((h:A->B)(ring_mul r (ring_pow r p n) y1)))
                   (ring_div k (ring_mul k c0 (h s))
                      (ring_mul k d0 (h(ring_pow r p (SUC n))))))) =
    vsum c (\s. psi(ring_mul k c0
                      (ring_div k (h(ring_mul r y1 s)) (h p))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `s:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `(s:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ring_pow] THEN ASM_SIMP_TAC[RING_MUL] THEN
    MATCH_MP_TAC CBDRSL_FIELD_CUTOFF_STEP THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `c:A->bool`; `psi:B->complex`;
    `c0:B`; `y1:A`] CBDRSL_RESIDUE_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_divides r (ring_pow r p (SUC n))
                   (ring_mul r (ring_pow r p n) (y1:A)) <=>
    ring_divides r p y1`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_pow] THEN
    SUBGOAL_THEN
     `ring_mul r (p:A) (ring_pow r p n) = ring_mul r (ring_pow r p n) p`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_DIVIDES_LMUL2];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  MATCH_MP_TAC COMPLEX_MUL_LINV THEN
  MATCH_MP_TAC CBDRSL_RESIDUE_SYSTEM_NONEMPTY THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `p:A`] THEN ASM_REWRITE_TAC[]);;

let CBDRSL_CUTOFF_POW = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (c:A->bool) (psi:B->complex)
    c0 d0.
        DVR r /\ field_of_fractions (r,k) h /\ ring_irreducible r p /\
        FINITE c /\ c SUBSET ring_carrier r /\
        (!x. x IN ring_carrier r
             ==> ?!y. y IN c /\ ring_divides r p (ring_sub r x y)) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k
               ==> psi(ring_add k x y) = psi x * psi y) /\
        c0 IN ring_carrier k /\
        (!x. x IN ring_carrier r ==> psi(ring_mul k c0 (h x)) = Cx(&1)) /\
        (?x. x IN ring_carrier r /\
             ~(psi(ring_mul k c0 (ring_div k (h x) (h p))) = Cx(&1))) /\
        d0 IN ring_carrier k /\ ~(d0 = ring_0 k)
        ==> !n. ?t cf.
                FINITE t /\ t SUBSET ring_carrier k /\
                !y. y IN ring_carrier r
                    ==> vsum t (\x. cf x *
                                    psi(ring_mul k (ring_mul k d0 (h y)) x)) =
                        if ring_divides r (ring_pow r p n) y
                        then Cx(&1) else Cx(&0)`,
  INTRO_TAC "!r k h p c psi c0 d0; dvr frac irr fin csub res padd c0c ptriv \
             x0 d0c d00" THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "irr" (MP_TAC o REWRITE_RULE[ring_irreducible]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`] CBDRSL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDRSL_HOM) THEN
  SUBGOAL_THEN `!s:A. s IN c ==> s IN ring_carrier r` (LABEL_TAC "cc") THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(psi:B->complex)(ring_0 k) = Cx(&1)` (LABEL_TAC "psi0") THENL
   [USE_THEN "ptriv" (MP_TAC o SPEC `ring_0 r:A`) THEN
    REWRITE_TAC[RING_0; ASSUME `(h:A->B)(ring_0 r) = ring_0 k`;
                MATCH_MP RING_MUL_RZERO (ASSUME `(c0:B) IN ring_carrier k`)];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [MAP_EVERY EXISTS_TAC [`{ring_0 k:B}`; `\x:B. Cx(&1)`] THEN
    REWRITE_TAC[FINITE_SING; SING_SUBSET; RING_0; VSUM_SING; ring_pow;
                RING_DIVIDES_1] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t:B->bool` (X_CHOOSE_THEN `cf:B->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))))) THEN
  FIRST_ASSUM(LABEL_TAC "tc" o GEN_REWRITE_RULE I [SUBSET]) THEN
  MP_TAC(ISPECL
   [`ring_add (k:B ring)`;
    `\s:A. ring_div k (ring_mul k c0 ((h:A->B) s))
                      (ring_mul k d0 (h(ring_pow r p (SUC n))))`;
    `t:B->bool`; `c:A->bool`; `cf:B->complex`;
    `inv(Cx(&(CARD(c:A->bool))))`] VSUM_COMPLEX_COLLECT_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t':B->bool` (X_CHOOSE_THEN `cf':B->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "prod"))))) THEN
  MAP_EVERY EXISTS_TAC [`t':B->bool`; `cf':B->complex`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] SUBSET_TRANS)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `s:A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_ADD THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_DIV THEN ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  REMOVE_THEN "prod" (MP_TAC o SPEC
   `\x:B. (psi:B->complex)(ring_mul k (ring_mul k d0 ((h:A->B) y)) x)`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `s:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_div k (ring_mul k c0 ((h:A->B) s))
                 (ring_mul k d0 (h(ring_pow r p (SUC n)))) IN
      ring_carrier k`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_DIV THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD_LDISTRIB; RING_MUL] THEN
    USE_THEN "padd" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `y:A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_LID] THEN MATCH_MP_TAC CBDRSL_CUTOFF_STEP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
  SUBGOAL_THEN `~ring_divides r (ring_pow r p (SUC n)) (y:A)`
   (fun th -> REWRITE_TAC[th]) THEN
  DISCH_TAC THEN
  UNDISCH_TAC `~ring_divides r (ring_pow r p n) (y:A)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_DIVIDES_TRANS THEN
  EXISTS_TAC `ring_pow r (p:A) (SUC n)` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ring_pow] THEN MATCH_MP_TAC RING_DIVIDES_LMUL THEN
  ASM_REWRITE_TAC[RING_DIVIDES_REFL]);;

let CBDRSL_CUTOFF_DIVIDES = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (c:A->bool) (psi:B->complex)
    c0 d0.
        DVR r /\ field_of_fractions (r,k) h /\ ring_irreducible r p /\
        FINITE c /\ c SUBSET ring_carrier r /\
        (!x. x IN ring_carrier r
             ==> ?!y. y IN c /\ ring_divides r p (ring_sub r x y)) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k
               ==> psi(ring_add k x y) = psi x * psi y) /\
        c0 IN ring_carrier k /\
        (!x. x IN ring_carrier r ==> psi(ring_mul k c0 (h x)) = Cx(&1)) /\
        (?x. x IN ring_carrier r /\
             ~(psi(ring_mul k c0 (ring_div k (h x) (h p))) = Cx(&1))) /\
        d0 IN ring_carrier k /\ ~(d0 = ring_0 k)
        ==> !m. m IN ring_carrier r /\ ~(m = ring_0 r)
                ==> ?t cf.
                      FINITE t /\ t SUBSET ring_carrier k /\
                      !y. y IN ring_carrier r
                          ==> vsum t
                               (\x. cf x *
                                    psi(ring_mul k (ring_mul k d0 (h y)) x)) =
                              if ring_divides r m y then Cx(&1) else Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "pow" o MATCH_MP CBDRSL_CUTOFF_POW) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  X_GEN_TAC `m:A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `m:A`] DVR_IRREDUCIBLE_UNIT_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `u:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  SUBGOAL_THEN
   `!y:A. y IN ring_carrier r
          ==> (ring_divides r (ring_mul r (ring_pow r p n) u) y <=>
               ring_divides r (ring_pow r p n) y)`
  (LABEL_TAC "assoc") THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_ASSOCIATES_DIVIDES THEN
    ASM_SIMP_TAC[RING_ASSOCIATES_RMUL; RING_ASSOCIATES_REFL; RING_POW;
                 RING_IRREDUCIBLE_IN_CARRIER];
    ALL_TAC] THEN
  REMOVE_THEN "pow" (MP_TAC o SPEC `n:num`) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:B->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `cf:B->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The coset a0 (1 + h(p^n r)) inside d0 h(r): for a0 = d0 h(a1) the y with  *)
(* d0 h(y) in it are those with a1 p^n dividing y - a1; for n <> 0 it meets  *)
(* d0 h(r) only if a0 is in d0 h(r).                                         *)
(* ------------------------------------------------------------------------- *)

let CBDRSL_COSET_CONDITION = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) d0 a1 n y.
        field_of_fractions (r,k) h /\ p IN ring_carrier r /\
        ~(p = ring_0 r) /\ d0 IN ring_carrier k /\ ~(d0 = ring_0 k) /\
        a1 IN ring_carrier r /\ y IN ring_carrier r
        ==> ((?z. z IN ring_carrier r /\
                  ring_mul k d0 (h y) =
                  ring_mul k (ring_mul k d0 (h a1))
                    (ring_add k (ring_1 k)
                       (h(ring_mul r (ring_pow r p n) z)))) <=>
             ring_divides r (ring_mul r a1 (ring_pow r p n))
                            (ring_sub r y a1))`,
  INTRO_TAC "!r k h p d0 a1 n y; frac pc p0 d0c d00 a1c yc" THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`] CBDRSL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDRSL_HOM) THEN
  SUBGOAL_THEN `ring_pow r (p:A) n IN ring_carrier r` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `pn:A = ring_pow r p n` THEN
  SUBGOAL_THEN
   `!z:A. z IN ring_carrier r
          ==> (ring_mul k d0 ((h:A->B) y) =
               ring_mul k (ring_mul k d0 (h a1))
                 (ring_add k (ring_1 k) (h(ring_mul r pn z))) <=>
               ring_sub r y a1 = ring_mul r (ring_mul r a1 pn) z)`
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(h:A->B) y IN ring_carrier k /\ h a1 IN ring_carrier k /\
      h pn IN ring_carrier k /\ h z IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_mul k d0 ((h:A->B) a1))
                 (ring_add k (ring_1 k) (h(ring_mul r pn z))) =
      ring_mul k d0
        (h(ring_mul r a1 (ring_add r (ring_1 r) (ring_mul r pn z))))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_1] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
      ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_1];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(h:A->B) y =
      h(ring_mul r a1 (ring_add r (ring_1 r) (ring_mul r pn z)))` THEN
    CONJ_TAC THENL
     [EQ_TAC THENL
       [DISCH_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
        MAP_EVERY EXISTS_TAC [`k:B ring`; `d0:B`] THEN
        ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL; RING_ADD; RING_1];
        DISCH_THEN SUBST1_TAC THEN REFL_TAC];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `y:A = ring_mul r a1 (ring_add r (ring_1 r) (ring_mul r pn z))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_1];
      LOCALGL2_RING_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_divides; RING_MUL; RING_SUB] THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "key" (MP_TAC o SPEC `z:A`) THEN ASM_REWRITE_TAC[]);;

let CBDRSL_ONE_ADD_POW_UNIT = prove
 (`!(r:A ring) (p:A) n z.
        DVR r /\ ring_irreducible r p /\ z IN ring_carrier r /\ ~(n = 0)
        ==> ring_unit r
             (ring_add r (ring_1 r) (ring_mul r (ring_pow r p n) z))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DVR]) THEN
  MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; RING_UNIT_MUL_EQ] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST1_TAC o MATCH_MP
   (MESON[num_CASES] `~(n = 0) ==> ?m. n = SUC m`)) THEN
  REWRITE_TAC[ring_pow] THEN
  ASM_SIMP_TAC[RING_POW; RING_UNIT_MUL_EQ] THEN
  UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible]);;

let CBDRSL_COSET_EMPTY = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) a0 d0 n y z.
        DVR r /\ field_of_fractions (r,k) h /\ ring_irreducible r p /\
        a0 IN ring_carrier k /\ d0 IN ring_carrier k /\
        y IN ring_carrier r /\ z IN ring_carrier r /\ ~(n = 0) /\
        ring_mul k d0 (h y) =
        ring_mul k a0
          (ring_add k (ring_1 k) (h(ring_mul r (ring_pow r p n) z)))
        ==> ?a1. a1 IN ring_carrier r /\ a0 = ring_mul k d0 (h a1)`,
  INTRO_TAC "!r k h p a0 d0 n y z; dvr frac irr a0c d0c yc zc n0 eq" THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "irr" (MP_TAC o REWRITE_RULE[ring_irreducible]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`] CBDRSL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDRSL_HOM) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `n:num`; `z:A`]
    CBDRSL_ONE_ADD_POW_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `h:A->B`;
    `ring_add r (ring_1 r) (ring_mul r (ring_pow r p n) (z:A))`]
   CBDRSL_UNIT_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (X_CHOOSE_THEN `v:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  REMOVE_THEN "eq" MP_TAC THEN
  SUBGOAL_THEN
   `(h:A->B) y IN ring_carrier k /\ h v IN ring_carrier k /\
    h z IN ring_carrier k /\ h(ring_pow r p n) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_1; RING_MUL] THEN
  DISCH_THEN(LABEL_TAC "e1") THEN DISCH_THEN(LABEL_TAC "e2") THEN
  EXISTS_TAC `ring_mul r (y:A) v` THEN ASM_SIMP_TAC[RING_MUL] THEN
  REMOVE_THEN "e1" MP_TAC THEN REMOVE_THEN "e2" MP_TAC THEN
  LOCALGL2_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The cut-off of a coset of units by additive characters.                   *)
(* ------------------------------------------------------------------------- *)

let LOCAL_CHARACTER_COSET_CUTOFF = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (c:A->bool) (psi:B->complex)
    c0 a0 d0.
        DVR r /\ field_of_fractions (r,k) h /\ ring_irreducible r p /\
        FINITE c /\ c SUBSET ring_carrier r /\
        (!x. x IN ring_carrier r
             ==> ?!y. y IN c /\ ring_divides r p (ring_sub r x y)) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k
               ==> psi(ring_add k x y) = psi x * psi y) /\
        c0 IN ring_carrier k /\ ~(c0 = ring_0 k) /\
        (!x. x IN ring_carrier r ==> psi(ring_mul k c0 (h x)) = Cx(&1)) /\
        (?x. x IN ring_carrier r /\
             ~(psi(ring_mul k c0 (ring_div k (h x) (h p))) = Cx(&1))) /\
        a0 IN ring_carrier k /\ ~(a0 = ring_0 k) /\
        d0 IN ring_carrier k /\ ~(d0 = ring_0 k)
        ==> ?n0. !n. n0 <= n
                     ==> ?t cf.
                           FINITE t /\ t SUBSET ring_carrier k /\
                           !y. y IN ring_carrier r
                               ==> vsum t
                                    (\x. cf x *
                                         psi(ring_mul k
                                               (ring_mul k d0 (h y)) x)) =
                                   if ?z. z IN ring_carrier r /\
                                          ring_mul k d0 (h y) =
                                          ring_mul k a0
                                            (ring_add k (ring_1 k)
                                               (h(ring_mul r
                                                    (ring_pow r p n) z)))
                                   then Cx(&1) else Cx(&0)`,
  INTRO_TAC "!r k h p c psi c0 a0 d0; dvr frac irr fin csub res padd c0c c00 \
             ptriv x0 a0c a00 d0c d00" THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "irr" (MP_TAC o REWRITE_RULE[ring_irreducible]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`] CBDRSL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDRSL_HOM) THEN
  ASM_CASES_TAC
   `?a1:A. a1 IN ring_carrier r /\ a0 = ring_mul k d0 ((h:A->B) a1)`
  THENL
   [ALL_TAC;
    EXISTS_TAC `1` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`{}:B->bool`; `\x:B. Cx(&0)`] THEN
    REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; VSUM_CLAUSES; COMPLEX_VEC_0] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `~(?z:A. z IN ring_carrier r /\
              ring_mul k d0 ((h:A->B) y) =
              ring_mul k a0
                (ring_add k (ring_1 k)
                   (h(ring_mul r (ring_pow r p n) z))))`
     (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `~(?a1:A. a1 IN ring_carrier r /\
               a0 = ring_mul k d0 ((h:A->B) a1))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC CBDRSL_COSET_EMPTY THEN
    MAP_EVERY EXISTS_TAC [`p:A`; `n:num`; `y:A`; `z:A`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a1:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `~(a1:A = ring_0 r)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "a00" MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  EXISTS_TAC `0` THEN X_GEN_TAC `n:num` THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `c:A->bool`; `psi:B->complex`;
    `c0:B`; `d0:B`] CBDRSL_CUTOFF_DIVIDES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_mul r (a1:A) (ring_pow r p n)`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool` (X_CHOOSE_THEN `cf:B->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ind"))))) THEN
  MAP_EVERY EXISTS_TAC
   [`t:B->bool`;
    `\x:B. (cf:B->complex) x *
           psi(ring_neg k (ring_mul k (ring_mul k d0 ((h:A->B) a1)) x))`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `d0:B`; `a1:A`; `n:num`; `y:A`]
   CBDRSL_COSET_CONDITION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "ind" (MP_TAC o SPEC `ring_sub r (y:A) a1`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(x:B) IN ring_carrier k /\ (h:A->B) y IN ring_carrier k /\
    h a1 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_mul k d0 ((h:A->B)(ring_sub r y a1))) x =
    ring_add k (ring_neg k (ring_mul k (ring_mul k d0 (h a1)) x))
               (ring_mul k (ring_mul k d0 (h y)) x)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[] THEN LOCALGL2_RING_TAC;
    CONV_TAC SYM_CONV THEN USE_THEN "padd" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_NEG]]);;

the_interface := cbd_rs_localwhittaker_saved_interface;;
type_invention_error := cbd_rs_localwhittaker_saved_tie;;
