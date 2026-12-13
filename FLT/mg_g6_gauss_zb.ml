(* ========================================================================= *)
(* The zeta-base of a base at q, for the Gauss valuation of the theorem      *)
(* ML_G6.                                                                    *)
(*                                                                           *)
(* A base at q is a field k of characteristic 0 with a discrete valuation    *)
(* ring w whose maximal ideal is q w, and a residue map pr of w into a       *)
(* field kf. This file adjoins a primitive q-th root of unity zt:            *)
(* k2 = k(zt), with the valuation ring w2 of k2 over w. The element          *)
(* t = 1 - zt generates the maximal ideal of w2, w2 is a discrete valuation  *)
(* ring, and w2 has a residue map pr2 into THE SAME field kf that extends    *)
(* pr (the extension is totally ramified).                                   *)
(*                                                                           *)
(* Section 1: the nonunits of a valuation ring.                              *)
(* Section 2: a valuation ring w of l over a valuation                       *)
(* ring v of k, when t^n = p e with p a generator of the nonunits of v, e a  *)
(* unit of w, and l spanned over k by the t^i, i < n (an Eisenstein          *)
(* extension): two terms a t^i, b t^j with i <> j never differ by a unit of  *)
(* w, so in a sum of such terms one term divides all the others; hence the   *)
(* nonunits of w are t w, and every element of w is congruent to an element  *)
(* of v modulo t w.                                                          *)
(* Section 3: the extension of a residue map along such                      *)
(* a congruence.                                                             *)
(* Section 4: the zeta-base (GAUSS_ZETA_BASE_EXISTS).                        *)
(* Section 5: the cyclotomic setting inside a zeta-base: lz = Q(zt) with     *)
(* the valuation ring w2 INTER lz (GAUSS_ZETA_BASE_CYCLOTOMIC).              *)
(*                                                                           *)
(* The file needs FLT/mg_g6_gauss_bc.ml. The texts are read under            *)
(* prioritize_num with type_invention_error on; the interface is restored    *)
(* at the end.                                                               *)
(* ========================================================================= *)

let mg_g6_gauss_zb_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_gauss_bc.ml";;
type_invention_error := mg_g6_gauss_zb_saved_tie;;

let mg_g6_gauss_zb_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. The nonunits of a valuation ring.                              *)
(* ========================================================================= *)

let VALUATION_NONUNITS_MUL_IN = prove
 (`!(k:A ring) w y z.
        valuation_subring k w /\ y IN w /\ z IN valuation_nonunits k w
        ==> ring_mul k y z IN valuation_nonunits k w /\
            ring_mul k z y IN valuation_nonunits k w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`y:A`; `z:A`] o el 5 o CONJUNCTS o
    MATCH_MP VALUATION_NONUNITS_CLAUSES) THEN
  ASM_REWRITE_TAC[]);;

let VALUATION_NONUNITS_ADD = prove
 (`!(k:A ring) w y z.
        valuation_subring k w /\ y IN valuation_nonunits k w /\
        z IN valuation_nonunits k w
        ==> ring_add k y z IN valuation_nonunits k w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`y:A`; `z:A`] o el 4 o CONJUNCTS o
    MATCH_MP VALUATION_NONUNITS_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;

let VALUATION_NONUNITS_SUB = prove
 (`!(k:A ring) w y z.
        valuation_subring k w /\ y IN valuation_nonunits k w /\
        z IN valuation_nonunits k w
        ==> ring_sub k y z IN valuation_nonunits k w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`y:A`; `z:A`] o el 4 o CONJUNCTS o
    MATCH_MP VALUATION_NONUNITS_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2));;

let VALUATION_NONUNITS_UNIT_INV = prove
 (`!(k:A ring) w y.
        valuation_subring k w /\ y IN w /\ ~(y IN valuation_nonunits k w)
        ==> ~(y = ring_0 k) /\ ring_inv k y IN w /\
            ~(ring_inv k y IN valuation_nonunits k w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `y:A` o el 6 o CONJUNCTS o
    MATCH_MP VALUATION_NONUNITS_CLAUSES) THEN
  ASM_REWRITE_TAC[]);;

let VALUATION_NONUNITS_INV_OUTSIDE = prove
 (`!(k:A ring) w y.
        valuation_subring k w /\ y IN ring_carrier k /\ ~(y IN w)
        ==> ~(y = ring_0 k) /\ ring_inv k y IN valuation_nonunits k w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `y:A` o el 7 o CONJUNCTS o
    MATCH_MP VALUATION_NONUNITS_CLAUSES) THEN
  ASM_REWRITE_TAC[]);;

let VALUATION_NONUNITS_IN_SUBRING = prove
 (`!(k:A ring) w x.
        valuation_subring k w /\ x IN valuation_nonunits k w
        ==> x IN w /\ x IN ring_carrier k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP VALUATION_NONUNITS_CLAUSES) THEN
  DISCH_THEN(fun th -> MP_TAC(el 0 (CONJUNCTS th)) THEN
                       MP_TAC(el 1 (CONJUNCTS th))) THEN
  REPEAT DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  ASM SET_TAC[]);;

let VALUATION_NONUNITS_POW_IN = prove
 (`!(k:A ring) w x n.
        valuation_subring k w /\ x IN valuation_nonunits k w /\ ~(n = 0)
        ==> ring_pow k x n IN valuation_nonunits k w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `x:A`]
    VALUATION_NONUNITS_IN_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST1_TAC o MATCH_MP
   (MESON[num_CASES] `!n. ~(n = 0) ==> ?m. n = SUC m`)) THEN
  REWRITE_TAC[ring_pow] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `ring_pow k (x:A) j`; `x:A`]
    VALUATION_NONUNITS_MUL_IN) THEN
  ASM_SIMP_TAC[IN_SUBRING_POW]);;

let VALUATION_NONUNITS_OF_POW = prove
 (`!(k:A ring) w x n.
        valuation_subring k w /\ x IN w /\
        ring_pow k x n IN valuation_nonunits k w
        ==> x IN valuation_nonunits k w`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(x:A) IN valuation_nonunits k w` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `x:A`]
    VALUATION_NONUNITS_UNIT_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP VALUATION_NONUNITS_CLAUSES) THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
                       ASSUME_TAC(el 3 (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
   [valuation_subring]) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `ring_pow k (ring_inv k (x:A)) n`;
                 `ring_pow k (x:A) n`] VALUATION_NONUNITS_MUL_IN) THEN
  ASM_SIMP_TAC[IN_SUBRING_POW; GSYM RING_MUL_POW; RING_INV; FIELD_MUL_LINV;
               RING_POW_ONE]);;

(* A unit of the ring w: an element of w outside the nonunits.               *)
let VALUATION_NONUNITS_RING_UNIT = prove
 (`!(k:A ring) w x.
        valuation_subring k w
        ==> (ring_unit (subring_generated k w) x <=>
             x IN w /\ ~(x IN valuation_nonunits k w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  ASM_SIMP_TAC[ring_unit; CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED] THEN
  ASM_CASES_TAC `(x:A) IN w` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[valuation_nonunits; IN_ELIM_THM; DE_MORGAN_THM] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `x:A`; `y:A`] RING_RINV_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[FIELD_UNIT; ring_unit];
    STRIP_TAC THEN EXISTS_TAC `ring_inv k (x:A)` THEN
    ASM_SIMP_TAC[FIELD_MUL_RINV]]);;

(* ========================================================================= *)
(* Section 2. Eisenstein extensions of valuation rings.                      *)
(* The setting: h:k->l a field extension, v a valuation ring of k, w one of  *)
(* l over v, p in v with every nonunit of v a multiple of p, t a nonzero     *)
(* nonunit of w with t^n = h(p) e for a unit e of w.                         *)
(* ========================================================================= *)

let VALUATION_EISENSTEIN_CANCEL_LEMMA = REWRITE_RULE[IMP_IMP] (RING_RULE
 `!r hp hb u tm tnm e ie:A.
        ring_mul r hp hb = ring_mul r u tm /\
        ring_mul r tnm tm = ring_mul r hp e /\
        ring_mul r e ie = ring_1 r
        ==> ring_mul r u tm =
            ring_mul r (ring_mul r tnm (ring_mul r ie hb)) tm`);;

(* A constant that is a unit of w times t^m, 0 < m < n: impossible (the      *)
(* statement: the cofactor u is then a nonunit).                             *)
let VALUATION_EISENSTEIN_UNIT_FREE = prove
 (`!(h:A->B) k l v w p t e n c u m.
        field_extension (k,l) h /\
        valuation_subring k v /\ valuation_subring l w /\
        (!x. x IN ring_carrier k ==> (h x IN w <=> x IN v)) /\
        p IN v /\
        (!a. a IN valuation_nonunits k v
             ==> ?b. b IN v /\ a = ring_mul k p b) /\
        t IN valuation_nonunits l w /\ ~(t = ring_0 l) /\
        e IN w /\ ~(e IN valuation_nonunits l w) /\
        ring_pow l t n = ring_mul l (h p) e /\
        c IN ring_carrier k /\ u IN w /\ 0 < m /\ m < n /\
        h c = ring_mul l u (ring_pow l t m)
        ==> u IN valuation_nonunits l w`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ext vk vl lo pv pn tn t0 ew en te ck uw m0 mn hc" THEN
  USE_THEN "ext" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k /\ (w:B->bool) subring_of l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `(v:A->bool) SUBSET ring_carrier k /\
                (w:B->bool) SUBSET ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[SUBRING_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN w /\ t IN ring_carrier l` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_NONUNITS_IN_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:B) IN ring_carrier l /\ (u:B) IN ring_carrier l /\
                (p:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `e:B`]
    VALUATION_NONUNITS_UNIT_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_pow l (t:B) m IN valuation_nonunits l w`
  ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_NONUNITS_POW_IN THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `0 < m` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:A) IN v` ASSUME_TAC THENL
   [USE_THEN "lo" (MP_TAC o SPEC `c:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN USE_THEN "hc" SUBST1_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:A) IN valuation_nonunits k v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `l:B ring`; `w:B->bool`;
                   `h:A->B`; `c:A`] VALUATION_NONUNITS_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[VALUATION_NONUNITS_MUL_IN];
    ALL_TAC] THEN
  USE_THEN "pn" (MP_TAC o SPEC `c:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) p IN ring_carrier l /\ (h:A->B) b IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l (e:B) (ring_inv l e) = ring_1 l` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_pow l (t:B) (n - m)) (ring_pow l t m) =
    ring_mul l ((h:A->B) p) e`
  ASSUME_TAC THENL
   [REMOVE_THEN "te" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN
    UNDISCH_TAC `m < n` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) p) (h b) = ring_mul l u (ring_pow l t m)`
  ASSUME_TAC THENL
   [USE_THEN "hc" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) p`; `(h:A->B) b`; `u:B`;
                 `ring_pow l (t:B) m`; `ring_pow l (t:B) (n - m)`; `e:B`;
                 `ring_inv l (e:B)`] VALUATION_EISENSTEIN_CANCEL_LEMMA) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_INV]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `u:B = ring_mul l (ring_pow l t (n - m))
                    (ring_mul l (ring_inv l e) ((h:A->B) b))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `ring_pow l (t:B) m`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_MUL; RING_INV;
                 FIELD_POW_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`;
                 `ring_mul l (ring_inv l e) ((h:A->B) b)`;
                 `ring_pow l (t:B) (n - m)`] VALUATION_NONUNITS_MUL_IN) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "lo" (MP_TAC o SPEC `b:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC VALUATION_NONUNITS_POW_IN THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `m < n` THEN ARITH_TAC]);;

let VALUATION_EISENSTEIN_INV_LEMMA = REWRITE_RULE[IMP_IMP] (RING_RULE
 `!r ha hp hb tm tnm e ie:A.
        ring_mul r tnm tm = ring_mul r hp e /\
        ring_mul r e ie = ring_1 r /\
        ring_mul r ha (ring_mul r hp hb) = ring_1 r
        ==> ring_mul r (ring_mul r ha tm)
                       (ring_mul r tnm (ring_mul r ie hb)) = ring_1 r`);;

(* A term h(a) t^m with m < n lies in w only if a lies in v.                 *)
let VALUATION_EISENSTEIN_TERM_IN = prove
 (`!(h:A->B) k l v w p t e n a m.
        field_extension (k,l) h /\
        valuation_subring k v /\ valuation_subring l w /\
        (!x. x IN ring_carrier k ==> (h x IN w <=> x IN v)) /\
        p IN v /\
        (!a. a IN valuation_nonunits k v
             ==> ?b. b IN v /\ a = ring_mul k p b) /\
        t IN valuation_nonunits l w /\ ~(t = ring_0 l) /\
        e IN w /\ ~(e IN valuation_nonunits l w) /\
        ring_pow l t n = ring_mul l (h p) e /\
        a IN ring_carrier k /\ m < n /\
        ring_mul l (h a) (ring_pow l t m) IN w
        ==> a IN v`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ext vk vl lo pv pn tn t0 ew en te ak mn tw" THEN
  USE_THEN "ext" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_CASES_TAC `(a:A) IN v` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k /\ (w:B->bool) subring_of l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `(v:A->bool) SUBSET ring_carrier k /\
                (w:B->bool) SUBSET ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[SUBRING_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN w /\ t IN ring_carrier l` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_NONUNITS_IN_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:B) IN ring_carrier l /\ (p:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `e:B`]
    VALUATION_NONUNITS_UNIT_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `a:A`]
    VALUATION_NONUNITS_INV_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "pn" (MP_TAC o SPEC `ring_inv k (a:A)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ab"))) THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l /\
                (h:A->B) p IN ring_carrier l /\ (h:A->B) b IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l (e:B) (ring_inv l e) = ring_1 l` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_pow l (t:B) (n - m)) (ring_pow l t m) =
    ring_mul l ((h:A->B) p) e`
  ASSUME_TAC THENL
   [REMOVE_THEN "te" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN
    UNDISCH_TAC `m < n` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) a) (ring_mul l (h p) (h b)) = ring_1 l`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `(h:A->B) (ring_mul k a (ring_mul k p b))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL]);
      REMOVE_THEN "ab" (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[FIELD_MUL_RINV] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a`; `(h:A->B) p`; `(h:A->B) b`;
                 `ring_pow l (t:B) m`; `ring_pow l (t:B) (n - m)`; `e:B`;
                 `ring_inv l (e:B)`] VALUATION_EISENSTEIN_INV_LEMMA) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_INV]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`;
                 `ring_mul l ((h:A->B) a) (ring_pow l t m)`;
                 `ring_mul l (ring_pow l (t:B) (n - m))
                             (ring_mul l (ring_inv l e) ((h:A->B) b))`]
    VALUATION_NONUNITS_MUL_IN) THEN
  FIRST_ASSUM(ASSUME_TAC o el 3 o CONJUNCTS o
    MATCH_MP VALUATION_NONUNITS_CLAUSES o
    check (free_in `w:B->bool` o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`;
                 `ring_mul l (ring_inv l e) ((h:A->B) b)`;
                 `ring_pow l (t:B) (n - m)`] VALUATION_NONUNITS_MUL_IN) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "lo" (MP_TAC o SPEC `b:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC VALUATION_NONUNITS_POW_IN THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `m < n` THEN ARITH_TAC]);;

let FIELD_DIV_MUL_BOTH = prove
 (`!f x b:A.
        field f /\ x IN ring_carrier f /\ b IN ring_carrier f /\
        ~(b = ring_0 f)
        ==> ring_mul f (ring_div f x b) b = x /\
            ring_mul f b (ring_div f x b) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `!r x b ib:A. ring_mul r ib b = ring_1 r
                   ==> ring_mul r (ring_mul r x ib) b = x`));
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `!r x b ib:A. ring_mul r ib b = ring_1 r
                   ==> ring_mul r b (ring_mul r x ib) = x`))] THEN
  ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV]);;

let VALUATION_EISENSTEIN_RATIO_LT_LEMMA = REWRITE_RULE[IMP_IMP] (RING_RULE
 `!r d hi hm ihm ti iti tj:A.
        ring_mul r d (ring_mul r hm (ring_mul r ti tj)) = ring_mul r hi ti /\
        ring_mul r ti iti = ring_1 r /\ ring_mul r hm ihm = ring_1 r
        ==> ring_mul r hi ihm = ring_mul r d tj`);;

let VALUATION_EISENSTEIN_RATIO_GT_LEMMA = REWRITE_RULE[IMP_IMP] (RING_RULE
 `!r d id hi ihi hm tm itm tj:A.
        ring_mul r d (ring_mul r hm tm) =
        ring_mul r hi (ring_mul r tm tj) /\
        ring_mul r tm itm = ring_1 r /\ ring_mul r hi ihi = ring_1 r /\
        ring_mul r d id = ring_1 r
        ==> ring_mul r hm ihi = ring_mul r id tj`);;

(* Two terms h(a) t^i, h(b) t^m with a, b nonzero and i <> m, i, m < n: if   *)
(* the quotient lies in w it is a nonunit of w.                              *)
let VALUATION_EISENSTEIN_RATIO = prove
 (`!(h:A->B) k l v w p t e n a b i m.
        field_extension (k,l) h /\
        valuation_subring k v /\ valuation_subring l w /\
        (!x. x IN ring_carrier k ==> (h x IN w <=> x IN v)) /\
        p IN v /\
        (!a. a IN valuation_nonunits k v
             ==> ?b. b IN v /\ a = ring_mul k p b) /\
        t IN valuation_nonunits l w /\ ~(t = ring_0 l) /\
        e IN w /\ ~(e IN valuation_nonunits l w) /\
        ring_pow l t n = ring_mul l (h p) e /\
        a IN ring_carrier k /\ ~(a = ring_0 k) /\
        b IN ring_carrier k /\ ~(b = ring_0 k) /\
        i < n /\ m < n /\ ~(i = m) /\
        ring_div l (ring_mul l (h a) (ring_pow l t i))
                   (ring_mul l (h b) (ring_pow l t m)) IN w
        ==> ring_div l (ring_mul l (h a) (ring_pow l t i))
                       (ring_mul l (h b) (ring_pow l t m)) IN
            valuation_nonunits l w`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ext vk vl lo pv pn tn t0 ew en te ak a0 bk b0 ilt mlt im dw" THEN
  USE_THEN "ext" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(t:B) IN w /\ t IN ring_carrier l` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_NONUNITS_IN_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) a IN ring_carrier l /\ (h:A->B) b IN ring_carrier l /\
    ~((h:A->B) a = ring_0 l) /\ ~((h:A->B) b = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!x:A. x IN ring_carrier k
            ==> ((h:A->B) x = ring_0 l <=> x = ring_0 k)`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ring_pow l (t:B) j IN ring_carrier l /\
        ~(ring_pow l t j = ring_0 l) /\
        ring_mul l (ring_pow l t j) (ring_inv l (ring_pow l t j)) = ring_1 l`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; FIELD_MUL_RINV];
    ALL_TAC] THEN
  ABBREV_TAC
   `d:B = ring_div l (ring_mul l ((h:A->B) a) (ring_pow l t i))
                     (ring_mul l (h b) (ring_pow l t m))` THEN
  SUBGOAL_THEN
   `(d:B) IN ring_carrier l /\
    ring_mul l d (ring_mul l ((h:A->B) b) (ring_pow l t m)) =
    ring_mul l (h a) (ring_pow l t i)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
       is_eq(concl th) && is_var(rand(concl th)) &&
       fst(dest_var(rand(concl th))) = "d")) THEN
    ASM_SIMP_TAC[FIELD_DIV_MUL_BOTH; RING_DIV; RING_MUL; FIELD_MUL_EQ_0];
    ALL_TAC] THEN
  ASM_CASES_TAC `(d:B) IN valuation_nonunits l w` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `d:B`]
    VALUATION_NONUNITS_UNIT_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) a) (ring_inv l (h a)) = ring_1 l /\
    ring_mul l ((h:A->B) b) (ring_inv l (h b)) = ring_1 l /\
    ring_mul l (d:B) (ring_inv l d) = ring_1 l /\
    (h:A->B) (ring_inv k a) = ring_inv l (h a) /\
    (h:A->B) (ring_inv k b) = ring_inv l (h b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_RINV] THEN
    ASM_SMT_TAC[FIELD_HOMOMORPHISM_INV];
    ALL_TAC] THEN
  DISJ_CASES_TAC(ARITH_RULE `i:num = m \/ i < m \/ m < i`) THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [SUBGOAL_THEN `0 < m - i /\ m - i < n /\ i + (m - i) = m`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `i:num < m` THEN UNDISCH_TAC `m:num < n` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l (ring_pow l (t:B) i) (ring_pow l t (m - i)) =
      ring_pow l t m`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GSYM RING_POW_ADD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `d:B`; `(h:A->B) a`; `(h:A->B) b`;
                   `ring_inv l ((h:A->B) b)`; `ring_pow l (t:B) i`;
                   `ring_inv l (ring_pow l (t:B) i)`;
                   `ring_pow l (t:B) (m - i)`]
      VALUATION_EISENSTEIN_RATIO_LT_LEMMA) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`;
                   `w:B->bool`; `p:A`; `t:B`; `e:B`; `n:num`;
                   `ring_mul k a (ring_inv k b):A`; `d:B`; `m - i:num`]
      VALUATION_EISENSTEIN_UNIT_FREE) THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_INV]);
    SUBGOAL_THEN `0 < i - m /\ i - m < n /\ m + (i - m) = i`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `m:num < i` THEN UNDISCH_TAC `i:num < n` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l (ring_pow l (t:B) m) (ring_pow l t (i - m)) =
      ring_pow l t i`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GSYM RING_POW_ADD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `d:B`; `ring_inv l (d:B)`; `(h:A->B) a`;
                   `ring_inv l ((h:A->B) a)`; `(h:A->B) b`;
                   `ring_pow l (t:B) m`; `ring_inv l (ring_pow l (t:B) m)`;
                   `ring_pow l (t:B) (i - m)`]
      VALUATION_EISENSTEIN_RATIO_GT_LEMMA) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`;
                   `w:B->bool`; `p:A`; `t:B`; `e:B`; `n:num`;
                   `ring_mul k b (ring_inv k a):A`; `ring_inv l (d:B)`;
                   `i - m:num`]
      VALUATION_EISENSTEIN_UNIT_FREE) THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_INV])]);;

(* The coefficients of an element of w: if a sum of terms h(c i) t^i,        *)
(* i < n, lies in w, then every c i lies in v. One term divides all the      *)
(* others (VALUATION_SUBRING_FINITE_MINIMUM), the other quotients are        *)
(* nonunits (VALUATION_EISENSTEIN_RATIO), so the sum is that term times a    *)
(* unit (VALUATION_SUBRING_SUM_DOMINANT).                                    *)
let VALUATION_EISENSTEIN_COEFFICIENTS = prove
 (`!(h:A->B) k l v w p t e n c.
        field_extension (k,l) h /\
        valuation_subring k v /\ valuation_subring l w /\
        (!x. x IN ring_carrier k ==> (h x IN w <=> x IN v)) /\
        p IN v /\
        (!a. a IN valuation_nonunits k v
             ==> ?b. b IN v /\ a = ring_mul k p b) /\
        t IN valuation_nonunits l w /\ ~(t = ring_0 l) /\
        e IN w /\ ~(e IN valuation_nonunits l w) /\
        ring_pow l t n = ring_mul l (h p) e /\
        (!i. i < n ==> c i IN ring_carrier k) /\
        ring_sum l {i | i < n}
          (\i. ring_mul l (h (c i)) (ring_pow l t i)) IN w
        ==> !i. i < n ==> c i IN v`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ext vk vl lo pv pn tn t0 ew en te ck sw" THEN
  USE_THEN "ext" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k /\ (w:B->bool) subring_of l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  ASM_CASES_TAC `!i. i < n ==> (c:num->A) i = ring_0 k` THENL
   [ASM_SMT_TAC[IN_SUBRING_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN w /\ t IN ring_carrier l` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_NONUNITS_IN_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier k ==> ((h:A->B) x = ring_0 l <=> x = ring_0 k)`
  (LABEL_TAC "h0") THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
  (LABEL_TAC "hk") THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_mul l ((h:A->B) (c i)) (ring_pow l t i) IN ring_carrier l /\
            (ring_mul l (h (c i)) (ring_pow l t i) = ring_0 l <=>
             c i = ring_0 k)`
  (LABEL_TAC "tf") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; FIELD_MUL_EQ_0; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`;
     `IMAGE (\i. ring_mul l ((h:A->B) (c i)) (ring_pow l t i))
            {i:num | i < n /\ ~((c:num->A) i = ring_0 k)}`]
    VALUATION_SUBRING_FINITE_MINIMUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMAGE_EQ_EMPTY; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{i:num | i < n}` THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
      SET_TAC[];
      REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_IN_IMAGE; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "min"))) THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) (c (m:num))) (ring_pow l t m) IN ring_carrier l /\
    ~(ring_mul l ((h:A->B) (c (m:num))) (ring_pow l t m) = ring_0 l)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n /\ ~(i = m)
        ==> ring_div l (ring_mul l ((h:A->B) (c i)) (ring_pow l t i))
                       (ring_mul l (h (c m)) (ring_pow l t m)) IN
            valuation_nonunits l w`
  (LABEL_TAC "kk") THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(c:num->A) i = ring_0 k` THENL
     [SUBGOAL_THEN
       `ring_mul l ((h:A->B) (c (i:num))) (ring_pow l t i) = ring_0 l`
      SUBST1_TAC THENL
       [USE_THEN "tf" (MP_TAC o SPEC `i:num`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV] THEN
      FIRST_ASSUM(ACCEPT_TAC o el 2 o CONJUNCTS o
        MATCH_MP VALUATION_NONUNITS_CLAUSES o
        check (free_in `w:B->bool` o concl));
      MATCH_MP_TAC VALUATION_EISENSTEIN_RATIO THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `v:A->bool`; `p:A`; `e:B`; `n:num`] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div l (ring_mul l ((h:A->B) (c (m:num))) (ring_pow l t m))
               (ring_mul l (h (c m)) (ring_pow l t m)) = ring_1 l`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_div] THEN MATCH_MP_TAC FIELD_MUL_RINV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `valuation_nonunits l (w:B->bool)`;
     `{i:num | i < n}`;
     `\i:num. ring_div l (ring_mul l ((h:A->B) (c i)) (ring_pow l t i))
                         (ring_mul l (h (c (m:num))) (ring_pow l t m))`;
     `m:num`] VALUATION_SUBRING_SUM_DOMINANT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[VALUATION_NONUNITS_MAXIMAL_IDEAL; FINITE_NUMSEG_LT;
                 IN_ELIM_THM; IN_SUBRING_1] THEN
    FIRST_ASSUM(ACCEPT_TAC o el 3 o CONJUNCTS o
      MATCH_MP VALUATION_NONUNITS_CLAUSES o
      check (free_in `w:B->bool` o concl));
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uw") (LABEL_TAC "un")) THEN
  ABBREV_TAC
   `u:B = ring_sum l {i:num | i < n}
           (\i. ring_div l (ring_mul l ((h:A->B) (c i)) (ring_pow l t i))
                           (ring_mul l (h (c (m:num))) (ring_pow l t m)))` THEN
  SUBGOAL_THEN
   `ring_sum l {i:num | i < n}
      (\i. ring_mul l ((h:A->B) (c i)) (ring_pow l t i)) =
    ring_mul l (ring_mul l (h (c (m:num))) (ring_pow l t m)) u`
  (LABEL_TAC "yau") THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
       is_eq(concl th) && is_var(rand(concl th)) &&
       fst(dest_var(rand(concl th))) = "u")) THEN
    MP_TAC(ISPECL [`l:B ring`;
       `\i:num. ring_div l (ring_mul l ((h:A->B) (c i)) (ring_pow l t i))
                           (ring_mul l (h (c (m:num))) (ring_pow l t m))`;
       `ring_mul l ((h:A->B) (c (m:num))) (ring_pow l t m)`;
       `{i:num | i < n}`] RING_SUM_LMUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_DIV];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[FIELD_DIV_MUL_BOTH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `u:B`]
    VALUATION_NONUNITS_UNIT_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) (c (m:num))) (ring_pow l t m) IN w`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul l ((h:A->B) (c (m:num))) (ring_pow l t m) =
      ring_mul l
       (ring_sum l {i:num | i < n}
         (\i. ring_mul l ((h:A->B) (c i)) (ring_pow l t i)))
       (ring_inv l u)`
    SUBST1_TAC THENL
     [REMOVE_THEN "yau" SUBST1_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `!r a u iu:B. ring_mul r u iu = ring_1 r
                     ==> a = ring_mul r (ring_mul r a u) iu`)) THEN
      ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
      MATCH_MP_TAC IN_SUBRING_MUL THEN
      USE_THEN "sw" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`;
                 `w:B->bool`; `p:A`; `t:B`; `e:B`; `n:num`;
                 `(c:num->A) i`; `i:num`] VALUATION_EISENSTEIN_TERM_IN) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_SIMP_TAC[] THEN
  ASM_CASES_TAC `i:num = m` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) (c (i:num))) (ring_pow l t i) =
    ring_mul l
     (ring_div l (ring_mul l (h (c i)) (ring_pow l t i))
                 (ring_mul l (h (c (m:num))) (ring_pow l t m)))
     (ring_mul l (h (c m)) (ring_pow l t m))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[FIELD_DIV_MUL_BOTH]; ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`;
     `ring_div l (ring_mul l ((h:A->B) (c (i:num))) (ring_pow l t i))
                 (ring_mul l (h (c (m:num))) (ring_pow l t m))`]
    VALUATION_NONUNITS_IN_SUBRING) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

let VALUATION_EISENSTEIN_GEN_LEMMA = REWRITE_RULE[IMP_IMP] (RING_RULE
 `!r y ha hp hb t tn z e ie:A.
        y = ring_add r ha (ring_mul r t z) /\
        ha = ring_mul r hp hb /\
        ring_mul r t tn = ring_mul r hp e /\
        ring_mul r e ie = ring_1 r
        ==> y = ring_mul r t
                 (ring_add r (ring_mul r tn (ring_mul r ie hb)) z)`);;

(* The main theorem of the section: if moreover l is spanned over k by the   *)
(* t^i, i < n, then every element of w is an element of v plus a multiple    *)
(* of t, and the nonunits of w are t w.                                      *)
let VALUATION_EISENSTEIN_EXTENSION = prove
 (`!(h:A->B) k l v w p t e n.
        field_extension (k,l) h /\
        valuation_subring k v /\ valuation_subring l w /\
        (!x. x IN ring_carrier k ==> (h x IN w <=> x IN v)) /\
        p IN v /\
        (!a. a IN valuation_nonunits k v
             ==> ?b. b IN v /\ a = ring_mul k p b) /\
        t IN valuation_nonunits l w /\ ~(t = ring_0 l) /\
        e IN w /\ ~(e IN valuation_nonunits l w) /\
        ring_pow l t n = ring_mul l (h p) e /\ 0 < n /\
        (!y. y IN ring_carrier l
             ==> ?c. (!i. i < n ==> c i IN ring_carrier k) /\
                     y = ring_sum l {i | i < n}
                           (\i. ring_mul l (h (c i)) (ring_pow l t i)))
        ==> (!y. y IN w
                 ==> ?a z. a IN v /\ z IN w /\
                           y = ring_add l (h a) (ring_mul l t z)) /\
            valuation_nonunits l w = {ring_mul l t x | x IN w}`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ext vk vl lo pv pn tn t0 ew en te n0 sp" THEN
  USE_THEN "ext" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k /\ (w:B->bool) subring_of l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `(v:A->bool) SUBSET ring_carrier k /\
                (w:B->bool) SUBSET ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[SUBRING_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN w /\ t IN ring_carrier l` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_NONUNITS_IN_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
  (LABEL_TAC "hk") THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN v ==> (h:A->B) x IN w` (LABEL_TAC "hv") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "lo" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "sp" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->A`
     (CONJUNCTS_THEN2 (LABEL_TAC "ck") SUBST_ALL_TAC)) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`;
                   `w:B->bool`; `p:A`; `t:B`; `e:B`; `n:num`; `c:num->A`]
      VALUATION_EISENSTEIN_COEFFICIENTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cv")] THEN
    EXISTS_TAC `(c:num->A) 0` THEN
    EXISTS_TAC
     `ring_sum l ({i:num | i < n} DELETE 0)
       (\i. ring_mul l ((h:A->B) (c i)) (ring_pow l t (i - 1)))` THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_SUM THEN
      ASM_REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum l ({i:num | i < n} DELETE 0)
        (\i. ring_mul l ((h:A->B) (c i)) (ring_pow l t i)) =
      ring_sub l
       (ring_sum l {i:num | i < n}
         (\i. ring_mul l ((h:A->B) (c i)) (ring_pow l t i)))
       (h (c 0))`
    (LABEL_TAC "e2") THENL
     [MP_TAC(ISPECL [`l:B ring`;
         `\i:num. ring_mul l ((h:A->B) (c i)) (ring_pow l t i)`;
         `{i:num | i < n}`; `0`] RING_SUM_DELETE) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; ring_pow; RING_MUL_RID;
                   RING_1; RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum l ({i:num | i < n} DELETE 0)
        (\i. ring_mul l ((h:A->B) (c i)) (ring_pow l t i)) =
      ring_mul l t
       (ring_sum l ({i:num | i < n} DELETE 0)
         (\i. ring_mul l ((h:A->B) (c i)) (ring_pow l t (i - 1))))`
    (LABEL_TAC "e3") THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum l ({i:num | i < n} DELETE 0)
         (\i. ring_mul l t
               (ring_mul l ((h:A->B) (c i)) (ring_pow l t (i - 1))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `ring_pow l (t:B) i = ring_mul l t (ring_pow l t (i - 1))`
        SUBST1_TAC THENL
         [UNDISCH_TAC `~(i = 0)` THEN SPEC_TAC(`i:num`,`i:num`) THEN
          INDUCT_TAC THEN REWRITE_TAC[ring_pow; SUC_SUB1];
          ALL_TAC] THEN
        MATCH_MP_TAC(RING_RULE
         `!r hc t tj:B. ring_mul r hc (ring_mul r t tj) =
                        ring_mul r t (ring_mul r hc tj)`) THEN
        ASM_SIMP_TAC[RING_POW];
        MP_TAC(ISPECL [`l:B ring`;
           `\i:num. ring_mul l ((h:A->B) (c i)) (ring_pow l t (i - 1))`;
           `t:B`; `{i:num | i < n} DELETE 0`] RING_SUM_LMUL) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[FINITE_DELETE; FINITE_NUMSEG_LT; IN_DELETE;
                        IN_ELIM_THM] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        ASM_SIMP_TAC[RING_MUL; RING_POW]];
      ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `!r s a d:B. d = ring_sub r s a ==> s = ring_add r a d`)) THEN
    ASM_SIMP_TAC[RING_SUM; RING_MUL] THEN
    REMOVE_THEN "e3" (SUBST1_TAC o SYM) THEN USE_THEN "e2" ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "cc")] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:B` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(X_CHOOSE_THEN `x:B`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `x:B`; `t:B`]
      VALUATION_NONUNITS_MUL_IN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(y:B) IN w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `y:B`]
      VALUATION_NONUNITS_IN_SUBRING) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  USE_THEN "cc" (MP_TAC o SPEC `y:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `z:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     SUBST_ALL_TAC)))) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (z:B) IN ring_carrier l /\
                (e:B) IN ring_carrier l /\ (p:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `z:B`; `t:B`]
    VALUATION_NONUNITS_MUL_IN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN `(h:A->B) a IN valuation_nonunits l w` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(h:A->B) a =
      ring_sub l (ring_add l (h a) (ring_mul l t z)) (ring_mul l t z)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r ha d:B. ha = ring_sub r (ring_add r ha d) d`) THEN
      ASM_SIMP_TAC[RING_MUL];
      MATCH_MP_TAC VALUATION_NONUNITS_SUB THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN valuation_nonunits k v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `l:B ring`; `w:B->bool`;
                   `h:A->B`; `a:A`] VALUATION_NONUNITS_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "pn" (MP_TAC o SPEC `a:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `e:B`]
    VALUATION_NONUNITS_UNIT_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:A->B) (ring_mul k p b) = ring_mul l (h p) (h b)`
  (LABEL_TAC "hab") THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (t:B) (ring_pow l t (n - 1)) = ring_mul l ((h:A->B) p) e`
  (LABEL_TAC "tt") THENL
   [REMOVE_THEN "te" (SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `0 < n` THEN SPEC_TAC(`n:num`,`n:num`) THEN
    INDUCT_TAC THEN REWRITE_TAC[ring_pow; SUC_SUB1; LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l (e:B) (ring_inv l e) = ring_1 l` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC
   `ring_add l (ring_mul l (ring_pow l (t:B) (n - 1))
                           (ring_mul l (ring_inv l e) ((h:A->B) b))) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_POW] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`;
     `ring_add l ((h:A->B) (ring_mul k p b)) (ring_mul l t z)`;
     `(h:A->B) (ring_mul k p b)`; `(h:A->B) p`;
     `(h:A->B) b`; `t:B`; `ring_pow l (t:B) (n - 1)`; `z:B`;
     `e:B`; `ring_inv l (e:B)`]
    VALUATION_EISENSTEIN_GEN_LEMMA) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_INV; RING_ADD; RING_MUL];
    DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* Section 3. The extension of a residue map: if every element of w is       *)
(* congruent to an element of v modulo the nonunits of w, a residue map      *)
(* of (k,v) extends to one of (l,w) into the same field.                     *)
(* ========================================================================= *)

let VALUATION_RESIDUE_MAP_EXTEND = prove
 (`!(h:A->B) k l v w (kf:C ring) pr.
        field_extension (k,l) h /\
        valuation_subring k v /\ valuation_subring l w /\
        (!x. x IN ring_carrier k ==> (h x IN w <=> x IN v)) /\
        valuation_residue_map (k,v) (kf,pr) /\
        (!y. y IN w
             ==> ?a. a IN v /\
                     ring_sub l y (h a) IN valuation_nonunits l w)
        ==> ?pr2. valuation_residue_map (l,w) (kf,pr2) /\
                  (!a. a IN v ==> pr2 (h a) = pr a)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ext vk vl lo rm cg" THEN
  USE_THEN "ext" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k /\ (w:B->bool) subring_of l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `(!x:A. x IN v ==> x IN ring_carrier k) /\
                (!y:B. y IN w ==> y IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
  (LABEL_TAC "hk") THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN v ==> (h:A->B) x IN w` (LABEL_TAC "hv") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "lo" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `kf:C ring`; `pr:A->C`]
    VALUATION_RESIDUE_MAP_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i (CONJUNCTS th)))
     ["fkf",0; "p0",1; "p1",2; "pc",3; "pneg",4; "padd",5; "pmul",6;
      "pker",7]) THEN
  FIRST_ASSUM(fun th ->
    if not(free_in `w:B->bool` (concl th)) then failwith "" else
    let cs = CONJUNCTS(MATCH_MP VALUATION_NONUNITS_CLAUSES th) in
    LABEL_TAC "n0" (el 2 cs)) THEN
  ABBREV_TAC
   `pr2 = \y:B. (pr:A->C)
            (@a. a IN v /\
                 ring_sub l y ((h:A->B) a) IN valuation_nonunits l w)` THEN
  EXISTS_TAC `pr2:B->C` THEN
  SUBGOAL_THEN
   `!y a. y IN w /\ a IN v /\
          ring_sub l y ((h:A->B) a) IN valuation_nonunits l w
          ==> (pr2:B->C) y = pr a`
  (LABEL_TAC "key") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "pr2" THEN
    ABBREV_TAC
     `a' = @a:A. a IN v /\
                 ring_sub l y ((h:A->B) a) IN valuation_nonunits l w` THEN
    SUBGOAL_THEN
     `(a':A) IN v /\ ring_sub l y ((h:A->B) a') IN valuation_nonunits l w`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "a'" THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `a:A` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub k a a' IN valuation_nonunits k (v:A->bool)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `l:B ring`; `w:B->bool`;
                     `h:A->B`; `ring_sub k a a':A`]
        VALUATION_NONUNITS_MONOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[IN_SUBRING_SUB]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      SUBGOAL_THEN
       `(h:A->B) (ring_sub k a a') =
        ring_sub l (ring_sub l y (h a')) (ring_sub l y (h a))`
      SUBST1_TAC THENL
       [FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
        MATCH_MP_TAC(RING_RULE
         `!r y b b':B. ring_sub r b b' =
                       ring_sub r (ring_sub r y b') (ring_sub r y b)`) THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC VALUATION_NONUNITS_SUB THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "pker" (MP_TAC o SPEC `ring_sub k a a':A`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_SUB]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "fz")] THEN
    MP_TAC(ISPECL [`kf:C ring`; `(pr:A->C) a`; `(pr:A->C) a'`]
      RING_SUB_EQ_0) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN(ACCEPT_TAC o SYM)] THEN
    REMOVE_THEN "fz" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    REWRITE_TAC[ring_sub] THEN ASM_SIMP_TAC[IN_SUBRING_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN w
        ==> ?a. a IN v /\
                ring_sub l y ((h:A->B) a) IN valuation_nonunits l w /\
                (pr2:B->C) y = pr a`
  (LABEL_TAC "wit") THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "cg" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "key" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a:A. a IN v ==> (pr2:B->C) ((h:A->B) a) = pr a`
  (LABEL_TAC "f8") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN USE_THEN "key" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(pr2:B->C) (ring_0 l) = ring_0 kf /\ (pr2:B->C) (ring_1 l) = ring_1 kf`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_0) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN w ==> (pr2:B->C) y IN ring_carrier kf`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "wit" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN w ==> (pr2:B->C) (ring_neg l y) = ring_neg kf (pr2 y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "wit" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(pr2:B->C) (ring_neg l y) = pr (ring_neg k (a:A))`
    SUBST1_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    USE_THEN "key" MATCH_MP_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[IN_SUBRING_NEG; MATCH_MP RING_HOMOMORPHISM_NEG th]) THEN
    SUBGOAL_THEN
     `ring_sub l (ring_neg l y) (ring_neg l ((h:A->B) a)) =
      ring_sub l (ring_0 l) (ring_sub l y (h a))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r y b:B. ring_sub r (ring_neg r y) (ring_neg r b) =
                  ring_sub r (ring_0 r) (ring_sub r y b)`) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC VALUATION_NONUNITS_SUB THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y1 y2:B. y1 IN w /\ y2 IN w
              ==> (pr2:B->C) (ring_add l y1 y2) =
                  ring_add kf (pr2 y1) (pr2 y2)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y1:B`; `y2:B`] THEN STRIP_TAC THEN
    USE_THEN "wit" (MP_TAC o SPEC `y1:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a1:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "wit" (MP_TAC o SPEC `y2:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a2:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(pr2:B->C) (ring_add l y1 y2) = pr (ring_add k (a1:A) a2)`
    SUBST1_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    USE_THEN "key" MATCH_MP_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[IN_SUBRING_ADD; MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
    SUBGOAL_THEN
     `ring_sub l (ring_add l y1 y2)
                 (ring_add l ((h:A->B) a1) (h a2)) =
      ring_add l (ring_sub l y1 (h a1)) (ring_sub l y2 (h a2))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r y1 y2 b1 b2:B.
            ring_sub r (ring_add r y1 y2) (ring_add r b1 b2) =
            ring_add r (ring_sub r y1 b1) (ring_sub r y2 b2)`) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC VALUATION_NONUNITS_ADD THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y1 y2:B. y1 IN w /\ y2 IN w
              ==> (pr2:B->C) (ring_mul l y1 y2) =
                  ring_mul kf (pr2 y1) (pr2 y2)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y1:B`; `y2:B`] THEN STRIP_TAC THEN
    USE_THEN "wit" (MP_TAC o SPEC `y1:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a1:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "wit" (MP_TAC o SPEC `y2:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a2:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(pr2:B->C) (ring_mul l y1 y2) = pr (ring_mul k (a1:A) a2)`
    SUBST1_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    USE_THEN "key" MATCH_MP_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[IN_SUBRING_MUL; MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    SUBGOAL_THEN
     `ring_sub l (ring_mul l y1 y2)
                 (ring_mul l ((h:A->B) a1) (h a2)) =
      ring_add l (ring_mul l y1 (ring_sub l y2 (h a2)))
                 (ring_mul l (h a2) (ring_sub l y1 (h a1)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r y1 y2 b1 b2:B.
            ring_sub r (ring_mul r y1 y2) (ring_mul r b1 b2) =
            ring_add r (ring_mul r y1 (ring_sub r y2 b2))
                       (ring_mul r b2 (ring_sub r y1 b1))`) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC VALUATION_NONUNITS_ADD THEN
      ASM_SIMP_TAC[VALUATION_NONUNITS_MUL_IN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN w
          ==> ((pr2:B->C) y = ring_0 kf <=> y IN valuation_nonunits l w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "wit" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    TRANS_TAC EQ_TRANS `(a:A) IN valuation_nonunits k v` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(h:A->B) a IN valuation_nonunits l w` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC VALUATION_NONUNITS_MONOMORPHIC_IMAGE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN `y:B = ring_add l (ring_sub l y ((h:A->B) a)) (h a)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `!r y b:B. y = ring_add r (ring_sub r y b) b`) THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC VALUATION_NONUNITS_ADD THEN ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `(h:A->B) a = ring_sub l y (ring_sub l y (h a))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `!r y b:B. b = ring_sub r y (ring_sub r y b)`) THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC VALUATION_NONUNITS_SUB THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[valuation_residue_map; ring_homomorphism;
               CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE]);;

(* ========================================================================= *)
(* Section 4. The zeta-base.                                                 *)
(* ========================================================================= *)

(* A field whose characteristic does not divide n has an extension with an  *)
(* element of order n (the statement and proof of a lemma of the file        *)
(* FLT/modcurve_jqprimeadjoin.ml, repeated here so that this file            *)
(* needs the valuation files only).                                          *)
let ROOT_OF_UNITY_FIELD_EXTENSION_EXISTS = prove
 (`!(k:A ring) n.
        field k /\ ~(n = 0) /\ ~(ring_char k divides n)
        ==> ?(l:(A#num)ring) (h:A->A#num) z.
              field_extension(k,l) h /\ z IN ring_carrier l /\
              ring_order l z = n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[algebraic_extension] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(A#num)ring`
   (X_CHOOSE_THEN `h:A->A#num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`l:(A#num)ring`; `h:A->A#num`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_char(l:(A#num)ring) = ring_char(k:A ring)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE; field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:(A#num)ring`; `n:num`]
    PRIMITIVE_ROOT_OF_UNITY_EXISTS) THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[FIELD_IMP_INTEGRAL_DOMAIN; field_extension];
    MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_POLY_SPLITS THEN
    ASM_REWRITE_TAC[INST_TYPE [`:1`,`:V`] POLY_CLAUSES] THEN
    MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_1] THEN
    MATCH_MP_TAC RING_POW THEN REWRITE_TAC[POLY_VAR; IN_UNIV]]);;

(* The value at x of the sum of the (1 - X)^i, i < n.                        *)
let POLY_EXTEND_GEOMETRIC_ONE_SUB = prove
 (`!(h:A->B) k l x n.
        ring_homomorphism (k,l) h /\ x IN ring_carrier l
        ==> poly_extend (k,l) h (\v:1. x)
             (ring_sum (poly_ring k (:1)) {i | i < n}
               (\i. ring_pow (poly_ring k (:1))
                     (ring_sub (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
                               (poly_var k one)) i)) =
            ring_sum l {i | i < n}
              (\i. ring_pow l (ring_sub l (ring_1 l) x) i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `(:1)`; `h:A->B`; `\v:1. (x:B)`]
    RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "phi") THEN
  SUBGOAL_THEN
   `poly_var k one IN ring_carrier(poly_ring (k:A ring) (:1))`
  ASSUME_TAC THENL [REWRITE_TAC[POLY_VAR; IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
             (poly_var k one) IN ring_carrier(poly_ring (k:A ring) (:1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_1]; ALL_TAC] THEN
  USE_THEN "phi" (fun th -> MP_TAC(ISPECL
   [`\i:num. ring_pow (poly_ring (k:A ring) (:1))
               (ring_sub (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
                         (poly_var k one)) i`;
    `{i:num | i < n}`] (MATCH_MP RING_HOMOMORPHISM_SUM th))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_POW]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  USE_THEN "phi" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
                 MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_1 th; RING_1; POLY_EXTEND_VAR]));;

(* For z of prime order q in an extension l of k: 1 - z is a root of a       *)
(* nonzero polynomial over k of degree at most q - 1.                        *)
let PRIME_ROOT_ONE_SUB_POLY = prove
 (`!(h:A->B) k l z q.
        field_extension (k,l) h /\ z IN ring_carrier l /\
        ring_order l z = q /\ prime q
        ==> ?p. p IN ring_carrier(poly_ring k (:1)) /\
                ~(p = ring_0(poly_ring k (:1))) /\
                poly_deg k p <= q - 1 /\
                poly_extend (k,l) h (\v:1. ring_sub l (ring_1 l) z) p =
                ring_0 l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `0 < q /\ ~(q = 1)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `2 <= q` THEN ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC
   `ring_sum (poly_ring (k:A ring) (:1)) {i | i < q}
      (\i. ring_pow (poly_ring k (:1))
            (ring_sub (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
                      (poly_var k one)) i)` THEN
  REWRITE_TAC[RING_SUM] THEN REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC I [TAUT `~p <=> (p ==> F)`] THEN
    DISCH_THEN(MP_TAC o AP_TERM
     `poly_extend (k:A ring,l:B ring) h (\v:1. ring_1 l)`) THEN
    ASM_SIMP_TAC[POLY_EXTEND_GEOMETRIC_ONE_SUB; RING_1; RING_SUB_REFL;
                 RING_POW_ZERO; RING_SUM_DELTA; IN_ELIM_THM;
                 GSYM(el 1 (CONJUNCTS POLY_CLAUSES)); POLY_EXTEND_0;
                 FIELD_NONTRIVIAL];
    MATCH_MP_TAC POLY_DEG_RING_SUM_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [SIMP_TAC[RING_POW; RING_SUB; RING_1; POLY_VAR; IN_UNIV]; ALL_TAC] THEN
    REWRITE_TAC[GSYM POLY_CLAUSES] THEN
    TRANS_TAC LE_TRANS
     `i * poly_deg k (poly_sub k (poly_1 k) (poly_var (k:A ring) one))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC POLY_DEG_POW_LE THEN
      SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_1; RING_POLYNOMIAL_VAR];
      ALL_TAC] THEN
    TRANS_TAC LE_TRANS `i * 1` THEN CONJ_TAC THENL
     [REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
      TRANS_TAC LE_TRANS
       `MAX (poly_deg k (poly_1 (k:A ring):(1->num)->A))
            (poly_deg k (poly_var (k:A ring) one))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC POLY_DEG_SUB_LE THEN
        REWRITE_TAC[RING_POLYNOMIAL_1; RING_POLYNOMIAL_VAR];
        REWRITE_TAC[POLY_DEG_1; POLY_DEG_VAR] THEN ARITH_TAC];
      REWRITE_TAC[MULT_CLAUSES] THEN UNDISCH_TAC `i:num < q` THEN ARITH_TAC];
    ASM_SIMP_TAC[POLY_EXTEND_GEOMETRIC_ONE_SUB; RING_SUB; RING_1] THEN
    SUBGOAL_THEN `ring_sub l (ring_1 l) (ring_sub l (ring_1 l) z):B = z`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r z:B. ring_sub r (ring_1 r) (ring_sub r (ring_1 r) z) = z`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_POW_ROOT_OF_UNITY THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW_EQ_1; DIVIDES_REFL] THEN
    MP_TAC(ISPECL [`l:B ring`; `z:B`] RING_ORDER_EQ_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[]]);;

(* The zeta-base of a base at q: k2 = k(zt) for a primitive q-th root of     *)
(* unity zt, w2 a valuation ring of k2 over w. Then 1 - zt generates the     *)
(* nonunits of w2, w2 is a discrete valuation ring, and the residue map of   *)
(* (k,w) extends to (k2,w2) with the same target.                            *)
let GAUSS_ZETA_BASE_EXISTS = prove
 (`!(k:A ring) w q (kf:C ring) pr.
        prime q /\ gauss_base (k,w) (ring_of_num k q) /\
        valuation_residue_map (k,w) (kf,pr)
        ==> ?(k2:(A#num)ring) (f:A->A#num) zt w2 pr2.
                field_extension (k,k2) f /\
                zt IN ring_carrier k2 /\ ring_order k2 zt = q /\ zt IN w2 /\
                gauss_base (k2,w2) (ring_sub k2 (ring_1 k2) zt) /\
                (!x. x IN ring_carrier k ==> (f x IN w2 <=> x IN w)) /\
                valuation_residue_map (k2,w2) (kf,pr2) /\
                (!a. a IN w ==> pr2 (f a) = pr a)`,
  REPEAT GEN_TAC THEN INTRO_TAC "pq gb rm" THEN
  USE_THEN "gb" (fun th ->
    MAP_EVERY ASSUME_TAC
     (map (fun i -> el i (CONJUNCTS(GEN_REWRITE_RULE I [gauss_base] th)))
          [0;1;2;3;4])) THEN
  SUBGOAL_THEN `(w:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a:A. a IN valuation_nonunits k w
           ==> ?b. b IN w /\ a = ring_mul k (ring_of_num k q) b) /\
    ring_of_num k q IN valuation_nonunits k (w:A->bool)`
  (CONJUNCTS_THEN2 (LABEL_TAC "pn") ASSUME_TAC) THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `a:A` THEN
      USE_THEN "gb" (SUBST1_TAC o el 5 o CONJUNCTS o
        GEN_REWRITE_RULE I [gauss_base]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      USE_THEN "gb" (SUBST1_TAC o el 5 o CONJUNCTS o
        GEN_REWRITE_RULE I [gauss_base]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `ring_1 k:A` THEN
      ASM_SIMP_TAC[IN_SUBRING_1; RING_MUL_RID; RING_OF_NUM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`]
    ROOT_OF_UNITY_FIELD_EXTENSION_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l0:(A#num)ring` (X_CHOOSE_THEN `f:A->A#num`
   (X_CHOOSE_THEN `zt:A#num` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC `t:A#num = ring_sub l0 (ring_1 l0) zt` THEN
  SUBGOAL_THEN `(t:A#num) IN ring_carrier l0` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A->A#num`; `k:A ring`; `l0:(A#num)ring`; `zt:A#num`;
                 `q:num`] PRIME_ROOT_ONE_SUB_POLY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `algebraic_over (k,l0) (f:A->A#num) t` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[algebraic_over] THEN EXISTS_TAC `p:(1->num)->A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A->A#num`; `k:A ring`; `l0:(A#num)ring`; `t:A#num`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A->A#num`; `k:A ring`; `l0:(A#num)ring`;
                 `p:(1->num)->A`; `t:A#num`]
    RING_SIMPLE_ALGEBRAIC_EXTENSION_SPAN) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `k2 = subfield_generated l0
           ((t:A#num) INSERT IMAGE (f:A->A#num) (ring_carrier k))` THEN
  DISCH_THEN(LABEL_TAC "span") THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "sg" (el 0 cs) THEN ASSUME_TAC(el 1 cs) THEN
    ASSUME_TAC(el 2 cs)) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier k2
        ==> y IN ring_span (k,l0) (f:A->A#num)
                   {ring_pow l0 (t:A#num) n | n < poly_deg k (p:(1->num)->A)}`
  (LABEL_TAC "sp0") THENL
   [REMOVE_THEN "span" (SUBST1_TAC o SYM) THEN
    REMOVE_THEN "sg" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  REMOVE_THEN "span" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `ring_0 k2 = ring_0 l0 /\ ring_1 k2 = ring_1 l0 /\
    ring_neg k2 = ring_neg l0 /\ ring_add k2 = ring_add l0 /\
    ring_mul k2 = ring_mul l0 /\ ring_pow k2 = ring_pow (l0:(A#num)ring)`
  (LABEL_TAC "ops") THENL
   [EXPAND_TAC "k2" THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
                CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(zt:A#num) IN ring_carrier k2` ASSUME_TAC THENL
   [SUBGOAL_THEN `zt:A#num = ring_sub k2 (ring_1 k2) t` SUBST1_TAC THENL
     [REWRITE_TAC[ring_sub] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM ring_sub] THEN EXPAND_TAC "t" THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC(RING_RULE
       `!r z:B. ring_sub r (ring_1 r) (ring_sub r (ring_1 r) z) = z`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_1] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k2 (ring_1 k2) (zt:A#num) = t` ASSUME_TAC THENL
   [REWRITE_TAC[ring_sub] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM ring_sub] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_order k2 (zt:A#num) = q` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l0:(A#num)ring`;
                   `(t:A#num) INSERT IMAGE (f:A->A#num) (ring_carrier k)`;
                   `zt:A#num`] RING_ORDER_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "sg" (K ALL_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN
   `field k2 /\ ring_monomorphism (k,k2) (f:A->A#num) /\
    ring_homomorphism (k,k2) f`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier k ==> (f:A->A#num) x IN ring_carrier k2`
  (LABEL_TAC "fk") THENL
   [MP_TAC(ISPECL [`k:A ring`; `k2:(A#num)ring`; `f:A->A#num`]
      ring_homomorphism) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier k2
        ==> ?c. (!i. i < q - 1 ==> c i IN ring_carrier k) /\
                y = ring_sum k2 {i | i < q - 1}
                      (\i. ring_mul k2 ((f:A->A#num) (c i))
                                       (ring_pow k2 t i))`
  (LABEL_TAC "sp") THENL
   [X_GEN_TAC `y:A#num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_span (k,l0) (f:A->A#num)
        {ring_pow l0 (t:A#num) n | n < poly_deg k (p:(1->num)->A)} SUBSET
      ring_span (k,l0) f (IMAGE (\i. ring_pow l0 t i) {i | i < q - 1})`
    MP_TAC THENL
     [MATCH_MP_TAC RING_SPAN_MONO THEN
      REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:A#num` THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `j < poly_deg k (p:(1->num)->A)` THEN
      UNDISCH_TAC `poly_deg k (p:(1->num)->A) <= q - 1` THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `y:A#num`) THEN
    ANTS_TAC THENL
     [USE_THEN "sp0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A->A#num`; `k:A ring`; `l0:(A#num)ring`;
                   `\i:num. ring_pow l0 (t:A#num) i`; `{i:num | i < q - 1}`]
      RING_SPAN_FINITE_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_POW]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num->A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`l0:(A#num)ring`;
       `(t:A#num) INSERT IMAGE (f:A->A#num) (ring_carrier k)`;
       `{i:num | i < q - 1}`;
       `\i:num. ring_mul l0 ((f:A->A#num) (c i)) (ring_pow l0 t i)`]
      RING_SUM_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k2:(A#num)ring`; `(f:A->A#num) (c (i:num))`;
                   `ring_pow k2 (t:A#num) i`] RING_MUL) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  REMOVE_THEN "ops" (K ALL_TAC) THEN
  REMOVE_THEN "sp0" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`f:A->A#num`; `k:A ring`; `k2:(A#num)ring`; `w:A->bool`;
                 `valuation_nonunits k (w:A->bool)`]
    VALUATION_SUBRING_EXTENSION) THEN
  ASM_SIMP_TAC[VALUATION_NONUNITS_MAXIMAL_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `w2:A#num->bool`
   (X_CHOOSE_THEN `n2:A#num->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "lo") (K ALL_TAC)))))) THEN
  SUBGOAL_THEN `DVR(subring_generated k2 (w2:A#num->bool))` ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_FINITE_EXTENSION_DVR THEN
    MAP_EVERY EXISTS_TAC [`f:A->A#num`; `k:A ring`; `w:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w2:A#num->bool) subring_of k2` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `(!x:A. x IN w ==> x IN ring_carrier k) /\
                (!y:A#num. y IN w2 ==> y IN ring_carrier k2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(zt:A#num) IN w2` ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_POW_IN THEN
    MAP_EVERY EXISTS_TAC [`k2:(A#num)ring`; `q:num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow k2 (zt:A#num) q = ring_1 k2` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ASM_SIMP_TAC[IN_SUBRING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A#num) IN w2` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k2:(A#num)ring`; `w2:A#num->bool`; `ring_1 k2:A#num`;
                   `zt:A#num`] IN_SUBRING_SUB) THEN
    ASM_SIMP_TAC[IN_SUBRING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_associates (subring_generated k2 (w2:A#num->bool))
      (ring_pow k2 (t:A#num) (q - 1)) (ring_of_num k2 q)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`subring_generated k2 (w2:A#num->bool)`; `zt:A#num`;
                   `q:num`; `1`] RING_ASSOCIATES_PRIME_POWER_ORDER) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED; FIELD_IMP_INTEGRAL_DOMAIN;
                 CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_ORDER_SUBRING_GENERATED; EXP_1; PHI_PRIME; ARITH_EQ;
                 RING_POW_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED;
                 ring_sub; CONJUNCT2 SUBRING_GENERATED] THEN
    REWRITE_TAC[GSYM ring_sub] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[ring_associates]) THEN
  DISCH_THEN(MP_TAC o (fun th -> CONJ (CONJUNCT2 th) (CONJUNCT1 th))) THEN
  REWRITE_TAC[GSYM ring_associates] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_ASSOCIATES; INTEGRAL_DOMAIN_SUBRING_GENERATED;
               FIELD_IMP_INTEGRAL_DOMAIN; VALUATION_NONUNITS_RING_UNIT;
               CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A#num`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "tq")) o
    CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_pow k2 (t:A#num) (q - 1) =
    ring_mul k2 ((f:A->A#num) (ring_of_num k q)) u`
  (LABEL_TAC "te") THENL
   [MP_TAC(ISPECL [`k:A ring`; `k2:(A#num)ring`; `f:A->A#num`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "tq" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `(f:A->A#num) (ring_of_num k q) IN valuation_nonunits k2 w2`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `k2:(A#num)ring`;
                   `w2:A#num->bool`; `f:A->A#num`; `ring_of_num k q:A`]
      VALUATION_NONUNITS_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A#num) IN valuation_nonunits k2 w2` ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_NONUNITS_OF_POW THEN EXISTS_TAC `q - 1` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k2:(A#num)ring`; `w2:A#num->bool`; `u:A#num`;
                   `(f:A->A#num) (ring_of_num k q)`]
      VALUATION_NONUNITS_MUL_IN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(t:A#num = ring_0 k2)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k2:(A#num)ring`; `ring_1 k2:A#num`; `zt:A#num`]
      RING_SUB_EQ_0) THEN
    ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN(MP_TAC o SYM) THEN
    MP_TAC(ISPECL [`k2:(A#num)ring`; `zt:A#num`] RING_ORDER_EQ_1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SMT_TAC[PRIME_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A->A#num`; `k:A ring`; `k2:(A#num)ring`; `w:A->bool`;
                 `w2:A#num->bool`; `ring_of_num k q:A`; `t:A#num`; `u:A#num`;
                 `q - 1`] VALUATION_EISENSTEIN_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cg2") MP_TAC) THEN
  MP_TAC(ISPECL [`f:A->A#num`; `k:A ring`; `k2:(A#num)ring`; `w:A->bool`;
                 `w2:A#num->bool`; `kf:C ring`; `pr:A->C`]
    VALUATION_RESIDUE_MAP_EXTEND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A#num` THEN DISCH_TAC THEN
    USE_THEN "cg2" (MP_TAC o SPEC `y:A#num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `z:A#num`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       SUBST1_TAC)))) THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub k2 (ring_add k2 ((f:A->A#num) a) (ring_mul k2 t z)) (f a) =
      ring_mul k2 t z`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r a d:B. ring_sub r (ring_add r a d) a = d`) THEN
      ASM_SIMP_TAC[RING_MUL];
      MP_TAC(ISPECL [`k2:(A#num)ring`; `w2:A#num->bool`; `z:A#num`;
                     `t:A#num`] VALUATION_NONUNITS_MUL_IN) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pr2:A#num->C` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(LABEL_TAC "nu2") THEN
  MAP_EVERY EXISTS_TAC
   [`k2:(A#num)ring`; `f:A->A#num`; `zt:A#num`; `w2:A#num->bool`;
    `pr2:A#num->C`] THEN
  ASM_REWRITE_TAC[gauss_base] THEN
  MP_TAC(ISPECL [`k:A ring`; `k2:(A#num)ring`; `f:A->A#num`]
    RING_CHAR_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ========================================================================= *)
(* Section 5. The cyclotomic setting inside a zeta-base.                     *)
(* ========================================================================= *)

(* The trace of a valuation ring on a generated subfield, and its nonunits.  *)
let VALUATION_SUBRING_SUBFIELD_GENERATED = prove
 (`!(k:A ring) w s.
        valuation_subring k w
        ==> valuation_subring (subfield_generated k s)
              (w INTER ring_carrier(subfield_generated k s)) /\
            (!z. z IN ring_carrier(subfield_generated k s)
                 ==> (z IN valuation_nonunits (subfield_generated k s)
                             (w INTER ring_carrier(subfield_generated k s)) <=>
                      z IN valuation_nonunits k w))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
   [valuation_subring]) THEN
  SUBGOAL_THEN `field(subfield_generated k (s:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k (s:A->bool)`; `k:A ring`;
                   `w:A->bool`; `valuation_nonunits k (w:A->bool)`]
      VALUATION_SUBRING_PREIMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED;
                 VALUATION_NONUNITS_MAXIMAL_IDEAL] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; I_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:A` THEN DISCH_TAC THEN
  REWRITE_TAC[valuation_nonunits; IN_ELIM_THM; IN_INTER;
              CONJUNCT2 SUBFIELD_GENERATED] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `z:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->bool`; `z:A`]
    RING_INV_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subfield_generated k (s:A->bool)`; `z:A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* The trace of a base on a generated subfield that contains the             *)
(* uniformizer is a base with the same uniformizer.                          *)
let GAUSS_BASE_SUBFIELD_GENERATED = prove
 (`!(k:A ring) w t s.
        gauss_base (k,w) t /\ t IN ring_carrier(subfield_generated k s)
        ==> gauss_base (subfield_generated k s,
                        w INTER ring_carrier(subfield_generated k s)) t`,
  REPEAT GEN_TAC THEN INTRO_TAC "gb tl" THEN
  USE_THEN "gb" (fun th ->
    MAP_EVERY ASSUME_TAC
     (map (fun i -> el i (CONJUNCTS(GEN_REWRITE_RULE I [gauss_base] th)))
          [0;1;2;3;4])) THEN
  USE_THEN "gb" (ASSUME_TAC o MATCH_MP GAUSS_BASE_UNIFORMIZER_NONZERO) THEN
  SUBGOAL_THEN `(w:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN w ==> x IN ring_carrier k` (LABEL_TAC "wk") THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a:A. a IN valuation_nonunits k w
           ==> ?b. b IN w /\ a = ring_mul k t b) /\
    t IN valuation_nonunits k (w:A->bool)`
  (CONJUNCTS_THEN2 (LABEL_TAC "pn") ASSUME_TAC) THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `a:A` THEN
      USE_THEN "gb" (SUBST1_TAC o el 5 o CONJUNCTS o
        GEN_REWRITE_RULE I [gauss_base]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      USE_THEN "gb" (SUBST1_TAC o el 5 o CONJUNCTS o
        GEN_REWRITE_RULE I [gauss_base]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `ring_1 k:A` THEN
      ASM_SIMP_TAC[IN_SUBRING_1; RING_MUL_RID]];
    ALL_TAC] THEN
  ABBREV_TAC `lz = subfield_generated k (s:A->bool)` THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `s:A->bool`]
    VALUATION_SUBRING_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nul")) THEN
  SUBGOAL_THEN
   `field(lz:A ring) /\ (w INTER ring_carrier lz:A->bool) subring_of lz`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 lz:A = ring_0 k /\ ring_1 lz:A = ring_1 k /\
    ring_mul lz:A->A->A = ring_mul k /\ ring_pow lz:A->num->A = ring_pow k`
  (LABEL_TAC "ops") THENL
   [EXPAND_TAC "lz" THEN
    REWRITE_TAC[SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y:A. x IN ring_carrier lz /\ y IN ring_carrier lz
             ==> ring_mul k x y IN ring_carrier lz) /\
    (!(x:A) n. x IN ring_carrier lz ==> ring_pow k x n IN ring_carrier lz) /\
    (!x:A. x IN ring_carrier lz /\ ~(x = ring_0 k)
           ==> ring_inv k x IN ring_carrier lz)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`lz:A ring`; `x:A`; `y:A`] RING_MUL) THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`lz:A ring`; `x:A`; `n:num`] RING_POW) THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `s:A->bool`; `x:A`]
        RING_INV_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_INV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:A) IN ring_carrier k /\
    t IN valuation_nonunits lz (w INTER ring_carrier lz)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d:A. d IN valuation_nonunits lz (w INTER ring_carrier lz)
          ==> ?e. e IN w INTER ring_carrier lz /\ d = ring_mul k t e`
  (LABEL_TAC "dv") THENL
   [X_GEN_TAC `d:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`lz:A ring`; `w INTER ring_carrier lz:A->bool`; `d:A`]
      VALUATION_NONUNITS_IN_SUBRING) THEN
    ASM_REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
    USE_THEN "nul" (MP_TAC o SPEC `d:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "pn" (MP_TAC o SPEC `d:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[IN_INTER] THEN
    SUBGOAL_THEN `b:A = ring_mul k (ring_inv k t) (ring_mul k t b)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `!r t it b:A. ring_mul r t it = ring_1 r
                     ==> b = ring_mul r it (ring_mul r t b)`)) THEN
      ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `DVR(subring_generated lz (w INTER ring_carrier lz:A->bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated lz (w INTER ring_carrier lz:A->bool)`;
                   `t:A`] UNIFORMIZER_UNIT_POW_IMP_DVR) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 VALUATION_NONUNITS_RING_UNIT; RING_POW_SUBRING_GENERATED;
                 CONJUNCT2 SUBRING_GENERATED; IN_INTER; FIELD_POW_EQ_0] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated k (w:A->bool)`; `t:A`; `x:A`]
      DVR_IRREDUCIBLE_UNIT_POW) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 VALUATION_NONUNITS_RING_UNIT; RING_POW_SUBRING_GENERATED;
                 CONJUNCT2 SUBRING_GENERATED] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC MAXIMAL_IDEAL_SING_IMP_IRREDUCIBLE THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED;
                   FIELD_IMP_INTEGRAL_DOMAIN;
                   CARRIER_SUBRING_GENERATED_SUBRING;
                   CONJUNCT2 SUBRING_GENERATED] THEN
      MATCH_MP_TAC VALUATION_NONUNITS_IDEAL_GENERATED THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `u:A` (fun th ->
      let cs = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC (butlast cs) THEN SUBST_ALL_TAC (last cs)))) THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `u:A`] THEN
    SUBGOAL_THEN
     `ring_pow k (t:A) n IN ring_carrier k /\
      ~(ring_pow k (t:A) n = ring_0 k) /\
      ring_pow k (t:A) n IN ring_carrier lz`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k (ring_pow k (t:A) n) IN ring_carrier lz`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier lz` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `u:A = ring_mul k (ring_inv k (ring_pow k t n))
                         (ring_mul k (ring_pow k t n) u)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
         `!r t it b:A. ring_mul r t it = ring_1 r
                       ==> b = ring_mul r it (ring_mul r t b)`)) THEN
        ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IN_INTER];
    ALL_TAC] THEN
  REWRITE_TAC[gauss_base] THEN ASM_REWRITE_TAC[IN_INTER] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "lz" THEN REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `d:A` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_TAC THEN USE_THEN "dv" (MP_TAC o SPEC `d:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_INTER]];
    DISCH_THEN(X_CHOOSE_THEN `e:A`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(ISPECL [`lz:A ring`; `w INTER ring_carrier lz:A->bool`; `e:A`;
                   `t:A`] VALUATION_NONUNITS_MUL_IN) THEN
    ASM_REWRITE_TAC[IN_INTER] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]);;

(* The residue map on the trace: its target is the image of the trace, a     *)
(* subfield of the old target.                                               *)
let VALUATION_RESIDUE_MAP_SUBFIELD_GENERATED = prove
 (`!(k:A ring) w s (kf:C ring) pr.
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr)
        ==> valuation_residue_map
              (subfield_generated k s,
               w INTER ring_carrier(subfield_generated k s))
              (subring_generated kf
                (IMAGE pr (w INTER ring_carrier(subfield_generated k s))),
               pr) /\
            IMAGE pr (w INTER ring_carrier(subfield_generated k s)) =
            ring_carrier
             (subring_generated kf
               (IMAGE pr (w INTER ring_carrier(subfield_generated k s)))) /\
            ring_homomorphism
             (subring_generated kf
               (IMAGE pr (w INTER ring_carrier(subfield_generated k s))),
              kf) (\x. x)`,
  REPEAT GEN_TAC THEN INTRO_TAC "vk rm" THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
   [valuation_subring]) THEN
  SUBGOAL_THEN `(w:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN w ==> x IN ring_carrier k` (LABEL_TAC "wk") THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`]
    VALUATION_RESIDUE_MAP_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i (CONJUNCTS th)))
     ["fkf",0; "p0",1; "p1",2; "pc",3; "pneg",4; "padd",5; "pmul",6;
      "pker",7]) THEN
  ABBREV_TAC `lz = subfield_generated k (s:A->bool)` THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `s:A->bool`]
    VALUATION_SUBRING_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nul")) THEN
  SUBGOAL_THEN
   `field(lz:A ring) /\ (w INTER ring_carrier lz:A->bool) subring_of lz`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 lz:A = ring_0 k /\ ring_1 lz:A = ring_1 k /\
    ring_neg lz:A->A = ring_neg k /\ ring_add lz:A->A->A = ring_add k /\
    ring_mul lz:A->A->A = ring_mul k`
  (LABEL_TAC "ops") THENL
   [EXPAND_TAC "lz" THEN REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated lz (w INTER ring_carrier lz:A->bool),kf) (pr:A->C)`
  (LABEL_TAC "ph") THENL
   [ASM_SIMP_TAC[ring_homomorphism; CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE;
                 IN_INTER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (pr:A->C) (w INTER ring_carrier lz) subring_of kf`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated lz (w INTER ring_carrier lz:A->bool)`; `kf:C ring`;
      `pr:A->C`;
      `ring_carrier(subring_generated lz (w INTER ring_carrier lz:A->bool))`]
     SUBRING_OF_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_OF; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(subring_generated kf (IMAGE (pr:A->C) (w INTER ring_carrier lz)))`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [field] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED; FIELD_NONTRIVIAL] THEN
    REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE; IN_INTER; EXISTS_IN_IMAGE] THEN
    X_GEN_TAC `a:A` THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `a:A`]
      VALUATION_NONUNITS_UNIT_INV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "pker" (MP_TAC o SPEC `a:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    EXISTS_TAC `ring_inv k (a:A)` THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->bool`; `a:A`]
      RING_INV_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`lz:A ring`; `a:A`] RING_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "pmul" (MP_TAC o SPECL [`a:A`; `ring_inv k (a:A)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`] FIELD_MUL_RINV) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "p1" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN w /\ a IN ring_carrier lz
          ==> ((pr:A->C) a = ring_0 kf <=>
               a IN valuation_nonunits lz (w INTER ring_carrier lz))`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    USE_THEN "nul" (MP_TAC o SPEC `a:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pker" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[valuation_residue_map] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ;
               CARRIER_SUBRING_GENERATED_SUBRING; SUBSET_REFL;
               CONJUNCT2 SUBRING_GENERATED; IN_INTER] THEN
  MP_TAC(ISPECL [`\x:C. x`; `kf:C ring`; `kf:C ring`;
                 `IMAGE (pr:A->C) (w INTER ring_carrier lz)`]
    RING_HOMOMORPHISM_FROM_SUBRING_GENERATED) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_ID]);;

(* The cyclotomic setting inside a zeta-base: lz = Q(zt) with the trace of   *)
(* w2, a discrete valuation ring with the same uniformizer 1 - zt; the       *)
(* image of the trace in the residue field has characteristic q.             *)
let GAUSS_ZETA_BASE_CYCLOTOMIC = prove
 (`!(k2:B ring) w2 zt q (h2:real->B) (kf:C ring) pr2.
        prime q /\ zt IN ring_carrier k2 /\ ring_order k2 zt = q /\
        zt IN w2 /\
        gauss_base (k2,w2) (ring_sub k2 (ring_1 k2) zt) /\
        ring_homomorphism (rational_field,k2) h2 /\
        valuation_residue_map (k2,w2) (kf,pr2) /\
        ring_of_num k2 q IN valuation_nonunits k2 w2
        ==> cyclotomic_dvr_setting q
              (subfield_generated k2 {zt},h2) zt
              (w2 INTER ring_carrier(subfield_generated k2 {zt})) /\
            gauss_base
              (subfield_generated k2 {zt},
               w2 INTER ring_carrier(subfield_generated k2 {zt}))
              (ring_sub k2 (ring_1 k2) zt) /\
            ring_char
             (subring_generated kf
               (IMAGE pr2
                 (w2 INTER ring_carrier(subfield_generated k2 {zt})))) = q`,
  REPEAT GEN_TAC THEN INTRO_TAC "pq zk zo zw gb hh rm qn" THEN
  USE_THEN "gb" (fun th ->
    MAP_EVERY ASSUME_TAC
     (map (fun i -> el i (CONJUNCTS(GEN_REWRITE_RULE I [gauss_base] th)))
          [0;1;2])) THEN
  SUBGOAL_THEN `(zt:B) IN ring_carrier(subfield_generated k2 {zt})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k2 (ring_1 k2) (zt:B) IN ring_carrier(subfield_generated k2 {zt})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated k2 {zt:B}`; `ring_1 k2:B`; `zt:B`]
      RING_SUB) THEN
    ASM_REWRITE_TAC[ring_sub; CONJUNCT2 SUBFIELD_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPEC `subfield_generated k2 {zt:B}` RING_1) THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k2:B ring`; `w2:B->bool`; `ring_sub k2 (ring_1 k2) (zt:B)`;
                 `{zt:B}`] GAUSS_BASE_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "gl") THEN
  MP_TAC(ISPECL [`k2:B ring`; `w2:B->bool`; `{zt:B}`]
    VALUATION_SUBRING_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nul")) THEN
  ASM_REWRITE_TAC[cyclotomic_dvr_setting; IN_INTER] THEN
  USE_THEN "gl" (fun th ->
    MAP_EVERY ASSUME_TAC
     (map (fun i -> el i (CONJUNCTS(GEN_REWRITE_RULE I [gauss_base] th)))
          [0;1;3])) THEN
  ASM_REWRITE_TAC[SUBFIELD_GENERATED_IDEMPOT] THEN
  ASM_SIMP_TAC[RING_ORDER_SUBFIELD_GENERATED;
               RING_OF_NUM_SUBFIELD_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_monomorphism (rational_field,k2) (h2:real->B)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`; `k2:B ring`; `h2:real->B`]
      PRIME_SUBFIELD_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    SUBGOAL_THEN `subfield_generated rational_field {} = rational_field`
    SUBST1_TAC THENL
     [REWRITE_TAC[RATIONAL_FIELD_PRIME_SUBFIELD_EQ;
                  PRIME_SUBFIELD_SUBFIELD_GENERATED];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC PRIME_SUBFIELD_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
    USE_THEN "nul" (MP_TAC o SPEC `ring_of_num k2 q:B`) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated k2 {zt:B}`; `q:num`] RING_OF_NUM) THEN
      REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[RING_CHAR_SUBRING_GENERATED] THEN
    MP_TAC(ISPECL [`k2:B ring`; `w2:B->bool`; `kf:C ring`; `pr2:B->C`]
      VALUATION_RESIDUE_MAP_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
                         LABEL_TAC "pker" (el 7 (CONJUNCTS th))) THEN
    MP_TAC(ISPECL [`kf:C ring`; `q:num`] RING_CHAR_DIVIDES_PRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
    USE_THEN "rm" (MP_TAC o el 1 o CONJUNCTS o
      GEN_REWRITE_RULE I [valuation_residue_map]) THEN
    DISCH_THEN(MP_TAC o SPEC `q:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k2:B ring`; `w2:B->bool`; `ring_of_num k2 q:B`]
      VALUATION_NONUNITS_IN_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "pker" (MP_TAC o SPEC `ring_of_num k2 q:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[]]);;

the_interface := mg_g6_gauss_zb_saved_interface;;
type_invention_error := mg_g6_gauss_zb_saved_tie;;
