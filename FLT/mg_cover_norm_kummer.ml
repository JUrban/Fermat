(* ========================================================================= *)
(* THE RESIDUES OF A KUMMER FUNCTION BY NORMS ALONG TWO EMBEDDINGS.          *)
(*                                                                           *)
(* Let l be a function field over an algebraically closed field k of         *)
(* characteristic 0 with a valuation ring v of residue characteristic p, and *)
(* (w1,r1), (w2,r2) two regular prolongations of v to l (the two charts of a *)
(* covering with two components). Let gf be a function with residue 1 on     *)
(* both charts whose divisor is p d. This file proves the condition          *)
(* curve_cover_kummer_residues of FLT/mg_cover_parts.ml for gf (the          *)
(* residues of (gf - 1) / c are p-th powers for |c| > |lam|^p and of the     *)
(* form x^p - x for c = lam^p, lam = zeta - 1) when l has degree p + 1 over  *)
(* a function field l0 along two embeddings al, be such that                 *)
(*   l0 has a regular prolongation (w0,r0) of v, al and be carry w0 into     *)
(*   w1 INTER w2, the residue maps of al are an isomorphism on the first     *)
(*   chart and purely inseparable of degree p on the second, those of be     *)
(*   the other way round, and                                                *)
(*   the push forwards of d along al and be are principal                    *)
(* (CURVE_COVER_KUMMER_RESIDUES_BY_NORMS). Nothing is special to modular     *)
(* curves; there al and be are the two degeneracy maps of X_0(N p) to        *)
(* X_0(N).                                                                   *)
(*                                                                           *)
(* THE PROOF, for the first chart and al (CURVE_CHART_KUMMER_RESIDUE_BY_     *)
(* NORM). Write gf = 1 + c eps with eps integral on both charts. By          *)
(* FLT/mg_norm_reduce.ml the norm of gf along al is 1 + c (tr eps +          *)
(* c y) with y in w0, and the residue of tr eps is the residue of eps on     *)
(* the first chart: the trace of the second residue vanishes, the residue    *)
(* extension there being purely inseparable of degree p (ALGEBRA_TRACE_      *)
(* NORM_PURELY_INSEPARABLE of Library/fieldtheory.ml). The divisor of the    *)
(* norm is the push forward of p d (CURVE_DIVISOR_PUSHFORWARD_NORM of        *)
(* FLT/curvenorm.ml), which is p times a principal divisor: the norm         *)
(* is a constant times a p-th power, and after scaling by constants (the     *)
(* value group of w0 is that of v; k has p-th roots) it is hh^p with hh in   *)
(* w0 of residue 1 (CURVE_NORM_PRIME_POWER). Finally                         *)
(* VALUATION_RESIDUE_POW_PRIME: if hh^p = 1 + cq^p ee with ee in w0 and      *)
(* p = a1 cq^(p-1), a1 in v, then yy = (hh - 1) / cq lies in w0 (it is a     *)
(* root of X^p + a1 cq w X^2 + a1 X - ee by the binomial theorem; were it    *)
(* not in w0, multiplying by its inverse to the p would reduce to 0 = 1)     *)
(* and the residue of ee is that of yy^p + a1 yy: a p-th power when          *)
(* |cq| > |lam|, and x^p - x for cq = lam, where p / lam^(p-1) has residue   *)
(* -1 (ROOT_OF_UNITY_SUB_1_RESIDUE). No choice among the p-th roots hh is    *)
(* needed.                                                                   *)
(*                                                                           *)
(* The needs lines: FLT/mg_cover_wild.ml after the lines of its own          *)
(* needs block (the binomial theorem in a subring and the absolute value of  *)
(* zeta - 1), FLT/curvenorm.ml, FLT/mg_norm_reduce.ml. The file              *)
(* pins the numeral priorities after them and restores the interface and     *)
(* the type invention flag at its end.                                       *)
(* ========================================================================= *)

let mg_cover_norm_kummer_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_parts.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_k0.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_hom.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_fibre_local.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curveannulusabv.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_wild.ml";;
type_invention_error := false;;
needs "FLT/curvenorm.ml";;
type_invention_error := false;;
needs "FLT/mg_norm_reduce.ml";;

let mg_cover_norm_kummer_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A p-th power close to 1 in a valuation ring w of a field l with residue   *)
(* map r, for constants h a, a in v, with r (h a) = s a. If                  *)
(* hh^p = 1 + cq^p ee with hh, ee in w, cq a constant of residue 0, and      *)
(* p = a1 cq^(p - 1) with a1 in v, then hh = 1 + cq yy with yy in w, and the *)
(* residue of ee is that of yy^p + a1 yy.                                    *)
(* ------------------------------------------------------------------------- *)

let VALUATION_RESIDUE_POW_PRIME = prove
 (`!(k:A ring) (l:B ring) (h:A->B) v (s:A->C) w (r:B->C) fb p cq a1 hh ee.
        ring_homomorphism(k,l) h /\
        valuation_subring l w /\
        ring_homomorphism(subring_generated l w,fb) r /\
        (!x. x IN w
             ==> (r x = ring_0 fb <=> x = ring_0 l \/ ~(ring_inv l x IN w))) /\
        (!a. a IN v ==> a IN ring_carrier k /\ h a IN w /\ r(h a) = s a) /\
        prime p /\
        cq IN v /\ ~(h cq = ring_0 l) /\ s cq = ring_0 fb /\
        a1 IN v /\ ring_mul k a1 (ring_pow k cq (p - 1)) = ring_of_num k p /\
        hh IN w /\ ee IN w /\
        ring_pow l hh p =
        ring_add l (ring_1 l) (ring_mul l (h(ring_pow k cq p)) ee)
        ==> ?yy. yy IN w /\
                 hh = ring_add l (ring_1 l) (ring_mul l (h cq) yy) /\
                 r ee = ring_add fb (ring_pow fb (r yy) p)
                                    (ring_mul fb (s a1) (r yy))`,
  let alg0 = prove
   (`!f x q:A.
        field f /\ x IN ring_carrier f /\ q IN ring_carrier f /\
        ~(q = ring_0 f)
        ==> ring_mul f q (ring_div f x q) = x`,
    FIELD_TAC)
  and alg1 = prove
   (`!f e a q qm qp y yp w x x2 xp np hp:A.
        field f /\ e IN ring_carrier f /\ a IN ring_carrier f /\
        q IN ring_carrier f /\ qm IN ring_carrier f /\
        qp IN ring_carrier f /\ y IN ring_carrier f /\
        yp IN ring_carrier f /\ w IN ring_carrier f /\
        x IN ring_carrier f /\ x2 IN ring_carrier f /\
        xp IN ring_carrier f /\ np IN ring_carrier f /\
        hp IN ring_carrier f /\ ~(qp = ring_0 f) /\
        ring_add f (ring_1 f) (ring_mul f qp e) = hp /\
        ring_add f
         (ring_add f (ring_add f (ring_1 f) (ring_mul f np x))
                     (ring_mul f (ring_mul f np x2) w)) xp = hp /\
        ring_mul f a qm = np /\ ring_mul f qm q = qp /\
        ring_mul f q y = x /\ ring_mul f x x = x2 /\
        ring_mul f qp yp = xp
        ==> ring_add f yp
             (ring_add f (ring_mul f a y)
                (ring_mul f (ring_mul f a q)
                            (ring_mul f (ring_mul f y y) w))) = e`,
    FIELD_TAC)
  and alg2 = RING_RULE
   `!r e a q y yp w z zm zp:A.
        e IN ring_carrier r /\ a IN ring_carrier r /\ q IN ring_carrier r /\
        y IN ring_carrier r /\ yp IN ring_carrier r /\
        w IN ring_carrier r /\ z IN ring_carrier r /\
        zm IN ring_carrier r /\ zp IN ring_carrier r /\
        ring_add r yp
         (ring_add r (ring_mul r a y)
            (ring_mul r (ring_mul r a q)
                        (ring_mul r (ring_mul r y y) w))) = e /\
        ring_mul r y z = ring_1 r /\ ring_mul r yp zp = ring_1 r /\
        zp = ring_mul r z (ring_mul r z zm)
        ==> ring_mul r e zp =
            ring_add r (ring_1 r)
             (ring_add r (ring_mul r a (ring_mul r z zm))
                (ring_mul r (ring_mul r a q) (ring_mul r zm w)))` in
  REPEAT GEN_TAC THEN
  INTRO_TAC "hk vw hr ker hv pr cv cnz sc av a1e hw ew eq" THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `r:B->C`; `fb:C ring`]
    VALUATION_RESIDUE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "nu"))) THEN
  REMOVE_THEN "ker" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `r:B->C`; `fb:C ring`]
    VALUATION_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  USE_THEN "hv" (fun th -> USE_THEN "cv" (fun c -> USE_THEN "av" (fun a ->
    STRIP_ASSUME_TAC(MATCH_MP th c) THEN
    STRIP_ASSUME_TAC(MATCH_MP th a)))) THEN
  SUBGOAL_THEN `(s:A->C) a1 IN ring_carrier fb` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) cq IN ring_carrier l /\ h a1 IN ring_carrier l /\
    (hh:B) IN ring_carrier l /\ (ee:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add l (ring_1 l) (ring_mul l (ring_pow l ((h:A->B) cq) p) ee) =
    ring_pow l hh p`
  (LABEL_TAC "eq2") THENL
   [USE_THEN "eq" SUBST1_TAC THEN
    USE_THEN "hk" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]);
    ALL_TAC] THEN
  REMOVE_THEN "eq" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) a1) (ring_pow l (h cq) (p - 1)) = ring_of_num l p /\
    ring_mul l (ring_pow l ((h:A->B) cq) (p - 1)) (h cq) =
    ring_pow l (h cq) p`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "hk" (fun th ->
        REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
      USE_THEN "a1e" (SUBST1_TAC o SYM) THEN
      USE_THEN "hk" (fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                     MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW]);
      SUBGOAL_THEN `p = SUC(p - 1)` (fun th ->
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th])
      THENL [UNDISCH_TAC `2 <= p` THEN ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[ring_pow] THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_SIMP_TAC[RING_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l hh (ring_1 l) IN w /\
    ring_sub l hh (ring_1 l) IN ring_carrier l /\
    ring_add l (ring_1 l) (ring_sub l hh (ring_1 l)):B = hh`
  (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "one"))) THENL
   [ASM_SIMP_TAC[IN_SUBRING_SUB; RING_SUB; RING_1] THEN
    MATCH_MP_TAC(RING_RULE
     `x IN ring_carrier r
      ==> ring_add r (ring_1 r) (ring_sub r x (ring_1 r)):B = x`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `q:B = (h:A->B) cq` THEN
  ABBREV_TAC `xv:B = ring_sub l hh (ring_1 l)` THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `p:num`; `xv:B`]
    RING_POW_ONE_ADD_PRIME_SUBRING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "one" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `wq:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bin" o SYM))) THEN
  SUBGOAL_THEN `(wq:B) IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `(wq:B) IN w` THEN
    UNDISCH_TAC `(w:B->bool) SUBSET ring_carrier l` THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `xv:B`; `q:B`] alg0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `yy:B = ring_div l xv q` THEN DISCH_THEN(LABEL_TAC "xe") THEN
  SUBGOAL_THEN `(yy:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "yy" THEN ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `ee:B`; `(h:A->B) a1`; `q:B`; `ring_pow l (q:B) (p - 1)`;
    `ring_pow l (q:B) p`; `yy:B`; `ring_pow l (yy:B) p`; `wq:B`; `xv:B`;
    `ring_pow l (xv:B) 2`; `ring_pow l (xv:B) p`; `ring_of_num l p:B`;
    `ring_pow l (hh:B) p`] alg1) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_SIMP_TAC[RING_POW; RING_OF_NUM; FIELD_POW_EQ_0; RING_POW_2;
                 RING_MUL; GSYM RING_MUL_POW];
    DISCH_THEN(LABEL_TAC "k1")] THEN
  SUBGOAL_THEN `ring_mul l ((h:A->B) a1) q IN w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(yy:B) IN w` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(yy:B = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((yy:B) IN w)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv l (yy:B) IN w` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if is_forall(concl th) && can (find_term is_disj) (concl th)
        then MP_TAC(SPEC `yy:B` th) else failwith "") THEN
      ANTS_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv l (yy:B) IN ring_carrier l /\
      ring_mul l yy (ring_inv l yy) = ring_1 l /\
      ring_inv l (ring_inv l yy) = yy`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_INV_INV; FIELD_UNIT];
      ALL_TAC] THEN
    SUBGOAL_THEN `(r:B->C) (ring_inv l yy) = ring_0 fb` ASSUME_TAC THENL
     [REMOVE_THEN "nu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `w:B->bool`; `r:B->C`; `fb:C ring`; `ring_inv l (yy:B)`;
      `p - 2`] VALUATION_RESIDUE_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l (ring_pow l (yy:B) p) (ring_pow l (ring_inv l yy) p) =
      ring_1 l`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_ONE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow l (ring_inv l (yy:B)) p =
      ring_mul l (ring_inv l yy)
        (ring_mul l (ring_inv l yy) (ring_pow l (ring_inv l yy) (p - 2)))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `p = SUC(SUC(p - 2))` (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
      THENL [UNDISCH_TAC `2 <= p` THEN ARITH_TAC; REWRITE_TAC[ring_pow]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `ee:B`; `(h:A->B) a1`; `q:B`; `yy:B`;
      `ring_pow l (yy:B) p`; `wq:B`; `ring_inv l (yy:B)`;
      `ring_pow l (ring_inv l (yy:B)) (p - 2)`;
      `ring_pow l (ring_inv l (yy:B)) p`] alg2) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l (ring_inv l (yy:B))
        (ring_pow l (ring_inv l yy) (p - 2)) IN w /\
      ring_mul l (ring_pow l (ring_inv l (yy:B)) (p - 2)) wq IN w`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l ((h:A->B) a1)
        (ring_mul l (ring_inv l yy)
           (ring_pow l (ring_inv l yy) (p - 2))) IN w /\
      ring_mul l (ring_mul l ((h:A->B) a1) q)
        (ring_mul l (ring_pow l (ring_inv l yy) (p - 2)) wq) IN w`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `r:B->C`) THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_ADD; RING_MUL_LZERO;
                 RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_0;
                 RING_1; RING_MUL; RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `w:B->bool`; `r:B->C`; `fb:C ring`; `yy:B`; `p:num`]
    VALUATION_RESIDUE_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (yy:B) yy IN w /\ ring_mul l ((h:A->B) a1) yy IN w /\
    (r:B->C) yy IN ring_carrier fb /\ r (wq:B) IN ring_carrier fb`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l (ring_mul l (yy:B) yy) wq IN w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_mul l ((h:A->B) a1) q)
      (ring_mul l (ring_mul l yy yy) wq) IN w`
  ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
  EXISTS_TAC `yy:B` THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[];
    REMOVE_THEN "k1" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_ADD; RING_MUL_LZERO;
                 RING_MUL_RZERO; RING_ADD_RZERO; RING_MUL; RING_POW;
                 RING_0]]);;

(* ------------------------------------------------------------------------- *)
(* A p-th root of unity zeta other than 1 and lam = zeta - 1, where p is not *)
(* a unit of the valuation ring v, the unit ball of an absolute value: the   *)
(* quotient a1 = p / lam^(p - 1) lies in v and a1 (1 + lam w1) = -1 for some *)
(* w1 of v, so that a1 has residue -1. (From (1 + lam)^p = 1 by the binomial *)
(* theorem; it completes ABSOLUTE_VALUE_ROOT_OF_UNITY_SUB_1 of               *)
(* FLT/mg_cover_wild.ml.)                                                    *)
(* ------------------------------------------------------------------------- *)

let ROOT_OF_UNITY_SUB_1_RESIDUE = prove
 (`!(k:A ring) v abv p zeta.
        valuation_subring k v /\ absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        prime p /\ abv(ring_of_num k p) < &1 /\
        zeta IN ring_carrier k /\ ring_pow k zeta p = ring_1 k /\
        ~(zeta = ring_1 k)
        ==> ?a1 w1.
              a1 IN v /\ w1 IN v /\
              ring_mul k a1
                (ring_pow k (ring_sub k zeta (ring_1 k)) (p - 1)) =
              ring_of_num k p /\
              ring_mul k a1
                (ring_add k (ring_1 k)
                   (ring_mul k (ring_sub k zeta (ring_1 k)) w1)) =
              ring_neg k (ring_1 k)`,
  let algc = prove
   (`!f np lam w lm lp l2:A.
        field f /\ np IN ring_carrier f /\ lam IN ring_carrier f /\
        w IN ring_carrier f /\ lm IN ring_carrier f /\
        lp IN ring_carrier f /\ l2 IN ring_carrier f /\
        ~(lam = ring_0 f) /\ ~(lm = ring_0 f) /\
        ring_mul f lam lm = lp /\ ring_mul f lam lam = l2 /\
        ring_1 f =
        ring_add f
         (ring_add f (ring_add f (ring_1 f) (ring_mul f np lam))
                     (ring_mul f (ring_mul f np l2) w)) lp
        ==> ring_mul f (ring_div f np lm) lm = np /\
            ring_mul f (ring_div f np lm)
              (ring_add f (ring_1 f) (ring_mul f lam w)) =
            ring_neg f (ring_1 f)`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `p:num`; `zeta:A`]
    ABSOLUTE_VALUE_ROOT_OF_UNITY_SUB_1) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_add k (ring_1 k) (ring_sub k zeta (ring_1 k)):A = zeta`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `x IN ring_carrier r
      ==> ring_add r (ring_1 r) (ring_sub r x (ring_1 r)):A = x`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `lam:A = ring_sub k zeta (ring_1 k)` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `(lam:A) IN v` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `p:num`; `lam:A`]
    RING_POW_ONE_ADD_PRIME_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(w1:A) IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(w1:A) IN v` THEN
    UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k lam (ring_pow k lam (p - 1)):A = ring_pow k lam p`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `p = SUC(p - 1)` (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th])
    THENL [UNDISCH_TAC `2 <= p` THEN ARITH_TAC; REWRITE_TAC[ring_pow]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_num k p:A`; `lam:A`; `w1:A`;
    `ring_pow k (lam:A) (p - 1)`; `ring_pow k (lam:A) p`;
    `ring_pow k (lam:A) 2`] algc) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_POW; FIELD_POW_EQ_0; RING_POW_2;
                 RING_MUL];
    STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_div k (ring_of_num k p) (ring_pow k (lam:A) (p - 1))`; `w1:A`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_div k (ring_of_num k p) (ring_pow k (lam:A) (p - 1)) IN
    ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; RING_OF_NUM; RING_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_DIV; ABSOLUTE_VALUE_POW; RING_OF_NUM; RING_POW;
               FIELD_NONTRIVIAL] THEN
  ASM_CASES_TAC `(abv:A->real) (ring_of_num k p) = &0` THENL
   [ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_POS];
    ASM_SIMP_TAC[REAL_DIV_REFL; REAL_LE_REFL]]);;

(* ========================================================================= *)
(* THE NORM OF A FUNCTION WHOSE DIVISOR IS p TIMES A DIVISOR WITH PRINCIPAL  *)
(* PUSH FORWARD.                                                             *)
(* ========================================================================= *)

(* The places of l over k do not depend on how the constants are named.      *)

let CURVE_PLACE_EQ_ON_CONSTANTS = prove
 (`!(k:A ring) (l:B ring) h h'.
        (!c. c IN ring_carrier k ==> h' c = h c)
        ==> curve_place (k,l) h' = curve_place (k,l) h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; curve_place] THEN
  ASM_SIMP_TAC[]);;

(* Let j embed l0 in l over k, finite, in characteristic 0, and let gf have  *)
(* the divisor p d where the push forward of d is principal. If the norm of  *)
(* gf lies in a valuation ring w0 of l0 with residue 1, for a residue map r0 *)
(* into a field of characteristic p, then the norm is hh^p for some hh of w0 *)
(* with residue 1. (The divisor of the norm is the push forward of p d, so   *)
(* the norm is a constant times a p-th power; k has p-th roots; a valuation  *)
(* ring is integrally closed; the p-th power map of the residue field is     *)
(* injective.)                                                               *)

let CURVE_NORM_PRIME_POWER = prove
 (`!(k:A ring) (l0:B ring) (l:C ring) hc h (j:B->C) w0 (r0:B->D) fb0
    p d gf.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l0) hc /\
        (!u. u IN ring_carrier l0 /\ ~(u = ring_0 l0) /\
             (!w. curve_place (k,l0) hc w ==> curve_ord l0 w u = &0)
             ==> ?c. c IN ring_carrier k /\ u = hc c) /\
        finite_extension (l0,l) j /\
        (!c. c IN ring_carrier k ==> j(hc c) = h c) /\
        valuation_subring l0 w0 /\
        ring_homomorphism(subring_generated l0 w0,fb0) r0 /\
        (!x. x IN w0
             ==> (r0 x = ring_0 fb0 <=>
                  x = ring_0 l0 \/ ~(ring_inv l0 x IN w0))) /\
        field fb0 /\ prime p /\ ring_of_num fb0 p = ring_0 fb0 /\
        d IN group_carrier(free_abelian_group {P | curve_place (k,l) h P}) /\
        curve_divisor_pushforward (l0,l) j d IN
        curve_principal_divisors (k,l0) hc /\
        gf IN ring_carrier l /\
        (!P. curve_place (k,l) h P
             ==> curve_ord l P gf = &p * dest_frag d P) /\
        algebra_norm (l0,l) j gf IN w0 /\
        r0(algebra_norm (l0,l) j gf) = ring_1 fb0
        ==> ?hh. hh IN w0 /\ r0 hh = ring_1 fb0 /\
                 ring_pow l0 hh p = algebra_norm (l0,l) j gf`,
  let alg3 = prove
   (`!f a m:A.
        field f /\ a IN ring_carrier f /\ m IN ring_carrier f /\
        ~(m = ring_0 f)
        ==> ring_mul f (ring_div f a m) m = a`,
    FIELD_TAC)
  and pushc = prove
   (`!(l0:B ring) (l:C ring) j c d.
        curve_divisor_pushforward (l0,l) j (frag_cmul c d) =
        frag_cmul c (curve_divisor_pushforward (l0,l) j d)`,
    REWRITE_TAC[curve_divisor_pushforward; FRAG_EXTEND_CMUL]) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "ac ch fe cst fin jh vw hr ker ff pr chp dd pf gc od nw nr" THEN
  USE_THEN "fe" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(LABEL_TAC "hh0" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`l0:B ring`; `w0:B->bool`; `r0:B->D`; `fb0:D ring`]
    VALUATION_RESIDUE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "nu"))) THEN
  REMOVE_THEN "ker" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`l0:B ring`; `w0:B->bool`; `r0:B->D`; `fb0:D ring`]
    VALUATION_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `nn:B = algebra_norm (l0,l) (j:B->C) gf` THEN
  SUBGOAL_THEN `(nn:B) IN ring_carrier l0 /\ ~(nn = ring_0 l0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(nn:B) IN w0` THEN
      UNDISCH_TAC `(w0:B->bool) SUBSET ring_carrier l0` THEN SET_TAC[];
      DISCH_TAC THEN UNDISCH_TAC `(r0:B->D) nn = ring_1 fb0` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:C ring`; `h:A->C`; `(j:B->C) o (hc:A->B)`]
    CURVE_PLACE_EQ_ON_CONSTANTS) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:B ring`; `l:C ring`; `hc:A->B`; `j:B->C`; `gf:C`;
    `frag_cmul (&p) (d:(C->bool)frag)`] CURVE_DIVISOR_PUSHFORWARD_NORM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
      ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
      ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE];
      ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE];
      ASM_SIMP_TAC[DEST_FRAG_CMUL]];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[pushc; DEST_FRAG_CMUL] THEN DISCH_THEN(LABEL_TAC "ordn") THEN
  USE_THEN "pf"
   (MP_TAC o GEN_REWRITE_RULE I [IN_CURVE_PRINCIPAL_DIVISORS]) THEN
  DISCH_THEN(X_CHOOSE_THEN `phi0:B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ph"))) o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_pow l0 (phi0:B) p IN ring_carrier l0 /\
    ~(ring_pow l0 phi0 p = ring_0 l0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC `php:B = ring_pow l0 phi0 p` THEN
  USE_THEN "cst" (MP_TAC o SPEC `ring_div l0 nn php:B`) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_DIV];
      ASM_SIMP_TAC[ring_div; FIELD_MUL_EQ_0; FIELD_INV_EQ_0; RING_INV];
      X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l0:B ring`; `hc:A->B`; `w:B->bool`;
                     `nn:B`; `php:B`] CURVE_ORD_DIV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l0:B ring`; `hc:A->B`; `w:B->bool`;
                     `phi0:B`; `p:num`] CURVE_ORD_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REMOVE_THEN "ordn" (MP_TAC o SPEC `w:B->bool`) THEN
      REMOVE_THEN "ph" (MP_TAC o SPEC `w:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN INT_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `kap:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kq")))] THEN
  MP_TAC(ISPECL [`k:A ring`; `kap:A`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `kr:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(hc:A->B) kr IN ring_carrier l0` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l0 ((hc:A->B) kr) p = ring_div l0 nn php`
  ASSUME_TAC THENL
   [REMOVE_THEN "kq" SUBST1_TAC THEN
    USE_THEN "hh0" (fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th)]);
    ALL_TAC] THEN
  REMOVE_THEN "kq" (K ALL_TAC) THEN
  SUBGOAL_THEN `ring_pow l0 (ring_mul l0 ((hc:A->B) kr) phi0) p = nn`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL_POW; alg3]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l0 ((hc:A->B) kr) phi0 IN ring_carrier l0`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  ABBREV_TAC `hh:B = ring_mul l0 ((hc:A->B) kr) phi0` THEN
  SUBGOAL_THEN `~(hh:B = ring_0 l0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ring_pow l0 (hh:B) p = nn` THEN
    ASM_SIMP_TAC[RING_POW_ZERO; PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(hh:B) IN w0` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_inv l0 (hh:B) IN w0` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if is_forall(concl th) && can (find_term is_disj) (concl th)
        then MP_TAC(SPEC `hh:B` th) else failwith "") THEN
      ANTS_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv l0 (hh:B) IN ring_carrier l0 /\
      ring_mul l0 hh (ring_inv l0 hh) = ring_1 l0 /\
      ring_inv l0 (ring_inv l0 hh) = hh`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_INV_INV; FIELD_UNIT];
      ALL_TAC] THEN
    SUBGOAL_THEN `(r0:B->D) (ring_inv l0 hh) = ring_0 fb0` ASSUME_TAC THENL
     [REMOVE_THEN "nu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l0:B ring`; `w0:B->bool`; `r0:B->D`; `fb0:D ring`;
      `ring_inv l0 (hh:B)`; `p:num`] VALUATION_RESIDUE_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l0 nn (ring_pow l0 (ring_inv l0 (hh:B)) p) = ring_1 l0`
    MP_TAC THENL
     [UNDISCH_THEN `ring_pow l0 (hh:B) p = nn` (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_ONE];
      DISCH_THEN(MP_TAC o AP_TERM `r0:B->D`) THEN
      ASM_SIMP_TAC[RING_POW_ZERO; PRIME_IMP_NZ; RING_MUL_RZERO; RING_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l0:B ring`; `w0:B->bool`; `r0:B->D`; `fb0:D ring`; `hh:B`; `p:num`]
    VALUATION_RESIDUE_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `(r0:B->D) hh = ring_1 fb0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`fb0:D ring`; `p:num`; `(r0:B->D) hh`; `ring_1 fb0:D`]
      FIELD_FROBENIUS_INJECTIVE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_1; RING_POW_ONE]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `hh:B` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A constant of absolute value below 1 lies in v and has residue 0 on a     *)
(* regular prolongation.                                                     *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_SMALL_CONSTANT = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r a.
        field_extension (k,l) h /\ absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        a IN ring_carrier k /\ abv a < &1
        ==> a IN v /\ h a IN w /\ r(h a) = ring_0 fb /\ s a = ring_0 fb`,
  REPEAT GEN_TAC THEN REWRITE_TAC[regular_prolongation] THEN
  INTRO_TAC "fe av ball rp ak small" THEN
  REMOVE_THEN "rp" (DESTRUCT_TAC "vw hcl hr sur ker rs vg") THEN
  USE_THEN "fe" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(a:A) IN v` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) a IN w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(r:B->C) ((h:A->B) a) = ring_0 fb` ASSUME_TAC THENL
   [USE_THEN "ker" (MP_TAC o SPEC `(h:A->B) a`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_CASES_TAC `a:A = ring_0 k` THENL
     [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0];
      DISJ2_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `a:A`) THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REMOVE_THEN "ker" (K ALL_TAC) THEN
    ASM_SIMP_TAC[RING_INV; ABSOLUTE_VALUE_INV; REAL_NOT_LE] THEN
    MATCH_MP_TAC REAL_INV_1_LT THEN ASM_SIMP_TAC[ABSOLUTE_VALUE_POS_LT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE NORM TO FIRST ORDER WHEN THE SECOND RESIDUE EXTENSION IS PURELY       *)
(* INSEPARABLE. In the setting of FLT/mg_norm_reduce.ml (valuation           *)
(* rings wa, wb of l over w0 of l0, residue maps ra, rb, r0, an element e    *)
(* with residues 1 and 0), let the residue map pha be onto, phb finite and   *)
(* purely inseparable of degree p = the residue characteristic, and l of     *)
(* degree p + 1 over l0. Then for x in wa INTER wb and c in w0 of residue 0  *)
(* the norm of 1 + c x is 1 + c ee with ee in w0, and the residue of ee      *)
(* is the residue of x on wa (through pha): the trace of the residue of x    *)
(* on wb vanishes.                                                           *)
(* ------------------------------------------------------------------------- *)

let VALUATION_RESIDUES_NORM_ONE_ADD_INSEPARABLE = prove
 (`!(j:A->B) l0 l w0 (r0:A->C) fb0 wa (ra:B->D) fba wb (rb:B->E) fbb
    (pha:C->D) (phb:C->E) p e x c.
        finite_extension(l0,l) j /\ extension_degree(l0,l) j = p + 1 /\
        valuation_subring l0 w0 /\
        ring_homomorphism(subring_generated l0 w0,fb0) r0 /\
        (!x. x IN w0
             ==> (r0 x = ring_0 fb0 <=>
                  x = ring_0 l0 \/ ~(ring_inv l0 x IN w0))) /\
        valuation_subring l wa /\
        ring_homomorphism(subring_generated l wa,fba) ra /\
        IMAGE ra wa = ring_carrier fba /\
        (!x. x IN wa
             ==> (ra x = ring_0 fba <=>
                  x = ring_0 l \/ ~(ring_inv l x IN wa))) /\
        valuation_subring l wb /\
        ring_homomorphism(subring_generated l wb,fbb) rb /\
        IMAGE rb wb = ring_carrier fbb /\
        (!x. x IN wb
             ==> (rb x = ring_0 fbb <=>
                  x = ring_0 l \/ ~(ring_inv l x IN wb))) /\
        field_extension (fb0,fba) pha /\
        IMAGE pha (ring_carrier fb0) = ring_carrier fba /\
        finite_extension (fb0,fbb) phb /\
        purely_inseparable_extension (fb0,fbb) phb /\
        extension_degree (fb0,fbb) phb = p /\
        ring_of_num fb0 p = ring_0 fb0 /\
        (!x. x IN w0 ==> j x IN wa /\ ra(j x) = pha(r0 x)) /\
        (!x. x IN w0 ==> j x IN wb /\ rb(j x) = phb(r0 x)) /\
        e IN wa /\ e IN wb /\ ra e = ring_1 fba /\ rb e = ring_0 fbb /\
        x IN wa /\ x IN wb /\ c IN w0 /\ r0 c = ring_0 fb0
        ==> ?ee. ee IN w0 /\
                 algebra_norm (l0,l) j
                   (ring_add l (ring_1 l) (ring_mul l (j c) x)) =
                 ring_add l0 (ring_1 l0) (ring_mul l0 c ee) /\
                 pha(r0 ee) = ra x`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fin deg v0 hc k0 va ha sa ka vb hb sb kb rest" THEN
  REMOVE_THEN "rest"
   (DESTRUCT_TAC
     "fea sua fib pib dgb chp ca cb ea eb rae rbe xa xb cw rc") THEN
  USE_THEN "fea" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(LABEL_TAC "pa" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  USE_THEN "fib" (ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(LABEL_TAC "pb" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `free_basis (fb0,fba) (pha:C->D) 1 (\i. ring_1 fba)`
  (LABEL_TAC "fga") THENL
   [USE_THEN "pa" (fun th ->
      REWRITE_TAC[MATCH_MP FREE_BASIS_SIZE_1 th]) THEN
    REWRITE_TAC[RING_1] THEN CONJ_TAC THENL
     [X_GEN_TAC `y:D` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:D) IN IMAGE (pha:C->D) (ring_carrier fb0)`
      MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `a:C` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_RID THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      X_GEN_TAC `a:C` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`fb0:C ring`; `fba:D ring`; `pha:C->D`; `a:C`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_RID THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`phb:C->E`; `fb0:C ring`; `fbb:E ring`]
    FINITE_EXTENSION_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gb:num->E` (LABEL_TAC "fgb")) THEN
  SUBGOAL_THEN `extension_degree (l0,l) (j:A->B) = 1 + p` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "deg" (K ALL_TAC) THEN
  MP_TAC(ISPECL
   [`j:A->B`; `l0:A ring`; `l:B ring`; `w0:A->bool`; `r0:A->C`;
    `fb0:C ring`; `wa:B->bool`; `ra:B->D`; `fba:D ring`; `wb:B->bool`;
    `rb:B->E`; `fbb:E ring`; `pha:C->D`; `phb:C->E`; `1`; `p:num`;
    `\i:num. ring_1 (fba:D ring)`; `gb:num->E`; `e:B`; `x:B`; `c:A`]
    ALGEBRA_NORM_ONE_ADD_VALUATION_RESIDUES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`j:A->B`; `l0:A ring`; `l:B ring`; `w0:A->bool`; `r0:A->C`;
    `fb0:C ring`; `wa:B->bool`; `ra:B->D`; `fba:D ring`; `wb:B->bool`;
    `rb:B->E`; `fbb:E ring`; `pha:C->D`; `phb:C->E`; `1`; `p:num`;
    `\i:num. ring_1 (fba:D ring)`; `gb:num->E`; `e:B`; `x:B`]
    ALGEBRA_TRACE_NORM_VALUATION_RESIDUES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC)) ["k0"; "ka"; "kb"] THEN
  MP_TAC(ISPECL [`l0:A ring`; `w0:A->bool`; `r0:A->C`; `fb0:C ring`]
    VALUATION_RESIDUE_MAP) THEN
  MP_TAC(ISPECL [`l:B ring`; `wb:B->bool`; `rb:B->E`; `fbb:E ring`]
    VALUATION_RESIDUE_MAP) THEN
  MP_TAC(ISPECL [`l:B ring`; `wa:B->bool`; `ra:B->D`; `fba:D ring`]
    VALUATION_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPLICATE_TAC 3 STRIP_TAC THEN
  SUBGOAL_THEN
   `algebra_trace (fb0,fbb) (phb:C->E) ((rb:B->E) x) = ring_0 fb0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`fb0:C ring`; `fbb:E ring`; `phb:C->E`;
      `algebra_trace (fb0,fbb) (phb:C->E) ((rb:B->E) x)`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`phb:C->E`; `fb0:C ring`; `fbb:E ring`; `(rb:B->E) x`]
      ALGEBRA_TRACE_NORM_PURELY_INSEPARABLE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    USE_THEN "pb" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "pb" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `?t:C. t IN ring_carrier fb0 /\ (pha:C->D) t = ra (x:B)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(ra:B->D) x IN IMAGE (pha:C->D) (ring_carrier fb0)`
    MP_TAC THENL
     [ASM_SIMP_TAC[]; REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebra_trace (fb0,fba) (pha:C->D) ((ra:B->D) x) = t`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`pha:C->D`; `fb0:C ring`; `fba:D ring`; `1`;
      `\i:num. ring_1 (fba:D ring)`; `t:C`]
      ALGEBRA_TRACE_NORM_BASE_FREE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[RING_OF_NUM_1; RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:A) IN ring_carrier l0 /\ (y:A) IN ring_carrier l0 /\
    algebra_trace (l0,l) (j:A->B) x IN ring_carrier l0 /\
    ring_mul l0 c y IN w0 /\ (r0:A->C) y IN ring_carrier fb0`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN ASM_SIMP_TAC[IN_SUBRING_MUL];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_add l0 (algebra_trace (l0,l) (j:A->B) x) (ring_mul l0 c y)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_ADD];
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `c IN ring_carrier r /\ t IN ring_carrier r /\ y IN ring_carrier r
      ==> ring_add r (ring_add r (ring_1 r) (ring_mul r c t))
                     (ring_mul r (ring_mul r c c) y):A =
          ring_add r (ring_1 r)
                     (ring_mul r c (ring_add r t (ring_mul r c y)))`) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_0]]);;

(* ========================================================================= *)
(* THE RESIDUE ON ONE CHART.                                                 *)
(*                                                                           *)
(* k algebraically closed of characteristic 0 with the valuation ring v,     *)
(* the unit ball of abv, in which p is not a unit; j embeds l0 in l over k,  *)
(* of degree p + 1; (w0,r0) is a regular prolongation of v to l0 and         *)
(* (wa,ra), (wb,rb) are regular prolongations of v to l; j carries w0 into   *)
(* wa INTER wb, with the residue maps pha (onto) and phb (purely inseparable *)
(* of degree p); e has the residues 1 and 0; gf has the divisor p d and the  *)
(* push forward of d along j is principal.                                   *)
(* ========================================================================= *)

(* The residue of (gf - 1) / cq^p on wa is x^p + a1 x (a1 read in the        *)
(* residue field) whenever |cq| < 1 and p = a1 cq^(p - 1) with a1 in v.      *)

let CURVE_CHART_RESIDUE_BY_NORM = prove
 (`!(k:A ring) (l0:B ring) (l:C ring) hc h (j:B->C) v abv
    (fb0:D ring) s0 w0 r0 (fba:E ring) sa wa ra (fbb:U ring) sb wb rb
    pha phb p d gf e cq a1.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l0) hc /\
        (!u. u IN ring_carrier l0 /\ ~(u = ring_0 l0) /\
             (!w. curve_place (k,l0) hc w ==> curve_ord l0 w u = &0)
             ==> ?c. c IN ring_carrier k /\ u = hc c) /\
        valuation_subring k v /\ absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        prime p /\ abv(ring_of_num k p) < &1 /\
        regular_prolongation (k,l0) hc v (fb0,s0) (w0,r0) /\
        regular_prolongation (k,l) h v (fba,sa) (wa,ra) /\
        regular_prolongation (k,l) h v (fbb,sb) (wb,rb) /\
        finite_extension (l0,l) j /\ extension_degree (l0,l) j = p + 1 /\
        (!c. c IN ring_carrier k ==> j(hc c) = h c) /\
        field_extension (fb0,fba) pha /\
        IMAGE pha (ring_carrier fb0) = ring_carrier fba /\
        finite_extension (fb0,fbb) phb /\
        purely_inseparable_extension (fb0,fbb) phb /\
        extension_degree (fb0,fbb) phb = p /\
        (!f. f IN w0 ==> j f IN wa /\ ra(j f) = pha(r0 f)) /\
        (!f. f IN w0 ==> j f IN wb /\ rb(j f) = phb(r0 f)) /\
        e IN wa /\ e IN wb /\ ra e = ring_1 fba /\ rb e = ring_0 fbb /\
        d IN group_carrier(free_abelian_group {P | curve_place (k,l) h P}) /\
        curve_divisor_pushforward (l0,l) j d IN
        curve_principal_divisors (k,l0) hc /\
        gf IN ring_carrier l /\
        (!P. curve_place (k,l) h P
             ==> curve_ord l P gf = &p * dest_frag d P) /\
        cq IN ring_carrier k /\ ~(cq = ring_0 k) /\ abv cq < &1 /\
        a1 IN v /\
        ring_mul k a1 (ring_pow k cq (p - 1)) = ring_of_num k p /\
        ring_div l (ring_sub l gf (ring_1 l)) (h(ring_pow k cq p)) IN wa /\
        ring_div l (ring_sub l gf (ring_1 l)) (h(ring_pow k cq p)) IN wb
        ==> ?x. x IN ring_carrier fba /\
                ra(ring_div l (ring_sub l gf (ring_1 l))
                     (h(ring_pow k cq p))) =
                ring_add fba (ring_pow fba x p)
                             (ring_mul fba (pha(s0 a1)) x)`,
  let alg4 = prove
   (`!f u q:A.
        field f /\ u IN ring_carrier f /\ q IN ring_carrier f /\
        ~(q = ring_0 f)
        ==> ring_add f (ring_1 f)
              (ring_mul f q (ring_div f (ring_sub f u (ring_1 f)) q)) = u`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "ac ch fe0 cst vk av ball pr psm rp0 rpa rpb rest" THEN
  REMOVE_THEN "rest" (DESTRUCT_TAC
   "fin deg jh fea sua fib pib dgb ca cb ea eb rae rbe rest") THEN
  REMOVE_THEN "rest" (DESTRUCT_TAC "dd pf gc od qk q0 q1 av1 a1q xa xb") THEN
  USE_THEN "rp0" (DESTRUCT_TAC "v0 hc0 hr0 su0 k0 rs0 vg0" o
    GEN_REWRITE_RULE I [regular_prolongation]) THEN
  REMOVE_THEN "rpa" (DESTRUCT_TAC "va hca hra sura ka rsa vga" o
    GEN_REWRITE_RULE I [regular_prolongation]) THEN
  REMOVE_THEN "rpb" (DESTRUCT_TAC "vb hcb hrb surb kb rsb vgb" o
    GEN_REWRITE_RULE I [regular_prolongation]) THEN
  USE_THEN "fe0" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(LABEL_TAC "hh0" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  USE_THEN "fin" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `ring_homomorphism (l0,l) (j:B->C)` (LABEL_TAC "hj") THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "fea" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `ring_homomorphism (fb0,fba) (pha:D->E)` (LABEL_TAC "hpa")
  THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "pr" (ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `(v:A->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
   [USE_THEN "vk" (MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    MESON_TAC[SUBRING_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN v
          ==> a IN ring_carrier k /\ (hc:A->B) a IN w0 /\
              (r0:B->D) (hc a) = s0 a`
  (LABEL_TAC "vs") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `(a:A) IN v` THEN
      UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN SET_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num fb0 p:D = ring_0 fb0` (LABEL_TAC "chp") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l0:B ring`; `hc:A->B`; `v:A->bool`; `abv:A->real`;
      `fb0:D ring`; `s0:A->D`; `w0:B->bool`; `r0:B->D`;
      `ring_of_num k p:A`] REGULAR_PROLONGATION_SMALL_CONSTANT) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    USE_THEN "hh0" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    USE_THEN "hr0" (fun th ->
      REWRITE_TAC[REWRITE_RULE[RING_OF_NUM_SUBRING_GENERATED]
       (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:B ring`; `hc:A->B`; `v:A->bool`; `abv:A->real`;
    `fb0:D ring`; `s0:A->D`; `w0:B->bool`; `r0:B->D`; `cq:A`]
    REGULAR_PROLONGATION_SMALL_CONSTANT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `cq:A`; `p:num`]
    ABSOLUTE_VALUE_POW_NONUNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `c:A = ring_pow k cq p` THEN
  SUBGOAL_THEN `(abv:A->real) c < &1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_1_LT THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:B ring`; `hc:A->B`; `v:A->bool`; `abv:A->real`;
    `fb0:D ring`; `s0:A->D`; `w0:B->bool`; `r0:B->D`; `c:A`]
    REGULAR_PROLONGATION_SMALL_CONSTANT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l0:B ring`; `w0:B->bool`; `r0:B->D`; `fb0:D ring`]
    VALUATION_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(hc:A->B) c IN ring_carrier l0 /\ ~(hc c = ring_0 l0) /\
    ~(hc cq = ring_0 l0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l0:B ring`; `hc:A->B`; `c:A`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l0:B ring`; `hc:A->B`; `cq:A`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->C) (hc (c:A)) = h c` (LABEL_TAC "jc") THENL
   [USE_THEN "jh" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->C) c IN ring_carrier l /\ ~(h c = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "jc" (SUBST1_TAC o SYM) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `l0:B ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`l0:B ring`; `l:C ring`; `j:B->C`; `(hc:A->B) c`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add l (ring_1 l)
      (ring_mul l ((h:A->C) c)
         (ring_div l (ring_sub l gf (ring_1 l)) (h c))) = gf`
  (LABEL_TAC "geq") THENL
   [MATCH_MP_TAC alg4 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `eps:C = ring_div l (ring_sub l gf (ring_1 l)) ((h:A->C) c)` THEN
  MP_TAC(ISPECL
   [`j:B->C`; `l0:B ring`; `l:C ring`; `w0:B->bool`; `r0:B->D`;
    `fb0:D ring`; `wa:C->bool`; `ra:C->E`; `fba:E ring`; `wb:C->bool`;
    `rb:C->U`; `fbb:U ring`; `pha:D->E`; `phb:D->U`; `p:num`; `e:C`;
    `eps:C`; `(hc:A->B) c`]
    VALUATION_RESIDUES_NORM_ONE_ADD_INSEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ee:B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "nrm") (LABEL_TAC "ree")))) THEN
  SUBGOAL_THEN
   `algebra_norm (l0,l) (j:B->C) gf IN w0 /\
    (r0:B->D) (algebra_norm (l0,l) j gf) = ring_1 fb0`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "nrm" SUBST1_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL; RING_MUL_LZERO;
                 RING_ADD_RZERO; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:B ring`; `l:C ring`; `hc:A->B`; `h:A->C`; `j:B->C`;
    `w0:B->bool`; `r0:B->D`; `fb0:D ring`; `p:num`; `d:(C->bool)frag`;
    `gf:C`] CURVE_NORM_PRIME_POWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `hh:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:B ring`; `hc:A->B`; `v:A->bool`; `s0:A->D`;
    `w0:B->bool`; `r0:B->D`; `fb0:D ring`; `p:num`; `cq:A`; `a1:A`;
    `hh:B`; `ee:B`] VALUATION_RESIDUE_POW_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `yy:B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "ry")))) THEN
  SUBGOAL_THEN
   `(r0:B->D) yy IN ring_carrier fb0 /\ (s0:A->D) a1 IN ring_carrier fb0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "vs" (MP_TAC o SPEC `a1:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `(pha:D->E) ((r0:B->D) yy)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `fb0:D ring` THEN ASM_REWRITE_TAC[];
    USE_THEN "ree" (SUBST1_TAC o SYM) THEN USE_THEN "ry" SUBST1_TAC THEN
    USE_THEN "hpa" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW; RING_MUL])]);;

(* The half of curve_cover_kummer_residues at the chart (wa,ra): for gf with *)
(* residue 1 on wa, lam = zeta - 1 and c with |c| > |lam|^p the residue of   *)
(* (gf - 1) / c on wa is a p-th power, and that of (gf - 1) / lam^p is       *)
(* x^p - x (wherever the quotients are integral on both charts).             *)

let CURVE_CHART_KUMMER_RESIDUE_BY_NORM = prove
 (`!(k:A ring) (l0:B ring) (l:C ring) hc h (j:B->C) v abv
    (fb0:D ring) s0 w0 r0 (fba:E ring) sa wa ra (fbb:U ring) sb wb rb
    pha phb p zeta d gf e.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l0) hc /\
        (!u. u IN ring_carrier l0 /\ ~(u = ring_0 l0) /\
             (!w. curve_place (k,l0) hc w ==> curve_ord l0 w u = &0)
             ==> ?c. c IN ring_carrier k /\ u = hc c) /\
        valuation_subring k v /\ absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        prime p /\ abv(ring_of_num k p) < &1 /\
        zeta IN ring_carrier k /\ ring_pow k zeta p = ring_1 k /\
        ~(zeta = ring_1 k) /\
        regular_prolongation (k,l0) hc v (fb0,s0) (w0,r0) /\
        regular_prolongation (k,l) h v (fba,sa) (wa,ra) /\
        regular_prolongation (k,l) h v (fbb,sb) (wb,rb) /\
        finite_extension (l0,l) j /\ extension_degree (l0,l) j = p + 1 /\
        (!c. c IN ring_carrier k ==> j(hc c) = h c) /\
        field_extension (fb0,fba) pha /\
        IMAGE pha (ring_carrier fb0) = ring_carrier fba /\
        finite_extension (fb0,fbb) phb /\
        purely_inseparable_extension (fb0,fbb) phb /\
        extension_degree (fb0,fbb) phb = p /\
        (!f. f IN w0 ==> j f IN wa /\ ra(j f) = pha(r0 f)) /\
        (!f. f IN w0 ==> j f IN wb /\ rb(j f) = phb(r0 f)) /\
        e IN wa /\ e IN wb /\ ra e = ring_1 fba /\ rb e = ring_0 fbb /\
        d IN group_carrier(free_abelian_group {P | curve_place (k,l) h P}) /\
        curve_divisor_pushforward (l0,l) j d IN
        curve_principal_divisors (k,l0) hc /\
        gf IN wa /\ ra gf = ring_1 fba /\
        (!P. curve_place (k,l) h P
             ==> curve_ord l P gf = &p * dest_frag d P)
        ==> (!c. c IN ring_carrier k /\ ~(c = ring_0 k) /\
                 abv(ring_sub k zeta (ring_1 k)) pow p < abv c /\
                 ring_div l (ring_sub l gf (ring_1 l)) (h c) IN wa /\
                 ring_div l (ring_sub l gf (ring_1 l)) (h c) IN wb
                 ==> ?x. x IN ring_carrier fba /\
                         ra(ring_div l (ring_sub l gf (ring_1 l)) (h c)) =
                         ring_pow fba x p) /\
            (ring_div l (ring_sub l gf (ring_1 l))
               (h(ring_pow k (ring_sub k zeta (ring_1 k)) p)) IN wa /\
             ring_div l (ring_sub l gf (ring_1 l))
               (h(ring_pow k (ring_sub k zeta (ring_1 k)) p)) IN wb
             ==> ?x. x IN ring_carrier fba /\
                     ra(ring_div l (ring_sub l gf (ring_1 l))
                          (h(ring_pow k (ring_sub k zeta (ring_1 k)) p))) =
                     ring_sub fba (ring_pow fba x p) x)`,
  let alg5 = prove
   (`!f a m:A.
        field f /\ a IN ring_carrier f /\ m IN ring_carrier f /\
        ~(m = ring_0 f)
        ==> ring_mul f (ring_div f a m) m = a`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "ac ch fe0 cst vk av ball pr psm zk zp z1 rp0 rpa rpb rest" THEN
  REMOVE_THEN "rest" (DESTRUCT_TAC
   "fin deg jh fea sua fib pib dgb ca cb ea eb rae rbe rest") THEN
  REMOVE_THEN "rest" (DESTRUCT_TAC "dd pf ga rga od") THEN
  USE_THEN "fe0" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(LABEL_TAC "hh0" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  USE_THEN "fin" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field_extension (k,l) (h:A->C)` (LABEL_TAC "feh") THENL
   [MATCH_MP_TAC FIELD_EXTENSION_EQ THEN
    EXISTS_TAC `(j:B->C) o (hc:A->B)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l0:B ring` THEN
      ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION];
      ASM_SIMP_TAC[o_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k,l) (h:A->C)` (LABEL_TAC "hh") THENL
   [USE_THEN "feh" (MP_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  USE_THEN "fea" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `ring_homomorphism (fb0,fba) (pha:D->E)` (LABEL_TAC "hpa")
  THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "pr" (ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  USE_THEN "pr" (ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `(v:A->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
   [USE_THEN "vk" (MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    MESON_TAC[SUBRING_OF_IMP_SUBSET];
    ALL_TAC] THEN
  USE_THEN "rp0" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [regular_prolongation] th) in
    LABEL_TAC "v0" (el 0 ths) THEN LABEL_TAC "hc0" (el 1 ths) THEN
    LABEL_TAC "hr0" (el 2 ths) THEN LABEL_TAC "rs0" (el 5 ths)) THEN
  USE_THEN "rpa" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [regular_prolongation] th) in
    LABEL_TAC "va" (el 0 ths) THEN LABEL_TAC "hca" (el 1 ths) THEN
    LABEL_TAC "hra" (el 2 ths)) THEN
  MP_TAC(ISPECL [`l0:B ring`; `w0:B->bool`; `r0:B->D`; `fb0:D ring`]
    VALUATION_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:C ring`; `wa:C->bool`; `ra:C->E`; `fba:E ring`]
    VALUATION_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a:A. a IN v
          ==> a IN ring_carrier k /\ (hc:A->B) a IN w0 /\
              (r0:B->D) (hc a) = s0 a /\ s0 a IN ring_carrier fb0`
  (LABEL_TAC "vs") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `(a:A) IN v` THEN
      UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(hc:A->B) a IN w0` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "rs0" (MP_TAC o SPEC `a:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "rs0" (K ALL_TAC) THEN REMOVE_THEN "hc0" (K ALL_TAC) THEN
  SUBGOAL_THEN `(gf:C) IN ring_carrier l` (LABEL_TAC "gc") THENL
   [UNDISCH_TAC `(gf:C) IN wa` THEN
    UNDISCH_TAC `(wa:C->bool) SUBSET ring_carrier l` THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `p:num`; `zeta:A`]
    ROOT_OF_UNITY_SUB_1_RESIDUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `p:num`; `zeta:A`]
    ABSOLUTE_VALUE_ROOT_OF_UNITY_SUB_1) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `lam:A = ring_sub k zeta (ring_1 k)` THEN
  DISCH_THEN(DESTRUCT_TAC "lmk lm0 lm1 lmp") THEN
  DISCH_THEN(X_CHOOSE_THEN `az:A` (X_CHOOSE_THEN `wz:A`
   (DESTRUCT_TAC "azv wzv azp azn"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:B ring`; `hc:A->B`; `v:A->bool`; `abv:A->real`;
    `fb0:D ring`; `s0:A->D`; `w0:B->bool`; `r0:B->D`; `lam:A`]
    REGULAR_PROLONGATION_SMALL_CONSTANT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s0:A->D) az = ring_neg fb0 (ring_1 fb0)` (LABEL_TAC "saz")
  THENL
   [USE_THEN "vs" (MP_TAC o SPEC `az:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "vs" (MP_TAC o SPEC `wz:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k lam (wz:A) IN ring_carrier k /\
      ring_add k (ring_1 k) (ring_mul k lam wz) IN ring_carrier k /\
      ring_mul l0 ((hc:A->B) lam) (hc wz) IN w0 /\
      ring_add l0 (ring_1 l0) (ring_mul l0 (hc lam) (hc wz)) IN w0`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_1; IN_SUBRING_ADD;
                   IN_SUBRING_MUL];
      ALL_TAC] THEN
    REMOVE_THEN "azn" (MP_TAC o AP_TERM `hc:A->B`) THEN
    USE_THEN "hh0" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_NEG th;
                   MATCH_MP RING_HOMOMORPHISM_1 th; RING_1]) THEN
    DISCH_THEN(MP_TAC o AP_TERM `r0:B->D`) THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; RING_MUL_LZERO; RING_ADD_RZERO;
                 RING_MUL_RID; RING_1];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(abv:A->real) c < &1` THENL
     [MP_TAC(ISPECL [`k:A ring`; `c:A`; `p:num`]
        ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `cq:A`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cqp"))) THEN
      SUBGOAL_THEN `~(cq:A = ring_0 k)` ASSUME_TAC THENL
       [DISCH_TAC THEN REMOVE_THEN "cqp" MP_TAC THEN
        ASM_REWRITE_TAC[RING_POW_ZERO];
        ALL_TAC] THEN
      SUBGOAL_THEN `(abv:A->real) c = abv cq pow p` (LABEL_TAC "acq") THENL
       [USE_THEN "cqp" (SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN
        ASM_SIMP_TAC[FIELD_NONTRIVIAL];
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < (abv:A->real) cq` ASSUME_TAC THENL
       [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(abv:A->real) cq < &1` ASSUME_TAC THENL
       [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
        MP_TAC(SPECL [`p:num`; `(abv:A->real) cq`] REAL_POW_LE_1) THEN
        UNDISCH_TAC `(abv:A->real) c < &1` THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `(abv:A->real) lam < abv cq` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT2_REV THEN EXISTS_TAC `p:num` THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        USE_THEN "acq" (SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_pow k (cq:A) (p - 1) IN ring_carrier k /\
        ~(ring_pow k cq (p - 1) = ring_0 k) /\
        &0 < (abv:A->real) cq pow (p - 1)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; REAL_POW_LT]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_div k (ring_of_num k p) (ring_pow k (cq:A) (p - 1)) IN
        ring_carrier k /\
        ring_mul k (ring_div k (ring_of_num k p) (ring_pow k cq (p - 1)))
                   (ring_pow k cq (p - 1)) = ring_of_num k p /\
        abv(ring_div k (ring_of_num k p) (ring_pow k cq (p - 1))) < &1`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_DIV; RING_OF_NUM];
          MATCH_MP_TAC alg5 THEN ASM_REWRITE_TAC[RING_OF_NUM];
          ASM_SIMP_TAC[ABSOLUTE_VALUE_DIV; ABSOLUTE_VALUE_POW; RING_OF_NUM;
                       FIELD_NONTRIVIAL; REAL_LT_LDIV_EQ; REAL_MUL_LID] THEN
          USE_THEN "lmp" (SUBST1_TAC o SYM) THEN
          MATCH_MP_TAC REAL_POW_LT2 THEN ASM_REWRITE_TAC[] THEN
          CONJ_TAC THENL
           [UNDISCH_TAC `2 <= p` THEN ARITH_TAC;
            MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `k:A ring` THEN
            ASM_REWRITE_TAC[]]];
        ALL_TAC] THEN
      ABBREV_TAC
       `a1:A = ring_div k (ring_of_num k p) (ring_pow k cq (p - 1))` THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l0:B ring`; `hc:A->B`; `v:A->bool`; `abv:A->real`;
        `fb0:D ring`; `s0:A->D`; `w0:B->bool`; `r0:B->D`; `a1:A`]
        REGULAR_PROLONGATION_SMALL_CONSTANT) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l0:B ring`; `l:C ring`; `hc:A->B`; `h:A->C`; `j:B->C`;
        `v:A->bool`; `abv:A->real`; `fb0:D ring`; `s0:A->D`; `w0:B->bool`;
        `r0:B->D`; `fba:E ring`; `sa:A->E`; `wa:C->bool`; `ra:C->E`;
        `fbb:U ring`; `sb:A->U`; `wb:C->bool`; `rb:C->U`; `pha:D->E`;
        `phb:D->U`; `p:num`; `d:(C->bool)frag`; `gf:C`; `e:C`; `cq:A`;
        `a1:A`] CURVE_CHART_RESIDUE_BY_NORM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:E` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `x:E` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "hpa" (fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_POW];
      SUBGOAL_THEN
       `ring_inv k (c:A) IN ring_carrier k /\ ring_inv k c IN v`
      STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_INV]; DISCH_TAC] THEN
        ASM_SIMP_TAC[ABSOLUTE_VALUE_INV] THEN
        MATCH_MP_TAC REAL_INV_LE_1 THEN
        ASM_REWRITE_TAC[GSYM REAL_NOT_LT];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_div l (ring_sub l gf (ring_1 l)) ((h:A->C) c) =
        ring_mul l (ring_sub l gf (ring_1 l)) (h(ring_inv k c))`
      SUBST1_TAC THENL
       [REWRITE_TAC[ring_div] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
        MP_TAC(ISPECL [`k:A ring`; `l:C ring`; `h:A->C`]
          RING_HOMOMORPHISM_INV) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[FIELD_UNIT];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(h:A->C) (ring_inv k c) IN wa /\ ring_sub l gf (ring_1 l) IN wa`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[IN_SUBRING_SUB]; ALL_TAC] THEN
      SUBGOAL_THEN `(ra:C->E) (h (ring_inv k (c:A))) IN ring_carrier fba`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `ring_0 fba:E` THEN
      ASM_SIMP_TAC[RING_0; RING_POW_ZERO; RING_SUB_REFL; RING_1;
                   RING_MUL_LZERO]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l0:B ring`; `l:C ring`; `hc:A->B`; `h:A->C`; `j:B->C`;
      `v:A->bool`; `abv:A->real`; `fb0:D ring`; `s0:A->D`; `w0:B->bool`;
      `r0:B->D`; `fba:E ring`; `sa:A->E`; `wa:C->bool`; `ra:C->E`;
      `fbb:U ring`; `sb:A->U`; `wb:C->bool`; `rb:C->U`; `pha:D->E`;
      `phb:D->U`; `p:num`; `d:(C->bool)frag`; `gf:C`; `e:C`; `lam:A`;
      `az:A`] CURVE_CHART_RESIDUE_BY_NORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:E` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:E` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "hpa" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th;
                   MATCH_MP RING_HOMOMORPHISM_1 th; RING_1]) THEN
    MATCH_MP_TAC(RING_RULE
     `x IN ring_carrier r /\ y IN ring_carrier r
      ==> ring_add r y (ring_mul r (ring_neg r (ring_1 r)) x):A =
          ring_sub r y x`) THEN
    ASM_SIMP_TAC[RING_POW]]);;

(* ========================================================================= *)
(* THE THEOREM: both charts, by the norms along two embeddings al and be of  *)
(* l0 in l. On residues al is onto on the first chart (pa1) and purely       *)
(* inseparable of degree p on the second (pa2); be is onto on the second     *)
(* (pb2) and purely inseparable of degree p on the first (pb1). An element   *)
(* with the residues 1 and 0 exists because pb1 is not onto while pa1 and    *)
(* pb2 are (VALUATION_RESIDUES_SEPARATING_ELEMENT).                          *)
(* ========================================================================= *)

let CURVE_COVER_KUMMER_RESIDUES_BY_NORMS = prove
 (`!(k:A ring) (l0:B ring) (l:C ring) hc h (al:B->C) (be:B->C) v abv
    (fb0:D ring) s0 w0 r0 (fb:E ring) s w1 r1 w2 r2
    (pa1:D->E) (pa2:D->E) (pb1:D->E) (pb2:D->E) p zeta d gf.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l0) hc /\
        (!u. u IN ring_carrier l0 /\ ~(u = ring_0 l0) /\
             (!w. curve_place (k,l0) hc w ==> curve_ord l0 w u = &0)
             ==> ?c. c IN ring_carrier k /\ u = hc c) /\
        valuation_subring k v /\ absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        prime p /\ abv(ring_of_num k p) < &1 /\
        zeta IN ring_carrier k /\ ring_pow k zeta p = ring_1 k /\
        ~(zeta = ring_1 k) /\
        regular_prolongation (k,l0) hc v (fb0,s0) (w0,r0) /\
        regular_prolongation (k,l) h v (fb,s) (w1,r1) /\
        regular_prolongation (k,l) h v (fb,s) (w2,r2) /\
        finite_extension (l0,l) al /\ extension_degree (l0,l) al = p + 1 /\
        (!c. c IN ring_carrier k ==> al(hc c) = h c) /\
        finite_extension (l0,l) be /\ extension_degree (l0,l) be = p + 1 /\
        (!c. c IN ring_carrier k ==> be(hc c) = h c) /\
        field_extension (fb0,fb) pa1 /\
        IMAGE pa1 (ring_carrier fb0) = ring_carrier fb /\
        finite_extension (fb0,fb) pa2 /\
        purely_inseparable_extension (fb0,fb) pa2 /\
        extension_degree (fb0,fb) pa2 = p /\
        finite_extension (fb0,fb) pb1 /\
        purely_inseparable_extension (fb0,fb) pb1 /\
        extension_degree (fb0,fb) pb1 = p /\
        field_extension (fb0,fb) pb2 /\
        IMAGE pb2 (ring_carrier fb0) = ring_carrier fb /\
        (!f. f IN w0 ==> al f IN w1 /\ r1(al f) = pa1(r0 f)) /\
        (!f. f IN w0 ==> al f IN w2 /\ r2(al f) = pa2(r0 f)) /\
        (!f. f IN w0 ==> be f IN w1 /\ r1(be f) = pb1(r0 f)) /\
        (!f. f IN w0 ==> be f IN w2 /\ r2(be f) = pb2(r0 f)) /\
        d IN group_carrier(free_abelian_group {P | curve_place (k,l) h P}) /\
        curve_divisor_pushforward (l0,l) al d IN
        curve_principal_divisors (k,l0) hc /\
        curve_divisor_pushforward (l0,l) be d IN
        curve_principal_divisors (k,l0) hc /\
        gf IN w1 /\ gf IN w2 /\ r1 gf = ring_1 fb /\ r2 gf = ring_1 fb /\
        (!P. curve_place (k,l) h P
             ==> curve_ord l P gf = &p * dest_frag d P)
        ==> curve_cover_kummer_residues (k,l) h abv fb (w1,r1) (w2,r2) p
              (ring_sub k zeta (ring_1 k)) gf`,
  let lem = prove
   (`!(r0:B->D) w0 (ph:D->E) c0 c1 y.
        IMAGE r0 w0 = c0 /\ IMAGE ph c0 = c1 /\ y IN c1
        ==> ?f. f IN w0 /\ ph(r0 f) = y`,
    SET_TAC[]) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "ac ch fe0 cst vk av ball pr psm zk zp z1 rp0 rp1 rp2 rest" THEN
  REMOVE_THEN "rest" (DESTRUCT_TAC
   "fia dga jha fib dgb jhb fea1 sua1 fia2 pia2 dga2 fib1 pib1 dgb1 rest")
  THEN
  REMOVE_THEN "rest" (DESTRUCT_TAC
   "feb2 sub2 ca1 ca2 cb1 cb2 dd pfa pfb g1 g2 rg1 rg2 od") THEN
  USE_THEN "pr" (ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  USE_THEN "rp0" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [regular_prolongation] th) in
    LABEL_TAC "su0" (el 3 ths)) THEN
  USE_THEN "rp1" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [regular_prolongation] th) in
    LABEL_TAC "v1" (el 0 ths) THEN LABEL_TAC "hr1" (el 2 ths) THEN
    LABEL_TAC "k1" (el 4 ths)) THEN
  USE_THEN "rp2" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [regular_prolongation] th) in
    LABEL_TAC "v2" (el 0 ths) THEN LABEL_TAC "hr2" (el 2 ths) THEN
    LABEL_TAC "k2" (el 4 ths)) THEN
  SUBGOAL_THEN `!f. f IN w0 ==> (r0:B->D) f IN ring_carrier fb0`
  (LABEL_TAC "r0c") THENL
   [USE_THEN "su0" (SUBST1_TAC o SYM) THEN SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (fb0,fb) (pb1:D->E)` ASSUME_TAC THENL
   [USE_THEN "fib1" (MP_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
    REWRITE_TAC[field_extension] THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?u:E. u IN ring_carrier fb /\
          !y. y IN ring_carrier fb0 ==> ~((pb1:D->E) y = u)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `~(IMAGE (pb1:D->E) (ring_carrier fb0) = ring_carrier fb)` MP_TAC
    THENL
     [MP_TAC(ISPECL [`pb1:D->E`; `fb0:D ring`; `fb:E ring`]
        EXTENSION_DEGREE_EQ_1) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC FINITE_IMP_FIELD_EXTENSION THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "dgb1" SUBST1_TAC THEN UNDISCH_TAC `2 <= p` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier fb0 ==> (pb1:D->E) y IN ring_carrier fb`
    MP_TAC THENL
     [X_GEN_TAC `y:D` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `fb0:D ring` THEN ASM_REWRITE_TAC[];
      SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:C ring`; `w1:C->bool`; `r1:C->E`; `fb:E ring`; `w2:C->bool`;
    `r2:C->E`; `fb:E ring`; `IMAGE (be:B->C) w0`; `u:E`]
    VALUATION_RESIDUES_SEPARATING_ELEMENT) THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE; EXISTS_IN_IMAGE] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `y:E` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`r0:B->D`; `w0:B->bool`; `pa1:D->E`; `ring_carrier (fb0:D ring)`;
        `ring_carrier (fb:E ring)`; `y:E`] lem) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `f:B`
       (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
      EXISTS_TAC `(al:B->C) f` THEN ASM_SIMP_TAC[];
      X_GEN_TAC `f:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `y:E` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`r0:B->D`; `w0:B->bool`; `pb2:D->E`; `ring_carrier (fb0:D ring)`;
        `ring_carrier (fb:E ring)`; `y:E`] lem) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `f:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `e:C` STRIP_ASSUME_TAC)] THEN
  REMOVE_THEN "k1" (K ALL_TAC) THEN REMOVE_THEN "k2" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`l:C ring`; `w1:C->bool`; `r1:C->E`; `fb:E ring`]
    VALUATION_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:C ring`; `w2:C->bool`; `r2:C->E`; `fb:E ring`]
    VALUATION_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub l (ring_1 l) e IN w2 /\ ring_sub l (ring_1 l) (e:C) IN w1 /\
    (r2:C->E) (ring_sub l (ring_1 l) e) = ring_1 fb /\
    (r1:C->E) (ring_sub l (ring_1 l) e) = ring_0 fb`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_SUB; RING_SUB_REFL; RING_SUB_RZERO; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:B ring`; `l:C ring`; `hc:A->B`; `h:A->C`; `al:B->C`;
    `v:A->bool`; `abv:A->real`; `fb0:D ring`; `s0:A->D`; `w0:B->bool`;
    `r0:B->D`; `fb:E ring`; `s:A->E`; `w1:C->bool`; `r1:C->E`;
    `fb:E ring`; `s:A->E`; `w2:C->bool`; `r2:C->E`; `pa1:D->E`;
    `pa2:D->E`; `p:num`; `zeta:A`; `d:(C->bool)frag`; `gf:C`; `e:C`]
    CURVE_CHART_KUMMER_RESIDUE_BY_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "c1") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:B ring`; `l:C ring`; `hc:A->B`; `h:A->C`; `be:B->C`;
    `v:A->bool`; `abv:A->real`; `fb0:D ring`; `s0:A->D`; `w0:B->bool`;
    `r0:B->D`; `fb:E ring`; `s:A->E`; `w2:C->bool`; `r2:C->E`;
    `fb:E ring`; `s:A->E`; `w1:C->bool`; `r1:C->E`; `pb2:D->E`;
    `pb1:D->E`; `p:num`; `zeta:A`; `d:(C->bool)frag`; `gf:C`;
    `ring_sub l (ring_1 l) (e:C)`]
    CURVE_CHART_KUMMER_RESIDUE_BY_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "c2") THEN
  REWRITE_TAC[curve_cover_kummer_residues] THEN CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN STRIP_TAC THEN
    REMOVE_THEN "c1" (MP_TAC o SPEC `c:A` o CONJUNCT1) THEN
    REMOVE_THEN "c2" (MP_TAC o SPEC `c:A` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    STRIP_TAC THEN
    REMOVE_THEN "c1" (MP_TAC o CONJUNCT2) THEN
    REMOVE_THEN "c2" (MP_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

the_interface := mg_cover_norm_kummer_saved_interface;;
type_invention_error := mg_cover_norm_kummer_saved_tie;;
