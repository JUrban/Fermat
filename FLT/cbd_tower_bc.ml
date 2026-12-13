(* ========================================================================= *)
(* Langlands-Tunnell at 3: formal base change along the tower Qr -> K -> K6  *)
(* inside L. Here L is a number field, Q0 = subfield_generated L {} its      *)
(* prime subfield, K and K6 the fixed fields of lt_det_ker L e and           *)
(* lt_quat_h L e, and Qr =                                                   *)
(* subfield_generated real_ring {} the rational numbers.                     *)
(*                                                                           *)
(* PART 1, GENERAL LEMMAS.                                                   *)
(*   SATAKE_POW_SATAKE_POW: the composition law of the Satake power sums in  *)
(*     a commutative ring, P_n(P_m(a,b),b^m) = P_(m n)(a,b)                  *)
(*   RING_ISOMORPHISM_PRIME_SUBFIELDS: a ring homomorphism of the prime      *)
(*     subfield of a field into a field is an isomorphism onto the prime     *)
(*     subfield of the target                                                *)
(*                                                                           *)
(* PART 2, GENERAL STATEMENTS OF FLT.                                        *)
(*   FORMAL_BASE_CHANGE_ISOMORPHIC_BASE  the base field may be replaced by   *)
(*     an isomorphic copy, the eigenvalues being pulled back                 *)
(*   FORMAL_BASE_CHANGE_AGREES  formal base change respects agreement away   *)
(*     from a finite set of primes                                           *)
(*   FORMAL_BASE_CHANGE_TRANSITIVE  formal base change in a tower            *)
(*     k0 -> k -> l is the formal base change along the composite            *)
(*                                                                           *)
(* PART 3, THE TOWER.                                                        *)
(*   LTBC_AGREES_CHAIN      a chain of three agreements                      *)
(*   LT_RAT_PRIME_PULLBACK  under a homomorphism hq of Qr into a field k the *)
(*                          ideal lt_rat_prime k p pulls back to             *)
(*                          lt_rat_prime real_ring p                         *)
(*   LTBC_BASE_CHANGE_RATIONAL  for number fields k -> l and a homomorphism  *)
(*                          hq of Qr into k: a system over Qr whose formal   *)
(*                          base change to k agrees with a system whose      *)
(*                          formal base change to l agrees with x gives a    *)
(*                          system over the prime subfield of k, with the    *)
(*                          same values at the rational primes, whose formal *)
(*                          base change to l agrees with x                   *)
(*   LT_BASE_CHANGE_TOWER   the statement G1_BC with the one                 *)
(*                          hypothesis of cbd_cyclic_extension that is used, *)
(*                          and for all primes                               *)
(*                                                                           *)
(* The statement G1_BC itself contains cbd_cyclic_extension of               *)
(* FLT/cbd_defs.ml; it follows from LT_BASE_CHANGE_TOWER by that             *)
(* definition (FLT/cbd_tower_bc_join.ml, which loads cbd_defs.ml).           *)
(*                                                                           *)
(* Method. The eigenvalues over Q0 are DEFINED as the pull-backs of those    *)
(* over Qr along hq, which is an isomorphism of Qr onto Q0                   *)
(* (RING_ISOMORPHISM_PRIME_SUBFIELDS); so the formal base change from Q0 to  *)
(* K is the given one from Qr (FORMAL_BASE_CHANGE_ISOMORPHIC_BASE), it       *)
(* agrees with the middle system, the agreement goes up to K6                *)
(* (FORMAL_BASE_CHANGE_AGREES: finitely many primes lie above a prime, and   *)
(* the prime below a nonzero prime is a nonzero prime), and the two steps    *)
(* compose (FORMAL_BASE_CHANGE_TRANSITIVE: the residue degrees multiply,     *)
(* NUMBER_FIELD_RESIDUE_DEGREE_TOWER, and the power sums compose,            *)
(* SATAKE_POW_SATAKE_POW). Nothing of the Galois hypotheses on L is used.    *)
(*                                                                           *)
(* Loading: the three needs lines below (all inside the closure of           *)
(* FLT/cbd_defs.ml, so the file also loads after cbd_defs.ml); the file      *)
(* pins the numeral priorities after them and restores the interface at its  *)
(* end. type_invention_error is off before every needs line and on for the   *)
(* text of this file; the entry value is put back at the end.                *)
(* ========================================================================= *)

let cbd_tower_bc_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/eigensystem.ml";;
type_invention_error := false;;
needs "FLT/ltgalois.ml";;
type_invention_error := false;;
needs "FLT/cusprealization.ml";;
type_invention_error := true;;

let cbd_tower_bc_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* PART 1. GENERAL LEMMAS.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The composition law of the Satake power sums in a commutative ring. The   *)
(* two local lemmas are the texts of SATAKE_POW_IN_CARRIER and               *)
(* SATAKE_POW_ADD_SUB of FLT/cbd_lp_transport.ml (the power sums lie in      *)
(* the ring; the product rule P_(i+j) = P_i P_j - e^j P_(i-j) for j <= i), a *)
(* file above FLT/cbd_defs.ml that this file does not load.                  *)
(* ------------------------------------------------------------------------- *)

let SATAKE_POW_SATAKE_POW =
  let in_carrier = prove
   (`!(r:A ring) (n:num) s e.
          s IN ring_carrier r /\ e IN ring_carrier r
          ==> satake_pow r n s e IN ring_carrier r`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!q:num. satake_pow r q (s:A) e IN ring_carrier r /\
              satake_pow r (q + 1) s e IN ring_carrier r`
     (fun th -> REWRITE_TAC[th]) THEN
    INDUCT_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES; satake_pow] THEN ASM_REWRITE_TAC[RING_OF_NUM];
      POP_ASSUM STRIP_ASSUME_TAC THEN
      ASM_REWRITE_TAC[ADD1; ARITH_RULE `((q:num) + 1) + 1 = q + 2`;
                      satake_pow] THEN
      ASM_SIMP_TAC[RING_SUB; RING_MUL]]) in
  let add_sub =
    let lemma0 = RING_RULE
     `!(r:A ring) x.
          x IN ring_carrier r
          ==> x = ring_sub r (ring_mul r x (ring_of_num r 2))
                             (ring_mul r (ring_1 r) x)`
    and lemma1 = RING_RULE
     `!(r:A ring) s e x y.
          s IN ring_carrier r /\ e IN ring_carrier r /\
          x IN ring_carrier r /\ y IN ring_carrier r
          ==> ring_sub r (ring_mul r s y) (ring_mul r e x) =
              ring_sub r (ring_mul r y s) (ring_mul r e x)`
    and lemma2 = RING_RULE
     `!(r:A ring) s e p pm pm1 em pd pd1.
          s IN ring_carrier r /\ e IN ring_carrier r /\
          p IN ring_carrier r /\ pm IN ring_carrier r /\
          pm1 IN ring_carrier r /\ em IN ring_carrier r /\
          pd IN ring_carrier r /\ pd1 IN ring_carrier r
          ==> ring_sub r
                (ring_mul r s
                   (ring_sub r (ring_mul r p pm1)
                               (ring_mul r (ring_mul r em e) pd1)))
                (ring_mul r e
                   (ring_sub r (ring_mul r p pm)
                      (ring_mul r em
                         (ring_sub r (ring_mul r s pd1) (ring_mul r e pd))))) =
              ring_sub r
                (ring_mul r p
                   (ring_sub r (ring_mul r s pm1) (ring_mul r e pm)))
                (ring_mul r (ring_mul r em (ring_mul r e e)) pd)` in
    prove
     (`!(r:A ring) s e (i:num) (j:num).
          s IN ring_carrier r /\ e IN ring_carrier r /\ j <= i
          ==> satake_pow r (i + j) s e =
              ring_sub r (ring_mul r (satake_pow r i s e) (satake_pow r j s e))
                         (ring_mul r (ring_pow r e j)
                                     (satake_pow r (i - j) s e))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!m:num.
          (!n:num. m <= n
               ==> satake_pow r (n + m) (s:A) e =
                   ring_sub r
                     (ring_mul r (satake_pow r n s e) (satake_pow r m s e))
                     (ring_mul r (ring_pow r e m)
                                 (satake_pow r (n - m) s e))) /\
          (!n:num. m + 1 <= n
               ==> satake_pow r (n + (m + 1)) s e =
                   ring_sub r
                     (ring_mul r (satake_pow r n s e)
                                 (satake_pow r (m + 1) s e))
                     (ring_mul r (ring_pow r e (m + 1))
                                 (satake_pow r (n - (m + 1)) s e)))`
      MP_TAC THENL
       [ALL_TAC;
        DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1 o SPEC `j:num`) THEN
        ASM_REWRITE_TAC[]] THEN
      MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
       [CONJ_TAC THENL
         [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
          REWRITE_TAC[ADD_CLAUSES; SUB_0; satake_pow; ring_pow] THEN
          MATCH_MP_TAC lemma0 THEN ASM_SIMP_TAC[in_carrier];
          REWRITE_TAC[ADD_CLAUSES] THEN X_GEN_TAC `n:num` THEN
          GEN_REWRITE_TAC LAND_CONV [LE_EXISTS] THEN
          DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
          REWRITE_TAC[ARITH_RULE `(1 + (d:num)) + 1 = d + 2`;
                      ARITH_RULE `(1 + (d:num)) - 1 = d`;
                      ARITH_RULE `1 + (d:num) = d + 1`] THEN
          REWRITE_TAC[satake_pow] THEN ASM_SIMP_TAC[RING_POW_1] THEN
          MATCH_MP_TAC lemma1 THEN ASM_SIMP_TAC[in_carrier]];
        ALL_TAC] THEN
      X_GEN_TAC `m:num` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "am") (LABEL_TAC "am1")) THEN
      REWRITE_TAC[ADD1] THEN
      CONJ_TAC THENL [USE_THEN "am1" ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[ARITH_RULE `((m:num) + 1) + 1 = m + 2`] THEN
      X_GEN_TAC `n:num` THEN
      GEN_REWRITE_TAC LAND_CONV [LE_EXISTS] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
      REMOVE_THEN "am" (MP_TAC o SPEC `((m:num) + 2) + d`) THEN
      REMOVE_THEN "am1" (MP_TAC o SPEC `((m:num) + 2) + d`) THEN
      REWRITE_TAC[ARITH_RULE `(m:num) + 1 <= (m + 2) + d`;
                  ARITH_RULE `(m:num) <= (m + 2) + d`] THEN
      REWRITE_TAC[ARITH_RULE `(((m:num) + 2) + d) - (m + 1) = d + 1`;
                  ARITH_RULE `(((m:num) + 2) + d) - m = d + 2`;
                  ARITH_RULE `(((m:num) + 2) + d) - (m + 2) = d`] THEN
      REWRITE_TAC[ARITH_RULE
       `(((m:num) + 2) + d) + (m + 2) = ((((m + 2) + d) + m)) + 2`] THEN
      REWRITE_TAC[satake_pow] THEN
      REWRITE_TAC[ARITH_RULE
       `((((m:num) + 2) + d) + m) + 1 = ((m + 2) + d) + (m + 1)`] THEN
      ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1; RING_POW_2] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC lemma2 THEN
      ASM_SIMP_TAC[in_carrier; RING_POW]) in
  prove
   (`!(r:A ring) a b m n.
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> satake_pow r n (satake_pow r m a b) (ring_pow r b m) =
            satake_pow r (m * n) a b`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!q:num. satake_pow r q (satake_pow r m (a:A) b) (ring_pow r b m) =
              satake_pow r (m * q) a b /\
              satake_pow r (q + 1) (satake_pow r m a b) (ring_pow r b m) =
              satake_pow r (m * (q + 1)) a b`
     (fun th -> REWRITE_TAC[th]) THEN
    INDUCT_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES; satake_pow]; ALL_TAC] THEN
    POP_ASSUM STRIP_ASSUME_TAC THEN
    REWRITE_TAC[ADD1; ARITH_RULE `((q:num) + 1) + 1 = q + 2`] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[satake_pow] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `a:A`; `b:A`; `(m:num) * q + m`; `m:num`]
      add_sub) THEN
    ASM_REWRITE_TAC[LE_ADDR; ADD_SUB] THEN
    SUBGOAL_THEN
     `(m:num) * (q + 1) = m * q + m /\ m * (q + 2) = (m * q + m) + m`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_SIMP_TAC[in_carrier]);;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism of the prime subfield of a field k into a field l is  *)
(* an isomorphism onto the prime subfield of l.                              *)
(* ------------------------------------------------------------------------- *)

let RING_ISOMORPHISM_PRIME_SUBFIELDS = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        field k /\ field l /\
        ring_homomorphism (subfield_generated k {},l) h
        ==> ring_isomorphism
              (subfield_generated k {},subfield_generated l {}) h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism(subfield_generated k {},l) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `l:B ring`; `h:A->B`]
    PRIME_SUBFIELD_MONOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
               PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `subfield_generated (k:A ring) {}`; `l:B ring`]
    RING_ISOMORPHISM_ONTO_IMAGE) THEN
  ASM_REWRITE_TAC[ring_image; SUBRING_GENERATED_BY_SUBFIELD_GENERATED]);;

(* ========================================================================= *)
(* PART 2. GENERAL STATEMENTS OF FLT.                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* B2: the base field may be replaced by an isomorphic copy k' (through j),  *)
(* the eigenvalues being pulled back along j. The integers correspond        *)
(* (RING_ISOMORPHISM_RING_OF_INTEGERS), so the residue degrees are the same  *)
(* (the rewriting of RESIDUE_DEGREE_ISOMORPHIC_BASE of FLT/cbd_tower.ml      *)
(* done in place) and the primes below correspond.                           *)
(* ------------------------------------------------------------------------- *)

let FORMAL_BASE_CHANGE_ISOMORPHIC_BASE = prove
 (`!(j:C->A) (h:A->B) (k':C ring) (k:A ring) (l:B ring) (r:R ring)
    N a b N'.
        ring_isomorphism (k',k) j
        ==> formal_base_change (k,l) h r
              (N',
               (\P. a {x | x IN ring_carrier(ring_of_integers k') /\
                           j x IN P}),
               (\P. b {x | x IN ring_carrier(ring_of_integers k') /\
                           j x IN P})) =
            formal_base_change (k',l) (h o j) r (N,a,b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (j:C->A) (ring_carrier(ring_of_integers k')) =
    ring_carrier(ring_of_integers k)`
  (LABEL_TAC "img") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM o
      MATCH_MP RING_ISOMORPHISM_RING_OF_INTEGERS) THEN
    SIMP_TAC[ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P:B->bool.
        {x | x IN ring_carrier(ring_of_integers k') /\
             (j:C->A) x IN
             {y | y IN ring_carrier(ring_of_integers k) /\
                  (h:A->B) y IN P}} =
        {x | x IN ring_carrier(ring_of_integers k') /\ (h o j) x IN P}`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[o_THM] THEN
    USE_THEN "img" MP_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P:B->bool.
        residue_degree (ring_of_integers k',ring_of_integers l)
                       ((h:A->B) o (j:C->A)) P =
        residue_degree (ring_of_integers k,ring_of_integers l) h P`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[residue_degree; IMAGE_o] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[formal_base_change]);;

(* ------------------------------------------------------------------------- *)
(* B4: agreement away from a finite set s of primes of k goes up to l: the   *)
(* exceptional set is the set of the primes of l above the nonzero primes in *)
(* s (finite: NUMBER_FIELD_PRIME_IDEALS_ABOVE), and the prime of k below a   *)
(* nonzero prime of l is a nonzero prime                                     *)
(* (NUMBER_FIELD_PRIME_IDEAL_CONTRACTION).                                   *)
(* ------------------------------------------------------------------------- *)

let FORMAL_BASE_CHANGE_AGREES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (r:R ring) N a b N' a' b'.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        agrees_away_from_finite k (N,a,b) (N',a',b')
        ==> agrees_away_from_finite l
              (formal_base_change (k,l) h r (N,a,b))
              (formal_base_change (k,l) h r (N',a',b'))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[formal_base_change; agrees_away_from_finite] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `s:(A->bool)->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "agr")))))) THEN
  EXISTS_TAC
   `UNIONS (IMAGE (\p. {P | prime_ideal (ring_of_integers l) P /\
                            IMAGE (h:A->B) p SUBSET P})
                  {p | p IN s /\ prime_ideal (ring_of_integers k) p /\
                       ~(p = {ring_0 k})})` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNIONS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_RESTRICT THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
        NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]];
    ALL_TAC] THEN
  X_GEN_TAC `P:B->bool` THEN
  REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM; NOT_EXISTS_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "out"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:(A->bool)->R)
      {x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN P} =
    a' {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P} /\
    (b:(A->bool)->R)
      {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P} =
    b' {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P}`
   (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "agr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "out" (MP_TAC o SPEC
   `{x | x IN ring_carrier(ring_of_integers k) /\ (h:A->B) x IN P}`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* B1 + B3: formal base change in a tower k0 -> k -> l. At every nonzero     *)
(* prime Q of l (no exceptional set), with P1 the prime of k and p0 the      *)
(* prime of k0 below Q: the residue degrees multiply                         *)
(* (NUMBER_FIELD_RESIDUE_DEGREE_TOWER) and the power sums compose            *)
(* (SATAKE_POW_SATAKE_POW, RING_POW_POW).                                    *)
(* ------------------------------------------------------------------------- *)

let FORMAL_BASE_CHANGE_TRANSITIVE = prove
 (`!(k0:A ring) (k:B ring) (l:C ring) (h1:A->B) (h2:B->C) (r:R ring)
    N a b.
        number_field k0 /\ number_field k /\ number_field l /\
        ring_homomorphism (k0,k) h1 /\ ring_homomorphism (k,l) h2 /\
        (!P. prime_ideal (ring_of_integers k0) P /\ ~(P = {ring_0 k0})
             ==> a P IN ring_carrier r /\ b P IN ring_carrier r)
        ==> agrees_away_from_finite l
              (formal_base_change (k,l) h2 r
                 (formal_base_change (k0,k) h1 r (N,a,b)))
              (formal_base_change (k0,l) (h2 o h1) r (N,a,b))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "car")))))) THEN
  REWRITE_TAC[formal_base_change; agrees_away_from_finite; o_THM] THEN
  EXISTS_TAC `{}:(C->bool)->bool` THEN
  REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY] THEN
  X_GEN_TAC `Q:C->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(ring_of_integers k0)
        ==> (h1:A->B) x IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`ring_of_integers k0:A ring`; `ring_of_integers k:B ring`]
     RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `l:C ring`; `h2:B->C`; `Q:C->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  ABBREV_TAC
   `P1 = {x | x IN ring_carrier(ring_of_integers k) /\
              (h2:B->C) x IN Q}` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:A ring`; `k:B ring`; `h1:A->B`; `P1:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  ABBREV_TAC
   `p0 = {x | x IN ring_carrier(ring_of_integers k0) /\
              (h1:A->B) x IN P1}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier(ring_of_integers k0) /\
         (h2:B->C) ((h1:A->B) x) IN Q} = p0`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["p0"; "P1"] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN ring_carrier(ring_of_integers k0)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `k:B ring`; `l:C ring`; `h1:A->B`; `h2:B->C`;
    `P1:B->bool`; `Q:C->bool`] NUMBER_FIELD_RESIDUE_DEGREE_TOWER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o GEN_REWRITE_RULE RAND_CONV [MULT_SYM]) THEN
  REMOVE_THEN "car" (MP_TAC o SPEC `p0:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SATAKE_POW_SATAKE_POW; RING_POW_POW]);;

(* ========================================================================= *)
(* PART 3. THE TOWER.                                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A chain of three agreements: if y agrees with x and with z, and z with w, *)
(* then x agrees with w (the exceptional sets are united).                   *)
(* ------------------------------------------------------------------------- *)

let LTBC_AGREES_CHAIN = prove
 (`!(k:A ring) (x:(A->bool)#((A->bool)->R)#((A->bool)->R)) y z w.
        agrees_away_from_finite k y x /\ agrees_away_from_finite k y z /\
        agrees_away_from_finite k z w
        ==> agrees_away_from_finite k x w`,
  REWRITE_TAC[FORALL_PAIR_THM; agrees_away_from_finite] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `s1:(A->bool)->bool` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `s2:(A->bool)->bool` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `s3:(A->bool)->bool` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `(s1:(A->bool)->bool) UNION s2 UNION s3` THEN
  ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`)) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* B2 at the rational primes: a homomorphism hq of Qr into a field k is an   *)
(* isomorphism onto the prime subfield, the integers correspond and hq maps  *)
(* the number p to p, so the ideal lt_rat_prime k p pulls back to            *)
(* lt_rat_prime real_ring p (for every p, prime or not).                     *)
(* ------------------------------------------------------------------------- *)

let LT_RAT_PRIME_PULLBACK = prove
 (`!(k:A ring) (hq:real->A) p.
        field k /\
        ring_homomorphism (subfield_generated real_ring {},k) hq
        ==> {x | x IN ring_carrier
                       (ring_of_integers(subfield_generated real_ring {})) /\
                 hq x IN lt_rat_prime k p} =
            lt_rat_prime real_ring p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`real_ring`; `k:A ring`; `hq:real->A`]
    RING_ISOMORPHISM_PRIME_SUBFIELDS) THEN
  ASM_REWRITE_TAC[FIELD_REAL_RING] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN `(hq:real->A) (ring_of_num real_ring p) = ring_of_num k p`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `p:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  REWRITE_TAC[lt_rat_prime] THEN
  MP_TAC(ISPECL
   [`ring_of_integers(subfield_generated real_ring {})`;
    `ring_of_integers(subfield_generated (k:A ring) {})`;
    `hq:real->A`; `{ring_of_num real_ring p}`]
   RING_EPIMORPHISM_PREIMAGE_IDEAL_GENERATED) THEN
  ASM_REWRITE_TAC[IMAGE_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_ISOMORPHISM_IMP_EPIMORPHISM THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[SING_SUBSET] THEN
    MP_TAC(ISPECL [`ring_of_integers(subfield_generated real_ring {})`;
                   `p:num`] RING_OF_NUM) THEN
    REWRITE_TAC[RING_OF_INTEGERS; RING_OF_NUM_SUBFIELD_GENERATED];
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM) THEN
    REWRITE_TAC[RING_MONOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[SING_SUBSET] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]]);;

(* ------------------------------------------------------------------------- *)
(* The descent of an eigensystem from the copy Qr of the rationals to the    *)
(* prime subfield of a number field k, in front of a formal base change to   *)
(* an extension l: the system over the prime subfield is                     *)
(* N = the integers, a P = aq (the pull-back of P along hq), b likewise.     *)
(* ------------------------------------------------------------------------- *)

let LTBC_BASE_CHANGE_RATIONAL =
  let lemma = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (r:R ring) x y.
          number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
          agrees_away_from_finite k x y
          ==> agrees_away_from_finite l
                (formal_base_change (k,l) h r x)
                (formal_base_change (k,l) h r y)`,
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MATCH_ACCEPT_TAC FORMAL_BASE_CHANGE_AGREES) in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) (r:R ring) (hq:real->A)
      Nq aq bq N2 a2 b2 w.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        ring_homomorphism (subfield_generated real_ring {},k) hq /\
        (!P. prime_ideal
               (ring_of_integers(subfield_generated real_ring {})) P /\
             ~(P = {ring_0 (subfield_generated real_ring {})})
             ==> aq P IN ring_carrier r /\ bq P IN ring_carrier r) /\
        agrees_away_from_finite k
          (formal_base_change (subfield_generated real_ring {},k) hq r
             (Nq,aq,bq))
          (N2,a2,b2) /\
        agrees_away_from_finite l
          (formal_base_change (k,l) h r (N2,a2,b2)) w
        ==> ?N a b.
              hecke_eigensystem (subfield_generated k {}) r (N,a,b) /\
              agrees_away_from_finite l
                (formal_base_change (subfield_generated k {},l) h r (N,a,b))
                w /\
              !p. aq(lt_rat_prime real_ring p) = a(lt_rat_prime k p) /\
                  bq(lt_rat_prime real_ring p) = b(lt_rat_prime k p)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "car")
         (CONJUNCTS_THEN2 (LABEL_TAC "ag1") (LABEL_TAC "ag2"))))))) THEN
    SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_isomorphism
       (subfield_generated real_ring {},subfield_generated (k:A ring) {})
       (hq:real->A)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_ISOMORPHISM_PRIME_SUBFIELDS THEN
      ASM_REWRITE_TAC[FIELD_REAL_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `number_field(subfield_generated real_ring {}) /\
      number_field(subfield_generated (k:A ring) {}) /\
      field(subfield_generated (k:A ring) {})`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED;
                   FIELD_SUBFIELD_GENERATED] THEN
      MP_TAC(ISPEC `real_ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
      REWRITE_TAC[FIELD_REAL_RING; REAL_RING_CHAR] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      ALL_TAC] THEN
    ABBREV_TAC
     `a = \P. (aq:(real->bool)->R)
               {x | x IN ring_carrier
                          (ring_of_integers
                            (subfield_generated real_ring {})) /\
                    (hq:real->A) x IN P}` THEN
    ABBREV_TAC
     `b = \P. (bq:(real->bool)->R)
               {x | x IN ring_carrier
                          (ring_of_integers
                            (subfield_generated real_ring {})) /\
                    (hq:real->A) x IN P}` THEN
    MAP_EVERY EXISTS_TAC
     [`ring_carrier(ring_of_integers(subfield_generated (k:A ring) {}))`;
      `a:(A->bool)->R`; `b:(A->bool)->R`] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[hecke_eigensystem; RING_IDEAL_CARRIER] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(SET_RULE
         `!c:A. c IN s /\ ~(c = z) ==> ~(s = {z})`) THEN
        EXISTS_TAC `ring_1 (subfield_generated (k:A ring) {})` THEN
        CONJ_TAC THENL
         [MP_TAC(ISPEC `ring_of_integers(subfield_generated (k:A ring) {})`
            RING_1) THEN
          REWRITE_TAC[RING_OF_INTEGERS];
          MATCH_MP_TAC FIELD_NONTRIVIAL THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
      USE_THEN "car" MATCH_MP_TAC THEN
      MP_TAC(ISPECL
       [`subfield_generated real_ring {}`;
        `subfield_generated (k:A ring) {}`;
        `hq:real->A`; `P:A->bool`]
       NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
      REWRITE_TAC[RING_OF_INTEGERS] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
        DISCH_THEN(fun th -> REWRITE_TAC[th])];
      REWRITE_TAC[hecke_eigensystem] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
      MATCH_MP_TAC LTBC_AGREES_CHAIN THEN
      MAP_EVERY EXISTS_TAC
       [`formal_base_change (k:A ring,l:B ring) h (r:R ring)
          (formal_base_change (subfield_generated k {},k) I r
            (ring_carrier(ring_of_integers(subfield_generated k {})),
             a,b))`;
        `formal_base_change (k:A ring,l:B ring) h (r:R ring)
          (N2,a2,b2)`] THEN
      REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`subfield_generated (k:A ring) {}`; `k:A ring`; `l:B ring`;
          `I:A->A`; `h:A->B`; `r:R ring`;
          `ring_carrier(ring_of_integers(subfield_generated (k:A ring) {}))`;
          `a:(A->bool)->R`; `b:(A->bool)->R`]
         FORMAL_BASE_CHANGE_TRANSITIVE) THEN
        ASM_REWRITE_TAC[I_O_ID; RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
        MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL
         [`hq:real->A`; `I:A->A`; `subfield_generated real_ring {}`;
          `subfield_generated (k:A ring) {}`; `k:A ring`; `r:R ring`;
          `Nq:real->bool`; `aq:(real->bool)->R`; `bq:(real->bool)->R`;
          `ring_carrier(ring_of_integers(subfield_generated (k:A ring) {}))`]
         FORMAL_BASE_CHANGE_ISOMORPHIC_BASE) THEN
        ASM_REWRITE_TAC[I_O_ID] THEN DISCH_THEN SUBST1_TAC THEN
        USE_THEN "ag1" ACCEPT_TAC;
        USE_THEN "ag2" ACCEPT_TAC];
      GEN_TAC THEN MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
      ASM_SIMP_TAC[LT_RAT_PRIME_PULLBACK]]);;

(* ------------------------------------------------------------------------- *)
(* LT_BASE_CHANGE_TOWER: the statement G1_BC with the one hypothesis of      *)
(* cbd_cyclic_extension that is used (hq is a ring homomorphism of Qr into   *)
(* K), and the values at ALL rational primes. It is                          *)
(* LTBC_BASE_CHANGE_RATIONAL at k = K, l = K6 (K lies in K6 because          *)
(* lt_quat_h L e is a subset of lt_det_ker L e), with the prime subfield of  *)
(* K rewritten as that of L. Only number_field L of the hypotheses is used.  *)
(* ------------------------------------------------------------------------- *)

let LT_BASE_CHANGE_TOWER = prove
 (`!(L:A ring) (e:(A->A)->int^2^2).
        number_field L /\
        galois_extension(subfield_generated L {},L) I /\
        group_isomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e
        ==> !(hq:real->A) Nq aq bq N2 a2 b2.
               ring_homomorphism
                (subfield_generated real_ring {},
                 subfield_generated L (fixed_field L (lt_det_ker L e)))
                hq /\
               agrees_away_from_finite
                (subfield_generated L (fixed_field L (lt_det_ker L e)))
                (formal_base_change
                  (subfield_generated real_ring {},
                   subfield_generated L (fixed_field L (lt_det_ker L e)))
                  hq complex_ring (Nq,aq,bq))
                (N2,a2,b2) /\
               agrees_away_from_finite
                (subfield_generated L (fixed_field L (lt_quat_h L e)))
                (formal_base_change
                  (subfield_generated L (fixed_field L (lt_det_ker L e)),
                   subfield_generated L (fixed_field L (lt_quat_h L e)))
                  I complex_ring (N2,a2,b2))
                (eigensystem_map lt_iota
                  (lt_lift_trace_seed L e (lt_quat_h L e)))
               ==> ?N a b.
                     hecke_eigensystem (subfield_generated L {})
                                       complex_ring (N,a,b) /\
                     agrees_away_from_finite
                      (subfield_generated L (fixed_field L (lt_quat_h L e)))
                      (formal_base_change
                        (subfield_generated L {},
                         subfield_generated L
                           (fixed_field L (lt_quat_h L e)))
                        I complex_ring (N,a,b))
                      (eigensystem_map lt_iota
                        (lt_lift_trace_seed L e (lt_quat_h L e))) /\
                     !p. prime p
                         ==> aq(lt_rat_prime real_ring p) =
                             a(lt_rat_prime L p) /\
                             bq(lt_rat_prime real_ring p) =
                             b(lt_rat_prime L p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated (L:A ring)
       (fixed_field L (lt_det_ker L (e:(A->A)->int^2^2)))`;
    `subfield_generated (L:A ring)
       (fixed_field L (lt_quat_h L (e:(A->A)->int^2^2)))`;
    `I:A->A`; `complex_ring`; `hq:real->A`;
    `Nq:real->bool`; `aq:(real->bool)->complex`;
    `bq:(real->bool)->complex`;
    `N2:A->bool`; `a2:(A->bool)->complex`; `b2:(A->bool)->complex`;
    `eigensystem_map lt_iota
       (lt_lift_trace_seed (L:A ring) (e:(A->A)->int^2^2)
          (lt_quat_h L e))`]
   LTBC_BASE_CHANGE_RATIONAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED; COMPLEX_RING_CLAUSES;
                 IN_UNIV] THEN
    MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    MATCH_MP_TAC FIXED_FIELD_ANTIMONO THEN
    REWRITE_TAC[lt_quat_h; INTER_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  REWRITE_TAC[lt_rat_prime; PRIME_SUBFIELD_SUBFIELD_GENERATED;
              RING_OF_NUM_SUBFIELD_GENERATED] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

the_interface := cbd_tower_bc_saved_interface;;
type_invention_error := cbd_tower_bc_saved_tie;;
