(* ========================================================================= *)
(* The Frobenius map on ideles outside a set of primes. For a Galois         *)
(* extension l/k of number fields through h and a set S of nonzero primes of *)
(* O_k, idele_frobenius_outside (k,l) h S x is the product over the nonzero  *)
(* primes P of O_k outside S of Frob_P^(v_P(x_P)) in Gal(l/k). Here v_P(x_P) *)
(* is the valuation of the P-component of the idele x                        *)
(* (finite_adele_valuation of FLT/adeles.ml), which vanishes at almost all   *)
(* P, and Frob_P is frobenius_element of ANT/decomposition.ml at a prime of  *)
(* O_l over P chosen by @. This is the map art_S of Artin's reciprocity law; *)
(* the cyclotomic case, the crossing argument and the reciprocity law are    *)
(* stated with it.                                                           *)
(*                                                                           *)
(* Section 1. For every nonzero prime Q of O_l, ramified or not, the         *)
(* Frobenius element lies in the decomposition group of Q                    *)
(* (NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP): some element of D_Q *)
(* induces the q-power map on the residue field                              *)
(* (DECOMPOSITION_GROUP_FROBENIUS_EXISTS), and frobenius_element chooses     *)
(* one. Hence Frob_Q x - x^N(p) is in Q for x in O_l                         *)
(* (NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE, with                          *)
(* IDEAL_NORM_RESIDUE_IMAGE). If Gal(l/k) is abelian and the inertia group   *)
(* of Q is trivial, the Frobenius elements of all the primes over the same   *)
(* prime of O_k agree (NUMBER_FIELD_FROBENIUS_ELEMENT_ABELIAN), since they   *)
(* are conjugate (NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE,                      *)
(* FROBENIUS_ELEMENT_CONJUGATE). If f x - x^q is in Q for x in O_l, so is    *)
(* f^n x - x^(q^n) (GALOIS_GROUP_POW_CONGRUENCE). With trivial inertia at Q, *)
(* an element of D_Q is determined by its action modulo Q: an element of     *)
(* Gal(l/k) congruent to it on O_l is equal to it                            *)
(* (DECOMPOSITION_GROUP_CONGRUENT_GALOIS_EQ).                                *)
(*                                                                           *)
(* For a ring homomorphism g from l into a field l', l/k normal and an       *)
(* automorphism s of l' fixing g(k), some t in Gal(l/k) has s o g = g o t on *)
(* l (GALOIS_GROUP_RESTRICT_EMBEDDING, by NORMAL_EXTENSION_IMAGES_EQ). If j  *)
(* maps k to k' with g o h = h' o j, this gives a homomorphism from          *)
(* Gal(l'/k') to Gal(l/k), and elements of Gal(l/k) that agree through g are *)
(* equal (GALOIS_GROUP_RESTRICTION_EMBEDDING); so if e/k is cyclic and only  *)
(* the identity of Gal(m/l) fixes the image of e in m, then Gal(m/l) is      *)
(* cyclic (GALOIS_GROUP_COMPOSITUM_CYCLIC). For number fields, a nonzero     *)
(* prime P of O_k' and a prime Q of O_l' over it, with trivial inertia at    *)
(* the contraction Q0 of Q to O_l, Frob_Q restricts to Frob_Q0^f, where f is *)
(* the residue degree of P over its contraction p                            *)
(* (NUMBER_FIELD_FROBENIUS_ELEMENT_RESTRICT): both induce x |-> x^N(P)       *)
(* modulo Q0, and N(P) = N(p)^f                                              *)
(* (RING_OF_INTEGERS_IDEAL_NORM_PRIME).                             *)
(*                                                                           *)
(* Section 2. For Gal(l/k) abelian, idele_frobenius_outside (k,l) h S is a   *)
(* homomorphism from the ideles of k to Gal(l/k)                             *)
(* (IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM): the valuations are additive on    *)
(* ideles (FINITE_ADELE_VALUATION_MUL), and a finitely supported product in  *)
(* an abelian group is multiplicative (ABELIAN_GROUP_SUM_MUL). At a prime P  *)
(* with trivial inertia above it, the factor at P is the Frobenius of any    *)
(* prime over P (IDELE_FROBENIUS_OUTSIDE_PRIME), so the choice made by @     *)
(* does not matter there. If no prime outside S ramifies in l, the map kills *)
(* the idelic norms from l (IDELE_FROBENIUS_OUTSIDE_IDELIC_NORM): v_P of the *)
(* norm of y is the sum over the Q over P of f(Q|P) v_Q(y)                   *)
(* (FINITE_IDELIC_NORM_VALUATION), and Frob_P has order f. The map is        *)
(* functorial (IDELE_FROBENIUS_OUTSIDE_RESTRICTION): for l'/k' abelian over  *)
(* l/k as in section 1 and S' the primes of k' whose contraction to k is in  *)
(* S, art_S'(u) restricted to l is art_S of the idelic norm of u. Prime by   *)
(* prime this is NUMBER_FIELD_FROBENIUS_ELEMENT_RESTRICT; the two finitely   *)
(* supported products are compared over the fibres of the contraction map    *)
(* (ITERATE_IMAGE_GEN), with ABELIAN_GROUP_ZPOW_ISUM for the powers. The map *)
(* outside S equals the one outside S' when the nonzero primes of S' are in  *)
(* S and the idele has valuation 0 at the nonzero primes of S outside S'     *)
(* (IDELE_FROBENIUS_OUTSIDE_SUPERSET, by GROUP_SUM_SUPERSET).                *)
(*                                                                           *)
(* The file loads FLT/adele_ring.ml, FLT/adele_basechange.ml (idelic_norm)   *)
(* and ANT/nf_decomposition.ml.                                              *)
(* ========================================================================= *)

needs "FLT/adele_ring.ml";;
needs "FLT/adele_basechange.ml";;
needs "ANT/nf_decomposition.ml";;

(* ------------------------------------------------------------------------- *)
(* Frobenius elements at the primes of a Galois extension of number fields,  *)
(* and their restriction along embeddings                                    *)
(* (NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP,                      *)
(* NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE,                                *)
(* NUMBER_FIELD_FROBENIUS_ELEMENT_ABELIAN, GALOIS_GROUP_POW_CONGRUENCE,      *)
(* DECOMPOSITION_GROUP_CONGRUENT_GALOIS_EQ, GALOIS_GROUP_RESTRICT_EMBEDDING, *)
(* GALOIS_GROUP_RESTRICTION_EMBEDDING,                                       *)
(* NUMBER_FIELD_FROBENIUS_ELEMENT_RESTRICT).                                 *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP = prove
 (`!(h:A->B) k l p Q.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q
        ==> frobenius_element (k,l) h (ring_of_integers l) Q
            IN group_carrier(decomposition_group(k,l) h Q) /\
            frobenius_element (k,l) h (ring_of_integers l) Q
            IN group_carrier(galois_group(k,l) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `ring_of_integers l:B ring`;
                 `Q:B->bool`] DECOMPOSITION_GROUP_FROBENIUS_EXISTS) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN
  ANTS_TAC THENL [MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS]; ALL_TAC] THEN
  REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  REWRITE_TAC[GSYM frobenius_element] THEN SIMP_TAC[]);;

let NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE = prove
 (`!(h:A->B) k l p Q.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q
        ==> frobenius_element (k,l) h (ring_of_integers l) Q
            IN group_carrier(decomposition_group(k,l) h Q) /\
            !x. x IN ring_carrier(ring_of_integers l)
                ==> ring_sub l (frobenius_element (k,l) h (ring_of_integers l)
                                 Q x)
                     (ring_pow l x (ideal_norm (ring_of_integers k) p)) IN Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `Q:B->bool`]
    IDEAL_NORM_RESIDUE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `ring_of_integers l:B ring`;
                 `Q:B->bool`] DECOMPOSITION_GROUP_FROBENIUS_EXISTS) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN
  ANTS_TAC THENL [MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS]; ALL_TAC] THEN
  REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  REWRITE_TAC[GSYM frobenius_element] THEN SIMP_TAC[]);;

let NUMBER_FIELD_FROBENIUS_ELEMENT_ABELIAN = prove
 (`!(h:A->B) k l p Q Q'.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
        prime_ideal (ring_of_integers l) Q' /\ IMAGE h p SUBSET Q' /\
        group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) = {I}
        ==> frobenius_element (k,l) h (ring_of_integers l) Q' =
            frobenius_element (k,l) h (ring_of_integers l) Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                 `Q:B->bool`; `Q':B->bool`]
    NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B->B` (CONJUNCTS_THEN2 ASSUME_TAC
    (SUBST1_TAC o SYM))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `ring_of_integers l:B ring`;
                 `Q:B->bool`; `f:B->B`] FROBENIUS_ELEMENT_CONJUGATE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN
  ANTS_TAC THENL [MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `fr = frobenius_element (k,l) (h:A->B) (ring_of_integers l) Q` THEN
  REWRITE_TAC[o_ASSOC] THEN
  UNDISCH_TAC `abelian_group(galois_group(k,l) (h:A->B))` THEN
  REWRITE_TAC[abelian_group] THEN
  DISCH_THEN(MP_TAC o SPECL [`f:B->B`; `fr:B->B`]) THEN
  ASM_REWRITE_TAC[last(CONJUNCTS GALOIS_GROUP)] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM o_ASSOC] THEN
  MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `f:B->B`] GROUP_MUL_RINV) THEN
  ASM_REWRITE_TAC[GALOIS_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[I_O_ID]);;

let GALOIS_GROUP_POW_CONGRUENCE = prove
 (`!(h:A->B) k l Q f q.
        ring_ideal (ring_of_integers l) Q /\
        f IN group_carrier(galois_group(k,l) h) /\
        (!y. y IN ring_carrier(ring_of_integers l)
             ==> f y IN ring_carrier(ring_of_integers l)) /\
        (!y. y IN ring_carrier(ring_of_integers l)
             ==> ring_sub l (f y) (ring_pow l y q) IN Q)
        ==> !n y. y IN ring_carrier(ring_of_integers l)
                  ==> ring_sub l (group_pow (galois_group(k,l) h) f n y)
                       (ring_pow l y (q EXP n)) IN Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `O = ring_of_integers(l:B ring)` THEN
  SUBGOAL_THEN
   `ring_sub (l:B ring) = ring_sub O /\ ring_pow (l:B ring) = ring_pow O`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [EXPAND_TAC "O" THEN REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  ABBREV_TAC `c = ring_coset (O:B ring) Q` THEN
  SUBGOAL_THEN `ring_homomorphism(O:B ring,quotient_ring O Q) c`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier O /\ y IN ring_carrier O
          ==> (ring_sub O x y IN Q <=> (c:B->B->bool) x = c y)`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN SIMP_TAC[RING_COSET_EQ] THEN
    ASM_SIMP_TAC[RING_COSET_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n y. y IN ring_carrier O
          ==> group_pow (galois_group(k,l) (h:A->B)) f n y IN ring_carrier O /\
              (c:B->B->bool) (group_pow (galois_group(k,l) h) f n y) =
              ring_pow (quotient_ring O Q) (c y) (q EXP n)`
  (fun th -> REPEAT STRIP_TAC THEN
             MP_TAC(SPECL [`n:num`; `y:B`] th) THEN ASM_REWRITE_TAC[] THEN
             STRIP_TAC THEN ASM_SIMP_TAC[RING_POW] THEN
             ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW (ASSUME
               `ring_homomorphism(O:B ring,quotient_ring O Q) c`)]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[group_pow; GALOIS_GROUP; I_THM; EXP] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_POW_1 THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  REWRITE_TAC[group_pow; GALOIS_GROUP; o_THM] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `(c:B->B->bool)(f(group_pow (galois_group(k,l) (h:A->B)) f n y)) =
    ring_pow (quotient_ring O Q) (c(group_pow (galois_group(k,l) h) f n y)) q`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(c:B->B->bool)
       (ring_pow O (group_pow (galois_group(k,l) (h:A->B)) f n y) q)` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL
       [`(f:B->B)(group_pow (galois_group(k,l) (h:A->B)) f n y)`;
        `ring_pow O (group_pow (galois_group(k,l) (h:A->B)) f n y) q`] o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `c:B->B->bool`)) (concl th))) THEN
      ASM_SIMP_TAC[RING_POW];
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW (ASSUME
        `ring_homomorphism(O:B ring,quotient_ring O Q) c`)]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(c:B->B->bool) y IN ring_carrier(quotient_ring O Q)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_POW; EXP; MULT_SYM]);;

let DECOMPOSITION_GROUP_CONGRUENT_GALOIS_EQ = prove
 (`!(h:A->B) k l Q s t.
        ring_ideal (ring_of_integers l) Q /\
        group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) = {I} /\
        s IN group_carrier(decomposition_group(k,l) h Q) /\
        t IN group_carrier(galois_group(k,l) h) /\
        (!x. x IN ring_carrier(ring_of_integers l)
             ==> ring_sub l (s x) (t x) IN Q)
        ==> s = t`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
    REWRITE_RULE[DECOMPOSITION_GROUP; IN_ELIM_THM] o
    check (fun th -> concl th =
      `(s:B->B) IN group_carrier(decomposition_group(k,l) (h:A->B) Q)`)) THEN
  SUBGOAL_THEN
   `(s:B->B) permutes ring_carrier l /\ ring_homomorphism(l,l) s /\
    inverse s IN group_carrier(galois_group(k,l) (h:A->B))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_PERMUTES; GALOIS_GROUP_RING_HOMOMORPHISM;
                  GALOIS_GROUP_INVERSE];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES o
    check (fun th -> concl th = `(s:B->B) permutes ring_carrier l`)) THEN
  SUBGOAL_THEN `Q SUBSET ring_carrier(ring_of_integers(l:B ring)) /\
                ring_carrier(ring_of_integers l) SUBSET ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `u = inverse(s:B->B) o (t:B->B)` THEN
  SUBGOAL_THEN
   `(u:B->B) IN group_carrier(galois_group(k,l) (h:A->B)) /\
    inverse u IN group_carrier(galois_group(k,l) h) /\
    u permutes ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    ASM_SMT_TAC[GALOIS_GROUP_COMPOSE; GALOIS_GROUP_INVERSE;
                  GALOIS_GROUP_PERMUTES];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES o
    check (fun th -> concl th = `(u:B->B) permutes ring_carrier l`)) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(ring_of_integers l)
        ==> (u:B->B) x IN ring_carrier(ring_of_integers l) /\
            inverse u x IN ring_carrier(ring_of_integers l) /\
            ring_sub l (u x) x IN Q`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:B->B) x IN ring_carrier(ring_of_integers l) /\
                  (s:B->B) x IN ring_carrier(ring_of_integers l) /\
                  (u:B->B) x IN ring_carrier(ring_of_integers l) /\
                  inverse u x IN ring_carrier(ring_of_integers l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS; SUBSET; FUN_IN_IMAGE];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `(s:B->B)((u:B->B) x) = (t:B->B) x` ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN ASM_REWRITE_TAC[o_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:B->B)(ring_sub l (u x) x) = ring_neg l (ring_sub l (s x) (t x))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(u:B->B) x IN ring_carrier l /\ x IN ring_carrier l /\
        s x IN ring_carrier l /\ t x IN ring_carrier l`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
        (ASSUME `ring_homomorphism(l:B ring,l) s`); RING_NEG_SUB];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:B->B)(ring_sub l (u x) x) IN Q` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_neg l = ring_neg(ring_of_integers(l:B ring))`
      SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
      MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `IMAGE (s:B->B) Q = Q` THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_sub l ((u:B->B) x) x = w`
      (fun th -> ASM_REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `inverse(s:B->B)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (u:B->B) Q = Q` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_add (l:B ring) = ring_add(ring_of_integers l) /\
      ring_sub (l:B ring) = ring_sub(ring_of_integers l)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `x:B` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:B`
        (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      SUBGOAL_THEN `(y:B) IN ring_carrier(ring_of_integers l)` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o
        C MP (ASSUME `(y:B) IN ring_carrier(ring_of_integers l)`) o
        SPEC `y:B` o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `inverse(u:B->B)`)) (concl th) &&
          can (find_term ((=) `Q:B->bool`)) (concl th))) THEN
      SUBGOAL_THEN
       `(u:B->B) y =
        ring_add (ring_of_integers l) (ring_sub (ring_of_integers l) (u y) y) y`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_RULE
         `ring_add (r:A ring) (ring_sub r x y) y = x`];
        MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[]];
      DISCH_TAC THEN EXISTS_TAC `inverse(u:B->B) x` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier(ring_of_integers l)` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o
        C MP (ASSUME `(x:B) IN ring_carrier(ring_of_integers l)`) o
        SPEC `x:B` o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `inverse(u:B->B)`)) (concl th) &&
          can (find_term ((=) `Q:B->bool`)) (concl th))) THEN
      FIRST_ASSUM(MP_TAC o
        C MP (ASSUME
          `inverse(u:B->B) x IN ring_carrier(ring_of_integers l)`) o
        SPEC `inverse(u:B->B) x` o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `inverse(u:B->B)`)) (concl th) &&
          can (find_term ((=) `Q:B->bool`)) (concl th))) THEN
      REWRITE_TAC[ASSUME `!x:B. (u:B->B)(inverse u x) = x`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `inverse(u:B->B) x =
        ring_sub (ring_of_integers l) x
         (ring_sub (ring_of_integers l) x (inverse u x))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_RULE
         `ring_sub (r:A ring) x (ring_sub r x y) = y`];
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:B->B) = I` MP_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `ring_of_integers l:B ring`; `Q:B->bool`]
      (CONJUNCT1 INERTIA_GROUP)) THEN
    REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS;
                DECOMPOSITION_GROUP_RING_OF_INTEGERS] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[GSYM EXTENSION];
    ALL_TAC] THEN
  EXPAND_TAC "u" THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM] THEN DISCH_TAC THEN
  X_GEN_TAC `y:B` THEN FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN
  DISCH_THEN(MP_TAC o AP_TERM `s:B->B`) THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[]);;

let GALOIS_GROUP_RESTRICT_EMBEDDING = prove
 (`!(f:A->C) (g:C->D) k l m s.
        normal_extension(k,l) f /\ field m /\ ring_homomorphism(l,m) g /\
        ring_automorphism m s /\
        (!a. a IN ring_carrier k ==> s(g(f a)) = g(f a))
        ==> ?t. t IN group_carrier(galois_group(k,l) f) /\
                !y. y IN ring_carrier l ==> s(g y) = g(t y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(l:C ring) /\ ring_homomorphism(k:A ring,l) f`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP NORMAL_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(m:D ring,m) s /\
                IMAGE s (ring_carrier m) = ring_carrier m /\
                (!x y. x IN ring_carrier m /\ y IN ring_carrier m /\
                       (s:D->D) x = s y ==> x = y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier l ==> (g:C->D) x IN ring_carrier m`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier m ==> (s:D->D) x IN ring_carrier m`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism] o
    check (fun th -> concl th = `ring_homomorphism(l:C ring,m:D ring) g`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism] o
    check (fun th -> concl th = `ring_homomorphism(m:D ring,m) s`)) THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier l /\ y IN ring_carrier l /\ (g:C->D) x = g y
          ==> x = y`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:C ring`; `m:D ring`; `g:C->D`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 l:C`) THEN
      ASM_REWRITE_TAC[RING_1] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE ((s:D->D) o (g:C->D)) (ring_carrier l) = IMAGE g (ring_carrier l)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NORMAL_EXTENSION_IMAGES_EQ THEN
    MAP_EVERY EXISTS_TAC [`f:A->C`; `k:A ring`; `m:D ring`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; o_THM] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `m:D ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l
        ==> ?z. z IN ring_carrier l /\ (g:C->D) z = (s:D->D)(g y)`
  MP_TAC THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `((s:D->D) o (g:C->D)) y IN IMAGE g (ring_carrier l)`
    MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o
        check (fun th -> is_eq(concl th) &&
          can (term_match [] `IMAGE ((s:D->D) o (g:C->D)) X`)
              (lhs(concl th)))) THEN
      ASM SET_TAC[];
      REWRITE_TAC[IN_IMAGE; o_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `t0:C->C` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l
        ==> ?z. z IN ring_carrier l /\ (s:D->D)((g:C->D) z) = g y`
  MP_TAC THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:C->D) y IN IMAGE ((s:D->D) o g) (ring_carrier l)`
    MP_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[IN_IMAGE; o_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `u0:C->C` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l ==> (t0:C->C)((u0:C->C) y) = y /\ u0(t0 y) = y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o
      check (fun th -> can (term_match []
        `!x y. x IN ring_carrier (l:C ring) /\ y IN ring_carrier l /\
               (g:C->D) x = g y ==> x = y`) (concl th))) THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o
      check (fun th -> can (term_match []
        `!x y. x IN ring_carrier (m:D ring) /\ y IN ring_carrier m /\
               (s:D->D) x = s y ==> x = y`) (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\y:C. if y IN ring_carrier l then t0 y else y` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  REWRITE_TAC[IN_GALOIS_GROUP] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PERMUTES_BIJECTIONS THEN
    EXISTS_TAC `\y:C. if y IN ring_carrier l then u0 y else y` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN X_GEN_TAC `y:C` THEN
    ASM_CASES_TAC `(y:C) IN ring_carrier l` THEN ASM_SIMP_TAC[];
    REWRITE_TAC[ring_automorphism; RING_ISOMORPHISM] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL] THEN
      REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o
        check (fun th -> can (term_match []
          `!x y. x IN ring_carrier (l:C ring) /\ y IN ring_carrier l /\
                 (g:C->D) x = g y ==> x = y`) (concl th))) THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL];
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `z:C` THEN
      EQ_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
      EXISTS_TAC `(u0:C->C) z` THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[]];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:A->C) a IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o
      check (fun th -> can (term_match []
        `!x y. x IN ring_carrier (l:C ring) /\ y IN ring_carrier l /\
               (g:C->D) x = g y ==> x = y`) (concl th))) THEN
    ASM_SIMP_TAC[]]);;

let GALOIS_GROUP_RESTRICTION_EMBEDDING = prove
 (`!(h:A->B) (h':C->D) (j:A->C) (g:B->D) k l k' l'.
        normal_extension(k,l) h /\ field l' /\ ring_homomorphism(k,k') j /\
        ring_homomorphism(l,l') g /\
        (!a. a IN ring_carrier k ==> g(h a) = h'(j a))
        ==> ?r. group_homomorphism
                  (galois_group(k',l') h',galois_group(k,l) h) r /\
                (!s y. s IN group_carrier(galois_group(k',l') h') /\
                       y IN ring_carrier l
                       ==> s(g y) = g(r s y)) /\
                (!t t'. t IN group_carrier(galois_group(k,l) h) /\
                        t' IN group_carrier(galois_group(k,l) h) /\
                        (!y. y IN ring_carrier l ==> g(t y) = g(t' y))
                        ==> t = t')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP NORMAL_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier l /\ y IN ring_carrier l /\ (g:B->D) x = g y
          ==> x = y`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `g:B->D`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 l:B`) THEN
      MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `g:B->D`]
        RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t t'. t IN group_carrier(galois_group(k,l) (h:A->B)) /\
           t' IN group_carrier(galois_group(k,l) h) /\
           (!y. y IN ring_carrier l ==> (g:B->D)(t y) = g(t' y))
           ==> t = t'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:B` THEN
    SUBGOAL_THEN `(t:B->B) permutes ring_carrier l /\
                  (t':B->B) permutes ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_PERMUTES]; ALL_TAC] THEN
    ASM_CASES_TAC `(y:B) IN ring_carrier l` THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o
        check (fun th -> can (term_match []
          `!x y. x IN ring_carrier (l:B ring) /\ y IN ring_carrier l /\
                 (g:B->D) x = g y ==> x = y`) (concl th))) THEN
      ASM_SIMP_TAC[PERMUTES_IN_IMAGE];
      RULE_ASSUM_TAC(REWRITE_RULE[permutes]) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(galois_group(k',l') (h':C->D))
        ==> ?t. t IN group_carrier(galois_group(k,l) (h:A->B)) /\
                !y. y IN ring_carrier l ==> s((g:B->D) y) = g(t y)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GALOIS_GROUP_RESTRICT_EMBEDDING THEN
    EXISTS_TAC `l':D ring` THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(j:A->C) a IN ring_carrier k'` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `r:(D->D)->B->B` THEN DISCH_TAC THEN
  EXISTS_TAC `r:(D->D)->B->B` THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
  MAP_EVERY X_GEN_TAC [`s1:D->D`; `s2:D->D`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o
    check (fun th -> can (term_match []
      `!t t'. t IN group_carrier(galois_group(k,l) (h:A->B)) /\
              t' IN group_carrier(galois_group(k,l) h) /\
              (!y. y IN ring_carrier l ==> (g:B->D)(t y) = g(t' y))
              ==> t = t'`) (concl th))) THEN
  ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN
   `(r:(D->D)->B->B) s2 IN group_carrier(galois_group(k,l) (h:A->B))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(r:(D->D)->B->B) s2 y IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `(s1:D->D) o s2 IN group_carrier(galois_group(k',l') (h':C->D))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `(s1:D->D) o (s2:D->D)` th) THEN MP_TAC(SPEC `s1:D->D` th) THEN
    MP_TAC(SPEC `s2:D->D` th)) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `(r:(D->D)->B->B) s2 y` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `y:B` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]);;

let GALOIS_GROUP_COMPOSITUM_CYCLIC = prove
 (`!(k:A ring) (l:B ring) (e:C ring) (m:D ring) h f j g.
        field m /\ ring_homomorphism(k,l) h /\ ring_homomorphism(e,m) g /\
        (!x. x IN ring_carrier k ==> g(f x) = j(h x)) /\
        galois_extension(k,e) f /\ cyclic_group(galois_group(k,e) f) /\
        (!s. s IN group_carrier(galois_group(l,m) j) /\
             (!y. y IN ring_carrier e ==> s(g y) = g y)
             ==> s = group_id(galois_group(l,m) j))
        ==> cyclic_group(galois_group(l,m) j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->C`; `j:B->D`; `h:A->B`; `g:C->D`; `k:A ring`;
                 `e:C ring`; `l:B ring`; `m:D ring`]
    GALOIS_GROUP_RESTRICTION_EMBEDDING) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(D->D)->C->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_monomorphism(galois_group(l,m) (j:B->D),galois_group(k,e) (f:A->C))
     r`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN X_GEN_TAC `s:D->D` THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      let t = concl th in
      is_forall t &&
      (let _, b = strip_forall t in
       is_imp b && is_eq(snd(dest_imp b)) &&
       is_var(lhs(snd(dest_imp b))) &&
       type_of(lhs(snd(dest_imp b))) = `:D->D`))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[GALOIS_GROUP; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(l,m) (j:B->D) isomorphic_group
    subgroup_generated (galois_group(k,e) (f:A->C))
     (group_image(galois_group(l,m) j,galois_group(k,e) f) r)`
  ASSUME_TAC THENL
   [REWRITE_TAC[isomorphic_group] THEN EXISTS_TAC `r:(D->D)->C->C` THEN
    ASM_REWRITE_TAC[GROUP_ISOMORPHISM_ONTO_IMAGE];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP ISOMORPHIC_GROUP_CYCLICITY) THEN
  MATCH_MP_TAC SUBGROUP_OF_CYCLIC_GROUP THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBGROUP_GROUP_IMAGE THEN ASM_REWRITE_TAC[]);;

let NUMBER_FIELD_FROBENIUS_ELEMENT_RESTRICT = prove
 (`!(h:A->B) (h':C->D) (j:A->C) (g:B->D) k l k' l' P Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        number_field k' /\ number_field l' /\ ring_homomorphism(k',l') h' /\
        galois_extension(k',l') h' /\
        ring_homomorphism(k,k') j /\ ring_homomorphism(l,l') g /\
        (!a. a IN ring_carrier k ==> g(h a) = h'(j a)) /\
        prime_ideal (ring_of_integers k') P /\ ~(P = {ring_0 k'}) /\
        prime_ideal (ring_of_integers l') Q /\ IMAGE h' P SUBSET Q /\
        group_carrier(inertia_group(k,l) h (ring_of_integers l)
                       {z | z IN ring_carrier(ring_of_integers l) /\
                            g z IN Q}) = {I}
        ==> !y. y IN ring_carrier l
                ==> frobenius_element (k',l') h' (ring_of_integers l') Q
                     (g y) =
                    g(group_pow (galois_group(k,l) h)
                       (frobenius_element (k,l) h (ring_of_integers l)
                         {z | z IN ring_carrier(ring_of_integers l) /\
                              g z IN Q})
                       (residue_degree
                         (ring_of_integers k,ring_of_integers k') j P) y)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `Q0 = {z | z IN ring_carrier(ring_of_integers l) /\ (g:B->D) z IN Q}` THEN
  ABBREV_TAC
   `e = residue_degree (ring_of_integers k,ring_of_integers k') (j:A->C) P` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(k':C ring) /\ field(l':D ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h':C->D`; `k':C ring`; `l':D ring`; `P:C->bool`;
                 `Q:D->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `g:B->D`; `Q:D->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `j:A->C`; `P:C->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  ABBREV_TAC
   `p = {a | a IN ring_carrier(ring_of_integers k) /\ (j:A->C) a IN P}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (h:A->B) p SUBSET Q0` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["p"; "Q0"] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS;
                    RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
        check (fun th -> concl th = `IMAGE (h':C->D) P SUBSET Q`)) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h':C->D`; `k':C ring`; `l':D ring`; `P:C->bool`;
                 `Q:D->bool`] NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `s = frobenius_element (k':C ring,l':D ring) h' (ring_of_integers l') Q` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                 `Q0:B->bool`] NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `fr = frobenius_element (k:A ring,l:B ring) h (ring_of_integers l) Q0` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(fr:B->B) IN group_carrier(galois_group(k,l) (h:A->B)) /\
    (s:D->D) IN group_carrier(galois_group(k',l') (h':C->D))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[DECOMPOSITION_GROUP; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `j:A->C`; `p:A->bool`; `P:C->bool`]
    RING_OF_INTEGERS_IDEAL_NORM_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `Q0:B->bool`; `fr:B->B`;
                 `ideal_norm (ring_of_integers k) (p:A->bool)`]
    GALOIS_GROUP_POW_CONGRUENCE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
    ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS; SUBSET; FUN_IN_IMAGE];
    DISCH_THEN(MP_TAC o SPEC `e:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `g:B->D`; `k:A ring`; `l:B ring`; `l':D ring`;
                 `s:D->D`] GALOIS_GROUP_RESTRICT_EMBEDDING) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o
      check (fun th -> concl th =
        `(s:D->D) IN group_carrier(galois_group(k',l') (h':C->D))`)) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(j:A->C) a IN ring_carrier k'` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `t:B->B` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(ring_of_integers l)
        ==> ring_sub l ((t:B->B) y)
             (ring_pow l y (ideal_norm (ring_of_integers k') (P:C->bool)))
            IN Q0`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(t:B->B) y IN ring_carrier(ring_of_integers l)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS; SUBSET; FUN_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `(t:B->B) y IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(g:B->D) y IN ring_carrier(ring_of_integers l')`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS;
                    RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    EXPAND_TAC "Q0" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_sub l = ring_sub(ring_of_integers(l:B ring)) /\
        ring_pow l = ring_pow(ring_of_integers l)`
      (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[RING_OF_INTEGERS]; ASM_SIMP_TAC[RING_SUB; RING_POW]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
                  (ASSUME `ring_homomorphism(l:B ring,l':D ring) g`);
                 MATCH_MP RING_HOMOMORPHISM_POW
                  (ASSUME `ring_homomorphism(l:B ring,l':D ring) g`);
                 RING_POW] THEN
    SUBGOAL_THEN `(g:B->D)((t:B->B) y) = (s:D->D)(g y)` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `s:D->D`)) (concl th) &&
      can (find_term ((=) `Q:D->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (galois_group(k,l) (h:A->B)) fr e IN
    group_carrier(decomposition_group(k,l) h Q0)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_pow (galois_group(k,l) (h:A->B)) =
      group_pow (decomposition_group(k,l) h Q0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[decomposition_group; GROUP_POW_SUBGROUP_GENERATED];
      MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `Q0:B->bool`;
                 `group_pow (galois_group(k,l) (h:A->B)) fr e`; `t:B->B`]
    DECOMPOSITION_GROUP_CONGRUENT_GALOIS_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_pow (galois_group(k,l) (h:A->B)) fr e y IN
      ring_carrier(ring_of_integers l)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS; SUBSET; FUN_IN_IMAGE;
                    GROUP_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `(t:B->B) y IN ring_carrier(ring_of_integers l)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS; SUBSET; FUN_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow (l:B ring) y (ideal_norm (ring_of_integers k') (P:C->bool)) IN
      ring_carrier(ring_of_integers l)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_pow l = ring_pow(ring_of_integers(l:B ring))`
      SUBST1_TAC THENL
       [REWRITE_TAC[RING_OF_INTEGERS]; ASM_SIMP_TAC[RING_POW]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub l = ring_sub(ring_of_integers(l:B ring))`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
     [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub (ring_of_integers l)
       (group_pow (galois_group(k,l) (h:A->B)) fr e y) ((t:B->B) y) =
      ring_sub (ring_of_integers l)
       (ring_sub (ring_of_integers l)
         (group_pow (galois_group(k,l) h) fr e y)
         (ring_pow l y (ideal_norm (ring_of_integers k') (P:C->bool))))
       (ring_sub (ring_of_integers l) (t y)
         (ring_pow l y (ideal_norm (ring_of_integers k') P)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_RULE
       `ring_sub (r:A ring) (ring_sub r x z) (ring_sub r y z) =
        ring_sub r x y`];
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]];
    DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius map on ideles outside S (idele_frobenius_outside,           *)
(* IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM, IDELE_FROBENIUS_OUTSIDE_PRIME,      *)
(* IDELE_FROBENIUS_OUTSIDE_IDELIC_NORM, ABELIAN_GROUP_ZPOW_ISUM,             *)
(* IDELE_FROBENIUS_OUTSIDE_RESTRICTION, IDELE_FROBENIUS_OUTSIDE_SUPERSET).   *)
(* ------------------------------------------------------------------------- *)

let idele_frobenius_outside = new_definition
 `idele_frobenius_outside (k:A ring,l:B ring) (h:A->B) S
    (x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) =
    group_sum (galois_group(k,l) h)
     {P | prime_ideal (ring_of_integers k) P /\
          ~(P = {ring_0(ring_of_integers k)}) /\ ~(P IN S)}
     (\P. group_zpow (galois_group(k,l) h)
           (frobenius_element (k,l) h (ring_of_integers l)
             (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q))
           (finite_adele_valuation (ring_of_integers k) P (SND x)))`;;

let IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM = prove
 (`!k:A ring l:B ring h S.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h)
        ==> group_homomorphism(unit_group(adele_ring k),galois_group(k,l) h)
             (idele_frobenius_outside (k,l) h S)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ dedekind_domain(ring_of_integers k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  ABBREV_TAC
   `fb = \P. frobenius_element (k:A ring,l:B ring) (h:A->B)
              (ring_of_integers l)
              (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h
               P SUBSET Q)` THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers(k:A ring)) P /\
        ~(P = {ring_0(ring_of_integers k)})
        ==> (fb:(A->bool)->B->B) P IN
            group_carrier(galois_group(k,l:B ring) (h:A->B))`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
    STRIP_TAC THEN EXPAND_TAC "fb" THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE o CONJUNCT2) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`;
                   `@Q. prime_ideal (ring_of_integers l) Q /\
                        IMAGE (h:A->B) P SUBSET Q`]
      NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(unit_group(adele_ring(k:A ring)))
        ==> idele_frobenius_outside (k,l) h S x =
            group_sum (galois_group(k,l) h)
             {P | prime_ideal (ring_of_integers k) P /\
                  ~(P = {ring_0(ring_of_integers k)}) /\ ~(P IN S)}
             (\P. group_zpow (galois_group(k,l) h) ((fb:(A->bool)->B->B) P)
                   (finite_adele_valuation (ring_of_integers k) P (SND x))) /\
            ring_unit (finite_adele_ring (ring_of_integers k)) (SND x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; UNIT_GROUP; IN_ELIM_THM; adele_ring;
                RING_UNIT_PROD_RING] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[idele_frobenius_outside] THEN
    EXPAND_TAC "fb" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
   [REWRITE_TAC[idele_frobenius_outside; GROUP_SUM]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `y:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
  THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul (unit_group(adele_ring(k:A ring))) x y IN
    group_carrier(unit_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `SND(group_mul (unit_group(adele_ring(k:A ring))) x y) =
    ring_mul (finite_adele_ring (ring_of_integers k)) (SND x) (SND y)`
  SUBST1_TAC THENL
   [MAP_EVERY (fun t -> SPEC_TAC(t,t))
     [`y:((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)`;
      `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)`] THEN
    REWRITE_TAC[FORALL_PAIR_THM; UNIT_GROUP; adele_ring; PROD_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers(k:A ring)) P /\
        ~(P = {ring_0(ring_of_integers k)})
        ==> finite_adele_valuation (ring_of_integers k) P
             (ring_mul (finite_adele_ring (ring_of_integers k))
              (SND(x:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))
              (SND(y:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))) =
            finite_adele_valuation (ring_of_integers k) P (SND x) +
            finite_adele_valuation (ring_of_integers k) P (SND y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_ADELE_VALUATION_MUL THEN
    ASM_SMT_TAC[RING_UNIT_IN_CARRIER; FINITE_IDELE_COMPONENT_NONZERO];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (galois_group(k:A ring,l:B ring) (h:A->B))
     {P | prime_ideal (ring_of_integers k) P /\
          ~(P = {ring_0(ring_of_integers k)}) /\ ~(P IN S)}
     (\P. group_mul (galois_group(k,l) h)
           (group_zpow (galois_group(k,l) h) ((fb:(A->bool)->B->B) P)
             (finite_adele_valuation (ring_of_integers k) P
               (SND(x:((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))))
           (group_zpow (galois_group(k,l) h) (fb P)
             (finite_adele_valuation (ring_of_integers k) P
               (SND(y:((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))))))`
  THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW_ADD];
    ALL_TAC] THEN
  MATCH_MP_TAC ABELIAN_GROUP_SUM_MUL THEN
  ASM_SIMP_TAC[IN_ELIM_THM; GROUP_ZPOW] THEN
  CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THENL
   [EXISTS_TAC
     `{P | prime_ideal (ring_of_integers(k:A ring)) P /\
           ~(P = {ring_0(ring_of_integers k)}) /\
           ~(finite_adele_valuation (ring_of_integers k) P
              (SND(x:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))) =
             &0)}`;
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers(k:A ring)) P /\
           ~(P = {ring_0(ring_of_integers k)}) /\
           ~(finite_adele_valuation (ring_of_integers k) P
              (SND(y:((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))) =
             &0)}`] THEN
  ASM_SIMP_TAC[FINITE_ADELE_VALUATION_FINITE] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SMT_TAC[GROUP_ZPOW_0]);;

let IDELE_FROBENIUS_OUTSIDE_PRIME = prove
 (`!k:A ring l:B ring h P Q.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q /\
        group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) = {I}
        ==> frobenius_element (k,l) h (ring_of_integers l)
              (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q) =
            frobenius_element (k,l) h (ring_of_integers l) Q`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NUMBER_FIELD_FROBENIUS_ELEMENT_ABELIAN THEN
  EXISTS_TAC `P:A->bool` THEN ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  CONV_TAC SELECT_CONV THEN EXISTS_TAC `Q:B->bool` THEN ASM_REWRITE_TAC[]);;

let IDELE_FROBENIUS_OUTSIDE_IDELIC_NORM = prove
 (`!k:A ring l:B ring h S y.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S) /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
               ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
                   {I}) /\
        y IN group_carrier(unit_group(adele_ring l))
        ==> idele_frobenius_outside (k,l) h S (idelic_norm (k,l) h y) =
            group_id(galois_group(k,l) h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring (ring_of_integers (l:B ring)))
      (SND(y:((B->complex)->complex)#
             ((B->bool)->(num->B->bool)#(num->B->bool)->bool)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `y IN group_carrier(unit_group(adele_ring (l:B ring)))` THEN
    SPEC_TAC(`y:((B->complex)->complex)#
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`,
             `y:((B->complex)->complex)#
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; UNIT_GROUP; IN_ELIM_THM; adele_ring;
                RING_UNIT_PROD_RING] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(extension_degree(k,l) (h:A->B) = 0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      NUMBER_FIELD_TOWER_LAW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] EXTENSION_DEGREE_EQ_0) THEN
    ASM_SMT_TAC[finite_extension];
    ALL_TAC] THEN
  REWRITE_TAC[idelic_norm; idele_frobenius_outside] THEN
  MATCH_MP_TAC GROUP_SUM_EQ_ID THEN
  REWRITE_TAC[IN_ELIM_THM; RING_OF_INTEGERS] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers l) Q /\ IMAGE (h:A->B) p SUBSET Q
        ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) = {I}`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `Q0 = @Q. prime_ideal (ring_of_integers l) Q /\ IMAGE (h:A->B)
    p SUBSET Q` THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers l) Q0 /\ IMAGE (h:A->B) p SUBSET Q0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) p SUBSET P
        ==> ramification_index (ring_of_integers k,ring_of_integers l) h P =
            1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                   `P:B->bool`] NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `f0 = residue_degree (ring_of_integers k,ring_of_integers l)
    (h:A->B) Q0` THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) p SUBSET P
        ==> residue_degree (ring_of_integers k,ring_of_integers l) h P = f0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                   `P:B->bool`] NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                   `Q0:B->bool`] NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
    ASM_SIMP_TAC[MULT_CLAUSES] THEN
    DISCH_THEN(SUBST1_TAC o SYM o last o CONJUNCTS) THEN
    DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
    REWRITE_TAC[EQ_MULT_LCANCEL] THEN
    MATCH_MP_TAC(TAUT `~p ==> (p \/ q) ==> q`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~(extension_degree(k,l) (h:A->B) = 0)` THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                   `Q0:B->bool`] NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
    ASM_SIMP_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `SND(y:((B->complex)->complex)#
                        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))`;
                 `p:A->bool`] FINITE_IDELIC_NORM_VALUATION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `isum {P | prime_ideal (ring_of_integers l) P /\ IMAGE (h:A->B) p SUBSET P}
     (\P. &(residue_degree (ring_of_integers k,ring_of_integers l) h P) *
          finite_adele_valuation (ring_of_integers l) P
           (SND(y:((B->complex)->complex)#
                  ((B->bool)->(num->B->bool)#(num->B->bool)->bool)))) =
    &f0 * isum {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}
           (\P. finite_adele_valuation (ring_of_integers l) P (SND y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `Q0:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_ZPOW_MUL; GROUP_ZPOW_POW] THEN
  MATCH_MP_TAC(MESON[GROUP_ZPOW_ID]
   `(x:B->B) = group_id (G:(B->B)group)
    ==> group_zpow G x n = group_id G`) THEN
  SUBGOAL_THEN
   `group_pow (decomposition_group(k,l) (h:A->B) Q0)
      (frobenius_element (k,l) h (ring_of_integers l) Q0) f0 =
    group_id(decomposition_group(k,l) h Q0)`
  MP_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                   `Q0:B->bool`] NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
    ASM_SIMP_TAC[MULT_CLAUSES] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    MATCH_MP_TAC GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(galois_group(k,l) (h:A->B))` THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[] THEN MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[decomposition_group; GROUP_POW_SUBGROUP_GENERATED;
                SUBGROUP_GENERATED]]);;

let ABELIAN_GROUP_ZPOW_ISUM = prove
 (`!G (x:A) (f:K->int) s.
        abelian_group G /\ x IN group_carrier G /\ FINITE s
        ==> group_zpow G x (isum s f) =
            group_sum G s (\i. group_zpow G x (f i))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[ISUM_CLAUSES; GROUP_SUM_CLAUSES_EXISTS; GROUP_ZPOW_0] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `s:K->bool`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ISUM_CLAUSES; GROUP_ZPOW_ADD] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o
    rand o snd) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_ZPOW]);;

let IDELE_FROBENIUS_OUTSIDE_RESTRICTION = prove
 (`!(k:A ring) (l:B ring) (k':C ring) (l':D ring) h h' j g S S'
    (u:((C->complex)->complex)#
       ((C->bool)->(num->C->bool)#(num->C->bool)->bool)).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        number_field k' /\ number_field l' /\ ring_homomorphism(k',l') h' /\
        galois_extension(k',l') h' /\ abelian_group(galois_group(k',l') h') /\
        ring_homomorphism(k,k') j /\ ring_homomorphism(l,l') g /\
        (!a. a IN ring_carrier k ==> g(h a) = h'(j a)) /\
        (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S) /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
               ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
                   {I}) /\
        (!P. prime_ideal (ring_of_integers k') P /\ ~(P = {ring_0 k'})
             ==> (P IN S' <=>
                  {a | a IN ring_carrier(ring_of_integers k) /\ j a IN P} IN
                  S)) /\
        u IN group_carrier(unit_group(adele_ring k'))
        ==> !y. y IN ring_carrier l
                ==> idele_frobenius_outside (k',l') h' S' u (g y) =
                    g(idele_frobenius_outside (k,l) h S
                       (idelic_norm (k,k') j u) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(k':C ring) /\ field(l':D ring) /\
    dedekind_domain(ring_of_integers(k':C ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `h':C->D`; `j:A->C`; `g:B->D`; `k:A ring`;
                 `l:B ring`; `k':C ring`; `l':D ring`]
    GALOIS_GROUP_RESTRICTION_EMBEDDING) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(D->D)->B->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring (ring_of_integers (k':C ring)))
      (SND(u:((C->complex)->complex)#
             ((C->bool)->(num->C->bool)#(num->C->bool)->bool)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `u IN group_carrier(unit_group(adele_ring (k':C ring)))` THEN
    SPEC_TAC(`u:((C->complex)->complex)#
                ((C->bool)->(num->C->bool)#(num->C->bool)->bool)`,
             `u:((C->complex)->complex)#
                ((C->bool)->(num->C->bool)#(num->C->bool)->bool)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; UNIT_GROUP; IN_ELIM_THM; adele_ring;
                RING_UNIT_PROD_RING] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(r:(D->D)->B->B)
     (idele_frobenius_outside (k':C ring,l':D ring) h' S'
       (u:((C->complex)->complex)#
          ((C->bool)->(num->C->bool)#(num->C->bool)->bool))) =
    idele_frobenius_outside (k:A ring,l:B ring) h S (idelic_norm (k,k') j u)`
  (fun th -> X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[GSYM th] THEN
             FIRST_X_ASSUM MATCH_MP_TAC THEN
             ASM_REWRITE_TAC[idele_frobenius_outside; GROUP_SUM]) THEN
  ABBREV_TAC
   `fb' = \P. frobenius_element (k':C ring,l':D ring) (h':C->D)
               (ring_of_integers l')
               (@Q. prime_ideal (ring_of_integers l') Q /\ IMAGE h' P SUBSET Q)`
  THEN
  ABBREV_TAC
   `fb = \p. frobenius_element (k:A ring,l:B ring) (h:A->B)
              (ring_of_integers l)
              (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q)`
  THEN
  ABBREV_TAC
   `vx = \P. finite_adele_valuation (ring_of_integers k') P
              (SND(u:((C->complex)->complex)#
                     ((C->bool)->(num->C->bool)#(num->C->bool)->bool)))`
  THEN
  ABBREV_TAC
   `c = \P. {a | a IN ring_carrier(ring_of_integers k) /\ (j:A->C) a IN P}`
  THEN
  ABBREV_TAC
   `e = \P. residue_degree (ring_of_integers k,ring_of_integers k')
             (j:A->C) P`
  THEN
  ABBREV_TAC
   `F' = {P | prime_ideal (ring_of_integers k') P /\
              ~(P = {ring_0(ring_of_integers k')}) /\ ~(P IN S') /\
              ~((vx:(C->bool)->int) P = &0)}` THEN
  SUBGOAL_THEN `FINITE(F':(C->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers k') P /\
           ~(P = {ring_0(ring_of_integers k')}) /\
           ~(finite_adele_valuation (ring_of_integers (k':C ring)) P
              (SND(u:((C->complex)->complex)#
                     ((C->bool)->(num->C->bool)#(num->C->bool)->bool))) =
             &0)}` THEN
    ASM_SIMP_TAC[FINITE_ADELE_VALUATION_FINITE] THEN
    MAP_EVERY EXPAND_TAC ["F'"; "vx"] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers k') P /\
        ~(P = {ring_0(ring_of_integers k')}) /\ ~(P IN S')
        ==> prime_ideal (ring_of_integers k) ((c:(C->bool)->A->bool) P) /\
            ~(c P = {ring_0 k}) /\ ~(c P IN S) /\
            (fb':(C->bool)->D->D) P IN
            group_carrier(galois_group(k',l') (h':C->D)) /\
            (fb:(A->bool)->B->B) (c P) IN
            group_carrier(galois_group(k,l) (h:A->B)) /\
            (r:(D->D)->B->B) (fb' P) =
            group_pow (galois_group(k,l) h) (fb (c P))
             ((e:(C->bool)->num) P)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:C->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(P = {ring_0(k':C ring)})` ASSUME_TAC THENL
     [UNDISCH_TAC `~(P = {ring_0(ring_of_integers(k':C ring))})` THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{a | a IN ring_carrier(ring_of_integers k) /\ (j:A->C) a IN P} =
      (c:(C->bool)->A->bool) P`
    ASSUME_TAC THENL [EXPAND_TAC "c" THEN REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `j:A->C`; `P:C->bool`]
      NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((c:(C->bool)->A->bool) P IN S)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `P:C->bool` o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `S':(C->bool)->bool`)) (concl th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `P:C->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE o CONJUNCT2) THEN
    ABBREV_TAC
     `Q' = @Q. prime_ideal (ring_of_integers l') Q /\
               IMAGE (h':C->D) P SUBSET Q` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(fb':(C->bool)->D->D) P =
      frobenius_element (k':C ring,l':D ring) h' (ring_of_integers l') Q'`
    SUBST1_TAC THENL
     [MAP_EVERY EXPAND_TAC ["fb'"; "Q'"] THEN REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h':C->D`; `k':C ring`; `l':D ring`; `P:C->bool`;
                   `Q':D->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `g:B->D`; `Q':D->bool`]
      NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    ABBREV_TAC
     `Q0 = {z | z IN ring_carrier(ring_of_integers l) /\ (g:B->D) z IN Q'}` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `IMAGE (h:A->B) ((c:(C->bool)->A->bool) P) SUBSET Q0`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [SYM th]) o check (fun th -> is_eq(concl th) &&
          rhs(concl th) = `(c:(C->bool)->A->bool) P`)) THEN
      EXPAND_TAC "Q0" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `a:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS;
                      RING_HOMOMORPHISM_IN_CARRIER];
        ASM_SIMP_TAC[] THEN
        FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
          check (fun th -> concl th = `IMAGE (h':C->D) P SUBSET Q'`)) THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_carrier(inertia_group(k,l) (h:A->B) (ring_of_integers l) Q0) =
      {I}`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `inertia_group:(A ring#B ring)->(A->B)->
                 B ring->(B->bool)->(B->B)group`)) (concl th))) THEN
      EXISTS_TAC `(c:(C->bool)->A->bool) P` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `(c:(C->bool)->A->bool) P`; `Q0:B->bool`]
      IDELE_FROBENIUS_OUTSIDE_PRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(fb:(A->bool)->B->B) ((c:(C->bool)->A->bool) P) =
      frobenius_element (k,l) (h:A->B) (ring_of_integers l) Q0`
    ASSUME_TAC THENL
     [EXPAND_TAC "fb" THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h':C->D`; `k':C ring`; `l':D ring`; `P:C->bool`;
                   `Q':D->bool`]
      NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `(c:(C->bool)->A->bool) P`; `Q0:B->bool`]
      NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o
      check (fun th -> can (term_match []
        `!t t'. t IN group_carrier(galois_group(k,l) (h:A->B)) /\
                t' IN group_carrier(galois_group(k,l) h) /\
                (!y. y IN ring_carrier l ==> (g:B->D)(t y) = g(t' y))
                ==> t = t'`) (concl th))) THEN
    ASM_SIMP_TAC[GROUP_POW] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
        CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `frobenius_element (k',l') (h':C->D) (ring_of_integers l') Q'
       ((g:B->D) y)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `h':C->D`; `j:A->C`; `g:B->D`; `k:A ring`;
                   `l:B ring`; `k':C ring`; `l':D ring`; `P:C->bool`;
                   `Q':D->bool`] NUMBER_FIELD_FROBENIUS_ELEMENT_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:B`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "e" THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers(k:A ring)) p /\
        ~(p = {ring_0(ring_of_integers k)})
        ==> (fb:(A->bool)->B->B) p IN
            group_carrier(galois_group(k,l:B ring) (h:A->B))`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
    STRIP_TAC THEN EXPAND_TAC "fb" THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE o CONJUNCT2) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                   `@Q. prime_ideal (ring_of_integers l) Q /\
                        IMAGE (h:A->B) p SUBSET Q`]
      NUMBER_FIELD_FROBENIUS_ELEMENT_DECOMPOSITION_GROUP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN F'
        ==> prime_ideal (ring_of_integers k') P /\
            ~(P = {ring_0(ring_of_integers k')}) /\ ~(P IN S') /\
            ~((vx:(C->bool)->int) P = &0)`
  ASSUME_TAC THENL
   [EXPAND_TAC "F'" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN F'
        ==> group_zpow (galois_group(k,l) (h:A->B))
             ((fb:(A->bool)->B->B) ((c:(C->bool)->A->bool) P))
             (&((e:(C->bool)->num) P) * (vx:(C->bool)->int) P) IN
            group_carrier(galois_group(k,l) h)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:C->bool` THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_ZPOW THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:C->bool` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `fb':(C->bool)->D->D`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `idele_frobenius_outside (k':C ring,l':D ring) h' S'
     (u:((C->complex)->complex)#
        ((C->bool)->(num->C->bool)#(num->C->bool)->bool)) =
    group_sum (galois_group(k',l') (h':C->D)) F'
     (\P. group_zpow (galois_group(k',l') h') ((fb':(C->bool)->D->D) P)
           ((vx:(C->bool)->int) P))`
  SUBST1_TAC THENL
   [REWRITE_TAC[idele_frobenius_outside] THEN
    MAP_EVERY EXPAND_TAC ["F'"; "fb'"; "vx"] THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_SUM_SUPERSET THEN CONJ_TAC THENL
     [SET_TAC[]; REWRITE_TAC[IN_ELIM_THM]] THEN
    X_GEN_TAC `P:C->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `finite_adele_valuation (ring_of_integers k') P
       (SND(u:((C->complex)->complex)#
              ((C->bool)->(num->C->bool)#(num->C->bool)->bool))) = &0`
    SUBST1_TAC THENL [ASM_SMT_TAC[]; REWRITE_TAC[GROUP_ZPOW_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`galois_group(k',l') (h':C->D)`;
                 `galois_group(k,l) (h:A->B)`; `r:(D->D)->B->B`;
                 `F':(C->bool)->bool`;
                 `\P. group_zpow (galois_group(k',l') (h':C->D))
                       ((fb':(C->bool)->D->D) P) ((vx:(C->bool)->int) P)`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    X_GEN_TAC `P:C->bool` THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_ZPOW THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:C->bool` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `fb':(C->bool)->D->D`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (galois_group(k,l) (h:A->B)) F'
     (\P. group_zpow (galois_group(k,l) h)
           ((fb:(A->bool)->B->B) ((c:(C->bool)->A->bool) P))
           (&((e:(C->bool)->num) P) * (vx:(C->bool)->int) P))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `P:C->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    FIRST_ASSUM(MP_TAC o SPEC `P:C->bool` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `fb':(C->bool)->D->D`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_ZPOW (ASSUME
      `group_homomorphism (galois_group (k',l') (h':C->D),
                           galois_group (k,l) (h:A->B)) (r:(D->D)->B->B)`);
                 GROUP_ZPOW_MUL; GROUP_ZPOW_POW];
    ALL_TAC] THEN
  REWRITE_TAC[idele_frobenius_outside; idelic_norm; SND] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (galois_group(k,l) (h:A->B))
     {p | prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0(ring_of_integers k)}) /\ ~(p IN S)}
     (\p. group_sum (galois_group(k,l) h)
           {P | P IN F' /\ (c:(C->bool)->A->bool) P = p}
           (\P. group_zpow (galois_group(k,l) h)
                 ((fb:(A->bool)->B->B) (c P))
                 (&((e:(C->bool)->num) P) * (vx:(C->bool)->int) P)))` THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `group_sum (galois_group(k,l) (h:A->B))
       (IMAGE (c:(C->bool)->A->bool) F')
       (\p. group_sum (galois_group(k,l) h)
             {P | P IN F' /\ c P = p}
             (\P. group_zpow (galois_group(k,l) h)
                   ((fb:(A->bool)->B->B) (c P))
                   (&((e:(C->bool)->num) P) * (vx:(C->bool)->int) P)))` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `monoidal(group_add(galois_group(k,l) (h:A->B)))`
      ASSUME_TAC THENL [ASM_REWRITE_TAC[MONOIDAL_GROUP_ADD]; ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_ITERATE o
        lhand o snd) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_ITERATE o
        rand o snd) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_SUM]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       [`group_add (galois_group(k,l) (h:A->B))`; `c:(C->bool)->A->bool`;
        `\P. group_zpow (galois_group(k,l) (h:A->B))
              ((fb:(A->bool)->B->B) ((c:(C->bool)->A->bool) P))
              (&((e:(C->bool)->num) P) * (vx:(C->bool)->int) P)`;
        `F':(C->bool)->bool`]
       (REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] ITERATE_IMAGE_GEN)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC(MATCH_MP
       (INST_TYPE [`:A->bool`,`:A`; `:B->B`,`:B`] ITERATE_EQ) (ASSUME
       `monoidal(group_add(galois_group(k,l) (h:A->B)))`)) THEN
      REWRITE_TAC[FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC ABELIAN_GROUP_SUM_ITERATE THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `P:C->bool` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `P:C->bool` o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `fb':(C->bool)->D->D`)) (concl th))) THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_SUM_EQ_ID THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `P:C->bool` THEN STRIP_TAC THEN
    UNDISCH_TAC `~((p:A->bool) IN IMAGE (c:(C->bool)->A->bool) F')` THEN
    REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `p:A->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = {ring_0(k:A ring)})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(p = {ring_0(ring_of_integers(k:A ring))})` THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `j:A->C`;
                 `SND(u:((C->complex)->complex)#
                        ((C->bool)->(num->C->bool)#(num->C->bool)->bool))`;
                 `p:A->bool`] FINITE_IDELIC_NORM_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `frobenius_element (k,l) (h:A->B) (ring_of_integers l)
     (@Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q) =
    (fb:(A->bool)->B->B) p`
  SUBST1_TAC THENL [EXPAND_TAC "fb" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `j:A->C`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_ZPOW_ISUM o
    rand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `group_sum (galois_group(k,l) (h:A->B))
     {P | P IN F' /\ (c:(C->bool)->A->bool) P = p}
     (\P. group_zpow (galois_group(k,l) h) ((fb:(A->bool)->B->B) p)
           (&(residue_degree (ring_of_integers k,ring_of_integers k')
               (j:A->C) P) *
            finite_adele_valuation (ring_of_integers k') P
             (SND(u:((C->complex)->complex)#
                    ((C->bool)->(num->C->bool)#(num->C->bool)->bool)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `P:C->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["e"; "vx"] THEN REWRITE_TAC[];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC I [SUBSET] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `P:C->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN EXPAND_TAC "c" THEN
      REWRITE_TAC[] THEN SET_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `P:C->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:A->C`; `k:A ring`; `k':C ring`; `p:A->bool`;
                 `P:C->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `j:A->C`; `p:A->bool`;
                 `P:C->bool`] RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(c:(C->bool)->A->bool) P = p` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((P:C->bool) IN S')` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `P:C->bool` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `S':(C->bool)->bool`)) (concl th) &&
        can (find_term ((=) `S:(A->bool)->bool`)) (concl th) &&
        not(can (find_term ((=) `fb':(C->bool)->D->D`)) (concl th)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_valuation (ring_of_integers k') P
     (SND(u:((C->complex)->complex)#
            ((C->bool)->(num->C->bool)#(num->C->bool)->bool))) = &0`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `~((P:C->bool) IN F' /\ (c:(C->bool)->A->bool) P = p)` THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["F'"; "vx"] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; RING_OF_INTEGERS];
    REWRITE_TAC[INT_MUL_RZERO; GROUP_ZPOW_0]]);;

let IDELE_FROBENIUS_OUTSIDE_SUPERSET = prove
 (`!(k:A ring) (l:B ring) h S S'
    (x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             P IN S'
             ==> P IN S) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             P IN S /\ ~(P IN S')
             ==> finite_adele_valuation (ring_of_integers k) P (SND x) = &0)
        ==> idele_frobenius_outside (k,l) h S x =
            idele_frobenius_outside (k,l) h S' x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[idele_frobenius_outside] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; RING_OF_INTEGERS] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `finite_adele_valuation (ring_of_integers k) P
       (SND(x:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))) = &0`
    SUBST1_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[GROUP_ZPOW_0]]]);;
