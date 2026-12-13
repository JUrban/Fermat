(* ========================================================================= *)
(* Langlands-Tunnell at 3: the lifted seed over K6 is the eigensystem of a   *)
(* bounded genuine cuspidal realization (the dihedral form over K6), from    *)
(* the theta theorem and the three files of the Galois side.                 *)
(*                                                                           *)
(* Setting (FLT/ltgalois.ml, FLT/ltlift.ml): L is a number field, Galois     *)
(* over its prime subfield Q0 = subfield_generated L {}, e is a group        *)
(* isomorphism from galois_group(Q0,L) I onto GL2(F3) =                      *)
(* general_linear_group(integer_mod_ring 3), and lt_det_dictionary_row L e   *)
(* holds. H = lt_quat_h L e, K6 = subfield_generated L (fixed_field L H),    *)
(* and the seed lt_lift_trace_seed L e H = (N0,a0,b0) has the values a0 w,   *)
(* b0 w in zsqrtd_ring(--(&2)), which lt_iota maps to the complex numbers.   *)
(*                                                                           *)
(* LT_DIHEDRAL_FORM: there are N, a, b such that (N,a,b) is a Hecke          *)
(* eigensystem of K6 with values in zsqrtd_ring(--(&2)), it agrees with the  *)
(* seed outside a finite set of primes, and eigensystem_map lt_iota (N,a,b)  *)
(* is arith_bounded_genuine_cusp_realizable at the production pins of every  *)
(* Siegel union of K6 (FLT/cusprealization.ml, FLT/cuspspectral.ml).         *)
(* LTDF_SEED_REALIZABLE is the form with the witness: for the seed           *)
(* (N0,a0,b0) there is an N such that (N,a0,b0) is such an eigensystem and   *)
(* its image under lt_iota is realizable at these pins; N is the level of    *)
(* the theta theorem.                                                        *)
(*                                                                           *)
(* The theta theorem is DIHEDRAL_THETA_CUSP_REALIZABLE: for number fields k  *)
(* inside m on one type, m of degree 2 over k, k without real embedding, and *)
(* a Hecke character chi of m of finite order that is unramified with        *)
(* different values at the two primes over some split prime, an eigensystem  *)
(* (N,a,b) over k with a P = chi(P1) + chi(P2), b P = chi(P1) chi(P2) at the *)
(* split primes and a P = 0, b P = -chi(Q) at the primes with a prime Q of   *)
(* residue degree 2 over them, outside a finite set, is realizable at these  *)
(* pins. It is proved in FLT/thetadihedral.ml (from the theta lift of the    *)
(* datum of the Weil representations) and is used here at the type B.        *)
(*                                                                           *)
(* The route.                                                                *)
(* 1 LT_DIHEDRAL_GALOIS (FLT/ltdihedralgalois.ml): a field M of degree 2     *)
(*   over K6 inside L, L abelian over M, a character theta of                *)
(*   galois_group(M,L) I, and the table: outside a finite set of primes w of *)
(*   K6, lt_iota(a0 w) and lt_iota(b0 w) are the sum and the product of the  *)
(*   values artin_local_value (M,L) I theta at two different primes of M     *)
(*   over w; if only one prime P lies over w, its residue degree is 2, a0 w  *)
(*   is 0 and lt_iota(b0 w) is minus the value at P; and outside every       *)
(*   finite set there is a w with two primes over it where the values        *)
(*   differ.                                                                 *)
(* 2 HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_TOWER                       *)
(*   (FLT/heckecharartin.ml): a Hecke character chi of M of finite order     *)
(*   that is unramified, with chi(uniformizer_idele M Q) = artin_local_value *)
(*   (M,L) I theta Q, at the primes Q of M over the primes of K6 outside a   *)
(*   finite set.                                                             *)
(*   LTDF_HECKE_CHARACTER puts 1 and 2 together: the table and the split     *)
(*   prime in terms of chi, with "Q over w" in the form of the theta         *)
(*   theorem, prime_ideal (ring_of_integers M) Q /\ IMAGE I w SUBSET Q. The  *)
(*   two files have it as Q INTER ring_carrier(ring_of_integers K6) = w; the *)
(*   bridge is RING_OF_INTEGERS_PRIME_IDEAL_ABOVE_INTER, the case h = I of   *)
(*   RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION (ANT/relative_split.ml).       *)
(* 3 LT_K6_NO_REAL_EMBEDDING (FLT/ltcuberoots.ml): real_embeddings K6 = {};  *)
(*   the only use of lt_det_dictionary_row.                                  *)
(* 4 The theta theorem for k = K6, m = M and chi gives (N,a,b) and a finite  *)
(*   set.                                                                    *)
(* 5 LTDF_EIGENVALUES_AGREE: outside the union of the finite sets, a w =     *)
(*   lt_iota(a0 w) and b w = lt_iota(b0 w). There is a prime Q of M over w   *)
(*   (NUMBER_FIELD_PRIME_IDEALS_ABOVE, ANT/relative_split.ml); if there is a *)
(*   second one, both pairs are the sum and the product of the two values of *)
(*   chi; if not, Q has residue degree 2 by the table, and both pairs are 0  *)
(*   and minus the value of chi at Q. The lemma is stated for any two pairs  *)
(*   of complex functions with these tables.                                 *)
(* 6 ARITH_BOUNDED_GENUINE_CUSP_REALIZABLE_AGREE: realizability at a set of  *)
(*   pins depends on the level and on the values outside a finite set of     *)
(*   primes only (the finite set of a realization is enlarged; the clauses   *)
(*   of smooth_cusp_realization_at that mention a and b speak of the primes  *)
(*   outside it, and to_raw_central changes b P by a factor that depends on  *)
(*   P only). So eigensystem_map lt_iota (N,a0,b0) is realizable wherever    *)
(*   (N,a,b) is. (N,a0,b0) is a Hecke eigensystem with values in             *)
(*   zsqrtd_ring(--(&2)) since N is a nonzero ideal and the carrier of that  *)
(*   ring is the whole type (IN_ZSQRTD_RING, FLT/ltlift.ml).                 *)
(*                                                                           *)
(* General lemmas (first section): SMOOTH_CUSP_REALIZATION_AT_AGREE,         *)
(* ARITH_GENUINE_CUSP_REALIZABLE_AGREE and                                   *)
(* ARITH_BOUNDED_GENUINE_CUSP_REALIZABLE_AGREE;                              *)
(* RING_OF_INTEGERS_PRIME_IDEAL_ABOVE_INTER (LTDG_PRIME_OVER_INCLUSION of    *)
(* FLT/ltdihedralgalois.ml is the same statement with p SUBSET P).           *)
(*                                                                           *)
(* Loading: the three files of the Galois side in this order (the chain of   *)
(* FLT/ltcentralchar.ml first, as in FLT/ltdihedralgalois.ml), then          *)
(* FLT/cuspspectral.ml (siegel_union) and FLT/thetadihedral.ml (the theta    *)
(* theorem). The file sets its numeral priorities after these lines and      *)
(* restores the interface at the end.                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 8 theorems of this file are kept.    *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let ltdihedralform_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ltdihedralgalois.ml";;
type_invention_error := false;;
needs "FLT/heckecharartin.ml";;
type_invention_error := false;;
needs "FLT/ltcuberoots.ml";;
type_invention_error := false;;
needs "FLT/cuspspectral.ml";;
type_invention_error := false;;
needs "FLT/thetadihedral.ml";;
type_invention_error := ltdihedralform_saved_tie;;

let ltdihedralform_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: cuspidal realizations and realizability depend on the     *)
(* values of the eigensystem outside a finite set of primes only.            *)
(* ------------------------------------------------------------------------- *)

(* A realization (f,xi,s) of (N,a,b) is a realization of (N,a',b') with the  *)
(* exceptional set s UNION s' if a = a' and b = b' at the nonzero primes     *)
(* outside s'.                                                               *)

let SMOOTH_CUSP_REALIZATION_AT_AGREE = prove
 (`!(k:A ring) m d z u gen n N a b a' b' f xi s s'.
        FINITE s' /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN s')
             ==> a P = a' P /\ b P = b' P) /\
        smooth_cusp_realization_at k (m,d,z,u,gen,n) (N,a,b) (f,xi,s)
        ==> smooth_cusp_realization_at k (m,d,z,u,gen,n) (N,a',b')
              (f,xi,s UNION s')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[smooth_cusp_realization_at] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "agree") MP_TAC)) THEN
  REPEAT(MATCH_MP_TAC MONO_AND THEN CONJ_TAC THENL
   [REWRITE_TAC[] THEN NO_TAC; ALL_TAC]) THEN
  ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "agree" (MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `P:A->bool` THEN GEN_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "agree" (MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let ARITH_BOUNDED_GENUINE_CUSP_REALIZABLE_AGREE = prove
 (`!(k:A ring) ps N a b a' b' s.
        FINITE s /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN s)
             ==> a P = a' P /\ b P = b' P) /\
        arith_bounded_genuine_cusp_realizable k ps (N,a,b)
        ==> arith_bounded_genuine_cusp_realizable k ps (N,a',b')`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[arith_bounded_genuine_cusp_realizable; to_raw_central] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "real"))) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> REMOVE_THEN "real" (MP_TAC o C MATCH_MP th)) THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(s1:(A->bool)->bool) UNION s` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_CUSP_REALIZATION_AT_AGREE THEN
  MAP_EVERY EXISTS_TAC
   [`a:(A->bool)->complex`;
    `\P. inv(Cx(&(ideal_norm (ring_of_integers (k:A ring)) P))) *
         (b:(A->bool)->complex) P`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General lemma: the two forms of "the prime P of l lies over the prime p   *)
(* of k" for fields k inside l on one type (the inclusion is I): p is        *)
(* contained in P, the form of ANT/relative_split.ml for h = I, iff P meets  *)
(* the integers of k in p, the form of lt_prime_over (FLT/ltgalois.ml).      *)
(* ------------------------------------------------------------------------- *)

let RING_OF_INTEGERS_PRIME_IDEAL_ABOVE_INTER = prove
 (`!(k:A ring) l p P.
        field k /\ number_field l /\ ring_homomorphism(k,l) I /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) P
        ==> (IMAGE I p SUBSET P <=>
             P INTER ring_carrier(ring_of_integers k) = p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A ring`; `I:A->A`; `p:A->bool`;
                 `P:A->bool`] RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Step 5: the dihedral table determines the eigenvalues. Let chi be a       *)
(* function on the ideles of m. If (a,b) has, outside s, the values that the *)
(* theta theorem gives (sum and product of the values of chi at two          *)
(* different primes over P; 0 and minus the value of chi at a prime of       *)
(* residue degree 2 over P), and (a',b') has, outside s', the values of the  *)
(* table of the Galois side (the same at two different primes; at a prime Q  *)
(* that is the only one over P: its residue degree is 2, and 0 and minus the *)
(* value of chi at Q), then a = a' and b = b' outside s UNION s'. There is a *)
(* prime of m over P (NUMBER_FIELD_PRIME_IDEALS_ABOVE), and it is either the *)
(* only one or there is a second one.                                        *)
(* ------------------------------------------------------------------------- *)

let LTDF_EIGENVALUES_AGREE = prove
 (`!(k:A ring) (m:A ring) chi a b a' b' s s'.
        field k /\ number_field m /\ ring_homomorphism(k,m) I /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN s)
             ==> (!P1 P2.
                    prime_ideal (ring_of_integers m) P1 /\
                    IMAGE I P SUBSET P1 /\
                    prime_ideal (ring_of_integers m) P2 /\
                    IMAGE I P SUBSET P2 /\ ~(P1 = P2)
                    ==> a P = chi(uniformizer_idele m P1) +
                              chi(uniformizer_idele m P2) /\
                        b P = chi(uniformizer_idele m P1) *
                              chi(uniformizer_idele m P2)) /\
                 (!Q. prime_ideal (ring_of_integers m) Q /\
                      IMAGE I P SUBSET Q /\
                      residue_degree
                        (ring_of_integers k,ring_of_integers m) I Q = 2
                      ==> a P = Cx(&0) /\
                          b P = --chi(uniformizer_idele m Q))) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN s')
             ==> (!P1 P2.
                    prime_ideal (ring_of_integers m) P1 /\
                    IMAGE I P SUBSET P1 /\
                    prime_ideal (ring_of_integers m) P2 /\
                    IMAGE I P SUBSET P2 /\ ~(P1 = P2)
                    ==> a' P = chi(uniformizer_idele m P1) +
                               chi(uniformizer_idele m P2) /\
                        b' P = chi(uniformizer_idele m P1) *
                               chi(uniformizer_idele m P2)) /\
                 (!Q. prime_ideal (ring_of_integers m) Q /\
                      IMAGE I P SUBSET Q /\
                      (!Q'. prime_ideal (ring_of_integers m) Q' /\
                            IMAGE I P SUBSET Q'
                            ==> Q' = Q)
                      ==> residue_degree
                            (ring_of_integers k,ring_of_integers m) I Q = 2 /\
                          a' P = Cx(&0) /\
                          b' P = --chi(uniformizer_idele m Q)))
        ==> !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                ~(P IN s) /\ ~(P IN s')
                ==> a P = a' P /\ b P = b' P`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "theta") (LABEL_TAC "seed"))))) THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  REMOVE_THEN "theta" (MP_TAC o SPEC `P:A->bool`) THEN
  REMOVE_THEN "seed" (MP_TAC o SPEC `P:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s2") (LABEL_TAC "s1")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "t2") (LABEL_TAC "t1")) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:A->bool` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC
   `!Q':A->bool.
        prime_ideal (ring_of_integers (m:A ring)) Q' /\
        IMAGE I (P:A->bool) SUBSET Q'
        ==> Q' = Q`
  THENL
   [REMOVE_THEN "s1" (MP_TAC o SPEC `Q:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "t1" (MP_TAC o SPEC `Q:A->bool`) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q':A->bool` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "s2" (MP_TAC o SPECL [`Q':A->bool`; `Q:A->bool`]) THEN
    REMOVE_THEN "t2" (MP_TAC o SPECL [`Q':A->bool`; `Q:A->bool`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Steps 1, 2 and 4: the Galois side in the words of the theta theorem. For  *)
(* the seed (N,a,b) over K6 there are a number field M of degree 2 over K6   *)
(* and a Hecke character chi of M of finite order such that, outside a       *)
(* finite set of primes w of K6: at two different primes P1, P2 of M over w, *)
(* lt_iota(a w) and lt_iota(b w) are the sum and the product of the values   *)
(* of chi at the uniformizer ideles of P1 and P2; and if Q is the only prime *)
(* of M over w, its residue degree is 2, lt_iota(a w) = 0 and lt_iota(b w)   *)
(* is minus the value of chi at the uniformizer idele of Q; and outside      *)
(* every finite set there is a prime w with two primes P1, P2 over it at     *)
(* which chi is unramified with different values. "Over" is in the form of   *)
(* the theta theorem, IMAGE I w SUBSET P. M and the character theta of       *)
(* galois_group(M,L) I are those of LT_DIHEDRAL_GALOIS, chi is the Hecke     *)
(* character of theta (HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_TOWER),   *)
(* and the exceptional set is the union of the two exceptional sets.         *)
(* ------------------------------------------------------------------------- *)

let LTDF_HECKE_CHARACTER = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) (N:B->bool) a b.
     let K6 = subfield_generated L (fixed_field L (lt_quat_h L e)) in
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     group_isomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     lt_lift_trace_seed L e (lt_quat_h L e) = (N,a,b)
     ==> ?(M:B ring) chi.
           number_field K6 /\ number_field M /\
           ring_homomorphism(K6,M) I /\
           extension_degree(K6,M) I = 2 /\
           finite_order_hecke_character M chi /\
           (?s. FINITE s /\
                !w. prime_ideal (ring_of_integers K6) w /\
                    ~(w = {ring_0 K6}) /\ ~(w IN s)
                    ==> (!P1 P2.
                           prime_ideal (ring_of_integers M) P1 /\
                           IMAGE I w SUBSET P1 /\
                           prime_ideal (ring_of_integers M) P2 /\
                           IMAGE I w SUBSET P2 /\ ~(P1 = P2)
                           ==> lt_iota(a w) =
                               chi(uniformizer_idele M P1) +
                               chi(uniformizer_idele M P2) /\
                               lt_iota(b w) =
                               chi(uniformizer_idele M P1) *
                               chi(uniformizer_idele M P2)) /\
                        (!Q. prime_ideal (ring_of_integers M) Q /\
                             IMAGE I w SUBSET Q /\
                             (!Q'. prime_ideal (ring_of_integers M) Q' /\
                                   IMAGE I w SUBSET Q'
                                   ==> Q' = Q)
                             ==> residue_degree
                                   (ring_of_integers K6,ring_of_integers M)
                                   I Q = 2 /\
                                 lt_iota(a w) = Cx(&0) /\
                                 lt_iota(b w) =
                                 --chi(uniformizer_idele M Q))) /\
           (!s. FINITE s
                ==> ?w P1 P2.
                      prime_ideal (ring_of_integers K6) w /\
                      ~(w = {ring_0 K6}) /\ ~(w IN s) /\
                      prime_ideal (ring_of_integers M) P1 /\
                      IMAGE I w SUBSET P1 /\
                      prime_ideal (ring_of_integers M) P2 /\
                      IMAGE I w SUBSET P2 /\ ~(P1 = P2) /\
                      hecke_unramified_at M chi P1 /\
                      hecke_unramified_at M chi P2 /\
                      ~(chi(uniformizer_idele M P1) =
                        chi(uniformizer_idele M P2)))`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `N:B->bool`;
                `a:(B->bool)->int#int`; `b:(B->bool)->int#int`]
    (LTDG_UNLET LT_DIHEDRAL_GALOIS)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `K6 = subfield_generated (L:B ring) (fixed_field L (lt_quat_h L e))` THEN
  DISCH_THEN(X_CHOOSE_THEN `M:B ring`
   (X_CHOOSE_THEN `theta:(B->B)->complex` (fun th ->
      let ths = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC (fst(chop_list 8 ths)) THEN
      X_CHOOSE_THEN `t:(B->bool)->bool`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "table")) (el 8 ths) THEN
      LABEL_TAC "split" (el 9 ths)))) THEN
  MP_TAC(ISPECL [`K6:B ring`; `M:B ring`; `L:B ring`;
                 `theta:(B->B)->complex`]
    HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_TOWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `chi:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`
   (X_CHOOSE_THEN `s0:(B->bool)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hecke"))))) THEN
  MAP_EVERY EXISTS_TAC
   [`M:B ring`;
    `chi:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!w Q. prime_ideal (ring_of_integers (K6:B ring)) w /\
          ~(w = {ring_0 K6}) /\
          prime_ideal (ring_of_integers (M:B ring)) Q
          ==> (IMAGE I w SUBSET Q <=>
               Q INTER ring_carrier(ring_of_integers K6) = w)`
   (LABEL_TAC "bridge") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_OF_INTEGERS_PRIME_IDEAL_ABOVE_INTER THEN
    EXISTS_TAC `M:B ring` THEN ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `(t:(B->bool)->bool) UNION s0` THEN
    ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM] THEN
    X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "table" (MP_TAC o SPEC `w:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "two") (LABEL_TAC "one")))) THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`P1:B->bool`; `P2:B->bool`] THEN STRIP_TAC THEN
      LTDG_USE_TAC "bridge" [`w:B->bool`; `P1:B->bool`] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      LTDG_USE_TAC "bridge" [`w:B->bool`; `P2:B->bool`] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      LTDG_USE_TAC "hecke" [`w:B->bool`; `P1:B->bool`] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      LTDG_USE_TAC "hecke" [`w:B->bool`; `P2:B->bool`] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      REMOVE_THEN "two" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
      LTDG_USE_TAC "bridge" [`w:B->bool`; `Q:B->bool`] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      LTDG_USE_TAC "hecke" [`w:B->bool`; `Q:B->bool`] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      REMOVE_THEN "one" (MP_TAC o SPEC `Q:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [X_GEN_TAC `Q':B->bool` THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        LTDG_USE_TAC "bridge" [`w:B->bool`; `Q':B->bool`] THEN
        ASM_REWRITE_TAC[];
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[lt_iota; FST; SND; int_of_num_th; COMPLEX_MUL_LZERO;
                    COMPLEX_ADD_LID]]];
    X_GEN_TAC `s:(B->bool)->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "split" (MP_TAC o SPEC `(s:(B->bool)->bool) UNION s0`) THEN
    ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:B->bool` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `P1:B->bool` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `P2:B->bool` THEN
    STRIP_TAC THEN
    LTDG_USE_TAC "hecke" [`w:B->bool`; `P1:B->bool`] THEN STRIP_TAC THEN
    LTDG_USE_TAC "hecke" [`w:B->bool`; `P2:B->bool`] THEN STRIP_TAC THEN
    LTDG_USE_TAC "bridge" [`w:B->bool`; `P1:B->bool`] THEN
    LTDG_USE_TAC "bridge" [`w:B->bool`; `P2:B->bool`] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The dihedral form over K6 (steps 3, 4 and 6), with the witness: the theta *)
(* theorem for K6, M and chi gives a complex eigensystem (N,a,b), realizable *)
(* at the production pins of every Siegel union, whose values are those of   *)
(* the table outside a finite set; so the image of (N,a0,b0) under lt_iota,  *)
(* a0 and b0 the values of the seed, is realizable there as well, and        *)
(* (N,a0,b0) is a Hecke eigensystem with values in zsqrtd_ring(--(&2)). K6   *)
(* has no real embedding by LT_K6_NO_REAL_EMBEDDING (the only use of         *)
(* lt_det_dictionary_row).                                                   *)
(* ------------------------------------------------------------------------- *)

let LTDF_SEED_REALIZABLE = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) (N0:B->bool) a0 b0.
        let K6 = subfield_generated L (fixed_field L (lt_quat_h L e)) in
        number_field L /\
        galois_extension(subfield_generated L {},L) I /\
        group_isomorphism
          (galois_group(subfield_generated L {},L) I,
           general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e /\
        lt_lift_trace_seed L e (lt_quat_h L e) = (N0,a0,b0)
        ==> ?N. hecke_eigensystem K6 (zsqrtd_ring(--(&2))) (N,a0,b0) /\
                !t c u d1 d2.
                   FINITE t /\
                   t SUBSET
                   group_carrier(general_linear_group(adele_ring K6)) /\
                   &0 < c /\ &0 < d1
                   ==> arith_bounded_genuine_cusp_realizable K6
                         (production_pins K6 (siegel_union K6 t c u d1 d2))
                         (eigensystem_map lt_iota (N,a0,b0))`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `real_embeddings
      (subfield_generated (L:B ring) (fixed_field L (lt_quat_h L e))) = {}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LT_K6_NO_REAL_EMBEDDING THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `N0:B->bool`;
                `a0:(B->bool)->int#int`; `b0:(B->bool)->int#int`]
    (LTDG_UNLET LTDF_HECKE_CHARACTER)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `K6 = subfield_generated (L:B ring) (fixed_field L (lt_quat_h L e))` THEN
  DISCH_THEN(X_CHOOSE_THEN `M:B ring` (X_CHOOSE_THEN
   `chi:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`
   (fun th ->
      let ths = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC (fst(chop_list 5 ths)) THEN
      X_CHOOSE_THEN `s0:(B->bool)->bool`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "seed")) (el 5 ths) THEN
      MP_TAC(SPEC `{}:(B->bool)->bool` (el 6 ths))))) THEN
  REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`K6:B ring`; `M:B ring`;
    `chi:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`]
   DIHEDRAL_THETA_CUSP_REALIZABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:B->bool`
   (X_CHOOSE_THEN `a:(B->bool)->complex`
     (X_CHOOSE_THEN `b:(B->bool)->complex`
       (X_CHOOSE_THEN `s:(B->bool)->bool`
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 (LABEL_TAC "theta")
                            (LABEL_TAC "real")))))))) THEN
  EXISTS_TAC `N:B->bool` THEN CONJ_TAC THENL
   [UNDISCH_TAC `hecke_eigensystem (K6:B ring) complex_ring (N,a,b)` THEN
    REWRITE_TAC[hecke_eigensystem; IN_ZSQRTD_RING] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    USE_THEN "real" (fun r -> ASSUME_TAC(MATCH_MP r th))) THEN
  REWRITE_TAC[eigensystem_map] THEN
  MATCH_MP_TAC ARITH_BOUNDED_GENUINE_CUSP_REALIZABLE_AGREE THEN
  MAP_EVERY EXISTS_TAC
   [`a:(B->bool)->complex`; `b:(B->bool)->complex`;
    `(s:(B->bool)->bool) UNION s0`] THEN
  ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM] THEN
  MATCH_MP_TAC LTDF_EIGENVALUES_AGREE THEN
  MAP_EVERY EXISTS_TAC
   [`M:B ring`;
    `chi:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "theta" ACCEPT_TAC;
    USE_THEN "seed" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The statement for the descent from K6. The witness is (N,a0,b0) for the   *)
(* seed (N0,a0,b0); it agrees with the seed at every prime (the levels may   *)
(* differ).                                                                  *)
(* ------------------------------------------------------------------------- *)

let LT_DIHEDRAL_FORM = prove
 (`!(L:B ring) (e:(B->B)->int^2^2).
        number_field L /\
        galois_extension(subfield_generated L {},L) I /\
        group_isomorphism
          (galois_group(subfield_generated L {},L) I,
           general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e
        ==> ?N a b.
              hecke_eigensystem
                (subfield_generated L (fixed_field L (lt_quat_h L e)))
                (zsqrtd_ring(--(&2))) (N,a,b) /\
              agrees_away_from_finite
                (subfield_generated L (fixed_field L (lt_quat_h L e)))
                (N,a,b) (lt_lift_trace_seed L e (lt_quat_h L e)) /\
              !t c u d1 d2.
                 FINITE t /\
                 t SUBSET
                 group_carrier
                  (general_linear_group
                    (adele_ring
                      (subfield_generated L
                         (fixed_field L (lt_quat_h L e))))) /\
                 &0 < c /\ &0 < d1
                 ==> arith_bounded_genuine_cusp_realizable
                       (subfield_generated L (fixed_field L (lt_quat_h L e)))
                       (production_pins
                         (subfield_generated L
                            (fixed_field L (lt_quat_h L e)))
                         (siegel_union
                           (subfield_generated L
                              (fixed_field L (lt_quat_h L e)))
                           t c u d1 d2))
                       (eigensystem_map lt_iota (N,a,b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?(N0:B->bool) (a0:(B->bool)->int#int) (b0:(B->bool)->int#int).
        lt_lift_trace_seed (L:B ring) e (lt_quat_h L e) = (N0,a0,b0)`
  STRIP_ASSUME_TAC THENL [MESON_TAC[PAIR_SURJECTIVE]; ALL_TAC] THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `N0:B->bool`;
                `a0:(B->bool)->int#int`; `b0:(B->bool)->int#int`]
    (LTDG_UNLET LTDF_SEED_REALIZABLE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:B->bool` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`N:B->bool`; `a0:(B->bool)->int#int`; `b0:(B->bool)->int#int`] THEN
  ASM_REWRITE_TAC[agrees_away_from_finite] THEN
  EXISTS_TAC `{}:(B->bool)->bool` THEN REWRITE_TAC[FINITE_EMPTY]);;

the_interface := ltdihedralform_saved_interface;;
