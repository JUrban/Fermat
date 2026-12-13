(* ========================================================================= *)
(* Tamagawa numbers of elliptic curves over a number field k at the          *)
(* nonzero primes P of its ring of integers O, and the global invariants:    *)
(* the primes of bad reduction, the conductor ideal, the minimal             *)
(* discriminant ideal and the Tamagawa product.                              *)
(*                                                                           *)
(* The splitting conditions of tamagawa.ml are multiplied through by         *)
(* powers of a uniformizer pi, like the tests of nftate.ml:                  *)
(* nf_root2 k P m B C says that Y^2 + (B / pi^m) Y - C / pi^(2m) has a       *)
(* root mod P, written w = pi^m y, and nf_root2_gen does the same for the    *)
(* quadratic of I*_n with n even. Only the number of roots in O/P of the     *)
(* cubic of type I0* uses a uniformizer (a fixed one, nf_uniformizer; the    *)
(* number does not depend on the choice, NF_TATE_ROOTS_I0S_INVARIANT).       *)
(*                                                                           *)
(* nf_ec_tamagawa k P a is the Tamagawa number c_P, computed from the        *)
(* normal form where Tate's algorithm stops (NF_EC_TAMAGAWA,                 *)
(* NF_EC_TAMAGAWA_KODAIRA): 1 for good reduction, n for split I_n, 2 or 1    *)
(* for non-split I_n with n even or odd, 1 for II and II*, 2 for III and     *)
(* III*, 1 or 3 for IV and IV*, 1 + #roots for I0*, 2 or 4 for I*_n. It is   *)
(* an isomorphism invariant with 1 <= c_P <= m_P (NF_EC_TAMAGAWA_INVARIANT,  *)
(* NF_EC_TAMAGAWA_COMPONENTS).                                               *)
(*                                                                           *)
(* The conductor nf_ec_conductor k a is the product of P^f_P over the        *)
(* finitely many primes of bad reduction (NF_EC_BAD_PRIMES_FINITE). It is    *)
(* the nonzero ideal with valuation f_P at every P                           *)
(* (NF_EC_CONDUCTOR_VALUATION, NF_EC_CONDUCTOR_UNIQUE). It equals O iff      *)
(* the reduction is good everywhere, and it is radical iff E is              *)
(* semistable (NF_EC_CONDUCTOR_UNIT, NF_EC_CONDUCTOR_SEMISTABLE). The        *)
(* minimal discriminant ideal divides the discriminant of every integral     *)
(* model, with equality iff the model is minimal at every P                  *)
(* (NF_EC_MINDISC_IDEAL_INTEGRAL), and the conductor divides it              *)
(* (NF_EC_CONDUCTOR_MINDISC).                                                *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nftate.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nftamagawa_iface = !the_interface;;
let ellport_nftamagawa_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* Y^2 + B Y - C has a root mod P after scaling by pi^m: some w in P^m with *)
(* v_P(w^2 + B w - C) >= 2m + 1.                                             *)

let nf_root2 = new_definition
 `nf_root2 (k:A ring) P m B C <=>
        ?w. nf_pmult k P m w /\
            nf_pmult k P (2 * m + 1)
              (ring_sub k (ring_add k (ring_pow k w 2) (ring_mul k B w)) C)`;;

(* The same for A X^2 + B X + C with v_P(A) = 1: some w in P^m with          *)
(* v_P(A w^2 + B w + C) >= 2m + 2.                                           *)

let nf_root2_gen = new_definition
 `nf_root2_gen (k:A ring) P m A B C <=>
        ?w. nf_pmult k P m w /\
            nf_pmult k P (2 * m + 2)
              (ring_add k
                (ring_add k (ring_mul k A (ring_pow k w 2)) (ring_mul k B w))
                C)`;;

(* A fixed uniformizer of P, and the number of roots in the residue field    *)
(* O/P of T^3 + b T^2 + c T + d for P-integral b, c, d.                      *)

let nf_uniformizer = new_definition
 `nf_uniformizer (k:A ring) P =
        @w. w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P w = &1`;;

let nf_roots3 = new_definition
 `nf_roots3 (k:A ring) P b c d =
        CARD {z | z IN ring_carrier(nf_residue_field k P) /\
                  ring_add (nf_residue_field k P)
                   (ring_add (nf_residue_field k P)
                     (ring_add (nf_residue_field k P)
                       (ring_pow (nf_residue_field k P) z 3)
                       (ring_mul (nf_residue_field k P) (nf_residue k P b)
                         (ring_pow (nf_residue_field k P) z 2)))
                     (ring_mul (nf_residue_field k P) (nf_residue k P c) z))
                   (nf_residue k P d) =
                  ring_0(nf_residue_field k P)}`;;

(* The cubic T^3 + a2,1 T^2 + a4,2 T + a6,3 of step 6, for type I0*.         *)

let nf_tate_roots3 = new_definition
 `nf_tate_roots3 (k:A ring) P (a1:A,a2:A,a3:A,a4:A,a6:A) =
        nf_roots3 k P (ring_div k a2 (nf_uniformizer k P))
                      (ring_div k a4 (ring_pow k (nf_uniformizer k P) 2))
                      (ring_div k a6 (ring_pow k (nf_uniformizer k P) 3))`;;

(* The final quadratic of the I*_n subprocedure splits: for odd n            *)
(* Y^2 + a3,e Y - a6,n+3 with e = (n + 3) / 2, for even n                    *)
(* a2,1 X^2 + a4,e X + a6,n+3 with e = (n + 4) / 2.                          *)

let nf_tate_istar_split = new_definition
 `nf_tate_istar_split (k:A ring) P n (a1:A,a2:A,a3:A,a4:A,a6:A) <=>
        if ODD n then nf_root2 k P ((n + 4) DIV 2) a3 a6
        else nf_root2_gen k P ((n + 2) DIV 2) a2 a4 a6`;;

(* The model is in the normal form where Tate's algorithm stops (for I_n:    *)
(* with the node at (0,0), tangents T^2 + a1 T - a2) with Tamagawa number c. *)

let nf_tate_model_tamagawa = new_definition
 `nf_tate_model_tamagawa (k:A ring) P (a1,a2,a3,a4,a6) c <=>
        (nf_good_reduction k P (a1,a2,a3,a4,a6) /\ c = 1) \/
        (?n. nf_tate_nf2 k P (a1,a2,a3,a4,a6) /\
             nf_multiplicative_reduction k P (a1,a2,a3,a4,a6) /\
             nf_pmult k P n (ec_disc(k,a1,a2,a3,a4,a6)) /\
             ~nf_pmult k P (n + 1) (ec_disc(k,a1,a2,a3,a4,a6)) /\
             c = (if nf_root2 k P 0 a1 a2 then n
                  else if EVEN n then 2 else 1)) \/
        (nf_tate_nf3 k P (a1,a2,a3,a4,a6) /\ ~nf_pmult k P 2 a6 /\ c = 1) \/
        (nf_tate_nf4 k P (a1,a2,a3,a4,a6) /\
         ~nf_pmult k P 3 (ec_b8(k,a1,a2,a3,a4,a6)) /\ c = 2) \/
        (nf_tate_nf5 k P (a1,a2,a3,a4,a6) /\
         ~nf_pmult k P 3 (ec_b6(k,a1,a2,a3,a4,a6)) /\
         c = (if nf_root2 k P 1 a3 a6 then 3 else 1)) \/
        (nf_tate_sf6 k P (a1,a2,a3,a4,a6) /\
         ~nf_pmult k P 7 (nf_tate_pdisc k (a1,a2,a3,a4,a6)) /\
         c = 1 + nf_tate_roots3 k P (a1,a2,a3,a4,a6)) \/
        (?n. 1 <= n /\ nf_tate_istar k P n (a1,a2,a3,a4,a6) /\
             ~nf_tate_istar_dbl k P n (a1,a2,a3,a4,a6) /\
             c = (if nf_tate_istar_split k P n (a1,a2,a3,a4,a6) then 4
                  else 2)) \/
        (nf_tate_sf8 k P (a1,a2,a3,a4,a6) /\
         ~nf_tate_dbl8 k P (a1,a2,a3,a4,a6) /\
         c = (if nf_root2 k P 2 a3 a6 then 3 else 1)) \/
        (nf_tate_sf9 k P (a1,a2,a3,a4,a6) /\ ~nf_pmult k P 4 a4 /\ c = 2) \/
        (nf_tate_sf10 k P (a1,a2,a3,a4,a6) /\ ~nf_pmult k P 6 a6 /\ c = 1)`;;

(* The Tamagawa number at P of a curve over k; split multiplicative          *)
(* reduction (the tangents at the node are defined over O/P).                *)

let nf_ec_tamagawa = new_definition
 `nf_ec_tamagawa (k:A ring) P a =
        @c. ?b. nf_ec_model k a b /\ nf_pminimal k P b /\
                nf_tate_model_tamagawa k P b c`;;

let nf_ec_split_multiplicative = new_definition
 `nf_ec_split_multiplicative (k:A ring) P a <=>
        ?b1 b2 b3 b4 b6.
            nf_ec_model k a (b1,b2,b3,b4,b6) /\
            nf_pminimal k P (b1,b2,b3,b4,b6) /\
            nf_tate_nf2 k P (b1,b2,b3,b4,b6) /\
            nf_multiplicative_reduction k P (b1,b2,b3,b4,b6) /\
            nf_root2 k P 0 b1 b2`;;

(* Global invariants: the primes of bad reduction, the conductor ideal (the  *)
(* product of P^f_P), the minimal discriminant ideal (the product of P^v_P   *)
(* of the minimal discriminant at P) and the Tamagawa product.               *)

let nf_ec_bad_primes = new_definition
 `nf_ec_bad_primes (k:A ring) a =
        {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~nf_ec_good_at k P a}`;;

let nf_ec_conductor = new_definition
 `nf_ec_conductor (k:A ring) a =
        ideal_product (ring_of_integers k) (nf_ec_bad_primes k a)
          (\P. ideal_pow (ring_of_integers k) P
                 (nf_ec_conductor_exponent k P a))`;;

let nf_ec_mindisc_ideal = new_definition
 `nf_ec_mindisc_ideal (k:A ring) a =
        ideal_product (ring_of_integers k) (nf_ec_bad_primes k a)
          (\P. ideal_pow (ring_of_integers k) P (nf_ec_mindisc_pord k P a))`;;

let nf_ec_tamagawa_product = new_definition
 `nf_ec_tamagawa_product (k:A ring) a =
        nproduct (nf_ec_bad_primes k a) (\P. nf_ec_tamagawa k P a)`;;

(* ------------------------------------------------------------------------- *)
(* The uniformizer, and roots modulo P under affine substitutions.           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A uniformizer: the chosen nf_uniformizer, and divisions by its powers.    *)
(* ------------------------------------------------------------------------- *)

let NF_UNIFORMIZER_VALUATION = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> nf_uniformizer k P IN ring_carrier(ring_of_integers k) /\
            ~(nf_uniformizer k P = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P
              (nf_uniformizer k P) = &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[nf_uniformizer] THEN
  CONV_TAC SELECT_CONV THEN MATCH_MP_TAC NF_UNIFORMIZER THEN
  ASM_REWRITE_TAC[]);;

let NF_PMULT_DIV_UNIFORMIZER = prove
 (`!k:A ring P m n x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ x IN ring_carrier k
        ==> (nf_pmult k P n
               (ring_div k x (ring_pow k (nf_uniformizer k P) m)) <=>
             nf_pmult k P (n + m) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_UNIFORMIZER_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `nf_uniformizer k P:A`;
                 `m:num`; `n:num`; `x:A`] NTB_UNIF_DIV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[ADD_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* Quadratics under X = u X' + w, u a P-unit and w in P^m.                   *)
(* ------------------------------------------------------------------------- *)

let NMR_UNIT_ID = prove
 (`!r:A ring u v t w.
        u IN ring_carrier r /\ v IN ring_carrier r /\
        t IN ring_carrier r /\ w IN ring_carrier r /\
        ring_mul r u v = ring_1 r
        ==> ring_add r (ring_mul r u (ring_mul r v (ring_sub r t w))) w = t`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NMR_ROOT2_ID = prove
 (`!r:A ring u t w B C B' C'.
        u IN ring_carrier r /\ t IN ring_carrier r /\ w IN ring_carrier r /\
        B IN ring_carrier r /\ C IN ring_carrier r /\
        B' IN ring_carrier r /\ C' IN ring_carrier r
        ==> ring_sub r
              (ring_mul r (ring_pow r u 2)
                (ring_sub r (ring_add r (ring_pow r t 2) (ring_mul r B' t))
                            C'))
              (ring_sub r
                (ring_add r (ring_pow r (ring_add r (ring_mul r u t) w) 2)
                            (ring_mul r B (ring_add r (ring_mul r u t) w)))
                C) =
            ring_sub r
              (ring_mul r (ring_mul r u t)
                (ring_sub r (ring_mul r u B')
                            (ring_add r B (ring_mul r (ring_of_num r 2) w))))
              (ring_sub r (ring_mul r (ring_pow r u 2) C')
                          (ring_sub r (ring_sub r C (ring_mul r w B))
                                      (ring_pow r w 2)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NMR_ROOT2_GEN_ID = prove
 (`!r:A ring u v t w A B C A' B' C'.
        u IN ring_carrier r /\ v IN ring_carrier r /\ t IN ring_carrier r /\
        w IN ring_carrier r /\ A IN ring_carrier r /\ B IN ring_carrier r /\
        C IN ring_carrier r /\ A' IN ring_carrier r /\
        B' IN ring_carrier r /\ C' IN ring_carrier r
        ==> ring_sub r
              (ring_mul r (ring_pow r v 1)
                (ring_add r
                  (ring_add r (ring_mul r A' (ring_pow r t 2))
                              (ring_mul r B' t))
                  C'))
              (ring_add r
                (ring_add r
                  (ring_mul r A (ring_pow r (ring_add r (ring_mul r u t) w) 2))
                  (ring_mul r B (ring_add r (ring_mul r u t) w)))
                C) =
            ring_add r
              (ring_add r
                (ring_mul r
                  (ring_sub r (ring_mul r v A')
                              (ring_mul r (ring_pow r u 2) A))
                  (ring_pow r t 2))
                (ring_mul r
                  (ring_sub r (ring_mul r v B')
                    (ring_mul r u
                      (ring_add r
                        (ring_mul r (ring_of_num r 2) (ring_mul r A w)) B)))
                  t))
              (ring_sub r (ring_mul r v C')
                (ring_add r
                  (ring_add r (ring_mul r A (ring_pow r w 2))
                              (ring_mul r B w))
                  C))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NMR_AFFINE_EXISTS = prove
 (`!k:A ring P m u w Q Q'.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P u /\ ~nf_pmult k P 1 u /\ nf_pmult k P m w /\
        (!t. nf_pmult k P m t
             ==> (Q' t <=> Q (ring_add k (ring_mul k u t) w)))
        ==> ((?t. nf_pmult k P m t /\ Q' t) <=>
             (?t. nf_pmult k P m t /\ Q t))`,
  REPEAT GEN_TAC THEN INTRO_TAC "k p p0 u u1 w pq" THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `ring_add k (ring_mul k u t) w:A` THEN CONJ_TAC THENL
     [NTC_PMULT_ASM_TAC;
      USE_THEN "pq" (MP_TAC o SPEC `t:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul k (ring_inv k u) (ring_sub k t w):A` THEN
  SUBGOAL_THEN
   `nf_pmult k P m (ring_mul k (ring_inv k u) (ring_sub k t w):A)`
  ASSUME_TAC THENL [NTC_PMULT_ASM_TAC; ASM_REWRITE_TAC[]] THEN
  USE_THEN "pq"
   (MP_TAC o SPEC `ring_mul k (ring_inv k u) (ring_sub k t w):A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k u (ring_mul k (ring_inv k u) (ring_sub k t w)))
             w = t:A`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC NMR_UNIT_ID THEN NTB_CARRIER_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]);;

let NF_ROOT2_AFFINE = prove
 (`!k:A ring P m u w B C B' C'.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P u /\ ~nf_pmult k P 1 u /\ nf_pmult k P m w /\
        nf_pint k P B /\ nf_pint k P C /\ nf_pint k P B' /\ nf_pint k P C' /\
        nf_pmult k P (m + 1)
          (ring_sub k (ring_mul k u B')
                      (ring_add k B (ring_mul k (ring_of_num k 2) w))) /\
        nf_pmult k P (2 * m + 1)
          (ring_sub k (ring_mul k (ring_pow k u 2) C')
                      (ring_sub k (ring_sub k C (ring_mul k w B))
                                  (ring_pow k w 2)))
        ==> (nf_root2 k P m B' C' <=> nf_root2 k P m B C)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[nf_root2] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `P:A->bool`; `m:num`; `u:A`; `w:A`;
    `\t:A. nf_pmult k P (2 * m + 1)
             (ring_sub k (ring_add k (ring_pow k t 2) (ring_mul k B t)) C)`;
    `\t:A. nf_pmult k P (2 * m + 1)
             (ring_sub k (ring_add k (ring_pow k t 2) (ring_mul k B' t))
                         C')`]
   NMR_AFFINE_EXISTS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:A` THEN DISCH_TAC THEN NTB_CARRIER_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC NTA_PMULT_UNIT_EQ THEN
  MAP_EVERY EXISTS_TAC [`2`; `u:A`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`; `t:A`; `w:A`; `B:A`; `C:A`; `B':A`;
                 `C':A`] NMR_ROOT2_ID) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  NTC_PMULT_ASM_TAC);;

let NF_ROOT2_GEN_AFFINE = prove
 (`!k:A ring P m u v w A B C A' B' C'.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P u /\ ~nf_pmult k P 1 u /\
        nf_pint k P v /\ ~nf_pmult k P 1 v /\ nf_pmult k P m w /\
        nf_pint k P A /\ nf_pint k P B /\ nf_pint k P C /\
        nf_pint k P A' /\ nf_pint k P B' /\ nf_pint k P C' /\
        nf_pmult k P 2
          (ring_sub k (ring_mul k v A') (ring_mul k (ring_pow k u 2) A)) /\
        nf_pmult k P (m + 2)
          (ring_sub k (ring_mul k v B')
             (ring_mul k u
                (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k A w))
                            B))) /\
        nf_pmult k P (2 * m + 2)
          (ring_sub k (ring_mul k v C')
             (ring_add k
               (ring_add k (ring_mul k A (ring_pow k w 2)) (ring_mul k B w))
               C))
        ==> (nf_root2_gen k P m A' B' C' <=> nf_root2_gen k P m A B C)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[nf_root2_gen] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `P:A->bool`; `m:num`; `u:A`; `w:A`;
    `\t:A. nf_pmult k P (2 * m + 2)
             (ring_add k
               (ring_add k (ring_mul k A (ring_pow k t 2)) (ring_mul k B t))
               C)`;
    `\t:A. nf_pmult k P (2 * m + 2)
             (ring_add k
               (ring_add k (ring_mul k A' (ring_pow k t 2))
                           (ring_mul k B' t))
               C')`]
   NMR_AFFINE_EXISTS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:A` THEN DISCH_TAC THEN NTB_CARRIER_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC NTA_PMULT_UNIT_EQ THEN
  MAP_EVERY EXISTS_TAC [`1`; `v:A`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`; `v:A`; `t:A`; `w:A`; `A:A`; `B:A`;
                 `C:A`; `A':A`; `B':A`; `C':A`] NMR_ROOT2_GEN_ID) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  NTC_PMULT_ASM_TAC);;

(* ------------------------------------------------------------------------- *)
(* Cubics: the number of roots in O/P under z = res(u) z' + res(w).          *)
(* ------------------------------------------------------------------------- *)

let NMR_CUBIC_AFFINE_ID = prove
 (`!r:A ring u w z b c d b' c' d'.
        u IN ring_carrier r /\ w IN ring_carrier r /\ z IN ring_carrier r /\
        b IN ring_carrier r /\ c IN ring_carrier r /\ d IN ring_carrier r /\
        b' IN ring_carrier r /\ c' IN ring_carrier r /\ d' IN ring_carrier r
        ==> ring_add r
             (ring_add r
               (ring_add r (ring_pow r (ring_add r (ring_mul r u z) w) 3)
                 (ring_mul r b (ring_pow r (ring_add r (ring_mul r u z) w) 2)))
               (ring_mul r c (ring_add r (ring_mul r u z) w)))
             d =
            ring_sub r
             (ring_sub r
               (ring_sub r
                 (ring_mul r (ring_pow r u 3)
                   (ring_add r
                     (ring_add r
                       (ring_add r (ring_pow r z 3)
                         (ring_mul r b' (ring_pow r z 2)))
                       (ring_mul r c' z))
                     d'))
                 (ring_mul r (ring_mul r (ring_pow r u 2) (ring_pow r z 2))
                   (ring_sub r (ring_mul r u b')
                     (ring_add r b (ring_mul r (ring_of_num r 3) w)))))
               (ring_mul r (ring_mul r u z)
                 (ring_sub r (ring_mul r (ring_pow r u 2) c')
                   (ring_add r
                     (ring_add r
                       (ring_mul r (ring_of_num r 3) (ring_pow r w 2))
                       (ring_mul r (ring_of_num r 2) (ring_mul r b w)))
                     c))))
             (ring_sub r (ring_mul r (ring_pow r u 3) d')
               (ring_add r
                 (ring_add r
                   (ring_add r (ring_pow r w 3)
                     (ring_mul r b (ring_pow r w 2)))
                   (ring_mul r c w))
                 d))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NMR_CUBIC_AFFINE = prove
 (`!r:A ring u w z b c d b' c' d'.
        u IN ring_carrier r /\ w IN ring_carrier r /\ z IN ring_carrier r /\
        b IN ring_carrier r /\ c IN ring_carrier r /\ d IN ring_carrier r /\
        b' IN ring_carrier r /\ c' IN ring_carrier r /\ d' IN ring_carrier r /\
        ring_sub r (ring_mul r u b')
          (ring_add r b (ring_mul r (ring_of_num r 3) w)) = ring_0 r /\
        ring_sub r (ring_mul r (ring_pow r u 2) c')
          (ring_add r
            (ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r w 2))
                        (ring_mul r (ring_of_num r 2) (ring_mul r b w)))
            c) = ring_0 r /\
        ring_sub r (ring_mul r (ring_pow r u 3) d')
          (ring_add r
            (ring_add r
              (ring_add r (ring_pow r w 3) (ring_mul r b (ring_pow r w 2)))
              (ring_mul r c w))
            d) = ring_0 r
        ==> ring_add r
             (ring_add r
               (ring_add r (ring_pow r (ring_add r (ring_mul r u z) w) 3)
                 (ring_mul r b (ring_pow r (ring_add r (ring_mul r u z) w) 2)))
               (ring_mul r c (ring_add r (ring_mul r u z) w)))
             d =
            ring_mul r (ring_pow r u 3)
              (ring_add r
                (ring_add r
                  (ring_add r (ring_pow r z 3)
                              (ring_mul r b' (ring_pow r z 2)))
                  (ring_mul r c' z))
                d')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `u:A`; `w:A`; `z:A`; `b:A`; `c:A`; `d:A`;
                 `b':A`; `c':A`; `d':A`] NMR_CUBIC_AFFINE_ID) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC);;

let NMR_FIELD_MUL_EQ_0 = prove
 (`!f:A ring a x.
        field f /\ a IN ring_carrier f /\ ~(a = ring_0 f) /\
        x IN ring_carrier f
        ==> (ring_mul f a x = ring_0 f <=> x = ring_0 f)`,
  SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN]);;

let NMR_FIELD_ROOTS3_AFFINE = prove
 (`!f:A ring u w b c d b' c' d'.
        field f /\ FINITE(ring_carrier f) /\
        u IN ring_carrier f /\ ~(u = ring_0 f) /\ w IN ring_carrier f /\
        b IN ring_carrier f /\ c IN ring_carrier f /\ d IN ring_carrier f /\
        b' IN ring_carrier f /\ c' IN ring_carrier f /\ d' IN ring_carrier f /\
        ring_sub f (ring_mul f u b')
          (ring_add f b (ring_mul f (ring_of_num f 3) w)) = ring_0 f /\
        ring_sub f (ring_mul f (ring_pow f u 2) c')
          (ring_add f
            (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f w 2))
                        (ring_mul f (ring_of_num f 2) (ring_mul f b w)))
            c) = ring_0 f /\
        ring_sub f (ring_mul f (ring_pow f u 3) d')
          (ring_add f
            (ring_add f
              (ring_add f (ring_pow f w 3) (ring_mul f b (ring_pow f w 2)))
              (ring_mul f c w))
            d) = ring_0 f
        ==> CARD {z | z IN ring_carrier f /\
                      ring_add f
                       (ring_add f
                         (ring_add f (ring_pow f z 3)
                                     (ring_mul f b' (ring_pow f z 2)))
                         (ring_mul f c' z))
                       d' = ring_0 f} =
            CARD {z | z IN ring_carrier f /\
                      ring_add f
                       (ring_add f
                         (ring_add f (ring_pow f z 3)
                                     (ring_mul f b (ring_pow f z 2)))
                         (ring_mul f c z))
                       d = ring_0 f}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_pow f u 3 IN ring_carrier (f:A ring) /\
                ~(ring_pow f u 3 = ring_0 f) /\
                ring_inv f u IN ring_carrier f /\
                ring_mul f u (ring_inv f u) = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_INV; FIELD_MUL_RINV; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A. z IN ring_carrier f
        ==> (ring_add f
              (ring_add f
                (ring_add f
                  (ring_pow f (ring_add f (ring_mul f u z) w) 3)
                  (ring_mul f b
                    (ring_pow f (ring_add f (ring_mul f u z) w) 2)))
                (ring_mul f c (ring_add f (ring_mul f u z) w)))
              d = ring_0 f <=>
             ring_add f
              (ring_add f
                (ring_add f (ring_pow f z 3)
                            (ring_mul f b' (ring_pow f z 2)))
                (ring_mul f c' z))
              d' = ring_0 f)`
  (LABEL_TAC "eq") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `u:A`; `w:A`; `z:A`; `b:A`; `c:A`; `d:A`;
                   `b':A`; `c':A`; `d':A`] NMR_CUBIC_AFFINE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC NMR_FIELD_MUL_EQ_0 THEN ASM_REWRITE_TAC[] THEN
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN ring_carrier f
        ==> ?z. z IN ring_carrier f /\ ring_add f (ring_mul f u z) w = y`
  (LABEL_TAC "surj") THENL
   [REPEAT STRIP_TAC THEN
    EXISTS_TAC `ring_mul f (ring_inv f u) (ring_sub f y w):A` THEN
    CONJ_TAC THENL
     [RING_CARRIER_TAC;
      MATCH_MP_TAC NMR_UNIT_ID THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{z | z IN ring_carrier (f:A ring) /\
         ring_add f
          (ring_add f
            (ring_add f (ring_pow f z 3) (ring_mul f b (ring_pow f z 2)))
            (ring_mul f c z))
          d = ring_0 f} =
    IMAGE (\z. ring_add f (ring_mul f u z) w)
          {z | z IN ring_carrier f /\
               ring_add f
                (ring_add f
                  (ring_add f (ring_pow f z 3)
                              (ring_mul f b' (ring_pow f z 2)))
                  (ring_mul f c' z))
                d' = ring_0 f}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      USE_THEN "surj" (MP_TAC o SPEC `y:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:A`
        (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
      EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "eq" (MP_TAC o SPEC `z:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(X_CHOOSE_THEN `z:A`
        (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
      USE_THEN "eq" (MP_TAC o SPEC `z:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`f:A ring`; `u:A`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_mul f u x:A`; `ring_mul f u y:A`; `w:A`]
    RING_ADD_RCANCEL) THEN
  ASM_SIMP_TAC[RING_MUL]);;

let NF_ROOTS3_AFFINE = prove
 (`!k:A ring P u w b c d b' c' d'.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P u /\ ~nf_pmult k P 1 u /\ nf_pint k P w /\
        nf_pint k P b /\ nf_pint k P c /\ nf_pint k P d /\
        nf_pint k P b' /\ nf_pint k P c' /\ nf_pint k P d' /\
        nf_pmult k P 1
          (ring_sub k (ring_mul k u b')
                      (ring_add k b (ring_mul k (ring_of_num k 3) w))) /\
        nf_pmult k P 1
          (ring_sub k (ring_mul k (ring_pow k u 2) c')
             (ring_add k
               (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k w 2))
                           (ring_mul k (ring_of_num k 2) (ring_mul k b w)))
               c)) /\
        nf_pmult k P 1
          (ring_sub k (ring_mul k (ring_pow k u 3) d')
             (ring_add k
               (ring_add k
                 (ring_add k (ring_pow k w 3) (ring_mul k b (ring_pow k w 2)))
                 (ring_mul k c w))
               d))
        ==> nf_roots3 k P b' c' d' = nf_roots3 k P b c d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[nf_roots3] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN NTF_RES_ASM_TAC THEN
  MATCH_MP_TAC NMR_FIELD_ROOTS3_AFFINE THEN
  MAP_EVERY EXISTS_TAC [`nf_residue k P (u:A)`; `nf_residue k P (w:A)`] THEN
  ASM_SIMP_TAC[NF_RESIDUE]);;

(* ------------------------------------------------------------------------- *)
(* Cubics with nonzero discriminant over a field have 0, 1 or 3 roots:       *)
(* with roots z1 <> z2 and b = -(z1 + z2 + z3), c and d are the other        *)
(* symmetric functions, the cubic is (z - z1)(z - z2)(z - z3) and the        *)
(* discriminant the product of the squared differences.                      *)
(* ------------------------------------------------------------------------- *)

let NMR_CUBIC_C = prove
 (`!f:A ring c d z1 z2 z3.
        field f /\ c IN ring_carrier f /\ d IN ring_carrier f /\
        z1 IN ring_carrier f /\ z2 IN ring_carrier f /\
        z3 IN ring_carrier f /\ ~(z1 = z2) /\
        ring_add f
         (ring_add f
           (ring_add f (ring_pow f z1 3)
             (ring_mul f (ring_neg f (ring_add f (ring_add f z1 z2) z3))
                         (ring_pow f z1 2)))
           (ring_mul f c z1))
         d = ring_0 f /\
        ring_add f
         (ring_add f
           (ring_add f (ring_pow f z2 3)
             (ring_mul f (ring_neg f (ring_add f (ring_add f z1 z2) z3))
                         (ring_pow f z2 2)))
           (ring_mul f c z2))
         d = ring_0 f
        ==> c = ring_add f (ring_add f (ring_mul f z1 z2) (ring_mul f z1 z3))
                           (ring_mul f z2 z3)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul f (ring_sub f z1 z2)
      (ring_sub f c
        (ring_add f (ring_add f (ring_mul f z1 z2) (ring_mul f z1 z3))
                    (ring_mul f z2 z3))) = ring_0 (f:A ring)`
  MP_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_neg o concl))) THEN
    RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add f (ring_add f (ring_mul f z1 z2) (ring_mul f z1 z3))
               (ring_mul f z2 z3) IN ring_carrier (f:A ring)`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB;
               RING_SUB_EQ_0]);;

let NMR_CUBIC_D = prove
 (`!f:A ring d z1 z2 z3.
        d IN ring_carrier f /\ z1 IN ring_carrier f /\
        z2 IN ring_carrier f /\ z3 IN ring_carrier f /\
        ring_add f
         (ring_add f
           (ring_add f (ring_pow f z1 3)
             (ring_mul f (ring_neg f (ring_add f (ring_add f z1 z2) z3))
                         (ring_pow f z1 2)))
           (ring_mul f
             (ring_add f (ring_add f (ring_mul f z1 z2) (ring_mul f z1 z3))
                         (ring_mul f z2 z3)) z1))
         d = ring_0 f
        ==> d = ring_neg f (ring_mul f z1 (ring_mul f z2 z3))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NMR_CUBIC_FACTOR = prove
 (`!f:A ring z1 z2 z3 z.
        z1 IN ring_carrier f /\ z2 IN ring_carrier f /\
        z3 IN ring_carrier f /\ z IN ring_carrier f
        ==> ring_add f
             (ring_add f
               (ring_add f (ring_pow f z 3)
                 (ring_mul f (ring_neg f (ring_add f (ring_add f z1 z2) z3))
                             (ring_pow f z 2)))
               (ring_mul f
                 (ring_add f (ring_add f (ring_mul f z1 z2) (ring_mul f z1 z3))
                             (ring_mul f z2 z3)) z))
             (ring_neg f (ring_mul f z1 (ring_mul f z2 z3))) =
            ring_mul f (ring_sub f z z1)
              (ring_mul f (ring_sub f z z2) (ring_sub f z z3))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NMR_CUBIC_DISC = prove
 (`!f:A ring z1 z2 z3.
        z1 IN ring_carrier f /\ z2 IN ring_carrier f /\ z3 IN ring_carrier f
        ==> nf_cubic_disc f (ring_neg f (ring_add f (ring_add f z1 z2) z3))
              (ring_add f (ring_add f (ring_mul f z1 z2) (ring_mul f z1 z3))
                          (ring_mul f z2 z3))
              (ring_neg f (ring_mul f z1 (ring_mul f z2 z3))) =
            ring_pow f
              (ring_mul f (ring_sub f z1 z2)
                 (ring_mul f (ring_sub f z1 z3) (ring_sub f z2 z3))) 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_cubic_disc] THEN RING_TAC);;

let NMR_CUBIC_THREE = prove
 (`!f:A ring z1 z2 z3.
        field f /\ z1 IN ring_carrier f /\ z2 IN ring_carrier f /\
        z3 IN ring_carrier f /\
        ~(nf_cubic_disc f (ring_neg f (ring_add f (ring_add f z1 z2) z3))
            (ring_add f (ring_add f (ring_mul f z1 z2) (ring_mul f z1 z3))
                        (ring_mul f z2 z3))
            (ring_neg f (ring_mul f z1 (ring_mul f z2 z3))) = ring_0 f)
        ==> CARD {z | z IN ring_carrier f /\
                      ring_add f
                       (ring_add f
                         (ring_add f (ring_pow f z 3)
                           (ring_mul f
                             (ring_neg f (ring_add f (ring_add f z1 z2) z3))
                             (ring_pow f z 2)))
                         (ring_mul f
                           (ring_add f
                             (ring_add f (ring_mul f z1 z2)
                                         (ring_mul f z1 z3))
                             (ring_mul f z2 z3)) z))
                       (ring_neg f (ring_mul f z1 (ring_mul f z2 z3))) =
                      ring_0 f} = 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `ring_sub f z1 z2 IN ring_carrier (f:A ring) /\
    ring_sub f z1 z3 IN ring_carrier f /\
    ring_sub f z2 z3 IN ring_carrier f /\
    ring_mul f (ring_sub f z1 z3) (ring_sub f z2 z3) IN ring_carrier f /\
    ring_mul f (ring_sub f z1 z2)
      (ring_mul f (ring_sub f z1 z3) (ring_sub f z2 z3)) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  ASM_SIMP_TAC[NMR_CUBIC_DISC; INTEGRAL_DOMAIN_POW_EQ_0;
               INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB_EQ_0; ARITH_EQ;
               DE_MORGAN_THM] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(MESON[] `!s t:A->bool. s = t /\ CARD t = 3 ==> CARD s = 3`) THEN
  EXISTS_TAC `{z1:A, z2, z3}` THEN CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    X_GEN_TAC `z:A` THEN ASM_CASES_TAC `(z:A) IN ring_carrier f` THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `ring_sub f z z1 IN ring_carrier (f:A ring) /\
        ring_sub f z z2 IN ring_carrier f /\
        ring_sub f z z3 IN ring_carrier f /\
        ring_mul f (ring_sub f z z2) (ring_sub f z z3) IN ring_carrier f`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[NMR_CUBIC_FACTOR; INTEGRAL_DOMAIN_MUL_EQ_0;
                   RING_SUB_EQ_0];
      ASM_MESON_TAC[]];
    SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN CONV_TAC NUM_REDUCE_CONV]);;

let NMR_FIELD_ROOTS3_TWO = prove
 (`!f:A ring b c d z1 z2.
        field f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        d IN ring_carrier f /\ ~(nf_cubic_disc f b c d = ring_0 f) /\
        z1 IN ring_carrier f /\ z2 IN ring_carrier f /\ ~(z1 = z2) /\
        ring_add f
         (ring_add f
           (ring_add f (ring_pow f z1 3) (ring_mul f b (ring_pow f z1 2)))
           (ring_mul f c z1))
         d = ring_0 f /\
        ring_add f
         (ring_add f
           (ring_add f (ring_pow f z2 3) (ring_mul f b (ring_pow f z2 2)))
           (ring_mul f c z2))
         d = ring_0 f
        ==> CARD {z | z IN ring_carrier f /\
                      ring_add f
                       (ring_add f
                         (ring_add f (ring_pow f z 3)
                                     (ring_mul f b (ring_pow f z 2)))
                         (ring_mul f c z))
                       d = ring_0 f} = 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?z3:A. z3 IN ring_carrier f /\
           b = ring_neg f (ring_add f (ring_add f z1 z2) z3)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_sub f (ring_sub f (ring_neg f b) z1) z2:A` THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `b:A`)) THEN
  MP_TAC(ISPECL [`f:A ring`; `c:A`; `d:A`; `z1:A`; `z2:A`; `z3:A`]
    NMR_CUBIC_C) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST_ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `d:A`; `z1:A`; `z2:A`; `z3:A`] NMR_CUBIC_D) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST_ALL_TAC] THEN
  MATCH_MP_TAC NMR_CUBIC_THREE THEN ASM_REWRITE_TAC[]);;

let NMR_FIELD_ROOTS3_CASES = prove
 (`!f:A ring b c d.
        field f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        d IN ring_carrier f /\ ~(nf_cubic_disc f b c d = ring_0 f)
        ==> CARD {z | z IN ring_carrier f /\
                      ring_add f
                       (ring_add f
                         (ring_add f (ring_pow f z 3)
                                     (ring_mul f b (ring_pow f z 2)))
                         (ring_mul f c z))
                       d = ring_0 f} = 0 \/
            CARD {z | z IN ring_carrier f /\
                      ring_add f
                       (ring_add f
                         (ring_add f (ring_pow f z 3)
                                     (ring_mul f b (ring_pow f z 2)))
                         (ring_mul f c z))
                       d = ring_0 f} = 1 \/
            CARD {z | z IN ring_carrier f /\
                      ring_add f
                       (ring_add f
                         (ring_add f (ring_pow f z 3)
                                     (ring_mul f b (ring_pow f z 2)))
                         (ring_mul f c z))
                       d = ring_0 f} = 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `?z1 z2:A.
        z1 IN ring_carrier f /\ z2 IN ring_carrier f /\ ~(z1 = z2) /\
        ring_add f
         (ring_add f
           (ring_add f (ring_pow f z1 3) (ring_mul f b (ring_pow f z1 2)))
           (ring_mul f c z1))
         d = ring_0 f /\
        ring_add f
         (ring_add f
           (ring_add f (ring_pow f z2 3) (ring_mul f b (ring_pow f z2 2)))
           (ring_mul f c z2))
         d = ring_0 f` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `z1:A` (X_CHOOSE_THEN `z2:A`
      STRIP_ASSUME_TAC)) THEN
    DISJ2_TAC THEN DISJ2_TAC THEN MATCH_MP_TAC NMR_FIELD_ROOTS3_TWO THEN
    MAP_EVERY EXISTS_TAC [`z1:A`; `z2:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `{z | z IN ring_carrier f /\
         ring_add f
          (ring_add f
            (ring_add f (ring_pow f z 3) (ring_mul f b (ring_pow f z 2)))
            (ring_mul f c z))
          d = ring_0 f} = {}:A->bool`
  THENL [ASM_REWRITE_TAC[CARD_CLAUSES]; ALL_TAC] THEN
  DISJ2_TAC THEN DISJ1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z1:A` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(MESON[CARD_SING]
   `!s:A->bool a. s = {a} ==> CARD s = 1`) THEN
  EXISTS_TAC `z1:A` THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `z:A` THEN EQ_TAC THENL
   [STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`z:A`; `z1:A`] o
      REWRITE_RULE[NOT_EXISTS_THM]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let NF_ROOTS3_CASES = prove
 (`!k:A ring P b c d.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P b /\ nf_pint k P c /\ nf_pint k P d /\
        ~nf_pmult k P 1 (nf_cubic_disc k b c d)
        ==> nf_roots3 k P b c d = 0 \/ nf_roots3 k P b c d = 1 \/
            nf_roots3 k P b c d = 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[nf_roots3] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NMR_FIELD_ROOTS3_CASES THEN ASM_SIMP_TAC[NF_RESIDUE] THEN
  UNDISCH_TAC `~nf_pmult k P 1 (nf_cubic_disc k b c d:A)` THEN
  REWRITE_TAC[nf_cubic_disc] THEN DISCH_TAC THEN NTF_RES_ASM_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Quadratics at level 0: a root in O/P, and the square criterion when       *)
(* the residue characteristic is not 2 (z = 2w + B, w = (z - B) / 2).        *)
(* ------------------------------------------------------------------------- *)

let NF_ROOT2_RESIDUE = prove
 (`!k:A ring P B C.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pint k P B /\ nf_pint k P C
        ==> (nf_root2 k P 0 B C <=>
             ?z. z IN ring_carrier(nf_residue_field k P) /\
                 ring_sub (nf_residue_field k P)
                   (ring_add (nf_residue_field k P)
                     (ring_pow (nf_residue_field k P) z 2)
                     (ring_mul (nf_residue_field k P) (nf_residue k P B) z))
                   (nf_residue k P C) =
                 ring_0(nf_residue_field k P))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[nf_root2; NF_PMULT_0; MULT_CLAUSES; ADD_CLAUSES] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
    NTF_RES_ASM_TAC THEN EXISTS_TAC `nf_residue k P (w:A)` THEN
    ASM_SIMP_TAC[NF_RESIDUE];
    DISCH_THEN(X_CHOOSE_THEN `z:A->bool` STRIP_ASSUME_TAC) THEN
    NTF_LIFT_TAC `z:A->bool` `w:A` THEN
    EXISTS_TAC `w:A` THEN ASM_REWRITE_TAC[] THEN
    NTF_PM1_TAC THEN ASM_REWRITE_TAC[]]);;

let NMR_SQUARE_ID1 = prove
 (`!r:A ring w B C.
        w IN ring_carrier r /\ B IN ring_carrier r /\ C IN ring_carrier r
        ==> ring_sub r
              (ring_pow r (ring_add r (ring_mul r (ring_of_num r 2) w) B) 2)
              (ring_add r (ring_pow r B 2) (ring_mul r (ring_of_num r 4) C)) =
            ring_mul r (ring_of_num r 4)
              (ring_sub r (ring_add r (ring_pow r w 2) (ring_mul r B w)) C)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NMR_SQUARE_ID2 = prove
 (`!r:A ring z B C h.
        z IN ring_carrier r /\ B IN ring_carrier r /\ C IN ring_carrier r /\
        h IN ring_carrier r /\ ring_mul r (ring_of_num r 2) h = ring_1 r
        ==> ring_sub r
              (ring_add r (ring_pow r (ring_mul r (ring_sub r z B) h) 2)
                          (ring_mul r B (ring_mul r (ring_sub r z B) h)))
              C =
            ring_mul r (ring_pow r h 2)
              (ring_sub r (ring_pow r z 2)
                 (ring_add r (ring_pow r B 2)
                             (ring_mul r (ring_of_num r 4) C)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NF_ROOT2_SQUARE = prove
 (`!k:A ring P B C.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(ring_char(nf_residue_field k P) = 2) /\
        nf_pint k P B /\ nf_pint k P C
        ==> (nf_root2 k P 0 B C <=>
             ?z. nf_pint k P z /\
                 nf_pmult k P 1
                   (ring_sub k (ring_pow k z 2)
                      (ring_add k (ring_pow k B 2)
                                  (ring_mul k (ring_of_num k 4) C))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[nf_root2; NF_PMULT_0; MULT_CLAUSES; ADD_CLAUSES] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN NTB_CARRIER_TAC THEN
    EXISTS_TAC `ring_add k (ring_mul k (ring_of_num k 2) w) B:A` THEN
    CONJ_TAC THENL [NFR_PINT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A`; `B:A`; `C:A`] NMR_SQUARE_ID1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    NTC_PMULT_ASM_TAC;
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `nf_pint k P (ring_of_num k 2:A) /\ ~nf_pmult k P 1 (ring_of_num k 2:A)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [NFR_PINT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_num k 2:A`]
    NF_PINT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  NTB_CARRIER_TAC THEN
  EXISTS_TAC `ring_mul k (ring_sub k z B) (ring_inv k (ring_of_num k 2)):A`
  THEN CONJ_TAC THENL [NFR_PINT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `B:A`; `C:A`;
                 `ring_inv k (ring_of_num k 2):A`] NMR_SQUARE_ID2) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_OF_NUM; FIELD_MUL_RINV];
    DISCH_THEN SUBST1_TAC] THEN
  NTC_PMULT_ASM_TAC);;

(* ------------------------------------------------------------------------- *)
(* The splitting conditions do not depend on the model in a normal form      *)
(* of Tate's algorithm.                                                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Tactics. NMI_LEVEL_TAC proves nf_pmult and nf_pint goals from the level   *)
(* facts among the assumptions (numeral levels by NTB_LEVEL_TAC, symbolic    *)
(* ones by NTC_PMULT_ASM_TAC). NMI_CERT_TAC pre ls cert proves               *)
(* nf_pmult k P n tm by rewriting tm to cert: the identity tm = cert by      *)
(* RING_TAC after the rewrites pre, with the labelled equations ls as        *)
(* hypotheses, then NMI_LEVEL_TAC on cert.                                   *)
(* ------------------------------------------------------------------------- *)

let NMI_LEVEL_TAC : tactic =
  MATCH_ACCEPT_TAC NF_PMULT_ZERO ORELSE NTB_LEVEL_TAC ORELSE
  NTC_PMULT_ASM_TAC;;

let NMI_CERT_TAC pre ls cert : tactic =
  fun (asl,w as gl) ->
    (SUBGOAL_THEN (mk_eq(rand w,cert)) SUBST1_TAC THENL
      [REWRITE_TAC pre THEN NTB_ID_TAC ls; NMI_LEVEL_TAC]) gl;;

(* ------------------------------------------------------------------------- *)
(* Division by powers of the uniformizer pi = nf_uniformizer k P.            *)
(* NMI_DIV_ID_TAC ls proves an identity between expressions with divisions   *)
(* by powers of pi (an assumption pi IN ring_carrier k is needed): inv(pi)   *)
(* becomes a variable v and RING_TAC uses the labelled equations ls.         *)
(* NMI_DCERT_TAC ls cert e proves nf_pmult k P n tm when tm = cert / pi^e,   *)
(* via nf_pmult k P (n + e) cert (NF_PMULT_DIV_UNIFORMIZER).                 *)
(* ------------------------------------------------------------------------- *)

let NMI_UNIF = prove
 (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> nf_uniformizer k P IN ring_carrier k /\
            ~(nf_uniformizer k P = ring_0 k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NF_UNIFORMIZER_VALUATION) THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN MESON_TAC[]);;

let NMI_PINT_DIV = prove
 (`!k:A ring P m x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pmult k P m x
        ==> nf_pint k P (ring_div k x (ring_pow k (nf_uniformizer k P) m))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `m:num`; `0`; `x:A`]
    NF_PMULT_DIV_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[NF_PMULT_0; ADD_CLAUSES]);;

let NMI_PINT_DIV1 = prove
 (`!k:A ring P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pmult k P 1 x
        ==> nf_pint k P (ring_div k x (nf_uniformizer k P))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `x:A`] NMI_PINT_DIV) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NMI_UNIF) THEN
  ASM_SIMP_TAC[RING_POW_1]);;

let NMI_DIV_ID_TAC ls : tactic =
  let ctm = `nf_uniformizer (k:A ring) P IN ring_carrier k` in
  FIRST_ASSUM((fun cth ->
    REWRITE_TAC[ring_div; MATCH_MP RING_INV_POW cth] THEN
    MP_TAC(MATCH_MP RING_INV cth)) o check (fun th -> concl th = ctm)) THEN
  SPEC_TAC(`ring_inv k (nf_uniformizer (k:A ring) P)`,`v:A`) THEN
  GEN_TAC THEN DISCH_TAC THEN NTB_ID_TAC ls;;

let NMI_DCERT_TAC ls cert e : tactic =
  let tmpl = `ring_div (k:A ring) (c:A)
                (ring_pow k (nf_uniformizer k P) (e:num))` in
  fun (asl,w as gl) ->
    let et = mk_small_numeral e in
    let dv = vsubst [cert,`c:A`; et,`e:num`] tmpl in
    let n = rand(rator w) in
    (SUBGOAL_THEN (mk_eq(rand w,dv)) SUBST1_TAC THENL
      [NMI_DIV_ID_TAC ls;
       MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; et; n; cert]
         NF_PMULT_DIV_UNIFORMIZER) THEN
       ANTS_TAC THENL [NTA_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
       NMI_LEVEL_TAC]) gl;;

(* ------------------------------------------------------------------------- *)
(* I_n: the tangents T^2 + a1 T - a2 at the node, with T = u T' + s.         *)
(* ------------------------------------------------------------------------- *)

let NF_TATE_SPLIT_MULT_INVARIANT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
        nf_tate_nf2 k P (a1,a2,a3,a4,a6) /\ nf_tate_nf2 k P (b1,b2,b3,b4,b6)
        ==> (nf_root2 k P 0 b1 b2 <=> nf_root2 k P 0 a1 a2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_TATE_NF2_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  NTB_SETUP_TAC [nf_tate_nf2] THEN
  MATCH_MP_TAC NF_ROOT2_AFFINE THEN
  MAP_EVERY EXISTS_TAC [`u:A`; `s:A`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [NMI_LEVEL_TAC;
    NMI_CERT_TAC [] ["c1"] `ring_0 k:A`;
    NMI_CERT_TAC [] ["c2"] `ring_mul k (ring_of_num k 3) r:A`]);;

(* ------------------------------------------------------------------------- *)
(* IV: Y^2 + a3,1 Y - a6,2 with Y = u^3 Y' + t + r h. The differences from   *)
(* the transformed quadratic are r (a1 - 2h) in the linear and               *)
(* r (a4 + h a3) + r^2 (a2 + h^2) + r^3 - r t (a1 - 2h) in the constant      *)
(* coefficient.                                                              *)
(* ------------------------------------------------------------------------- *)

let NMI_IV_H = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_nf5 k P (a1,a2,a3,a4,a6)
        ==> ?h. nf_pint k P h /\
                nf_pmult k P 1
                  (ring_sub k a1 (ring_mul k (ring_of_num k 2) h)) /\
                nf_pmult k P 2 (ring_add k a4 (ring_mul k h a3)) /\
                nf_pmult k P 1 (ring_add k a2 (ring_pow k h 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `nf_tate_nf5 k P (a1:A,a2,a3,a4,a6)` THEN
  REWRITE_TAC[nf_tate_nf5; nf_tate_nf4; nf_tate_nf3; nf_tate_nf2] THEN
  STRIP_TAC THEN NFR_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_neg k a1:A`; `a2:A`]
    NF_QUAD_ROOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [NFR_PINT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add k (ring_pow k (ring_neg k a1) 2)
                 (ring_mul k (ring_of_num k 4) a2) =
      ec_b2(k,a1,a2,a3,a4,a6):A`
    SUBST1_TAC THENL
     [REWRITE_TAC[ec_b2] THEN NTB_RING_TAC; ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `h:A` STRIP_ASSUME_TAC)] THEN
  NFR_CARRIER_TAC THEN EXISTS_TAC `h:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `nf_pmult k P 1 (ring_sub k a1 (ring_mul k (ring_of_num k 2) h)) /\
    nf_pmult k P 1 (ring_add k a2 (ring_pow k h 2):A)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [NMI_CERT_TAC [] []
       `ring_neg k (ring_add k (ring_mul k (ring_of_num k 2) h)
                               (ring_neg k a1)):A`;
      NMI_CERT_TAC [] []
       `ring_add k
         (ring_neg k
           (ring_sub k
             (ring_add k (ring_pow k h 2) (ring_mul k (ring_neg k a1) h))
             a2))
         (ring_mul k h
           (ring_add k (ring_mul k (ring_of_num k 2) h)
                       (ring_neg k a1))):A`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(GEN `x:A`
     (ISPECL [`k:A ring`; `P:A->bool`; `x:A`; `2`; `3`; `2`]
       NTA_PMULT_POW_REV)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [RING_CARRIER_TAC; ALL_TAC] THEN
  NMI_CERT_TAC [ec_b2; ec_b8] []
   `ring_sub k
     (ring_add k
       (ring_sub k (ring_mul k a6 (ec_b2(k,a1,a2,a3,a4,a6)))
         (ring_mul k (ring_mul k a3 a4)
           (ring_sub k a1 (ring_mul k (ring_of_num k 2) h))))
       (ring_mul k (ring_pow k a3 2) (ring_add k a2 (ring_pow k h 2))))
     (ec_b8(k,a1,a2,a3,a4,a6)):A`);;

let NF_TATE_SPLIT_IV_INVARIANT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
        nf_tate_nf5 k P (a1,a2,a3,a4,a6) /\ nf_tate_nf5 k P (b1,b2,b3,b4,b6)
        ==> (nf_root2 k P 1 b3 b6 <=> nf_root2 k P 1 a3 a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`] NMI_IV_H) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `nf_tate_nf2 k P (a1:A,a2,a3,a4,a6) /\ nf_tate_nf2 k P (b1,b2,b3,b4,b6)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`nf_tate_nf5 k P (a1:A,a2,a3,a4,a6)`;
      `nf_tate_nf5 k P (b1:A,b2,b3,b4,b6)`] THEN
    SIMP_TAC[nf_tate_nf5; nf_tate_nf4; nf_tate_nf3];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_TATE_NF2_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  NTB_SETUP_TAC [nf_tate_nf5; nf_tate_nf4; nf_tate_nf3; nf_tate_nf2] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`; `3`] NTP_UNIT_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NF_ROOT2_AFFINE THEN
  MAP_EVERY EXISTS_TAC
   [`ring_pow k u 3:A`; `ring_add k t (ring_mul k r h):A`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [NMI_LEVEL_TAC;
    NMI_CERT_TAC [] ["c3"]
     `ring_mul k r (ring_sub k a1 (ring_mul k (ring_of_num k 2) h)):A`;
    NMI_CERT_TAC [] ["c6"]
     `ring_sub k
       (ring_add k
         (ring_add k (ring_mul k r (ring_add k a4 (ring_mul k h a3)))
           (ring_mul k (ring_pow k r 2) (ring_add k a2 (ring_pow k h 2))))
         (ring_pow k r 3))
       (ring_mul k r
         (ring_mul k t
           (ring_sub k a1 (ring_mul k (ring_of_num k 2) h)))):A`]);;

(* ------------------------------------------------------------------------- *)
(* I0*: with pi = nf_uniformizer k P, u^6 P_B(T) = P_A(u^2 T + r / pi)       *)
(* mod P for the cubics of nf_tate_roots3; the discriminant of the divided   *)
(* cubic is nf_cubic_disc k a2 a4 a6 / pi^6.                                 *)
(* ------------------------------------------------------------------------- *)

let NF_TATE_ROOTS_I0S_INVARIANT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
        nf_tate_sf6 k P (a1,a2,a3,a4,a6) /\ nf_tate_sf6 k P (b1,b2,b3,b4,b6)
        ==> nf_tate_roots3 k P (b1,b2,b3,b4,b6) =
            nf_tate_roots3 k P (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_TATE_SF6_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  NTB_SETUP_TAC [nf_tate_sf6] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`; `2`] NTP_UNIT_POW) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NMI_UNIF) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[nf_tate_roots3] THEN
  MATCH_MP_TAC NF_ROOTS3_AFFINE THEN
  MAP_EVERY EXISTS_TAC
   [`ring_pow k u 2:A`; `ring_div k r (nf_uniformizer k P):A`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(MATCH_MP_TAC NMI_PINT_DIV1 THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY(MATCH_MP_TAC NMI_PINT_DIV THEN ASM_REWRITE_TAC[] THEN NO_TAC) THENL
   [NMI_DCERT_TAC ["c2"]
     `ring_sub k (ring_neg k (ring_mul k s a1)) (ring_pow k s 2):A` 1;
    NMI_DCERT_TAC ["c4"]
     `ring_sub k
       (ring_sub k (ring_neg k (ring_mul k s a3))
                   (ring_mul k (ring_add k t (ring_mul k r s)) a1))
       (ring_mul k (ring_of_num k 2) (ring_mul k s t)):A` 2;
    NMI_DCERT_TAC ["c6"]
     `ring_sub k
       (ring_sub k (ring_neg k (ring_mul k t a3)) (ring_pow k t 2))
       (ring_mul k r (ring_mul k t a1)):A` 3]);;

let NF_TATE_ROOTS_I0S_CASES = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_tate_sf6 k P (a1,a2,a3,a4,a6) /\
        ~nf_pmult k P 7 (nf_tate_pdisc k (a1,a2,a3,a4,a6))
        ==> nf_tate_roots3 k P (a1,a2,a3,a4,a6) = 0 \/
            nf_tate_roots3 k P (a1,a2,a3,a4,a6) = 1 \/
            nf_tate_roots3 k P (a1,a2,a3,a4,a6) = 3`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[nf_tate_sf6; nf_tate_pdisc; nf_tate_roots3] THEN
  STRIP_TAC THEN NFR_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NMI_UNIF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NF_ROOTS3_CASES THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NMI_PINT_DIV1 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NMI_PINT_DIV THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NMI_PINT_DIV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_cubic_disc k (ring_div k a2 (nf_uniformizer k P))
                    (ring_div k a4 (ring_pow k (nf_uniformizer k P) 2))
                    (ring_div k a6 (ring_pow k (nf_uniformizer k P) 3)) =
    ring_div k (nf_cubic_disc k a2 a4 a6)
               (ring_pow k (nf_uniformizer k P) 6):A`
  SUBST1_TAC THENL
   [REWRITE_TAC[nf_cubic_disc] THEN NMI_DIV_ID_TAC []; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `6`; `1`;
                 `nf_cubic_disc k a2 a4 a6:A`] NF_PMULT_DIV_UNIFORMIZER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[nf_cubic_disc] THEN
    RING_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* I*_n: for odd n = 2j + 1, Y = u^3 Y' + t (level j + 2); for even n = 2j,  *)
(* X = u^2 X' + r with the factor u^6 (level j + 1), by the shapes of        *)
(* NF_TATE_ISTAR_SHAPE.                                                      *)
(* ------------------------------------------------------------------------- *)

let NF_TATE_SPLIT_ISTAR_INVARIANT = prove
 (`!k:A ring P n a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ 1 <= n /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
        nf_tate_istar k P n (a1,a2,a3,a4,a6) /\
        nf_tate_istar k P n (b1,b2,b3,b4,b6)
        ==> (nf_tate_istar_split k P n (b1,b2,b3,b4,b6) <=>
             nf_tate_istar_split k P n (a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `n:num`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`;
                 `b3:A`; `b4:A`; `b6:A`] NF_TATE_ISTAR_SHAPE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC)
   (SPEC `n:num` TNC_EVEN_ODD_CASES) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NTC_DIV2_CONV)) THEN
  NTB_SETUP_TAC [NTC_ISTAR_EVEN; NTC_ISTAR_ODD] THEN
  REWRITE_TAC[nf_tate_istar_split; ODD_ADD; ODD_MULT; ARITH_ODD] THEN
  CONV_TAC(DEPTH_CONV NTC_DIV2_CONV) THENL
   [SUBGOAL_THEN `1 <= j` ASSUME_TAC THENL
     [UNDISCH_TAC `1 <= 2 * j` THEN ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`; `2`] NTP_UNIT_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`; `6`] NTP_UNIT_POW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NF_ROOT2_GEN_AFFINE THEN
    MAP_EVERY EXISTS_TAC [`ring_pow k u 2:A`; `ring_pow k u 6:A`; `r:A`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [NMI_CERT_TAC [] ["c2"]
       `ring_mul k (ring_pow k u 4)
         (ring_sub k (ring_sub k (ring_mul k (ring_of_num k 3) r)
                                 (ring_mul k s a1))
                     (ring_pow k s 2)):A`;
      NMI_CERT_TAC [] ["c4"]
       `ring_mul k (ring_pow k u 2)
         (ring_sub k
           (ring_sub k
             (ring_sub k (ring_mul k (ring_of_num k 3) (ring_pow k r 2))
                         (ring_mul k s a3))
             (ring_mul k (ring_add k t (ring_mul k r s)) a1))
           (ring_mul k (ring_of_num k 2) (ring_mul k s t))):A`;
      NMI_CERT_TAC [] ["c6"]
       `ring_sub k
         (ring_sub k (ring_sub k (ring_pow k r 3) (ring_mul k t a3))
                     (ring_pow k t 2))
         (ring_mul k r (ring_mul k t a1)):A`];
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`; `3`] NTP_UNIT_POW) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC NF_ROOT2_AFFINE THEN
    MAP_EVERY EXISTS_TAC [`ring_pow k u 3:A`; `t:A`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [NMI_CERT_TAC [] ["c3"] `ring_mul k r a1:A`;
      NMI_CERT_TAC [] ["c6"]
       `ring_sub k
         (ring_add k
           (ring_add k (ring_mul k r a4) (ring_mul k (ring_pow k r 2) a2))
           (ring_pow k r 3))
         (ring_mul k r (ring_mul k t a1)):A`]]);;

(* ------------------------------------------------------------------------- *)
(* IV*: Y^2 + a3,2 Y - a6,4 with Y = u^3 Y' + t (NTB_SF8_SHAPE).             *)
(* ------------------------------------------------------------------------- *)

let NF_TATE_SPLIT_IVS_INVARIANT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
        nf_tate_sf8 k P (a1,a2,a3,a4,a6) /\ nf_tate_sf8 k P (b1,b2,b3,b4,b6)
        ==> (nf_root2 k P 2 b3 b6 <=> nf_root2 k P 2 a3 a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NTB_SF8_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  NTB_SETUP_TAC [nf_tate_sf8] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`; `3`] NTP_UNIT_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NF_ROOT2_AFFINE THEN
  MAP_EVERY EXISTS_TAC [`ring_pow k u 3:A`; `t:A`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [NMI_CERT_TAC [] ["c3"] `ring_mul k r a1:A`;
    NMI_CERT_TAC [] ["c6"]
     `ring_sub k
       (ring_add k
         (ring_add k (ring_mul k r a4) (ring_mul k (ring_pow k r 2) a2))
         (ring_pow k r 3))
       (ring_mul k r (ring_mul k t a1)):A`]);;

(* ------------------------------------------------------------------------- *)
(* Odd residue characteristic: Y^2 + a1 Y - a2 has a root mod P iff b2 is a  *)
(* square mod P, iff b2^3 is, and c6 = -b2^3 mod P in nf2.                   *)
(* ------------------------------------------------------------------------- *)

let NMI_C6_CORE = prove
 (`!k:A ring P b2 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P b2 /\ nf_pmult k P 1 b4 /\ nf_pmult k P 1 b6
        ==> ((?z. nf_pint k P z /\
                  nf_pmult k P 1 (ring_sub k (ring_pow k z 2) b2)) <=>
             (?y. nf_pint k P y /\
                  nf_pmult k P 1
                   (ring_add k (ring_pow k y 2)
                     (ring_sub k
                       (ring_sub k
                         (ring_mul k (ring_of_num k 36) (ring_mul k b2 b4))
                         (ring_pow k b2 3))
                       (ring_mul k (ring_of_num k 216) b6)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NTB_CARRIER_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    NTB_CARRIER_TAC THEN EXISTS_TAC `ring_pow k z 3:A` THEN
    CONJ_TAC THENL [NMI_LEVEL_TAC; ALL_TAC] THEN
    NMI_CERT_TAC [] []
     `ring_sub k
       (ring_add k
         (ring_mul k (ring_sub k (ring_pow k z 2) b2)
           (ring_add k
             (ring_add k (ring_pow k z 4) (ring_mul k (ring_pow k z 2) b2))
             (ring_pow k b2 2)))
         (ring_mul k (ring_of_num k 36) (ring_mul k b2 b4)))
       (ring_mul k (ring_of_num k 216) b6):A`;
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    NTB_CARRIER_TAC THEN ASM_CASES_TAC `nf_pmult k P 1 (b2:A)` THENL
     [EXISTS_TAC `ring_0 k:A` THEN CONJ_TAC THENL
       [NMI_LEVEL_TAC; NMI_CERT_TAC [] [] `ring_neg k b2:A`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `b2:A`] NF_PINT_UNIT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `?i:A. nf_pint k P i /\ ring_mul k b2 i = ring_1 k`
    (X_CHOOSE_THEN `i:A` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "i")))
    THENL
     [EXISTS_TAC `ring_inv k b2:A` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FIELD_MUL_RINV THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    NTB_CARRIER_TAC THEN EXISTS_TAC `ring_mul k y i:A` THEN
    CONJ_TAC THENL [NMI_LEVEL_TAC; ALL_TAC] THEN
    NMI_CERT_TAC [] ["i"]
     `ring_sub k
       (ring_mul k (ring_pow k i 2)
         (ring_add k (ring_pow k y 2)
           (ring_sub k
             (ring_sub k (ring_mul k (ring_of_num k 36) (ring_mul k b2 b4))
                         (ring_pow k b2 3))
             (ring_mul k (ring_of_num k 216) b6))))
       (ring_mul k (ring_pow k i 2)
         (ring_sub k (ring_mul k (ring_of_num k 36) (ring_mul k b2 b4))
                     (ring_mul k (ring_of_num k 216) b6))):A`]);;

let NF_TATE_SPLIT_C6 = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(ring_char(nf_residue_field k P) = 2) /\
        nf_tate_nf2 k P (a1,a2,a3,a4,a6)
        ==> (nf_root2 k P 0 a1 a2 <=>
             ?y. nf_pint k P y /\
                 nf_pmult k P 1
                   (ring_add k (ring_pow k y 2) (ec_c6(k,a1,a2,a3,a4,a6))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`] NTA_NF2_B) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `nf_tate_nf2 k P (a1:A,a2,a3,a4,a6)` THEN
  REWRITE_TAC[nf_tate_nf2] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`]
    NF_ROOT2_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ec_b2(k,a1,a2,a3,a4,a6):A`;
                 `ec_b4(k,a1,a2,a3,a4,a6):A`; `ec_b6(k,a1,a2,a3,a4,a6):A`]
    NMI_C6_CORE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_c6; ec_b2] THEN
  DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Tamagawa numbers of models in the stopping normal forms, and of           *)
(* curves at P.                                                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Assembly: the type and the Tamagawa number of a model in a stopping       *)
(* normal form (NMS_TAMAGAWA_FORMULA), uniqueness under nf_pcov, every       *)
(* P-minimal model translates into such a normal form (with the node at      *)
(* (0,0) for I_n), and the Tamagawa number of a curve at P.                  *)
(* ------------------------------------------------------------------------- *)

let NF_TATE_MODEL_TAMAGAWA_KODAIRA = prove
 (`!k:A ring P a1 a2 a3 a4 a6 c.
        nf_tate_model_tamagawa k P (a1,a2,a3,a4,a6) c
        ==> ?K. nf_tate_model_kodaira k P (a1,a2,a3,a4,a6) K`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[nf_tate_model_tamagawa; nf_tate_model_kodaira] THEN
  STRIP_TAC THENL
   [EXISTS_TAC `Kodaira_I 0`; EXISTS_TAC `Kodaira_I n`;
    EXISTS_TAC `Kodaira_II`; EXISTS_TAC `Kodaira_III`;
    EXISTS_TAC `Kodaira_IV`; EXISTS_TAC `Kodaira_Istar 0`;
    EXISTS_TAC `Kodaira_Istar n`; EXISTS_TAC `Kodaira_IVstar`;
    EXISTS_TAC `Kodaira_IIIstar`; EXISTS_TAC `Kodaira_IIstar`] THEN
  ASM_REWRITE_TAC[KODAIRA_DISTINCT; GSYM KODAIRA_DISTINCT; KODAIRA_INJ;
                  UNWIND_THM1]);;

let NMS_TYPE_UNIQUE = prove
 (`!k:A ring P a1 a2 a3 a4 a6 K L.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_tate_model_kodaira k P (a1,a2,a3,a4,a6) K /\
        nf_tate_model_kodaira k P (a1,a2,a3,a4,a6) L
        ==> K = L`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `K:kodaira`] NTS_MODEL_PINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN NFR_CARRIER_TAC THEN
  MATCH_MP_TAC NF_TATE_MODEL_KODAIRA_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `ring_1 k:A`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
  ASM_SIMP_TAC[NTS_PCOV_ID; EC_COV_ID; NUMBER_FIELD_IMP_FIELD]);;

let NMS_TAMAGAWA_FORMULA = prove
 (`!k:A ring P a1 a2 a3 a4 a6 c K.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_tate_model_tamagawa k P (a1,a2,a3,a4,a6) c /\
        nf_tate_model_kodaira k P (a1,a2,a3,a4,a6) K
        ==> (K = Kodaira_I 0 ==> c = 1) /\
            (!n. ~(n = 0) /\ K = Kodaira_I n
                 ==> nf_tate_nf2 k P (a1,a2,a3,a4,a6) /\
                     c = (if nf_root2 k P 0 a1 a2 then n
                          else if EVEN n then 2 else 1)) /\
            (K = Kodaira_II ==> c = 1) /\
            (K = Kodaira_III ==> c = 2) /\
            (K = Kodaira_IV
             ==> nf_tate_nf5 k P (a1,a2,a3,a4,a6) /\
                 c = (if nf_root2 k P 1 a3 a6 then 3 else 1)) /\
            (K = Kodaira_Istar 0
             ==> nf_tate_sf6 k P (a1,a2,a3,a4,a6) /\
                 ~nf_pmult k P 7 (nf_tate_pdisc k (a1,a2,a3,a4,a6)) /\
                 c = 1 + nf_tate_roots3 k P (a1,a2,a3,a4,a6)) /\
            (!n. 1 <= n /\ K = Kodaira_Istar n
                 ==> nf_tate_istar k P n (a1,a2,a3,a4,a6) /\
                     c = (if nf_tate_istar_split k P n (a1,a2,a3,a4,a6)
                          then 4 else 2)) /\
            (K = Kodaira_IVstar
             ==> nf_tate_sf8 k P (a1,a2,a3,a4,a6) /\
                 c = (if nf_root2 k P 2 a3 a6 then 3 else 1)) /\
            (K = Kodaira_IIIstar ==> c = 2) /\
            (K = Kodaira_IIstar ==> c = 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!L. nf_tate_model_kodaira k P (a1:A,a2,a3,a4,a6) L ==> K = L`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NMS_TYPE_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `nf_tate_model_tamagawa k P (a1:A,a2,a3,a4,a6) c` THEN
  REWRITE_TAC[nf_tate_model_tamagawa] THEN STRIP_TAC THENL
   [(SUBGOAL_THEN `K = Kodaira_I 0` SUBST_ALL_TAC THENL
      [FIRST_X_ASSUM MATCH_MP_TAC THEN
       REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                   GSYM KODAIRA_DISTINCT; KODAIRA_INJ] THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     TAM_FIN_TAC);
    (SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
      [DISCH_THEN SUBST_ALL_TAC THEN
       UNDISCH_TAC `~nf_pmult k P (0 + 1) (ec_disc(k,a1,a2,a3,a4,a6):A)` THEN
       UNDISCH_TAC `nf_multiplicative_reduction k P (a1:A,a2,a3,a4,a6)` THEN
       SIMP_TAC[nf_multiplicative_reduction; ADD_CLAUSES];
       ALL_TAC] THEN
     SUBGOAL_THEN `K = Kodaira_I n` SUBST_ALL_TAC THENL
      [FIRST_X_ASSUM MATCH_MP_TAC THEN
       REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                   GSYM KODAIRA_DISTINCT; KODAIRA_INJ; UNWIND_THM1] THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     TAM_FIN_TAC);
    (SUBGOAL_THEN `K = Kodaira_II` SUBST_ALL_TAC THENL
      [FIRST_X_ASSUM MATCH_MP_TAC THEN
       REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                   GSYM KODAIRA_DISTINCT; KODAIRA_INJ] THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     TAM_FIN_TAC);
    (SUBGOAL_THEN `K = Kodaira_III` SUBST_ALL_TAC THENL
      [FIRST_X_ASSUM MATCH_MP_TAC THEN
       REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                   GSYM KODAIRA_DISTINCT; KODAIRA_INJ] THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     TAM_FIN_TAC);
    (SUBGOAL_THEN `K = Kodaira_IV` SUBST_ALL_TAC THENL
      [FIRST_X_ASSUM MATCH_MP_TAC THEN
       REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                   GSYM KODAIRA_DISTINCT; KODAIRA_INJ] THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     TAM_FIN_TAC);
    (SUBGOAL_THEN `K = Kodaira_Istar 0` SUBST_ALL_TAC THENL
      [FIRST_X_ASSUM MATCH_MP_TAC THEN
       REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                   GSYM KODAIRA_DISTINCT; KODAIRA_INJ] THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     TAM_FIN_TAC);
    (SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
      [UNDISCH_TAC `1 <= n` THEN ARITH_TAC; ALL_TAC] THEN
     SUBGOAL_THEN `K = Kodaira_Istar n` SUBST_ALL_TAC THENL
      [FIRST_X_ASSUM MATCH_MP_TAC THEN
       REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                   GSYM KODAIRA_DISTINCT; KODAIRA_INJ; UNWIND_THM1] THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     TAM_FIN_TAC);
    (SUBGOAL_THEN `K = Kodaira_IVstar` SUBST_ALL_TAC THENL
      [FIRST_X_ASSUM MATCH_MP_TAC THEN
       REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                   GSYM KODAIRA_DISTINCT; KODAIRA_INJ] THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     TAM_FIN_TAC);
    (SUBGOAL_THEN `K = Kodaira_IIIstar` SUBST_ALL_TAC THENL
      [FIRST_X_ASSUM MATCH_MP_TAC THEN
       REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                   GSYM KODAIRA_DISTINCT; KODAIRA_INJ] THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     TAM_FIN_TAC);
    (SUBGOAL_THEN `K = Kodaira_IIstar` SUBST_ALL_TAC THENL
      [FIRST_X_ASSUM MATCH_MP_TAC THEN
       REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                   GSYM KODAIRA_DISTINCT; KODAIRA_INJ] THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     TAM_FIN_TAC)]);;

let NMS_PCOV_MODEL = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_ec_model] THEN
  MAP_EVERY EXISTS_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`; `r:A`; `s:A`; `t:A`]
    NTS_PCOV_CARRIER) THEN
  ASM_SIMP_TAC[]);;

let NF_TATE_MODEL_TAMAGAWA_UNIQUE = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6 c d.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pcov k P (u,r,s,t) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_tate_model_tamagawa k P (a1,a2,a3,a4,a6) c /\
        nf_tate_model_tamagawa k P (b1,b2,b3,b4,b6) d
        ==> c = d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `c:num`] NF_TATE_MODEL_TAMAGAWA_KODAIRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `K:kodaira`) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`; `d:num`] NF_TATE_MODEL_TAMAGAWA_KODAIRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `L:kodaira`) THEN
  MP_TAC(SPECL (NTS_COV_VARS @ [`K:kodaira`; `L:kodaira`])
         NF_TATE_MODEL_KODAIRA_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `K:kodaira`] NTS_MODEL_PINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN NFR_CARRIER_TAC THEN
  SUBGOAL_THEN `~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL NTS_COV_VARS NMS_PCOV_MODEL) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                  `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
           NF_EC_MODEL_DISC) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `c:num`; `K:kodaira`] NMS_TAMAGAWA_FORMULA) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`; `d:num`; `K:kodaira`] NMS_TAMAGAWA_FORMULA) THEN
  ASM_REWRITE_TAC[] THEN
  STRUCT_CASES_TAC(SPEC `K:kodaira` (cases "kodaira")) THEN
  REWRITE_TAC[KODAIRA_DISTINCT; GSYM KODAIRA_DISTINCT; KODAIRA_INJ] THEN
  (fun g -> if mem `a:num` (frees(snd g)) then ASM_CASES_TAC `a = 0` g
            else ALL_TAC g) THEN
  ASM_REWRITE_TAC[IMP_CONJ_ALT; FORALL_UNWIND_THM1;
                  ARITH_RULE `!n:num. 1 <= n <=> ~(n = 0)`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_FIRST (fun th ->
    MP_TAC th THEN
    ASM_REWRITE_TAC[ARITH_RULE `!n:num. 1 <= n <=> ~(n = 0)`] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN NO_TAC)
   [SPECL NTS_COV_VARS NF_TATE_SPLIT_MULT_INVARIANT;
    SPECL NTS_COV_VARS NF_TATE_SPLIT_IV_INVARIANT;
    SPECL NTS_COV_VARS NF_TATE_ROOTS_I0S_INVARIANT;
    SPECL NTS_COV_VARS NF_TATE_SPLIT_IVS_INVARIANT;
    SPECL (`k:A ring` :: `P:A->bool` :: `a:num` :: tl(tl NTS_COV_VARS))
          NF_TATE_SPLIT_ISTAR_INVARIANT]);;

let NMS_KODAIRA_TAMAGAWA = prove
 (`!k:A ring P a1 a2 a3 a4 a6 K.
        nf_tate_model_kodaira k P (a1,a2,a3,a4,a6) K /\
        ~nf_multiplicative_reduction k P (a1,a2,a3,a4,a6)
        ==> ?c. nf_tate_model_tamagawa k P (a1,a2,a3,a4,a6) c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_tate_model_kodaira] THEN
  STRIP_TAC THENL
   [EXISTS_TAC `1`; ASM_MESON_TAC[]; EXISTS_TAC `1`; EXISTS_TAC `2`;
    EXISTS_TAC `if nf_root2 (k:A ring) P 1 a3 a6 then 3 else 1`;
    EXISTS_TAC `1 + nf_tate_roots3 (k:A ring) P (a1,a2,a3,a4,a6)`;
    EXISTS_TAC `if nf_tate_istar_split (k:A ring) P n (a1,a2,a3,a4,a6)
                then 4 else 2` THEN
    REWRITE_TAC[nf_tate_model_tamagawa] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
    DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `if nf_root2 (k:A ring) P 2 a3 a6 then 3 else 1`;
    EXISTS_TAC `2`; EXISTS_TAC `1`] THEN
  REWRITE_TAC[nf_tate_model_tamagawa] THEN ASM_REWRITE_TAC[]);;

let NF_TATE_MODEL_TAMAGAWA_EXISTS = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pminimal k P (a1,a2,a3,a4,a6) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ?r s t b1 b2 b3 b4 b6 c.
                nf_pcov k P (ring_1 k,r,s,t) /\
                ec_cov(k,a1,a2,a3,a4,a6) (ring_1 k,r,s,t) =
                (k,b1,b2,b3,b4,b6) /\
                nf_tate_model_tamagawa k P (b1,b2,b3,b4,b6) c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NF_TATE_MODEL_KODAIRA_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`;
                       `b3:A`; `b4:A`; `b6:A`; `K:kodaira`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `nf_multiplicative_reduction k P (b1:A,b2,b3,b4,b6)` THENL
   [ALL_TAC;
    MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                  `b6:A`; `K:kodaira`] NMS_KODAIRA_TAMAGAWA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:num`) THEN
    MAP_EVERY EXISTS_TAC [`r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`; `b3:A`;
                          `b4:A`; `b6:A`; `c:num`] THEN
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`; `b3:A`;
                `b4:A`; `b6:A`] NTS_TR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[nf_multiplicative_reduction] o
    check (fun th -> concl th =
      `nf_multiplicative_reduction k P (b1:A,b2,b3,b4,b6)`)) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`] NF_SINGULAR_POINT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`r':A`; `t':A`; `c1:A`; `c2:A`;
                       `c3:A`; `c4:A`; `c6:A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `nf_pcov k P (ring_1 k,r',ring_0 k,t':A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFR_RESIDUE_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[NTS_PCOV_TRANS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`; `b3:A`;
                `b4:A`; `b6:A`; `r':A`; `ring_0 k:A`; `t':A`; `c1:A`;
                `c2:A`; `c3:A`; `c4:A`; `c6:A`] NTS_TR_TRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r'':A` (X_CHOOSE_THEN `s'':A`
   (X_CHOOSE_THEN `t'':A` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`; `r':A`; `ring_0 k:A`; `t':A`; `c1:A`; `c2:A`;
                `c3:A`; `c4:A`; `c6:A`] NTS_TR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `nf_multiplicative_reduction k P (c1:A,c2,c3,c4,c6)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `nf_tate_nf2 k P (c1:A,c2,c3,c4,c6)` THEN
    UNDISCH_TAC `nf_pmult k P 1 (ec_disc(k,b1,b2,b3,b4,b6):A)` THEN
    UNDISCH_TAC `~nf_pmult k P 1 (ec_c4(k,b1,b2,b3,b4,b6):A)` THEN
    ASM_REWRITE_TAC[nf_multiplicative_reduction; nf_tate_nf2] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `c1:A`; `c2:A`; `c3:A`; `c4:A`;
                `c6:A`] NTS_PMINIMAL_DISC_EXACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`r'':A`; `s'':A`; `t'':A`; `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`;
    `if nf_root2 (k:A ring) P 0 c1 c2 then m
     else if EVEN m then 2 else 1`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[nf_tate_model_tamagawa] THEN
  DISJ2_TAC THEN DISJ1_TAC THEN EXISTS_TAC `m:num` THEN
  ASM_REWRITE_TAC[]);;

let NMS_CURVE_EXISTS = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ?c b. nf_ec_model k (a1,a2,a3,a4,a6) b /\ nf_pminimal k P b /\
                  nf_tate_model_tamagawa k P b c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NF_PMINIMAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:A` (X_CHOOSE_THEN `b2:A`
   (X_CHOOSE_THEN `b3:A` (X_CHOOSE_THEN `b4:A`
   (X_CHOOSE_THEN `b6:A` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_DISC) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`] NF_TATE_MODEL_TAMAGAWA_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:A` (X_CHOOSE_THEN `s:A`
   (X_CHOOSE_THEN `t:A` (X_CHOOSE_THEN `c1:A`
   (X_CHOOSE_THEN `c2:A` (X_CHOOSE_THEN `c3:A`
   (X_CHOOSE_THEN `c4:A` (X_CHOOSE_THEN `c6:A`
   (X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC))))))))) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`; `r:A`; `s:A`; `t:A`; `c1:A`; `c2:A`; `c3:A`;
                `c4:A`; `c6:A`] NTS_TR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `c:num` THEN EXISTS_TAC `(c1:A,c2:A,c3:A,c4:A,c6:A)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_TRANS) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[nf_ec_model] THEN
  MAP_EVERY EXISTS_TAC [`ring_1 k:A`; `r:A`; `s:A`; `t:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_1 k:A`; `r:A`; `s:A`;
                 `t:A`] NTS_PCOV_CARRIER) THEN
  ASM_SIMP_TAC[]);;

let NMS_CURVE_UNIQUE = prove
 (`!k:A ring P a1 a2 a3 a4 a6 c d.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        (?b. nf_ec_model k (a1,a2,a3,a4,a6) b /\ nf_pminimal k P b /\
             nf_tate_model_tamagawa k P b c) /\
        (?b. nf_ec_model k (a1,a2,a3,a4,a6) b /\ nf_pminimal k P b /\
             nf_tate_model_tamagawa k P b d)
        ==> c = d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c1:A` (X_CHOOSE_THEN `c2:A`
    (X_CHOOSE_THEN `c3:A` (X_CHOOSE_THEN `c4:A`
    (X_CHOOSE_THEN `c6:A` STRIP_ASSUME_TAC))))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b1:A` (X_CHOOSE_THEN `b2:A`
    (X_CHOOSE_THEN `b3:A` (X_CHOOSE_THEN `b4:A`
    (X_CHOOSE_THEN `b6:A` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_DISC) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_TRANS) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(MP_TAC o SPEC `(c1:A,c2:A,c3:A,c4:A,c6:A)`) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[nf_ec_model] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `r:A`
   (X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
                `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`] NF_PMINIMAL_COV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC NF_TATE_MODEL_TAMAGAWA_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
    `u:A`; `r:A`; `s:A`; `t:A`;
    `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`] THEN
  ASM_REWRITE_TAC[]);;

let NF_EC_TAMAGAWA = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> (?b1 b2 b3 b4 b6.
               nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
               nf_pminimal k P (b1,b2,b3,b4,b6) /\
               nf_tate_model_tamagawa k P (b1,b2,b3,b4,b6)
                 (nf_ec_tamagawa k P (a1,a2,a3,a4,a6))) /\
            (!b1 b2 b3 b4 b6 c.
               nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
               nf_pminimal k P (b1,b2,b3,b4,b6) /\
               nf_tate_model_tamagawa k P (b1,b2,b3,b4,b6) c
               ==> c = nf_ec_tamagawa k P (a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?b. nf_ec_model (k:A ring) (a1,a2,a3,a4,a6) b /\ nf_pminimal k P b /\
        nf_tate_model_tamagawa k P b (nf_ec_tamagawa k P (a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [REWRITE_TAC[nf_ec_tamagawa] THEN CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC NMS_CURVE_EXISTS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[EXISTS_PAIR_THM]) THEN
    MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NMS_CURVE_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `(b1:A,b2:A,b3:A,b4:A,b6:A)` THEN
    ASM_REWRITE_TAC[]]);;

let NF_EC_TAMAGAWA_MODEL = prove
 (`!k:A ring P a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 c.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        nf_tate_model_tamagawa k P (b1,b2,b3,b4,b6) c
        ==> nf_ec_tamagawa k P (a1,a2,a3,a4,a6) = c`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_DISC) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`; `c:num`] NF_TATE_MODEL_TAMAGAWA_KODAIRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `K:kodaira`) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NF_EC_TAMAGAWA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  MAP_EVERY EXISTS_TAC
   [`b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NF_TATE_MODEL_MINIMAL THEN
  EXISTS_TAC `K:kodaira` THEN ASM_REWRITE_TAC[]);;

let NF_EC_TAMAGAWA_INVARIANT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> nf_ec_tamagawa k P (b1,b2,b3,b4,b6) =
            nf_ec_tamagawa k P (a1,a2,a3,a4,a6) /\
            (nf_ec_split_multiplicative k P (b1,b2,b3,b4,b6) <=>
             nf_ec_split_multiplicative k P (a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_TRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[nf_ec_tamagawa; nf_ec_split_multiplicative]);;

let NMS_SPLIT_MODEL = prove
 (`!k:A ring P a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        nf_pminimal k P (b1,b2,b3,b4,b6) /\
        nf_tate_nf2 k P (b1,b2,b3,b4,b6) /\
        nf_multiplicative_reduction k P (b1,b2,b3,b4,b6)
        ==> (nf_ec_split_multiplicative k P (a1,a2,a3,a4,a6) <=>
             nf_root2 k P 0 b1 b2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_ec_split_multiplicative] THEN
  EQ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN MAP_EVERY EXISTS_TAC
     [`b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_DISC) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_TRANS) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(MP_TAC o SPEC `(c1:A,c2:A,c3:A,c4:A,c6:A)`) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[nf_ec_model] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `r:A`
   (X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
                `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`] NF_PMINIMAL_COV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
                `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`]
         NF_TATE_SPLIT_MULT_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[]);;

let NF_EC_TAMAGAWA_KODAIRA = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> 1 <= nf_ec_tamagawa k P (a1,a2,a3,a4,a6) /\
            (nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6) = Kodaira_I 0
             ==> nf_ec_tamagawa k P (a1,a2,a3,a4,a6) = 1) /\
            (!n. ~(n = 0) /\
                 nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6) = Kodaira_I n
                 ==> nf_ec_tamagawa k P (a1,a2,a3,a4,a6) =
                     (if nf_ec_split_multiplicative k P (a1,a2,a3,a4,a6)
                      then n else if EVEN n then 2 else 1)) /\
            (nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6) = Kodaira_II
             ==> nf_ec_tamagawa k P (a1,a2,a3,a4,a6) = 1) /\
            (nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6) = Kodaira_III
             ==> nf_ec_tamagawa k P (a1,a2,a3,a4,a6) = 2) /\
            (nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6) = Kodaira_IV
             ==> nf_ec_tamagawa k P (a1,a2,a3,a4,a6) IN {1,3}) /\
            (nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6) = Kodaira_Istar 0
             ==> nf_ec_tamagawa k P (a1,a2,a3,a4,a6) IN {1,2,4}) /\
            (!n. ~(n = 0) /\
                 nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6) = Kodaira_Istar n
                 ==> nf_ec_tamagawa k P (a1,a2,a3,a4,a6) IN {2,4}) /\
            (nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6) = Kodaira_IVstar
             ==> nf_ec_tamagawa k P (a1,a2,a3,a4,a6) IN {1,3}) /\
            (nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6) = Kodaira_IIIstar
             ==> nf_ec_tamagawa k P (a1,a2,a3,a4,a6) = 2) /\
            (nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6) = Kodaira_IIstar
             ==> nf_ec_tamagawa k P (a1,a2,a3,a4,a6) = 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NF_EC_TAMAGAWA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:A` (X_CHOOSE_THEN `b2:A`
   (X_CHOOSE_THEN `b3:A` (X_CHOOSE_THEN `b4:A`
   (X_CHOOSE_THEN `b6:A` STRIP_ASSUME_TAC)))) o CONJUNCT1) THEN
  ABBREV_TAC `c = nf_ec_tamagawa k P (a1:A,a2,a3,a4,a6)` THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`; `c:num`] NF_TATE_MODEL_TAMAGAWA_KODAIRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `K:kodaira`) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`; `K:kodaira`] NF_EC_TATE_KODAIRA_MODEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_DISC) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`; `c:num`; `K:kodaira`] NMS_TAMAGAWA_FORMULA) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `K:kodaira` (cases "kodaira")) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (fun th ->
    if is_exists(concl th) then X_CHOOSE_THEN `a:num` SUBST_ALL_TAC th
    else SUBST_ALL_TAC th)) THEN
  REWRITE_TAC[KODAIRA_DISTINCT; GSYM KODAIRA_DISTINCT; KODAIRA_INJ] THENL
   [ASM_CASES_TAC `a = 0` THEN
    ASM_REWRITE_TAC[IMP_CONJ_ALT; FORALL_UNWIND_THM1] THENL
     [DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ARITH]; ALL_TAC] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `nf_multiplicative_reduction k P (b1:A,b2,b3,b4,b6)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `nf_tate_model_kodaira k P (b1:A,b2,b3,b4,b6) (Kodaira_I a)` THEN
      ASM_REWRITE_TAC[nf_tate_model_kodaira; KODAIRA_DISTINCT;
                      GSYM KODAIRA_DISTINCT; KODAIRA_INJ] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                  `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                  `b6:A`] NMS_SPLIT_MODEL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ARITH];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ARITH];
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    COND_CASES_TAC THEN REWRITE_TAC[ARITH];
    ASM_CASES_TAC `a = 0` THEN
    ASM_REWRITE_TAC[IMP_CONJ_ALT; FORALL_UNWIND_THM1] THENL
     [REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
      MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`;
                    `b4:A`; `b6:A`] NF_TATE_ROOTS_I0S_CASES) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[ARITH];
      SUBGOAL_THEN `1 <= a` (fun th -> REWRITE_TAC[th]) THENL
       [UNDISCH_TAC `~(a = 0)` THEN ARITH_TAC; ALL_TAC] THEN
      REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
      COND_CASES_TAC THEN REWRITE_TAC[ARITH]];
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    COND_CASES_TAC THEN REWRITE_TAC[ARITH];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ARITH];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ARITH]]);;

let NF_EC_SPLIT_MULTIPLICATIVE_C6 = prove
 (`!k:A ring P a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(ring_char(nf_residue_field k P) = 2) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        nf_multiplicative_reduction k P (b1,b2,b3,b4,b6)
        ==> (nf_ec_split_multiplicative k P (a1,a2,a3,a4,a6) <=>
             ?y. nf_pint k P y /\
                 nf_pmult k P 1
                   (ring_add k (ring_pow k y 2) (ec_c6(k,b1,b2,b3,b4,b6))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_DISC) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[nf_multiplicative_reduction] o
    check (fun th -> concl th =
      `nf_multiplicative_reduction k P (b1:A,b2,b3,b4,b6)`)) THEN
  SUBGOAL_THEN `nf_pminimal k P (b1:A,b2,b3,b4,b6)` ASSUME_TAC THENL
   [MATCH_MP_TAC NF_PMINIMAL_C4 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`] NF_SINGULAR_POINT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A`; `t:A`; `c1:A`; `c2:A`;
                       `c3:A`; `c4:A`; `c6:A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `nf_pcov k P (ring_1 k,r,ring_0 k,t:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFR_RESIDUE_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[NTS_PCOV_TRANS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_1 k:A`; `r:A`;
                 `ring_0 k:A`; `t:A`] NTS_PCOV_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`; `r:A`; `ring_0 k:A`; `t:A`; `c1:A`; `c2:A`;
                `c3:A`; `c4:A`; `c6:A`] NTS_TR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `nf_ec_model k (a1,a2,a3,a4,a6) (c1:A,c2,c3,c4,c6)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                  `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
           NF_EC_MODEL_TRANS) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[nf_ec_model] THEN
    MAP_EVERY EXISTS_TAC [`ring_1 k:A`; `r:A`; `ring_0 k:A`; `t:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_multiplicative_reduction k P (c1:A,c2,c3,c4,c6)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `nf_tate_nf2 k P (c1:A,c2,c3,c4,c6)` THEN
    UNDISCH_TAC `nf_pmult k P 1 (ec_disc(k,b1,b2,b3,b4,b6):A)` THEN
    UNDISCH_TAC `~nf_pmult k P 1 (ec_c4(k,b1,b2,b3,b4,b6):A)` THEN
    ASM_REWRITE_TAC[nf_multiplicative_reduction; nf_tate_nf2] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_c6(k,c1,c2,c3,c4,c6) = ec_c6(k,b1,b2,b3,b4,b6:A)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
     `ec_cov(k,b1,b2,b3,b4,b6) (ring_1 k,r,ring_0 k,t) =
      (k,c1,c2,c3,c4,c6:A)`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`;
                   `b4:A`; `b6:A`; `ring_1 k:A`; `r:A`; `ring_0 k:A`; `t:A`]
           EC_COV_INVARIANTS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[ring_div; RING_POW_ONE; RING_INV_1] THEN
    MATCH_MP_TAC RING_MUL_RID THEN
    REWRITE_TAC[ec_c6; ec_b2; ec_b4; ec_b6] THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `c1:A`; `c2:A`; `c3:A`; `c4:A`;
                `c6:A`] NMS_SPLIT_MODEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `c1:A`; `c2:A`; `c3:A`; `c4:A`;
                `c6:A`] NF_TATE_SPLIT_C6) THEN
  ASM_REWRITE_TAC[]);;

let NF_EC_TAMAGAWA_GOOD = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_ec_good_at k P (a1,a2,a3,a4,a6)
        ==> nf_ec_tamagawa k P (a1,a2,a3,a4,a6) = 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NF_EC_TATE_KODAIRA_GOOD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NF_EC_TAMAGAWA_KODAIRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2));;

let NF_EC_TAMAGAWA_COMPONENTS = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> 1 <= nf_ec_tamagawa k P (a1,a2,a3,a4,a6) /\
            nf_ec_tamagawa k P (a1,a2,a3,a4,a6) <=
            kodaira_components (nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NF_EC_TAMAGAWA_KODAIRA) THEN
  SPEC_TAC(`nf_ec_split_multiplicative k P (a1:A,a2,a3,a4,a6)`,`b:bool`) THEN
  SPEC_TAC(`nf_ec_tate_kodaira k P (a1:A,a2,a3,a4,a6)`,`K:kodaira`) THEN
  SPEC_TAC(`nf_ec_tamagawa k P (a1:A,a2,a3,a4,a6)`,`c:num`) THEN
  GEN_TAC THEN MATCH_MP_TAC kodaira_INDUCT THEN
  REWRITE_TAC[KODAIRA_DISTINCT; GSYM KODAIRA_DISTINCT; KODAIRA_INJ;
              kodaira_components; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  (fun g -> if mem `a:num` (frees(snd g)) then ASM_CASES_TAC `a = 0` g
            else ALL_TAC g) THEN
  ASM_REWRITE_TAC[IMP_CONJ_ALT; FORALL_UNWIND_THM1] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ARITH] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH] THEN
  TRY(FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `EVEN a`)) THEN
      REWRITE_TAC[EVEN_EXISTS] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; ARITH_EQ])) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    can (find_term is_cond) (concl th)))) THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The primes of bad reduction and the conductor ideal.                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Products of powers of nonzero primes in a Dedekind domain.                *)
(* ------------------------------------------------------------------------- *)

let NMG_IDEAL_PRODUCT_POW_NONZERO = prove
 (`!r s (e:(A->bool)->num).
        dedekind_domain r /\ FINITE s /\
        (!Q. Q IN s ==> prime_ideal r Q /\ ~(Q = {ring_0 r}))
        ==> ring_ideal r (ideal_product r s (\Q. ideal_pow r Q (e Q))) /\
            ~(ideal_product r s (\Q. ideal_pow r Q (e Q)) = {ring_0 r})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_PRODUCT] THEN
  SUBGOAL_THEN
   `!Q:A->bool. Q IN s ==> ~(ideal_pow r Q (e Q) = {ring_0 r})`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `Q:A->bool`; `(e:(A->bool)->num) Q`]
      IDEAL_POW_EQ_ZERO) THEN
    ASM_SIMP_TAC[DEDEKIND_IMP_INTEGRAL_DOMAIN; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:(A->bool)->bool`;
                 `\Q. ideal_pow r Q ((e:(A->bool)->num) Q)`]
    IDEAL_PRODUCT_EQ_ZERO) THEN
  ASM_SIMP_TAC[DEDEKIND_IMP_INTEGRAL_DOMAIN; RING_IDEAL_IDEAL_POW] THEN
  ASM_MESON_TAC[]);;

let IDEAL_VALUATION_PRODUCT_POW = prove
 (`!r s (e:(A->bool)->num) P.
        dedekind_domain r /\ FINITE s /\
        (!Q. Q IN s ==> prime_ideal r Q /\ ~(Q = {ring_0 r})) /\
        prime_ideal r P /\ ~(P = {ring_0 r})
        ==> ring_ideal r (ideal_product r s (\Q. ideal_pow r Q (e Q))) /\
            ~(ideal_product r s (\Q. ideal_pow r Q (e Q)) = {ring_0 r}) /\
            ideal_valuation r P (ideal_product r s (\Q. ideal_pow r Q (e Q))) =
            (if P IN s then e P else 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:(A->bool)->bool`; `e:(A->bool)->num`]
    NMG_IDEAL_PRODUCT_POW_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ideal_product r s (\Q. ideal_pow r Q ((e:(A->bool)->num) Q)) =
    ideal_product r (monomial_vars (\Q. if Q IN s then e Q else 0))
     (\Q. ideal_pow r Q ((\Q. if Q IN s then e Q else 0) Q))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ideal_product r s
       (\Q. ideal_pow r Q
              ((\Q. if Q IN s then (e:(A->bool)->num) Q else 0) Q))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_PRODUCT_EQ THEN SIMP_TAC[];
      MATCH_MP_TAC IDEAL_PRODUCT_SUPERSET THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; monomial_vars; SUBSET;
                      IN_ELIM_THM] THEN
      CONJ_TAC THENL [MESON_TAC[]; SIMP_TAC[IDEAL_POW_0]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `\Q. if Q IN s then (e:(A->bool)->num) Q else 0`;
                 `P:A->bool`] IDEAL_VALUATION_IDEAL_PRODUCT_MONOMIAL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[monomial] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    REWRITE_TAC[monomial_vars; SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

let NMG_IDEAL_PRODUCT_PRIMES = prove
 (`!r s:(A->bool)->bool.
        dedekind_domain r /\ FINITE s /\
        (!Q. Q IN s ==> prime_ideal r Q /\ ~(Q = {ring_0 r}))
        ==> ring_ideal r (ideal_product r s (\Q. Q)) /\
            ~(ideal_product r s (\Q. Q) = {ring_0 r}) /\
            !P. prime_ideal r P /\ ~(P = {ring_0 r})
                ==> ideal_valuation r P (ideal_product r s (\Q. Q)) =
                    if P IN s then 1 else 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ideal_product r s (\Q:A->bool. Q) =
    ideal_product r s (\Q. ideal_pow r Q ((\Q. 1) Q))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC IDEAL_PRODUCT_EQ THEN
    ASM_SIMP_TAC[IDEAL_POW_1; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:(A->bool)->bool`; `\Q:A->bool. 1`]
    NMG_IDEAL_PRODUCT_POW_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:(A->bool)->bool`; `\Q:A->bool. 1`;
                 `P:A->bool`] IDEAL_VALUATION_PRODUCT_POW) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The primes of bad reduction: outside the primes where a nonzero a_i or    *)
(* the discriminant has nonzero valuation, the model itself is good.         *)
(* ------------------------------------------------------------------------- *)

let NMG_VALUATION_SUPPORT_FINITE = prove
 (`!k:A ring x.
        number_field k /\ x IN ring_carrier k
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\ ~(x = ring_0 k) /\
                        ~(dedekind_valuation (ring_of_integers k,k) I P
                          x = &0)}`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `x:A = ring_0 k` THEN
  ASM_REWRITE_TAC[EMPTY_GSPEC; FINITE_EMPTY] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`] NUMBER_FIELD_VALUATION_FINITE) THEN
  ASM_REWRITE_TAC[]);;

let NMG_PINT_VAL0 = prove
 (`!k:A ring P x.
        x IN ring_carrier k /\
        (x = ring_0 k \/ dedekind_valuation (ring_of_integers k,k) I P x = &0)
        ==> nf_pint k P x /\ (~(x = ring_0 k) ==> ~nf_pmult k P 1 x)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `x:A = ring_0 k` THEN
  ASM_REWRITE_TAC[nf_pint; nf_pmult; RING_0] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let NF_EC_BAD_PRIMES_FINITE = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> FINITE(nf_ec_bad_primes k (a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NTS_INVARIANTS_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `UNIONS (IMAGE (\x:A. {P | prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k}) /\ ~(x = ring_0 k) /\
                               ~(dedekind_valuation (ring_of_integers k,k) I
                                 P x = &0)})
                  {a1,a2,a3,a4,a6,ec_disc(k,a1,a2,a3,a4,a6)})` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNIONS] THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[FORALL_IN_IMAGE; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[NMG_VALUATION_SUPPORT_FINITE];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; nf_ec_bad_primes; IN_ELIM_THM; UNIONS_IMAGE] THEN
  X_GEN_TAC `P:A->bool` THEN
  REWRITE_TAC[EXISTS_IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~nf_ec_good_at k P (a1:A,a2,a3,a4,a6)` THEN
  MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN
  REWRITE_TAC[DE_MORGAN_THM; NOT_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[nf_ec_good_at] THEN
  EXISTS_TAC `(a1:A,a2:A,a3:A,a4:A,a6:A)` THEN
  ASM_SIMP_TAC[NF_EC_MODEL_REFL; NUMBER_FIELD_IMP_FIELD] THEN
  REWRITE_TAC[nf_good_reduction] THEN ASM_SIMP_TAC[NMG_PINT_VAL0]);;

(* ------------------------------------------------------------------------- *)
(* The conductor ideal: valuations, uniqueness, invariance, the unit ideal   *)
(* and the semistable case.                                                  *)
(* ------------------------------------------------------------------------- *)

let NF_EC_CONDUCTOR_EXPONENT_INVARIANT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> (nf_ec_good_at k P (b1,b2,b3,b4,b6) <=>
             nf_ec_good_at k P (a1,a2,a3,a4,a6)) /\
            nf_ec_mindisc_pord k P (b1,b2,b3,b4,b6) =
            nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6) /\
            nf_ec_conductor_exponent k P (b1,b2,b3,b4,b6) =
            nf_ec_conductor_exponent k P (a1,a2,a3,a4,a6) /\
            nf_ec_bad_primes k (b1,b2,b3,b4,b6) =
            nf_ec_bad_primes k (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_TRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_EC_TATE_KODAIRA_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[nf_ec_good_at; nf_ec_mindisc_pord;
                  nf_ec_conductor_exponent; nf_ec_bad_primes]);;

let NF_EC_CONDUCTOR_VALUATION = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ring_ideal (ring_of_integers k)
              (nf_ec_conductor k (a1,a2,a3,a4,a6)) /\
            ~(nf_ec_conductor k (a1,a2,a3,a4,a6) = {ring_0 k}) /\
            !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                ==> ideal_valuation (ring_of_integers k) P
                      (nf_ec_conductor k (a1,a2,a3,a4,a6)) =
                    nf_ec_conductor_exponent k P (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_BAD_PRIMES_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!Q. Q IN nf_ec_bad_primes k (a1:A,a2,a3,a4,a6)
        ==> prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})`
  ASSUME_TAC THENL
   [REWRITE_TAC[nf_ec_bad_primes; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[nf_ec_conductor] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                 `nf_ec_bad_primes k (a1:A,a2,a3,a4,a6)`;
                 `\P. nf_ec_conductor_exponent k P (a1:A,a2,a3,a4,a6)`]
    NMG_IDEAL_PRODUCT_POW_NONZERO) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                 `nf_ec_bad_primes k (a1:A,a2,a3,a4,a6)`;
                 `\P. nf_ec_conductor_exponent k P (a1:A,a2,a3,a4,a6)`;
                 `P:A->bool`]
    IDEAL_VALUATION_PRODUCT_POW) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(P IN nf_ec_bad_primes k (a1:A,a2,a3,a4,a6))` THEN
  ASM_REWRITE_TAC[nf_ec_bad_primes; IN_ELIM_THM; nf_ec_conductor_exponent;
                  NOT_CLAUSES] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let NF_EC_CONDUCTOR_UNIQUE = prove
 (`!k:A ring a1 a2 a3 a4 a6 J.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ring_ideal (ring_of_integers k) J /\ ~(J = {ring_0 k})
        ==> (J = nf_ec_conductor k (a1,a2,a3,a4,a6) <=>
             !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                 ==> ideal_valuation (ring_of_integers k) P J =
                     nf_ec_conductor_exponent k P (a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_CONDUCTOR_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `J:A->bool`;
                 `nf_ec_conductor k (a1:A,a2,a3,a4,a6)`]
    DEDEKIND_IDEAL_EQ_VALUATION) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]);;

let NF_EC_CONDUCTOR_INVARIANT = prove
 (`!k:A ring a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> nf_ec_conductor k (b1,b2,b3,b4,b6) =
            nf_ec_conductor k (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(GEN `P:A->bool`
   (SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
           `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      NF_EC_CONDUCTOR_EXPONENT_INVARIANT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[nf_ec_conductor]);;

let NF_EC_CONDUCTOR_UNIT = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> (nf_ec_conductor k (a1,a2,a3,a4,a6) =
             ring_carrier(ring_of_integers k) <=>
             !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                 ==> nf_ec_good_at k P (a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_CONDUCTOR_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`] NF_EC_CONDUCTOR_EXPONENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IDEAL_VALUATION_CARRIER THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
    REWRITE_TAC[PROPER_IDEAL_ALT];
    DISCH_TAC THEN REWRITE_TAC[nf_ec_conductor] THEN
    SUBGOAL_THEN `nf_ec_bad_primes k (a1:A,a2,a3,a4,a6) = {}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; nf_ec_bad_primes; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[IDEAL_PRODUCT_EMPTY]]]);;

let NMG_EXPONENT_SEMISTABLE = prove
 (`!k:A ring a1 a2 a3 a4 a6 P.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> (nf_ec_conductor_exponent k P (a1,a2,a3,a4,a6) =
             (if P IN nf_ec_bad_primes k (a1,a2,a3,a4,a6) then 1 else 0) <=>
             (P IN nf_ec_bad_primes k (a1,a2,a3,a4,a6)
              ==> ?n. ~(n = 0) /\
                      nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6) =
                      Kodaira_I n)) /\
            (nf_ec_conductor_exponent k P (a1,a2,a3,a4,a6) <= 1 <=>
             (P IN nf_ec_bad_primes k (a1,a2,a3,a4,a6)
              ==> ?n. ~(n = 0) /\
                      nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6) =
                      Kodaira_I n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] NF_EC_CONDUCTOR_EXPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC))) THEN
  ASM_REWRITE_TAC[nf_ec_bad_primes; IN_ELIM_THM] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SPEC_TAC(`nf_ec_conductor_exponent k P (a1:A,a2,a3,a4,a6)`,`f:num`) THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let NF_EC_CONDUCTOR_SEMISTABLE = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ((!P. P IN nf_ec_bad_primes k (a1,a2,a3,a4,a6)
                  ==> ?n. ~(n = 0) /\
                          nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6) =
                          Kodaira_I n) <=>
             radical (ring_of_integers k)
               (nf_ec_conductor k (a1,a2,a3,a4,a6)) =
             nf_ec_conductor k (a1,a2,a3,a4,a6)) /\
            ((!P. P IN nf_ec_bad_primes k (a1,a2,a3,a4,a6)
                  ==> ?n. ~(n = 0) /\
                          nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6) =
                          Kodaira_I n) <=>
             nf_ec_conductor k (a1,a2,a3,a4,a6) =
             ideal_product (ring_of_integers k)
               (nf_ec_bad_primes k (a1,a2,a3,a4,a6)) (\P. P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_BAD_PRIMES_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_CONDUCTOR_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!Q. Q IN nf_ec_bad_primes k (a1:A,a2,a3,a4,a6)
        ==> prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})`
  ASSUME_TAC THENL
   [REWRITE_TAC[nf_ec_bad_primes; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!P. P IN nf_ec_bad_primes k (a1,a2,a3,a4,a6)
         ==> ?n. ~(n = 0) /\
                 nf_ec_tate_kodaira k P (a1:A,a2,a3,a4,a6) = Kodaira_I n) <=>
    (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
         ==> P IN nf_ec_bad_primes k (a1,a2,a3,a4,a6)
             ==> ?n. ~(n = 0) /\
                     nf_ec_tate_kodaira k P (a1,a2,a3,a4,a6) = Kodaira_I n)`
  SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                   `nf_ec_conductor k (a1:A,a2,a3,a4,a6)`]
      DEDEKIND_RADICAL_IDEAL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[NMG_EXPONENT_SEMISTABLE];
    MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                   `nf_ec_bad_primes k (a1:A,a2,a3,a4,a6)`]
      NMG_IDEAL_PRODUCT_PRIMES) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                   `nf_ec_conductor k (a1:A,a2,a3,a4,a6)`;
                   `ideal_product (ring_of_integers k)
                      (nf_ec_bad_primes k (a1:A,a2,a3,a4,a6)) (\P. P)`]
      DEDEKIND_IDEAL_EQ_VALUATION) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[NMG_EXPONENT_SEMISTABLE]]);;

(* ------------------------------------------------------------------------- *)
(* The minimal discriminant ideal and the Tamagawa product.                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Auxiliary facts: every type has a component, levels of an integral x as   *)
(* valuations of the ideal (x), the minimal discriminant at a good prime and *)
(* the level of the discriminant of a P-integral model.                      *)
(* ------------------------------------------------------------------------- *)

let NMH_KODAIRA_COMPONENTS_POS = prove
 (`!K. 1 <= kodaira_components K`,
  MATCH_MP_TAC kodaira_INDUCT THEN REWRITE_TAC[kodaira_components] THEN
  REPEAT CONJ_TAC THEN TRY GEN_TAC THEN TRY COND_CASES_TAC THEN
  ASM_ARITH_TAC);;

let NMH_PMULT_IDEAL_VALUATION = prove
 (`!k:A ring P n x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier(ring_of_integers k) /\ ~(x = ring_0 k)
        ==> (nf_pmult k P n x <=>
             n <= ideal_valuation (ring_of_integers k) P
                    (ideal_generated (ring_of_integers k) {x}))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[NF_PMULT_VALUATION; NUMBER_FIELD_VALUATION_RING_OF_INTEGERS;
               INT_OF_NUM_LE]);;

let NMH_GOOD_MINDISC_PORD = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_ec_good_at k P (a1,a2,a3,a4,a6)
        ==> nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6) = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `nf_ec_good_at k P (a1:A,a2,a3,a4,a6)` THEN
  REWRITE_TAC[nf_ec_good_at; EXISTS_PAIR_THM; nf_good_reduction] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:A` (X_CHOOSE_THEN `b2:A`
   (X_CHOOSE_THEN `b3:A` (X_CHOOSE_THEN `b4:A`
   (X_CHOOSE_THEN `b6:A` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `nf_pminimal k P (b1:A,b2,b3,b4,b6)` ASSUME_TAC THENL
   [MATCH_MP_TAC NF_PMINIMAL_DISC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~nf_pmult k P 1 (ec_disc(k:A ring,b1,b2,b3,b4,b6))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC NF_PMULT_MONO THEN
    EXISTS_TAC `12:num` THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
         NF_EC_MINDISC_PORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM LE_ANTISYM; LE_0] THEN MATCH_MP_TAC NTS_PMULT_LE THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `P:A->bool`; `ec_disc(k:A ring,b1,b2,b3,b4,b6)`] THEN
  ASM_REWRITE_TAC[ADD_CLAUSES]);;

let NMH_MINDISC_PORD_MODEL = prove
 (`!k:A ring P a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        nf_pint k P b1 /\ nf_pint k P b2 /\ nf_pint k P b3 /\
        nf_pint k P b4 /\ nf_pint k P b6
        ==> nf_pmult k P (nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6))
                         (ec_disc(k,b1,b2,b3,b4,b6)) /\
            (nf_pminimal k P (b1,b2,b3,b4,b6) <=>
             ~nf_pmult k P (nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6) + 1)
                           (ec_disc(k,b1,b2,b3,b4,b6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NF_PMINIMAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:A` (X_CHOOSE_THEN `c2:A`
   (X_CHOOSE_THEN `c3:A` (X_CHOOSE_THEN `c4:A`
   (X_CHOOSE_THEN `c6:A` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `!d1 d2 d3 d4 d6 n.
      nf_ec_model k (a1,a2,a3,a4,a6) (d1,d2,d3,d4,d6) /\
      nf_pint k P d1 /\ nf_pint k P d2 /\ nf_pint k P d3 /\
      nf_pint k P d4 /\ nf_pint k P d6 /\
      nf_pmult k P n (ec_disc(k,c1,c2,c3,c4,c6))
      ==> nf_pmult k P n (ec_disc(k:A ring,d1,d2,d3,d4,d6))`
  (LABEL_TAC "cmin") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                  `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`]
      NF_EC_MODEL_TRANS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(d1:A,d2:A,d3:A,d4:A,d6:A)`) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[nf_ec_model] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `r:A`
     (X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)))) THEN
    UNDISCH_TAC `nf_pminimal k P (c1:A,c2,c3,c4,c6)` THEN
    REWRITE_TAC[nf_pminimal] THEN
    DISCH_THEN(MP_TAC o SPECL [`u:A`; `r:A`; `s:A`; `t:A`; `d1:A`; `d2:A`;
                               `d3:A`; `d4:A`; `d6:A`] o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`]
         NF_EC_MINDISC_PORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nf_pmult k P (nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6))
       (ec_disc(k:A ring,b1,b2,b3,b4,b6))`
  ASSUME_TAC THENL
   [USE_THEN "cmin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                  `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
           NF_EC_MINDISC_PORD) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[nf_pminimal] THEN
  MAP_EVERY X_GEN_TAC
   [`u:A`; `r:A`; `s:A`; `t:A`; `e1:A`; `e2:A`; `e3:A`; `e4:A`; `e6:A`] THEN
  STRIP_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  USE_THEN "cmin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                  `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      NF_EC_MODEL_TRANS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[nf_ec_model] THEN
    MAP_EVERY EXISTS_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NF_PMULT_MONO THEN
    EXISTS_TAC `nf_ec_mindisc_pord k P (a1:A,a2,a3,a4,a6)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NTS_PMULT_LE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `P:A->bool`; `ec_disc(k:A ring,b1,b2,b3,b4,b6)`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The minimal discriminant ideal.                                           *)
(* ------------------------------------------------------------------------- *)

let NF_EC_MINDISC_IDEAL_VALUATION = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ring_ideal (ring_of_integers k)
              (nf_ec_mindisc_ideal k (a1,a2,a3,a4,a6)) /\
            ~(nf_ec_mindisc_ideal k (a1,a2,a3,a4,a6) = {ring_0 k}) /\
            !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                ==> ideal_valuation (ring_of_integers k) P
                      (nf_ec_mindisc_ideal k (a1,a2,a3,a4,a6)) =
                    nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_DOMAIN_RING_OF_INTEGERS) THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_BAD_PRIMES_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!Q. Q IN nf_ec_bad_primes k (a1:A,a2,a3,a4,a6)
        ==> prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})`
  (LABEL_TAC "bad") THENL
   [SIMP_TAC[nf_ec_bad_primes; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[nf_ec_mindisc_ideal; RING_IDEAL_IDEAL_PRODUCT] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`ring_of_integers k:A ring`; `nf_ec_bad_primes k (a1:A,a2,a3,a4,a6)`;
      `\P. ideal_pow (ring_of_integers k) P
             (nf_ec_mindisc_pord k P (a1:A,a2,a3,a4,a6))`]
     IDEAL_PRODUCT_EQ_ZERO) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; RING_OF_INTEGERS] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `Q:A->bool` THEN
    ASM_CASES_TAC `Q IN nf_ec_bad_primes k (a1:A,a2,a3,a4,a6)` THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "bad" (MP_TAC o SPEC `Q:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `Q:A->bool`;
                   `nf_ec_mindisc_pord k Q (a1:A,a2,a3,a4,a6)`]
      IDEAL_POW_EQ_ZERO) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS];
    ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers k:A ring`; `nf_ec_bad_primes k (a1:A,a2,a3,a4,a6)`;
    `\P. nf_ec_mindisc_pord k P (a1:A,a2,a3,a4,a6)`; `P:A->bool`]
   IDEAL_VALUATION_PRODUCT_POW) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC NMH_GOOD_MINDISC_PORD THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(P IN nf_ec_bad_primes k (a1:A,a2,a3,a4,a6))` THEN
  ASM_REWRITE_TAC[nf_ec_bad_primes; IN_ELIM_THM]);;

let NF_EC_MINDISC_IDEAL_INVARIANT = prove
 (`!k:A ring a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> nf_ec_mindisc_ideal k (b1,b2,b3,b4,b6) =
            nf_ec_mindisc_ideal k (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_ec_mindisc_ideal] THEN
  MP_TAC(GEN `P:A->bool` (SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`;
    `a3:A`; `a4:A`; `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_EC_CONDUCTOR_EXPONENT_INVARIANT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let NF_EC_MINDISC_IDEAL_INTEGRAL = prove
 (`!k:A ring a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
        b1 IN ring_carrier(ring_of_integers k) /\
        b2 IN ring_carrier(ring_of_integers k) /\
        b3 IN ring_carrier(ring_of_integers k) /\
        b4 IN ring_carrier(ring_of_integers k) /\
        b6 IN ring_carrier(ring_of_integers k)
        ==> ideal_generated (ring_of_integers k)
              {ec_disc(k,b1,b2,b3,b4,b6)} SUBSET
            nf_ec_mindisc_ideal k (a1,a2,a3,a4,a6) /\
            (ideal_generated (ring_of_integers k)
               {ec_disc(k,b1,b2,b3,b4,b6)} =
             nf_ec_mindisc_ideal k (a1,a2,a3,a4,a6) <=>
             !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                 ==> nf_pminimal k P (b1,b2,b3,b4,b6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_disc(k:A ring,b1,b2,b3,b4,b6) IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ec_disc(k:A ring,b1,b2,b3,b4,b6) =
      ec_disc(ring_of_integers k,b1,b2,b3,b4,b6)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RING_OF_INTEGERS];
      MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                     `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
        NTS_INVARIANTS_CARRIER) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_MINDISC_IDEAL_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "m"))) THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6) <=
            ideal_valuation (ring_of_integers k) P
              (ideal_generated (ring_of_integers k)
                 {ec_disc(k:A ring,b1,b2,b3,b4,b6)}) /\
            (ideal_valuation (ring_of_integers k) P
              (ideal_generated (ring_of_integers k)
                 {ec_disc(k,b1,b2,b3,b4,b6)}) =
             nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6) <=>
             nf_pminimal k P (b1,b2,b3,b4,b6))`
  (LABEL_TAC "v") THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                  `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      NMH_MINDISC_PORD_MODEL) THEN
    ASM_SIMP_TAC[NF_PINT_INTEGER; NMH_PMULT_IDEAL_VALUATION] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers k)
      (ideal_generated (ring_of_integers k)
         {ec_disc(k:A ring,b1,b2,b3,b4,b6)}) /\
    ~(ideal_generated (ring_of_integers k)
        {ec_disc(k:A ring,b1,b2,b3,b4,b6)} = {ring_0 k})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                   `ec_disc(k:A ring,b1,b2,b3,b4,b6)`]
      IDEAL_GENERATED_EQ_0) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                 `ideal_generated (ring_of_integers k)
                    {ec_disc(k:A ring,b1,b2,b3,b4,b6)}`;
                 `nf_ec_mindisc_ideal k (a1:A,a2,a3,a4,a6)`]
    DEDEKIND_IDEAL_SUBSET_VALUATION) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                 `ideal_generated (ring_of_integers k)
                    {ec_disc(k:A ring,b1,b2,b3,b4,b6)}`;
                 `nf_ec_mindisc_ideal k (a1:A,a2,a3,a4,a6)`]
    DEDEKIND_IDEAL_EQ_VALUATION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  CONJ_TAC THEN ASM_SIMP_TAC[]);;

let NF_EC_CONDUCTOR_MINDISC = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> nf_ec_mindisc_ideal k (a1,a2,a3,a4,a6) SUBSET
            nf_ec_conductor k (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_MINDISC_IDEAL_VALUATION) THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_CONDUCTOR_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "m"))) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                 `nf_ec_mindisc_ideal k (a1:A,a2,a3,a4,a6)`;
                 `nf_ec_conductor k (a1:A,a2,a3,a4,a6)`]
    DEDEKIND_IDEAL_SUBSET_VALUATION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  REMOVE_THEN "c" (MP_TAC o SPEC `P:A->bool`) THEN
  REMOVE_THEN "m" (MP_TAC o SPEC `P:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NF_EC_CONDUCTOR_EXPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `nf_ec_tate_kodaira k P (a1:A,a2,a3,a4,a6)`
    NMH_KODAIRA_COMPONENTS_POS) THEN
  ASM_CASES_TAC `nf_ec_good_at k P (a1:A,a2,a3,a4,a6)` THEN
  ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[LE_0];
    DISCH_TAC THEN DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
    UNDISCH_TAC
     `1 <= kodaira_components (nf_ec_tate_kodaira k P (a1:A,a2,a3,a4,a6))` THEN
    ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Tamagawa product.                                                     *)
(* ------------------------------------------------------------------------- *)

let NF_EC_TAMAGAWA_PRODUCT_INVARIANT = prove
 (`!k:A ring a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> nf_ec_tamagawa_product k (b1,b2,b3,b4,b6) =
            nf_ec_tamagawa_product k (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_ec_tamagawa_product] THEN
  MP_TAC(GEN `P:A->bool` (SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`;
    `a3:A`; `a4:A`; `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_EC_CONDUCTOR_EXPONENT_INVARIANT)) THEN
  MP_TAC(GEN `P:A->bool` (SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`;
    `a3:A`; `a4:A`; `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_EC_TAMAGAWA_INVARIANT)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let NF_EC_TAMAGAWA_PRODUCT_POS = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> 1 <= nf_ec_tamagawa_product k (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[nf_ec_tamagawa_product; ARITH_RULE `1 <= (n:num) <=> 0 < n`] THEN
  MATCH_MP_TAC NPRODUCT_POS_LT THEN CONJ_TAC THENL
   [MATCH_MP_TAC NF_EC_BAD_PRIMES_FINITE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[nf_ec_bad_primes; IN_ELIM_THM]] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `0 < (n:num) <=> 1 <= n`] THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NF_EC_TAMAGAWA_COMPONENTS) THEN
  ASM_SIMP_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nftamagawa_iface;;
type_invention_error := ellport_nftamagawa_tie;;
