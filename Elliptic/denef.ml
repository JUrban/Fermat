(* ========================================================================= *)
(* Denef's theorem (J. Denef, Diophantine sets over algebraic integer rings  *)
(* II, Trans. AMS 257, 1980): Z is diophantine over the ring of integers     *)
(* O_k of every totally real number field k, here CONDITIONAL on Denef's     *)
(* Lemma 10, that positivity at each real embedding is diophantine over      *)
(* O_k (nf_positivity_diophantine; DENEF_TOTALLY_REAL). Denef proves Lemma   *)
(* 10 with the Hasse-Minkowski theorem over k, which needs class field       *)
(* theory and is not available; DENEF_TOTALLY_REAL_HM takes it in that form  *)
(* (nf_hm_positivity) instead. With MRDP every set of natural numbers        *)
(* defined by a formula is then diophantine over O_k (MRDP_TOTALLY_REAL).    *)
(*                                                                           *)
(* The route is Denef's, with two changes. His condition (7) is dropped:     *)
(* Matiyasevich's lemma y_h^2 | y_m ==> y_h | m holds in every integral      *)
(* domain by the strong divisibility of the Pell sequences                   *)
(* (RPELL_MATIYASEVICH). His use of Kronecker's theorem is replaced by a     *)
(* pigeonhole argument (RPELL_GOOD_MULTIPLE).                                *)
(*                                                                           *)
(* Also diophantine sets under restriction of scalars along k -> l           *)
(* (NF_DIOPHANTINE_RESTRICT, NF_DIOPHANTINE_TRANSFER): Z diophantine over    *)
(* O_l implies Z diophantine over O_k (NF_INTEGERS_DIOPHANTINE_DESCENT),     *)
(* and with Shlapentokh's theorem DENEF_SHLAPENTOKH.                         *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nflocal.ml";;
needs "Elliptic/mrdp.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_denef_iface = !the_interface;;
let ellport_denef_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Pell sequences over a ring, totally real fields, the positivity           *)
(* hypotheses and Denef's conditions.                                        *)
(* ------------------------------------------------------------------------- *)

(* Pell sequences over a ring r: x_m + y_m sqrt(a^2 - 1) =                  *)
(* (a + sqrt(a^2 - 1))^m, as pairs (x_m,y_m).                               *)

let rpell = define
 `(rpell (r:A ring) a 0 = (ring_1 r,ring_0 r)) /\
  (rpell r a (SUC m) =
        (ring_add r (ring_mul r a (FST(rpell r a m)))
                    (ring_mul r (ring_sub r (ring_pow r a 2) (ring_1 r))
                                (SND(rpell r a m))),
         ring_add r (FST(rpell r a m)) (ring_mul r a (SND(rpell r a m)))))`;;

let rpellx = new_definition
 `rpellx (r:A ring) a m = FST(rpell r a m)`;;

let rpelly = new_definition
 `rpelly (r:A ring) a m = SND(rpell r a m)`;;

(* Totally real number fields: every complex embedding is real.             *)

let nf_totally_real = new_definition
 `nf_totally_real (k:A ring) <=>
        number_field k /\ real_embeddings k = complex_embeddings k`;;

let NF_TOTALLY_REAL_ALT = prove
 (`!k:A ring.
        nf_totally_real k <=>
        number_field k /\
        !g. g IN complex_embeddings k ==> g IN real_embeddings k`,
  REWRITE_TAC[nf_totally_real; EXTENSION; IN_REAL_EMBEDDINGS] THEN
  MESON_TAC[]);;

(* The hypothesis of the conditional theorem (Denef's Lemma 10): for every  *)
(* real embedding g, the elements of O_k positive at g form a diophantine   *)
(* set over O_k.                                                            *)

let nf_positivity_diophantine = new_definition
 `nf_positivity_diophantine (k:A ring) <=>
        !g. g IN real_embeddings k
            ==> diophantine (ring_of_integers k)
                 {y:1->A | y one IN ring_carrier(ring_of_integers k) /\
                           &0 < Re(g(y one))}`;;

(* The form in which Denef obtains it from the Hasse-Minkowski theorem: for *)
(* every real embedding g some c in O_k, positive at g, is such that every  *)
(* x in O_k positive at g satisfies x0^2 x = x1^2 + x2^2 + x3^2 + c x4^2    *)
(* with x0, ..., x4 in O_k and x0 <> 0.                                     *)

let nf_hm_positivity = new_definition
 `nf_hm_positivity (k:A ring) <=>
        !g. g IN real_embeddings k
            ==> ?c. c IN ring_carrier(ring_of_integers k) /\ &0 < Re(g c) /\
                    !x. x IN ring_carrier(ring_of_integers k) /\
                        &0 < Re(g x)
                        ==> ?x0 x1 x2 x3 x4.
                              x0 IN ring_carrier(ring_of_integers k) /\
                              x1 IN ring_carrier(ring_of_integers k) /\
                              x2 IN ring_carrier(ring_of_integers k) /\
                              x3 IN ring_carrier(ring_of_integers k) /\
                              x4 IN ring_carrier(ring_of_integers k) /\
                              ~(x0 = ring_0 k) /\
                              ring_mul k (ring_pow k x0 2) x =
                              ring_add k (ring_pow k x1 2)
                               (ring_add k (ring_pow k x2 2)
                                 (ring_add k (ring_pow k x3 2)
                                   (ring_mul k c (ring_pow k x4 2))))`;;

(* Denef's conditions (1)-(15) on xi (the Main Lemma of Denef 1980), with   *)
(* the parameter a and the distinguished embedding g1, without his         *)
(* condition (7) |g(z)| > 1/2, which the strong divisibility of the Pell    *)
(* sequences makes unnecessary. CARD(complex_embeddings k) is the degree.  *)

let denef_cond = new_definition
 `denef_cond (k:A ring) g1 a xi x y w z u v s t b <=>
        x IN ring_carrier(ring_of_integers k) /\
        y IN ring_carrier(ring_of_integers k) /\
        w IN ring_carrier(ring_of_integers k) /\
        z IN ring_carrier(ring_of_integers k) /\
        u IN ring_carrier(ring_of_integers k) /\
        v IN ring_carrier(ring_of_integers k) /\
        s IN ring_carrier(ring_of_integers k) /\
        t IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k) /\
        ring_sub k (ring_pow k x 2)
         (ring_mul k (ring_sub k (ring_pow k a 2) (ring_1 k))
                     (ring_pow k y 2)) = ring_1 k /\
        ring_sub k (ring_pow k w 2)
         (ring_mul k (ring_sub k (ring_pow k a 2) (ring_1 k))
                     (ring_pow k z 2)) = ring_1 k /\
        ring_sub k (ring_pow k u 2)
         (ring_mul k (ring_sub k (ring_pow k a 2) (ring_1 k))
                     (ring_pow k v 2)) = ring_1 k /\
        ring_sub k (ring_pow k s 2)
         (ring_mul k (ring_sub k (ring_pow k b 2) (ring_1 k))
                     (ring_pow k t 2)) = ring_1 k /\
        &2 pow (2 * CARD(complex_embeddings k)) < Re(g1 b) /\
        (!g. g IN complex_embeddings k /\ ~(g = g1)
             ==> abs(Re(g b)) < &1 / &2) /\
        (!g. g IN complex_embeddings k /\ ~(g = g1)
             ==> &1 / &2 < abs(Re(g u))) /\
        ~(v = ring_0 k) /\
        ring_divides (ring_of_integers k) (ring_pow k z 2) v /\
        ring_divides (ring_of_integers k) z (ring_sub k b (ring_1 k)) /\
        ring_divides (ring_of_integers k) u (ring_sub k b a) /\
        ring_divides (ring_of_integers k) u (ring_sub k s x) /\
        ring_divides (ring_of_integers k) z (ring_sub k t xi) /\
        ring_divides (ring_of_integers k)
         (ring_mul k
           (ring_pow k (ring_of_num k 2) (CARD(complex_embeddings k) + 1))
           (ring_mul k
             (ring_product k (0..CARD(complex_embeddings k) - 1)
               (\j. ring_pow k (ring_add k xi (ring_of_num k j))
                               (CARD(complex_embeddings k))))
             (ring_product k (0..CARD(complex_embeddings k) - 1)
               (\j. ring_pow k (ring_add k x (ring_of_num k j))
                               (CARD(complex_embeddings k))))))
         z`;;

(* ------------------------------------------------------------------------- *)
(* Pell sequences over a commutative ring: Denef's Lemma 1, strong           *)
(* divisibility and Matiyasevich's lemma.                                    *)
(* ------------------------------------------------------------------------- *)

let RPELL_CLAUSES = prove
 (`!r a:A.
        rpellx r a 0 = ring_1 r /\ rpelly r a 0 = ring_0 r /\
        (!m. rpellx r a (SUC m) =
             ring_add r (ring_mul r a (rpellx r a m))
                        (ring_mul r (ring_sub r (ring_pow r a 2) (ring_1 r))
                                    (rpelly r a m))) /\
        (!m. rpelly r a (SUC m) =
             ring_add r (rpellx r a m) (ring_mul r a (rpelly r a m)))`,
  REWRITE_TAC[rpellx; rpelly; rpell]);;

let RPELL_CARRIER = prove
 (`!r a:A m.
        a IN ring_carrier r
        ==> rpellx r a m IN ring_carrier r /\ rpelly r a m IN ring_carrier r`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[RPELL_CLAUSES; RING_0; RING_1] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN CONJ_TAC THEN RING_CARRIER_TAC);;

let RPELL_EQ = prove
 (`!r a:A m.
        a IN ring_carrier r
        ==> ring_sub r (ring_pow r (rpellx r a m) 2)
             (ring_mul r (ring_sub r (ring_pow r a 2) (ring_1 r))
                         (ring_pow r (rpelly r a m) 2)) = ring_1 r`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[RPELL_CLAUSES] THENL
   [RING_TAC;
    MP_TAC(ISPECL [`r:A ring`; `a:A`; `m:num`] RPELL_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN RING_TAC]);;

let RPELL_ADD = prove
 (`!r a:A m k.
        a IN ring_carrier r
        ==> rpellx r a (m + k) =
            ring_add r (ring_mul r (rpellx r a m) (rpellx r a k))
             (ring_mul r (ring_sub r (ring_pow r a 2) (ring_1 r))
                         (ring_mul r (rpelly r a m) (rpelly r a k))) /\
            rpelly r a (m + k) =
            ring_add r (ring_mul r (rpellx r a k) (rpelly r a m))
                       (ring_mul r (rpellx r a m) (rpelly r a k))`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `m:num`] RPELL_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES; RPELL_CLAUSES] THENL
   [RING_TAC;
    MP_TAC(ISPECL [`r:A ring`; `a:A`; `k:num`] RPELL_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN RING_TAC]);;

let RPELL_SUB = prove
 (`!r a:A m k.
        a IN ring_carrier r /\ k <= m
        ==> rpellx r a (m - k) =
            ring_sub r (ring_mul r (rpellx r a m) (rpellx r a k))
             (ring_mul r (ring_sub r (ring_pow r a 2) (ring_1 r))
                         (ring_mul r (rpelly r a m) (rpelly r a k))) /\
            rpelly r a (m - k) =
            ring_sub r (ring_mul r (rpellx r a k) (rpelly r a m))
                       (ring_mul r (rpellx r a m) (rpelly r a k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `m - k:num`; `k:num`] RPELL_ADD) THEN
  ASM_SIMP_TAC[SUB_ADD] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `k:num`] RPELL_EQ) THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `k:num`] RPELL_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `m - k:num`] RPELL_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Divisibility by an explicit cofactor w, checked by RING_TAC from the      *)
(* equations among the assumptions.                                          *)
(* ------------------------------------------------------------------------- *)

let SPS_DIVIDES_TAC w =
  REWRITE_TAC[ring_divides] THEN
  REPEAT(CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC]) THEN
  EXISTS_TAC w THEN CONJ_TAC THENL [RING_CARRIER_TAC; RING_TAC];;

let RPELL_Y_DIVIDES = prove
 (`!r a:A h m.
        a IN ring_carrier r /\ (h:num) divides m
        ==> ring_divides r (rpelly r a h) (rpelly r a m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `q:num` SUBST1_TAC)) THEN
  SPEC_TAC(`q:num`,`q:num`) THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[MULT_CLAUSES; RPELL_CLAUSES; RING_DIVIDES_0; RPELL_CARRIER;
               RPELL_ADD] THEN
  MATCH_MP_TAC RING_DIVIDES_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC RING_DIVIDES_LMUL THEN
  ASM_SIMP_TAC[RPELL_CARRIER; RING_DIVIDES_REFL]);;

let SPS_X_STEP = prove
 (`!r p q d X Y z:A.
        p IN ring_carrier r /\ q IN ring_carrier r /\ d IN ring_carrier r /\
        X IN ring_carrier r /\ Y IN ring_carrier r /\ z IN ring_carrier r /\
        ring_divides r (ring_pow r q 2) (ring_sub r X z) /\
        ring_divides r q Y
        ==> ring_divides r (ring_pow r q 2)
             (ring_sub r (ring_add r (ring_mul r p X)
                                     (ring_mul r d (ring_mul r q Y)))
                         (ring_mul r p z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_divides] THEN STRIP_TAC THEN
  SPS_DIVIDES_TAC `ring_add r (ring_mul r p x) (ring_mul r d x'):A`);;

let SPS_X_MUL_CONG = prove
 (`!r a:A h k.
        a IN ring_carrier r
        ==> ring_divides r (ring_pow r (rpelly r a h) 2)
             (ring_sub r (rpellx r a (h * k)) (ring_pow r (rpellx r a h) k))`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `h:num` THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `h:num`] RPELL_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[MULT_CLAUSES; RPELL_CLAUSES; ring_pow; RING_SUB_REFL;
                 RING_1; RING_DIVIDES_0; RING_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MULT_CLAUSES; RPELL_ADD; ring_pow] THEN
  MATCH_MP_TAC SPS_X_STEP THEN
  ASM_SIMP_TAC[RPELL_CARRIER; RING_POW; RING_SUB; RING_1] THEN
  MATCH_MP_TAC RPELL_Y_DIVIDES THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUMBER_RULE);;

let SPS_Y_STEP = prove
 (`!r p q n X Y z:A.
        p IN ring_carrier r /\ q IN ring_carrier r /\ n IN ring_carrier r /\
        X IN ring_carrier r /\ Y IN ring_carrier r /\ z IN ring_carrier r /\
        ring_divides r (ring_pow r q 3)
         (ring_sub r Y (ring_mul r n (ring_mul r z q))) /\
        ring_divides r (ring_pow r q 2) (ring_sub r X (ring_mul r p z))
        ==> ring_divides r (ring_pow r q 3)
             (ring_sub r (ring_add r (ring_mul r p Y) (ring_mul r X q))
               (ring_mul r (ring_add r n (ring_1 r))
                           (ring_mul r (ring_mul r p z) q)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_divides] THEN STRIP_TAC THEN
  SPS_DIVIDES_TAC `ring_add r (ring_mul r p x) x':A`);;

let SPS_Y_CUBE_SUC = prove
 (`!r a:A h k.
        a IN ring_carrier r
        ==> ring_divides r (ring_pow r (rpelly r a h) 3)
             (ring_sub r (rpelly r a (h * SUC k))
               (ring_mul r (ring_of_num r (SUC k))
                 (ring_mul r (ring_pow r (rpellx r a h) k)
                             (rpelly r a h))))`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `h:num` THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `h:num`] RPELL_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[GSYM ONE; MULT_CLAUSES; ADD_CLAUSES; ring_pow;
                RING_OF_NUM_1] THEN
    SPS_DIVIDES_TAC `ring_0 r:A`;
    ALL_TAC] THEN
  SUBST1_TAC(ARITH_RULE `h * SUC(SUC k) = h * SUC k + h`) THEN
  ASM_SIMP_TAC[RPELL_ADD] THEN
  ONCE_REWRITE_TAC[ring_of_num] THEN REWRITE_TAC[CONJUNCT2 ring_pow] THEN
  MATCH_MP_TAC SPS_Y_STEP THEN
  ASM_SIMP_TAC[RPELL_CARRIER; RING_POW; RING_OF_NUM] THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `h:num`; `SUC k`] SPS_X_MUL_CONG) THEN
  ASM_REWRITE_TAC[ring_pow]);;

let RPELL_Y_CUBE = prove
 (`!r a:A h k.
        a IN ring_carrier r
        ==> ring_divides r (ring_pow r (rpelly r a h) 3)
             (ring_sub r (rpelly r a (h * k))
               (ring_mul r (ring_of_num r k)
                 (ring_mul r (ring_pow r (rpellx r a h) (k - 1))
                             (rpelly r a h))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  STRUCT_CASES_TAC(SPEC `k:num` num_CASES) THEN
  ASM_SIMP_TAC[SPS_Y_CUBE_SUC; SUC_SUB1] THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `h:num`] RPELL_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[MULT_CLAUSES; RPELL_CLAUSES; RING_OF_NUM_0; SUB_0; ring_pow] THEN
  SPS_DIVIDES_TAC `ring_0 r:A`);;

let SPS_LINEAR_STEP = prove
 (`!r a p q n:A.
        a IN ring_carrier r /\ p IN ring_carrier r /\
        q IN ring_carrier r /\ n IN ring_carrier r /\
        ring_divides r (ring_sub r a (ring_1 r)) (ring_sub r p (ring_1 r)) /\
        ring_divides r (ring_sub r a (ring_1 r)) (ring_sub r q n)
        ==> ring_divides r (ring_sub r a (ring_1 r))
             (ring_sub r
               (ring_add r (ring_mul r a p)
                 (ring_mul r (ring_sub r (ring_pow r a 2) (ring_1 r)) q))
               (ring_1 r)) /\
            ring_divides r (ring_sub r a (ring_1 r))
             (ring_sub r (ring_add r p (ring_mul r a q))
                         (ring_add r n (ring_1 r)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_divides] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [SPS_DIVIDES_TAC
     `ring_add r (ring_mul r a x)
       (ring_add r (ring_1 r) (ring_mul r (ring_add r a (ring_1 r)) q)):A`;
    SPS_DIVIDES_TAC `ring_add r x (ring_add r q x'):A`]);;

let SPS_RPELL_LINEAR = prove
 (`!r a:A m.
        a IN ring_carrier r
        ==> ring_divides r (ring_sub r a (ring_1 r))
             (ring_sub r (rpellx r a m) (ring_1 r)) /\
            ring_divides r (ring_sub r a (ring_1 r))
             (ring_sub r (rpelly r a m) (ring_of_num r m))`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[RPELL_CLAUSES; ring_of_num] THENL
   [ASM_SIMP_TAC[RING_SUB_REFL; RING_0; RING_1; RING_DIVIDES_0; RING_SUB];
    MATCH_MP_TAC SPS_LINEAR_STEP THEN
    ASM_SIMP_TAC[RPELL_CARRIER; RING_OF_NUM]]);;

let RPELL_Y_LINEAR = prove
 (`!r a:A m.
        a IN ring_carrier r
        ==> ring_divides r (ring_sub r a (ring_1 r))
             (ring_sub r (rpelly r a m) (ring_of_num r m))`,
  SIMP_TAC[SPS_RPELL_LINEAR]);;

let SPS_CONG_STEP = prove
 (`!r a b c p q p' q':A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        p IN ring_carrier r /\ q IN ring_carrier r /\
        p' IN ring_carrier r /\ q' IN ring_carrier r /\
        ring_divides r c (ring_sub r a b) /\
        ring_divides r c (ring_sub r p p') /\
        ring_divides r c (ring_sub r q q')
        ==> ring_divides r c
             (ring_sub r
               (ring_add r (ring_mul r a p)
                 (ring_mul r (ring_sub r (ring_pow r a 2) (ring_1 r)) q))
               (ring_add r (ring_mul r b p')
                 (ring_mul r (ring_sub r (ring_pow r b 2) (ring_1 r))
                             q'))) /\
            ring_divides r c
             (ring_sub r (ring_add r p (ring_mul r a q))
                         (ring_add r p' (ring_mul r b q')))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_divides] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [SPS_DIVIDES_TAC
     `ring_add r (ring_mul r a x')
       (ring_add r (ring_mul r x p')
         (ring_add r
           (ring_mul r (ring_sub r (ring_pow r a 2) (ring_1 r)) x'')
           (ring_mul r (ring_add r a b) (ring_mul r x q')))):A`;
    SPS_DIVIDES_TAC
     `ring_add r x' (ring_add r (ring_mul r a x'') (ring_mul r x q')):A`]);;

let RPELL_CONG = prove
 (`!r a b c:A m.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        ring_divides r c (ring_sub r a b)
        ==> ring_divides r c (ring_sub r (rpellx r a m) (rpellx r b m)) /\
            ring_divides r c (ring_sub r (rpelly r a m) (rpelly r b m))`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[RPELL_CLAUSES] THENL
   [ASM_SIMP_TAC[RING_SUB_REFL; RING_0; RING_1; RING_DIVIDES_0];
    MATCH_MP_TAC SPS_CONG_STEP THEN ASM_SIMP_TAC[RPELL_CARRIER]]);;

let RPELL_X_REFLECT = prove
 (`!r a:A m j.
        a IN ring_carrier r
        ==> ring_divides r (rpellx r a m)
             (ring_add r (rpellx r a (2 * m + j)) (rpellx r a j)) /\
            (j <= 2 * m
             ==> ring_divides r (rpellx r a m)
                  (ring_add r (rpellx r a (2 * m - j)) (rpellx r a j)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `m:num`] RPELL_EQ) THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `m:num`] RPELL_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `j:num`] RPELL_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[RPELL_ADD; MULT_2] THEN
    SPS_DIVIDES_TAC
     `ring_mul r (ring_of_num r 2)
       (ring_add r (ring_mul r (rpellx r a m) (rpellx r a j))
         (ring_mul r (ring_sub r (ring_pow r a 2) (ring_1 r))
           (ring_mul r (rpelly r a m) (rpelly r a j)))):A`;
    ASM_SIMP_TAC[RPELL_SUB] THEN ASM_SIMP_TAC[RPELL_ADD; MULT_2] THEN
    SPS_DIVIDES_TAC
     `ring_mul r (ring_of_num r 2)
       (ring_sub r (ring_mul r (rpellx r a m) (rpellx r a j))
         (ring_mul r (ring_sub r (ring_pow r a 2) (ring_1 r))
           (ring_mul r (rpelly r a m) (rpelly r a j)))):A`]);;

(* ------------------------------------------------------------------------- *)
(* Strong divisibility: y_gcd(h,m) is a combination of y_h and y_m, by the   *)
(* subtractive Euclidean algorithm and RPELL_SUB.                            *)
(* ------------------------------------------------------------------------- *)

let SPS_Y_GCD_COMB = prove
 (`!r a:A h m.
        a IN ring_carrier r
        ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                  rpelly r a (gcd(h,m)) =
                  ring_add r (ring_mul r p (rpelly r a h))
                             (ring_mul r q (rpelly r a m))`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n h m. h + m = n
            ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                      rpelly r a (gcd(h,m)) =
                      ring_add r (ring_mul r p (rpelly r a h))
                                 (ring_mul r q (rpelly r a m)):A`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`h:num`; `m:num`] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `h:num`] RPELL_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `m:num`] RPELL_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `h:num = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[GCD_0; RPELL_CLAUSES] THEN
    MAP_EVERY EXISTS_TAC [`ring_0 r:A`; `ring_1 r:A`] THEN
    REWRITE_TAC[RING_0; RING_1] THEN RING_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `m:num = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[GCD_0; RPELL_CLAUSES] THEN
    MAP_EVERY EXISTS_TAC [`ring_1 r:A`; `ring_0 r:A`] THEN
    REWRITE_TAC[RING_0; RING_1] THEN RING_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `h:num <= m` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`h:num`; `m - h:num`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GCD_SUB; RPELL_SUB] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A` (X_CHOOSE_THEN `q:A`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_sub r p (ring_mul r q (rpellx r a m)):A`;
      `ring_mul r q (rpellx r a h):A`] THEN
    REPEAT CONJ_TAC THENL [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `m:num <= h` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `h:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`h - m:num`; `m:num`]) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GCD_SUB; RPELL_SUB] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A` (X_CHOOSE_THEN `q:A`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul r p (rpellx r a m):A`;
    `ring_sub r q (ring_mul r p (rpellx r a h)):A`] THEN
  REPEAT CONJ_TAC THENL [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_TAC]);;

let RPELL_STRONG_DIVIDES = prove
 (`!r a:A h m.
        a IN ring_carrier r /\
        ring_divides r (rpelly r a h) (rpelly r a m)
        ==> ring_divides r (rpelly r a h) (rpelly r a (gcd(h,m)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `h:num`; `m:num`] SPS_Y_GCD_COMB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A` (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_DIVIDES_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC RING_DIVIDES_LMUL THEN
  ASM_SIMP_TAC[RING_DIVIDES_REFL; RPELL_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Matiyasevich's lemma, in any integral domain.                             *)
(* ------------------------------------------------------------------------- *)

let SPS_DIVIDES_BEZOUT_POW = prove
 (`!r x y z u v:A n.
        x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r /\
        u IN ring_carrier r /\ v IN ring_carrier r /\
        ring_add r (ring_mul r u x) (ring_mul r v y) = ring_1 r /\
        ring_divides r y (ring_mul r z (ring_pow r x n))
        ==> ring_divides r y z`,
  REPLICATE_TAC 6 GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ring_pow] THEN MESON_TAC[RING_MUL_RID]; ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_pow r (x:A) n IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r z (ring_pow r x n):A =
    ring_add r (ring_mul r u (ring_mul r z (ring_pow r x (SUC n))))
               (ring_mul r (ring_mul r v (ring_mul r z (ring_pow r x n))) y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_pow] THEN RING_TAC; ALL_TAC] THEN
  MATCH_MP_TAC RING_DIVIDES_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC RING_DIVIDES_LMUL THEN
  ASM_SIMP_TAC[RING_DIVIDES_REFL; RING_MUL]);;

let RPELL_MATIYASEVICH = prove
 (`!r a:A h m.
        integral_domain r /\ a IN ring_carrier r /\
        ~(rpelly r a h = ring_0 r) /\
        ring_divides r (ring_pow r (rpelly r a h) 2) (rpelly r a m)
        ==> ring_divides r (rpelly r a h) (ring_of_num r m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `h:num`] RPELL_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_divides r (rpelly r (a:A) h) (rpelly r a m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_DIVIDES_TRANS THEN
    EXISTS_TAC `ring_pow r (rpelly r a h) 2:A` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_POW_2; RING_DIVIDES_RMUL; RING_DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `h:num`; `m:num`]
    RPELL_STRONG_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`h:num`; `m:num`] GCD) THEN
  SPEC_TAC(`gcd(h:num,m)`,`g:num`) THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o REWRITE_RULE[divides]))
   (K ALL_TAC)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_divides r (rpelly r (a:A) g) (rpelly r a h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RPELL_Y_DIVIDES THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `g:num`] RPELL_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(rpelly r a g:A = ring_0 r)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_divides r (rpelly r (a:A) g) (rpelly r a h)` THEN
    ASM_REWRITE_TAC[RING_DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides r (rpelly r (a:A) g) (ring_of_num r k)`
  ASSUME_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RING_DIVIDES_TRANS THEN EXISTS_TAC `rpelly r a g:A` THEN
    ASM_REWRITE_TAC[RING_OF_NUM_MUL] THEN
    MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_REWRITE_TAC[RING_OF_NUM]] THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `g:num`; `k:num`] RPELL_Y_CUBE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_divides r (ring_pow r (rpelly r (a:A) g) 2) (rpelly r a (g * k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_DIVIDES_TRANS THEN
    EXISTS_TAC `ring_pow r (rpelly r a h) 2:A` THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_POW_2; RING_DIVIDES_MUL2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `g * k:num`] RPELL_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_pow r (rpellx r (a:A) g) (k - 1) IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides r (ring_pow r (rpelly r (a:A) g) 2)
     (ring_mul r (ring_mul r (ring_of_num r k)
                   (ring_pow r (rpellx r a g) (k - 1))) (rpelly r a g))`
  MP_TAC THENL
   [SUBGOAL_THEN
     `ring_mul r (ring_mul r (ring_of_num r k)
                   (ring_pow r (rpellx r a g) (k - 1))) (rpelly r a g):A =
      ring_sub r (rpelly r a (g * k))
       (ring_sub r (rpelly r a (g * k))
         (ring_mul r (ring_of_num r k)
           (ring_mul r (ring_pow r (rpellx r a g) (k - 1))
                       (rpelly r a g))))`
    SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_DIVIDES_TRANS THEN
    EXISTS_TAC `ring_pow r (rpelly r a g) 3:A` THEN ASM_REWRITE_TAC[] THEN
    SPS_DIVIDES_TAC `rpelly r a g:A`;
    ASM_SIMP_TAC[RING_POW_2; INTEGRAL_DOMAIN_DIVIDES_RMUL2; RING_MUL;
                 RING_OF_NUM] THEN
    DISCH_TAC THEN MATCH_MP_TAC SPS_DIVIDES_BEZOUT_POW THEN
    MAP_EVERY EXISTS_TAC
     [`rpellx r a g:A`; `rpellx r a g:A`;
      `ring_neg r (ring_mul r (ring_sub r (ring_pow r a 2) (ring_1 r))
                              (rpelly r a g)):A`; `(k:num) - 1`] THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `a:A`; `g:num`] RPELL_EQ) THEN
    ASM_REWRITE_TAC[] THEN RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Pell sequences at the complex embeddings: closed forms and the            *)
(* estimates of Denef's Lemma 2.                                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Rings of integers and ring homomorphisms.                                 *)
(* ------------------------------------------------------------------------- *)

let RPELL_RING_OF_INTEGERS = prove
 (`!k:A ring a m.
        rpellx (ring_of_integers k) a m = rpellx k a m /\
        rpelly (ring_of_integers k) a m = rpelly k a m`,
  SUBGOAL_THEN
   `!k:A ring a m. rpell (ring_of_integers k) a m = rpell k a m`
   (fun th -> REWRITE_TAC[rpellx; rpelly; th]) THEN
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[rpell; RING_OF_INTEGERS]);;

let RPELL_INTEGRAL = prove
 (`!k:A ring a m.
        number_field k /\ a IN ring_carrier(ring_of_integers k)
        ==> rpellx k a m IN ring_carrier(ring_of_integers k) /\
            rpelly k a m IN ring_carrier(ring_of_integers k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `a:A`; `m:num`]
    RPELL_CARRIER) THEN
  ASM_REWRITE_TAC[RPELL_RING_OF_INTEGERS]);;

let SEB_RPELL_HOMOMORPHISM = prove
 (`!r r' (h:A->B) a m.
        ring_homomorphism(r,r') h /\ a IN ring_carrier r
        ==> h(rpellx r a m) = rpellx r' (h a) m /\
            h(rpelly r a m) = rpelly r' (h a) m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h") ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`] RPELL_CARRIER) THEN
  ASM_REWRITE_TAC[rpellx; rpelly] THEN DISCH_TAC THEN
  USE_THEN "h" (fun hth ->
    SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THEN
    REWRITE_TAC[rpell] THENL
     [REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 hth;
                  MATCH_MP RING_HOMOMORPHISM_1 hth];
      FIRST_X_ASSUM(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
      CONJ_TAC THEN RING_HOMOMORPHISM_IMAGE_TAC hth []]));;

let RPELL_EMBEDDING = prove
 (`!k:A ring g a m.
        g IN complex_embeddings k /\ a IN ring_carrier k
        ==> g(rpellx k a m) = rpellx complex_ring (g a) m /\
            g(rpelly k a m) = rpelly complex_ring (g a) m`,
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SEB_RPELL_HOMOMORPHISM THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Over the complex numbers: real values for a real parameter, and           *)
(* (a + i b)^m = x_m + i b y_m when b^2 = 1 - a^2.                           *)
(* ------------------------------------------------------------------------- *)

let SEB_RPELL_COMPLEX_CLAUSES = prove
 (`!a m. rpellx complex_ring a 0 = Cx(&1) /\
         rpelly complex_ring a 0 = Cx(&0) /\
         rpellx complex_ring a (SUC m) =
         a * rpellx complex_ring a m +
         (a pow 2 - Cx(&1)) * rpelly complex_ring a m /\
         rpelly complex_ring a (SUC m) =
         rpellx complex_ring a m + a * rpelly complex_ring a m`,
  REWRITE_TAC[rpellx; rpelly; rpell; ring_sub; COMPLEX_RING_CLAUSES;
              COMPLEX_RING_POW; GSYM complex_sub]);;

let SEB_RPELL_COMPLEX_REAL = prove
 (`!a m. real a
         ==> real(rpellx complex_ring a m) /\
             real(rpelly complex_ring a m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[SEB_RPELL_COMPLEX_CLAUSES; REAL_CX] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST[CONJ_TAC; MATCH_ACCEPT_TAC REAL_CX; FIRST_ASSUM ACCEPT_TAC;
               MATCH_MP_TAC REAL_ADD; MATCH_MP_TAC REAL_SUB;
               MATCH_MP_TAC REAL_MUL; MATCH_MP_TAC REAL_POW]));;

let SEB_RPELL_COMPLEX_POW = prove
 (`!a b m.
        b pow 2 = Cx(&1) - a pow 2
        ==> (a + ii * b) pow m =
            rpellx complex_ring a m + ii * b * rpelly complex_ring a m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[SEB_RPELL_COMPLEX_CLAUSES; complex_pow] THENL
   [CONV_TAC COMPLEX_RING;
    MP_TAC COMPLEX_POW_II_2 THEN
    UNDISCH_TAC `b pow 2 = Cx(&1) - a pow 2` THEN CONV_TAC COMPLEX_RING]);;

let RPELL_COMPLEX_SMALL = prove
 (`!alpha m.
        abs alpha < &1
        ==> rpellx complex_ring (Cx alpha) m =
            Cx(Re((Cx alpha + ii * Cx(sqrt(&1 - alpha pow 2))) pow m)) /\
            rpelly complex_ring (Cx alpha) m * Cx(sqrt(&1 - alpha pow 2)) =
            Cx(Im((Cx alpha + ii * Cx(sqrt(&1 - alpha pow 2))) pow m))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Cx alpha`; `Cx(sqrt(&1 - alpha pow 2))`; `m:num`]
    SEB_RPELL_COMPLEX_POW) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM CX_POW; GSYM CX_SUB; CX_INJ] THEN
    MATCH_MP_TAC SQRT_POW_2 THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    ASM_REWRITE_TAC[REAL_SUB_LT; ABS_SQUARE_LT_1];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`Cx alpha`; `m:num`] SEB_RPELL_COMPLEX_REAL) THEN
  REWRITE_TAC[REAL_CX; REAL_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:real` SUBST1_TAC)
                             (X_CHOOSE_THEN `y:real` SUBST1_TAC)) THEN
  REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II;
              GSYM CX_MUL; CX_INJ] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The closed form for alpha > 1 and the estimates of Denef's Lemma 2.       *)
(* ------------------------------------------------------------------------- *)

let RPELL_COMPLEX_LARGE = prove
 (`!alpha m.
        &1 < alpha
        ==> rpellx complex_ring (Cx alpha) m =
            Cx(((alpha + sqrt(alpha pow 2 - &1)) pow m +
                inv(alpha + sqrt(alpha pow 2 - &1)) pow m) / &2) /\
            rpelly complex_ring (Cx alpha) m =
            Cx(((alpha + sqrt(alpha pow 2 - &1)) pow m -
                inv(alpha + sqrt(alpha pow 2 - &1)) pow m) /
               (&2 * sqrt(alpha pow 2 - &1)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < alpha pow 2 - &1` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_SUB_LT] THEN MATCH_MP_TAC REAL_POW_LT_1 THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `s = sqrt(alpha pow 2 - &1)` THEN
  SUBGOAL_THEN `&0 < s /\ s pow 2 = alpha pow 2 - &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `inv(alpha + s) = alpha - s` SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_MUL_RINV_UNIQ THEN
    UNDISCH_TAC `s pow 2 = alpha pow 2 - &1` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[SEB_RPELL_COMPLEX_CLAUSES; real_pow] THENL
   [REWRITE_TAC[CX_INJ; REAL_SUB_REFL; real_div; REAL_MUL_LZERO] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; GSYM CX_SUB; GSYM CX_ADD;
                CX_INJ] THEN
    SPEC_TAC(`(alpha + s) pow m`,`p:real`) THEN
    SPEC_TAC(`(alpha - s) pow m`,`q:real`) THEN REPEAT GEN_TAC THEN
    SUBGOAL_THEN `~(s = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `s pow 2 = alpha pow 2 - &1` THEN CONV_TAC REAL_FIELD]);;

let SEB_REAL_LT_DIV_CROSS = prove
 (`!a b c d. &0 < b /\ &0 < d ==> (a / b < c / d <=> a * d < c * b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a / b`; `c / d`; `b * d`] REAL_LT_RMUL_EQ) THEN
  ASM_SIMP_TAC[REAL_LT_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(REAL_ARITH
   `x:real = x' /\ y = y' ==> (x < y <=> x' < y')`) THEN
  CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD);;

let RPELL_LARGE_BOUNDS = prove
 (`!alpha eps m.
        &2 < alpha /\ eps = alpha + sqrt(alpha pow 2 - &1) /\ 1 <= m
        ==> alpha < eps /\ eps < &2 * alpha /\
            eps pow m / &2 < Re(rpellx complex_ring (Cx alpha) m) /\
            Re(rpellx complex_ring (Cx alpha) m) < eps pow m /\
            eps pow m / (&4 * alpha) < Re(rpelly complex_ring (Cx alpha) m) /\
            Re(rpelly complex_ring (Cx alpha) m) < eps pow m / alpha`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`alpha:real`; `m:num`] RPELL_COMPLEX_LARGE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REWRITE_TAC[RE_CX] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN `&4 < alpha pow 2` ASSUME_TAC THENL
   [MP_TAC(SPECL [`2`; `&2`; `alpha:real`] REAL_POW_LT2) THEN
    REWRITE_TAC[ARITH_EQ] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `s = sqrt(alpha pow 2 - &1)` THEN
  SUBGOAL_THEN `&0 < s /\ s pow 2 = alpha pow 2 - &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT; MATCH_MP_TAC SQRT_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `s < alpha /\ alpha < &2 * s` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:real`; `alpha:real`] REAL_LT_SQUARE_ABS) THEN
    MP_TAC(SPECL [`alpha:real`; `&2 * s`] REAL_LT_SQUARE_ABS) THEN
    REWRITE_TAC[REAL_POW_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 < (alpha + s) pow m` ASSUME_TAC THENL
   [MP_TAC(SPECL [`1`; `m:num`; `alpha + s`] REAL_POW_MONO) THEN
    ASM_REWRITE_TAC[REAL_POW_1] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv(alpha + s) pow m /\ inv(alpha + s) pow m < &1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < inv(alpha + s) /\ inv(alpha + s) < &1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_INV; MATCH_MP_TAC REAL_INV_LT_1] THEN
      ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_POW_LT] THEN MATCH_MP_TAC REAL_POW_1_LT THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `p = (alpha + s) pow m` THEN
  ABBREV_TAC `q = inv(alpha + s) pow m` THEN
  SUBGOAL_THEN `&0 < alpha /\ &0 < &4 * alpha /\ &0 < &2 * s /\ &0 < p`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[SEB_REAL_LT_DIV_CROSS] THEN
  MP_TAC(SPECL [`p:real`; `s:real`; `alpha:real`] REAL_LT_LMUL) THEN
  MP_TAC(SPECL [`p:real`; `alpha:real`; `&2 * s`] REAL_LT_LMUL) THEN
  MP_TAC(SPECL [`&2 * q`; `p:real`; `alpha:real`] REAL_LT_RMUL) THEN
  MP_TAC(SPECL [`q:real`; `alpha:real`] REAL_LT_MUL) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The estimates for |alpha| < 1/2: zeta^m lies on the unit circle.          *)
(* ------------------------------------------------------------------------- *)

let SEB_ZETA_NORM = prove
 (`!alpha m.
        abs alpha < &1
        ==> norm((Cx alpha + ii * Cx(sqrt(&1 - alpha pow 2))) pow m) = &1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_POW; complex_norm; RE_ADD; IM_ADD; RE_CX;
              IM_CX; RE_MUL_II; IM_MUL_II; REAL_NEG_0; REAL_ADD_RID;
              REAL_ADD_LID] THEN
  SUBGOAL_THEN `sqrt(&1 - alpha pow 2) pow 2 = &1 - alpha pow 2`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    ASM_REWRITE_TAC[REAL_SUB_LT; ABS_SQUARE_LT_1];
    REWRITE_TAC[REAL_ARITH `a + (&1 - a) = &1`; SQRT_1; REAL_POW_ONE]]);;

let RPELL_SMALL_BOUNDS = prove
 (`!alpha m.
        abs alpha < &1 / &2
        ==> abs(Re(rpellx complex_ring (Cx alpha) m)) <= &1 /\
            abs(Re(rpelly complex_ring (Cx alpha) m)) < &2 /\
            Im(rpellx complex_ring (Cx alpha) m) = &0 /\
            Im(rpelly complex_ring (Cx alpha) m) = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`alpha:real`; `m:num`] RPELL_COMPLEX_SMALL) THEN
  MP_TAC(SPECL [`alpha:real`; `m:num`] SEB_ZETA_NORM) THEN
  SUBGOAL_THEN `abs alpha < &1` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &2 < sqrt(&1 - alpha pow 2)` MP_TAC THENL
   [SUBGOAL_THEN `alpha pow 2 < (&1 / &2) pow 2` MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_LT_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_TAC THEN
    MP_TAC(SPECL [`&1 / &2`; `sqrt(&1 - alpha pow 2)`]
      REAL_LT_SQUARE_ABS) THEN
    MP_TAC(SPEC `&1 - alpha pow 2` SQRT_POS_LE) THEN
    MP_TAC(SPEC `&1 - alpha pow 2` SQRT_POW_2) THEN
    REPEAT(ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC]) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`sqrt(&1 - alpha pow 2)`,`beta:real`) THEN GEN_TAC THEN
  SPEC_TAC(`(Cx alpha + ii * Cx beta) pow m`,`z:complex`) THEN GEN_TAC THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Cx alpha`; `m:num`] SEB_RPELL_COMPLEX_REAL) THEN
  REWRITE_TAC[REAL_CX; REAL_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:real` SUBST1_TAC)
                             (X_CHOOSE_THEN `y:real` SUBST1_TAC)) THEN
  REWRITE_TAC[RE_CX; IM_CX; GSYM CX_MUL; CX_INJ] THEN STRIP_TAC THEN
  MP_TAC(SPEC `z:complex` COMPLEX_NORM_GE_RE_IM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < beta` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs y * beta < &2 * beta` MP_TAC THENL
   [SUBGOAL_THEN `abs y * beta = abs(Im z)` SUBST1_TAC THENL
     [UNDISCH_TAC `y * beta = Im z` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[REAL_ABS_MUL] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ASM_SIMP_TAC[REAL_LT_RMUL_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* |g(x_m)| < 1 at an embedding g with |g(a)| < 1 when g1(a) > 1: otherwise  *)
(* zeta^m is real, so g(y_m) = 0, y_m = 0 and g1(y_m) = 0, while g1(y_m) > 0 *)
(* by the closed form.                                                       *)
(* ------------------------------------------------------------------------- *)

let SEB_RPELL_LARGE_Y_POS = prove
 (`!alpha m.
        &1 < alpha /\ 1 <= m
        ==> &0 < Re(rpelly complex_ring (Cx alpha) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RPELL_COMPLEX_LARGE; RE_CX] THEN
  ABBREV_TAC `s = sqrt(alpha pow 2 - &1)` THEN
  SUBGOAL_THEN `&0 < s` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC SQRT_POS_LT THEN
    REWRITE_TAC[REAL_SUB_LT] THEN MATCH_MP_TAC REAL_POW_LT_1 THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_DIV THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  REWRITE_TAC[REAL_SUB_LT] THEN MATCH_MP_TAC REAL_LT_TRANS THEN
  EXISTS_TAC `&1` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_1_LT THEN
    SUBGOAL_THEN `&0 < inv(alpha + s) /\ inv(alpha + s) < &1`
    MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_INV; MATCH_MP_TAC REAL_INV_LT_1] THEN
      ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN TRY(MATCH_MP_TAC REAL_LT_IMP_LE) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    MATCH_MP_TAC REAL_POW_LT_1 THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC]]);;

let RPELL_SMALL_CONJUGATE_LT1 = prove
 (`!k:A ring g1 g a m.
        number_field k /\ g1 IN complex_embeddings k /\
        g IN complex_embeddings k /\ a IN ring_carrier k /\
        real(g1 a) /\ &1 < Re(g1 a) /\ real(g a) /\ abs(Re(g a)) < &1 /\
        1 <= m
        ==> abs(Re(g(rpellx k a m))) < &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `g(a:A) = Cx(Re(g a)) /\ g1(a:A) = Cx(Re(g1 a))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[REAL]; ALL_TAC] THEN
  ABBREV_TAC `alpha = Re(g(a:A))` THEN
  ABBREV_TAC `alpha1 = Re(g1(a:A))` THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `a:A`; `m:num`]
    RPELL_EMBEDDING) THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`; `m:num`]
    RPELL_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  MP_TAC(SPECL [`alpha:real`; `m:num`] RPELL_COMPLEX_SMALL) THEN
  MP_TAC(SPECL [`alpha:real`; `m:num`] SEB_ZETA_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < sqrt(&1 - alpha pow 2)` MP_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN
    ASM_REWRITE_TAC[REAL_SUB_LT; ABS_SQUARE_LT_1];
    ALL_TAC] THEN
  SPEC_TAC(`sqrt(&1 - alpha pow 2)`,`beta:real`) THEN GEN_TAC THEN
  SPEC_TAC(`(Cx alpha + ii * Cx beta) pow m`,`z:complex`) THEN GEN_TAC THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  REWRITE_TAC[RE_CX; GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `Im z = &0` ASSUME_TAC THENL
   [MP_TAC(SPEC `z:complex` (GEN_ALL COMPLEX_SQNORM)) THEN
    MP_TAC(SPEC `z:complex` COMPLEX_NORM_GE_RE_IM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `Re z = &1 \/ Re z = -- &1` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC)] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[REAL_ARITH `&1 = &1 + x <=> x = &0`; REAL_POW_EQ_0;
                ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(beta = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `rpelly complex_ring (Cx alpha) m = Cx(&0)` ASSUME_TAC THENL
   [UNDISCH_TAC `rpelly complex_ring (Cx alpha) m * Cx beta = Cx(Im z)` THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `rpelly k (a:A) m = ring_0 k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `rpelly k (a:A) m`]
      NFHT_EMBEDDING_EQ_0) THEN
    ASM_SIMP_TAC[RPELL_CARRIER];
    ALL_TAC] THEN
  MP_TAC(SPECL [`alpha1:real`; `m:num`] SEB_RPELL_LARGE_Y_POS) THEN
  UNDISCH_TAC
   `(g1:A->complex)(rpelly k a m) = rpelly complex_ring (Cx alpha1) m` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`] NFHT_EMBEDDING) THEN
  ASM_SIMP_TAC[RE_CX; REAL_LT_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The solutions of the Pell equation in O_k (Denef's Lemma 3).              *)
(* ------------------------------------------------------------------------- *)

(* Write alpha = g1(a), delta = sqrt(alpha^2 - 1), eps = alpha + delta,      *)
(* phi(x,y) = g1(x) + delta g1(y) and psi(x,y) = g1(x) - delta g1(y), so     *)
(* that phi psi = 1 on solutions, and let n be the degree. For a solution    *)
(* with y <> 0 the norm gives 2^(n-1) |g1(y)| >= 1, since |g(y)| <= 2 at     *)
(* the other embeddings. If 1 < phi(x,y) < eps, then (x,y) and               *)
(* (a x - d y, x - a y) both have phi > 2 delta / 2^(n-1), and the product   *)
(* of the two values of phi is eps < 2 alpha, against alpha > 2^(2n). So     *)
(* division by (a,1) brings every solution with phi >= 1 down to (1,0),      *)
(* and the signs give the rest: no minimal solution and no finiteness        *)
(* argument are needed.                                                      *)

(* ------------------------------------------------------------------------- *)
(* Real arithmetic: small conjugates and the core of Denef's estimate.       *)
(* ------------------------------------------------------------------------- *)

let SSO_REAL_SMALL = prove
 (`!beta u v.
        abs beta < &1 / &2 /\ u pow 2 - (beta pow 2 - &1) * v pow 2 = &1
        ==> abs v <= &2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beta pow 2 < &1 / &4` ASSUME_TAC THENL
   [MP_TAC(SPECL [`beta:real`; `&1 / &2`] REAL_LT_SQUARE_ABS) THEN
    ASM_REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `v pow 2 * &3 / &4 <= v pow 2 * (&1 - beta pow 2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `u:real` REAL_LE_POW_2) THEN
  ONCE_REWRITE_TAC[REAL_ARITH `abs v <= &2 <=> abs v <= abs(&2)`] THEN
  REWRITE_TAC[REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC);;

let SSO_REAL_FINAL = prove
 (`!N alpha delta t u.
        &1 <= N /\ &4 * N pow 2 < alpha /\ &0 < delta /\
        delta pow 2 = alpha pow 2 - &1 /\
        &2 * delta < N * t /\ &2 * delta < N * u /\ t * u = alpha + delta
        ==> F`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= N pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&4 < alpha` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `delta < alpha` ASSUME_TAC THENL
   [MP_TAC(SPECL [`delta:real`; `alpha:real`] REAL_LT_SQUARE_ABS) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`&2 * delta`; `N * t:real`; `&2 * delta`; `N * u:real`]
    REAL_LT_MUL2) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(N * t) * (N * u) = N pow 2 * (alpha + delta)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `t * u = alpha + delta` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`N pow 2`; `delta:real`; `alpha:real`] REAL_LT_LMUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`&4 * N pow 2`; `alpha:real`; `alpha:real`] REAL_LT_RMUL) THEN
  MP_TAC(SPECL [`&4`; `alpha:real`; `&4`; `alpha:real`] REAL_LT_MUL2) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let SSO_REAL_CORE = prove
 (`!N alpha delta t s Y Y'.
        &1 <= N /\ &4 * N pow 2 < alpha /\ &0 < delta /\
        delta pow 2 = alpha pow 2 - &1 /\
        t * s = &1 /\ t - s = &2 * delta * Y /\
        (alpha + delta) * s - (alpha - delta) * t = --(&2 * delta * Y') /\
        &1 < t /\ t < alpha + delta /\
        (~(Y = &0) ==> &1 <= N * abs Y) /\
        (~(Y' = &0) ==> &1 <= N * abs Y')
        ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:real`; `alpha:real`; `delta:real`; `t:real`;
                `(alpha + delta) * s:real`] SSO_REAL_FINAL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&1 <= N pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `delta < alpha` ASSUME_TAC THENL
   [MP_TAC(SPECL [`delta:real`; `alpha:real`] REAL_LT_SQUARE_ABS) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < s` ASSUME_TAC THENL
   [MP_TAC(SPECL [`t:real`; `s:real`] (CONJUNCT1 REAL_LT_MUL_EQ)) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `s < &1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:real`; `&1`; `t:real`] REAL_LT_LMUL_EQ) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Y` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&2 * delta`; `Y:real`] (CONJUNCT1 REAL_LT_MUL_EQ)) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(alpha - delta) * t < &1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`alpha - delta`; `t:real`; `alpha + delta`]
      REAL_LT_LMUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `y = &1 ==> x < y ==> x < &1`) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (alpha - delta) * t` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `t * (alpha + delta) * s = alpha + delta` ASSUME_TAC THENL
   [UNDISCH_TAC `t * s = &1` THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  SUBGOAL_THEN `&1 < (alpha + delta) * s` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `(alpha + delta) * s`; `t:real`] REAL_LT_LMUL_EQ) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `Y' < &0` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&2 * delta`; `--Y'`] (CONJUNCT1 REAL_LT_MUL_EQ)) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
     [REWRITE_TAC[REAL_MUL_RNEG; GSYM REAL_MUL_ASSOC] THEN
      ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= N * Y` ASSUME_TAC THENL
   [UNDISCH_TAC `~(Y = &0) ==> &1 <= N * abs Y` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ; REAL_ARITH `&0 < x ==> abs x = x`];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= N * --Y'` ASSUME_TAC THENL
   [UNDISCH_TAC `~(Y' = &0) ==> &1 <= N * abs Y'` THEN
    ASM_SIMP_TAC[REAL_ARITH `x < &0 ==> ~(x = &0) /\ abs x = --x`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`delta:real`; `&1`; `N * Y:real`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`delta:real`; `&1`; `N * --Y':real`] REAL_LE_LMUL) THEN
  MP_TAC(SPECL [`N:real`; `s:real`] REAL_LT_MUL) THEN
  MP_TAC(SPECL [`N:real`; `(alpha - delta) * t:real`] REAL_LT_MUL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_ARITH `&1 <= N ==> &0 < N`] THEN
  REPEAT DISCH_TAC THEN
  UNDISCH_TAC `t - s = &2 * delta * Y` THEN
  DISCH_THEN(MP_TAC o AP_TERM `real_mul (N:real)`) THEN
  UNDISCH_TAC
   `(alpha + delta) * s - (alpha - delta) * t = --(&2 * delta * Y')` THEN
  DISCH_THEN(MP_TAC o AP_TERM `real_mul (N:real)`) THEN
  ASM_REAL_ARITH_TAC);;

let SSO_REAL_CLAIM = prove
 (`!n alpha X Y.
        ~(n = 0) /\ &2 pow (2 * n) < alpha /\
        X pow 2 - (alpha pow 2 - &1) * Y pow 2 = &1 /\
        (~(Y = &0) ==> &1 <= &2 pow (n - 1) * abs Y) /\
        (~(alpha * Y - X = &0)
         ==> &1 <= &2 pow (n - 1) * abs(alpha * Y - X))
        ==> ~(&1 < X + sqrt(alpha pow 2 - &1) * Y /\
              X + sqrt(alpha pow 2 - &1) * Y <
              alpha + sqrt(alpha pow 2 - &1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `delta = sqrt(alpha pow 2 - &1)` THEN
  SUBGOAL_THEN `&1 <= &2 pow (2 * n)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < alpha pow 2 - &1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `alpha:real`] REAL_LT_SQUARE_ABS) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < delta /\ delta pow 2 = alpha pow 2 - &1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "delta" THEN ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2;
                                         REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&2 pow (n - 1)`; `alpha:real`; `delta:real`;
                `X + delta * Y:real`; `X - delta * Y:real`;
                `Y:real`; `alpha * Y - X:real`] SSO_REAL_CORE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `&4 * (&2 pow (n - 1)) pow 2 = &2 pow (2 * n)`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[REAL_POW_POW; GSYM(REAL_RAT_REDUCE_CONV `&2 pow 2`);
                GSYM REAL_POW_ADD] THEN
    AP_TERM_TAC THEN UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC;
    UNDISCH_TAC `delta pow 2 = alpha pow 2 - &1` THEN
    UNDISCH_TAC `X pow 2 - (alpha pow 2 - &1) * Y pow 2 = &1` THEN
    CONV_TAC REAL_RING;
    REAL_ARITH_TAC;
    CONV_TAC REAL_RING]);;

let SSO_REAL_ALPHA = prove
 (`!n alpha.
        &2 pow (2 * n) < alpha
        ==> &1 < alpha /\ &0 < sqrt(alpha pow 2 - &1) /\
            sqrt(alpha pow 2 - &1) pow 2 = alpha pow 2 - &1 /\
            sqrt(alpha pow 2 - &1) < alpha`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 < alpha` ASSUME_TAC THENL
   [MP_TAC(SPECL [`2 * n`; `&2`] REAL_POW_LE_1) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < alpha pow 2 - &1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `alpha:real`] REAL_LT_SQUARE_ABS) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE] THEN
  MP_TAC(SPECL [`sqrt(alpha pow 2 - &1)`; `alpha:real`]
    REAL_LT_SQUARE_ABS) THEN
  MP_TAC(SPEC `alpha pow 2 - &1` SQRT_POS_LT) THEN
  ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC);;

let SSO_REAL_STEP = prove
 (`!alpha delta X Y m.
        &0 < delta /\ delta < alpha /\ delta pow 2 = alpha pow 2 - &1 /\
        alpha + delta <= X + delta * Y /\
        X + delta * Y < (alpha + delta) pow (SUC m)
        ==> &1 <= (alpha * X - (alpha pow 2 - &1) * Y) +
                  delta * (alpha * Y - X) /\
            (alpha * X - (alpha pow 2 - &1) * Y) + delta * (alpha * Y - X) <
            (alpha + delta) pow m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(alpha * X - (alpha pow 2 - &1) * Y) + delta * (alpha * Y - X) =
    (alpha - delta) * (X + delta * Y) /\
    (alpha - delta) * (alpha + delta) = &1`
  (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [UNDISCH_TAC `delta pow 2 = alpha pow 2 - &1` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`alpha - delta`; `alpha + delta`; `X + delta * Y`]
      REAL_LE_LMUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    MP_TAC(SPECL [`alpha - delta`; `X + delta * Y`;
                  `(alpha + delta) pow (SUC m)`] REAL_LT_LMUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `y = z ==> x < y ==> x < z`) THEN
    REWRITE_TAC[real_pow; REAL_MUL_ASSOC] THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC]);;

let SSO_REAL_ONE = prove
 (`!alpha delta X Y.
        &0 < delta /\ delta pow 2 = alpha pow 2 - &1 /\
        X pow 2 - (alpha pow 2 - &1) * Y pow 2 = &1 /\
        X + delta * Y = &1
        ==> X = &1 /\ Y = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `delta * Y = &0` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`delta pow 2 = alpha pow 2 - &1`;
      `X pow 2 - (alpha pow 2 - &1) * Y pow 2 = &1`;
      `X + delta * Y = &1`] THEN
    CONV_TAC REAL_RING;
    ASM_SIMP_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ] THEN
    DISCH_THEN SUBST_ALL_TAC THEN ASM_REAL_ARITH_TAC]);;

let SSO_REAL_GE1 = prove
 (`!alpha delta X Y.
        &0 < delta /\ delta pow 2 = alpha pow 2 - &1 /\
        X pow 2 - (alpha pow 2 - &1) * Y pow 2 = &1 /\
        &0 <= X /\ &0 <= Y
        ==> &1 <= X + delta * Y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= X` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `X:real`] REAL_LE_SQUARE_ABS) THEN
    MP_TAC(SPECL [`alpha pow 2 - &1`; `Y pow 2`] REAL_LE_MUL) THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN
    MP_TAC(SPEC `delta:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`delta:real`; `Y:real`] REAL_LE_MUL) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Norms: a nonzero algebraic integer y has |N(y)| >= 1.                     *)
(* ------------------------------------------------------------------------- *)

let SSO_NORM_LOWER = prove
 (`!k:A ring g1 y B.
        number_field k /\ g1 IN complex_embeddings k /\
        y IN ring_carrier(ring_of_integers k) /\ ~(y = ring_0 k) /\
        &0 <= B /\
        (!g. g IN complex_embeddings k /\ ~(g = g1) ==> norm(g y) <= B)
        ==> &1 <= norm(g1 y) * B pow (CARD(complex_embeddings k) - 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,complex_ring) (g1:A->complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(g1:A->complex) IN complex_embeddings k` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  REWRITE_TAC[HAS_SIZE] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `y:A`; `g1:A->complex`] NF_EMBEDDINGS_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `y:A`] NUMBER_FIELD_NORM_INTEGRAL_Q) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `m:int`) THEN
  SUBGOAL_THEN `~(m:int = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `y:A`] NUMBER_FIELD_NORM_EQ_0) THEN
    ASM_REWRITE_TAC[RING_OF_INT_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
  REWRITE_TAC[COMPLEX_RING_OF_INT; COMPLEX_NORM_CX] THEN
  MP_TAC(ISPECL [`\h:A->complex. norm(h(y:A))`;
                 `complex_embeddings k:(A->complex)->bool`;
                 `g1:A->complex`] PRODUCT_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= abs(real_of_int m)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_abs_th; GSYM int_of_num_th; GSYM int_le] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `product (complex_embeddings k DELETE g1)
            (\h:A->complex. norm(h(y:A))) <=
    B pow (CARD(complex_embeddings k) - 1)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `B pow (CARD(complex_embeddings k) - 1) =
      product (complex_embeddings k DELETE g1) (\h:A->complex. B)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[PRODUCT_CONST; FINITE_DELETE; CARD_DELETE]; ALL_TAC] THEN
    MATCH_MP_TAC PRODUCT_LE THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; NORM_POS_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `norm((g1:A->complex) y) *
    product (complex_embeddings k DELETE g1)
            (\h:A->complex. norm(h(y:A)))` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The Pell equation at the real embeddings.                                 *)
(* ------------------------------------------------------------------------- *)

let SSO_RE_PELL = prove
 (`!k:A ring g a x y.
        g IN real_embeddings k /\
        a IN ring_carrier k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
        ring_sub k (ring_pow k x 2)
         (ring_mul k (ring_sub k (ring_pow k a 2) (ring_1 k))
                     (ring_pow k y 2)) = ring_1 k
        ==> Re(g x) pow 2 - (Re(g a) pow 2 - &1) * Re(g y) pow 2 = &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(MP_TAC o AP_TERM `\z:A. Re((g:A->complex) z)`) THEN
  ASM_SIMP_TAC[RING_POW_2] THEN
  SUBGOAL_THEN
   `ring_mul k x x IN ring_carrier k /\ ring_mul k y y IN ring_carrier k /\
    ring_mul k a a IN ring_carrier k /\
    ring_sub k (ring_mul k a a) (ring_1 k) IN ring_carrier k /\
    ring_mul k (ring_sub k (ring_mul k a a) (ring_1 k)) (ring_mul k y y) IN
    ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[SRL_RE_SUB; SRL_RE_MUL; SRL_RE_1; RING_1] THEN
  REWRITE_TAC[REAL_POW_2]);;

let SSO_CONJ_BOUND = prove
 (`!k:A ring g a x y.
        g IN real_embeddings k /\
        a IN ring_carrier k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
        abs(Re(g a)) < &1 / &2 /\
        ring_sub k (ring_pow k x 2)
         (ring_mul k (ring_sub k (ring_pow k a 2) (ring_1 k))
                     (ring_pow k y 2)) = ring_1 k
        ==> norm(g y) <= &2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `real((g:A->complex) y)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_REAL_EMBEDDINGS]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_NORM] THEN MATCH_MP_TAC SSO_REAL_SMALL THEN
  MAP_EVERY EXISTS_TAC [`Re((g:A->complex) a)`; `Re((g:A->complex) x)`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SSO_RE_PELL THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]);;

let SSO_Y_LOWER = prove
 (`!k:A ring g1 a x y.
        nf_totally_real k /\ g1 IN complex_embeddings k /\
        a IN ring_carrier(ring_of_integers k) /\
        (!g. g IN complex_embeddings k /\ ~(g = g1)
             ==> abs(Re(g a)) < &1 / &2) /\
        x IN ring_carrier(ring_of_integers k) /\
        y IN ring_carrier(ring_of_integers k) /\
        ring_sub k (ring_pow k x 2)
         (ring_mul k (ring_sub k (ring_pow k a 2) (ring_1 k))
                     (ring_pow k y 2)) = ring_1 k /\
        ~(Re(g1 y) = &0)
        ==> &1 <= &2 pow (CARD(complex_embeddings k) - 1) * abs(Re(g1 y))`,
  REWRITE_TAC[NF_TOTALLY_REAL_ALT] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ (x:A) IN ring_carrier k /\
    (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(y = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(Re((g1:A->complex) y) = &0)` THEN
    ASM_SIMP_TAC[NFHT_EMBEDDING; RE_CX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `y:A`; `&2`]
    SSO_NORM_LOWER) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[REAL_POS] THEN X_GEN_TAC `g:A->complex` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `a:A`; `x:A`; `y:A`]
      SSO_CONJ_BOUND) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm((g1:A->complex) y) = abs(Re(g1 y))` SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_NORM THEN ASM_SMT_TAC[IN_REAL_EMBEDDINGS];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The step (x,y) -> (a x - d y, a y - x): division by (a,1).                *)
(* ------------------------------------------------------------------------- *)

let SSO_STEP_RING = prove
 (`!r a x y:A.
        a IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r
        ==> (ring_sub r (ring_pow r x 2)
              (ring_mul r (ring_sub r (ring_pow r a 2) (ring_1 r))
                          (ring_pow r y 2)) = ring_1 r
             ==> ring_sub r
                  (ring_pow r
                    (ring_sub r (ring_mul r a x)
                      (ring_mul r (ring_sub r (ring_pow r a 2) (ring_1 r))
                                  y)) 2)
                  (ring_mul r (ring_sub r (ring_pow r a 2) (ring_1 r))
                    (ring_pow r (ring_sub r (ring_mul r a y) x) 2)) =
                 ring_1 r) /\
            x = ring_add r
                 (ring_mul r a
                   (ring_sub r (ring_mul r a x)
                     (ring_mul r (ring_sub r (ring_pow r a 2) (ring_1 r)) y)))
                 (ring_mul r (ring_sub r (ring_pow r a 2) (ring_1 r))
                   (ring_sub r (ring_mul r a y) x)) /\
            y = ring_add r
                 (ring_sub r (ring_mul r a x)
                   (ring_mul r (ring_sub r (ring_pow r a 2) (ring_1 r)) y))
                 (ring_mul r a (ring_sub r (ring_mul r a y) x))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SSO_STEP_SUBRING = prove
 (`!r s a x y:A.
        s subring_of r /\ a IN s /\ x IN s /\ y IN s
        ==> ring_sub r (ring_mul r a x)
             (ring_mul r (ring_sub r (ring_pow r a 2) (ring_1 r)) y) IN s /\
            ring_sub r (ring_mul r a y) x IN s`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST [MATCH_MP_TAC IN_SUBRING_SUB; MATCH_MP_TAC IN_SUBRING_MUL;
                MATCH_MP_TAC IN_SUBRING_POW] THEN
         ASM_REWRITE_TAC[] THEN TRY CONJ_TAC) THEN
  ASM_MESON_TAC[IN_SUBRING_1]);;

let SSO_STEP_RE = prove
 (`!k:A ring g a x y.
        g IN real_embeddings k /\
        a IN ring_carrier k /\ x IN ring_carrier k /\ y IN ring_carrier k
        ==> Re(g(ring_sub k (ring_mul k a x)
                  (ring_mul k (ring_sub k (ring_pow k a 2) (ring_1 k)) y))) =
            Re(g a) * Re(g x) - (Re(g a) pow 2 - &1) * Re(g y) /\
            Re(g(ring_sub k (ring_mul k a y) x)) =
            Re(g a) * Re(g y) - Re(g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_POW_2] THEN
  SUBGOAL_THEN
   `ring_mul k a x IN ring_carrier k /\ ring_mul k a y IN ring_carrier k /\
    ring_mul k a a IN ring_carrier k /\
    ring_sub k (ring_mul k a a) (ring_1 k) IN ring_carrier k /\
    ring_mul k (ring_sub k (ring_mul k a a) (ring_1 k)) y IN
    ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[SRL_RE_SUB; SRL_RE_MUL; SRL_RE_1; RING_1] THEN
  REWRITE_TAC[REAL_POW_2]);;

let SSO_PELL_NEG = prove
 (`!r a x y:A.
        a IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_sub r (ring_pow r (ring_neg r x) 2)
             (ring_mul r (ring_sub r (ring_pow r a 2) (ring_1 r))
                         (ring_pow r y 2)) =
            ring_sub r (ring_pow r x 2)
             (ring_mul r (ring_sub r (ring_pow r a 2) (ring_1 r))
                         (ring_pow r y 2)) /\
            ring_sub r (ring_pow r x 2)
             (ring_mul r (ring_sub r (ring_pow r a 2) (ring_1 r))
                         (ring_pow r (ring_neg r y) 2)) =
            ring_sub r (ring_pow r x 2)
             (ring_mul r (ring_sub r (ring_pow r a 2) (ring_1 r))
                         (ring_pow r y 2))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Denef's Lemma 3.                                                          *)
(* ------------------------------------------------------------------------- *)

let SSO_NO_SMALL = prove
 (`!k:A ring g1 a x y.
        nf_totally_real k /\ g1 IN complex_embeddings k /\
        a IN ring_carrier(ring_of_integers k) /\
        &2 pow (2 * CARD(complex_embeddings k)) < Re(g1 a) /\
        (!g. g IN complex_embeddings k /\ ~(g = g1)
             ==> abs(Re(g a)) < &1 / &2) /\
        x IN ring_carrier(ring_of_integers k) /\
        y IN ring_carrier(ring_of_integers k) /\
        ring_sub k (ring_pow k x 2)
         (ring_mul k (ring_sub k (ring_pow k a 2) (ring_1 k))
                     (ring_pow k y 2)) = ring_1 k
        ==> ~(&1 < Re(g1 x) + sqrt(Re(g1 a) pow 2 - &1) * Re(g1 y) /\
              Re(g1 x) + sqrt(Re(g1 a) pow 2 - &1) * Re(g1 y) <
              Re(g1 a) + sqrt(Re(g1 a) pow 2 - &1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NF_TOTALLY_REAL_ALT]) THEN
  SUBGOAL_THEN `(g1:A->complex) IN real_embeddings k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ (x:A) IN ring_carrier k /\
    (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(complex_embeddings (k:A ring)) = 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[HAS_SIZE] o
      MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
    SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers k):A->bool`;
                 `a:A`; `x:A`; `y:A`] SSO_STEP_SUBRING) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `x:A`; `y:A`] SSO_STEP_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`; `x:A`; `y:A`]
    SSO_Y_LOWER) THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`;
   `ring_sub k (ring_mul k a x)
     (ring_mul k (ring_sub k (ring_pow k a 2) (ring_1 k)) y):A`;
   `ring_sub k (ring_mul k a y) x:A`] SSO_Y_LOWER) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`; `x:A`; `y:A`]
    SSO_STEP_RE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`; `x:A`; `y:A`]
    SSO_RE_PELL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC SSO_REAL_CLAIM THEN
  EXISTS_TAC `CARD(complex_embeddings (k:A ring))` THEN
  ASM_REWRITE_TAC[]);;

let SSO_DESCENT = prove
 (`!k:A ring g1 a.
        nf_totally_real k /\ g1 IN complex_embeddings k /\
        a IN ring_carrier(ring_of_integers k) /\
        &2 pow (2 * CARD(complex_embeddings k)) < Re(g1 a) /\
        (!g. g IN complex_embeddings k /\ ~(g = g1)
             ==> abs(Re(g a)) < &1 / &2)
        ==> !m x y.
              x IN ring_carrier(ring_of_integers k) /\
              y IN ring_carrier(ring_of_integers k) /\
              ring_sub k (ring_pow k x 2)
               (ring_mul k (ring_sub k (ring_pow k a 2) (ring_1 k))
                           (ring_pow k y 2)) = ring_1 k /\
              &1 <= Re(g1 x) + sqrt(Re(g1 a) pow 2 - &1) * Re(g1 y) /\
              Re(g1 x) + sqrt(Re(g1 a) pow 2 - &1) * Re(g1 y) <
              (Re(g1 a) + sqrt(Re(g1 a) pow 2 - &1)) pow m
              ==> ?j. x = rpellx k a j /\ y = rpelly k a j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NF_TOTALLY_REAL_ALT]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(g1:A->complex) IN real_embeddings k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SSO_REAL_ALPHA) THEN
  ABBREV_TAC `alpha = Re((g1:A->complex) a)` THEN
  ABBREV_TAC `delta = sqrt(alpha pow 2 - &1)` THEN
  STRIP_TAC THEN INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[real_pow] THEN
    MATCH_MP_TAC(TAUT `~(p /\ q) ==> a /\ b /\ c /\ p /\ q ==> r`) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`; `x:A`; `y:A`]
    SSO_RE_PELL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `Re((g1:A->complex) x) + delta * Re(g1 y) < alpha + delta`
  THENL
   [MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`; `x:A`; `y:A`]
      SSO_NO_SMALL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `Re((g1:A->complex) x) + delta * Re(g1 y) = &1`
    ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`alpha:real`; `delta:real`; `Re((g1:A->complex) x)`;
                  `Re((g1:A->complex) y)`] SSO_REAL_ONE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `0` THEN REWRITE_TAC[RPELL_CLAUSES] THEN
    MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `x:A`; `ring_1 k:A`]
      SRL_RE_INJ) THEN
    MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `y:A`] SRL_RE_EQ_0) THEN
    ASM_SIMP_TAC[RING_1; SRL_RE_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers k):A->bool`;
                 `a:A`; `x:A`; `y:A`] SSO_STEP_SUBRING) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `x:A`; `y:A`] SSO_STEP_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`; `x:A`; `y:A`]
    SSO_STEP_RE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`alpha:real`; `delta:real`; `Re((g1:A->complex) x)`;
                `Re((g1:A->complex) y)`; `m:num`] SSO_REAL_STEP) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_sub k (ring_mul k a x)
      (ring_mul k (ring_sub k (ring_pow k a 2) (ring_1 k)) y):A`;
    `ring_sub k (ring_mul k a y) x:A`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (fun th ->
    EXISTS_TAC `SUC j` THEN REWRITE_TAC[RPELL_CLAUSES] THEN
    CONJUNCTS_THEN (SUBST1_TAC o SYM) th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `x:A`; `y:A`] SSO_STEP_RING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]);;

let SSO_POSITIVE = prove
 (`!k:A ring g1 a x y.
        nf_totally_real k /\ g1 IN complex_embeddings k /\
        a IN ring_carrier(ring_of_integers k) /\
        &2 pow (2 * CARD(complex_embeddings k)) < Re(g1 a) /\
        (!g. g IN complex_embeddings k /\ ~(g = g1)
             ==> abs(Re(g a)) < &1 / &2) /\
        x IN ring_carrier(ring_of_integers k) /\
        y IN ring_carrier(ring_of_integers k) /\
        ring_sub k (ring_pow k x 2)
         (ring_mul k (ring_sub k (ring_pow k a 2) (ring_1 k))
                     (ring_pow k y 2)) = ring_1 k /\
        &0 <= Re(g1 x) /\ &0 <= Re(g1 y)
        ==> ?m. x = rpellx k a m /\ y = rpelly k a m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`] SSO_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NF_TOTALLY_REAL_ALT]) THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ (x:A) IN ring_carrier k /\
    (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`; `x:A`; `y:A`]
    SSO_RE_PELL) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SSO_REAL_ALPHA) THEN
  ABBREV_TAC `alpha = Re((g1:A->complex) a)` THEN
  ABBREV_TAC `delta = sqrt(alpha pow 2 - &1)` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`alpha + delta`;
                `Re((g1:A->complex) x) + delta * Re(g1 y)`] REAL_ARCH_POW) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `x:A`; `y:A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SSO_REAL_GE1 THEN EXISTS_TAC `alpha:real` THEN
  ASM_REWRITE_TAC[]);;

let SSO_SIGNED = prove
 (`!k:A ring g1 a x y u v.
        nf_totally_real k /\ g1 IN complex_embeddings k /\
        a IN ring_carrier(ring_of_integers k) /\
        &2 pow (2 * CARD(complex_embeddings k)) < Re(g1 a) /\
        (!g. g IN complex_embeddings k /\ ~(g = g1)
             ==> abs(Re(g a)) < &1 / &2) /\
        x IN ring_carrier(ring_of_integers k) /\
        y IN ring_carrier(ring_of_integers k) /\
        ring_sub k (ring_pow k x 2)
         (ring_mul k (ring_sub k (ring_pow k a 2) (ring_1 k))
                     (ring_pow k y 2)) = ring_1 k /\
        (u = x \/ u = ring_neg k x) /\ (v = y \/ v = ring_neg k y) /\
        &0 <= Re(g1 u) /\ &0 <= Re(g1 v)
        ==> ?m. (x = rpellx k a m \/ x = ring_neg k (rpellx k a m)) /\
                (y = rpelly k a m \/ y = ring_neg k (rpelly k a m))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ (x:A) IN ring_carrier k /\
    (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier(ring_of_integers k) /\
    (v:A) IN ring_carrier(ring_of_integers k) /\
    ring_sub k (ring_pow k u 2)
     (ring_mul k (ring_sub k (ring_pow k a 2) (ring_1 k))
                 (ring_pow k v 2)) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o
                         check (is_disj o concl))) THEN
    ASM_SIMP_TAC[IN_SUBRING_NEG; RING_OF_INTEGERS_SUBRING; SSO_PELL_NEG;
                 RING_NEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`; `u:A`; `v:A`]
    SSO_POSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN SUBST_ALL_TAC)) THEN
  EXISTS_TAC `m:num` THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o
                       check (is_disj o concl))) THEN
  ASM_SIMP_TAC[RING_NEG_NEG]);;

let RPELL_SOLUTIONS = prove
 (`!k:A ring g1 a x y.
        nf_totally_real k /\ g1 IN complex_embeddings k /\
        a IN ring_carrier(ring_of_integers k) /\
        &2 pow (2 * CARD(complex_embeddings k)) < Re(g1 a) /\
        (!g. g IN complex_embeddings k /\ ~(g = g1)
             ==> abs(Re(g a)) < &1 / &2) /\
        x IN ring_carrier(ring_of_integers k) /\
        y IN ring_carrier(ring_of_integers k) /\
        ring_sub k (ring_pow k x 2)
         (ring_mul k (ring_sub k (ring_pow k a 2) (ring_1 k))
                     (ring_pow k y 2)) = ring_1 k
        ==> ?m. (x = rpellx k a m \/ x = ring_neg k (rpellx k a m)) /\
                (y = rpelly k a m \/ y = ring_neg k (rpelly k a m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SSO_SIGNED THEN
  EXISTS_TAC `g1:A->complex` THEN
  EXISTS_TAC `if &0 <= Re((g1:A->complex) x) then x else ring_neg k x` THEN
  EXISTS_TAC `if &0 <= Re((g1:A->complex) y) then y else ring_neg k y` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[SEM_EMBEDDING_CLAUSES; RE_NEG] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Norms; Denef's Lemma 8 and Lemma 5.                                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Norms of algebraic integers.                                              *)
(* ------------------------------------------------------------------------- *)

let NF_NORM_GE_1 = prove
 (`!k:A ring x.
        number_field k /\ x IN ring_carrier(ring_of_integers k) /\
        ~(x = ring_0 k)
        ==> &1 <= product (complex_embeddings k) (\g. norm(g x))`,
  (* ANT/hermite.ml *)
  ACCEPT_TAC RING_OF_INTEGERS_NORM_PRODUCT_GE_1);;

let NF_DIVIDES_NORM_LE = prove
 (`!k:A ring x y.
        number_field k /\ x IN ring_carrier(ring_of_integers k) /\
        y IN ring_carrier(ring_of_integers k) /\ ~(y = ring_0 k) /\
        ring_divides (ring_of_integers k) x y
        ==> product (complex_embeddings k) (\g. norm(g x)) <=
            product (complex_embeddings k) (\g. norm(g y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (c:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_mul k (x:A) (ring_0 k) = ring_0 k)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `product (complex_embeddings k) (\g. norm(g(ring_mul k x c))) =
    product (complex_embeddings k) (\g. norm((g:A->complex) x)) *
    product (complex_embeddings k) (\g. norm((g:A->complex) c))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM PRODUCT_MUL; FINITE_COMPLEX_EMBEDDINGS] THEN
    MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `g:A->complex` THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN
    AP_TERM_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SEM_EMBEDDING_CLAUSES) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_POS_LE THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; NORM_POS_LE];
    MATCH_MP_TAC NF_NORM_GE_1 THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Denef's Lemma 8: divisibility bounds the conjugates.                      *)
(* ------------------------------------------------------------------------- *)

let SNE_PRODUCT_POW = prove
 (`!(f:K->real) s n.
        FINITE s ==> product s (\x. f x pow n) = product s f pow n`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[real_pow; PRODUCT_ONE; PRODUCT_MUL]);;

let SNE_RING_PRODUCT_RING_OF_INTEGERS = prove
 (`!k:A ring s (f:K->A).
        (!i. i IN s ==> f i IN ring_carrier(ring_of_integers k))
        ==> ring_product (ring_of_integers k) s f = ring_product k s f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_of_integers; RING_PRODUCT_SUBRING_GENERATED_GEN] THEN
  DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[]);;

let SNE_DIVIDES_PRODUCT_TERM = prove
 (`!k:A ring s (f:K->A) i.
        FINITE s /\ i IN s /\
        (!j. j IN s ==> f j IN ring_carrier(ring_of_integers k))
        ==> ring_divides (ring_of_integers k) (f i) (ring_product k s f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o
    MATCH_MP SNE_RING_PRODUCT_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `f:K->A`; `{i:K}`;
                 `s:K->bool`] RING_DIVIDES_PRODUCT_SUBSET) THEN
  ASM_REWRITE_TAC[RING_PRODUCT_SING; SING_SUBSET] THEN ASM_SIMP_TAC[]);;

let SNE_LE_POW2 = prove
 (`!n. 1 <= n ==> &n <= &2 pow (n - 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
  MP_TAC(SPEC `n - 1` LT_POW2_REFL) THEN ASM_ARITH_TAC);;

let DENEF_DIVIDES_CONJUGATE_BOUND = prove
 (`!k:A ring xi z.
        number_field k /\
        xi IN ring_carrier(ring_of_integers k) /\
        z IN ring_carrier(ring_of_integers k) /\ ~(z = ring_0 k) /\
        ring_divides (ring_of_integers k)
         (ring_mul k
           (ring_pow k (ring_of_num k 2) (CARD(complex_embeddings k) + 1))
           (ring_product k (0..CARD(complex_embeddings k) - 1)
             (\j. ring_pow k (ring_add k xi (ring_of_num k j))
                             (CARD(complex_embeddings k)))))
         z
        ==> !g. g IN complex_embeddings k
                ==> (&2 * norm(g xi)) pow (CARD(complex_embeddings k)) <
                    product (complex_embeddings k) (\h. norm(h z))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `n = CARD(complex_embeddings(k:A ring))` THEN
  STRIP_TAC THEN X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(complex_embeddings(k:A ring)) /\ 1 <= n`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN EXPAND_TAC "n" THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; CARD_EQ_0;
                 FINITE_COMPLEX_EMBEDDINGS; COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  ASSUME_TAC(ISPEC `k:A ring` (CONJUNCT1 RING_OF_INTEGERS_SUBRING)) THEN
  SUBGOAL_THEN `(xi:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\h:A->complex. h xi - Cx(&1)`;
                 `complex_embeddings k DELETE (g:A->complex)`; `n:num`]
    SEM_PIGEON) THEN
  ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pig")))) THEN
  SUBGOAL_THEN `?i. j = i + 1` (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `j - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:A->complex. h IN complex_embeddings k DELETE g
                   ==> &1 / &2 <= norm(h xi + Cx(&i))`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:A->complex` THEN DISCH_TAC THEN
    REMOVE_THEN "pig" (MP_TAC o SPEC `h:A->complex`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; CX_ADD] THEN CONV_TAC COMPLEX_RING;
    REMOVE_THEN "pig" (K ALL_TAC)] THEN
  ABBREV_TAC `w = ring_add k xi (ring_of_num k i):A` THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN NFEH_SUBRING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides (ring_of_integers k)
     (ring_mul k (ring_pow k (ring_of_num k 2) (n + 1)) (ring_pow k w n))
     (z:A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_DIVIDES_TRANS THEN
    EXISTS_TAC
     `ring_mul k (ring_pow k (ring_of_num k 2) (n + 1))
        (ring_product k (0..n - 1)
          (\j. ring_pow k (ring_add k xi (ring_of_num k j)) n)):A` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                   `ring_pow k (ring_of_num k 2) (n + 1):A`;
                   `ring_pow k w n:A`;
                   `ring_product k (0..n - 1)
                     (\j. ring_pow k (ring_add k xi (ring_of_num k j)) n):A`]
      RING_DIVIDES_LMUL2) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [NFEH_SUBRING_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `0..n - 1`;
                   `\j. ring_pow k (ring_add k xi (ring_of_num k j)) n:A`;
                   `i:num`] SNE_DIVIDES_PRODUCT_TERM) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN NFEH_SUBRING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:A->complex. h IN complex_embeddings k ==> h w = h xi + Cx(&i)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "w" THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SEM_EMBEDDING_CLAUSES) THEN
    ASM_SIMP_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `product (complex_embeddings k)
     (\h. norm((h:A->complex)
       (ring_mul k (ring_pow k (ring_of_num k 2) (n + 1))
                   (ring_pow k w n)))) =
    (&2 pow (n + 1) * product (complex_embeddings k) (\h. norm(h w))) pow n`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_MUL; GSYM SNE_PRODUCT_POW] THEN
    SUBGOAL_THEN `(&2 pow (n + 1)) pow n =
      product (complex_embeddings k) (\h:A->complex. &2 pow (n + 1))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[PRODUCT_CONST]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM PRODUCT_MUL] THEN
    MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `h:A->complex` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SEM_EMBEDDING_CLAUSES) THEN
    ASM_SIMP_TAC[RING_POW; RING_OF_NUM] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CX;
                REAL_ABS_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
   `ring_mul k (ring_pow k (ring_of_num k 2) (n + 1)) (ring_pow k w n):A`;
   `z:A`] NF_DIVIDES_NORM_LE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[RING_DIVIDES_IN_CARRIER]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN DISCH_TAC THEN
  ABBREV_TAC
   `P = product (complex_embeddings k) (\h. norm((h:A->complex) w))` THEN
  SUBGOAL_THEN `&1 <= P` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC NF_NORM_GE_1 THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_divides (ring_of_integers k)
       (ring_mul k (ring_pow k (ring_of_num k 2) (n + 1))
                   (ring_pow k (ring_0 k) n)) (z:A)` THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_RULE `1 <= n ==> ~(n = 0)`;
                 RING_MUL_RZERO; RING_POW; RING_OF_NUM] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `z:A`] RING_DIVIDES_ZERO) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm((g:A->complex) xi + Cx(&i)) * (&1 / &2) pow (n - 1) <= P`
  MP_TAC THENL
   [EXPAND_TAC "P" THEN
    MP_TAC(ISPECL [`\h:A->complex. norm(h w)`;
                   `complex_embeddings k:(A->complex)->bool`; `g:A->complex`]
      PRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    TRANS_TAC REAL_LE_TRANS
     `product (complex_embeddings k DELETE g) (\h:A->complex. &1 / &2)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[PRODUCT_CONST; FINITE_DELETE; CARD_DELETE; REAL_LE_REFL];
      MATCH_MP_TAC PRODUCT_LE THEN ASM_SIMP_TAC[FINITE_DELETE] THEN
      X_GEN_TAC `h:A->complex` THEN DISCH_TAC THEN
      CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `h:A->complex`) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(h:A->complex) IN complex_embeddings k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&1 / &2 = inv(&2)`; REAL_POW_INV;
              GSYM real_div] THEN
  SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LT_POW2] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN
  EXISTS_TAC `(&2 pow (n + 1) * P) pow n` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_POW_LT2 THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`; REAL_LE_MUL; REAL_POS;
               NORM_POS_LE] THEN
  SUBGOAL_THEN `&2 pow (n + 1) = &4 * &2 pow (n - 1)` SUBST1_TAC THENL
   [SUBGOAL_THEN `n + 1 = (n - 1) + 2` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_ADD] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(NORM_ARITH `norm((g:A->complex) xi) <=
                     norm(g xi + Cx(&i)) + norm(Cx(&i))`) THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  MP_TAC(SPEC `n:num` SNE_LE_POW2) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&2 pow (n - 1) <= P * &2 pow (n - 1)` MP_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LT_POW2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&i + &1 <= &n` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE]; ALL_TAC] THEN
  UNDISCH_TAC `norm((g:A->complex) xi + Cx(&i)) <= P * &2 pow (n - 1)` THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Congruences up to sign modulo c in a ring, and the reduction of indices   *)
(* of Pell sequences to [0,m] modulo x_m.                                    *)
(* ------------------------------------------------------------------------- *)

let SNE_PM_SYM = prove
 (`!r c u v:A.
        u IN ring_carrier r /\ v IN ring_carrier r /\
        (ring_divides r c (ring_sub r u v) \/
         ring_divides r c (ring_add r u v))
        ==> ring_divides r c (ring_sub r v u) \/
            ring_divides r c (ring_add r v u)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC)) THENL
   [DISJ1_TAC THEN
    SUBGOAL_THEN `ring_sub r v u:A = ring_neg r (ring_sub r u v)`
    SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[RING_DIVIDES_NEG]];
    DISJ2_TAC THEN
    SUBGOAL_THEN `ring_add r v u:A = ring_add r u v`
    SUBST1_TAC THENL [RING_TAC; ASM_REWRITE_TAC[]]]);;

let SNE_PM_TRANS = prove
 (`!r c u v w:A.
        u IN ring_carrier r /\ v IN ring_carrier r /\ w IN ring_carrier r /\
        (ring_divides r c (ring_sub r u v) \/
         ring_divides r c (ring_add r u v)) /\
        (ring_divides r c (ring_sub r v w) \/
         ring_divides r c (ring_add r v w))
        ==> ring_divides r c (ring_sub r u w) \/
            ring_divides r c (ring_add r u w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 DISJ_CASES_TAC DISJ_CASES_TAC)))) THENL
   [DISJ1_TAC THEN
    SUBGOAL_THEN `ring_sub r u w:A =
                  ring_add r (ring_sub r u v) (ring_sub r v w)`
    SUBST1_TAC THENL
     [RING_TAC; MATCH_MP_TAC RING_DIVIDES_ADD THEN ASM_REWRITE_TAC[]];
    DISJ2_TAC THEN
    SUBGOAL_THEN `ring_add r u w:A =
                  ring_add r (ring_sub r u v) (ring_add r v w)`
    SUBST1_TAC THENL
     [RING_TAC; MATCH_MP_TAC RING_DIVIDES_ADD THEN ASM_REWRITE_TAC[]];
    DISJ2_TAC THEN
    SUBGOAL_THEN `ring_add r u w:A =
                  ring_sub r (ring_add r u v) (ring_sub r v w)`
    SUBST1_TAC THENL
     [RING_TAC; MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_REWRITE_TAC[]];
    DISJ1_TAC THEN
    SUBGOAL_THEN `ring_sub r u w:A =
                  ring_sub r (ring_add r u v) (ring_add r v w)`
    SUBST1_TAC THENL
     [RING_TAC; MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_REWRITE_TAC[]]]);;

let SNE_PM_SELF = prove
 (`!r c y:A.
        c IN ring_carrier r /\ y IN ring_carrier r /\
        (ring_divides r c (ring_sub r c y) \/
         ring_divides r c (ring_add r c y))
        ==> ring_divides r c y`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC)) THENL
   [SUBGOAL_THEN `y:A = ring_sub r c (ring_sub r c y)` SUBST1_TAC THENL
     [RING_TAC;
      MATCH_MP_TAC RING_DIVIDES_SUB THEN
      ASM_REWRITE_TAC[RING_DIVIDES_REFL]];
    SUBGOAL_THEN `y:A = ring_sub r (ring_add r c y) c` SUBST1_TAC THENL
     [RING_TAC;
      MATCH_MP_TAC RING_DIVIDES_SUB THEN
      ASM_REWRITE_TAC[RING_DIVIDES_REFL]]]);;

let SNE_RPELL_REDUCE = prove
 (`!r (a:A) m i.
        a IN ring_carrier r /\ 1 <= m
        ==> ?i'. i' <= m /\
                 ((i == i') (mod m) \/ (i + i' == 0) (mod m)) /\
                 (ring_divides r (rpellx r a m)
                    (ring_sub r (rpellx r a i) (rpellx r a i')) \/
                  ring_divides r (rpellx r a m)
                    (ring_add r (rpellx r a i) (rpellx r a i')))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`i:num`,`i:num`) THEN MATCH_MP_TAC num_WF THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `i:num <= m` THENL
   [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[CONG_REFL] THEN DISJ1_TAC THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_DIVIDES_0; RPELL_CARRIER];
    ALL_TAC] THEN
  ASM_CASES_TAC `i <= 2 * m` THENL
   [EXISTS_TAC `2 * m - i` THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [DISJ2_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `i <= 2 * m ==> i + (2 * m - i) = 2 * m`] THEN
      CONV_TAC NUMBER_RULE;
      DISJ2_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `a:A`; `m:num`; `i:num`] RPELL_X_REFLECT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `a:A`] RPELL_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN RING_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i - 2 * m`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:num` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `i0 = i - 2 * m` THEN
  SUBGOAL_THEN `i = i0 + 2 * m` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(i0 == j) (mod m) \/ (i0 + j == 0) (mod m)` THEN
    MATCH_MP_TAC(TAUT `(a ==> c) /\ (b ==> d) ==> a \/ b ==> c \/ d`) THEN
    CONJ_TAC THEN CONV_TAC NUMBER_RULE;
    MATCH_MP_TAC SNE_PM_TRANS THEN
    EXISTS_TAC `rpellx r (a:A) i0` THEN
    ASM_SIMP_TAC[RPELL_CARRIER] THEN DISJ2_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `a:A`; `m:num`; `i0:num`]
      RPELL_X_REFLECT) THEN
    ASM_SIMP_TAC[ADD_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* Denef's Lemma 5.                                                          *)
(* ------------------------------------------------------------------------- *)

let SNE_EMBEDDING_CLAUSES = prove
 (`!k:A ring g x y.
        g IN complex_embeddings k /\
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> g(ring_0 k) = Cx(&0) /\
            g(ring_neg k x) = --(g x) /\
            g(ring_add k x y) = g x + g y /\
            g(ring_sub k x y) = g x - g y`,
  SIMP_TAC[SEM_EMBEDDING_CLAUSES]);;

let SNE_DENEF_BOUNDS = prove
 (`!k:A ring g1 a eps.
        nf_totally_real k /\ g1 IN complex_embeddings k /\
        a IN ring_carrier k /\ &2 < Re(g1 a) /\
        (!g. g IN complex_embeddings k /\ ~(g = g1)
             ==> abs(Re(g a)) < &1 / &2) /\
        eps = Re(g1 a) + sqrt(Re(g1 a) pow 2 - &1)
        ==> Re(g1 a) < eps /\
            (!l. norm(g1(rpellx k a l)) <= eps pow l) /\
            (!l. 1 <= l ==> eps pow l / &2 < norm(g1(rpellx k a l))) /\
            (!l. &1 <= norm(g1(rpellx k a l))) /\
            (!l l'. l < l'
                    ==> norm(g1(rpellx k a l)) < norm(g1(rpellx k a l'))) /\
            (!g l. g IN complex_embeddings k /\ ~(g = g1)
                   ==> norm(g(rpellx k a l)) <= &1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NF_TOTALLY_REAL_ALT; IN_REAL_EMBEDDINGS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "real" o REWRITE_RULE[TAUT `(p ==> p /\ q) <=> (p ==> q)`;
                                    RIGHT_IMP_FORALL_THM; IMP_IMP]))
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN
   `!g l. g IN complex_embeddings k
          ==> norm((g:A->complex)(rpellx k a l)) =
              abs(Re(g(rpellx k a l))) /\
              g(rpellx k a l) = rpellx complex_ring (Cx(Re(g a))) l`
  (LABEL_TAC "emb") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_NORM THEN USE_THEN "real" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RPELL_CARRIER];
      MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `a:A`; `l:num`]
        RPELL_EMBEDDING) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      REWRITE_TAC[GSYM REAL] THEN USE_THEN "real" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Re((g1:A->complex) a)`; `eps:real`; `1`]
    RPELL_LARGE_BOUNDS) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `norm((g1:A->complex)(rpellx k a 0)) = &1` ASSUME_TAC THENL
   [REWRITE_TAC[RPELL_CLAUSES] THEN
    UNDISCH_TAC `(g1:A->complex) IN complex_embeddings k` THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1 o CONJUNCT1) THEN
    SIMP_TAC[COMPLEX_RING_CLAUSES; COMPLEX_NORM_CX; REAL_ABS_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. 1 <= l
        ==> eps pow l / &2 < norm((g1:A->complex)(rpellx k a l)) /\
            norm(g1(rpellx k a l)) < eps pow l`
  (LABEL_TAC "lb") THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`Re((g1:A->complex) a)`; `eps:real`; `l:num`]
      RPELL_LARGE_BOUNDS) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`eps:real`; `l:num`] REAL_POW_LT) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!l. norm((g1:A->complex)(rpellx k a l)) <= eps pow l`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN ASM_CASES_TAC `l:num = 0` THENL
     [ASM_REWRITE_TAC[real_pow; REAL_LE_REFL]; ALL_TAC] THEN
    REMOVE_THEN "lb" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [UNDISCH_TAC `~(l:num = 0)` THEN ARITH_TAC; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    REMOVE_THEN "lb" (MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    X_GEN_TAC `l:num` THEN ASM_CASES_TAC `l:num = 0` THENL
     [ASM_REWRITE_TAC[REAL_LE_REFL]; ALL_TAC] THEN
    REMOVE_THEN "lb" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [UNDISCH_TAC `~(l:num = 0)` THEN ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`1`; `l:num`; `eps:real`] REAL_POW_MONO) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; UNDISCH_TAC `~(l:num = 0)` THEN
      ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_1] THEN ASM_REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`l:num`; `l':num`] THEN DISCH_TAC THEN
    REMOVE_THEN "lb" (MP_TAC o SPEC `l':num`) THEN
    ANTS_TAC THENL [UNDISCH_TAC `(l:num) < l'` THEN ARITH_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `eps pow l' = eps * eps pow (l' - 1)` SUBST_ALL_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN AP_TERM_TAC THEN
      UNDISCH_TAC `(l:num) < l'` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `eps pow l <= eps pow (l' - 1)` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; UNDISCH_TAC `(l:num) < l'` THEN ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(SPECL [`eps pow (l' - 1)`; `eps - &2`] REAL_LT_MUL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LT; ALL_TAC] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `l:num`) THEN
    UNDISCH_TAC `(eps * eps pow (l' - 1)) / &2 <
                 norm((g1:A->complex)(rpellx k a l'))` THEN
    REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`g:A->complex`; `l:num`] THEN STRIP_TAC THEN
    USE_THEN "emb" (fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL [`Re((g:A->complex) a)`; `l:num`] RPELL_SMALL_BOUNDS) THEN
    ASM_SIMP_TAC[]]);;

let SNE_PRODUCT_SPLIT_LE = prove
 (`!(f:K->real) s a b1 b2.
        FINITE s /\ a IN s /\ (!x. x IN s ==> &0 <= f x) /\ f a <= b1 /\
        (!x. x IN s /\ ~(x = a) ==> f x <= b2)
        ==> product s f <= b1 * b2 pow (CARD s - 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:K->real`; `s:K->bool`; `a:K`] PRODUCT_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE];
    TRANS_TAC REAL_LE_TRANS `product (s DELETE a) (\x:K. b2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_LE THEN ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE];
      ASM_SIMP_TAC[PRODUCT_CONST; FINITE_DELETE; CARD_DELETE;
                   REAL_LE_REFL]]]);;

let SNE_PRODUCT_SPLIT_GE = prove
 (`!(f:K->real) s a b1 b2.
        FINITE s /\ a IN s /\ &0 <= b1 /\ &0 <= b2 /\ b1 <= f a /\
        (!x. x IN s /\ ~(x = a) ==> b2 <= f x)
        ==> b1 * b2 pow (CARD s - 1) <= product s f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:K->real`; `s:K->bool`; `a:K`] PRODUCT_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_POW_LE] THEN
  TRANS_TAC REAL_LE_TRANS `product (s DELETE a) (\x:K. b2)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[PRODUCT_CONST; FINITE_DELETE; CARD_DELETE; REAL_LE_REFL];
    MATCH_MP_TAC PRODUCT_LE THEN ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE]]);;

let SNE_EXP_BOUND = prove
 (`!x c m n. &1 < x /\ c <= x /\ x pow m < c * x pow n ==> m <= n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `x pow (n + 1) <= x pow m` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ADD1; real_pow] THEN
  SUBGOAL_THEN `c * x pow n <= x * x pow n` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let SNE_INDEX_CORE = prove
 (`!k:A ring g1 a m i j.
        nf_totally_real k /\ g1 IN complex_embeddings k /\
        a IN ring_carrier(ring_of_integers k) /\
        &2 pow (2 * CARD(complex_embeddings k)) < Re(g1 a) /\
        (!g. g IN complex_embeddings k /\ ~(g = g1)
             ==> abs(Re(g a)) < &1 / &2) /\
        1 <= m /\
        (!g. g IN complex_embeddings k /\ ~(g = g1)
             ==> &1 / &2 < abs(Re(g(rpellx k a m)))) /\
        j <= i /\ i <= m /\
        (ring_divides (ring_of_integers k) (rpellx k a m)
           (ring_sub k (rpellx k a i) (rpellx k a j)) \/
         ring_divides (ring_of_integers k) (rpellx k a m)
           (ring_add k (rpellx k a i) (rpellx k a j)))
        ==> i = j`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `n = CARD(complex_embeddings(k:A ring))` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `number_field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[NF_TOTALLY_REAL_ALT]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(complex_embeddings(k:A ring)) /\ 1 <= n`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN EXPAND_TAC "n" THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; CARD_EQ_0;
                 FINITE_COMPLEX_EMBEDDINGS; COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. rpellx k (a:A) l IN ring_carrier(ring_of_integers k) /\
        rpellx k a l IN ring_carrier k`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `l:num`] RPELL_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 < Re((g1:A->complex) a)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&2 pow (2 * n)` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    UNDISCH_TAC `1 <= n` THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `eps = Re((g1:A->complex) a) + sqrt(Re(g1 a) pow 2 - &1)` THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`; `eps:real`]
    SNE_DENEF_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ub")
   (CONJUNCTS_THEN2 (LABEL_TAC "lb") (CONJUNCTS_THEN2 (LABEL_TAC "ge1")
   (CONJUNCTS_THEN2 (LABEL_TAC "mono") (LABEL_TAC "small")))))) THEN
  ABBREV_TAC `q = &2 pow (n - 1)` THEN
  SUBGOAL_THEN `&1 <= q /\ &2 pow (2 * n) = &4 * q pow 2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `2 * n = (n - 1) * 2 + 2` SUBST1_TAC THENL
     [UNDISCH_TAC `1 <= n` THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_ADD; GSYM REAL_POW_POW] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eps pow m < &2 * q *
      product (complex_embeddings k) (\h. norm((h:A->complex)(rpellx k a m)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\h:A->complex. norm(h(rpellx k a m))`;
                   `complex_embeddings k:(A->complex)->bool`; `g1:A->complex`;
                   `norm((g1:A->complex)(rpellx k a m))`; `&1 / &2`]
      SNE_PRODUCT_SPLIT_GE) THEN
    ASM_REWRITE_TAC[NORM_POS_LE; REAL_LE_REFL] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `h:A->complex` THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_LTE_TRANS THEN
      EXISTS_TAC `abs(Re((h:A->complex)(rpellx k a m)))` THEN
      ASM_SIMP_TAC[COMPLEX_NORM_GE_RE_IM];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `&1 / &2 = inv(&2)`; REAL_POW_INV] THEN
    ASM_REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= q ==> &0 < q`] THEN
    REMOVE_THEN "lb" (MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?u. ring_divides (ring_of_integers k) (rpellx k a m) u /\
        (u = ring_sub k (rpellx k a i) (rpellx k a j) \/
         u = ring_add k (rpellx k a i) (rpellx k (a:A) j))`
  (X_CHOOSE_THEN `u:A` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "u"))) THENL
   [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [EXISTS_TAC `ring_sub k (rpellx k a i) (rpellx k (a:A) j)`;
      EXISTS_TAC `ring_add k (rpellx k a i) (rpellx k (a:A) j)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:A->complex. h IN complex_embeddings k
        ==> norm(h u) <= norm(h(rpellx k a i)) + norm(h(rpellx k a j))`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `h:A->complex`; `rpellx k (a:A) i`;
                   `rpellx k (a:A) j`] SNE_EMBEDDING_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "u" (DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_DIVIDES_IN_CARRIER]; ALL_TAC] THEN
  ASM_CASES_TAC `u:A = ring_0 k` THENL
   [SUBGOAL_THEN
     `norm((g1:A->complex)(rpellx k a i)) = norm(g1(rpellx k a j))`
    MP_TAC THENL
     [REMOVE_THEN "u" MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `rpellx k (a:A) i`; `rpellx k (a:A) j`]
        RING_SUB_EQ_0) THEN
      MP_TAC(ISPECL [`k:A ring`; `rpellx k (a:A) i`; `rpellx k (a:A) j`]
        RING_ADD_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      FIRST_X_ASSUM(DISJ_CASES_TAC o GSYM o check (is_disj o concl)) THENL
       [AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[];
        SUBGOAL_THEN `ring_neg k (rpellx k a i) = rpellx k (a:A) j`
        (SUBST1_TAC o SYM) THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `rpellx k (a:A) i`;
                       `rpellx k (a:A) i`] SNE_EMBEDDING_CLAUSES) THEN
        ASM_SIMP_TAC[NORM_NEG]];
      ALL_TAC] THEN
    DISCH_TAC THEN ASM_CASES_TAC `j:num < i` THENL
     [REMOVE_THEN "mono" (MP_TAC o SPECL [`j:num`; `i:num`]) THEN
      ASM_REWRITE_TAC[REAL_LT_REFL];
      UNDISCH_TAC `j:num <= i` THEN UNDISCH_TAC `~(j:num < i)` THEN
      ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `rpellx k (a:A) m`; `u:A`]
    NF_DIVIDES_NORM_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\h:A->complex. norm(h u)`;
                 `complex_embeddings k:(A->complex)->bool`; `g1:A->complex`;
                 `&2 * eps pow i`; `&2`] SNE_PRODUCT_SPLIT_LE) THEN
  REWRITE_TAC[NORM_POS_LE] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS
       `norm((g1:A->complex)(rpellx k a i)) + norm(g1(rpellx k a j))` THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH
       `!x y a b. x <= a /\ y <= b /\ b <= a ==> x + y <= &2 * a`) THEN
      EXISTS_TAC `eps pow j` THEN REPEAT CONJ_TAC THENL
       [USE_THEN "ub" MATCH_ACCEPT_TAC; USE_THEN "ub" MATCH_ACCEPT_TAC;
        MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN
        ASM_REAL_ARITH_TAC];
      X_GEN_TAC `h:A->complex` THEN STRIP_TAC THEN
      TRANS_TAC REAL_LE_TRANS
       `norm((h:A->complex)(rpellx k a i)) + norm(h(rpellx k a j))` THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= &1 /\ y <= &1 ==> x + y <= &2`) THEN
      CONJ_TAC THEN USE_THEN "small" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `m:num <= i` ASSUME_TAC THENL
   [MATCH_MP_TAC SNE_EXP_BOUND THEN
    MAP_EVERY EXISTS_TAC [`eps:real`; `&4 * q pow 2`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LTE_TRANS THEN
      EXISTS_TAC `&2 * q * product (complex_embeddings k)
                    (\h. norm((h:A->complex)(rpellx k a m)))` THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `&2 * q * product (complex_embeddings k)
                    (\h. norm((h:A->complex) u))` THEN
      CONJ_TAC THENL
       [REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN ASM_REWRITE_TAC[];
        TRANS_TAC REAL_LE_TRANS `&2 * q * (&2 * eps pow i) * q` THEN
        CONJ_TAC THENL
         [REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
           [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC REAL_RING]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `i:num = m` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `i:num <= m` THEN UNDISCH_TAC `m:num <= i` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides (ring_of_integers k) (rpellx k a m) (rpellx k (a:A) j)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `rpellx k (a:A) m`;
                   `rpellx k (a:A) j`] SNE_PM_SELF) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "u" (DISJ_CASES_THEN (SUBST_ALL_TAC o SYM)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(rpellx k (a:A) j = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `ring_0 k:A`; `ring_0 k:A`]
      SNE_EMBEDDING_CLAUSES) THEN
    ASM_SIMP_TAC[RING_0] THEN DISCH_TAC THEN
    REMOVE_THEN "ge1" (MP_TAC o SPEC `j:num`) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `rpellx k (a:A) m`; `rpellx k (a:A) j`]
    NF_DIVIDES_NORM_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\h:A->complex. norm(h(rpellx k a j))`;
                 `complex_embeddings k:(A->complex)->bool`; `g1:A->complex`;
                 `eps pow j`; `&1`] SNE_PRODUCT_SPLIT_LE) THEN
  REWRITE_TAC[NORM_POS_LE] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[];
    REWRITE_TAC[REAL_POW_ONE; REAL_MUL_RID] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `m:num <= j` ASSUME_TAC THENL
   [MATCH_MP_TAC SNE_EXP_BOUND THEN
    MAP_EVERY EXISTS_TAC [`eps:real`; `&2 * q`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`&1`; `q:real`; `q:real`] REAL_LE_RMUL) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_MUL_LID; GSYM REAL_POW_2] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LTE_TRANS THEN
      EXISTS_TAC `&2 * q * product (complex_embeddings k)
                    (\h. norm((h:A->complex)(rpellx k a m)))` THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
        [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
      TRANS_TAC REAL_LE_TRANS `product (complex_embeddings k)
                    (\h. norm((h:A->complex)(rpellx k a j)))` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `j:num <= m` THEN UNDISCH_TAC `m:num <= j` THEN ARITH_TAC);;

let SNE_CONG_PM = prove
 (`!m i j l:num.
        ((i == l) (mod m) \/ (i + l == 0) (mod m)) /\
        ((j == l) (mod m) \/ (j + l == 0) (mod m))
        ==> (i == j) (mod m) \/ (i + j == 0) (mod m)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(TAUT
   `(a /\ c ==> e) /\ (a /\ d ==> f) /\ (b /\ c ==> f) /\ (b /\ d ==> e)
    ==> (a \/ b) /\ (c \/ d) ==> e \/ f`) THEN
  REPEAT CONJ_TAC THEN CONV_TAC NUMBER_RULE);;

let DENEF_INDEX_CONG = prove
 (`!k:A ring g1 a m i j.
        nf_totally_real k /\ g1 IN complex_embeddings k /\
        a IN ring_carrier(ring_of_integers k) /\
        &2 pow (2 * CARD(complex_embeddings k)) < Re(g1 a) /\
        (!g. g IN complex_embeddings k /\ ~(g = g1)
             ==> abs(Re(g a)) < &1 / &2) /\
        1 <= m /\
        (!g. g IN complex_embeddings k /\ ~(g = g1)
             ==> &1 / &2 < abs(Re(g(rpellx k a m)))) /\
        (ring_divides (ring_of_integers k) (rpellx k a m)
           (ring_sub k (rpellx k a i) (rpellx k a j)) \/
         ring_divides (ring_of_integers k) (rpellx k a m)
           (ring_add k (rpellx k a i) (rpellx k a j)))
        ==> (i == j) (mod m) \/ (i + j == 0) (mod m)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `number_field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[NF_TOTALLY_REAL_ALT]; ALL_TAC] THEN
  SUBGOAL_THEN `!l. rpellx k (a:A) l IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `l:num`] RPELL_INTEGRAL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `a:A`; `m:num`; `i:num`]
    SNE_RPELL_REDUCE) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `a:A`; `m:num`; `j:num`]
    SNE_RPELL_REDUCE) THEN
  ASM_REWRITE_TAC[RPELL_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `j':num`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `i':num`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_divides (ring_of_integers k) (rpellx k a m)
      (ring_sub k (rpellx k a i') (rpellx k (a:A) j')) \/
    ring_divides (ring_of_integers k) (rpellx k a m)
      (ring_add k (rpellx k a i') (rpellx k (a:A) j'))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[RING_OF_INTEGERS]
     (ISPECL [`ring_of_integers k:A ring`; `rpellx k (a:A) m`;
              `rpellx k (a:A) i'`; `rpellx k (a:A) j`; `rpellx k (a:A) j'`]
      SNE_PM_TRANS)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[RING_OF_INTEGERS]
     (ISPECL [`ring_of_integers k:A ring`; `rpellx k (a:A) m`;
              `rpellx k (a:A) i'`; `rpellx k (a:A) i`; `rpellx k (a:A) j`]
      SNE_PM_TRANS)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[RING_OF_INTEGERS]
     (ISPECL [`ring_of_integers k:A ring`; `rpellx k (a:A) m`;
              `rpellx k (a:A) i`; `rpellx k (a:A) i'`] SNE_PM_SYM)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `i':num = j'` SUBST_ALL_TAC THENL
   [DISJ_CASES_TAC(ARITH_RULE `j':num <= i' \/ i' <= j'`) THENL
     [MATCH_MP_TAC SNE_INDEX_CORE THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `g1:A->complex`; `a:A`; `m:num`] THEN
      ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC SNE_INDEX_CORE THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `g1:A->complex`; `a:A`; `m:num`] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REWRITE_RULE[RING_OF_INTEGERS]
       (ISPECL [`ring_of_integers k:A ring`; `rpellx k (a:A) m`;
                `rpellx k (a:A) i'`; `rpellx k (a:A) j'`] SNE_PM_SYM)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC SNE_CONG_PM THEN EXISTS_TAC `j':num` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Pigeonhole: Denef's parameter a, and multiples m with large conjugates    *)
(* of x_m (instead of Kronecker's theorem).                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The pigeonhole principle for points in a box, real and complex.           *)
(* ------------------------------------------------------------------------- *)

let SPG_DIV_LT = prove
 (`!a b eta. &0 < eta /\ abs(a / eta - b / eta) < &1 ==> abs(a - b) < eta`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a - b = (a / eta - b / eta) * eta` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < eta` THEN CONV_TAC REAL_FIELD;
    REWRITE_TAC[REAL_ABS_MUL] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < e ==> abs e = e`] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SIMP_TAC[REAL_LT_RMUL_EQ]]);;

let SPG_PIGEONHOLE = prove
 (`!(s:I->bool) (t:P->bool) (f:P->I->real) D eta.
        FINITE s /\ FINITE t /\ &0 < eta /\
        (!p i. p IN t /\ i IN s ==> abs(f p i) <= &D * eta) /\
        (2 * D + 1) EXP CARD s < CARD t
        ==> ?p q. p IN t /\ q IN t /\ ~(p = q) /\
                  !i. i IN s ==> abs(f p i - f q i) < eta`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\(p:P) (i:I). if i IN s then floor(f p i / eta + &D) else &0`;
    `t:P->bool`] CARD_IMAGE_EQ_INJ) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `~p /\ (~q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `!a b c:num. a <= b /\ b < c ==> ~(a = c)`) THEN
    EXISTS_TAC `(2 * D + 1) EXP CARD(s:I->bool)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`&0`; `2 * D + 1`; `IMAGE (&) (0..2 * D)`;
                   `CARD(s:I->bool)`; `s:I->bool`] HAS_SIZE_FUNSPACE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[HAS_SIZE] THEN
      MATCH_MP_TAC(REWRITE_RULE[HAS_SIZE] HAS_SIZE_IMAGE_INJ) THEN
      REWRITE_TAC[REAL_OF_NUM_EQ] THEN
      MP_TAC(SPECL [`0`; `2 * D`] HAS_SIZE_NUMSEG) THEN
      SIMP_TAC[HAS_SIZE; SUB_0];
      ALL_TAC] THEN
    REWRITE_TAC[HAS_SIZE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `p:P` THEN DISCH_TAC THEN
    CONJ_TAC THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:P`; `i:I`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPEC `f (p:P) (i:I) / eta + &D` FLOOR_POS) THEN ANTS_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `--d <= x ==> &0 <= x + d`) THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    REWRITE_TAC[IN_IMAGE; IN_NUMSEG; LE_0] THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
    MP_TAC(SPEC `f (p:P) (i:I) / eta + &D` FLOOR) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `f (p:P) (i:I) / eta <= &D` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN REAL_ARITH_TAC];
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:P` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:P` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `i:I`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN MATCH_MP_TAC SPG_DIV_LT THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `f (p:P) (i:I) / eta + &D` FLOOR) THEN
    MP_TAC(SPEC `f (q:P) (i:I) / eta + &D` FLOOR) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let SPG_PIGEONHOLE_COMPLEX = prove
 (`!(s:I->bool) (t:P->bool) (f:P->I->complex) D eta.
        FINITE s /\ FINITE t /\ &0 < eta /\
        (!p i. p IN t /\ i IN s ==> norm(f p i) <= &D * eta) /\
        (2 * D + 1) EXP (2 * CARD s) < CARD t
        ==> ?p q. p IN t /\ q IN t /\ ~(p = q) /\
                  !i. i IN s ==> norm(f p i - f q i) < &2 * eta`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(s:I->bool) CROSS (:bool)`; `t:P->bool`;
    `\(p:P) (ib:I#bool).
        if SND ib then Re(f p (FST ib)) else Im(f p (FST ib))`;
    `D:num`; `eta:real`] SPG_PIGEONHOLE) THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_BOOL; CARD_CROSS; CARD_BOOL] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_UNIV] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      ASM_MESON_TAC[COMPLEX_NORM_GE_RE_IM; REAL_LE_TRANS];
      ASM_MESON_TAC[MULT_SYM]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:P` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:P` THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_UNIV] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`i:I`; `T`] th) THEN
                            MP_TAC(SPECL [`i:I`; `F`] th)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `(f:P->I->complex) p i - f q i` COMPLEX_NORM_LE_RE_IM) THEN
    REWRITE_TAC[RE_SUB; IM_SUB] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* An algebraic integer large at one real embedding, small at the others.    *)
(* ------------------------------------------------------------------------- *)

let SPG_COUNT = prove
 (`!c n M.
        1 <= n /\ M = (16 * c + 1) EXP (n - 1)
        ==> (2 * (8 * M * c) + 1) EXP (n - 1) < (M + 1) EXP n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= M` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; EXP_EQ_0] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC LET_TRANS `M EXP n` THEN CONJ_TAC THENL
   [TRANS_TAC LE_TRANS `((16 * c + 1) * M) EXP (n - 1)` THEN CONJ_TAC THENL
     [REWRITE_TAC[EXP_MONO_LE] THEN DISJ1_TAC THEN
      UNDISCH_TAC `1 <= M` THEN ARITH_TAC;
      REWRITE_TAC[MULT_EXP] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o lhs o concl)) THEN
      SUBGOAL_THEN `n = SUC(n - 1)`
       (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THENL
       [UNDISCH_TAC `1 <= n` THEN ARITH_TAC;
        REWRITE_TAC[EXP; LE_REFL]]];
    REWRITE_TAC[EXP_MONO_LT] THEN UNDISCH_TAC `1 <= n` THEN ARITH_TAC]);;

let SPG_LINCOMB = prove
 (`!k:A ring (n:num) (w:num->A) (c:num->num).
        (!i. i < n ==> w i IN ring_carrier(ring_of_integers k))
        ==> ring_sum k {i | i < n}
              (\i. ring_mul k (ring_of_num k (c i)) (w i)) =
            ring_sum (ring_of_integers k) {i | i < n}
              (\i. ring_mul (ring_of_integers k) (ring_of_int k (&(c i)))
                            (w i)) /\
            ring_sum k {i | i < n}
              (\i. ring_mul k (ring_of_num k (c i)) (w i))
            IN ring_carrier(ring_of_integers k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[RING_OF_INTEGERS; RING_OF_INT_OF_NUM] THEN
  SUBGOAL_THEN
   `ring_sum (ring_of_integers k) {i | i < n}
      (\i. ring_mul k (ring_of_num k (c i)) (w i)) =
    ring_sum k {i | i < n}
      (\i. ring_mul k (ring_of_num k ((c:num->num) i)) ((w:num->A) i))`
  (SUBST1_TAC o SYM) THENL
   [MATCH_MP_TAC RING_SUM_RING_OF_INTEGERS THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_num k (c(i:num)):A`;
                   `(w:num->A) i`] RING_MUL) THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `(c:num->num) i`]
      RING_OF_NUM) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS];
    REWRITE_TAC[RING_SUM]]);;

let SPG_LINCOMB_BOUND = prove
 (`!k:A ring g (n:num) (w:num->A) (c:num->num) M.
        g IN complex_embeddings k /\
        (!i. i < n ==> w i IN ring_carrier k) /\
        (!i. i < n ==> c i <= M)
        ==> norm(g(ring_sum k {i | i < n}
                     (\i. ring_mul k (ring_of_num k (c i)) (w i)))) <=
            &M * sum {i | i < n} (\i. norm(g(w i)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    REWRITE_RULE[complex_embeddings; IN_ELIM_THM]) THEN
  FIRST_ASSUM(MP_TAC o ISPECL
   [`\i. ring_mul k (ring_of_num k ((c:num->num) i)) ((w:num->A) i)`;
    `{i:num | i < n}`] o MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[FINITE_NUMSEG_LT; COMPLEX_RING_SUM] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN
  MATCH_MP_TAC VSUM_NORM_LE THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NFHT_EMBEDDING) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_OF_NUM]) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_NUM] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[NORM_POS_LE; REAL_OF_NUM_LE]);;

let SPG_LINCOMB_INJ = prove
 (`!k:A ring (n:num) (w:num->A) (c:num->num) (d:num->num).
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w /\
        ring_sum k {i | i < n}
          (\i. ring_mul k (ring_of_num k (c i)) (w i)) =
        ring_sum k {i | i < n}
          (\i. ring_mul k (ring_of_num k (d i)) (w i))
        ==> !i. i < n ==> c i = d i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  MP_TAC(ISPECL [`ring_of_int k:int->A`; `integer_ring`;
                 `ring_of_integers k:A ring`; `n:num`; `w:num->A`;
                 `\i. &((c:num->num) i):int`; `\i. &((d:num->num) i):int`]
    FREE_BASIS_UNIQUE) THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV; INT_OF_NUM_EQ] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPEC `ring_of_integers k:A ring`
      RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `c:num->num`]
      SPG_LINCOMB) THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `d:num->num`]
      SPG_LINCOMB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    ASM_REWRITE_TAC[]]);;

let SPG_SMALL_ELEMENT = prove
 (`!k:A ring g1.
        nf_totally_real k /\ g1 IN complex_embeddings k
        ==> ?b. b IN ring_carrier(ring_of_integers k) /\ ~(b = ring_0 k) /\
                !g. g IN complex_embeddings k /\ ~(g = g1)
                    ==> norm(g b) < &1 / &8`,
  REWRITE_TAC[NF_TOTALLY_REAL_ALT] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `w:num->A` o MATCH_MP RING_OF_INTEGERS_FREE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NUMBER_FIELD_DEGREE_POS) THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. i < n ==> (w:num->A) i IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[FREE_BASIS_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n ==> (w:num->A) i IN ring_carrier k` ASSUME_TAC
  THENL [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `G = complex_embeddings (k:A ring) DELETE g1` THEN
  SUBGOAL_THEN `FINITE(G:(A->complex)->bool) /\ CARD G = n - 1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    FIRST_X_ASSUM(MP_TAC o check (is_binary "HAS_SIZE" o concl)) THEN
    REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\g:A->complex. sum {i | i < n} (\i. norm(g((w:num->A) i)))`;
    `G:(A->complex)->bool`] UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C0:real`) THEN
  MP_TAC(SPEC `C0:real` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `c:num`) THEN
  ABBREV_TAC `M = (16 * c + 1) EXP (n - 1)` THEN
  MP_TAC(SPECL [`c:num`; `n:num`; `M:num`] SPG_COUNT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`0`; `M + 1`; `0..M`; `n:num`; `{i:num | i < n}`]
    HAS_SIZE_FUNSPACE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[HAS_SIZE_NUMSEG_LT] THEN
    MP_TAC(SPECL [`0`; `M:num`] HAS_SIZE_NUMSEG) THEN REWRITE_TAC[SUB_0];
    REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`G:(A->complex)->bool`;
    `{d:num->num | (!i. i IN {i | i < n} ==> d i IN 0..M) /\
                   (!i. ~(i IN {i | i < n}) ==> d i = 0)}`;
    `\(d:num->num) (g:A->complex).
        Re(g(ring_sum k {i | i < n}
               (\i. ring_mul k (ring_of_num k (d i)) ((w:num->A) i))))`;
    `8 * M * c`; `&1 / &8`] SPG_PIGEONHOLE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    MAP_EVERY X_GEN_TAC [`d:num->num`; `g:A->complex`] THEN STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `norm((g:A->complex)
        (ring_sum k {i | i < n}
           (\i. ring_mul k (ring_of_num k (d i)) ((w:num->A) i))))` THEN
    REWRITE_TAC[COMPLEX_NORM_GE_RE_IM] THEN
    TRANS_TAC REAL_LE_TRANS
     `&M * sum {i | i < n} (\i. norm((g:A->complex)((w:num->A) i)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SPG_LINCOMB_BOUND THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `(g:A->complex) IN G` THEN EXPAND_TAC "G" THEN
      SIMP_TAC[IN_DELETE];
      REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
      MATCH_MP_TAC(REAL_ARITH
       `x <= m * c ==> x <= (&8 * m * c) * &1 / &8`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      ASM_SMT_TAC[REAL_LE_TRANS]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:num->num` (X_CHOOSE_THEN `d2:num->num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `~(ring_sum k {i | i < n}
        (\i. ring_mul k (ring_of_num k ((d1:num->num) i)) ((w:num->A) i)) =
      ring_sum k {i | i < n}
        (\i. ring_mul k (ring_of_num k ((d2:num->num) i)) (w i)))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(d1:num->num = d2)` THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `(i:num) < n` THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `d1:num->num`;
                   `d2:num->num`] SPG_LINCOMB_INJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `d1:num->num`]
    SPG_LINCOMB) THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`; `d2:num->num`]
    SPG_LINCOMB) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `x1 = ring_sum k {i | i < n}
          (\i. ring_mul k (ring_of_num k ((d1:num->num) i))
                         ((w:num->A) i))` THEN
  ABBREV_TAC
   `x2 = ring_sum k {i | i < n}
          (\i. ring_mul k (ring_of_num k ((d2:num->num) i))
                         ((w:num->A) i))` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x1:A) IN ring_carrier k /\ (x2:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `ring_sub k x1 x2:A` THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `x1:A`; `x2:A`] RING_SUB) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ASM_SIMP_TAC[RING_SUB_EQ_0];
    X_GEN_TAC `g:A->complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g:A->complex) IN real_embeddings k` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(g:A->complex) IN G` ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN ASM_REWRITE_TAC[IN_DELETE]; ALL_TAC] THEN
    SUBGOAL_THEN `real((g:A->complex)(ring_sub k x1 x2))` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_REAL_EMBEDDINGS; RING_SUB]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_NORM; SRL_RE_SUB] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex` o
      check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[]]);;

let SPG_LARGE_CONJUGATE = prove
 (`!k:A ring g1 b.
        number_field k /\ g1 IN complex_embeddings k /\
        b IN ring_carrier(ring_of_integers k) /\ ~(b = ring_0 k) /\
        (?g. g IN complex_embeddings k /\ ~(g = g1)) /\
        (!g. g IN complex_embeddings k /\ ~(g = g1) ==> norm(g b) < &1)
        ==> &1 < norm(g1 b)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `g0:A->complex` STRIP_ASSUME_TAC o
    check (is_exists o concl)) THEN
  REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:A->complex. g IN complex_embeddings k ==> norm(g b) <= &1`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_CASES_TAC `g:A->complex = g1` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?i j. i < j /\ ring_pow k b i = ring_pow k (b:A) j`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_pow k (b:A)`; `(:num)`] FINITE_IMAGE_INJ_EQ) THEN
    MATCH_MP_TAC(TAUT `~r /\ q /\ (~p ==> s) ==> (p ==> (q <=> r)) ==> s`) THEN
    REWRITE_TAC[GSYM INFINITE; num_INFINITE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{y | y IN ring_carrier(ring_of_integers k) /\
             !g. g IN complex_embeddings k
                 ==> norm((g:A->complex) y) <= &1}` THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS_BOUNDED_CONJUGATES_FINITE] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN
      X_GEN_TAC `m:num` THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `b:A`; `m:num`]
          RING_POW) THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS];
        X_GEN_TAC `h:A->complex` THEN DISCH_TAC THEN
        FIRST_ASSUM(MP_TAC o CONJUNCT1 o
          REWRITE_RULE[complex_embeddings; IN_ELIM_THM]) THEN
        DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
        ASM_SIMP_TAC[COMPLEX_RING_POW; COMPLEX_NORM_POW] THEN
        DISCH_THEN(K ALL_TAC) THEN MATCH_MP_TAC REAL_POW_1_LE THEN
        ASM_SIMP_TAC[NORM_POS_LE]];
      REWRITE_TAC[IN_UNIV; NOT_FORALL_THM; NOT_IMP] THEN MESON_TAC[LT_CASES]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (b:A) (j - i) = ring_1 k` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_pow k (b:A) i`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_1; FIELD_POW_EQ_0;
                 RING_MUL_RID; GSYM RING_POW_ADD;
                 ARITH_RULE `(a:num) < b ==> a + b - a = b`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g0:A->complex`; `b:A`; `j - i:num`]
    COMPLEX_EMBEDDINGS_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ ~q ==> ~(p ==> q)`) THEN CONJ_TAC THENL
   [UNDISCH_TAC `(i:num) < j` THEN ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `x < &1 ==> ~(x = &1)`) THEN ASM_SIMP_TAC[]]);;

let NF_TOTALLY_REAL_DENEF_ELEMENT = prove
 (`!k:A ring g1 B.
        nf_totally_real k /\ g1 IN complex_embeddings k
        ==> ?a. a IN ring_carrier(ring_of_integers k) /\ B < Re(g1 a) /\
                !g. g IN complex_embeddings k /\ ~(g = g1)
                    ==> abs(Re(g a)) < &1 / &8`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NF_TOTALLY_REAL_ALT]) THEN
  ASM_CASES_TAC `?g:A->complex. g IN complex_embeddings k /\ ~(g = g1)`
  THENL
   [ALL_TAC;
    MP_TAC(SPEC `B:real` REAL_ARCH_SIMPLE) THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    EXISTS_TAC `ring_of_num k (N + 1):A` THEN
    ASM_SIMP_TAC[NFHT_RING_OF_NUM] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP NFHT_EMBEDDING) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; RE_CX]) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN ASM_REAL_ARITH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`] SPG_SMALL_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `b:A`]
    SPG_LARGE_CONJUGATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:A->complex` THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `x < &1 / &8 ==> x < &1`) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(SPECL [`norm((g1:A->complex) b) pow 2`; `B:real`] REAL_ARCH_POW) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT_1 THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN(X_CHOOSE_TAC `j:num`)] THEN
  EXISTS_TAC `ring_pow k (b:A) (2 * (j + 1))` THEN
  SUBGOAL_THEN
   `!g:A->complex. g IN complex_embeddings k
                   ==> Re(g(ring_pow k b (2 * (j + 1)))) =
                       Re(g b) pow (2 * (j + 1)) /\
                       norm(g b) = abs(Re(g b))`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:A->complex) IN real_embeddings k` MP_TAC THENL
     [ASM_SIMP_TAC[]; REWRITE_TAC[IN_REAL_EMBEDDINGS]] THEN
    DISCH_THEN(MP_TAC o SPEC `b:A` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[REAL_NORM] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      REWRITE_RULE[complex_embeddings; IN_ELIM_THM]) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[COMPLEX_RING_POW] THEN DISCH_THEN(K ALL_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REAL]) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV)
      [GSYM th]) THEN
    REWRITE_TAC[GSYM CX_POW; RE_CX];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `b:A`; `2 * (j + 1)`]
      RING_POW) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `abs(Re((g1:A->complex) b)) = norm(g1 b)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_POW_POW] THEN
    ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LTE_TRANS `(norm((g1:A->complex) b) pow 2) pow j` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_MONO THEN
    CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_POW_LT_1 THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    X_GEN_TAC `g:A->complex` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex` o
      check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[REAL_ABS_POW] THEN
    TRANS_TAC REAL_LET_TRANS `abs(Re((g:A->complex) b)) pow 1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO_INV THEN
      REWRITE_TAC[REAL_ABS_POS] THEN
      CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
      UNDISCH_TAC `norm((g:A->complex) b) < &1 / &8` THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      UNDISCH_TAC `norm((g:A->complex) b) < &1 / &8` THEN
      ASM_REWRITE_TAC[REAL_POW_1]]]);;

(* ------------------------------------------------------------------------- *)
(* Multiples with all other conjugates of x_m away from 0 (replacing         *)
(* Kronecker's theorem in Denef's proof).                                    *)
(* ------------------------------------------------------------------------- *)

let SPG_CIRCLE_NORM = prove
 (`!alpha. abs alpha <= &1
           ==> norm(Cx alpha + ii * Cx(sqrt(&1 - alpha pow 2))) = &1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[complex_norm; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
              IM_MUL_II; REAL_NEG_0; REAL_ADD_RID; REAL_ADD_LID] THEN
  SUBGOAL_THEN `alpha pow 2 <= &1` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[SQRT_POW_2; REAL_SUB_LE] THEN
    REWRITE_TAC[REAL_ARITH `a + &1 - a = &1`; SQRT_1]]);;

let SPG_RPELL_CIRCLE = prove
 (`!k:A ring g a m.
        g IN real_embeddings k /\ a IN ring_carrier k /\ abs(Re(g a)) < &1
        ==> Re(g(rpellx k a m)) =
            Re((Cx(Re(g a)) + ii * Cx(sqrt(&1 - Re(g a) pow 2))) pow m)`,
  REWRITE_TAC[IN_REAL_EMBEDDINGS] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `a:A`; `m:num`]
    RPELL_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `(g:A->complex) a = Cx(Re(g a))` (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [th]) THENL
   [ASM_MESON_TAC[REAL]; ALL_TAC] THEN
  MP_TAC(SPECL [`Re((g:A->complex) a)`; `m:num`] RPELL_COMPLEX_SMALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[RE_CX]);;

let SPG_POWER_CLOSE = prove
 (`!z:complex p q.
        norm z = &1 /\ p < q /\ norm(z pow p - z pow q) < &1 / &2
        ==> &1 / &2 < Re(z pow (q - p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `z pow p - z pow q = z pow p * (Cx(&1) - z pow (q - p))`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[COMPLEX_SUB_LDISTRIB; COMPLEX_MUL_RID;
                GSYM COMPLEX_POW_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN UNDISCH_TAC `(p:num) < q` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_binary "real_lt" o concl)) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; REAL_POW_ONE;
                  REAL_MUL_LID] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `Cx(&1) - z pow (q - p)` COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[RE_SUB; RE_CX] THEN ASM_REAL_ARITH_TAC);;

let RPELL_GOOD_MULTIPLE = prove
 (`!k:A ring g1 a m0.
        nf_totally_real k /\ g1 IN complex_embeddings k /\
        a IN ring_carrier(ring_of_integers k) /\ &1 < Re(g1 a) /\
        (!g. g IN complex_embeddings k /\ ~(g = g1)
             ==> abs(Re(g a)) < &1) /\
        1 <= m0
        ==> ?m. 1 <= m /\ m0 divides m /\
                !g. g IN complex_embeddings k /\ ~(g = g1)
                    ==> &1 / &2 < abs(Re(g(rpellx k a m)))`,
  REWRITE_TAC[NF_TOTALLY_REAL_ALT] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `G = complex_embeddings (k:A ring) DELETE g1` THEN
  SUBGOAL_THEN `FINITE(G:(A->complex)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    ASM_SIMP_TAC[FINITE_DELETE; FINITE_COMPLEX_EMBEDDINGS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN G
        ==> (g:A->complex) IN real_embeddings k /\ abs(Re(g a)) < &1`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[IN_DELETE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `w = \g:A->complex.
          (Cx(Re(g a)) + ii * Cx(sqrt(&1 - Re(g a) pow 2))) pow m0` THEN
  SUBGOAL_THEN
   `!g:A->complex. g IN G ==> norm((w:(A->complex)->complex) g) = &1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "w" THEN
    REWRITE_TAC[COMPLEX_NORM_POW] THEN
    MATCH_MP_TAC(MESON[REAL_POW_ONE] `x = &1 ==> x pow n = &1`) THEN
    MATCH_MP_TAC SPG_CIRCLE_NORM THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?p q. p < q /\
          !g:A->complex. g IN G ==> norm(w g pow p - w g pow q) < &1 / &2`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`G:(A->complex)->bool`;
      `0..(2 * 4 + 1) EXP (2 * CARD(G:(A->complex)->bool))`;
      `\(q:num) (g:A->complex). (w:(A->complex)->complex) g pow q`;
      `4`; `&1 / &4`] SPG_PIGEONHOLE_COMPLEX) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [CONV_TAC REAL_RAT_REDUCE_CONV;
        ASM_SIMP_TAC[COMPLEX_NORM_POW; REAL_POW_ONE] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV;
        ARITH_TAC];
      ALL_TAC] THEN
    CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `q:num`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ARITH_RULE `~(p:num = q) ==> p < q \/ q < p`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`p:num`; `q:num`];
      MAP_EVERY EXISTS_TAC [`q:num`; `p:num`] THEN
      ONCE_REWRITE_TAC[NORM_SUB]] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `m0 * (q - p):num` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; MULT_EQ_0] THEN
    MAP_EVERY UNDISCH_TAC [`1 <= m0`; `(p:num) < q`] THEN ARITH_TAC;
    NUMBER_TAC;
    X_GEN_TAC `g:A->complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g:A->complex) IN G` ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN ASM_REWRITE_TAC[IN_DELETE]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `a:A`; `m0 * (q - p):num`]
      SPG_RPELL_CIRCLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
    MATCH_MP_TAC(REAL_ARITH `a < x ==> a < abs x`) THEN
    MATCH_MP_TAC SPG_POWER_CLOSE THEN
    UNDISCH_TAC `norm((w:(A->complex)->complex) g) = &1` THEN
    UNDISCH_TAC
     `norm((w:(A->complex)->complex) g pow p - w g pow q) < &1 / &2` THEN
    EXPAND_TAC "w" THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Denef's Main Lemma: the conditions force rational integers.               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Closure of O_k, divisibility and real estimates.                          *)
(* ------------------------------------------------------------------------- *)

let SDS_DIVIDES_SPLIT = prove
 (`!r a b c z:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        ring_divides r (ring_mul r a (ring_mul r b c)) z
        ==> ring_divides r (ring_mul r a b) z /\
            ring_divides r (ring_mul r a c) z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_DIVIDES_TRANS THEN
  EXISTS_TAC `ring_mul r a (ring_mul r b c):A` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_MUL] THENL
   [EXISTS_TAC `c:A`; EXISTS_TAC `b:A`] THEN
  ASM_REWRITE_TAC[] THEN RING_TAC);;

let SDS_DOUBLE_LE_POW2 = prove
 (`!i. 2 * i <= 2 EXP i`,
  INDUCT_TAC THEN REWRITE_TAC[EXP; MULT_CLAUSES; ARITH] THEN
  MP_TAC(SPEC `i:num` LT_POW2_REFL) THEN ARITH_TAC);;

let SDS_POW_BOUND = prove
 (`!p q e c n.
        &0 <= p /\ &0 <= q /\ &0 <= e /\ e <= p + q /\
        (&2 * p) pow n < c /\ (&2 * q) pow n < c
        ==> e pow n < c`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `p <= q:real` THENL
   [TRANS_TAC REAL_LET_TRANS `(&2 * q) pow n`;
    TRANS_TAC REAL_LET_TRANS `(&2 * p) pow n`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC);;

let SDS_PRODUCT_LT = prove
 (`!s (f:B->real) c.
        FINITE s /\ ~(s = {}) /\
        (!x. x IN s ==> &0 <= f x /\ f x pow CARD s < c)
        ==> product s f < c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (f:B->real) s` SUP_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  TRANS_TAC REAL_LET_TRANS `(f:B->real) y pow CARD(s:B->bool)` THEN
  ASM_SIMP_TAC[] THEN ASM_SIMP_TAC[GSYM PRODUCT_CONST] THEN
  MATCH_MP_TAC PRODUCT_LE THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Denef's congruences (16), (17) and (18) in an arbitrary ring.             *)
(* ------------------------------------------------------------------------- *)

let SDS_CONG_DIVIDES = prove
 (`!r:A ring m i j.
        (i == j) (mod m) \/ (i + j == 0) (mod m)
        ==> ring_divides r (ring_of_num r m)
              (ring_sub r (ring_of_num r i) (ring_of_num r j)) \/
            ring_divides r (ring_of_num r m)
              (ring_add r (ring_of_num r i) (ring_of_num r j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[num_congruent; int_congruent] THEN
  MATCH_MP_TAC(TAUT `(a ==> c) /\ (b ==> d) ==> a \/ b ==> c \/ d`) THEN
  CONJ_TAC THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
  ASM_SIMP_TAC[ring_divides; RING_OF_NUM; RING_SUB; RING_ADD] THEN
  EXISTS_TAC `ring_of_int r d:A` THEN REWRITE_TAC[RING_OF_INT] THEN
  REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; GSYM RING_OF_INT_SUB;
              GSYM RING_OF_INT_ADD; GSYM RING_OF_INT_MUL] THEN
  AP_TERM_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; INT_SUB_RZERO]);;

let SDS_DIVIDES_SQUARE = prove
 (`!r z yh v ym:A.
        yh IN ring_carrier r /\ ym IN ring_carrier r /\
        (z = yh \/ z = ring_neg r yh) /\ (v = ym \/ v = ring_neg r ym) /\
        ring_divides r (ring_pow r z 2) v
        ==> ring_divides r (ring_pow r yh 2) ym`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_divides r (ring_pow r yh 2) (v:A)` MP_TAC THENL
   [SUBGOAL_THEN `ring_pow r z 2 = ring_pow r yh 2:A` (fun th ->
      REWRITE_TAC[SYM th] THEN ASM_REWRITE_TAC[]) THEN
    UNDISCH_TAC `z = yh \/ z = ring_neg r yh:A` THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN RING_TAC;
    UNDISCH_TAC `v = ym \/ v = ring_neg r ym:A` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_DIVIDES_NEG_EQ; RING_POW]]);;

let SDS_PELL_SIXTEEN = prove
 (`!r b xi z t:A j.
        b IN ring_carrier r /\ xi IN ring_carrier r /\
        ring_divides r z (ring_sub r b (ring_1 r)) /\
        (t = rpelly r b j \/ t = ring_neg r (rpelly r b j)) /\
        ring_divides r z (ring_sub r t xi)
        ==> ring_divides r z (ring_sub r xi (ring_of_num r j)) \/
            ring_divides r z (ring_add r xi (ring_of_num r j))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_DIVIDES_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `b:A`; `j:num`] RPELL_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_divides r z (ring_sub r (rpelly r b j) (ring_of_num r j):A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_DIVIDES_TRANS THEN
    EXISTS_TAC `ring_sub r b (ring_1 r):A` THEN
    ASM_SIMP_TAC[RPELL_Y_LINEAR];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [DISJ1_TAC THEN
    SUBGOAL_THEN
     `ring_sub r xi (ring_of_num r j):A =
      ring_sub r (ring_sub r (rpelly r b j) (ring_of_num r j))
                 (ring_sub r (rpelly r b j) xi)`
    SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[RING_DIVIDES_SUB]];
    DISJ2_TAC THEN
    SUBGOAL_THEN
     `ring_add r xi (ring_of_num r j):A =
      ring_neg r (ring_add r (ring_sub r (rpelly r b j) (ring_of_num r j))
                 (ring_sub r (ring_neg r (rpelly r b j)) xi))`
    SUBST1_TAC THENL
     [RING_TAC; ASM_SIMP_TAC[RING_DIVIDES_NEG; RING_DIVIDES_ADD]]]);;

let SDS_PELL_SEVENTEEN = prove
 (`!r a b u s x:A m i j.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        (u = rpellx r a m \/ u = ring_neg r (rpellx r a m)) /\
        (s = rpellx r b j \/ s = ring_neg r (rpellx r b j)) /\
        (x = rpellx r a i \/ x = ring_neg r (rpellx r a i)) /\
        ring_divides r u (ring_sub r b a) /\
        ring_divides r u (ring_sub r s x)
        ==> ring_divides r (rpellx r a m)
              (ring_sub r (rpellx r a i) (rpellx r a j)) \/
            ring_divides r (rpellx r a m)
              (ring_add r (rpellx r a i) (rpellx r a j))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY (fun (c,m) ->
    MP_TAC(ISPECL [`r:A ring`; c; m] RPELL_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [`a:A`,`m:num`; `a:A`,`i:num`; `a:A`,`j:num`; `b:A`,`j:num`] THEN
  SUBGOAL_THEN
   `!e:A. ring_divides r u e ==> ring_divides r (rpellx r a m) e`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP RING_DIVIDES_IN_CARRIER th)) THEN
    STRIP_TAC THEN
    UNDISCH_TAC `u = rpellx r a m \/ u = ring_neg r (rpellx r a m):A` THEN
    STRIP_TAC THEN ASM_SMT_TAC[RING_DIVIDES_NEG_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides r (rpellx r a m)
      (ring_sub r (rpellx r b j) (rpellx r a j):A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `b:A`; `a:A`; `rpellx r a m:A`; `j:num`]
      RPELL_CONG) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides r (rpellx r a m) (ring_sub r s x:A)` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    free_in `u:A` (concl th)))) THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC)) THEN DISCH_TAC THENL
   [DISJ1_TAC THEN
    SUBGOAL_THEN
     `ring_sub r (rpellx r a i) (rpellx r a j):A =
      ring_sub r (ring_sub r (rpellx r b j) (rpellx r a j))
                 (ring_sub r (rpellx r b j) (rpellx r a i))`
    SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[RING_DIVIDES_SUB]];
    DISJ2_TAC THEN
    SUBGOAL_THEN
     `ring_add r (rpellx r a i) (rpellx r a j):A =
      ring_neg r (ring_add r
        (ring_sub r (ring_neg r (rpellx r b j)) (rpellx r a i))
        (ring_sub r (rpellx r b j) (rpellx r a j)))`
    SUBST1_TAC THENL
     [RING_TAC; ASM_SIMP_TAC[RING_DIVIDES_NEG; RING_DIVIDES_ADD]];
    DISJ2_TAC THEN
    SUBGOAL_THEN
     `ring_add r (rpellx r a i) (rpellx r a j):A =
      ring_sub r (ring_sub r (rpellx r b j) (ring_neg r (rpellx r a i)))
                 (ring_sub r (rpellx r b j) (rpellx r a j))`
    SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[RING_DIVIDES_SUB]];
    DISJ1_TAC THEN
    SUBGOAL_THEN
     `ring_sub r (rpellx r a i) (rpellx r a j):A =
      ring_add r
        (ring_sub r (ring_neg r (rpellx r b j)) (ring_neg r (rpellx r a i)))
        (ring_sub r (rpellx r b j) (rpellx r a j))`
    SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[RING_DIVIDES_ADD]]]);;

let SDS_PELL_EIGHTEEN = prove
 (`!r z yh xi p q:A.
        yh IN ring_carrier r /\ xi IN ring_carrier r /\
        p IN ring_carrier r /\ q IN ring_carrier r /\
        (z = yh \/ z = ring_neg r yh) /\
        (ring_divides r z (ring_sub r xi p) \/
         ring_divides r z (ring_add r xi p)) /\
        (ring_divides r yh (ring_sub r q p) \/
         ring_divides r yh (ring_add r q p))
        ==> ring_divides r z (ring_sub r xi q) \/
            ring_divides r z (ring_add r xi q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!e:A. e IN ring_carrier r
          ==> (ring_divides r yh e <=> ring_divides r z e)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `z = yh \/ z = ring_neg r yh:A` THEN
    STRIP_TAC THEN ASM_SMT_TAC[RING_DIVIDES_NEG_EQ];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_divides r yh (ring_sub r q p) \/
    ring_divides r yh (ring_add r q p:A)` THEN
  ASM_SIMP_TAC[RING_SUB; RING_ADD] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN ASSUME_TAC o
    check (free_in `xi:A` o concl)) THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
   [DISJ1_TAC THEN
    SUBGOAL_THEN
     `ring_sub r xi q:A = ring_sub r (ring_sub r xi p) (ring_sub r q p)`
    SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[RING_DIVIDES_SUB]];
    DISJ2_TAC THEN
    SUBGOAL_THEN
     `ring_add r xi q:A = ring_add r (ring_sub r xi p) (ring_add r q p)`
    SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[RING_DIVIDES_ADD]];
    DISJ2_TAC THEN
    SUBGOAL_THEN
     `ring_add r xi q:A = ring_add r (ring_add r xi p) (ring_sub r q p)`
    SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[RING_DIVIDES_ADD]];
    DISJ1_TAC THEN
    SUBGOAL_THEN
     `ring_sub r xi q:A = ring_sub r (ring_add r xi p) (ring_add r q p)`
    SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[RING_DIVIDES_SUB]]]);;

(* ------------------------------------------------------------------------- *)
(* The embeddings and the norm estimate (Denef's Lemma 8).                   *)
(* ------------------------------------------------------------------------- *)

let SDS_EMBEDDING_NUM = prove
 (`!k:A ring g x n.
        g IN complex_embeddings k /\ x IN ring_carrier k
        ==> norm(g(ring_sub k x (ring_of_num k n))) <= norm(g x) + &n /\
            norm(g(ring_add k x (ring_of_num k n))) <= norm(g x) + &n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
    REWRITE_RULE[complex_embeddings; IN_ELIM_THM]) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
    MATCH_MP RING_HOMOMORPHISM_ADD th; RING_OF_NUM;
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
  REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM] THEN
  REWRITE_TAC[GSYM complex_sub] THEN
  MATCH_MP_TAC(NORM_ARITH
   `!c z:complex e.
        norm c = e
        ==> norm(z - c) <= norm z + e /\ norm(z + c) <= norm z + e`) THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM]);;

let SDS_INDEX_LE = prove
 (`!k:A ring g a i.
        g IN complex_embeddings k /\ a IN ring_carrier k /\
        real(g a) /\ &2 < Re(g a)
        ==> &i <= norm(g(rpellx k a i))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RPELL_EMBEDDING] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o GEN_REWRITE_RULE I [REAL] o
    check (is_comb o concl)) THEN
  ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
  ABBREV_TAC `alpha = Re(g(a:A))` THEN
  MP_TAC(ISPECL [`alpha:real`; `alpha + sqrt(alpha pow 2 - &1)`; `i:num`]
    RPELL_LARGE_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `~(i = 0)` THEN ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPEC `rpellx complex_ring (Cx alpha) i` COMPLEX_NORM_GE_RE_IM) THEN
  MP_TAC(SPEC `i:num` SDS_DOUBLE_LE_POW2) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW] THEN
  MP_TAC(SPECL [`i:num`; `&2`; `alpha + sqrt(alpha pow 2 - &1)`]
    REAL_POW_LE2) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let SDS_NORM_STEP = prove
 (`!k:A ring g1 xi x z i.
        number_field k /\ g1 IN complex_embeddings k /\
        xi IN ring_carrier(ring_of_integers k) /\
        x IN ring_carrier(ring_of_integers k) /\
        z IN ring_carrier(ring_of_integers k) /\ ~(z = ring_0 k) /\
        &i <= norm(g1 x) /\
        ring_divides (ring_of_integers k)
         (ring_mul k
           (ring_pow k (ring_of_num k 2) (CARD(complex_embeddings k) + 1))
           (ring_mul k
             (ring_product k (0..CARD(complex_embeddings k) - 1)
               (\j. ring_pow k (ring_add k xi (ring_of_num k j))
                               (CARD(complex_embeddings k))))
             (ring_product k (0..CARD(complex_embeddings k) - 1)
               (\j. ring_pow k (ring_add k x (ring_of_num k j))
                               (CARD(complex_embeddings k))))))
         z /\
        (ring_divides (ring_of_integers k) z
           (ring_sub k xi (ring_of_num k i)) \/
         ring_divides (ring_of_integers k) z
           (ring_add k xi (ring_of_num k i)))
        ==> xi = ring_of_num k i \/ xi = ring_neg k (ring_of_num k i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`ring_of_integers k:A ring`;
    `ring_pow k (ring_of_num k 2) (CARD(complex_embeddings(k:A ring)) + 1)`;
    `ring_product k (0..CARD(complex_embeddings(k:A ring)) - 1)
       (\j. ring_pow k (ring_add k xi (ring_of_num k j))
                       (CARD(complex_embeddings k))):A`;
    `ring_product k (0..CARD(complex_embeddings(k:A ring)) - 1)
       (\j. ring_pow k (ring_add k x (ring_of_num k j))
                       (CARD(complex_embeddings k))):A`;
    `z:A`] SDS_DIVIDES_SPLIT) THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC IN_SUBRING_PRODUCT THEN
        REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN GEN_TAC THEN DISCH_TAC THEN
        BETA_TAC) THEN
    MATCH_MP_TAC IN_SUBRING_POW THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; NFV_INTEGERS];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `xi:A`; `z:A`] DENEF_DIVIDES_CONJUGATE_BOUND) THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `z:A`] DENEF_DIVIDES_CONJUGATE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `g1:A->complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!e. e IN ring_carrier(ring_of_integers k) /\
        ring_divides (ring_of_integers k) z e /\
        (!g. g IN complex_embeddings k ==> norm(g e) <= norm(g xi) + &i)
        ==> e = ring_0 (k:A ring)`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:A` THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `e:A`] NF_DIVIDES_NORM_LE) THEN
    ASM_REWRITE_TAC[REAL_NOT_LE] THEN MATCH_MP_TAC SDS_PRODUCT_LT THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC SDS_POW_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`norm((g:A->complex) xi)`; `norm((g1:A->complex) x)`] THEN
    ASM_SIMP_TAC[NORM_POS_LE] THEN
    TRANS_TAC REAL_LE_TRANS `norm((g:A->complex) xi) + &i` THEN
    ASM_SIMP_TAC[REAL_LE_LADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `(xi:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NFV_INTEGERS]; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [DISJ1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `xi:A`; `ring_of_num k i:A`] RING_SUB_EQ_0) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN(SUBST1_TAC o SYM);
    DISJ2_TAC THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
    MATCH_MP_TAC RING_RNEG_UNIQUE THEN ASM_REWRITE_TAC[RING_OF_NUM]] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[NFV_INTEGERS; SDS_EMBEDDING_NUM]);;

(* ------------------------------------------------------------------------- *)
(* Denef's Main Lemma, first half: xi is a rational integer.                 *)
(* ------------------------------------------------------------------------- *)

let DENEF_COND_INTEGER = prove
 (`!k:A ring g1 a xi x y w z u v s t b.
        nf_totally_real k /\ g1 IN complex_embeddings k /\
        a IN ring_carrier(ring_of_integers k) /\
        &2 pow (2 * CARD(complex_embeddings k)) < Re(g1 a) /\
        (!g. g IN complex_embeddings k /\ ~(g = g1)
             ==> abs(Re(g a)) < &1 / &8) /\
        xi IN ring_carrier(ring_of_integers k) /\
        denef_cond k g1 a xi x y w z u v s t b
        ==> ?m. xi = ring_of_int k m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[denef_cond] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `number_field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[NF_TOTALLY_REAL_ALT]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[NFV_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings k /\ ~(g = g1)
        ==> abs(Re(g(a:A))) < &1 / &2`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN TRANS_TAC REAL_LT_TRANS `&1 / &8` THEN
    ASM_SIMP_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  (* The solutions of the Pell equations (Denef's Lemma 3) *)
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`; `x:A`; `y:A`]
    RPELL_SOLUTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`; `w:A`; `z:A`]
    RPELL_SOLUTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:num`
    (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`; `u:A`; `v:A`]
    RPELL_SOLUTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `b:A`; `s:A`; `t:A`]
    RPELL_SOLUTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  (* z is nonzero, hence so is y_h(a), and m is positive *)
  SUBGOAL_THEN `~(z:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_divides (ring_of_integers k) (ring_pow k z 2) (v:A)` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `v:A`] RING_DIVIDES_ZERO) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(rpelly k a h:A = ring_0 k)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(z:A = ring_0 k)` THEN
    UNDISCH_TAC `z = rpelly k a h \/ z = ring_neg k (rpelly k a h):A` THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `h:num`] RPELL_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[RING_NEG_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= m <=> ~(m = 0)`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(v:A = ring_0 k)` THEN
    UNDISCH_TAC `v = rpelly k a 0 \/ v = ring_neg k (rpelly k a 0):A` THEN
    REWRITE_TAC[RPELL_CLAUSES] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[RING_NEG_0];
    ALL_TAC] THEN
  (* Denef's (16): j = +-xi mod z *)
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `b:A`; `xi:A`; `z:A`; `t:A`;
                 `j:num`] SDS_PELL_SIXTEEN) THEN
  ASM_REWRITE_TAC[RPELL_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  DISCH_TAC THEN
  (* Matiyasevich's lemma: y_h(a) divides m *)
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `a:A`; `h:num`; `m:num`]
    RPELL_MATIYASEVICH) THEN
  ASM_SIMP_TAC[RPELL_RING_OF_INTEGERS; RING_OF_INTEGERS;
               INTEGRAL_DOMAIN_RING_OF_INTEGERS; NUMBER_FIELD_IMP_FIELD] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `z:A`; `rpelly k a h:A`;
                   `v:A`; `rpelly k a m:A`] SDS_DIVIDES_SQUARE) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS; RPELL_INTEGRAL];
    DISCH_TAC] THEN
  (* Denef's (17) and Lemma 5, then i = +-j mod y_h(a) *)
  SUBGOAL_THEN
   `ring_divides (ring_of_integers k) (rpelly k a h)
      (ring_sub k (ring_of_num k i) (ring_of_num k j)) \/
    ring_divides (ring_of_integers k) (rpelly k a h)
      (ring_add k (ring_of_num k i) (ring_of_num k j):A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `a:A`; `b:A`; `u:A`; `s:A`;
                   `x:A`; `m:num`; `i:num`; `j:num`] SDS_PELL_SEVENTEEN) THEN
    ASM_REWRITE_TAC[RPELL_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`; `m:num`; `i:num`;
                   `j:num`] DENEF_INDEX_CONG) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `g:A->complex` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex` o check (fun th ->
        free_in `u:A` (concl th) && is_forall(concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `u = rpellx k a m \/ u = ring_neg k (rpellx k a m):A` THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
      ASM_SIMP_TAC[SEM_EMBEDDING_CLAUSES; RPELL_CARRIER; RE_NEG;
                   REAL_ABS_NEG];
      DISCH_THEN(MP_TAC o ISPEC `ring_of_integers k:A ring` o
        MATCH_MP SDS_CONG_DIVIDES) THEN
      REWRITE_TAC[RING_OF_INTEGERS] THEN
      MATCH_MP_TAC(TAUT `(a ==> c) /\ (b ==> d) ==> a \/ b ==> c \/ d`) THEN
      CONJ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_DIVIDES_TRANS THEN
      EXISTS_TAC `ring_of_num k m:A` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* Denef's (18): i = +-xi mod z *)
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `z:A`; `rpelly k a h:A`;
                 `xi:A`; `ring_of_num k j:A`; `ring_of_num k i:A`]
    SDS_PELL_EIGHTEEN) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS; RPELL_INTEGRAL; NFV_INTEGERS] THEN
  DISCH_TAC THEN
  (* The norm estimate (Lemma 8) forces xi = +-i *)
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `xi:A`; `x:A`; `z:A`; `i:num`]
    SDS_NORM_STEP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [SUBGOAL_THEN `&i <= norm((g1:A->complex)(rpellx k a i))` MP_TAC THENL
     [MATCH_MP_TAC SDS_INDEX_LE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPEC `g1:A->complex` o CONJUNCT2 o
          GEN_REWRITE_RULE I [NF_TOTALLY_REAL_ALT]) THEN
        ASM_REWRITE_TAC[IN_REAL_EMBEDDINGS] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        TRANS_TAC REAL_LET_TRANS
         `&2 pow (2 * CARD(complex_embeddings(k:A ring)))` THEN
        ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
        MP_TAC(SPEC `2 * CARD(complex_embeddings(k:A ring))`
          SDS_DOUBLE_LE_POW2) THEN
        MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> 2 * 2 * n <= e ==> 2 <= e`) THEN
        ASM_SIMP_TAC[CARD_EQ_0; FINITE_COMPLEX_EMBEDDINGS] THEN
        REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
        EXISTS_TAC `g1:A->complex` THEN ASM_REWRITE_TAC[]];
      UNDISCH_TAC `x = rpellx k a i \/ x = ring_neg k (rpellx k a i):A` THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
      ASM_SIMP_TAC[SEM_EMBEDDING_CLAUSES; RPELL_CARRIER; NORM_NEG]];
    STRIP_TAC THENL
     [EXISTS_TAC `&i:int`; EXISTS_TAC `-- &i:int`] THEN
    ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_INT_NEG]]);;

(* ------------------------------------------------------------------------- *)
(* Denef's Main Lemma: every positive integer satisfies the conditions       *)
(* (with Denef's Lemma 1(10) and Lemma 7).                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Denef's Lemma 1(10): the pairs (x_m,y_m) modulo e repeat, and the         *)
(* subtraction formula takes a repetition (i,j) to e | y_(j-i).              *)
(* ------------------------------------------------------------------------- *)

let SDN_PIGEONHOLE = prove
 (`!f:num->B s. FINITE s /\ (!n. f n IN s) ==> ?i j. i < j /\ f i = f j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(IMAGE (f:num->B) (:num))` MP_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:B->bool` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~q ==> ~p) ==> p ==> q`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:num->B`; `(:num)`] FINITE_IMAGE_INJ_EQ) THEN
  REWRITE_TAC[IN_UNIV; REWRITE_RULE[INFINITE] num_INFINITE] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC WLOG_LT THEN ASM_MESON_TAC[]);;

let SDN_Y_DIVISIBLE_GEN = prove
 (`!r a e:A.
        a IN ring_carrier r /\ e IN ring_carrier r /\
        FINITE(ring_carrier(quotient_ring r (ideal_generated r {e})))
        ==> ?m. 1 <= m /\ ring_divides r e (rpelly r a m)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `J = ideal_generated r {e:A}` THEN
  SUBGOAL_THEN `ring_ideal r (J:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\m. ring_coset r J (rpellx r a m:A),ring_coset r J (rpelly r a m:A)`;
    `ring_carrier(quotient_ring r J) CROSS
     ring_carrier(quotient_ring r (J:A->bool))`] SDN_PIGEONHOLE) THEN
  ASM_SIMP_TAC[FINITE_CROSS; IN_CROSS; PAIR_EQ] THEN ANTS_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[QUOTIENT_RING; IN_ELIM_THM] THEN
    ASM_MESON_TAC[RPELL_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `i:num`] RPELL_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `j:num`] RPELL_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A->bool`; `rpellx r a i:A`;
                 `rpellx r a j:A`] RING_COSET_EQ) THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A->bool`; `rpelly r a i:A`;
                 `rpelly r a j:A`] RING_COSET_EQ) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "J" THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `j - i:num` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `j:num`; `i:num`] RPELL_SUB) THEN
  ASM_SIMP_TAC[LT_IMP_LE] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_sub r (ring_mul r (rpellx r a i) (rpelly (r:A ring) (a:A) j))
               (ring_mul r (rpellx r a j) (rpelly r a i)) =
    ring_sub r
     (ring_mul r (ring_sub r (rpellx r a i) (rpellx r a j)) (rpelly r a i))
     (ring_mul r (rpellx r a i) (ring_sub r (rpelly r a i) (rpelly r a j)))`
  SUBST1_TAC THENL
   [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    MATCH_MP_TAC RING_DIVIDES_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_DIVIDES_RMUL; MATCH_MP_TAC RING_DIVIDES_LMUL] THEN
    ASM_REWRITE_TAC[]]);;

let RPELL_Y_DIVISIBLE = prove
 (`!k:A ring a e.
        number_field k /\ a IN ring_carrier(ring_of_integers k) /\
        e IN ring_carrier(ring_of_integers k) /\ ~(e = ring_0 k)
        ==> ?m. 1 <= m /\ ring_divides (ring_of_integers k) e (rpelly k a m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `a:A`; `e:A`]
    SDN_Y_DIVISIBLE_GEN) THEN
  ASM_REWRITE_TAC[RPELL_RING_OF_INTEGERS] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `e:A`] IDEAL_GENERATED_EQ_0) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* Closure of O_k under the operations of k.                                 *)
(* ------------------------------------------------------------------------- *)

let SDN_INTEGRAL_CLOSED = prove
 (`(!k:A ring. ring_1 k IN ring_carrier(ring_of_integers k)) /\
   (!k:A ring n. ring_of_num k n IN ring_carrier(ring_of_integers k)) /\
   (!k:A ring x y.
        x IN ring_carrier(ring_of_integers k) /\
        y IN ring_carrier(ring_of_integers k)
        ==> ring_add k x y IN ring_carrier(ring_of_integers k)) /\
   (!k:A ring x y.
        x IN ring_carrier(ring_of_integers k) /\
        y IN ring_carrier(ring_of_integers k)
        ==> ring_sub k x y IN ring_carrier(ring_of_integers k)) /\
   (!k:A ring x y.
        x IN ring_carrier(ring_of_integers k) /\
        y IN ring_carrier(ring_of_integers k)
        ==> ring_mul k x y IN ring_carrier(ring_of_integers k)) /\
   (!k:A ring x n.
        x IN ring_carrier(ring_of_integers k)
        ==> ring_pow k x n IN ring_carrier(ring_of_integers k)) /\
   (!k:A ring s (f:num->A).
        (!i. i IN s ==> f i IN ring_carrier(ring_of_integers k))
        ==> ring_product k s f IN ring_carrier(ring_of_integers k))`,
  SIMP_TAC[NFV_INTEGERS; IN_SUBRING_POW; RING_OF_INTEGERS_SUBRING] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_PRODUCT THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING]);;

(* Membership in O_k of ring expressions over k in elements of O_k.          *)

let SDN_INTEGRAL_TAC =
  let ths0,ths1 = chop_list 2 (CONJUNCTS SDN_INTEGRAL_CLOSED) in
  let ths2,ths3 = chop_list 4 ths1 in
  REPEAT(FIRST([FIRST_ASSUM MATCH_ACCEPT_TAC; CONJ_TAC] @
               map MATCH_ACCEPT_TAC ths0 @ map MATCH_MP_TAC ths2 @
               map (fun th -> MATCH_MP_TAC th THEN GEN_TAC THEN
                              DISCH_TAC THEN BETA_TAC) ths3));;

(* ------------------------------------------------------------------------- *)
(* Denef's Lemma 7: b = x_m^(2s) + a (1 - x_m^2) for s large.                *)
(* ------------------------------------------------------------------------- *)

let SDN_TWO_LT = prove
 (`!k:A ring g1 a.
        number_field k /\ g1 IN complex_embeddings k /\
        &2 pow (2 * CARD(complex_embeddings k)) < Re(g1 a)
        ==> &2 < Re(g1 a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= CARD(complex_embeddings(k:A ring))` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= (n:num) <=> ~(n = 0)`] THEN
    ASM_MESON_TAC[COMPLEX_EMBEDDINGS_HAS_SIZE; HAS_SIZE; CARD_EQ_0;
                  NOT_IN_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 pow 2 <= &2 pow (2 * CARD(complex_embeddings(k:A ring)))`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ASM_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

let SDN_RPELL_G1 = prove
 (`!k:A ring g1 a m.
        g1 IN complex_embeddings k /\ a IN ring_carrier k /\
        real(g1 a) /\ &2 < Re(g1 a) /\ 1 <= m
        ==> &1 < Re(g1(rpellx k a m)) /\ &0 < Re(g1(rpelly k a m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`; `m:num`]
    RPELL_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o GEN_REWRITE_RULE I [REAL]) THEN
  ABBREV_TAC `alpha = Re((g1:A->complex) a)` THEN
  MP_TAC(ISPECL [`alpha:real`; `alpha + sqrt(alpha pow 2 - &1)`; `m:num`]
    RPELL_LARGE_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `eps = alpha + sqrt(alpha pow 2 - &1)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `eps <= eps pow m` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LT_TRANS `eps pow m / (&4 * alpha)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_DIV THEN
  ASM_REAL_ARITH_TAC);;

let SDN_DENEF_B_ALG = prove
 (`!r a d x y p q c:A.
        a IN ring_carrier r /\ d IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        q IN ring_carrier r /\ c IN ring_carrier r /\
        ring_sub r (ring_pow r x 2) (ring_mul r d (ring_pow r y 2)) =
        ring_1 r /\
        ring_sub r p (ring_1 r) =
        ring_mul r (ring_sub r (ring_pow r x 2) (ring_1 r)) c /\
        p = ring_mul r x q
        ==> ring_divides r y
             (ring_sub r (ring_add r p
                (ring_mul r a (ring_sub r (ring_1 r) (ring_pow r x 2))))
              (ring_1 r)) /\
            ring_divides r x
             (ring_sub r (ring_add r p
                (ring_mul r a (ring_sub r (ring_1 r) (ring_pow r x 2))))
              a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  REWRITE_TAC[ring_divides] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC;
    EXISTS_TAC `ring_mul r y (ring_mul r d (ring_sub r c a)):A` THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; RING_TAC];
    RING_CARRIER_TAC;
    EXISTS_TAC `ring_sub r q (ring_mul r a x):A` THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; RING_TAC]]);;

let SDN_DENEF_B_DIVIDES = prove
 (`!r a d x y:A s.
        a IN ring_carrier r /\ d IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_sub r (ring_pow r x 2) (ring_mul r d (ring_pow r y 2)) =
        ring_1 r /\ 1 <= s
        ==> ring_divides r y
             (ring_sub r (ring_add r (ring_pow r x (2 * s))
                (ring_mul r a (ring_sub r (ring_1 r) (ring_pow r x 2))))
              (ring_1 r)) /\
            ring_divides r x
             (ring_sub r (ring_add r (ring_pow r x (2 * s))
                (ring_mul r a (ring_sub r (ring_1 r) (ring_pow r x 2))))
              a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SDN_DENEF_B_ALG THEN
  MAP_EVERY EXISTS_TAC [`d:A`; `ring_pow r x (2 * s - 1):A`] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_pow r x 2:A`; `ring_1 r:A`; `s:num`]
    RING_DIVIDES_SUB_POW) THEN
  ASM_SIMP_TAC[RING_POW; RING_1; RING_POW_POW; RING_POW_ONE;
               ARITH_RULE `1 <= s ==> ~(s = 0)`] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM(CONJUNCT2 ring_pow)] THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let SDN_RE_DENEF_B = prove
 (`!k:A ring g a x s.
        g IN real_embeddings k /\ a IN ring_carrier k /\ x IN ring_carrier k
        ==> Re(g(ring_add k (ring_pow k x (2 * s))
                 (ring_mul k a (ring_sub k (ring_1 k) (ring_pow k x 2))))) =
            Re(g x) pow (2 * s) + Re(g a) * (&1 - Re(g x) pow 2)`,
  REWRITE_TAC[IN_REAL_EMBEDDINGS; complex_embeddings; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow k x 2 IN ring_carrier k /\
    ring_pow k x (2 * s) IN ring_carrier k /\
    ring_sub k (ring_1 k) (ring_pow k x 2) IN ring_carrier k /\
    ring_mul k a (ring_sub k (ring_1 k) (ring_pow k (x:A) 2)) IN
    ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_SUB; RING_1; RING_MUL]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_POW th;
                 MATCH_MP RING_HOMOMORPHISM_1 th; RING_1]) THEN
  REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; COMPLEX_RING_POW] THEN
  REWRITE_TAC[GSYM complex_sub] THEN
  MP_TAC(SPEC `(g:A->complex) x` REAL) THEN
  MP_TAC(SPEC `(g:A->complex) a` REAL) THEN ASM_SIMP_TAC[] THEN
  SPEC_TAC(`(g:A->complex) x`,`z:complex`) THEN
  SPEC_TAC(`(g:A->complex) a`,`w:complex`) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[RE_CX; GSYM CX_POW; GSYM CX_SUB; GSYM CX_MUL; GSYM CX_ADD]);;

let SDN_SMALL_EST = prove
 (`!X A s. abs X < &1 /\ abs A < &1 / &8 /\ abs X pow (2 * s) < &1 / &4
           ==> abs(X pow (2 * s) + A * (&1 - X pow 2)) < &1 / &2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs(A * (&1 - X pow 2)) <= abs A` MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MP_TAC(SPECL [`X:real`; `&1`] REAL_LT_SQUARE_ABS) THEN
    MP_TAC(SPEC `X:real` REAL_LE_POW_2) THEN
    ASM_REWRITE_TAC[REAL_ABS_NUM; REAL_POW_ONE] THEN REAL_ARITH_TAC;
    MP_TAC(SPECL [`X:real`; `2 * s`] REAL_ABS_POW) THEN
    ASM_REAL_ARITH_TAC]);;

let RPELL_DENEF_B = prove
 (`!k:A ring g1 a m.
        nf_totally_real k /\ g1 IN complex_embeddings k /\
        a IN ring_carrier(ring_of_integers k) /\
        &2 pow (2 * CARD(complex_embeddings k)) < Re(g1 a) /\
        (!g. g IN complex_embeddings k /\ ~(g = g1)
             ==> abs(Re(g a)) < &1 / &8) /\
        1 <= m
        ==> ?b. b IN ring_carrier(ring_of_integers k) /\
                ring_divides (ring_of_integers k) (rpelly k a m)
                 (ring_sub k b (ring_1 k)) /\
                ring_divides (ring_of_integers k) (rpellx k a m)
                 (ring_sub k b a) /\
                &2 pow (2 * CARD(complex_embeddings k)) < Re(g1 b) /\
                !g. g IN complex_embeddings k /\ ~(g = g1)
                    ==> abs(Re(g b)) < &1 / &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NF_TOTALLY_REAL_ALT]) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!g. g IN complex_embeddings k ==> real((g:A->complex) a)`
  ASSUME_TAC THENL [ASM_MESON_TAC[IN_REAL_EMBEDDINGS]; ALL_TAC] THEN
  SUBGOAL_THEN `&2 < Re((g1:A->complex) a)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SDN_TWO_LT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`; `m:num`]
    SDN_RPELL_G1) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings k /\ ~(g = g1)
        ==> abs(Re((g:A->complex)(rpellx k a m))) < &1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RPELL_SMALL_CONJUGATE_LT1 THEN
    EXISTS_TAC `g1:A->complex` THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[REAL_ARITH `&2 < x ==> &1 < x`;
                  REAL_ARITH `x < &1 / &8 ==> x < &1`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `m:num`] RPELL_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `m:num`] RPELL_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `x = rpellx (k:A ring) (a:A) m` THEN
  ABBREV_TAC `y = rpelly (k:A ring) (a:A) m` THEN
  ABBREV_TAC `n = CARD(complex_embeddings(k:A ring))` THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?s. 1 <= s /\
        &2 pow (2 * n) - Re((g1:A->complex) a) * (&1 - Re(g1 x) pow 2) <
        Re(g1 x) pow (2 * s) /\
        !g. g IN complex_embeddings k /\ ~(g = g1)
            ==> abs(Re((g:A->complex) x)) pow (2 * s) < &1 / &4`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`sequentially`;
      `\(g:A->complex) (s:num).
         (g = g1
          ==> &2 pow (2 * n) - Re(g1 a) * (&1 - Re(g1(x:A)) pow 2) <
              Re(g1 x) pow (2 * s)) /\
         (~(g = g1) ==> abs(Re(g x)) pow (2 * s) < &1 / &4)`;
      `complex_embeddings(k:A ring)`] EVENTUALLY_FORALL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[COMPLEX_EMBEDDINGS_HAS_SIZE; HAS_SIZE;
                    MEMBER_NOT_EMPTY];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN ANTS_TAC THENL
     [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      ASM_CASES_TAC `g:A->complex = g1` THEN ASM_REWRITE_TAC[] THENL
       [MP_TAC(ISPECL
         [`Re((g1:A->complex) x)`;
          `&2 pow (2 * n) - Re((g1:A->complex) a) *
                            (&1 - Re(g1(x:A)) pow 2)`] REAL_ARCH_POW) THEN
        ASM_REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
        X_GEN_TAC `s:num` THEN DISCH_TAC THEN
        TRANS_TAC REAL_LTE_TRANS `Re((g1:A->complex) x) pow N` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_MONO THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_ARITH_TAC];
        MP_TAC(ISPECL [`abs(Re((g:A->complex) x))`; `&1 / &4`]
          REAL_ARCH_POW_INV) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL [REAL_ARITH_TAC; ASM_SIMP_TAC[]]; ALL_TAC] THEN
        REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
        X_GEN_TAC `s:num` THEN DISCH_TAC THEN
        TRANS_TAC REAL_LET_TRANS `abs(Re((g:A->complex) x)) pow N` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN
        ASM_SIMP_TAC[REAL_ABS_POS; REAL_LT_IMP_LE] THEN ASM_ARITH_TAC];
      REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
      DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `(N:num) + 1` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(N:num) + 1`) THEN
      REWRITE_TAC[LE_ADD; ARITH_RULE `1 <= (N:num) + 1`] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_add k (ring_pow k x (2 * s))
     (ring_mul k a (ring_sub k (ring_1 k) (ring_pow k x 2))):A` THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `a:A`;
                 `ring_sub k (ring_pow k a 2) (ring_1 k):A`;
                 `x:A`; `y:A`; `s:num`] SDN_DENEF_B_DIVIDES) THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN SDN_INTEGRAL_TAC; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SDN_INTEGRAL_TAC;
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[SDN_RE_DENEF_B] THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `g:A->complex` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[SDN_RE_DENEF_B] THEN MATCH_MP_TAC SDN_SMALL_EST THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Denef's Main Lemma, part (ii): k = xi = n, (x,y) = (x_n,y_n), z = y_h     *)
(* with the left side of (15) dividing y_h, u = x_m and v = y_m with z^2     *)
(* dividing y_m and |g(x_m)| > 1/2 at the other embeddings, b from Lemma 7,  *)
(* (s,t) = (x_n(b),y_n(b)).                                                  *)
(* ------------------------------------------------------------------------- *)

let SDN_ADD_NUM_NZ = prove
 (`!k:A ring g x j.
        g IN complex_embeddings k /\ x IN ring_carrier k /\ &0 < Re(g x)
        ==> ~(ring_add k x (ring_of_num k j) = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,complex_ring) (g:A->complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
    SIMP_TAC[complex_embeddings; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `g:A->complex`) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                                     RING_OF_NUM]) THEN
  ASM_SIMP_TAC[NFHT_EMBEDDING; COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN REWRITE_TAC[RE_ADD; RE_CX] THEN
  MP_TAC(SPEC `j:num` REAL_POS) THEN ASM_REAL_ARITH_TAC);;

let DENEF_COND_NATURAL = prove
 (`!k:A ring g1 a n.
        nf_totally_real k /\ g1 IN complex_embeddings k /\
        a IN ring_carrier(ring_of_integers k) /\
        &2 pow (2 * CARD(complex_embeddings k)) < Re(g1 a) /\
        (!g. g IN complex_embeddings k /\ ~(g = g1)
             ==> abs(Re(g a)) < &1 / &8) /\
        1 <= n
        ==> ?x y w z u v s t b.
              denef_cond k g1 a (ring_of_num k n) x y w z u v s t b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NF_TOTALLY_REAL_ALT]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `real((g1:A->complex) a)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_REAL_EMBEDDINGS]; ALL_TAC] THEN
  SUBGOAL_THEN `&2 < Re((g1:A->complex) a)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SDN_TWO_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `!m. rpellx (k:A ring) a m IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RPELL_INTEGRAL]; ALL_TAC] THEN
  SUBGOAL_THEN `!m. rpelly (k:A ring) a m IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RPELL_INTEGRAL]; ALL_TAC] THEN
  SUBGOAL_THEN `!m. rpellx k a m IN ring_carrier k /\
                    rpelly k a m IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!m. 1 <= m ==> ~(rpelly k a m = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`; `m:num`]
      SDN_RPELL_G1) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`] NFHT_EMBEDDING) THEN
    ASM_SIMP_TAC[RE_CX; REAL_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ~(ring_add k (rpellx k a n) (ring_of_num k j) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SDN_ADD_NUM_NZ THEN
    EXISTS_TAC `g1:A->complex` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`; `n:num`]
      SDN_RPELL_G1) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `E = ring_mul k
         (ring_pow k (ring_of_num k 2) (CARD(complex_embeddings k) + 1))
         (ring_mul k
           (ring_product k (0..CARD(complex_embeddings k) - 1)
             (\j. ring_pow k (ring_add k (ring_of_num k n) (ring_of_num k j))
                             (CARD(complex_embeddings k))))
           (ring_product k (0..CARD(complex_embeddings k) - 1)
             (\j. ring_pow k (ring_add k (rpellx k a n) (ring_of_num k j))
                             (CARD(complex_embeddings (k:A ring))))))` THEN
  SUBGOAL_THEN `(E:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN SDN_INTEGRAL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(E = ring_0 (k:A ring))` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_POW; RING_OF_NUM;
                 RING_PRODUCT; RING_MUL; INTEGRAL_DOMAIN_POW_EQ_0;
                 INTEGRAL_DOMAIN_PRODUCT_EQ_0; FINITE_NUMSEG] THEN
    ASM_SIMP_TAC[GSYM RING_OF_NUM_ADD; RING_OF_NUM_EQ_0; DIVIDES_ZERO;
                 RING_ADD; RING_OF_NUM; INTEGRAL_DOMAIN_POW_EQ_0] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `E:A`] RPELL_Y_DIVISIBLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `ring_pow k (rpelly k a h) 2:A`]
    RPELL_Y_DIVISIBLE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_POW; RING_OF_INTEGERS_SUBRING;
                 INTEGRAL_DOMAIN_POW_EQ_0] THEN
    ASM_SIMP_TAC[ARITH_EQ];
    DISCH_THEN(X_CHOOSE_THEN `m0:num` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`; `m0:num`]
    RPELL_GOOD_MULTIPLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[REAL_ARITH `x < &1 / &8 ==> x < &1`]];
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`; `m:num`]
    RPELL_DENEF_B) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A`; `n:num`] RPELL_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `a:A`; `m0:num`; `m:num`]
    RPELL_Y_DIVIDES) THEN
  ASM_REWRITE_TAC[RPELL_RING_OF_INTEGERS] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_divides (ring_of_integers k) (rpelly k a h)
                 (ring_pow k (rpelly (k:A ring) a h) 2)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_2] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `rpelly k a h:A`;
                   `rpelly k a h:A`; `rpelly k a h:A`] RING_DIVIDES_RMUL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; RING_DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides (ring_of_integers k) (ring_pow k (rpelly k a h) 2)
                 (rpelly (k:A ring) a m)`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_DIVIDES_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides (ring_of_integers k) (rpelly k a h)
                 (ring_sub (k:A ring) b (ring_1 k))`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_DIVIDES_TRANS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `b:A`; `a:A`;
                 `rpellx k a m:A`; `n:num`] RPELL_CONG) THEN
  ASM_REWRITE_TAC[RPELL_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `b:A`; `n:num`]
    RPELL_Y_LINEAR) THEN
  ASM_REWRITE_TAC[RPELL_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`rpellx k a n:A`; `rpelly k a n:A`; `rpellx k a h:A`; `rpelly k a h:A`;
    `rpellx k a m:A`; `rpelly k a m:A`; `rpellx k b n:A`; `rpelly k b n:A`;
    `b:A`] THEN
  ASM_SIMP_TAC[denef_cond; RPELL_EQ] THEN
  ASM_SMT_TAC[RING_DIVIDES_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* Diophantine sets under restriction of scalars (Koymans and Pagano,        *)
(* Lemma 2.1).                                                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Polynomial functions: induction, homomorphic images, and the finitely    *)
(* many variables they use.                                                 *)
(* ------------------------------------------------------------------------- *)

let SRS_POLYFUN_EVALUATE = prove
 (`!(r:A ring) (p:(V->num)->A).
        p IN ring_carrier(poly_ring r (:V))
        ==> ring_polyfun r (\x. poly_evaluate r p x)`,
  REWRITE_TAC[ring_polyfun] THEN MESON_TAC[]);;

(* Induction over polynomial functions: a property that holds for the     *)
(* constants and the variables, is closed under sums and products, and     *)
(* only depends on the values at carrier points holds for all of them.     *)
let SRS_POLYFUN_INDUCT = prove
 (`!(r:A ring) (P:((V->A)->A)->bool).
        (!c. c IN ring_carrier r ==> P(\x. c)) /\
        (!v. P(\x. x v)) /\
        (!f g. ring_polyfun r f /\ ring_polyfun r g /\ P f /\ P g
               ==> P(\x. ring_add r (f x) (g x))) /\
        (!f g. ring_polyfun r f /\ ring_polyfun r g /\ P f /\ P g
               ==> P(\x. ring_mul r (f x) (g x))) /\
        (!f g. P f /\ (!x. (!v. x v IN ring_carrier r) ==> g x = f x)
               ==> P g)
        ==> !f. ring_polyfun r f ==> P f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c") (CONJUNCTS_THEN2 (LABEL_TAC "v")
   (CONJUNCTS_THEN2 (LABEL_TAC "a") (CONJUNCTS_THEN2 (LABEL_TAC "m")
     (LABEL_TAC "e"))))) THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring r (:V))
        ==> (P:((V->A)->A)->bool) (\x. poly_evaluate r p x)`
  (LABEL_TAC "p") THENL
   [MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      USE_THEN "e" MATCH_MP_TAC THEN EXISTS_TAC `\x:V->A. (c:A)` THEN
      ASM_SIMP_TAC[POLY_EVALUATE_CONST];
      X_GEN_TAC `i:V` THEN DISCH_TAC THEN
      USE_THEN "e" MATCH_MP_TAC THEN EXISTS_TAC `\x:V->A. x i` THEN
      ASM_SIMP_TAC[POLY_EVALUATE_VAR];
      MAP_EVERY X_GEN_TAC [`p:(V->num)->A`; `q:(V->num)->A`] THEN
      STRIP_TAC THEN USE_THEN "e" MATCH_MP_TAC THEN
      EXISTS_TAC `\x:V->A. ring_add r (poly_evaluate r p x)
                                      (poly_evaluate r q x)` THEN
      CONJ_TAC THENL
       [USE_THEN "a" MATCH_MP_TAC THEN ASM_SIMP_TAC[SRS_POLYFUN_EVALUATE];
        X_GEN_TAC `x:V->A` THEN DISCH_TAC THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_ADD o
          MATCH_MP RING_HOMOMORPHISM_POLY_EVALUATE_UNIV) THEN
        ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`p:(V->num)->A`; `q:(V->num)->A`] THEN
      STRIP_TAC THEN USE_THEN "e" MATCH_MP_TAC THEN
      EXISTS_TAC `\x:V->A. ring_mul r (poly_evaluate r p x)
                                      (poly_evaluate r q x)` THEN
      CONJ_TAC THENL
       [USE_THEN "m" MATCH_MP_TAC THEN ASM_SIMP_TAC[SRS_POLYFUN_EVALUATE];
        X_GEN_TAC `x:V->A` THEN DISCH_TAC THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL o
          MATCH_MP RING_HOMOMORPHISM_POLY_EVALUATE_UNIV) THEN
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  X_GEN_TAC `f:(V->A)->A` THEN REWRITE_TAC[ring_polyfun] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(V->num)->A` STRIP_ASSUME_TAC) THEN
  USE_THEN "e" MATCH_MP_TAC THEN
  EXISTS_TAC `\x:V->A. poly_evaluate r p x` THEN ASM_SIMP_TAC[]);;

(* Mapping the coefficients through a ring homomorphism.                   *)
let SRS_POLYFUN_HOM = prove
 (`!(r:A ring) (r':B ring) h (f:(V->A)->A).
        ring_homomorphism(r,r') h /\ ring_polyfun r f
        ==> ?g. ring_polyfun r' g /\
                !x. (!v. x v IN ring_carrier r) ==> h(f x) = g(h o x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SPEC_TAC(`f:(V->A)->A`,`f:(V->A)->A`) THEN
  MATCH_MP_TAC SRS_POLYFUN_INDUCT THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    EXISTS_TAC `\y:V->B. (h:A->B) c` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_POLYFUN_CONST THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    X_GEN_TAC `v:V` THEN EXISTS_TAC `\y:V->B. y v` THEN
    REWRITE_TAC[RING_POLYFUN_VAR; o_THM];
    MAP_EVERY X_GEN_TAC [`f:(V->A)->A`; `g:(V->A)->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `f':(V->B)->B` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `g':(V->B)->B` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `\y:V->B. ring_add (r':B ring) ((f':(V->B)->B) y)
                                        ((g':(V->B)->B) y)` THEN
    ASM_SIMP_TAC[RING_POLYFUN_ADD; ETA_AX] THEN
    X_GEN_TAC `x:V->A` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                                       RING_POLYFUN_IN_CARRIER]);
    MAP_EVERY X_GEN_TAC [`f:(V->A)->A`; `g:(V->A)->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `f':(V->B)->B` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `g':(V->B)->B` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `\y:V->B. ring_mul (r':B ring) ((f':(V->B)->B) y)
                                        ((g':(V->B)->B) y)` THEN
    ASM_SIMP_TAC[RING_POLYFUN_MUL; ETA_AX] THEN
    X_GEN_TAC `x:V->A` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                                       RING_POLYFUN_IN_CARRIER]);
    MAP_EVERY X_GEN_TAC [`f:(V->A)->A`; `g:(V->A)->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `f':(V->B)->B`
      STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    EXISTS_TAC `f':(V->B)->B` THEN ASM_SIMP_TAC[]]);;

let SRS_DIO_JOIN_CARRIER = prove
 (`!(r:A ring) (a:V->A) (x:W->A).
        (!v. a v IN ring_carrier r) /\ (!w. x w IN ring_carrier r)
        ==> !u. dio_join a x u IN ring_carrier r`,
  SIMP_TAC[FORALL_SUM_THM; dio_join]);;

(* A polynomial function only uses finitely many of the num variables.    *)
let SRS_POLYFUN_LOCAL = prove
 (`!(r:A ring) (f:((V+num)->A)->A).
        ring_polyfun r f
        ==> ?M. !a x y. (!v. a v IN ring_carrier r) /\
                        (!j. x j IN ring_carrier r) /\
                        (!j. y j IN ring_carrier r) /\
                        (!j. j < M ==> x j = y j)
                        ==> f(dio_join a x) = f(dio_join a y)`,
  GEN_TAC THEN MATCH_MP_TAC SRS_POLYFUN_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[];
    REWRITE_TAC[FORALL_SUM_THM; dio_join] THEN
    X_GEN_TAC `j:num` THEN EXISTS_TAC `j + 1` THEN
    SIMP_TAC[ARITH_RULE `j < j + 1`];
    MAP_EVERY X_GEN_TAC [`f:((V+num)->A)->A`; `g:((V+num)->A)->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_TAC `M1:num`) (X_CHOOSE_TAC `M2:num`)))) THEN
    EXISTS_TAC `M1 + M2:num` THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    BINOP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[ARITH_RULE `!j M1 M2:num. j < M1 ==> j < M1 + M2`;
                  ARITH_RULE `!j M1 M2:num. j < M2 ==> j < M1 + M2`];
    MAP_EVERY X_GEN_TAC [`f:((V+num)->A)->A`; `g:((V+num)->A)->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_TAC `M1:num`) (X_CHOOSE_TAC `M2:num`)))) THEN
    EXISTS_TAC `M1 + M2:num` THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    BINOP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[ARITH_RULE `!j M1 M2:num. j < M1 ==> j < M1 + M2`;
                  ARITH_RULE `!j M1 M2:num. j < M2 ==> j < M1 + M2`];
    MAP_EVERY X_GEN_TAC [`f:((V+num)->A)->A`; `g:((V+num)->A)->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `M:num`) ASSUME_TAC) THEN
    EXISTS_TAC `M:num` THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(!u. dio_join (a:V->A) (x:num->A) u IN ring_carrier r) /\
      (!u. dio_join a (y:num->A) u IN ring_carrier r)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SRS_DIO_JOIN_CARRIER]; ASM_SIMP_TAC[]] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let SRS_DIOPHANTINE_INTERS = prove
 (`!(r:A ring) n (s:num->(V->A)->bool).
        (!i. i < n ==> diophantine r (s i))
        ==> diophantine r {a | (!v. a v IN ring_carrier r) /\
                               !i. i < n ==> a IN s i}`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LT; DIOPHANTINE_UNIV]; ALL_TAC] THEN
  X_GEN_TAC `s:num->(V->A)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{a | (!v. a v IN ring_carrier r) /\ !i. i < SUC n ==> a IN s i} =
    {a | (!v. a v IN ring_carrier r) /\ !i. i < n ==> a IN s i} INTER
    (s:num->(V->A)->bool) n`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; LT] THEN MESON_TAC[];
    MATCH_MP_TAC DIOPHANTINE_INTER THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[LT];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Coordinates over h(k). srs_mat k l h m bs q: for some nonzero c in O_k,  *)
(* the entries of the matrix (mul_matrix of Library/ring_det.ml)            *)
(* of multiplication by q(h o x) in the basis bs, times c, are polynomial   *)
(* functions of x over O_k.                                                 *)
(* ------------------------------------------------------------------------- *)

let srs_mat = new_definition
 `srs_mat (k:A ring) (l:B ring) h m bs (q:(U->B)->B) <=>
        ?c. c IN ring_carrier(ring_of_integers k) /\ ~(c = ring_0 k) /\
            !i j. i < m /\ j < m
                  ==> ring_polyfun (ring_of_integers k)
                       (\x. ring_mul k c
                              (mul_matrix (k,l) h m bs (q(h o x))
                                 i j))`;;

let SRS_HOM_POINT = prove
 (`!k:A ring l:B ring h (x:U->A).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        (!u. x u IN ring_carrier(ring_of_integers k))
        ==> !u. (h o x) u IN ring_carrier(ring_of_integers l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    RING_HOMOMORPHISM_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
  ASM_REWRITE_TAC[]);;

let SRS_MAT_CONST = prove
 (`!k:A ring l:B ring h m bs dd y.
        ring_homomorphism(k,l) h /\ free_basis (k,l) h m bs /\
        (!i. i < m ==> bs i IN ring_carrier(ring_of_integers l)) /\
        dd IN ring_carrier(ring_of_integers k) /\ ~(dd = ring_0 k) /\
        (!z i. z IN ring_carrier(ring_of_integers l) /\ i < m
               ==> ring_mul k dd (basis_coordinates (k,l) h m bs z i) IN
                   ring_carrier(ring_of_integers k)) /\
        y IN ring_carrier(ring_of_integers l)
        ==> srs_mat k l h m bs (\x:U->B. y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[srs_mat] THEN
  EXISTS_TAC `dd:A` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_POLYFUN_CONST THEN
  REWRITE_TAC[mul_matrix] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `y:B`; `(bs:num->B) j`]
    RING_MUL) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS]);;

let SRS_MAT_VAR = prove
 (`!k:A ring l:B ring h m bs (u:U).
        field k /\ ring_homomorphism(k,l) h /\ free_basis (k,l) h m bs
        ==> srs_mat k l h m bs (\x:U->B. x u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[srs_mat; o_THM] THEN
  EXISTS_TAC `ring_1 k:A` THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `ring_of_integers k:A ring` RING_1) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_POLYFUN_EQ THEN ASM_CASES_TAC `i:num = j` THENL
   [EXISTS_TAC `\x:U->A. x u` THEN REWRITE_TAC[RING_POLYFUN_VAR];
    EXISTS_TAC `\x:U->A. ring_0(k:A ring)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_POLYFUN_CONST THEN
      MP_TAC(ISPEC `ring_of_integers k:A ring` RING_0) THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC]] THEN
  X_GEN_TAC `x:U->A` THEN DISCH_TAC THEN
  (SUBGOAL_THEN `(x:U->A) u IN ring_carrier k` ASSUME_TAC THENL
    [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC]) THEN
  ASM_SIMP_TAC[MUL_MATRIX_SCALAR; RING_MUL_LID; RING_0]);;

let SRS_ADD_SCALE = prove
 (`!r a b c d:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_mul r (ring_mul r c d) (ring_add r a b) =
            ring_add r (ring_mul r d (ring_mul r c a))
                       (ring_mul r c (ring_mul r d b))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SRS_MUL_SWAP = prove
 (`!r a b c d:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_mul r (ring_mul r a b) (ring_mul r c d) =
            ring_mul r (ring_mul r a c) (ring_mul r b d)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SRS_MAT_ADD = prove
 (`!k:A ring l:B ring h m bs (f:(U->B)->B) g.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        free_basis (k,l) h m bs /\
        ring_polyfun (ring_of_integers l) f /\
        ring_polyfun (ring_of_integers l) g /\
        srs_mat k l h m bs f /\ srs_mat k l h m bs g
        ==> srs_mat k l h m bs
             (\x. ring_add (ring_of_integers l) (f x) (g x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[srs_mat] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c1:A` STRIP_ASSUME_TAC)
                    (X_CHOOSE_THEN `c2:A` STRIP_ASSUME_TAC)))))))) THEN
  SUBGOAL_THEN `(c1:A) IN ring_carrier k /\ (c2:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul k c1 c2:A` THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `c1:A`; `c2:A`]
      RING_MUL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_POLYFUN_EQ THEN
  EXISTS_TAC
   `\x:U->A.
      ring_add (ring_of_integers k)
       (ring_mul (ring_of_integers k) c2
         (ring_mul k c1
           (mul_matrix (k,l) (h:A->B) m bs (f(h o x)) i j)))
       (ring_mul (ring_of_integers k) c1
         (ring_mul k c2
           (mul_matrix (k,l) h m bs (g(h o x)) i j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_POLYFUN_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_POLYFUN_MUL THEN ASM_SIMP_TAC[RING_POLYFUN_CONST];
    ALL_TAC] THEN
  X_GEN_TAC `x:U->A` THEN DISCH_TAC THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:U->A`]
    SRS_HOM_POINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(f:(U->B)->B) ((h:A->B) o (x:U->A)) IN ring_carrier l /\
    (g:(U->B)->B) (h o x) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POLYFUN_IN_CARRIER; RING_OF_INTEGERS_SUBSET; SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MUL_MATRIX_ADD] THEN
  MATCH_MP_TAC SRS_ADD_SCALE THEN
  ASM_SIMP_TAC[MUL_MATRIX_IN_CARRIER]);;

let SRS_MAT_MUL = prove
 (`!k:A ring l:B ring h m bs (f:(U->B)->B) g.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        free_basis (k,l) h m bs /\
        ring_polyfun (ring_of_integers l) f /\
        ring_polyfun (ring_of_integers l) g /\
        srs_mat k l h m bs f /\ srs_mat k l h m bs g
        ==> srs_mat k l h m bs
             (\x. ring_mul (ring_of_integers l) (f x) (g x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[srs_mat] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c1:A` STRIP_ASSUME_TAC)
                    (X_CHOOSE_THEN `c2:A` STRIP_ASSUME_TAC)))))))) THEN
  SUBGOAL_THEN `(c1:A) IN ring_carrier k /\ (c2:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul k c1 c2:A` THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `c1:A`; `c2:A`]
      RING_MUL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_POLYFUN_EQ THEN
  EXISTS_TAC
   `\x:U->A.
      ring_sum (ring_of_integers k) {s | s < m}
       (\s. ring_mul (ring_of_integers k)
             (ring_mul k c1
               (mul_matrix (k,l) (h:A->B) m bs (f(h o x)) i s))
             (ring_mul k c2
               (mul_matrix (k,l) h m bs (g(h o x)) s j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_POLYFUN_RING_SUM THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `s:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_POLYFUN_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:U->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!s. s IN {s | s < m}
        ==> ring_mul k
             (ring_mul k c1
               (mul_matrix (k,l) (h:A->B) m bs (f(h o x)) i s))
             (ring_mul k c2
               (mul_matrix (k,l) h m bs (g(h o (x:U->A))) s j)) IN
            ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `s:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN
    REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`ring_of_integers k:A ring`;
        `\x:U->A. ring_mul k c1
           (mul_matrix (k,l) (h:A->B) m bs (f(h o x)) i s)`;
        `x:U->A`] RING_POLYFUN_IN_CARRIER);
      MP_TAC(ISPECL
       [`ring_of_integers k:A ring`;
        `\x:U->A. ring_mul k c2
           (mul_matrix (k,l) (h:A->B) m bs (g(h o x)) s j)`;
        `x:U->A`] RING_POLYFUN_IN_CARRIER)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  ASM_SIMP_TAC[RING_SUM_RING_OF_INTEGERS] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:U->A`]
    SRS_HOM_POINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(f:(U->B)->B) ((h:A->B) o (x:U->A)) IN ring_carrier l /\
    (g:(U->B)->B) (h o x) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POLYFUN_IN_CARRIER; RING_OF_INTEGERS_SUBSET; SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MUL_MATRIX_MUL] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; FINITE_NUMSEG_LT; IN_ELIM_THM;
                 MUL_MATRIX_IN_CARRIER];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `s:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC SRS_MUL_SWAP THEN
  ASM_SIMP_TAC[MUL_MATRIX_IN_CARRIER]);;

let SRS_MAT_EQ = prove
 (`!k:A ring l:B ring h m bs (f:(U->B)->B) g.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        srs_mat k l h m bs f /\
        (!x. (!u. x u IN ring_carrier(ring_of_integers l)) ==> g x = f x)
        ==> srs_mat k l h m bs g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[srs_mat] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) ASSUME_TAC)))) THEN
  EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_POLYFUN_EQ THEN
  EXISTS_TAC `\x:U->A. ring_mul k c
     (mul_matrix (k,l) (h:A->B) m bs (f(h o x)) i j)` THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `x:U->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g:(U->B)->B) ((h:A->B) o (x:U->A)) = f (h o x)`
   (fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:U->A`]
    SRS_HOM_POINT) THEN
  ASM_REWRITE_TAC[]);;

let SRS_MAT_POLYFUN = prove
 (`!k:A ring l:B ring h m bs dd (f:(U->B)->B).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        free_basis (k,l) h m bs /\
        (!i. i < m ==> bs i IN ring_carrier(ring_of_integers l)) /\
        dd IN ring_carrier(ring_of_integers k) /\ ~(dd = ring_0 k) /\
        (!z i. z IN ring_carrier(ring_of_integers l) /\ i < m
               ==> ring_mul k dd (basis_coordinates (k,l) h m bs z i) IN
                   ring_carrier(ring_of_integers k)) /\
        ring_polyfun (ring_of_integers l) f
        ==> srs_mat k l h m bs f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ring_polyfun (ring_of_integers l) (f:(U->B)->B)` THEN
  SPEC_TAC(`f:(U->B)->B`,`f:(U->B)->B`) THEN
  MATCH_MP_TAC SRS_POLYFUN_INDUCT THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN MATCH_MP_TAC SRS_MAT_CONST THEN
    EXISTS_TAC `dd:A` THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN MATCH_MP_TAC SRS_MAT_VAR THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SRS_MAT_ADD THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SRS_MAT_MUL THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`f:(U->B)->B`; `g:(U->B)->B`] THEN STRIP_TAC THEN
    MATCH_MP_TAC SRS_MAT_EQ THEN EXISTS_TAC `f:(U->B)->B` THEN
    ASM_REWRITE_TAC[]]);;

(* y = 0 iff the first column of its matrix vanishes (bs 0 = 1).          *)
let SRS_MAT_ZERO = prove
 (`!k:A ring l:B ring h m bs c y.
        field k /\ ring_homomorphism(k,l) h /\ free_basis (k,l) h m bs /\
        bs 0 = ring_1 l /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\
        y IN ring_carrier l
        ==> ((!i. i < m
                  ==> ring_mul k c (mul_matrix (k,l) h m bs y i 0) =
                      ring_0 k) <=>
             y = ring_0 l)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[mul_matrix; RING_MUL_RID] THEN
  EQ_TAC THENL
   [DISCH_THEN(LABEL_TAC "z") THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `m:num`; `bs:num->B`;
                   `y:B`] BASIS_COORDINATES_WORKS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `basis_coordinates (k,l) (h:A->B) m bs y i = ring_0 k`
    SUBST1_TAC THENL
     [REMOVE_THEN "z" (MP_TAC o SPEC `i:num`) THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN
    ASM_MESON_TAC[FREE_BASIS_IN_CARRIER];
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[BASIS_COORDINATES_0; RING_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Restriction of scalars and transfer of diophantine sets.                 *)
(* ------------------------------------------------------------------------- *)

let NF_DIOPHANTINE_RESTRICT = prove
 (`!k:A ring l:B ring h (s:(V->B)->bool).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        diophantine (ring_of_integers l) s
        ==> diophantine (ring_of_integers k)
             {x | (!v. x v IN ring_carrier(ring_of_integers k)) /\
                  (h o x) IN s}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 3 DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [diophantine] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `f:num->((V+num)->B)->B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NF_RELATIVE_BASIS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `bs:num->B`; `d:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `l:B ring` RING_OF_INTEGERS_FREE) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`extension_degree (subfield_generated (l:B ring) {},l) I`,
           `N:num`) THEN
  GEN_TAC THEN REWRITE_TAC[free_basis; INTEGER_RING; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `ib:num->B` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "span") (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> srs_mat k l (h:A->B) m bs
             (\b:(V+(num#num))->B.
                (f:num->((V+num)->B)->B) i
                 (dio_join (\v. b (INL v))
                   (\j. ring_sum (ring_of_integers l) {t | t < N}
                         (\t. ring_mul (ring_of_integers l) (b (INR (j,t)))
                                       ((ib:num->B) t)))))`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SRS_MAT_POLYFUN THEN EXISTS_TAC `ring_of_num k d:A` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `d:num`] RING_OF_NUM) THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[number_field]) THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ring_of_integers l:B ring`; `(f:num->((V+num)->B)->B) i`;
      `\(b:(V+(num#num))->B) (v:V). b (INL v)`;
      `\(b:(V+(num#num))->B) (j:num).
         ring_sum (ring_of_integers l) {t | t < N}
          (\t. ring_mul (ring_of_integers l) (b (INR (j,t)))
                        ((ib:num->B) t))`] RING_POLYFUN_DIO_JOIN) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_POLYFUN_VAR] THEN X_GEN_TAC `j:num` THEN
    MATCH_MP_TAC RING_POLYFUN_RING_SUM THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_POLYFUN_MUL THEN
    ASM_SIMP_TAC[RING_POLYFUN_VAR; RING_POLYFUN_CONST];
    REWRITE_TAC[srs_mat; RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `c:num->A`)] THEN
  MATCH_MP_TAC(INST_TYPE [`:num#num`,`:K`; `:num#num`,`:W`]
    DIOPHANTINE_SYSTEM) THEN
  MAP_EVERY EXISTS_TAC
   [`{i:num | i < n} CROSS {u:num | u < m}`;
    `\(p:num#num) (z:(V+(num#num))->A).
       ring_mul k ((c:num->A) (FST p))
        (mul_matrix (k,l) (h:A->B) m bs
          ((f:num->((V+num)->B)->B) (FST p)
            (dio_join (\v. (h o z) (INL v))
              (\j. ring_sum (ring_of_integers l) {t | t < N}
                    (\t. ring_mul (ring_of_integers l) ((h o z) (INR (j,t)))
                                  ((ib:num->B) t)))))
          (SND p) 0)`;
    `\p:num#num. NUMPAIR (FST p) (SND p)`] THEN
  REWRITE_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; FORALL_PAIR_THM; IN_CROSS;
              IN_ELIM_THM; NUMPAIR_INJ; PAIR_EQ] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT];
    MAP_EVERY X_GEN_TAC [`i:num`; `u:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `a:V->A` THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
  ASM_CASES_TAC `!v. (a:V->A) v IN ring_carrier(ring_of_integers k)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:V->A`]
    SRS_HOM_POINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[o_DEF; dio_join] THEN
  SUBGOAL_THEN `0 < m` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:num->B` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "span" (MP_TAC o GEN `j:num` o SPEC `(x:num->B) j`) THEN
    ASM_REWRITE_TAC[SKOLEM_THM; RING_OF_INTEGERS] THEN
    DISCH_THEN(X_CHOOSE_TAC `cc:num->num->int`) THEN
    EXISTS_TAC
     `\q:num#num. ring_of_int k ((cc:num->num->int) (FST q) (SND q)):A` THEN
    REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
    SUBGOAL_THEN
     `(\j. ring_sum (ring_of_integers l) {t | t < N}
            (\t. ring_mul l (ring_of_int l ((cc:num->num->int) j t))
                            ((ib:num->B) t))) = x`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `u:num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MUL_MATRIX_0] THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN
    ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
    DISCH_THEN(X_CHOOSE_THEN `y:num#num->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\j. ring_sum (ring_of_integers l) {t | t < N}
       (\t. ring_mul l ((h:A->B) ((y:num#num->A) (j,t)))
                       ((ib:num->B) t))` THEN
    REWRITE_TAC[RING_SUM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC SRS_MAT_ZERO THEN ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
                    ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] RING_OF_INTEGERS_SUBSET) THEN
    MATCH_MP_TAC RING_POLYFUN_IN_CARRIER THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC SRS_DIO_JOIN_CARRIER THEN REWRITE_TAC[RING_SUM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[o_THM]) THEN ASM_REWRITE_TAC[]]);;

let NF_INTEGERS_DIOPHANTINE_DESCENT = prove
 (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        diophantine (ring_of_integers l) {y:1->B | ?n. y one = ring_of_int l n}
        ==> diophantine (ring_of_integers k)
             {y:1->A | ?n. y one = ring_of_int k n}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `{y:1->B | ?n. y one = ring_of_int l n}`]
    NF_DIOPHANTINE_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; o_THM; FORALL_ONE_THM] THEN
  X_GEN_TAC `x:1->A` THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th)]) THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:int`)) THEN
    EXISTS_TAC `n:int` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(x:1->A) one`;
                   `ring_of_int k n:A`] RING_MONOMORPHISM_INJECTIVE_EQ) THEN
    ASM_SIMP_TAC[FIELD_RING_HOMOMORPHISM_MONOMORPHISM; NUMBER_FIELD_IMP_FIELD;
                 FIELD_IMP_NONTRIVIAL_RING; RING_OF_INT] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
    DISCH_THEN(X_CHOOSE_THEN `n:int` SUBST1_TAC) THEN
    REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS] THEN MESON_TAC[]]);;

let NF_DIOPHANTINE_TRANSFER = prove
 (`!k:A ring l:B ring h (s:(1->A)->bool).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        diophantine (ring_of_integers k) s /\
        diophantine (ring_of_integers l)
         {x:1->B | ?w. w IN ring_carrier(ring_of_integers k) /\ x one = h w}
        ==> diophantine (ring_of_integers l)
             {x:1->B | ?w. w IN s /\ x one = h(w one)}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 3 DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [diophantine] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `f:num->((1+num)->A)->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ABBREV_TAC
   `H = {x:1->B | ?w. w IN ring_carrier(ring_of_integers k) /\
                      x one = (h:A->B) w}` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    RING_HOMOMORPHISM_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?g. !i. i < n
            ==> ring_polyfun (ring_of_integers l)
                  (g i:((1+num)->B)->B) /\
                !x. (!u. x u IN ring_carrier(ring_of_integers k))
                    ==> (h:A->B)((f:num->((1+num)->A)->A) i x) =
                        g i (h o x)`
  (X_CHOOSE_THEN `g:num->((1+num)->B)->B` (LABEL_TAC "g")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SRS_POLYFUN_HOM THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?M. !i. i < n
            ==> !a x y.
                  (!v. a v IN ring_carrier(ring_of_integers l)) /\
                  (!j. x j IN ring_carrier(ring_of_integers l)) /\
                  (!j. y j IN ring_carrier(ring_of_integers l)) /\
                  (!j. j < M i ==> x j = y j)
                  ==> (g:num->((1+num)->B)->B) i (dio_join a x) =
                      g i (dio_join a y)`
  (X_CHOOSE_THEN `M:num->num` (LABEL_TAC "M")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SRS_POLYFUN_LOCAL THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `?MM. !i. i < n ==> (M:num->num) i <= MM`
  (X_CHOOSE_THEN `MM:num` (LABEL_TAC "MM")) THENL
   [MP_TAC(ISPEC `IMAGE (M:num->num) {i | i < n}` num_FINITE) THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; FORALL_IN_IMAGE; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i a x y.
      i < n /\ (!v. a v IN ring_carrier(ring_of_integers l)) /\
      (!j. x j IN ring_carrier(ring_of_integers l)) /\
      (!j. y j IN ring_carrier(ring_of_integers l)) /\
      (!j. j < MM ==> x j = y j)
      ==> (g:num->((1+num)->B)->B) i (dio_join a x) = g i (dio_join a y)`
  (LABEL_TAC "loc") THENL
   [REPEAT STRIP_TAC THEN REMOVE_THEN "M" (MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `!j a b:num. j < a /\ a <= b ==> j < b`) THEN
    EXISTS_TAC `(M:num->num) i` THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "MM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `diophantine (ring_of_integers l)
     {b:(1+num)->B | (!u. b u IN ring_carrier(ring_of_integers l)) /\
                     (\u:1. b (INL u)) IN H /\
                     (!j. j < MM ==> (\u:1. b (INR j)) IN H) /\
                     (!i. i < n ==> (g:num->((1+num)->B)->B) i b = ring_0 l)}`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{b:(1+num)->B | (!u. b u IN ring_carrier(ring_of_integers l)) /\
                      (\u:1. b (INL u)) IN H /\
                      (!j. j < MM ==> (\u:1. b (INR j)) IN H) /\
                      (!i. i < n ==> (g:num->((1+num)->B)->B) i b =
                                     ring_0 l)} =
      {b | (!u. b u IN ring_carrier(ring_of_integers l)) /\
           (\u:1. b (INL u)) IN H} INTER
      {b | (!u. b u IN ring_carrier(ring_of_integers l)) /\
           !j. j < MM
               ==> b IN {b | (!u. b u IN ring_carrier(ring_of_integers l)) /\
                             (\u:1. b (INR j)) IN H}} INTER
      {b | (!u. b u IN ring_carrier(ring_of_integers l)) /\
           !i. i < n
               ==> b IN {b | (!u. b u IN ring_carrier(ring_of_integers l)) /\
                             g i b = ring_0(ring_of_integers l)}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; RING_OF_INTEGERS] THEN
      SMT_TAC[];
      ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC DIOPHANTINE_INTER THEN CONJ_TAC) THENL
     [MATCH_MP_TAC DIOPHANTINE_PREIMAGE THEN
      ASM_REWRITE_TAC[RING_POLYFUN_VAR];
      MATCH_MP_TAC SRS_DIOPHANTINE_INTERS THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC DIOPHANTINE_PREIMAGE THEN
      ASM_REWRITE_TAC[RING_POLYFUN_VAR];
      MATCH_MP_TAC SRS_DIOPHANTINE_INTERS THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC DIOPHANTINE_POLYFUN THEN ASM_SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    (INST_TYPE [`:1`,`:V`; `:num`,`:W`] DIOPHANTINE_EXISTS))) THEN
  ANTS_TAC THENL [EXISTS_TAC `\j:num. j` THEN REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:1->B` THEN
  EXPAND_TAC "H" THEN REWRITE_TAC[IN_ELIM_THM; dio_join; FORALL_ONE_THM;
    RING_OF_INTEGERS] THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier(ring_of_integers k)
                      ==> (h:A->B) a IN ring_carrier(ring_of_integers l)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `Z:num->B`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `w0:A` STRIP_ASSUME_TAC)
       (CONJUNCTS_THEN2 (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM;
                                               SKOLEM_THM])
                        ASSUME_TAC)))))) THEN
    DISCH_THEN(X_CHOOSE_TAC `zz:num->A`) THEN
    EXISTS_TAC `\u:1. (w0:A)` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!z:num->A.
        (!j. z j IN ring_carrier(ring_of_integers k)) /\
        (!j. j < MM ==> (h:A->B)(z j) = Z j)
        ==> !i. i < n
                ==> (f:num->((1+num)->A)->A) i (dio_join (\u:1. w0) z) =
                    ring_0 k`
    MP_TAC THENL
     [X_GEN_TAC `z:num->A` THEN STRIP_TAC THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `!u. dio_join (\u:1. (w0:A)) (z:num->A) u IN
            ring_carrier(ring_of_integers k)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC SRS_DIO_JOIN_CARRIER THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(f:num->((1+num)->A)->A) i (dio_join (\u:1. w0) z) IN
        ring_carrier k`
      ASSUME_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[SUBSET] RING_OF_INTEGERS_SUBSET) THEN
        MATCH_MP_TAC RING_POLYFUN_IN_CARRIER THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `(f:num->((1+num)->A)->A) i (dio_join (\u:1. w0) z)`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_SIMP_TAC[FIELD_RING_HOMOMORPHISM_MONOMORPHISM;
                   NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REMOVE_THEN "g" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `dio_join (\u:1. (w0:A)) (z:num->A)` o
        CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `(h:A->B) o dio_join (\u:1. (w0:A)) (z:num->A) =
        dio_join (x:1->B) (h o z)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; FORALL_SUM_THM; dio_join; o_THM;
                    FORALL_ONE_THM] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `(g:num->((1+num)->B)->B) i (dio_join (x:1->B) Z)` THEN
      CONJ_TAC THENL
       [REMOVE_THEN "loc" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[o_THM; FORALL_ONE_THM];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. (if j < MM then (zz:num->A) j else ring_0 k) IN
          ring_carrier(ring_of_integers k)`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPEC `ring_of_integers k:A ring` RING_0) THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `\j. if j < MM then (zz:num->A) j
                                  else ring_0 k`) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC `\j. if j < MM then (zz:num->A) j else ring_0 k` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:1->A` (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `z:num->A` STRIP_ASSUME_TAC))
   ASSUME_TAC)) THEN
  ASM_SIMP_TAC[] THEN EXISTS_TAC `(h:A->B) o (z:num->A)` THEN
  ASM_SIMP_TAC[o_THM; FORALL_SUM_THM; dio_join; FORALL_ONE_THM] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `(w:1->A) one` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    EXISTS_TAC `(z:num->A) j` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `dio_join (x:1->B) ((h:A->B) o (z:num->A)) = h o dio_join (w:1->A) z`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_SUM_THM; dio_join; o_THM;
                FORALL_ONE_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "g" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `dio_join (w:1->A) (z:num->A)` o CONJUNCT2) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SRS_DIO_JOIN_CARRIER THEN
    ASM_REWRITE_TAC[FORALL_ONE_THM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Denef's theorem, conditional on Lemma 10, and its consequences.           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A toolkit for diophantine sets in set-builder form {a | C a /\ P a},      *)
(* with C a the carrier condition.                                           *)
(* ------------------------------------------------------------------------- *)

let SDA_DIOPHANTINE_CONG = prove
 (`!(r:A ring) (P:(V->A)->bool) Q.
        diophantine r {a | (!v. a v IN ring_carrier r) /\ P a} /\
        (!a. (!v. a v IN ring_carrier r) ==> (P a <=> Q a))
        ==> diophantine r {a | (!v. a v IN ring_carrier r) /\ Q a}`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

let SDA_DIOPHANTINE_AND = prove
 (`!(r:A ring) (P:(V->A)->bool) Q.
        diophantine r {a | (!v. a v IN ring_carrier r) /\ P a} /\
        diophantine r {a | (!v. a v IN ring_carrier r) /\ Q a}
        ==> diophantine r {a | (!v. a v IN ring_carrier r) /\ P a /\ Q a}`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP DIOPHANTINE_INTER) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN MESON_TAC[]);;

let SDA_DIOPHANTINE_IN = prove
 (`!(r:A ring) (p:(V->A)->A).
        ring_polyfun r p
        ==> diophantine r
             {a | (!v. a v IN ring_carrier r) /\ p a IN ring_carrier r}`,
  REPEAT STRIP_TAC THEN MP_TAC(ISPEC `r:A ring` DIOPHANTINE_UNIV) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  ASM_MESON_TAC[RING_POLYFUN_IN_CARRIER]);;

let SDA_DIOPHANTINE_EXISTS = prove
 (`!(r:A ring) (P:((V+W)->A)->bool).
        diophantine r {a | (!u. a u IN ring_carrier r) /\ P a} /\
        (?e:W->num. !w w'. e w = e w' ==> w = w')
        ==> diophantine r
             {a | (!v. a v IN ring_carrier r) /\
                  ?b. (!w. b w IN ring_carrier r) /\ P(dio_join a b)}`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP DIOPHANTINE_EXISTS) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; FORALL_SUM_THM; dio_join] THEN
  MESON_TAC[]);;

let SDA_DIOPHANTINE_DIVIDES = prove
 (`!(r:A ring) (p:(V->A)->A) q.
        ring_polyfun r p /\ ring_polyfun r q
        ==> diophantine r
             {a | (!v. a v IN ring_carrier r) /\
                  ring_divides r (p a) (q a)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\z:(V+num)->A. (q:(V->A)->A)(\v. z(INL v)) =
                    ring_mul r ((p:(V->A)->A)(\v. z(INL v))) (z(INR 0))`]
   SDA_DIOPHANTINE_EXISTS) THEN
  REWRITE_TAC[dio_join; ETA_AX] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `\j:num. j` THEN REWRITE_TAC[]] THEN
    MATCH_MP_TAC PFORM_DIOPHANTINE_EQ THEN
    ASM_SIMP_TAC[PFORM_POLYFUN_INL] THEN
    MATCH_MP_TAC RING_POLYFUN_MUL THEN
    ASM_SIMP_TAC[PFORM_POLYFUN_INL; RING_POLYFUN_VAR];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `a:V->A` THEN
  ASM_CASES_TAC `!v. (a:V->A) v IN ring_carrier r` THEN
  ASM_REWRITE_TAC[ring_divides] THEN
  SUBGOAL_THEN `(p:(V->A)->A) a IN ring_carrier r /\
                (q:(V->A)->A) a IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POLYFUN_IN_CARRIER]; ASM_REWRITE_TAC[]] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `b:num->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(b:num->A) 0` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\j:num. (x:A)` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Polynomial functions over O_k written with the operations of k.           *)
(* ------------------------------------------------------------------------- *)

let SDA_POLYFUN_ADD = prove
 (`!k:A ring (f:(V->A)->A) g.
        ring_polyfun (ring_of_integers k) f /\
        ring_polyfun (ring_of_integers k) g
        ==> ring_polyfun (ring_of_integers k) (\x. ring_add k (f x) (g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `f:(V->A)->A`; `g:(V->A)->A`]
    RING_POLYFUN_ADD) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

let SDA_POLYFUN_SUB = prove
 (`!k:A ring (f:(V->A)->A) g.
        ring_polyfun (ring_of_integers k) f /\
        ring_polyfun (ring_of_integers k) g
        ==> ring_polyfun (ring_of_integers k) (\x. ring_sub k (f x) (g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `f:(V->A)->A`; `g:(V->A)->A`]
    RING_POLYFUN_SUB) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

let SDA_POLYFUN_MUL = prove
 (`!k:A ring (f:(V->A)->A) g.
        ring_polyfun (ring_of_integers k) f /\
        ring_polyfun (ring_of_integers k) g
        ==> ring_polyfun (ring_of_integers k) (\x. ring_mul k (f x) (g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `f:(V->A)->A`; `g:(V->A)->A`]
    RING_POLYFUN_MUL) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

let SDA_POLYFUN_NEG = prove
 (`!k:A ring (f:(V->A)->A).
        ring_polyfun (ring_of_integers k) f
        ==> ring_polyfun (ring_of_integers k) (\x. ring_neg k (f x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `f:(V->A)->A`]
    RING_POLYFUN_NEG) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

let SDA_POLYFUN_POW = prove
 (`!k:A ring (f:(V->A)->A) n.
        ring_polyfun (ring_of_integers k) f
        ==> ring_polyfun (ring_of_integers k) (\x. ring_pow k (f x) n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `f:(V->A)->A`; `n:num`]
    RING_POLYFUN_POW) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

let SDA_POLYFUN_PRODUCT = prove
 (`!k:A ring (s:K->bool) (f:K->(V->A)->A).
        FINITE s /\ (!i. i IN s ==> ring_polyfun (ring_of_integers k) (f i))
        ==> ring_polyfun (ring_of_integers k)
             (\x. ring_product k s (\i. f i x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_POLYFUN_EQ THEN
  EXISTS_TAC `\x. ring_product (ring_of_integers k) s
                    (\i. (f:K->(V->A)->A) i x)` THEN
  ASM_SIMP_TAC[RING_POLYFUN_RING_PRODUCT] THEN
  X_GEN_TAC `x:V->A` THEN DISCH_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC SNE_RING_PRODUCT_RING_OF_INTEGERS THEN
  ASM_MESON_TAC[RING_POLYFUN_IN_CARRIER]);;

(* Proves ring_polyfun (ring_of_integers k) f for f built from variables,    *)
(* constants and the operations of k (constants left as carrier goals).      *)

let SDA_POLYFUN_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC RING_POLYFUN_VAR;
    MATCH_MP_TAC SDA_POLYFUN_ADD THEN CONJ_TAC;
    MATCH_MP_TAC SDA_POLYFUN_SUB THEN CONJ_TAC;
    MATCH_MP_TAC SDA_POLYFUN_MUL THEN CONJ_TAC;
    MATCH_MP_TAC SDA_POLYFUN_NEG;
    MATCH_MP_TAC SDA_POLYFUN_POW;
    MATCH_MP_TAC SDA_POLYFUN_PRODUCT THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC;
    MATCH_MP_TAC RING_POLYFUN_CONST THEN
    ASM_REWRITE_TAC[NFV_INTEGERS; RING_OF_INT_IN_RING_OF_INTEGERS]]);;

(* ------------------------------------------------------------------------- *)
(* Nonzero values and signs at real embeddings over O_k.                     *)
(* ------------------------------------------------------------------------- *)

let SDA_DIOPHANTINE_NONZERO = prove
 (`!k:A ring (p:(V->A)->A).
        number_field k /\ ring_polyfun (ring_of_integers k) p
        ==> diophantine (ring_of_integers k)
             {a | (!v. a v IN ring_carrier(ring_of_integers k)) /\
                  ~(p a = ring_0 k)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers k:A ring`;
    `\z:(V+num)->A.
       ring_mul k ((p:(V->A)->A)(\v. z(INL v))) (z(INR 0)) =
       ring_mul k
        (ring_sub k (ring_mul k (ring_of_int k (&2)) (z(INR 1))) (ring_1 k))
        (ring_sub k (ring_mul k (ring_of_int k (&3)) (z(INR 1)))
                    (ring_1 k))`]
   SDA_DIOPHANTINE_EXISTS) THEN
  REWRITE_TAC[dio_join; ETA_AX] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `\j:num. j` THEN REWRITE_TAC[]] THEN
    MATCH_MP_TAC PFORM_DIOPHANTINE_EQ THEN CONJ_TAC THEN
    TRY(MATCH_MP_TAC SDA_POLYFUN_MUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC PFORM_POLYFUN_INL THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    SDA_POLYFUN_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `a:V->A` THEN
  ASM_CASES_TAC `!v. (a:V->A) v IN ring_carrier(ring_of_integers k)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `(p:(V->A)->A) a`] NF_NONZERO_EQ) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[RING_POLYFUN_IN_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `b:num->A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`(b:num->A) 0`; `(b:num->A) 1`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`y:A`; `z:A`] THEN STRIP_TAC THEN
    EXISTS_TAC `\j:num. if j = 0 then y else (z:A)` THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN GEN_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

let SDA_DIOPHANTINE_POSITIVE = prove
 (`!k:A ring E (p:(V->A)->A).
        nf_positivity_diophantine k /\ FINITE E /\
        (!g. g IN E ==> g IN real_embeddings k) /\
        ring_polyfun (ring_of_integers k) p
        ==> diophantine (ring_of_integers k)
             {a | (!v. a v IN ring_carrier(ring_of_integers k)) /\
                  !g. g IN E ==> &0 < Re(g(p a))}`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  GEN_TAC THEN DISCH_THEN(LABEL_TAC "pos") THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; DIOPHANTINE_UNIV]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:A->complex`; `E:(A->complex)->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g") (LABEL_TAC "E")) THEN
  X_GEN_TAC `p:(V->A)->A` THEN DISCH_TAC THEN
  MATCH_MP_TAC SDA_DIOPHANTINE_AND THEN CONJ_TAC THENL
   [ALL_TAC;
    REMOVE_THEN "E" (fun th -> REMOVE_THEN "ih" (MP_TAC o C MATCH_MP th)) THEN
    ASM_SIMP_TAC[]] THEN
  REMOVE_THEN "pos" (MP_TAC o SPEC `g:A->complex` o
    REWRITE_RULE[nf_positivity_diophantine]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers k:A ring`;
    `{y:1->A | y one IN ring_carrier(ring_of_integers k) /\
               &0 < Re(g(y one))}`;
    `\(a:V->A) (j:1). (p:(V->A)->A) a`] DIOPHANTINE_PREIMAGE) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_POLYFUN_IN_CARRIER]);;

let SDA_ABS_LT_HALF = prove
 (`!x. &0 < &1 - &4 * (x * x) <=> abs x < &1 / &2`,
  GEN_TAC THEN
  SUBGOAL_THEN `&1 - &4 * (x * x) = (&1 - &2 * x) * (&1 + &2 * x)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_POS_LT] THEN REAL_ARITH_TAC);;

let SDA_ABS_GT_HALF = prove
 (`!x. &0 < &4 * (x * x) - &1 <=> &1 / &2 < abs x`,
  GEN_TAC THEN
  SUBGOAL_THEN `&4 * (x * x) - &1 = (&2 * x - &1) * (&2 * x + &1)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_POS_LT] THEN REAL_ARITH_TAC);;

let SDA_RE_OF_NUM = prove
 (`!k:A ring g n. g IN real_embeddings k ==> Re(g(ring_of_num k n)) = &n`,
  REWRITE_TAC[IN_REAL_EMBEDDINGS] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NFHT_EMBEDDING) THEN
  SIMP_TAC[RE_CX]);;

let SDA_RE_QUAD = prove
 (`!k:A ring g x.
        g IN real_embeddings k /\ x IN ring_carrier k
        ==> Re(g(ring_sub k (ring_1 k)
                  (ring_mul k (ring_of_num k 4) (ring_mul k x x)))) =
            &1 - &4 * (Re(g x) * Re(g x)) /\
            Re(g(ring_sub k (ring_mul k (ring_of_num k 4) (ring_mul k x x))
                  (ring_1 k))) =
            &4 * (Re(g x) * Re(g x)) - &1`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SRL_RE_SUB; SRL_RE_MUL; SRL_RE_1; RING_MUL; RING_OF_NUM;
               RING_1; SDA_RE_OF_NUM]);;

let SDA_POLYFUN_IN_CARRIER = prove
 (`!k:A ring (p:(V->A)->A) a.
        ring_polyfun (ring_of_integers k) p /\
        (!v. a v IN ring_carrier(ring_of_integers k))
        ==> p a IN ring_carrier(ring_of_integers k) /\ p a IN ring_carrier k`,
  MESON_TAC[RING_POLYFUN_IN_CARRIER; NFV_INTEGERS]);;

let SDA_DIOPHANTINE_POW2_LT = prove
 (`!k:A ring g (p:(V->A)->A) m.
        nf_positivity_diophantine k /\ g IN real_embeddings k /\
        ring_polyfun (ring_of_integers k) p
        ==> diophantine (ring_of_integers k)
             {a | (!v. a v IN ring_carrier(ring_of_integers k)) /\
                  &2 pow m < Re(g(p a))}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SDA_DIOPHANTINE_CONG THEN
  EXISTS_TAC
   `\a:V->A. !g'. g' IN {g:A->complex}
                  ==> &0 < Re(g'(ring_sub k ((p:(V->A)->A) a)
                                         (ring_of_num k (2 EXP m))))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SDA_DIOPHANTINE_POSITIVE THEN
    ASM_REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2] THEN
    MATCH_MP_TAC SDA_POLYFUN_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC RING_POLYFUN_CONST THEN REWRITE_TAC[NFV_INTEGERS];
    REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
    X_GEN_TAC `a:V->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:(V->A)->A`; `a:V->A`]
      SDA_POLYFUN_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[SRL_RE_SUB; RING_OF_NUM; SDA_RE_OF_NUM;
                 GSYM REAL_OF_NUM_POW] THEN
    REAL_ARITH_TAC]);;

let SDA_DIOPHANTINE_ABS_LT = prove
 (`!k:A ring E g1 (p:(V->A)->A).
        nf_positivity_diophantine k /\ FINITE E /\
        (!g. g IN E ==> g IN real_embeddings k) /\
        ring_polyfun (ring_of_integers k) p
        ==> diophantine (ring_of_integers k)
             {a | (!v. a v IN ring_carrier(ring_of_integers k)) /\
                  !g. g IN E /\ ~(g = g1) ==> abs(Re(g(p a))) < &1 / &2}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SDA_DIOPHANTINE_CONG THEN
  EXISTS_TAC
   `\a:V->A. !g. g IN E DELETE (g1:A->complex)
                 ==> &0 < Re(g(ring_sub k (ring_1 k)
                          (ring_mul k (ring_of_num k 4)
                            (ring_mul k ((p:(V->A)->A) a) (p a)))))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SDA_DIOPHANTINE_POSITIVE THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN
    MATCH_MP_TAC SDA_POLYFUN_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_POLYFUN_CONST THEN REWRITE_TAC[NFV_INTEGERS];
      ALL_TAC] THEN
    MATCH_MP_TAC SDA_POLYFUN_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_POLYFUN_CONST THEN REWRITE_TAC[NFV_INTEGERS];
      ALL_TAC] THEN
    MATCH_MP_TAC SDA_POLYFUN_MUL THEN ASM_REWRITE_TAC[ETA_AX];
    X_GEN_TAC `a:V->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:(V->A)->A`; `a:V->A`]
      SDA_POLYFUN_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_DELETE] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:A->complex` THEN
    MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p ==> q <=> p ==> r)`) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `(p:(V->A)->A) a`]
      SDA_RE_QUAD) THEN
    ASM_SIMP_TAC[SDA_ABS_LT_HALF]]);;

let SDA_DIOPHANTINE_ABS_GT = prove
 (`!k:A ring E g1 (p:(V->A)->A).
        nf_positivity_diophantine k /\ FINITE E /\
        (!g. g IN E ==> g IN real_embeddings k) /\
        ring_polyfun (ring_of_integers k) p
        ==> diophantine (ring_of_integers k)
             {a | (!v. a v IN ring_carrier(ring_of_integers k)) /\
                  !g. g IN E /\ ~(g = g1) ==> &1 / &2 < abs(Re(g(p a)))}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SDA_DIOPHANTINE_CONG THEN
  EXISTS_TAC
   `\a:V->A. !g. g IN E DELETE (g1:A->complex)
                 ==> &0 < Re(g(ring_sub k
                          (ring_mul k (ring_of_num k 4)
                            (ring_mul k ((p:(V->A)->A) a) (p a)))
                          (ring_1 k)))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SDA_DIOPHANTINE_POSITIVE THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN
    MATCH_MP_TAC SDA_POLYFUN_SUB THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC RING_POLYFUN_CONST THEN REWRITE_TAC[NFV_INTEGERS]] THEN
    MATCH_MP_TAC SDA_POLYFUN_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_POLYFUN_CONST THEN REWRITE_TAC[NFV_INTEGERS];
      ALL_TAC] THEN
    MATCH_MP_TAC SDA_POLYFUN_MUL THEN ASM_REWRITE_TAC[ETA_AX];
    X_GEN_TAC `a:V->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:(V->A)->A`; `a:V->A`]
      SDA_POLYFUN_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_DELETE] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `g:A->complex` THEN
    MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p ==> q <=> p ==> r)`) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `g:A->complex`; `(p:(V->A)->A) a`]
      SDA_RE_QUAD) THEN
    ASM_SIMP_TAC[SDA_ABS_GT_HALF]]);;

(* ------------------------------------------------------------------------- *)
(* Denef's Lemma 10 from its Hasse-Minkowski form.                           *)
(* ------------------------------------------------------------------------- *)

let SDA_RE_ADD = prove
 (`!k:A ring g x y.
        g IN real_embeddings k /\ x IN ring_carrier k /\ y IN ring_carrier k
        ==> Re(g(ring_add k x y)) = Re(g x) + Re(g y)`,
  REWRITE_TAC[IN_REAL_EMBEDDINGS; complex_embeddings; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; RE_ADD]);;

let SDA_RE_HOMOMORPHISM = prove
 (`!k:A ring g.
        g IN real_embeddings k
        ==> ring_homomorphism(k,real_ring) (\x. Re(g x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [IN_REAL_EMBEDDINGS]) THEN
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ring_homomorphism; REAL_RING_CLAUSES; SUBSET; IN_UNIV] THEN
  ASM_SIMP_TAC[SRL_RE_MUL; SDA_RE_ADD; SRL_RE_1] THEN
  FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                                 MATCH_MP RING_HOMOMORPHISM_NEG th]) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; RE_CX; RE_NEG]);;

let SDA_RE_HM_EQ = prove
 (`!k:A ring g c y x0 x1 x2 x3 x4.
        g IN real_embeddings k /\ c IN ring_carrier k /\ y IN ring_carrier k /\
        x0 IN ring_carrier k /\ x1 IN ring_carrier k /\
        x2 IN ring_carrier k /\ x3 IN ring_carrier k /\
        x4 IN ring_carrier k /\
        ring_mul k (ring_pow k x0 2) y =
        ring_add k (ring_pow k x1 2)
         (ring_add k (ring_pow k x2 2)
           (ring_add k (ring_pow k x3 2) (ring_mul k c (ring_pow k x4 2))))
        ==> Re(g x0) pow 2 * Re(g y) =
            Re(g x1) pow 2 + Re(g x2) pow 2 + Re(g x3) pow 2 +
            Re(g c) * Re(g x4) pow 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP SDA_RE_HOMOMORPHISM)
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `\x:A. Re(g x)` o check (is_eq o concl)) THEN
  FIRST_ASSUM(fun th ->
    CONV_TAC(LAND_CONV(BINOP_CONV(RING_HOMOMORPHISM_IMAGE_CONV th)))) THEN
  REWRITE_TAC[REAL_FIELD_CLAUSES]);;

let SDA_REAL_POS_LEMMA = prove
 (`!x y x1 x2 x3 x4 c.
        ~(x = &0) /\ ~(y = &0) /\ &0 < c /\
        x pow 2 * y = x1 pow 2 + x2 pow 2 + x3 pow 2 + c * x4 pow 2
        ==> &0 < y`,
  REWRITE_TAC[REAL_POW_2] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < x * x` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_SQUARE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (x * x) * y` MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= a /\ &0 <= b /\ &0 <= c /\ &0 <= d ==> &0 <= a + b + c + d`) THEN
    ASM_SIMP_TAC[REAL_LE_SQUARE; REAL_LE_MUL; REAL_LT_IMP_LE];
    ASM_SIMP_TAC[REAL_LE_MUL_EQ] THEN ASM_REAL_ARITH_TAC]);;

let NF_HM_POSITIVITY_DIOPHANTINE = prove
 (`!k:A ring.
        number_field k /\ nf_hm_positivity k
        ==> nf_positivity_diophantine k`,
  REWRITE_TAC[nf_hm_positivity; nf_positivity_diophantine] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:A->complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hm")))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `{y:1->A | y one IN ring_carrier(ring_of_integers k) /\
              &0 < Re(g(y one))} =
    {y | (!v. y v IN ring_carrier(ring_of_integers k)) /\
         &0 < Re(g(y one))}`
  SUBST1_TAC THENL [REWRITE_TAC[FORALL_ONE_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SDA_DIOPHANTINE_CONG THEN
  EXISTS_TAC
   `\y:1->A. ~(y one = ring_0 k) /\
             ?b:num->A. (!j. b j IN ring_carrier(ring_of_integers k)) /\
                ring_mul k (ring_pow k (b 0) 2) (y one) =
                ring_add k (ring_pow k (b 1) 2)
                 (ring_add k (ring_pow k (b 2) 2)
                   (ring_add k (ring_pow k (b 3) 2)
                     (ring_mul k c (ring_pow k (b 4) 2)))) /\
                ~(b 0 = ring_0 k)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SDA_DIOPHANTINE_AND THEN CONJ_TAC THENL
     [MATCH_MP_TAC SDA_DIOPHANTINE_NONZERO THEN
      ASM_REWRITE_TAC[RING_POLYFUN_VAR];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`;
     `\q:(1+num)->A.
        ring_mul k (ring_pow k (q(INR 0)) 2) (q(INL one)) =
        ring_add k (ring_pow k (q(INR 1)) 2)
         (ring_add k (ring_pow k (q(INR 2)) 2)
           (ring_add k (ring_pow k (q(INR 3)) 2)
             (ring_mul k c (ring_pow k (q(INR 4)) 2)))) /\
        ~(q(INR 0) = ring_0 k)`] SDA_DIOPHANTINE_EXISTS) THEN
    REWRITE_TAC[dio_join] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `\j:num. j` THEN REWRITE_TAC[]] THEN
    MATCH_MP_TAC SDA_DIOPHANTINE_AND THEN CONJ_TAC THENL
     [MATCH_MP_TAC PFORM_DIOPHANTINE_EQ THEN CONJ_TAC THEN SDA_POLYFUN_TAC;
      MATCH_MP_TAC SDA_DIOPHANTINE_NONZERO THEN
      ASM_REWRITE_TAC[RING_POLYFUN_VAR]];
    ALL_TAC] THEN
  X_GEN_TAC `y:1->A` THEN REWRITE_TAC[FORALL_ONE_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:1->A) one IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[NFV_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[NFV_INTEGERS]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:num->A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `!j. (b:num->A) j IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[NFV_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `g:A->complex`; `c:A`; `(y:1->A) one`; `(b:num->A) 0`;
      `(b:num->A) 1`; `(b:num->A) 2`; `(b:num->A) 3`; `(b:num->A) 4`]
     SDA_RE_HM_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC SDA_REAL_POS_LEMMA THEN
    MAP_EVERY EXISTS_TAC
     [`Re(g((b:num->A) 0))`; `Re(g((b:num->A) 1))`; `Re(g((b:num->A) 2))`;
      `Re(g((b:num->A) 3))`; `Re(g((b:num->A) 4))`; `Re(g(c:A))`] THEN
    ASM_SIMP_TAC[SRL_RE_EQ_0];
    DISCH_TAC THEN CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `&0 < Re(g((y:1->A) one))` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP NFHT_EMBEDDING o
        CONJUNCT1 o GEN_REWRITE_RULE I [IN_REAL_EMBEDDINGS]) THEN
      SIMP_TAC[RE_CX; REAL_LT_REFL];
      ALL_TAC] THEN
    REMOVE_THEN "hm" (MP_TAC o SPEC `(y:1->A) one`) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x0:A`; `x1:A`; `x2:A`; `x3:A`; `x4:A`] THEN
    STRIP_TAC THEN
    EXISTS_TAC
     `\i. if i = 0 then x0 else if i = 1 then x1 else if i = 2 then x2
          else if i = 3 then x3 else x4:A` THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

let SDA_DENEF_COND_DIOPHANTINE = prove
 (`!k:A ring g1 a.
        nf_totally_real k /\ nf_positivity_diophantine k /\
        g1 IN complex_embeddings k /\
        a IN ring_carrier(ring_of_integers k)
        ==> diophantine (ring_of_integers k)
             {q:(1+num)->A |
                (!v. q v IN ring_carrier(ring_of_integers k)) /\
                denef_cond k g1 a (q(INL one)) (q(INR 0)) (q(INR 1))
                 (q(INR 2)) (q(INR 3)) (q(INR 4)) (q(INR 5)) (q(INR 6))
                 (q(INR 7)) (q(INR 8))}`,
  REWRITE_TAC[NF_TOTALLY_REAL_ALT] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(complex_embeddings(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS]; ALL_TAC] THEN
  SUBGOAL_THEN `g1 IN real_embeddings (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[denef_cond] THEN
  REPEAT(MATCH_MP_TAC SDA_DIOPHANTINE_AND THEN CONJ_TAC) THEN
  FIRST
   [MATCH_MP_TAC SDA_DIOPHANTINE_IN;
    MATCH_MP_TAC PFORM_DIOPHANTINE_EQ THEN CONJ_TAC;
    MATCH_MP_TAC SDA_DIOPHANTINE_DIVIDES THEN CONJ_TAC;
    MATCH_MP_TAC SDA_DIOPHANTINE_NONZERO THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SDA_DIOPHANTINE_POW2_LT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SDA_DIOPHANTINE_ABS_LT THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC SDA_DIOPHANTINE_ABS_GT THEN ASM_SIMP_TAC[]] THEN
  SDA_POLYFUN_TAC);;

(* Z = S u -S u {0} for a diophantine set S of integers containing the       *)
(* positive integers.                                                        *)

let SDA_INTEGERS_FROM_POSITIVE = prove
 (`!k:A ring (s:(1->A)->bool).
        number_field k /\ diophantine (ring_of_integers k) s /\
        (!y. y IN s ==> ?n. y one = ring_of_int k n) /\
        (!n. 1 <= n ==> (\j:1. ring_of_num k n) IN s)
        ==> diophantine (ring_of_integers k)
             {y:1->A | ?n. y one = ring_of_int k n}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "int") (LABEL_TAC "pos")))) THEN
  SUBGOAL_THEN
   `{y:1->A | ?n. y one = ring_of_int k n} =
    s UNION
    ({y | (!v. y v IN ring_carrier(ring_of_integers k)) /\
          (\j:1. ring_neg (ring_of_integers k) (y one)) IN s} UNION
     {y | (!v. y v IN ring_carrier(ring_of_integers k)) /\
          y one = ring_0 (ring_of_integers k)})`
  SUBST1_TAC THENL
   [ALL_TAC;
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_DOMAIN_RING_OF_INTEGERS o
      MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    MATCH_MP_TAC DIOPHANTINE_UNION THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIOPHANTINE_UNION THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DIOPHANTINE_PREIMAGE THEN ASM_REWRITE_TAC[] THEN
      REPEAT GEN_TAC THEN MATCH_MP_TAC RING_POLYFUN_NEG THEN
      REWRITE_TAC[RING_POLYFUN_VAR];
      MATCH_MP_TAC DIOPHANTINE_POLYFUN THEN REWRITE_TAC[RING_POLYFUN_VAR]]]
  THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:1->A` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_UNION; FORALL_ONE_THM; RING_OF_INTEGERS] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `n:int` ASSUME_TAC) THEN
    SUBGOAL_THEN `(y:1->A) = (\j:1. ring_of_int (k:A ring) n)` SUBST1_TAC
    THENL [ASM_REWRITE_TAC[FUN_EQ_THM; FORALL_ONE_THM]; REWRITE_TAC[]] THEN
    REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS] THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
     (SPEC `n:int` INT_IMAGE) THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_INT_NEG] THEN
    ASM_CASES_TAC `m = 0` THEN
    ASM_REWRITE_TAC[RING_OF_NUM_0; RING_NEG_0] THEN
    ASM_SIMP_TAC[RING_NEG_NEG; RING_OF_NUM] THENL
     [DISJ1_TAC; DISJ2_TAC THEN DISJ1_TAC] THEN
    REMOVE_THEN "pos" MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THENL
   [REMOVE_THEN "int" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "int" (MP_TAC o SPEC `\j:1. ring_neg k ((y:1->A) one)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:int`) THEN
    EXISTS_TAC `--n:int` THEN REWRITE_TAC[RING_OF_INT_NEG] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_NEG_NEG THEN
    ASM_SMT_TAC[NFV_INTEGERS];
    EXISTS_TAC `&0:int` THEN ASM_REWRITE_TAC[RING_OF_INT_0]]);;

let DENEF_TOTALLY_REAL = prove
 (`!k:A ring.
        nf_totally_real k /\ nf_positivity_diophantine k
        ==> diophantine (ring_of_integers k)
             {y:1->A | ?n. y one = ring_of_int k n}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [NF_TOTALLY_REAL_ALT]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `g1:A->complex`) THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`;
                 `&2 pow (2 * CARD(complex_embeddings(k:A ring)))`]
    NF_TOTALLY_REAL_DENEF_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC SDA_INTEGERS_FROM_POSITIVE THEN
  EXISTS_TAC
   `{y:1->A | (!v. y v IN ring_carrier(ring_of_integers k)) /\
              ?b:num->A. (!j. b j IN ring_carrier(ring_of_integers k)) /\
                         denef_cond k g1 a (y one) (b 0) (b 1) (b 2) (b 3)
                                    (b 4) (b 5) (b 6) (b 7) (b 8)}` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`ring_of_integers k:A ring`;
     `\q:(1+num)->A. denef_cond k g1 a (q(INL one)) (q(INR 0)) (q(INR 1))
                 (q(INR 2)) (q(INR 3)) (q(INR 4)) (q(INR 5)) (q(INR 6))
                 (q(INR 7)) (q(INR 8))`] SDA_DIOPHANTINE_EXISTS) THEN
    REWRITE_TAC[dio_join] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SDA_DENEF_COND_DIOPHANTINE THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `\j:num. j` THEN REWRITE_TAC[]];
    X_GEN_TAC `y:1->A` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:num->A` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `g1:A->complex`; `a:A`; `(y:1->A) one`;
      `(b:num->A) 0`; `(b:num->A) 1`; `(b:num->A) 2`; `(b:num->A) 3`;
      `(b:num->A) 4`; `(b:num->A) 5`; `(b:num->A) 6`; `(b:num->A) 7`;
      `(b:num->A) 8`] DENEF_COND_INTEGER) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `g1:A->complex`; `a:A`; `n:num`]
      DENEF_COND_NATURAL) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`x0:A`; `x1:A`; `x2:A`; `x3:A`; `x4:A`; `x5:A`; `x6:A`; `x7:A`;
      `x8:A`] THEN
    DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM; NFV_INTEGERS] THEN
    EXISTS_TAC
     `\i. if i = 0 then x0 else if i = 1 then x1 else if i = 2 then x2
          else if i = 3 then x3 else if i = 4 then x4 else if i = 5 then x5
          else if i = 6 then x6 else if i = 7 then x7 else x8:A` THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [denef_cond]) THEN
    GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

let DENEF_TOTALLY_REAL_HM = prove
 (`!k:A ring.
        nf_totally_real k /\ nf_hm_positivity k
        ==> diophantine (ring_of_integers k)
             {y:1->A | ?n. y one = ring_of_int k n}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DENEF_TOTALLY_REAL THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NF_HM_POSITIVITY_DIOPHANTINE THEN
  ASM_MESON_TAC[NF_TOTALLY_REAL_ALT]);;

let MRDP_TOTALLY_REAL = prove
 (`!k:A ring p x.
        nf_totally_real k /\ nf_positivity_diophantine k
        ==> diophantine (ring_of_integers k)
             {y:1->A | ?n. y one = ring_of_num k n /\
                           nholds (\i. if i = x then n else 0) p}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MRDP_RING_OF_INTEGERS THEN
  ASM_SIMP_TAC[DENEF_TOTALLY_REAL] THEN ASM_MESON_TAC[NF_TOTALLY_REAL_ALT]);;

let DENEF_SHLAPENTOKH = prove
 (`!k:A ring l:B ring h a1 a2 a3 a4 a6.
        nf_totally_real k /\ nf_positivity_diophantine k /\
        number_field l /\ ring_homomorphism(k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        0 < group_rank(ec_group(k,a1,a2,a3,a4,a6)) /\
        group_rank(ec_group(l,h a1,h a2,h a3,h a4,h a6)) =
        group_rank(ec_group(k,a1,a2,a3,a4,a6))
        ==> diophantine (ring_of_integers l)
             {y:1->B | ?n. y one = ring_of_int l n}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [NF_TOTALLY_REAL_ALT]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `{y:1->A | ?n. y one = ring_of_int k n}`]
    NF_DIOPHANTINE_TRANSFER) THEN
  ASM_SIMP_TAC[DENEF_TOTALLY_REAL] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`] SHLAPENTOKH_DIOPHANTINE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:1->B` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `w:1->A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `n:int`) ASSUME_TAC) THEN
    EXISTS_TAC `n:int` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `n:int`) THEN
    EXISTS_TAC `\j:1. ring_of_int k n:A` THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_denef_iface;;
type_invention_error := ellport_denef_tie;;
