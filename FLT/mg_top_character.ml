(* ========================================================================= *)
(* The character of the rational Hecke algebra of J_1(M) attached to an      *)
(* eigenform of weight two on Gamma_1(M).                                    *)
(*                                                                           *)
(* Let f be an eigenform of weight 2 on Gamma_1(M) with character chi, p a   *)
(* prime, om an algebraically closed field that receives Q_p through io, and *)
(* s a ring inside the complex numbers (through toC) with a homomorphism psi *)
(* into om and elements b l, e l that carry the eigenvalues a_l(f) and the   *)
(* values chi l at the primes l outside M and a set ps. Then the rational    *)
(* Hecke algebra hk of J_1(M) has a ring homomorphism lam into om that is io *)
(* on the scalars and satisfies lam(T_l) psi(e l) = psi(b l) and             *)
(* lam(<l>) psi(e l) = 1 at these primes: lam(T_l) is the complex conjugate  *)
(* of a_l(f) and lam(<l>) the inverse of chi l, read in om                   *)
(* (EXISTS_RING_HOM_RATIONAL_HECKE_ALGEBRA_ONE_MUL_EQ).                      *)
(*                                                                           *)
(* The proof. hk is finite over Q_p because the rational                     *)
(* Tate module is finitely generated. RATIONAL_HECKE_CHARACTER_EXTEND gives  *)
(* lam from two inputs. First, an integer polynomial in the T_l and <l> that *)
(* kills J_1(M) vanishes at the values e l ^ (phi(M) - 1) * b l and          *)
(* e l ^ (phi(M) - 1) of s (HECKE_RELATION_JONE_EIGENFORM_VALUES): it        *)
(* vanishes at the point (a_l(f), chi l) (HECKE_RELATION_JONE_EIGENFORM),    *)
(* hence at the complex conjugate point, and the conjugates are              *)
(* inv(chi l) * a_l(f) and inv(chi l) = chi l ^ (phi(M) - 1). Second, a      *)
(* family of the Hecke algebra that is independent over the integers modulo  *)
(* the annihilator of J_1(M) gives operators on the rational Tate module     *)
(* that are independent over Q_p (LINEAR_INDEPENDENT_RATIONAL_HECKE_REP_ONE).*)
(*                                                                           *)
(* The first section holds general lemmas. No new definitions.               *)
(* ========================================================================= *)

let mg_top_character_saved_tie = !type_invention_error;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mg_g1_defs.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/curvebcembed.ml";;
(* Priorities and flag as the file mg_top_corr.ml set them at this place. *)
type_invention_error := false;;
needs "FLT/curvepic0diff.ml";;
(* Priorities and flag as the file mg_top_corr.ml set them at this place. *)
type_invention_error := false;;
needs "FLT/curvecorrdiff.ml";;
(* Priorities and flag as mg_top_corr.ml and 1 more file set them here. *)
type_invention_error := false;;
needs "FLT/mg_top_algebra.ml";;
type_invention_error := false;;
needs "FLT/mg_lat_module.ml";;
type_invention_error := false;;
needs "FLT/mg_lat_compare.ml";;
type_invention_error := false;;
needs "FLT/mg_diff_end.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mg_top_tatefg.ml";;
type_invention_error := false;;
needs "FLT/mg_hecke_extend.ml";;
type_invention_error := false;;
needs "FLT/mg_tatemodule_operators.ml";;
type_invention_error := false;;
needs "FLT/mg_top_algebra.ml";;
type_invention_error := false;;
needs "FLT/mg_lat_lindep.ml";;
type_invention_error := false;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
needs "FLT/mf_primperiod.ml";;
type_invention_error := false;;
needs "FLT/mf_nebenbasis.ml";;
type_invention_error := false;;
needs "FLT/mg_top_relation_lattice.ml";;

let mg_top_character_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* The free variable of a goal with a given name (its type is long).         *)

let mg_top_character_free (nm:string) ((asl,w):goal) : term =
  let fvs = itlist (union o frees o concl o snd) asl (frees w) in
  find (fun v -> fst(dest_var v) = nm) fvs;;

(* The test "is a left injection" at the two injections.                     *)

let mg_top_character_isl = prove
 (`(!l:num. (?m:num. (INL l:num+num) = INL m) <=> T) /\
   (!l:num. (?m:num. (INR l:num+num) = INL m) <=> F)`,
  REWRITE_TAC[sum_INJECTIVE; sum_DISTINCT] THEN MESON_TAC[]);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The inverse and the complex conjugate of a value of a Dirichlet character *)
(* modulo d at a number prime to d are its power with exponent phi(d) - 1.   *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_CHARACTER_INV_CNJ_POW = prove
 (`!d (c:num->complex) n.
        ~(d = 0) /\ dirichlet_character d c /\ coprime(n,d)
        ==> c n pow (phi d - 1) = inv(c n) /\
            c n pow (phi d - 1) = cnj(c n) /\
            c n pow (phi d) = Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:num`; `c:num->complex`; `n:num`]
    DIRICHLET_CHARACTER_ROOT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[COPRIME_SYM]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(c:num->complex) n * c n pow (phi d - 1) = Cx(&1)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 complex_pow)] THEN
    SUBGOAL_THEN `SUC(phi d - 1) = phi d` SUBST1_TAC THENL
     [MP_TAC(SPEC `d:num` PHI_EQ_0) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`d:num`; `c:num->complex`; `n:num`]
    DIRICHLET_CHARACTER_MUL_CNJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `(c:num->complex) n * c n pow (phi d - 1) = Cx(&1)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  UNDISCH_TAC `(c:num->complex) n * c n pow (phi d - 1) = Cx(&1)` THEN
  SPEC_TAC(`(c:num->complex) n pow (phi d - 1)`,`y:complex`) THEN
  SPEC_TAC(`cnj((c:num->complex) n)`,`w:complex`) THEN
  SPEC_TAC(`(c:num->complex) n`,`x:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ========================================================================= *)
(* The relations of J_1(M) at the values in the ring s.                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An integer polynomial in the T_l and <l> (l prime, outside M and ps) that *)
(* kills J_1(M) vanishes at the values e l ^ (phi(M) - 1) * b l and          *)
(* e l ^ (phi(M) - 1) of s: under toC these are the complex conjugates of    *)
(* a_l(f) and chi l, complex conjugation is a ring automorphism that fixes   *)
(* the integers, and toC is injective.                                       *)
(* ------------------------------------------------------------------------- *)

let HECKE_RELATION_JONE_EIGENFORM_VALUES = prove
 (`!(k:B ring) (h:real->B) (s:A ring) (M:num) (chi:num->complex)
    (f:complex->complex) (ps:num->bool) (toC:A->complex) (b:num->A)
    (e:num->A) (t:((num+num)->num)->int).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0) /\
     dirichlet_character M chi /\ gamma1_eigenform_with M 2 chi f /\
     hecke_diamond_inputs_all k h M /\
     ring_homomorphism (s,complex_ring) toC /\
     (!x y. x IN ring_carrier s /\ y IN ring_carrier s /\ toC x = toC y
            ==> x = y) /\
     (!n. b n IN ring_carrier s /\ e n IN ring_carrier s) /\
     (!l. prime l /\ ~(l divides M) /\ ~(l IN ps)
          ==> toC (b l) = qcoefficient (&1) f l /\ toC (e l) = chi l) /\
     t IN ring_carrier
           (poly_ring integer_ring
              ({INL l | prime l /\ ~(l divides M) /\ ~(l IN ps)} UNION
               {INR l | prime l /\ ~(l divides M) /\ ~(l IN ps)})) /\
     (!x. x IN group_carrier(jone k h M)
          ==> hecke_module_one_bar k h M t x = group_id(jone k h M))
     ==> poly_extend (integer_ring,s) (ring_of_int s)
           (\i. if ?l. i = INL l
                then ring_mul s (ring_pow s (e (OUTL i)) (phi M - 1))
                                (b (OUTL i))
                else ring_pow s (e (OUTR i)) (phi M - 1)) t =
         ring_0 s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `gv = \i:num+num.
           if ?l. i = INL l
           then ring_mul (s:A ring) (ring_pow s (e (OUTL i)) (phi M - 1))
                         (b (OUTL i))
           else ring_pow s ((e:num->A) (OUTR i)) (phi M - 1)` THEN
  ABBREV_TAC
   `lamv = \i:num+num.
             if ?l. i =
                 INL l then qcoefficient (&1) (f:complex->complex) (OUTL i)
             else (chi:num->complex) (OUTR i)` THEN
  ABBREV_TAC
   `ks = {INL l | prime l /\ ~(l divides M) /\ ~(l IN (ps:num->bool))} UNION
         {INR l | prime l /\ ~(l divides M) /\ ~(l IN ps)}` THEN
  ABBREV_TAC
   `ks0 = {INL l | prime l /\ ~(l divides M)} UNION
          {INR l | prime l /\ ~(l divides M)}` THEN
  SUBGOAL_THEN
   `(t:((num+num)->num)->int) IN ring_carrier (poly_ring integer_ring ks0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`integer_ring`; `ks:num+num->bool`; `ks0:num+num->bool`]
     RING_HOMOMORPHISM_POLY_RING_INCLUSION) THEN
    ANTS_TAC THENL
     [MAP_EVERY EXPAND_TAC ["ks"; "ks0"] THEN
      REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [gamma1_eigenform_with]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
   [gamma1_has_nebentypus]) THEN
  SUBGOAL_THEN
  `~(!z. z IN upper_halfplane ==> (f:complex->complex) z = Cx(&0))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`&1:real`; `f:complex->complex`; `\z:complex. Cx(&0)`]
      QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o C AP_THM `1`) THEN
    ASM_SIMP_TAC[QCOEFF_CONST; REAL_LT_01; CX_INJ; REAL_OF_NUM_EQ;
                 ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `chi:num->complex`;
    `f:complex->complex`; `t:((num+num)->num)->int`]
   HECKE_RELATION_JONE_EIGENFORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `complex_ring`; `complex_ring`;
    `ring_of_int complex_ring`; `ks0:num+num->bool`;
    `lamv:num+num->complex`; `cnj`; `t:((num+num)->num)->int`]
   POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                  RING_HOMOMORPHISM_CNJ; COMPLEX_RING_CLAUSES; SUBSET_UNIV;
                  CNJ_CX] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`integer_ring`; `s:A ring`; `complex_ring`; `ring_of_int (s:A ring)`;
    `ks:num+num->bool`; `gv:num+num->A`; `toC:A->complex`;
    `t:((num+num)->num)->int`]
   POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `i:num+num` THEN DISCH_THEN(K ALL_TAC) THEN
    EXPAND_TAC "gv" THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_POW];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `poly_extend (integer_ring,complex_ring)
      ((toC:A->complex) o ring_of_int (s:A ring)) (toC o (gv:num+num->A))
      (t:((num+num)->num)->int) =
    poly_extend (integer_ring,complex_ring)
      (cnj o ring_of_int complex_ring) (cnj o (lamv:num+num->complex)) t`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `ks:num+num->bool` THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; o_THM] THEN CONJ_TAC THENL
     [GEN_TAC THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
       (ASSUME `ring_homomorphism (s:A ring,complex_ring) toC`)] THEN
      REWRITE_TAC[COMPLEX_RING_OF_INT; CNJ_CX];
      ALL_TAC] THEN
    EXPAND_TAC "ks" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num+num` THEN
    DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    MAP_EVERY EXPAND_TAC ["gv"; "lamv"] THEN
    REWRITE_TAC[mg_top_character_isl; OUTL; OUTR] THEN
    (SUBGOAL_THEN `coprime(l:num,M)` ASSUME_TAC THENL
      [ASM_SMT_TAC[PRIME_COPRIME_EQ]; ALL_TAC]) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism (s:A ring,complex_ring) toC`);
                 MATCH_MP RING_HOMOMORPHISM_POW
                  (ASSUME `ring_homomorphism (s:A ring,complex_ring) toC`);
                 RING_POW; COMPLEX_RING_CLAUSES; COMPLEX_RING_POW] THEN
    MP_TAC(SPECL [`M:num`; `chi:num->complex`; `l:num`]
      DIRICHLET_CHARACTER_INV_CNJ_POW) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THENL
     [DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC CUSP_FORM_CONJ_HECKE_EIGENVALUE_EQ_OF_HAS_NEBENTYPUS THEN
      MAP_EVERY EXISTS_TAC [`M:num`; `2`; `f:complex->complex`] THEN
      ASM_SIMP_TAC[ARITH_RULE `1 <= 2`];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)];
    ALL_TAC] THEN
  MATCH_MP_TAC(ASSUME
   `!x y. x IN ring_carrier (s:A ring) /\ y IN ring_carrier s /\
          (toC:A->complex) x = toC y
          ==> x = y`) THEN
  REWRITE_TAC[POLY_EXTEND; RING_0] THEN
  ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
   (ASSUME `ring_homomorphism (s:A ring,complex_ring) toC`);
   COMPLEX_RING_CLAUSES]);;

(* ========================================================================= *)
(* The character.                                                            *)
(* ========================================================================= *)

let EXISTS_RING_HOM_RATIONAL_HECKE_ALGEBRA_ONE_MUL_EQ =
  prove
 (`!(k:B ring) (h:real->B) (om:C ring) (s:A ring)
   (M:num) (chi:num->complex) (f:complex->complex) (p:num) (ps:num->bool)
   io (toC:A->complex) (psi:A->C) (b:num->A) (e:num->A).
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ dirichlet_character M chi /\
    gamma1_eigenform_with M 2 chi f /\
    prime p /\ hecke_diamond_inputs_all k h M /\
    algebraically_closed_field om /\
    ring_homomorphism (padic_number_field p,om) io /\
    ring_homomorphism(s,complex_ring) toC /\
    (!x y. x IN ring_carrier s /\ y IN ring_carrier s /\ toC x = toC y
           ==> x = y) /\
    ring_homomorphism(s,om) psi /\
    (!n. b n IN ring_carrier s /\ e n IN ring_carrier s) /\
    (!l. prime l /\ ~(l divides M) /\ ~(l IN ps)
         ==> toC (b l) = qcoefficient (&1) f l /\ toC (e l) = chi l)
    ==> let ee = hecke_module_one_bar k h M
        and vm = rational_tate_module (jone k h M) p in
        let hk = rational_hecke_algebra_one (jone k h M) p ee
        and dia = rational_diamond_one (jone k h M) p ee
        and tl = rational_hecke_one (jone k h M) p ee in
        ?lam. ring_homomorphism(hk,om) lam /\
              (!c. c IN ring_carrier(padic_number_field p)
                   ==> lam (RESTRICTION (group_carrier(FST vm)) (SND vm c)) =
                       io c) /\
              (!l. prime l /\ ~(l divides M) /\ ~(l IN ps)
                   ==> ring_mul om (lam (tl l)) (psi (e l)) = psi (b l) /\
                       ring_mul om (lam (dia l)) (psi (e l)) = ring_1 om)`,
  let lem = prove
   (`!(r:A ring) x y z.
        x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r /\
        ring_mul r x y = ring_1 r
        ==> ring_mul r (ring_mul r y z) x = z /\
            ring_mul r y x = ring_1 r`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let repfun = prove
   (`!(e:(((num+num)->num)->int)->A->A).
        rational_hecke_rep_one e = (\t y n. e t (y n))`,
    REWRITE_TAC[FUN_EQ_THM; rational_hecke_rep_one]) in
  let toc_hom =
    ASSUME `ring_homomorphism (s:A ring,complex_ring) (toC:A->complex)`
  and psi_hom =
    ASSUME `ring_homomorphism (s:A ring,om:C ring) (psi:A->C)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `field (k:B ring) /\ ring_homomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_diamond_commute_bar (k:B ring) (h:real->B) M`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HECKE_DIAMOND_COMMUTE_BAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`] JONE_HECKE_MODULE) THEN
  ASM_REWRITE_TAC[hecke_alg_one] THEN DISCH_TAC THEN
  (fun gl -> MP_TAC(ISPECL
    [`jone (k:B ring) (h:real->B) M`; `p:num`;
     `{INL l | prime l} UNION IMAGE INR (:num)`;
     `hecke_module_one_bar (k:B ring) (h:real->B) M`;
     `{INL l | prime l /\ ~(l divides M) /\ ~(l IN (ps:num->bool))} UNION
      {INR l | prime l /\ ~(l divides M) /\ ~(l IN ps)}`;
     `om:C ring`; mg_top_character_free "io" gl; `s:A ring`; `psi:A->C`;
     `\i:num+num.
         if ?l. i = INL l
         then ring_mul (s:A ring) (ring_pow s (e (OUTL i)) (phi M - 1))
                       (b (OUTL i))
         else ring_pow s ((e:num->A) (OUTR i)) (phi M - 1)`]
    RATIONAL_HECKE_CHARACTER_EXTEND) gl) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL
       [`jone (k:B ring) (h:real->B) M`; `p:num`;
        `poly_ring integer_ring ({INL l | prime l} UNION IMAGE INR (:num))`;
        `hecke_module_one_bar (k:B ring) (h:real->B) M`]
       RATIONAL_TATE_MODULE_OPERATOR_ALGEBRA_FINITE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC RATIONAL_TATE_MODULE_JONE_FINITELY_GENERATED THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
      MESON_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `i:num+num` THEN DISCH_THEN(K ALL_TAC) THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW];
      X_GEN_TAC `t:((num+num)->num)->int` THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:B ring`; `h:real->B`; `s:A ring`; `M:num`; `chi:num->complex`;
        `f:complex->complex`; `ps:num->bool`; `toC:A->complex`; `b:num->A`;
        `e:num->A`; `t:((num+num)->num)->int`]
       HECKE_RELATION_JONE_EIGENFORM_VALUES) THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`n:num`; `t:num->((num+num)->num)->int`] THEN
      DISCH_TAC THEN
      MP_TAC(REWRITE_RULE[hecke_alg_one; rational_hecke_rep_one]
       (ISPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`; `n:num`;
                `t:num->((num+num)->num)->int`]
          LINEAR_INDEPENDENT_RATIONAL_HECKE_REP_ONE)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  (fun gl -> EXISTS_TAC (mg_top_character_free "lam" gl) gl) THEN
  REWRITE_TAC[rational_hecke_algebra_one; rational_hecke_one;
              rational_diamond_one; hecke_alg_one; hecke_gen_one;
              diamond_gen; repfun] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(l:num,M)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(INL l:num+num) IN
    {INL l | prime l /\ ~(l divides M) /\ ~(l IN (ps:num->bool))} UNION
    {INR l | prime l /\ ~(l divides M) /\ ~(l IN ps)} /\
    (INR l:num+num) IN
    {INL l | prime l /\ ~(l divides M) /\ ~(l IN (ps:num->bool))} UNION
    {INR l | prime l /\ ~(l divides M) /\ ~(l IN ps)}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    CONJ_TAC THENL [DISJ1_TAC; DISJ2_TAC] THEN
    EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[mg_top_character_isl; OUTL; OUTR] THEN
  SUBGOAL_THEN
   `ring_mul s ((e:num->A) l) (ring_pow s (e l) (phi M - 1)) = ring_1 s`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 ring_pow)] THEN
    SUBGOAL_THEN `SUC(phi M - 1) = phi M` SUBST1_TAC THENL
     [MP_TAC(SPEC `M:num` PHI_EQ_0) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(ASSUME
     `!x y. x IN ring_carrier (s:A ring) /\ y IN ring_carrier s /\
            (toC:A->complex) x = toC y
            ==> x = y`) THEN
    ASM_SIMP_TAC[RING_POW; RING_1; MATCH_MP RING_HOMOMORPHISM_POW toc_hom;
                 MATCH_MP RING_HOMOMORPHISM_1 toc_hom;
                 COMPLEX_RING_CLAUSES; COMPLEX_RING_POW] THEN
    MP_TAC(SPECL [`M:num`; `chi:num->complex`; `l:num`]
      DIRICHLET_CHARACTER_INV_CNJ_POW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:A ring`; `(e:num->A) l`; `ring_pow s ((e:num->A) l) (phi M - 1)`;
    `(b:num->A) l`] lem) THEN
  ASM_SIMP_TAC[RING_POW] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL psi_hom); RING_MUL;
               RING_POW; MATCH_MP RING_HOMOMORPHISM_1 psi_hom]);;

the_interface := mg_top_character_saved_interface;;
type_invention_error := mg_top_character_saved_tie;;
