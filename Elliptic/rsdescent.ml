(* ========================================================================= *)
(* The Rubin-Silverberg family, part 2: icosahedral orbits of Klein data,    *)
(* descent of the family to Q, and supporting facts for the 3-5 switch.      *)
(*                                                                           *)
(*   icosahedral symmetries acting on points: inverses, Moebius              *)
(*   denominators, the forms at g u, data to data, and fixed points          *)
(*   (RS_ICO_SYMMETRY_INV, RS_ICO_MOEB_FORMS, RS_ICO_FIXED_POINT)            *)
(*   the orbit of a Klein datum: at most 60 data, and for a, b <> 0 any two  *)
(*   are related by a symmetry (RS_KLEIN_DATUM_FINITE, RS_KLEIN_DATUM_ORBIT) *)
(*   the family: invariance under symmetries, polynomial form, rational      *)
(*   coefficients for rational a, b, l (RS_EXISTS_POLYNOMIAL_FAMILY), the    *)
(*   discriminant of the members (RS_MEMBER_DISC) and of the leading         *)
(*   coefficients (RS_DISC_COEFF_NZ) traces of Frobenius are congruent mod n *)
(*   under a Galois isomorphism of n-torsion                                 *)
(*   (EC_TRACE_CONGRUENT_OF_TORSION_ISO), semistability and integral models  *)
(*   by congruence (EC_SEMISTABLE_OF_CONGRUENT,                              *)
(*   EC_INTEGRAL_MODEL_OF_SHORT_CONGRUENT)                                   *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/rsfamily.ml";;
needs "Elliptic/ecgalq2.ml";;
needs "Elliptic/ecshort.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_rsdescent_iface = !the_interface;;
let ellport_rsdescent_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Icosahedral symmetries acting on points.                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Carrier facts and small lemmas.                                           *)
(* ------------------------------------------------------------------------- *)

let ICG_FORMS_CARRIER = prove
 (`!(k:A ring) u.
        u IN ring_carrier k
        ==> rs_klein_v k u IN ring_carrier k /\
            rs_klein_h k u IN ring_carrier k /\
            rs_klein_t k u IN ring_carrier k /\
            rs_beta k u IN ring_carrier k /\
            rs_gamma k u IN ring_carrier k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rs_klein_v; rs_klein_h; rs_klein_t; rs_beta; rs_gamma] THEN
  RING_CARRIER_TAC);;

let ICG_SYM_CARRIER = prove
 (`!(k:A ring) g00 g01 g10 g11.
        rs_ico_symmetry k (g00,g01,g10,g11)
        ==> g00 IN ring_carrier k /\ g01 IN ring_carrier k /\
            g10 IN ring_carrier k /\ g11 IN ring_carrier k`,
  SIMP_TAC[rs_ico_symmetry]);;

let ICG_MUL_EQ_NZ = prove
 (`!(k:A ring) x y z.
        x IN ring_carrier k /\ ring_mul k x y = z /\ ~(z = ring_0 k)
        ==> ~(y = ring_0 k)`,
  MESON_TAC[RING_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* A matrix keeping VHom: the Moebius denominator is nonzero at u with       *)
(* V(u) <> 0, and d^12 V(g u) = V(u).                                        *)
(* ------------------------------------------------------------------------- *)

let ICG_MOEB_V = prove
 (`!(k:A ring) g00 g01 g10 g11 u.
        field k /\
        g00 IN ring_carrier k /\ g01 IN ring_carrier k /\
        g10 IN ring_carrier k /\ g11 IN ring_carrier k /\
        (!n d. n IN ring_carrier k /\ d IN ring_carrier k
               ==> rs_klein_vhom k
                    (ring_add k (ring_mul k g00 n) (ring_mul k g01 d))
                    (ring_add k (ring_mul k g10 n) (ring_mul k g11 d)) =
                   rs_klein_vhom k n d) /\
        u IN ring_carrier k /\ ~(rs_klein_v k u = ring_0 k)
        ==> ~(ring_add k (ring_mul k g10 u) g11 = ring_0 k) /\
            ring_mul k (ring_pow k (ring_add k (ring_mul k g10 u) g11) 12)
             (rs_klein_v k (rs_moeb k (g00,g01,g10,g11) u)) =
            rs_klein_v k u /\
            ~(rs_klein_v k (rs_moeb k (g00,g01,g10,g11) u) = ring_0 k)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fld g0 g1 g2 g3 gv u vu" THEN
  REMOVE_THEN "gv" (MP_TAC o SPECL [`u:A`; `ring_1 k:A`]) THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID; RS_KLEIN_VHOM_ONE] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(ring_add k (ring_mul k g10 u) g11 = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `rs_klein_vhom k (ring_add k (ring_mul k g00 u) g01)
       (ring_add k (ring_mul k g10 u) g11) = rs_klein_v k (u:A)` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ICS_VHOM_ZERO; RING_ADD; RING_MUL] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_add k (ring_mul k g00 u) g01:A`;
                 `ring_add k (ring_mul k g10 u) g11:A`]
    RS_KLEIN_FORMS_DIV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[rs_moeb] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ICG_MUL_EQ_NZ THEN
  MAP_EVERY EXISTS_TAC
   [`ring_pow k (ring_add k (ring_mul k g10 u) g11) 12:A`;
    `rs_klein_v k (u:A)`] THEN
  ASM_SIMP_TAC[RING_POW; RING_ADD; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The adjugate: invariant forms, the Moebius maps and the covariance law.   *)
(* ------------------------------------------------------------------------- *)

let ICG_FORM_INV = prove
 (`!(k:A ring) (q:A->A->A) g00 g01 g10 g11.
        g00 IN ring_carrier k /\ g01 IN ring_carrier k /\
        g10 IN ring_carrier k /\ g11 IN ring_carrier k /\
        ring_sub k (ring_mul k g00 g11) (ring_mul k g01 g10) = ring_1 k /\
        (!n d. n IN ring_carrier k /\ d IN ring_carrier k
               ==> q (ring_add k (ring_mul k g00 n) (ring_mul k g01 d))
                     (ring_add k (ring_mul k g10 n) (ring_mul k g11 d)) =
                   q n d)
        ==> !n d. n IN ring_carrier k /\ d IN ring_carrier k
                  ==> q (ring_add k (ring_mul k g11 n)
                          (ring_mul k (ring_neg k g01) d))
                        (ring_add k (ring_mul k (ring_neg k g10) n)
                          (ring_mul k g00 d)) =
                      q n d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_add k (ring_mul k g11 n) (ring_mul k (ring_neg k g01) d):A`;
    `ring_add k (ring_mul k (ring_neg k g10) n) (ring_mul k g00 d):A`]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!x y n d (z:A).
      x = n /\ y = d ==> ((q:A->A->A) x y = z ==> z = q n d)`) THEN
  CONJ_TAC THEN RING_TAC);;

let ICG_MOEB_INV = prove
 (`!(k:A ring) g00 g01 g10 g11 u.
        field k /\
        g00 IN ring_carrier k /\ g01 IN ring_carrier k /\
        g10 IN ring_carrier k /\ g11 IN ring_carrier k /\
        u IN ring_carrier k /\
        ring_sub k (ring_mul k g00 g11) (ring_mul k g01 g10) = ring_1 k /\
        ~(ring_add k (ring_mul k (ring_neg k g10) u) g00 = ring_0 k)
        ==> ring_mul k (ring_add k (ring_mul k (ring_neg k g10) u) g00)
             (ring_add k
               (ring_mul k g10
                 (rs_moeb k (g11,ring_neg k g01,ring_neg k g10,g00) u))
               g11) = ring_1 k /\
            rs_moeb k (g00,g01,g10,g11)
             (rs_moeb k (g11,ring_neg k g01,ring_neg k g10,g00) u) = u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rs_moeb; ring_div] THEN
  ABBREV_TAC `e = ring_add k (ring_mul k (ring_neg k g10) u) g00:A` THEN
  SUBGOAL_THEN `e IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A`] RING_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv k e:A`,`ie:A`) THEN GEN_TAC THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC
   `dw = ring_add k (ring_mul k g10
          (ring_mul k (ring_add k (ring_mul k g11 u) (ring_neg k g01)) ie))
          g11:A` THEN
  SUBGOAL_THEN `dw IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "dw" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k e dw = ring_1 (k:A ring)` ASSUME_TAC THENL
   [RING_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A`; `dw:A`] RING_LINV_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN RING_TAC);;

let ICG_COV_INV_CORE = prove
 (`!(k:A ring) g00 g01 g10 g11 e dw bw gw bu gu.
        g00 IN ring_carrier k /\ g01 IN ring_carrier k /\
        g10 IN ring_carrier k /\ g11 IN ring_carrier k /\
        e IN ring_carrier k /\ dw IN ring_carrier k /\
        bw IN ring_carrier k /\ gw IN ring_carrier k /\
        bu IN ring_carrier k /\ gu IN ring_carrier k /\
        ring_sub k (ring_mul k g00 g11) (ring_mul k g01 g10) = ring_1 k /\
        ring_mul k e dw = ring_1 k /\
        ring_mul k dw bu =
        ring_add k (ring_mul k g00 bw) (ring_mul k g01 gw) /\
        ring_mul k dw gu =
        ring_add k (ring_mul k g10 bw) (ring_mul k g11 gw)
        ==> ring_mul k e bw =
            ring_add k (ring_mul k g11 bu) (ring_mul k (ring_neg k g01) gu) /\
            ring_mul k e gw =
            ring_add k (ring_mul k (ring_neg k g10) bu) (ring_mul k g00 gu)`,
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* ICG target: the inverse of a symmetry is one.                             *)
(* ------------------------------------------------------------------------- *)

let RS_ICO_SYMMETRY_INV = prove
 (`!(k:A ring) g00 g01 g10 g11.
        field k /\ rs_ico_symmetry k (g00,g01,g10,g11)
        ==> rs_ico_symmetry k (g11,ring_neg k g01,ring_neg k g10,g00)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[rs_ico_symmetry] THEN
  INTRO_TAC "g0 g1 g2 g3 gd gv gh gt gc" THEN
  SUBGOAL_THEN
   `ring_neg k g01 IN ring_carrier k /\
    ring_neg k g10 IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n d. n IN ring_carrier k /\ d IN ring_carrier k
          ==> rs_klein_vhom k
               (ring_add k (ring_mul k g11 n) (ring_mul k (ring_neg k g01) d))
               (ring_add k (ring_mul k (ring_neg k g10) n)
                 (ring_mul k g00 d)) =
              rs_klein_vhom k n (d:A)`
  (LABEL_TAC "iv") THENL
   [MATCH_MP_TAC ICG_FORM_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [RING_TAC;
    MATCH_MP_TAC ICG_FORM_INV THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ICG_FORM_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u:A` THEN INTRO_TAC "u vu e" THEN
  MP_TAC(ISPECL [`k:A ring`; `g11:A`; `ring_neg k g01:A`; `ring_neg k g10:A`;
                 `g00:A`; `u:A`] ICG_MOEB_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g00:A`; `g01:A`; `g10:A`; `g11:A`; `u:A`]
    ICG_MOEB_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `w = rs_moeb k (g11,ring_neg k g01,ring_neg k g10,g00) (u:A)` THEN
  SUBGOAL_THEN `w IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN MATCH_MP_TAC ICS_MOEB_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g00:A`; `g01:A`; `g10:A`; `g11:A`; `w:A`]
    ICG_MOEB_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "gc" (MP_TAC o SPEC `w:A`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN MATCH_MP_TAC ICG_COV_INV_CORE THEN
  EXISTS_TAC `ring_add k (ring_mul k g10 w) g11:A` THEN
  ASM_SIMP_TAC[ICG_FORMS_CARRIER; RING_ADD; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The forms at g u for a symmetry g.                                        *)
(* ------------------------------------------------------------------------- *)

let ICG_MOEB_FACTS = prove
 (`!(k:A ring) g00 g01 g10 g11 u.
        field k /\ rs_ico_symmetry k (g00,g01,g10,g11) /\
        u IN ring_carrier k /\ ~(rs_klein_v k u = ring_0 k)
        ==> rs_moeb k (g00,g01,g10,g11) u IN ring_carrier k /\
            ~(ring_add k (ring_mul k g10 u) g11 = ring_0 k) /\
            ~(rs_klein_v k (rs_moeb k (g00,g01,g10,g11) u) = ring_0 k) /\
            ring_mul k (ring_pow k (ring_add k (ring_mul k g10 u) g11) 12)
             (rs_klein_v k (rs_moeb k (g00,g01,g10,g11) u)) =
            rs_klein_v k u /\
            ring_mul k (ring_pow k (ring_add k (ring_mul k g10 u) g11) 20)
             (rs_klein_h k (rs_moeb k (g00,g01,g10,g11) u)) =
            rs_klein_h k u /\
            ring_mul k (ring_pow k (ring_add k (ring_mul k g10 u) g11) 30)
             (rs_klein_t k (rs_moeb k (g00,g01,g10,g11) u)) =
            rs_klein_t k u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rs_ico_symmetry] THEN
  INTRO_TAC "fld (g0 g1 g2 g3 gd gv gh gt gc) u vu" THEN
  MP_TAC(ISPECL [`k:A ring`; `g00:A`; `g01:A`; `g10:A`; `g11:A`; `u:A`]
    ICG_MOEB_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[ICS_MOEB_CARRIER] THEN
  REMOVE_THEN "gh" (MP_TAC o SPECL [`u:A`; `ring_1 k:A`]) THEN
  REMOVE_THEN "gt" (MP_TAC o SPECL [`u:A`; `ring_1 k:A`]) THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID; RS_KLEIN_HHOM_ONE; RS_KLEIN_THOM_ONE] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_add k (ring_mul k g00 u) g01:A`;
                 `ring_add k (ring_mul k g10 u) g11:A`]
    RS_KLEIN_FORMS_DIV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM rs_moeb] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* ICG targets: the Moebius denominator and the forms at g u.                *)
(* ------------------------------------------------------------------------- *)

let RS_ICO_MOEB_DEN_NZ = prove
 (`!(k:A ring) g00 g01 g10 g11 u.
        field k /\ rs_ico_symmetry k (g00,g01,g10,g11) /\
        u IN ring_carrier k /\ ~(rs_klein_v k u = ring_0 k)
        ==> ~(ring_add k (ring_mul k g10 u) g11 = ring_0 k) /\
            ~(rs_klein_v k (rs_moeb k (g00,g01,g10,g11) u) = ring_0 k)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP ICG_MOEB_FACTS) THEN
  SIMP_TAC[]);;

let RS_ICO_MOEB_FORMS = prove
 (`!(k:A ring) g00 g01 g10 g11 u.
        field k /\ rs_ico_symmetry k (g00,g01,g10,g11) /\
        u IN ring_carrier k /\ ~(rs_klein_v k u = ring_0 k)
        ==> ring_mul k (ring_pow k (ring_add k (ring_mul k g10 u) g11) 12)
             (rs_klein_v k (rs_moeb k (g00,g01,g10,g11) u)) = rs_klein_v k u /\
            ring_mul k (ring_pow k (ring_add k (ring_mul k g10 u) g11) 20)
             (rs_klein_h k (rs_moeb k (g00,g01,g10,g11) u)) = rs_klein_h k u /\
            ring_mul k (ring_pow k (ring_add k (ring_mul k g10 u) g11) 30)
             (rs_klein_t k (rs_moeb k (g00,g01,g10,g11) u)) = rs_klein_t k u`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP ICG_MOEB_FACTS) THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Klein data are mapped to Klein data.                                      *)
(* ------------------------------------------------------------------------- *)

let ICG_DATUM_CORE = prove
 (`!(k:A ring) a b d v h vw hw.
        field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        d IN ring_carrier k /\ v IN ring_carrier k /\ h IN ring_carrier k /\
        vw IN ring_carrier k /\ hw IN ring_carrier k /\ ~(d = ring_0 k) /\
        ring_mul k (ring_pow k d 12) vw = v /\
        ring_mul k (ring_pow k d 20) hw = h /\
        ring_add k
         (ring_mul k (ring_pow k h 3)
           (ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
             (ring_mul k (ring_of_num k 27) (ring_pow k b 2))))
         (ring_mul k (ring_mul k (ring_of_num k 6912) (ring_pow k a 3))
           (ring_pow k v 5)) = ring_0 k
        ==> ring_add k
             (ring_mul k (ring_pow k hw 3)
               (ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
                 (ring_mul k (ring_of_num k 27) (ring_pow k b 2))))
             (ring_mul k (ring_mul k (ring_of_num k 6912) (ring_pow k a 3))
               (ring_pow k vw 5)) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_pow k d 60:A`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; FIELD_POW_EQ_0; RING_0;
               ARITH_EQ] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> is_eq(concl th) && is_var(rhs(concl th))))) THEN
  RING_TAC);;

let RS_ICO_MOEB_DATUM = prove
 (`!(k:A ring) g00 g01 g10 g11 a b u.
        field k /\ rs_ico_symmetry k (g00,g01,g10,g11) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ u IN ring_carrier k /\
        rs_klein_datum k a b u
        ==> rs_klein_datum k a b (rs_moeb k (g00,g01,g10,g11) u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rs_klein_datum] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ICG_SYM_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `g00:A`; `g01:A`; `g10:A`; `g11:A`; `u:A`]
    ICG_MOEB_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ICG_DATUM_CORE THEN
  MAP_EVERY EXISTS_TAC
   [`ring_add k (ring_mul k g10 u) g11:A`; `rs_klein_v k (u:A)`;
    `rs_klein_h k (u:A)`] THEN
  ASM_SIMP_TAC[ICG_FORMS_CARRIER; RING_ADD; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* rs_beta(u) - u rs_gamma(u) <> 0 when V(u) H(u) T(u) <> 0 and 2, 3 <> 0.   *)
(* ------------------------------------------------------------------------- *)

let ICG_NUM_144_NZ = prove
 (`!(k:A ring).
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k)
        ==> ~(ring_of_num k 144 = ring_0 k)`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBST1_TAC(ARITH_RULE `144 = 2 EXP 4 * 3 EXP 2`) THEN
  ASM_SIMP_TAC[RING_OF_NUM_MUL; RING_OF_NUM_EXP; INTEGRAL_DOMAIN_MUL_EQ_0;
               INTEGRAL_DOMAIN_POW_EQ_0; RING_POW; RING_OF_NUM]);;

let ICG_DIV_NZ = prove
 (`!(k:A ring) x y.
        field k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
        ~(x = ring_0 k) /\ ~(y = ring_0 k)
        ==> ~(ring_div k x y = ring_0 k)`,
  SIMP_TAC[FIELD_DIV_EQ_0]);;

let ICG_BETA_SUB_GAMMA_NZ = prove
 (`!(k:A ring) u.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ u IN ring_carrier k /\
        ~(rs_klein_v k u = ring_0 k) /\ ~(rs_klein_h k u = ring_0 k) /\
        ~(rs_klein_t k u = ring_0 k)
        ==> ~(ring_sub k (rs_beta k u) (ring_mul k u (rs_gamma k u)) =
              ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(SPEC `k:A ring` ICG_NUM_144_NZ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`] ICG_FORMS_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub k (ring_add k (ring_pow k u 10)
                 (ring_mul k (ring_of_num k 11) (ring_pow k u 5)))
     (ring_1 k) IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(u = ring_0 (k:A ring)) /\
    ~(ring_sub k (ring_add k (ring_pow k u 10)
                   (ring_mul k (ring_of_num k 11) (ring_pow k u 5)))
       (ring_1 k) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(rs_klein_v k u = ring_0 (k:A ring))` THEN
    REWRITE_TAC[rs_klein_v] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; DE_MORGAN_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`] RS_BETA_SUB_GAMMA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ICG_DIV_NZ THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC; RING_CARRIER_TAC;
    ASM_SIMP_TAC[RING_NEG_EQ_0; INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL];
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
                 RING_MUL; RING_POW; RING_OF_NUM; ARITH_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Two independent eigenvectors with the same eigenvalue dd: g = dd I.       *)
(* ------------------------------------------------------------------------- *)

let ICG_EIGEN_CORE = prove
 (`!(k:A ring) g00 g01 g10 g11 u b c dd.
        integral_domain k /\
        g00 IN ring_carrier k /\ g01 IN ring_carrier k /\
        g10 IN ring_carrier k /\ g11 IN ring_carrier k /\
        u IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        dd IN ring_carrier k /\
        ring_add k (ring_mul k g00 u) g01 = ring_mul k u dd /\
        ring_add k (ring_mul k g10 u) g11 = dd /\
        ring_mul k dd b = ring_add k (ring_mul k g00 b) (ring_mul k g01 c) /\
        ring_mul k dd c = ring_add k (ring_mul k g10 b) (ring_mul k g11 c) /\
        ~(ring_sub k b (ring_mul k u c) = ring_0 k)
        ==> g00 = dd /\ g01 = ring_0 k /\ g10 = ring_0 k /\ g11 = dd`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (ring_sub k b (ring_mul k u c)) (ring_sub k g00 dd) =
    ring_0 k /\
    ring_mul k (ring_sub k b (ring_mul k u c)) g10 = ring_0 (k:A ring)`
  MP_TAC THENL [CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_MUL;
               RING_SUB_EQ_0] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* ICG target: a symmetry fixing u with V(u) H(u) T(u) <> 0 is +-1.          *)
(* ------------------------------------------------------------------------- *)

let RS_ICO_FIXED_POINT = prove
 (`!(k:A ring) g00 g01 g10 g11 u.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ rs_ico_symmetry k (g00,g01,g10,g11) /\
        u IN ring_carrier k /\ ~(rs_klein_v k u = ring_0 k) /\
        ~(rs_klein_h k u = ring_0 k) /\ ~(rs_klein_t k u = ring_0 k) /\
        rs_moeb k (g00,g01,g10,g11) u = u
        ==> (g00,g01,g10,g11) = (ring_1 k,ring_0 k,ring_0 k,ring_1 k) \/
            (g00,g01,g10,g11) =
            (ring_neg k (ring_1 k),ring_0 k,ring_0 k,ring_neg k (ring_1 k))`,
  REPEAT GEN_TAC THEN INTRO_TAC "fld two three sym u vu hu tu fix" THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`] ICG_BETA_SUB_GAMMA_NZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g00:A`; `g01:A`; `g10:A`; `g11:A`; `u:A`]
    ICG_MOEB_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "sym" (MP_TAC o REWRITE_RULE[rs_ico_symmetry]) THEN
  INTRO_TAC "g0 g1 g2 g3 gd gv gh gt gc" THEN
  REMOVE_THEN "gc" (MP_TAC o SPEC `u:A`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k g00 u) g01 =
    ring_mul k u (ring_add k (ring_mul k g10 u) g11:A)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `rs_moeb k (g00,g01,g10,g11) u = (u:A)` THEN
    REWRITE_TAC[rs_moeb] THEN
    ASM_SIMP_TAC[FIELD_DIV_EQ_RMUL; RING_ADD; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k g10 u) g11 IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
  ABBREV_TAC `dd = ring_add k (ring_mul k g10 u) g11:A` THEN
  MP_TAC(ISPECL [`k:A ring`; `g00:A`; `g01:A`; `g10:A`; `g11:A`; `u:A`;
                 `rs_beta k u:A`; `rs_gamma k u:A`; `dd:A`]
    ICG_EIGEN_CORE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; ICG_FORMS_CARRIER]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `dd:A`] (INTEGRAL_DOMAIN_RULE
   `!r x:A. integral_domain r /\ x IN ring_carrier r /\
            ring_sub r (ring_mul r x x) (ring_mul r (ring_0 r) (ring_0 r)) =
            ring_1 r
            ==> x = ring_1 r \/ x = ring_neg r (ring_1 r)`)) THEN
  UNDISCH_TAC
   `ring_sub k (ring_mul k g00 g11) (ring_mul k g01 g10) =
    ring_1 (k:A ring)` THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PAIR_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The orbit of a Klein datum.                                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism maps H(x)^3 c + d V(x)^5 to the same expression       *)
(* in the images of x, c and d (as KLX_KLEIN_HOM).                           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* For c <> 0, H(x)^3 c + d V(x)^5 is the evaluation of a polynomial of      *)
(* degree 60 (as KLX_POLY_EXISTS).                                           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* KDO: a curve y^2 = x^3 + a x + b with 4 a^3 + 27 b^2 <> 0 has at most 60  *)
(* Klein data.                                                               *)
(* ------------------------------------------------------------------------- *)

let RS_KLEIN_DATUM_FINITE = prove
 (`!(k:A ring) a b.
        field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
           (ring_mul k (ring_of_num k 27) (ring_pow k b 2)) = ring_0 k)
        ==> FINITE {u | u IN ring_carrier k /\
            rs_klein_datum k a b u} /\
            CARD {u | u IN ring_carrier k /\ rs_klein_datum k a b u} <= 60`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
      (ring_mul k (ring_of_num k 27) (ring_pow k b 2)):A`;
    `ring_mul k (ring_of_num k 6912) (ring_pow k a 3):A`]
   KLX_POLY_EXISTS) THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM; RING_POW] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] POLY_ROOT_BOUND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN DISCH_TAC THEN
    UNDISCH_TAC `poly_deg k (p:(1->num)->A) = 60` THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_0; ARITH_EQ];
    ALL_TAC] THEN
  UNDISCH_TAC `poly_deg k (p:(1->num)->A) = 60` THEN
  DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[FINITE_SUBSET; CARD_SUBSET; LE_TRANS]
   `!s t:A->bool. FINITE t /\ CARD t <= 60 /\ s SUBSET t
                  ==> FINITE s /\ CARD s <= 60`) THEN
  EXISTS_TAC
   `{x | x IN ring_carrier k /\ poly_eval k p x = ring_0 (k:A ring)}` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; rs_klein_datum] THEN
  X_GEN_TAC `u:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Fifth roots of unity: z^d <> 1 for 0 < d < 5 when z^5 = 1 and z <> 1, so  *)
(* z^i = z^j forces i = j when |i - j| < 5; powers of z are fifth roots of   *)
(* unity; and rs_sqrt_five z <> 0 in characteristic 0.                       *)
(* ------------------------------------------------------------------------- *)

let KDO_ROOT5_POW = prove
 (`!(k:A ring) z d.
        z IN ring_carrier k /\ ring_pow k z 5 = ring_1 k /\
        ~(z = ring_1 k) /\ 0 < d /\ d < 5
        ==> ~(ring_pow k z d = ring_1 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(d:num) = 1 \/ d = 2 \/ d = 3 \/ d = 4` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  DISCH_TAC THEN UNDISCH_TAC `~(z = ring_1 (k:A ring))` THEN
  REWRITE_TAC[] THEN RING_TAC);;

let KDO_ROOT5_NZ = prove
 (`!(k:A ring) z.
        field k /\ ring_pow k z 5 = ring_1 k ==> ~(z = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `ring_pow k z 5 = ring_1 (k:A ring)` THEN
  ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
  ASM_MESON_TAC[FIELD_NONTRIVIAL]);;

let KDO_ZPOW_INJ = prove
 (`!(k:A ring) z i j.
        field k /\ z IN ring_carrier k /\ ring_pow k z 5 = ring_1 k /\
        ~(z = ring_1 k) /\ i < j + 5 /\ j < i + 5 /\
        ring_pow k z i = ring_pow k z j
        ==> i = j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m d. d < 5 /\ ring_pow (k:A ring) z (m + d) = ring_pow k z m
          ==> d = 0`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `(d:num) = 0` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `d:num`] KDO_ROOT5_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_pow k z m:A`; `ring_pow k z d:A`;
                   `ring_1 k:A`] INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_1; RING_MUL_RID;
                 GSYM RING_POW_ADD; INTEGRAL_DOMAIN_POW_EQ_0] THEN
    ASM_MESON_TAC[KDO_ROOT5_NZ];
    ALL_TAC] THEN
  DISJ_CASES_TAC(ARITH_RULE `(i:num) <= j \/ j <= i`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
    REWRITE_RULE[LE_EXISTS]) THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `d:num`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `d:num`])] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let KDO_ZPOW_FIVE = prove
 (`!(k:A ring) z j.
        z IN ring_carrier k /\ ring_pow k z 5 = ring_1 k
        ==> ring_pow k (ring_pow k z j) 5 = ring_1 k`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_POW_POW] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE]);;

let KDO_SQRT5_NZ = prove
 (`!(k:A ring) z.
        field k /\ ring_char k = 0 /\ z IN ring_carrier k /\
        ring_pow k z 5 = ring_1 k /\ ~(z = ring_1 k)
        ==> ~(rs_sqrt_five k z = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rs_sqrt_five k z IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[rs_sqrt_five] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `c = ring_add k (ring_add k (ring_add k (ring_add k (ring_1 k) z)
          (ring_pow k z 2)) (ring_pow k z 3)) (ring_pow k z 4):A` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `c = ring_0 (k:A ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_sub k z (ring_1 k):A`; `c:A`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB; RING_1;
                 RING_SUB_EQ_0] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN EXPAND_TAC "c" THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (rs_sqrt_five k z) 2 = ring_of_num k 5:A`
  MP_TAC THENL
   [UNDISCH_TAC `c = ring_0 (k:A ring)` THEN EXPAND_TAC "c" THEN
    REWRITE_TAC[rs_sqrt_five] THEN DISCH_TAC THEN RING_TAC;
    ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Matrix algebra for the orbit: S(y) h as a tuple, the Moebius map of       *)
(* adj(p) g at u when g u = p u, the matrices g with adj(p) g = e I, and the *)
(* coset invariants (h00 h10, h00 h11), unchanged by h -> +-S(y) h.          *)
(* ------------------------------------------------------------------------- *)

let KDO_MAT_MUL_S = prove
 (`!(k:A ring) y h00 h01 h10 h11.
        y IN ring_carrier k /\ h00 IN ring_carrier k /\
        h01 IN ring_carrier k /\ h10 IN ring_carrier k /\
        h11 IN ring_carrier k
        ==> rs_mat_mul k (rs_ico_s k y) (h00,h01,h10,h11) =
            (ring_mul k (ring_pow k y 3) h00,ring_mul k (ring_pow k y 3) h01,
             ring_mul k (ring_pow k y 2) h10,ring_mul k (ring_pow k y 2) h11)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_mat_mul; rs_ico_s; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let KDO_MOEB_ADJ_CORE = prove
 (`!(k:A ring) g00 g01 g10 g11 p00 p01 p10 p11 u e f.
        g00 IN ring_carrier k /\ g01 IN ring_carrier k /\
        g10 IN ring_carrier k /\ g11 IN ring_carrier k /\
        p00 IN ring_carrier k /\ p01 IN ring_carrier k /\
        p10 IN ring_carrier k /\ p11 IN ring_carrier k /\
        u IN ring_carrier k /\ e IN ring_carrier k /\ f IN ring_carrier k /\
        ring_sub k (ring_mul k p00 p11) (ring_mul k p01 p10) = ring_1 k /\
        ring_mul k (ring_add k (ring_mul k g10 u) g11) e = ring_1 k /\
        ring_mul k (ring_add k (ring_mul k p10 u) p11) f = ring_1 k /\
        ring_mul k (ring_add k (ring_mul k g00 u) g01) e =
        ring_mul k (ring_add k (ring_mul k p00 u) p01) f
        ==> ring_add k
             (ring_mul k (ring_add k (ring_mul k p11 g00)
                           (ring_mul k (ring_neg k p01) g10)) u)
             (ring_add k (ring_mul k p11 g01)
               (ring_mul k (ring_neg k p01) g11)) =
            ring_mul k (ring_mul k (ring_add k (ring_mul k g10 u) g11) f) u /\
            ring_add k
             (ring_mul k (ring_add k (ring_mul k (ring_neg k p10) g00)
                           (ring_mul k p00 g10)) u)
             (ring_add k (ring_mul k (ring_neg k p10) g01)
               (ring_mul k p00 g11)) =
            ring_mul k (ring_add k (ring_mul k g10 u) g11) f`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let KDO_MOEB_ADJ = prove
 (`!(k:A ring) g00 g01 g10 g11 p00 p01 p10 p11 u.
        field k /\ g00 IN ring_carrier k /\ g01 IN ring_carrier k /\
        g10 IN ring_carrier k /\ g11 IN ring_carrier k /\
        p00 IN ring_carrier k /\ p01 IN ring_carrier k /\
        p10 IN ring_carrier k /\ p11 IN ring_carrier k /\
        u IN ring_carrier k /\
        ring_sub k (ring_mul k p00 p11) (ring_mul k p01 p10) = ring_1 k /\
        ~(ring_add k (ring_mul k g10 u) g11 = ring_0 k) /\
        ~(ring_add k (ring_mul k p10 u) p11 = ring_0 k) /\
        rs_moeb k (g00,g01,g10,g11) u = rs_moeb k (p00,p01,p10,p11) u
        ==> rs_moeb k (rs_mat_mul k (p11,ring_neg k p01,ring_neg k p10,p00)
                        (g00,g01,g10,g11)) u = u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k g10 u) g11 IN ring_carrier k /\
    ring_add k (ring_mul k p10 u) p11 IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g00:A`; `g01:A`; `g10:A`; `g11:A`;
                 `p00:A`; `p01:A`; `p10:A`; `p11:A`; `u:A`;
                 `ring_inv k (ring_add k (ring_mul k g10 u) g11):A`;
                 `ring_inv k (ring_add k (ring_mul k p10 u) p11):A`]
    KDO_MOEB_ADJ_CORE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_ADD; RING_MUL; FIELD_MUL_RINV] THEN
    UNDISCH_TAC
     `rs_moeb k (g00,g01,g10,g11) u = rs_moeb k (p00,p01,p10,p11) (u:A)` THEN
    REWRITE_TAC[rs_moeb; ring_div];
    ALL_TAC] THEN
  REWRITE_TAC[rs_mat_mul; rs_moeb] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC PFORM_FIELD_MUL_DIV THEN
  ASM_SIMP_TAC[RING_INV; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; FIELD_INV_EQ_0]);;

let KDO_ADJ_SIGN = prove
 (`!(k:A ring) e g00 g01 g10 g11 p00 p01 p10 p11.
        g00 IN ring_carrier k /\ g01 IN ring_carrier k /\
        g10 IN ring_carrier k /\ g11 IN ring_carrier k /\
        p00 IN ring_carrier k /\ p01 IN ring_carrier k /\
        p10 IN ring_carrier k /\ p11 IN ring_carrier k /\
        e IN ring_carrier k /\
        ring_sub k (ring_mul k p00 p11) (ring_mul k p01 p10) = ring_1 k /\
        rs_mat_mul k (p11,ring_neg k p01,ring_neg k p10,p00)
         (g00,g01,g10,g11) = (e,ring_0 k,ring_0 k,e)
        ==> g00 = ring_mul k e p00 /\ g01 = ring_mul k e p01 /\
            g10 = ring_mul k e p10 /\ g11 = ring_mul k e p11`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rs_mat_mul; PAIR_EQ] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let KDO_SIGN_C1 = prove
 (`!(k:A ring) e y y' a b c d.
        e IN ring_carrier k /\ y IN ring_carrier k /\ y' IN ring_carrier k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ d IN ring_carrier k /\
        ring_mul k e e = ring_1 k /\ ring_pow k y 5 = ring_1 k /\
        ring_pow k y' 5 = ring_1 k
        ==> ring_mul k a b =
            ring_mul k (ring_mul k (ring_pow k y 3) a)
             (ring_mul k (ring_pow k y 2) b) /\
            ring_mul k (ring_mul k e (ring_mul k (ring_pow k y' 3) c))
             (ring_mul k e (ring_mul k (ring_pow k y' 2) d)) =
            ring_mul k c d`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let KDO_SIGN_C = prove
 (`!(k:A ring) e y y' h00 h10 h11 q00 q10 q11.
        e IN ring_carrier k /\ y IN ring_carrier k /\ y' IN ring_carrier k /\
        h00 IN ring_carrier k /\ h10 IN ring_carrier k /\
        h11 IN ring_carrier k /\ q00 IN ring_carrier k /\
        q10 IN ring_carrier k /\ q11 IN ring_carrier k /\
        ring_mul k e e = ring_1 k /\ ring_pow k y 5 = ring_1 k /\
        ring_pow k y' 5 = ring_1 k /\
        ring_mul k (ring_pow k y 3) h00 =
        ring_mul k e (ring_mul k (ring_pow k y' 3) q00) /\
        ring_mul k (ring_pow k y 2) h10 =
        ring_mul k e (ring_mul k (ring_pow k y' 2) q10) /\
        ring_mul k (ring_pow k y 2) h11 =
        ring_mul k e (ring_mul k (ring_pow k y' 2) q11)
        ==> ring_mul k h00 h10 = ring_mul k q00 q10 /\
            ring_mul k h00 h11 = ring_mul k q00 q11`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A`; `y:A`; `y':A`; `h00:A`; `h10:A`;
                 `q00:A`; `q10:A`] KDO_SIGN_C1) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A`; `y:A`; `y':A`; `h00:A`; `h11:A`;
                 `q00:A`; `q11:A`] KDO_SIGN_C1) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let KDO_SIGN_SAME = prove
 (`!(k:A ring) e y y' h00 h01 h10 h11.
        e IN ring_carrier k /\ y IN ring_carrier k /\ y' IN ring_carrier k /\
        h00 IN ring_carrier k /\ h01 IN ring_carrier k /\
        h10 IN ring_carrier k /\ h11 IN ring_carrier k /\
        ring_pow k y 5 = ring_1 k /\ ring_pow k y' 5 = ring_1 k /\
        ring_sub k (ring_mul k h00 h11) (ring_mul k h01 h10) = ring_1 k /\
        ring_mul k (ring_pow k y 3) h00 =
        ring_mul k e (ring_mul k (ring_pow k y' 3) h00) /\
        ring_mul k (ring_pow k y 3) h01 =
        ring_mul k e (ring_mul k (ring_pow k y' 3) h01) /\
        ring_mul k (ring_pow k y 2) h10 =
        ring_mul k e (ring_mul k (ring_pow k y' 2) h10) /\
        ring_mul k (ring_pow k y 2) h11 =
        ring_mul k e (ring_mul k (ring_pow k y' 2) h11)
        ==> y = y'`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The coset invariants (h00 h10, h00 h11) of the representatives            *)
(* U S(x), U S(x) T, I = S(1) and T, with w = 1/rs_sqrt_five z, al = z - z^4 *)
(* and be = z^2 - z^3, and the facts that separate them.                     *)
(* ------------------------------------------------------------------------- *)

(* Remove the equations among the assumptions in which v occurs free.       *)

let KDO_DROP_EQS_TAC v =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (fun th -> is_eq(concl th) && vfree_in v (concl th))));;

let KDO_C_U = prove
 (`!(k:A ring) z x.
        field k /\ z IN ring_carrier k /\ x IN ring_carrier k /\
        ring_pow k z 5 = ring_1 k /\ ring_pow k x 5 = ring_1 k /\
        ~(rs_sqrt_five k z = ring_0 k)
        ==> ring_mul k (FST(rs_mat_mul k (rs_ico_u k z) (rs_ico_s k x)))
             (FST(SND(SND(rs_mat_mul k (rs_ico_u k z) (rs_ico_s k x))))) =
            ring_mul k (ring_inv k (rs_sqrt_five k z)) x /\
            ring_mul k (FST(rs_mat_mul k (rs_ico_u k z) (rs_ico_s k x)))
             (SND(SND(SND(rs_mat_mul k (rs_ico_u k z) (rs_ico_s k x))))) =
            ring_neg k
             (ring_mul k (ring_pow k (ring_inv k (rs_sqrt_five k z)) 2)
               (ring_pow k (ring_sub k z (ring_pow k z 4)) 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rs_sqrt_five k z IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[rs_sqrt_five] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `rs_sqrt_five k z:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `rs_sqrt_five k z:A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[rs_mat_mul; rs_ico_u; rs_ico_s; FST; SND] THEN
  SPEC_TAC(`ring_inv k (rs_sqrt_five k z):A`,`w:A`) THEN
  X_GEN_TAC `w:A` THEN REPEAT DISCH_TAC THEN CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_mul k (ring_mul k (rs_sqrt_five k z) w) (ring_mul k w x):A` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[rs_sqrt_five] THEN KDO_DROP_EQS_TAC `w:A` THEN RING_TAC;
      ASM_SIMP_TAC[RING_MUL_LID; RING_MUL]];
    RING_TAC]);;

let KDO_C_V = prove
 (`!(k:A ring) z x.
        field k /\ z IN ring_carrier k /\ x IN ring_carrier k /\
        ring_pow k z 5 = ring_1 k /\ ring_pow k x 5 = ring_1 k /\
        ~(rs_sqrt_five k z = ring_0 k)
        ==> ring_mul k
             (FST(rs_mat_mul k (rs_mat_mul k (rs_ico_u k z) (rs_ico_s k x))
                   (rs_ico_t k)))
             (FST(SND(SND(rs_mat_mul k
               (rs_mat_mul k (rs_ico_u k z) (rs_ico_s k x)) (rs_ico_t k))))) =
            ring_neg k (ring_mul k (ring_inv k (rs_sqrt_five k z))
                         (ring_pow k x 4)) /\
            ring_mul k
             (FST(rs_mat_mul k (rs_mat_mul k (rs_ico_u k z) (rs_ico_s k x))
                   (rs_ico_t k)))
             (SND(SND(SND(rs_mat_mul k
               (rs_mat_mul k (rs_ico_u k z) (rs_ico_s k x)) (rs_ico_t k))))) =
            ring_neg k
             (ring_mul k (ring_pow k (ring_inv k (rs_sqrt_five k z)) 2)
               (ring_pow k (ring_sub k (ring_pow k z 2) (ring_pow k z 3)) 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rs_sqrt_five k z IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[rs_sqrt_five] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `rs_sqrt_five k z:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `rs_sqrt_five k z:A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[rs_mat_mul; rs_ico_u; rs_ico_s; rs_ico_t; FST; SND] THEN
  SPEC_TAC(`ring_inv k (rs_sqrt_five k z):A`,`w:A`) THEN
  X_GEN_TAC `w:A` THEN REPEAT DISCH_TAC THEN CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_neg k (ring_mul k (ring_mul k (rs_sqrt_five k z) w)
                   (ring_mul k w (ring_pow k x 4))):A` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[rs_sqrt_five] THEN KDO_DROP_EQS_TAC `w:A` THEN RING_TAC;
      ASM_SIMP_TAC[RING_MUL_LID; RING_MUL; RING_POW]];
    RING_TAC]);;

let KDO_C_I = prove
 (`!(k:A ring).
        ring_mul k (FST(rs_ico_s k (ring_1 k)))
         (FST(SND(SND(rs_ico_s k (ring_1 k))))) = ring_0 k /\
        ring_mul k (FST(rs_ico_s k (ring_1 k)))
         (SND(SND(SND(rs_ico_s k (ring_1 k))))) = ring_1 k`,
  GEN_TAC THEN REWRITE_TAC[rs_ico_s; FST; SND] THEN CONJ_TAC THEN
  RING_TAC);;

let KDO_C_T = prove
 (`!(k:A ring).
        ring_mul k (FST(rs_ico_t k)) (FST(SND(SND(rs_ico_t k)))) =
        ring_0 k /\
        ring_mul k (FST(rs_ico_t k)) (SND(SND(SND(rs_ico_t k)))) =
        ring_0 k`,
  GEN_TAC THEN REWRITE_TAC[rs_ico_t; FST; SND] THEN CONJ_TAC THEN
  RING_TAC);;

let KDO_C_CORE = prove
 (`!(k:A ring) s w al be x x'.
        field k /\ s IN ring_carrier k /\ w IN ring_carrier k /\
        al IN ring_carrier k /\ be IN ring_carrier k /\
        x IN ring_carrier k /\ x' IN ring_carrier k /\
        ring_mul k s w = ring_1 k /\
        ring_sub k (ring_pow k al 2) (ring_pow k be 2) = ring_neg k s /\
        ring_pow k x 5 = ring_1 k /\ ring_pow k x' 5 = ring_1 k
        ==> (ring_mul k w x = ring_mul k w x' <=> x = x') /\
            (ring_neg k (ring_mul k w (ring_pow k x 4)) =
             ring_neg k (ring_mul k w (ring_pow k x' 4)) <=> x = x') /\
            ~(ring_neg k (ring_mul k (ring_pow k w 2) (ring_pow k al 2)) =
              ring_neg k (ring_mul k (ring_pow k w 2) (ring_pow k be 2))) /\
            ~(ring_neg k (ring_mul k (ring_pow k w 2) (ring_pow k be 2)) =
              ring_neg k (ring_mul k (ring_pow k w 2) (ring_pow k al 2))) /\
            ~(ring_mul k w x = ring_0 k) /\
            ~(ring_0 k = ring_mul k w x) /\
            ~(ring_neg k (ring_mul k w (ring_pow k x 4)) = ring_0 k) /\
            ~(ring_0 k = ring_neg k (ring_mul k w (ring_pow k x 4)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_1 k = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [EQ_TAC THENL [DISCH_TAC THEN RING_TAC; SIMP_TAC[]];
    EQ_TAC THENL [DISCH_TAC THEN RING_TAC; SIMP_TAC[]];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  DISCH_TAC THEN UNDISCH_TAC `~(ring_1 k = ring_0 (k:A ring))` THEN
  REWRITE_TAC[] THEN RING_TAC);;

let KDO_AL_BE = prove
 (`!(k:A ring) z.
        z IN ring_carrier k /\ ring_pow k z 5 = ring_1 k
        ==> ring_sub k (ring_pow k (ring_sub k z (ring_pow k z 4)) 2)
             (ring_pow k (ring_sub k (ring_pow k z 2) (ring_pow k z 3)) 2) =
            ring_neg k (rs_sqrt_five k z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_sqrt_five] THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Symmetries as single tuples, and the discriminant of a curve with a Klein *)
(* datum.                                                                    *)
(* ------------------------------------------------------------------------- *)

let KDO_SIGNS = prove
 (`!(k:A ring).
        ring_1 k IN ring_carrier k /\
        ring_mul k (ring_1 k) (ring_1 k) = ring_1 k /\
        ring_neg k (ring_1 k) IN ring_carrier k /\
        ring_mul k (ring_neg k (ring_1 k)) (ring_neg k (ring_1 k)) = ring_1 k`,
  GEN_TAC THEN REWRITE_TAC[RING_1] THEN
  REPEAT CONJ_TAC THENL [RING_TAC; SIMP_TAC[RING_NEG; RING_1]; RING_TAC]);;

let KDO_SYM_FACTS = prove
 (`!(k:A ring) g00 g01 g10 g11.
        rs_ico_symmetry k (g00,g01,g10,g11)
        ==> g00 IN ring_carrier k /\ g01 IN ring_carrier k /\
            g10 IN ring_carrier k /\ g11 IN ring_carrier k /\
            ring_sub k (ring_mul k g00 g11) (ring_mul k g01 g10) = ring_1 k`,
  SIMP_TAC[rs_ico_symmetry]);;

let KDO_SYM_MUL_T = prove
 (`!(k:A ring) g h.
        field k /\ rs_ico_symmetry k g /\ rs_ico_symmetry k h
        ==> rs_ico_symmetry k (rs_mat_mul k g h)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `k:A ring` RS_ICO_SYMMETRY_MUL) THEN
  ASM_REWRITE_TAC[]);;

let KDO_MOEB_DATUM_T = prove
 (`!(k:A ring) g a b u.
        field k /\ rs_ico_symmetry k g /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ u IN ring_carrier k /\
        rs_klein_datum k a b u
        ==> rs_klein_datum k a b (rs_moeb k g u)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `k:A ring` RS_ICO_MOEB_DATUM) THEN
  ASM_REWRITE_TAC[]);;

let KDO_MOEB_CARRIER_T = prove
 (`!(k:A ring) g u.
        rs_ico_symmetry k g /\ u IN ring_carrier k
        ==> rs_moeb k g u IN ring_carrier k`,
  REWRITE_TAC[FORALL_PAIR_THM; rs_ico_symmetry; rs_moeb] THEN
  REPEAT STRIP_TAC THEN RING_CARRIER_TAC);;

let KDO_FIXED_T = prove
 (`!(k:A ring) g u.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ rs_ico_symmetry k g /\
        u IN ring_carrier k /\ ~(rs_klein_v k u = ring_0 k) /\
        ~(rs_klein_h k u = ring_0 k) /\ ~(rs_klein_t k u = ring_0 k) /\
        rs_moeb k g u = u
        ==> g = (ring_1 k,ring_0 k,ring_0 k,ring_1 k) \/
            g = (ring_neg k (ring_1 k),ring_0 k,ring_0 k,
                 ring_neg k (ring_1 k))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `g00:A`; `g01:A`; `g10:A`; `g11:A`; `u:A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g00:A`; `g01:A`; `g10:A`; `g11:A`; `u:A`]
    RS_ICO_FIXED_POINT) THEN
  ASM_REWRITE_TAC[]);;

let KDO_DISC_NZ = prove
 (`!(k:A ring) a b u0.
        field k /\ ring_char k = 0 /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ u0 IN ring_carrier k /\ ~(a = ring_0 k) /\
        rs_klein_datum k a b u0
        ==> ~(ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
               (ring_mul k (ring_of_num k 27) (ring_pow k b 2)) = ring_0 k)`,
  REWRITE_TAC[rs_klein_datum] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rs_klein_h k u0 IN ring_carrier k /\
    rs_klein_v k u0 IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rs_klein_h; rs_klein_v] THEN CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_mul k (ring_of_num k 6912) (ring_pow k a 3))
     (ring_pow k (rs_klein_v k u0) 5) = ring_0 (k:A ring)`
  MP_TAC THENL [RING_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_MUL; RING_POW; RING_OF_NUM; INTEGRAL_DOMAIN_POW_EQ_0;
               RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Two symmetries with the same image of a datum (a, b <> 0) agree up to     *)
(* sign: adj(p) g fixes u0, so it is +-1 (RS_ICO_FIXED_POINT).               *)
(* ------------------------------------------------------------------------- *)

let KDO_SAME_IMAGE = prove
 (`!(k:A ring) a b u0 g00 g01 g10 g11 p00 p01 p10 p11.
        field k /\ ring_char k = 0 /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ u0 IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(b = ring_0 k) /\ rs_klein_datum k a b u0 /\
        rs_ico_symmetry k (g00,g01,g10,g11) /\
        rs_ico_symmetry k (p00,p01,p10,p11) /\
        rs_moeb k (g00,g01,g10,g11) u0 = rs_moeb k (p00,p01,p10,p11) u0
        ==> ?e. e IN ring_carrier k /\ ring_mul k e e = ring_1 k /\
                g00 = ring_mul k e p00 /\ g01 = ring_mul k e p01 /\
                g10 = ring_mul k e p10 /\ g11 = ring_mul k e p11`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_of_num k 2 = ring_0 (k:A ring)) /\
    ~(ring_of_num k 3 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(rs_klein_v k u0 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rs_klein_datum]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`] RS_KLEIN_DATUM_H_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`] RS_KLEIN_DATUM_T_NZ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g00:A`; `g01:A`; `g10:A`; `g11:A`; `u0:A`]
    RS_ICO_MOEB_DEN_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `p00:A`; `p01:A`; `p10:A`; `p11:A`; `u0:A`]
    RS_ICO_MOEB_DEN_NZ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g00:A`; `g01:A`; `g10:A`; `g11:A`]
    KDO_SYM_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `p00:A`; `p01:A`; `p10:A`; `p11:A`]
    KDO_SYM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p00:A`; `p01:A`; `p10:A`; `p11:A`]
    RS_ICO_SYMMETRY_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p11:A`; `ring_neg k p01:A`; `ring_neg k p10:A`;
                 `p00:A`; `g00:A`; `g01:A`; `g10:A`; `g11:A`]
    RS_ICO_SYMMETRY_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g00:A`; `g01:A`; `g10:A`; `g11:A`;
                 `p00:A`; `p01:A`; `p10:A`; `p11:A`; `u0:A`] KDO_MOEB_ADJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `rs_mat_mul k (p11,ring_neg k p01,ring_neg k p10,p00)
      (g00,g01,g10,g11):A#A#A#A`; `u0:A`] KDO_FIXED_T) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN DISJ_CASES_TAC THENL
   [EXISTS_TAC `ring_1 k:A`; EXISTS_TAC `ring_neg k (ring_1 k):A`] THEN
  REWRITE_TAC[KDO_SIGNS] THEN MATCH_MP_TAC KDO_ADJ_SIGN THEN
  ASM_REWRITE_TAC[KDO_SIGNS]);;

(* ------------------------------------------------------------------------- *)
(* If S(y) h and S(y') q have the same image of a datum, then h and q have   *)
(* the same coset invariants, and y = y' when h = q.                         *)
(* ------------------------------------------------------------------------- *)

let KDO_KEY = prove
 (`!(k:A ring) a b u0 y y' h00 h01 h10 h11 q00 q01 q10 q11.
        field k /\ ring_char k = 0 /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ u0 IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(b = ring_0 k) /\ rs_klein_datum k a b u0 /\
        y IN ring_carrier k /\ y' IN ring_carrier k /\
        ring_pow k y 5 = ring_1 k /\ ring_pow k y' 5 = ring_1 k /\
        rs_ico_symmetry k (h00,h01,h10,h11) /\
        rs_ico_symmetry k (q00,q01,q10,q11) /\
        rs_moeb k (rs_mat_mul k (rs_ico_s k y) (h00,h01,h10,h11)) u0 =
        rs_moeb k (rs_mat_mul k (rs_ico_s k y') (q00,q01,q10,q11)) u0
        ==> ring_mul k h00 h10 = ring_mul k q00 q10 /\
            ring_mul k h00 h11 = ring_mul k q00 q11 /\
            ((h00,h01,h10,h11) = (q00,q01,q10,q11) ==> y = y')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h00:A`; `h01:A`; `h10:A`; `h11:A`]
    KDO_SYM_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `q00:A`; `q01:A`; `q10:A`; `q11:A`]
    KDO_SYM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `rs_ico_symmetry k (rs_mat_mul k (rs_ico_s k y) (h00,h01,h10,h11)) /\
    rs_ico_symmetry k (rs_mat_mul k (rs_ico_s k y') (q00,q01,q10,q11):A#A#A#A)`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC KDO_SYM_MUL_T THEN
    ASM_SIMP_TAC[RS_ICO_SYMMETRY_S];
    ALL_TAC] THEN
  UNDISCH_TAC
   `rs_moeb k (rs_mat_mul k (rs_ico_s k y) (h00,h01,h10,h11)) u0 =
    rs_moeb k (rs_mat_mul k (rs_ico_s k y') (q00,q01,q10,q11)) (u0:A)` THEN
  ASM_SIMP_TAC[KDO_MAT_MUL_S] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `a:A`; `b:A`; `u0:A`;
    `ring_mul k (ring_pow k y 3) h00:A`; `ring_mul k (ring_pow k y 3) h01:A`;
    `ring_mul k (ring_pow k y 2) h10:A`; `ring_mul k (ring_pow k y 2) h11:A`;
    `ring_mul k (ring_pow k y' 3) q00:A`;
    `ring_mul k (ring_pow k y' 3) q01:A`;
    `ring_mul k (ring_pow k y' 2) q10:A`;
    `ring_mul k (ring_pow k y' 2) q11:A`] KDO_SAME_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A`; `y:A`; `y':A`; `h00:A`; `h10:A`;
                 `h11:A`; `q00:A`; `q10:A`; `q11:A`] KDO_SIGN_C) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A`; `y:A`; `y':A`; `h00:A`; `h01:A`;
                 `h10:A`; `h11:A`] KDO_SIGN_SAME) THEN
  ASM_REWRITE_TAC[]);;

let KDO_KEY_T = prove
 (`!(k:A ring) a b u0 y y' h q.
        field k /\ ring_char k = 0 /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ u0 IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(b = ring_0 k) /\ rs_klein_datum k a b u0 /\
        y IN ring_carrier k /\ y' IN ring_carrier k /\
        ring_pow k y 5 = ring_1 k /\ ring_pow k y' 5 = ring_1 k /\
        rs_ico_symmetry k h /\ rs_ico_symmetry k q /\
        rs_moeb k (rs_mat_mul k (rs_ico_s k y) h) u0 =
        rs_moeb k (rs_mat_mul k (rs_ico_s k y') q) u0
        ==> ring_mul k (FST h) (FST(SND(SND h))) =
            ring_mul k (FST q) (FST(SND(SND q))) /\
            ring_mul k (FST h) (SND(SND(SND h))) =
            ring_mul k (FST q) (SND(SND(SND q))) /\
            (h = q ==> y = y')`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `a:A`; `b:A`; `u0:A`; `y:A`; `y':A`;
    `h00:A`; `h01:A`; `h10:A`; `h11:A`;
    `q00:A`; `q01:A`; `q10:A`; `q11:A`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`; `y:A`; `y':A`;
                 `h00:A`; `h01:A`; `h10:A`; `h11:A`;
                 `q00:A`; `q01:A`; `q10:A`; `q11:A`] KDO_KEY) THEN
  ASM_REWRITE_TAC[]);;

(* Linear arithmetic over num using only the num comparisons among the      *)
(* assumptions (ASM_ARITH_TAC is slow with many ring equations around).      *)

let KDO_ARITH_TAC =
  let is_num_atom t =
    let t = if is_neg t then dest_neg t else t in
    (is_binary "<" t || is_binary "<=" t || is_eq t) &&
    type_of(lhand t) = `:num` in
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_num_atom o concl))) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* Twelve representatives R j (j < 12) of the cosets <S> h: U S(z^j) for     *)
(* j < 5, U S(z^j) T for 5 <= j < 10, I = S(1) and T, with pairwise distinct *)
(* coset invariants.                                                         *)
(* ------------------------------------------------------------------------- *)

let KDO_REPS = prove
 (`!(k:A ring) z.
        field k /\ ring_char k = 0 /\ z IN ring_carrier k /\
        ring_pow k z 5 = ring_1 k /\ ~(z = ring_1 k)
        ==> ?R. (!j. j < 12 ==> rs_ico_symmetry k (R j)) /\
                (!j j'. j < 12 /\ j' < 12 /\
                        ring_mul k (FST(R j)) (FST(SND(SND(R j)))) =
                        ring_mul k (FST(R j')) (FST(SND(SND(R j')))) /\
                        ring_mul k (FST(R j)) (SND(SND(SND(R j)))) =
                        ring_mul k (FST(R j')) (SND(SND(SND(R j'))))
                        ==> j = j')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. ring_pow k z n IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_pow k (ring_pow k z n) 5 = ring_1 (k:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[KDO_ZPOW_FIVE]; ALL_TAC] THEN
  EXISTS_TAC
   `\j. if j < 5
        then rs_mat_mul k (rs_ico_u k z) (rs_ico_s k (ring_pow k z j))
        else if j < 10
        then rs_mat_mul k
              (rs_mat_mul k (rs_ico_u k z) (rs_ico_s k (ring_pow k z j)))
              (rs_ico_t k)
        else if j < 11 then rs_ico_s k (ring_1 k)
        else rs_ico_t (k:A ring)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[KDO_SYM_MUL_T; RS_ICO_SYMMETRY_U; RS_ICO_SYMMETRY_S;
                 RS_ICO_SYMMETRY_T; RING_1; RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(rs_sqrt_five k z = ring_0 (k:A ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC KDO_SQRT5_NZ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `rs_sqrt_five k z IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[rs_sqrt_five] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `rs_sqrt_five k z:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `rs_sqrt_five k z:A`] RING_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`] KDO_AL_BE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub k z (ring_pow k z 4) IN ring_carrier k /\
    ring_sub k (ring_pow k z 2) (ring_pow k z 3) IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `j':num`] THEN
  REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `ring_pow k z j:A`] KDO_C_U) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `ring_pow k z j':A`] KDO_C_U) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `ring_pow k z j:A`] KDO_C_V) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `ring_pow k z j':A`] KDO_C_V) THEN
  MP_TAC(ISPECL [`k:A ring`; `rs_sqrt_five k z:A`;
                 `ring_inv k (rs_sqrt_five k z):A`;
                 `ring_sub k z (ring_pow k z 4):A`;
                 `ring_sub k (ring_pow k z 2) (ring_pow k z 3):A`;
                 `ring_pow k z j:A`; `ring_pow k z j':A`] KDO_C_CORE) THEN
  MP_TAC(ISPECL [`k:A ring`; `rs_sqrt_five k z:A`;
                 `ring_inv k (rs_sqrt_five k z):A`;
                 `ring_sub k z (ring_pow k z 4):A`;
                 `ring_sub k (ring_pow k z 2) (ring_pow k z 3):A`;
                 `ring_pow k z j':A`; `ring_pow k z j:A`] KDO_C_CORE) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (K (DISCH_THEN STRIP_ASSUME_TAC)) (1--6) THEN
  SUBGOAL_THEN `~(ring_1 k = ring_0 (k:A ring)) /\
                ~(ring_0 k = ring_1 (k:A ring))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  MP_TAC(ARITH_RULE
   `(j:num) < 5 \/ (~(j < 5) /\ j < 10) \/
    (~(j < 5) /\ ~(j < 10) /\ j < 11) \/
    (~(j < 5) /\ ~(j < 10) /\ ~(j < 11))`) THEN
  MP_TAC(ARITH_RULE
   `(j':num) < 5 \/ (~(j' < 5) /\ j' < 10) \/
    (~(j' < 5) /\ ~(j' < 10) /\ j' < 11) \/
    (~(j' < 5) /\ ~(j' < 10) /\ ~(j' < 11))`) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[KDO_C_I; KDO_C_T] THEN
  TRY(DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `j:num`; `j':num`] KDO_ZPOW_INJ) THEN
      ASM_REWRITE_TAC[]) THEN
  KDO_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The 60 images S(z^i) R(j) u0 (i < 5, j < 12) are pairwise distinct.       *)
(* ------------------------------------------------------------------------- *)

let KDO_ORB_INJ = prove
 (`!(k:A ring) z a b u0 (R:num->A#A#A#A) i j i' j'.
        field k /\ ring_char k = 0 /\ z IN ring_carrier k /\
        ring_pow k z 5 = ring_1 k /\ ~(z = ring_1 k) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ u0 IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(b = ring_0 k) /\ rs_klein_datum k a b u0 /\
        (!j. j < 12 ==> rs_ico_symmetry k (R j)) /\
        (!j j'. j < 12 /\ j' < 12 /\
                ring_mul k (FST(R j)) (FST(SND(SND(R j)))) =
                ring_mul k (FST(R j')) (FST(SND(SND(R j')))) /\
                ring_mul k (FST(R j)) (SND(SND(SND(R j)))) =
                ring_mul k (FST(R j')) (SND(SND(SND(R j'))))
                ==> j = j') /\
        i < 5 /\ j < 12 /\ i' < 5 /\ j' < 12 /\
        rs_moeb k (rs_mat_mul k (rs_ico_s k (ring_pow k z i)) (R j)) u0 =
        rs_moeb k (rs_mat_mul k (rs_ico_s k (ring_pow k z i')) (R j')) u0
        ==> i = i' /\ j = j'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. ring_pow k z n IN ring_carrier (k:A ring) /\
        ring_pow k (ring_pow k z n) 5 = ring_1 k`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC KDO_ZPOW_FIVE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rs_ico_symmetry k ((R:num->A#A#A#A) j) /\
    rs_ico_symmetry k ((R:num->A#A#A#A) j')`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`; `ring_pow k z i:A`;
                 `ring_pow k z i':A`; `(R:num->A#A#A#A) j`;
                 `(R:num->A#A#A#A) j'`] KDO_KEY_T) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `j:num = j'` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `z:A`] KDO_ZPOW_INJ) THEN
  ASM_REWRITE_TAC[] THEN KDO_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* KDO: for a, b <> 0 any two Klein data are related by an icosahedral       *)
(* symmetry (the 60 symmetries S^i h, h among I, T, U S^j, U S^j T, give 60  *)
(* distinct data).                                                           *)
(* ------------------------------------------------------------------------- *)

let RS_KLEIN_DATUM_ORBIT = prove
 (`!(k:A ring) z a b u0 u1.
        field k /\ ring_char k = 0 /\ z IN ring_carrier k /\
        ring_pow k z 5 = ring_1 k /\ ~(z = ring_1 k) /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ u0 IN ring_carrier k /\ u1 IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(b = ring_0 k) /\ rs_klein_datum k a b u0 /\
        rs_klein_datum k a b u1
        ==> ?g00 g01 g10 g11. rs_ico_symmetry k (g00,g01,g10,g11) /\
            u1 = rs_moeb k (g00,g01,g10,g11) u0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`] KDO_DISC_NZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`] RS_KLEIN_DATUM_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. ring_pow k z n IN ring_carrier (k:A ring) /\
        ring_pow k (ring_pow k z n) 5 = ring_1 k`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC KDO_ZPOW_FIVE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`] KDO_REPS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:num->A#A#A#A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!i j. i < 5 /\ j < 12
          ==> rs_ico_symmetry k
               (rs_mat_mul k (rs_ico_s k (ring_pow k z i))
                 ((R:num->A#A#A#A) j))`
  (LABEL_TAC "sym") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC KDO_SYM_MUL_T THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPEC `k:A ring` RS_ICO_SYMMETRY_S) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `orb = \p:num#num.
            rs_moeb k (rs_mat_mul k (rs_ico_s k (ring_pow k z (FST p)))
                        ((R:num->A#A#A#A) (SND p))) (u0:A)` THEN
  SUBGOAL_THEN
   `IMAGE (orb:num#num->A) ({i:num | i < 5} CROSS {j:num | j < 12}) SUBSET
    {u | u IN ring_carrier k /\ rs_klein_datum k a b u}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
                IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    EXPAND_TAC "orb" THEN REWRITE_TAC[FST; SND] THEN
    USE_THEN "sym" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN CONJ_TAC THENL
     [MATCH_MP_TAC KDO_MOEB_CARRIER_T THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC KDO_MOEB_DATUM_T THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD (IMAGE (orb:num#num->A) ({i:num | i < 5} CROSS {j:num | j < 12})) =
    60`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`orb:num#num->A`;
                   `{i:num | i < 5} CROSS {j:num | j < 12}`]
      CARD_IMAGE_INJ) THEN
    SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT] THEN ANTS_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `i':num`; `j':num`] THEN
      EXPAND_TAC "orb" THEN REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `z:A`; `a:A`; `b:A`; `u0:A`;
                           `R:num->A#A#A#A`] KDO_ORB_INJ) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[CARD_CROSS; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
      CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (orb:num#num->A) ({i:num | i < 5} CROSS {j:num | j < 12}) =
    {u | u IN ring_carrier k /\ rs_klein_datum k a b u}`
  MP_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`IMAGE (orb:num#num->A) ({i:num | i < 5} CROSS {j:num | j < 12})`;
      `{u | u IN ring_carrier k /\ rs_klein_datum k a b (u:A)}`]
     CARD_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN KDO_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `u1:A` o GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
  EXPAND_TAC "orb" THEN REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`FST(rs_mat_mul k (rs_ico_s k (ring_pow k z i))
          ((R:num->A#A#A#A) j))`;
    `FST(SND(rs_mat_mul k (rs_ico_s k (ring_pow k z i))
              ((R:num->A#A#A#A) j)))`;
    `FST(SND(SND(rs_mat_mul k (rs_ico_s k (ring_pow k z i))
                  ((R:num->A#A#A#A) j))))`;
    `SND(SND(SND(rs_mat_mul k (rs_ico_s k (ring_pow k z i))
                  ((R:num->A#A#A#A) j))))`] THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "sym" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The family: invariance, polynomial form, descent, discriminant.           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Homogeneity of the binary Klein forms, the homogeneous Klein identity,    *)
(* and carrier facts.                                                        *)
(* ------------------------------------------------------------------------- *)

let FPD_KLEIN_HOM_IDENTITY = prove
 (`!(k:A ring) n d.
        n IN ring_carrier k /\ d IN ring_carrier k
        ==> ring_sub k (ring_pow k (rs_klein_thom k n d) 2)
             (ring_pow k (rs_klein_hhom k n d) 3) =
            ring_mul k (ring_of_num k 1728)
             (ring_pow k (rs_klein_vhom k n d) 5)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rs_klein_thom; rs_klein_hhom; rs_klein_vhom] THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Invariance of the family under icosahedral symmetries of u0: with e = g10 *)
(* u0 + g11, e (rs_num, rs_den)(g u0) = g (rs_num, rs_den)(u0), so the forms *)
(* and H, T all scale by e^20, e^30 and the quotients agree.                 *)
(* ------------------------------------------------------------------------- *)

let FPD_DIV_CANCEL = prove
 (`!(f:A ring) a x y e.
        field f /\ a IN ring_carrier f /\ x IN ring_carrier f /\
        y IN ring_carrier f /\ e IN ring_carrier f /\ ~(e = ring_0 f)
        ==> ring_div f (ring_mul f a (ring_mul f e x)) (ring_mul f e y) =
            ring_div f (ring_mul f a x) y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[RING_INV_MUL] THEN
  MP_TAC(ISPECL [`f:A ring`; `e:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_inv f e IN ring_carrier f /\
                ring_inv f y IN ring_carrier (f:A ring)`
  MP_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv f (e:A)`,`ie:A`) THEN
  SPEC_TAC(`ring_inv f (y:A)`,`iy:A`) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let FPD_NUM_DEN_COV = prove
 (`!(k:A ring) g00 g01 g10 g11 u0 u1 be0 ga0 be1 ga1 e l t.
        g00 IN ring_carrier k /\ g01 IN ring_carrier k /\
        g10 IN ring_carrier k /\ g11 IN ring_carrier k /\
        u0 IN ring_carrier k /\ u1 IN ring_carrier k /\
        be0 IN ring_carrier k /\ ga0 IN ring_carrier k /\
        be1 IN ring_carrier k /\ ga1 IN ring_carrier k /\
        e IN ring_carrier k /\ l IN ring_carrier k /\ t IN ring_carrier k /\
        ring_add k (ring_mul k g10 u0) g11 = e /\
        ring_mul k e u1 = ring_add k (ring_mul k g00 u0) g01 /\
        ring_mul k e be1 =
        ring_add k (ring_mul k g00 be0) (ring_mul k g01 ga0) /\
        ring_mul k e ga1 =
        ring_add k (ring_mul k g10 be0) (ring_mul k g11 ga0)
        ==> ring_mul k e
             (ring_add k (ring_mul k (ring_add k be1 (ring_mul k l u1)) t)
               u1) =
            ring_add k
             (ring_mul k g00
               (ring_add k
                 (ring_mul k (ring_add k be0 (ring_mul k l u0)) t) u0))
             (ring_mul k g01
               (ring_add k (ring_mul k (ring_add k ga0 l) t) (ring_1 k))) /\
            ring_mul k e
             (ring_add k (ring_mul k (ring_add k ga1 l) t) (ring_1 k)) =
            ring_add k
             (ring_mul k g10
               (ring_add k
                 (ring_mul k (ring_add k be0 (ring_mul k l u0)) t) u0))
             (ring_mul k g11
               (ring_add k (ring_mul k (ring_add k ga0 l) t) (ring_1 k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN RING_TAC);;

let FPD_FORM_INVARIANT_DIV = prove
 (`!(k:A ring) (fq:A->A->A) m g00 g01 g10 g11 a n0 d0 n1 d1 h0 h1 e.
        field k /\
        (!c n d. c IN ring_carrier k /\ n IN ring_carrier k /\
                 d IN ring_carrier k
                 ==> fq (ring_mul k c n) (ring_mul k c d) =
                     ring_mul k (ring_pow k c m) (fq n d)) /\
        (!n d. n IN ring_carrier k /\ d IN ring_carrier k
               ==> fq n d IN ring_carrier k) /\
        a IN ring_carrier k /\ n1 IN ring_carrier k /\
        d1 IN ring_carrier k /\ h1 IN ring_carrier k /\
        e IN ring_carrier k /\ ~(e = ring_0 k) /\
        ring_mul k e n1 = ring_add k (ring_mul k g00 n0) (ring_mul k g01 d0) /\
        ring_mul k e d1 = ring_add k (ring_mul k g10 n0) (ring_mul k g11 d0) /\
        ring_mul k (ring_pow k e m) h1 = h0 /\
        fq (ring_add k (ring_mul k g00 n0) (ring_mul k g01 d0))
          (ring_add k (ring_mul k g10 n0) (ring_mul k g11 d0)) = fq n0 d0
        ==> ring_div k (ring_mul k a (fq n1 d1)) h1 =
            ring_div k (ring_mul k a (fq n0 d0)) h0`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 11 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl))) THEN
  SUBGOAL_THEN
   `(fq:A->A->A) (ring_mul k e n1) (ring_mul k e d1) =
    ring_mul k (ring_pow k e m) (fq n1 d1)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_eq o snd o dest_imp o snd o
      strip_forall o concl)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FPD_DIV_CANCEL THEN
  ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN]);;

let RS_FAMILY_ICO_INVARIANT = prove
 (`!(k:A ring) g00 g01 g10 g11 a b u0 l t.
        field k /\ rs_ico_symmetry k (g00,g01,g10,g11) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ u0 IN ring_carrier k /\
        l IN ring_carrier k /\ t IN ring_carrier k /\
        ~(rs_klein_v k u0 = ring_0 k)
        ==> rs_family_a k a (rs_moeb k (g00,g01,g10,g11) u0) l t =
            rs_family_a k a u0 l t /\
            rs_family_b k b (rs_moeb k (g00,g01,g10,g11) u0) l t =
            rs_family_b k b u0 l t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g00:A`; `g01:A`; `g10:A`; `g11:A`; `u0:A`]
    RS_ICO_MOEB_DEN_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `g00:A`; `g01:A`; `g10:A`; `g11:A`; `u0:A`]
    RS_ICO_MOEB_FORMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rs_ico_symmetry]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "hh") (CONJUNCTS_THEN2 (LABEL_TAC "th")
    (MP_TAC o SPEC `u0:A`))))))))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rs_moeb k (g00,g01,g10,g11) u0 IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL [REWRITE_TAC[rs_moeb] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_add k (ring_mul k g10 u0) g11)
     (rs_moeb k (g00,g01,g10,g11) u0) =
    ring_add k (ring_mul k g00 u0) (g01:A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[rs_moeb] THEN MATCH_MP_TAC FIELD_DIV_LMUL THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g00:A`; `g01:A`; `g10:A`; `g11:A`; `u0:A`;
    `rs_moeb k (g00,g01,g10,g11) (u0:A)`; `rs_beta k (u0:A)`;
    `rs_gamma k (u0:A)`; `rs_beta k (rs_moeb k (g00,g01,g10,g11) (u0:A))`;
    `rs_gamma k (rs_moeb k (g00,g01,g10,g11) (u0:A))`;
    `ring_add k (ring_mul k g10 u0) (g11:A)`; `l:A`; `t:A`]
    FPD_NUM_DEN_COV) THEN
  ASM_SIMP_TAC[ICG_FORMS_CARRIER; RING_ADD; RING_MUL] THEN
  REWRITE_TAC[GSYM rs_num; GSYM rs_den] THEN STRIP_TAC THEN
  REWRITE_TAC[rs_family_a; rs_family_b] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `rs_klein_hhom (k:A ring)`; `20`;
      `g00:A`; `g01:A`; `g10:A`; `g11:A`; `a:A`;
      `rs_num k u0 l (t:A)`; `rs_den k u0 l (t:A)`;
      `rs_num k (rs_moeb k (g00,g01,g10,g11) u0) l (t:A)`;
      `rs_den k (rs_moeb k (g00,g01,g10,g11) u0) l (t:A)`;
      `rs_klein_h k (u0:A)`;
      `rs_klein_h k (rs_moeb k (g00,g01,g10,g11) (u0:A))`;
      `ring_add k (ring_mul k g10 u0) (g11:A)`] FPD_FORM_INVARIANT_DIV);
    MP_TAC(ISPECL [`k:A ring`; `rs_klein_thom (k:A ring)`; `30`;
      `g00:A`; `g01:A`; `g10:A`; `g11:A`; `b:A`;
      `rs_num k u0 l (t:A)`; `rs_den k u0 l (t:A)`;
      `rs_num k (rs_moeb k (g00,g01,g10,g11) u0) l (t:A)`;
      `rs_den k (rs_moeb k (g00,g01,g10,g11) u0) l (t:A)`;
      `rs_klein_t k (u0:A)`;
      `rs_klein_t k (rs_moeb k (g00,g01,g10,g11) (u0:A))`;
      `ring_add k (ring_mul k g10 u0) (g11:A)`] FPD_FORM_INVARIANT_DIV)] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ICG_FORMS_CARRIER; ICU_KLEIN_HOM_CARRIER; RSM_NUM_DEN_CARRIER;
               ICU_HHOM_SCALE; ICU_THOM_SCALE] THEN
  RING_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* The family as polynomials in t (degrees 20 and 30) with their leading     *)
(* coefficients, and uniqueness of the coefficients over an infinite domain. *)
(* ------------------------------------------------------------------------- *)

let FPD_HOM_FORMS_LIN = prove
 (`!(r:A ring) (r':B ring) h x n0 n1 d1.
        ring_homomorphism(r,r') h /\ x IN ring_carrier r /\
        n0 IN ring_carrier r /\ n1 IN ring_carrier r /\ d1 IN ring_carrier r
        ==> h(rs_klein_hhom r (ring_add r (ring_mul r n1 x) n0)
                              (ring_add r (ring_mul r d1 x) (ring_1 r))) =
            rs_klein_hhom r' (ring_add r' (ring_mul r' (h n1) (h x)) (h n0))
             (ring_add r' (ring_mul r' (h d1) (h x)) (ring_1 r')) /\
            h(rs_klein_thom r (ring_add r (ring_mul r n1 x) n0)
                              (ring_add r (ring_mul r d1 x) (ring_1 r))) =
            rs_klein_thom r' (ring_add r' (ring_mul r' (h n1) (h x)) (h n0))
             (ring_add r' (ring_mul r' (h d1) (h x)) (ring_1 r'))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_klein_hhom; rs_klein_thom] THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

let FPD_FORMS_POLY_LEAD = prove
 (`!(k:A ring) N G u0.
        N IN ring_carrier k /\ G IN ring_carrier k /\ u0 IN ring_carrier k
        ==> poly_lead k 20
             (rs_klein_hhom (poly_ring k (:1))
               (ring_add (poly_ring k (:1))
                 (ring_mul (poly_ring k (:1)) (poly_const k N)
                   (poly_var k one))
                 (poly_const k u0))
               (ring_add (poly_ring k (:1))
                 (ring_mul (poly_ring k (:1)) (poly_const k G)
                   (poly_var k one))
                 (ring_1 (poly_ring k (:1)))))
             (rs_klein_hhom k N G) /\
            poly_lead k 30
             (rs_klein_thom (poly_ring k (:1))
               (ring_add (poly_ring k (:1))
                 (ring_mul (poly_ring k (:1)) (poly_const k N)
                   (poly_var k one))
                 (poly_const k u0))
               (ring_add (poly_ring k (:1))
                 (ring_mul (poly_ring k (:1)) (poly_const k G)
                   (poly_var k one))
                 (ring_1 (poly_ring k (:1)))))
             (rs_klein_thom k N G)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_klein_hhom; rs_klein_thom] THEN
  POLY_LEAD_LIFT_TAC `T`);;

let FPD_FORMS_POLY = prove
 (`!(k:A ring) N G u0.
        N IN ring_carrier k /\ G IN ring_carrier k /\ u0 IN ring_carrier k
        ==> ?c d. (!i. c i IN ring_carrier k) /\
                  (!i. d i IN ring_carrier k) /\
                  c 20 = rs_klein_hhom k N G /\
                  d 30 = rs_klein_thom k N G /\
                  !t. t IN ring_carrier k
                      ==> rs_klein_hhom k (ring_add k (ring_mul k N t) u0)
                           (ring_add k (ring_mul k G t) (ring_1 k)) =
                          ring_sum k (0..20)
                           (\i. ring_mul k (c i) (ring_pow k t i)) /\
                          rs_klein_thom k (ring_add k (ring_mul k N t) u0)
                           (ring_add k (ring_mul k G t) (ring_1 k)) =
                          ring_sum k (0..30)
                           (\i. ring_mul k (d i) (ring_pow k t i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:A`; `G:A`; `u0:A`] FPD_FORMS_POLY_LEAD) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier k
        ==> poly_eval k
             (rs_klein_hhom (poly_ring k (:1))
               (ring_add (poly_ring k (:1))
                 (ring_mul (poly_ring k (:1)) (poly_const k N)
                   (poly_var k one))
                 (poly_const k u0))
               (ring_add (poly_ring k (:1))
                 (ring_mul (poly_ring k (:1)) (poly_const k G)
                   (poly_var k one))
                 (ring_1 (poly_ring k (:1))))) t =
            rs_klein_hhom k (ring_add k (ring_mul k N t) u0)
             (ring_add k (ring_mul k G t) (ring_1 k)) /\
            poly_eval k
             (rs_klein_thom (poly_ring k (:1))
               (ring_add (poly_ring k (:1))
                 (ring_mul (poly_ring k (:1)) (poly_const k N)
                   (poly_var k one))
                 (poly_const k u0))
               (ring_add (poly_ring k (:1))
                 (ring_mul (poly_ring k (:1)) (poly_const k G)
                   (poly_var k one))
                 (ring_1 (poly_ring k (:1))))) t =
            rs_klein_thom k (ring_add k (ring_mul k N t) u0)
             (ring_add k (ring_mul k G t) (ring_1 (k:A ring)))`
  MP_TAC THENL
   [X_GEN_TAC `t:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `k:A ring`;
                   `\p. poly_eval (k:A ring) p (t:A)`;
                   `poly_var (k:A ring) one`;
                   `poly_const (k:A ring) u0:(1->num)->A`;
                   `poly_const (k:A ring) N:(1->num)->A`;
                   `poly_const (k:A ring) G:(1->num)->A`]
      FPD_HOM_FORMS_LIN) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EVAL; POLY_VAR; POLY_CONST; IN_UNIV;
                 POLY_EVAL_VAR; POLY_EVAL_CONST];
    ALL_TAC] THEN
  SPEC_TAC(`rs_klein_thom (poly_ring k (:1))
               (ring_add (poly_ring k (:1))
                 (ring_mul (poly_ring k (:1)) (poly_const k N)
                   (poly_var k one))
                 (poly_const k u0))
               (ring_add (poly_ring k (:1))
                 (ring_mul (poly_ring k (:1)) (poly_const k G)
                   (poly_var k one))
                 (ring_1 (poly_ring (k:A ring) (:1))))`,
           `q:(1->num)->A`) THEN
  SPEC_TAC(`rs_klein_hhom (poly_ring k (:1))
               (ring_add (poly_ring k (:1))
                 (ring_mul (poly_ring k (:1)) (poly_const k N)
                   (poly_var k one))
                 (poly_const k u0))
               (ring_add (poly_ring k (:1))
                 (ring_mul (poly_ring k (:1)) (poly_const k G)
                   (poly_var k one))
                 (ring_1 (poly_ring (k:A ring) (:1))))`,
           `p:(1->num)->A`) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[poly_lead; IN_POLY_RING_UNIV] THEN
  DISCH_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`\i. coeff i (p:(1->num)->A)`;
                        `\i. coeff i (q:(1->num)->A)`] THEN
  ASM_SIMP_TAC[COEFF_IN_CARRIER_ALT] THEN
  X_GEN_TAC `t:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  CONJ_TAC THEN MATCH_MP_TAC POLY_EVAL_COEFF THEN ASM_REWRITE_TAC[]);;

let FPD_SUM_SCALE = prove
 (`!(k:A ring) q c n t.
        q IN ring_carrier k /\ (!i. c i IN ring_carrier k) /\
        t IN ring_carrier k
        ==> ring_mul k q
             (ring_sum k (0..n) (\i. ring_mul k (c i) (ring_pow k t i))) =
            ring_sum k (0..n)
             (\i. ring_mul k (ring_mul k q (c i)) (ring_pow k t i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `\i. ring_mul k ((c:num->A) i) (ring_pow k t i)`;
                 `q:A`; `0..n`] RING_SUM_LMUL) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[RING_POW]);;

let FPD_DIV_MUL = prove
 (`!(k:A ring) a x y.
        a IN ring_carrier k /\ x IN ring_carrier k /\ y IN ring_carrier k
        ==> ring_div k (ring_mul k a x) y = ring_mul k (ring_div k a y) x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  SUBGOAL_THEN `ring_inv k y IN ring_carrier (k:A ring)` MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv k (y:A)`,`iy:A`) THEN REPEAT STRIP_TAC THEN RING_TAC);;

let FPD_FAMILY_POLY = prove
 (`!(k:A ring) a b u0 l.
        a IN ring_carrier k /\ b IN ring_carrier k /\
        u0 IN ring_carrier k /\ l IN ring_carrier k
        ==> ?c d. (!i. c i IN ring_carrier k) /\
                  (!i. d i IN ring_carrier k) /\
                  c 20 =
                  ring_div k
                   (ring_mul k a
                     (rs_klein_hhom k
                       (ring_add k (rs_beta k u0) (ring_mul k l u0))
                       (ring_add k (rs_gamma k u0) l)))
                   (rs_klein_h k u0) /\
                  d 30 =
                  ring_div k
                   (ring_mul k b
                     (rs_klein_thom k
                       (ring_add k (rs_beta k u0) (ring_mul k l u0))
                       (ring_add k (rs_gamma k u0) l)))
                   (rs_klein_t k u0) /\
                  (!t. t IN ring_carrier k
                       ==> rs_family_a k a u0 l t =
                           ring_sum k (0..20)
                            (\i. ring_mul k (c i) (ring_pow k t i)) /\
                           rs_family_b k b u0 l t =
                           ring_sum k (0..30)
                            (\i. ring_mul k (d i) (ring_pow k t i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_add k (rs_beta k u0) (ring_mul k l u0):A`;
                 `ring_add k (rs_gamma k u0) l:A`; `u0:A`] FPD_FORMS_POLY) THEN
  ASM_SIMP_TAC[ICG_FORMS_CARRIER; RING_ADD; RING_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A` (X_CHOOSE_THEN `d:num->A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_div k a (rs_klein_h k u0) IN ring_carrier k /\
                ring_div k b (rs_klein_t k u0) IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; ICG_FORMS_CARRIER]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\i. ring_mul k (ring_div k a (rs_klein_h k u0)) ((c:num->A) i)`;
    `\i. ring_mul k (ring_div k b (rs_klein_t k u0)) ((d:num->A) i)`] THEN
  ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FPD_DIV_MUL THEN
    ASM_SIMP_TAC[ICG_FORMS_CARRIER; ICU_KLEIN_HOM_CARRIER; RING_ADD; RING_MUL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FPD_DIV_MUL THEN
    ASM_SIMP_TAC[ICG_FORMS_CARRIER; ICU_KLEIN_HOM_CARRIER; RING_ADD; RING_MUL];
    ALL_TAC] THEN
  X_GEN_TAC `t:A` THEN DISCH_TAC THEN
  REWRITE_TAC[rs_family_a; rs_family_b; rs_num; rs_den] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[FPD_DIV_MUL; RING_SUM; FPD_SUM_SCALE; ICG_FORMS_CARRIER]);;

let RS_FAMILY_POLYNOMIAL = prove
 (`!(k:A ring) a b u0 l.
        field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        u0 IN ring_carrier k /\ l IN ring_carrier k
        ==> ?c d. (!i. c i IN ring_carrier k) /\
            (!i. d i IN ring_carrier k) /\
            (!t. t IN ring_carrier k ==>
             rs_family_a k a u0 l t =
             ring_sum k (0..20) (\i. ring_mul k (c i) (ring_pow k t i)) /\
             rs_family_b k b u0 l t =
             ring_sum k (0..30) (\i. ring_mul k (d i) (ring_pow k t i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`; `l:A`] FPD_FAMILY_POLY) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let FPD_HOM_MONOMIAL = prove
 (`!(r:A ring) (r':B ring) h c x j.
        ring_homomorphism(r,r') h /\ c IN ring_carrier r /\
        x IN ring_carrier r
        ==> h(ring_mul r c (ring_pow r x j)) =
            ring_mul r' (h c) (ring_pow r' (h x) j)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

let FPD_POLY_EVAL_MONOMIAL = prove
 (`!(k:A ring) e j t.
        e IN ring_carrier k /\ t IN ring_carrier k
        ==> poly_eval k (ring_mul (poly_ring k (:1)) (poly_const k e)
                          (ring_pow (poly_ring k (:1)) (poly_var k one) j)) t =
            ring_mul k e (ring_pow k t j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `k:A ring`;
                 `\p. poly_eval (k:A ring) p (t:A)`;
                 `poly_const (k:A ring) e:(1->num)->A`;
                 `poly_var (k:A ring) one`; `j:num`] FPD_HOM_MONOMIAL) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EVAL; POLY_VAR; POLY_CONST; IN_UNIV;
               POLY_EVAL_VAR; POLY_EVAL_CONST]);;

let FPD_COEFF_UNIQUE = prove
 (`!(k:A ring) n c c'.
        integral_domain k /\ INFINITE(ring_carrier k) /\
        (!i. c i IN ring_carrier k) /\ (!i. c' i IN ring_carrier k) /\
        (!t. t IN ring_carrier k
             ==> ring_sum k (0..n) (\i. ring_mul k (c i) (ring_pow k t i)) =
                 ring_sum k (0..n) (\i. ring_mul k (c' i) (ring_pow k t i)))
        ==> !i. i <= n ==> c i = c' i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0..n = {j:num | j < n + 1}` SUBST_ALL_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_NUMSEG; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `\j. ring_sub k ((c:num->A) j) (c' j)`;
                 `n + 1`] COEFF_RING_SUM_MONOMIALS) THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  SUBGOAL_THEN
   `ring_sum (poly_ring k (:1)) {j:num | j < n + 1}
     (\j. ring_mul (poly_ring k (:1))
           (poly_const k (ring_sub k (c j) (c' j)))
           (ring_pow (poly_ring k (:1)) (poly_var k one) j)) =
    ring_0 (poly_ring (k:A ring) (:1))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INFINITE_INTEGRAL_DOMAIN_POLY_EVAL_ALL_ZERO THEN
    ASM_REWRITE_TAC[RING_SUM] THEN X_GEN_TAC `t:A` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_RING_SUM o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_POW;
                   POLY_CONST; POLY_VAR_UNIV; RING_SUB];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[FPD_POLY_EVAL_MONOMIAL; RING_SUB] THEN
    ASM_SIMP_TAC[RING_SUB_RDISTRIB; RING_POW] THEN
    ASM_SIMP_TAC[RING_SUM_SUB; FINITE_NUMSEG_LT; RING_MUL; RING_POW] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_SUM];
    ALL_TAC] THEN
  REWRITE_TAC[POLY_RING_CLAUSES; COEFF_POLY_0] THEN
  DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_SIMP_TAC[ARITH_RULE `(i:num) <= n ==> i < n + 1`] THEN
  DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[RING_SUB_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Discriminants: the datum with Klein's identity gives 27 b^2 H^3 =         *)
(* -4 a^3 T^2, so 4 A^3 + 27 B^2 = -6912 a^3 VHom^5 / H^3 for the family.    *)
(* ------------------------------------------------------------------------- *)

let FPD_DATUM_E = prove
 (`!(k:A ring) a b h tv v.
        a IN ring_carrier k /\ b IN ring_carrier k /\ h IN ring_carrier k /\
        tv IN ring_carrier k /\ v IN ring_carrier k /\
        ring_add k
         (ring_mul k (ring_pow k h 3)
           (ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
             (ring_mul k (ring_of_num k 27) (ring_pow k b 2))))
         (ring_mul k (ring_mul k (ring_of_num k 6912) (ring_pow k a 3))
           (ring_pow k v 5)) = ring_0 k /\
        ring_sub k (ring_pow k tv 2) (ring_pow k h 3) =
        ring_mul k (ring_of_num k 1728) (ring_pow k v 5)
        ==> ring_add k
             (ring_mul k (ring_of_num k 27)
               (ring_mul k (ring_pow k b 2) (ring_pow k h 3)))
             (ring_mul k (ring_of_num k 4)
               (ring_mul k (ring_pow k a 3) (ring_pow k tv 2))) = ring_0 k`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let FPD_BSQ_CORE = prove
 (`!(k:A ring) a b x h tv w y.
        a IN ring_carrier k /\ b IN ring_carrier k /\ x IN ring_carrier k /\
        h IN ring_carrier k /\ tv IN ring_carrier k /\
        w IN ring_carrier k /\ y IN ring_carrier k /\
        ring_mul k h w = ring_1 k /\ ring_mul k tv y = ring_1 k /\
        ring_add k
         (ring_mul k (ring_of_num k 27)
           (ring_mul k (ring_pow k b 2) (ring_pow k h 3)))
         (ring_mul k (ring_of_num k 4)
           (ring_mul k (ring_pow k a 3) (ring_pow k tv 2))) = ring_0 k
        ==> ring_mul k (ring_of_num k 27)
             (ring_pow k (ring_mul k (ring_mul k b x) y) 2) =
            ring_neg k
             (ring_mul k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
               (ring_mul k (ring_pow k x 2) (ring_pow k w 3)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let FPD_DISC4_CORE = prove
 (`!(k:A ring) a aa bb hh tt vv w.
        a IN ring_carrier k /\ aa IN ring_carrier k /\ bb IN ring_carrier k /\
        hh IN ring_carrier k /\ tt IN ring_carrier k /\
        vv IN ring_carrier k /\ w IN ring_carrier k /\
        ring_mul k (ring_mul k a hh) w = aa /\
        ring_mul k (ring_of_num k 27) (ring_pow k bb 2) =
        ring_neg k
         (ring_mul k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
           (ring_mul k (ring_pow k tt 2) (ring_pow k w 3))) /\
        ring_sub k (ring_pow k tt 2) (ring_pow k hh 3) =
        ring_mul k (ring_of_num k 1728) (ring_pow k vv 5)
        ==> ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k aa 3))
             (ring_mul k (ring_of_num k 27) (ring_pow k bb 2)) =
            ring_neg k
             (ring_mul k (ring_mul k (ring_of_num k 6912) (ring_pow k a 3))
               (ring_mul k (ring_pow k vv 5) (ring_pow k w 3)))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_var o rhs o concl)) THEN
  RING_TAC);;

let FPD_FAMILY_CARRIER = prove
 (`!(k:A ring) a b u0 l t.
        a IN ring_carrier k /\ b IN ring_carrier k /\ u0 IN ring_carrier k /\
        l IN ring_carrier k /\ t IN ring_carrier k
        ==> rs_family_a k a u0 l t IN ring_carrier k /\
            rs_family_b k b u0 l t IN ring_carrier k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u0:A`; `l:A`; `t:A`] RSM_NUM_DEN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `u0:A`] ICG_FORMS_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `rs_num k u0 l (t:A)`; `rs_den k u0 l (t:A)`]
    ICU_KLEIN_HOM_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[rs_family_a; rs_family_b] THEN RING_CARRIER_TAC);;

let FPD_DIV_ZERO_MUL = prove
 (`!(k:A ring) y z.
        y IN ring_carrier k /\ z IN ring_carrier k
        ==> ring_div k (ring_mul k (ring_0 k) y) z = ring_0 k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV]);;

let FPD_BSQ = prove
 (`!(k:A ring) a b u0 x.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ u0 IN ring_carrier k /\ x IN ring_carrier k /\
        rs_klein_datum k a b u0 /\ ~(a = ring_0 k) /\
        (rs_klein_t k u0 = ring_0 k ==> x = ring_0 k)
        ==> ring_mul k (ring_of_num k 27)
             (ring_pow k (ring_div k (ring_mul k b x) (rs_klein_t k u0)) 2) =
            ring_neg k
             (ring_mul k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
               (ring_mul k (ring_pow k x 2)
                 (ring_pow k (ring_inv k (rs_klein_h k u0)) 3)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`] RS_KLEIN_DATUM_H_NZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u0:A`] ICG_FORMS_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv k (rs_klein_h k u0) IN ring_carrier (k:A ring) /\
                ring_inv k (rs_klein_t k u0) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  ASM_CASES_TAC `rs_klein_t k u0 = ring_0 (k:A ring)` THENL
   [SUBGOAL_THEN `x = ring_0 (k:A ring)` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ring_div; RING_INV_0] THEN
    UNDISCH_TAC `ring_inv k (rs_klein_h k u0) IN ring_carrier (k:A ring)` THEN
    UNDISCH_TAC `(a:A) IN ring_carrier k` THEN
    UNDISCH_TAC `(b:A) IN ring_carrier k` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    SPEC_TAC(`ring_inv k (rs_klein_h k (u0:A))`,`w:A`) THEN
    REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `x:A`; `rs_klein_h k (u0:A)`;
                 `rs_klein_t k (u0:A)`; `ring_inv k (rs_klein_h k (u0:A))`;
                 `ring_inv k (rs_klein_t k (u0:A))`] FPD_BSQ_CORE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[FIELD_MUL_RINV] THEN
  MATCH_MP_TAC FPD_DATUM_E THEN EXISTS_TAC `rs_klein_v k (u0:A)` THEN
  ASM_SIMP_TAC[RS_KLEIN_IDENTITY] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rs_klein_datum]) THEN
  SIMP_TAC[]);;

let FPD_THOM_T_ZERO = prove
 (`!(k:A ring) u0 l t.
        u0 IN ring_carrier k /\ l IN ring_carrier k /\ t IN ring_carrier k /\
        rs_klein_t k u0 = ring_0 k
        ==> rs_klein_thom k (rs_num k u0 l t) (rs_den k u0 l t) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u0:A`] ICG_FORMS_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rs_beta k u0 = ring_0 (k:A ring) /\ rs_gamma k u0 = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rs_beta; rs_gamma] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC FPD_DIV_ZERO_MUL THEN
    CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rs_num k u0 l t =
    ring_mul k (ring_add k (ring_mul k l t) (ring_1 k)) (u0:A) /\
    rs_den k u0 l t =
    ring_mul k (ring_add k (ring_mul k l t) (ring_1 k)) (ring_1 k)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[rs_num; rs_den] THEN ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ICU_THOM_SCALE; RING_ADD; RING_MUL; RING_1;
               RS_KLEIN_THOM_ONE] THEN
  MATCH_MP_TAC RING_MUL_RZERO THEN RING_CARRIER_TAC);;

let FPD_DISC_FINAL = prove
 (`!(k:A ring) a vv w.
        a IN ring_carrier k /\ vv IN ring_carrier k /\ w IN ring_carrier k
        ==> ring_neg k
             (ring_mul k (ring_of_num k 16)
               (ring_neg k
                 (ring_mul k (ring_mul k (ring_of_num k 6912) (ring_pow k a 3))
                   (ring_mul k (ring_pow k vv 5) (ring_pow k w 3))))) =
            ring_mul k
             (ring_mul k (ring_mul k (ring_of_num k 110592) (ring_pow k a 3))
               (ring_pow k vv 5))
             (ring_pow k w 3)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RS_MEMBER_DISC = prove
 (`!(k:A ring) a b u0 l t.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ u0 IN ring_carrier k /\ l IN ring_carrier k /\
        t IN ring_carrier k /\ rs_klein_datum k a b u0 /\ ~(a = ring_0 k)
        ==> ec_disc(rs_member k a b u0 l t) =
            ring_div k
             (ring_mul k (ring_mul k (ring_of_num k 110592) (ring_pow k a 3))
               (ring_pow k (rs_klein_vhom k (rs_num k u0 l t)
                             (rs_den k u0 l t))
                 5))
             (ring_pow k (rs_klein_h k u0) 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u0:A`] ICG_FORMS_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u0:A`; `l:A`; `t:A`] RSM_NUM_DEN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `rs_num k u0 l (t:A)`; `rs_den k u0 l (t:A)`]
    ICU_KLEIN_HOM_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`; `l:A`; `t:A`]
    FPD_FAMILY_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv k (rs_klein_h k u0) IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  REWRITE_TAC[rs_member] THEN ASM_SIMP_TAC[EC_DISC_SHORT] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`;
                 `rs_klein_thom k (rs_num k u0 l t) (rs_den k u0 l (t:A))`]
    FPD_BSQ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC FPD_THOM_T_ZERO THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM rs_family_b] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `rs_family_a k a u0 l (t:A)`;
                 `rs_family_b k b u0 l (t:A)`;
                 `rs_klein_hhom k (rs_num k u0 l t) (rs_den k u0 l (t:A))`;
                 `rs_klein_thom k (rs_num k u0 l t) (rs_den k u0 l (t:A))`;
                 `rs_klein_vhom k (rs_num k u0 l t) (rs_den k u0 l (t:A))`;
                 `ring_inv k (rs_klein_h k (u0:A))`] FPD_DISC4_CORE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FPD_KLEIN_HOM_IDENTITY] THEN
    REWRITE_TAC[rs_family_a; ring_div];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[FPD_DISC_FINAL; ring_div; RING_INV_POW;
               ICU_KLEIN_HOM_CARRIER]);;

let FPD_LEAD_COEFFS = prove
 (`!(k:A ring) a b u0 l c d.
        field k /\ ring_char k = 0 /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ u0 IN ring_carrier k /\ l IN ring_carrier k /\
        (!i. c i IN ring_carrier k) /\ (!i. d i IN ring_carrier k) /\
        (!t. t IN ring_carrier k ==>
         rs_family_a k a u0 l t =
         ring_sum k (0..20) (\i. ring_mul k (c i) (ring_pow k t i))) /\
        (!t. t IN ring_carrier k ==>
         rs_family_b k b u0 l t =
         ring_sum k (0..30) (\i. ring_mul k (d i) (ring_pow k t i)))
        ==> c 20 =
            ring_div k
             (ring_mul k a
               (rs_klein_hhom k (ring_add k (rs_beta k u0) (ring_mul k l u0))
                 (ring_add k (rs_gamma k u0) l)))
             (rs_klein_h k u0) /\
            d 30 =
            ring_div k
             (ring_mul k b
               (rs_klein_thom k (ring_add k (rs_beta k u0) (ring_mul k l u0))
                 (ring_add k (rs_gamma k u0) l)))
             (rs_klein_t k u0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`; `l:A`] FPD_FAMILY_POLY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':num->A` (X_CHOOSE_THEN `d':num->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
    (LABEL_TAC "rep"))))))) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `20`; `c:num->A`; `c':num->A`]
      FPD_COEFF_UNIQUE);
    MP_TAC(ISPECL [`k:A ring`; `30`; `d:num->A`; `d':num->A`]
      FPD_COEFF_UNIQUE)] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_CHAR_INFINITE] THEN
  (ANTS_TAC THENL
    [X_GEN_TAC `t:A` THEN DISCH_TAC THEN
     REMOVE_THEN "rep" (MP_TAC o SPEC `t:A`) THEN ASM_SIMP_TAC[];
     DISCH_THEN(fun th -> MATCH_MP_TAC th THEN ARITH_TAC)]));;

let FPD_NZ_CORE = prove
 (`!(k:A ring) c a vv w.
        integral_domain k /\ c IN ring_carrier k /\ a IN ring_carrier k /\
        vv IN ring_carrier k /\ w IN ring_carrier k /\ ~(c = ring_0 k) /\
        ~(a = ring_0 k) /\ ~(vv = ring_0 k) /\ ~(w = ring_0 k)
        ==> ~(ring_neg k
               (ring_mul k (ring_mul k c (ring_pow k a 3))
                 (ring_mul k (ring_pow k vv 5) (ring_pow k w 3))) =
              ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow k a 3 IN ring_carrier k /\ ring_pow k vv 5 IN ring_carrier k /\
    ring_pow k w 3 IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k c (ring_pow k a 3) IN ring_carrier k /\
    ring_mul k (ring_pow k vv 5) (ring_pow k w 3) IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_NEG_EQ_0; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
               INTEGRAL_DOMAIN_POW_EQ_0]);;

let RS_DISC_COEFF_NZ = prove
 (`!(k:A ring) a b u0 l c d.
        field k /\ ring_char k = 0 /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ u0 IN ring_carrier k /\ l IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(b = ring_0 k) /\ rs_klein_datum k a b u0 /\
        ~(rs_klein_vhom k (ring_add k (rs_beta k u0) (ring_mul k l u0))
           (ring_add k (rs_gamma k u0) l) = ring_0 k) /\
        (!i. c i IN ring_carrier k) /\ (!i. d i IN ring_carrier k) /\
        (!t. t IN ring_carrier k ==>
         rs_family_a k a u0 l t =
         ring_sum k (0..20) (\i. ring_mul k (c i) (ring_pow k t i))) /\
        (!t. t IN ring_carrier k ==>
         rs_family_b k b u0 l t =
         ring_sum k (0..30) (\i. ring_mul k (d i) (ring_pow k t i)))
        ==> ~(ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k (c 20) 3))
               (ring_mul k (ring_of_num k 27)
                 (ring_pow k (d 30) 2)) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`; `l:A`; `c:num->A`;
                 `d:num->A`] FPD_LEAD_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  SUBGOAL_THEN
   `~(ring_of_num k 2 = ring_0 (k:A ring)) /\
    ~(ring_of_num k 3 = ring_0 k) /\ ~(ring_of_num k 6912 = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`] RS_KLEIN_DATUM_H_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`] RS_KLEIN_DATUM_T_NZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u0:A`] ICG_FORMS_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add k (rs_beta k u0) (ring_mul k l u0) IN ring_carrier k /\
    ring_add k (rs_gamma k u0) l IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ring_add k (rs_beta k u0) (ring_mul k l u0):A`;
                 `ring_add k (rs_gamma k u0) l:A`] ICU_KLEIN_HOM_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv k (rs_klein_h k u0) IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`;
                 `rs_klein_thom k (ring_add k (rs_beta k u0) (ring_mul k l u0))
                   (ring_add k (rs_gamma k u0) l):A`] FPD_BSQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`;
    `ring_div k
      (ring_mul k a
        (rs_klein_hhom k (ring_add k (rs_beta k u0) (ring_mul k l u0))
          (ring_add k (rs_gamma k u0) l)))
      (rs_klein_h k u0):A`;
    `ring_div k
      (ring_mul k b
        (rs_klein_thom k (ring_add k (rs_beta k u0) (ring_mul k l u0))
          (ring_add k (rs_gamma k u0) l)))
      (rs_klein_t k u0):A`;
    `rs_klein_hhom k (ring_add k (rs_beta k u0) (ring_mul k l u0))
      (ring_add k (rs_gamma k u0) l):A`;
    `rs_klein_thom k (ring_add k (rs_beta k u0) (ring_mul k l u0))
      (ring_add k (rs_gamma k u0) l):A`;
    `rs_klein_vhom k (ring_add k (rs_beta k u0) (ring_mul k l u0))
      (ring_add k (rs_gamma k u0) l):A`;
    `ring_inv k (rs_klein_h k (u0:A))`] FPD_DISC4_CORE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FPD_KLEIN_HOM_IDENTITY; RING_DIV; RING_MUL] THEN
    REWRITE_TAC[ring_div];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC FPD_NZ_CORE THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM; FIELD_INV_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Descent to Q: a Galois automorphism moves u0 to another Klein datum, so   *)
(* by the orbit theorem and the invariance it fixes the family; by the       *)
(* uniqueness of coefficients it fixes each coefficient, which is therefore  *)
(* in the fixed field, the image of Q.                                       *)
(* ------------------------------------------------------------------------- *)

let FPD_FAMILY_HOM = prove
 (`!(k:A ring) (k':B ring) g a b u0 l t.
        field k /\ ring_homomorphism(k,k') g /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ u0 IN ring_carrier k /\
        l IN ring_carrier k /\ t IN ring_carrier k
        ==> g(rs_family_a k a u0 l t) =
            rs_family_a k' (g a) (g u0) (g l) (g t) /\
            g(rs_family_b k b u0 l t) =
            rs_family_b k' (g b) (g u0) (g l) (g t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rs_family_a; rs_family_b; rs_num; rs_den; rs_beta; rs_gamma;
              rs_klein_hhom; rs_klein_thom; rs_klein_h; rs_klein_t] THEN
  FIND_ASSUM(fun fth -> FIND_ASSUM(fun hth ->
    CONJ_TAC THEN CONV_TAC(LAND_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV fth hth))
    THEN REFL_TAC) `ring_homomorphism(k,k') (g:A->B)`) `field(k:A ring)`);;

let FPD_DATUM_HOM = prove
 (`!(k:A ring) (k':B ring) g a b u.
        ring_monomorphism(k,k') g /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ u IN ring_carrier k /\ rs_klein_datum k a b u
        ==> rs_klein_datum k' (g a) (g b) (g u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `rs_klein_datum k a b (u:A)` THEN
  REWRITE_TAC[rs_klein_datum; rs_klein_h; rs_klein_v] THEN
  FIND_ASSUM(fun mth -> W(fun (asl,w) ->
    MP_TAC(RING_MONOMORPHIC_IMAGE_RULE mth (lhand w))))
    `ring_monomorphism(k,k') (g:A->B)` THEN
  CONV_TAC TAUT);;

let FPD_HOM_POLY_SUM = prove
 (`!(r:A ring) (r':B ring) h n c t.
        ring_homomorphism(r,r') h /\ (!i. c i IN ring_carrier r) /\
        t IN ring_carrier r
        ==> h(ring_sum r (0..n) (\i. ring_mul r (c i) (ring_pow r t i))) =
            ring_sum r' (0..n)
             (\i. ring_mul r' (h(c i)) (ring_pow r' (h t) i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `h:A->B`; `0..n`; `c:num->A`;
                 `ring_pow (r:A ring) (t:A)`] RING_HOMOMORPHISM_SUM_MUL) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]));;

let FPD_GALOIS_FIXES_RATIONAL = prove
 (`!(k:A ring) h g r.
        field k /\ ring_homomorphism(rational_field,k) h /\
        g IN group_carrier
              (galois_group(subfield_generated k {},k) I) /\
        rational r
        ==> g(h r) = h r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:real->A) r IN ring_carrier(subfield_generated k {})`
  ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (h:real->A) {x | rational x} =
                 ring_carrier(subfield_generated k {})` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `g:A->A`;
                 `subfield_generated (k:A ring) {}`;
                 `k:A ring`; `(h:real->A) r`] GALOIS_GROUP_FIXES) THEN
  ASM_REWRITE_TAC[I_THM]);;

let FPD_GALOIS_FIXED_RATIONAL = prove
 (`!(k:A ring) h x.
        field k /\ galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism(rational_field,k) h /\ x IN ring_carrier k /\
        (!g. g IN group_carrier
                   (galois_group(subfield_generated k {},k) I)
             ==> g x = x)
        ==> ?r. rational r /\ h r = x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier(subfield_generated k {})`
  MP_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`] FIXED_FIELD_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[IN_FIXED_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o last o CONJUNCTS) THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]);;

let FPD_COEFFS_GALOIS_FIXED = prove
 (`!(k:A ring) h a b l u0 z c d g.
        field k /\ ring_char k = 0 /\
        ring_homomorphism(rational_field,k) h /\
        rational a /\ rational b /\ rational l /\
        (h:real->A) a IN ring_carrier k /\ h b IN ring_carrier k /\
        h l IN ring_carrier k /\
        ~(h a = ring_0 k) /\ ~(h b = ring_0 k) /\ u0 IN ring_carrier k /\
        rs_klein_datum k (h a) (h b) u0 /\ ~(rs_klein_v k u0 = ring_0 k) /\
        z IN ring_carrier k /\ ring_pow k z 5 = ring_1 k /\
        ~(z = ring_1 k) /\
        (!i. c i IN ring_carrier k) /\ (!i. d i IN ring_carrier k) /\
        (!t. t IN ring_carrier k
             ==> rs_family_a k (h a) u0 (h l) t =
                 ring_sum k (0..20) (\i. ring_mul k (c i) (ring_pow k t i)) /\
                 rs_family_b k (h b) u0 (h l) t =
                 ring_sum k (0..30) (\i. ring_mul k (d i) (ring_pow k t i))) /\
        g IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> (!i. i <= 20 ==> g(c i) = c i) /\
            (!i. i <= 30 ==> g(d i) = d i)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 19 DISCH_TAC THEN
  DISCH_THEN(LABEL_TAC "rep") THEN DISCH_TAC THEN
  SUBGOAL_THEN `integral_domain (k:A ring) /\ INFINITE(ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_CHAR_INFINITE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(k,k) (g:A->A) /\ ring_homomorphism(k,k) g /\
    g permutes ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
    SIMP_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_MONOMORPHISM;
             RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PERMUTES_IN_IMAGE) THEN
  SUBGOAL_THEN `!r. rational r ==> (g:A->A)(h r) = h r` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `g:A->A`; `r:real`]
      FPD_GALOIS_FIXES_RATIONAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:A->A) u0 IN ring_carrier k /\
    rs_klein_datum k ((h:real->A) a) (h b) (g u0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`; `(h:real->A) a`;
                   `(h:real->A) b`; `u0:A`] FPD_DATUM_HOM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `(h:real->A) a`; `(h:real->A) b`;
                 `u0:A`; `(g:A->A) u0`] RS_KLEIN_DATUM_ORBIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g00:A` (X_CHOOSE_THEN `g01:A`
   (X_CHOOSE_THEN `g10:A` (X_CHOOSE_THEN `g11:A` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier k
        ==> ring_sum k (0..20)
             (\i. ring_mul k (g((c:num->A) i)) (ring_pow k (g t) i)) =
            ring_sum k (0..20)
             (\i. ring_mul k (c i) (ring_pow k ((g:A->A) t) i)) /\
            ring_sum k (0..30)
             (\i. ring_mul k (g((d:num->A) i)) (ring_pow k (g t) i)) =
            ring_sum k (0..30)
             (\i. ring_mul k (d i) (ring_pow k ((g:A->A) t) i))`
  (LABEL_TAC "val") THENL
   [X_GEN_TAC `t:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:A->A) t IN ring_carrier k` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`; `20`; `c:num->A`;
                   `t:A`] FPD_HOM_POLY_SUM) THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`; `30`; `d:num->A`;
                   `t:A`] FPD_HOM_POLY_SUM) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    USE_THEN "rep" (MP_TAC o SPEC `t:A`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM))] THEN
    USE_THEN "rep" (MP_TAC o SPEC `(g:A->A) t`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM))] THEN
    SUBGOAL_THEN
     `(g:A->A)((h:real->A) a) = h a /\ g(h b) = h b /\ g(h l) = h l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`; `(h:real->A) a`;
                   `(h:real->A) b`; `u0:A`; `(h:real->A) l`; `t:A`]
      FPD_FAMILY_HOM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RS_FAMILY_ICO_INVARIANT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `20`; `\i. (g:A->A)((c:num->A) i)`;
                   `c:num->A`] FPD_COEFF_UNIQUE);
    MP_TAC(ISPECL [`k:A ring`; `30`; `\i. (g:A->A)((d:num->A) i)`;
                   `d:num->A`] FPD_COEFF_UNIQUE)] THEN
  ASM_REWRITE_TAC[] THEN
  (ANTS_TAC THENL
    [X_GEN_TAC `s:A` THEN DISCH_TAC THEN
     MP_TAC(ISPECL [`g:A->A`; `ring_carrier (k:A ring)`]
       PERMUTES_SURJECTIVE) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_THEN `t:A` (SUBST_ALL_TAC o SYM) o SPEC `s:A`) THEN
     REMOVE_THEN "val" (MP_TAC o SPEC `t:A`) THEN
     ANTS_TAC THENL [ASM_SMT_TAC[]; SIMP_TAC[]];
     SIMP_TAC[]]));;

let RS_EXISTS_POLYNOMIAL_FAMILY = prove
 (`!(k:A ring) h a b l u0.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_monomorphism(rational_field,k) h /\ rational a /\ rational b /\
        rational l /\ ~(a = &0) /\ ~(b = &0) /\ u0 IN ring_carrier k /\
        rs_klein_datum k (h a) (h b) u0
        ==> ?ca cb. (!i. rational(ca i)) /\
            (!i. rational(cb i)) /\
            (!t. t IN ring_carrier k ==>
             rs_family_a k (h a) u0 (h l) t =
             ring_sum k (0..20) (\i. ring_mul k (h(ca i)) (ring_pow k t i)) /\
             rs_family_b k (h b) u0 (h l) t =
             ring_sum k (0..30) (\i. ring_mul k (h(cb i)) (ring_pow k t i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(h:real->A) a IN ring_carrier k /\ h b IN ring_carrier k /\
    h l IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rational_field` THEN ASM_REWRITE_TAC[IN_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((h:real->A) a = ring_0 k) /\ ~(h b = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a:real`]
      RING_MONOMORPHISM_EQ_0) THEN
    MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `b:real`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `5`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_pow k z 5 = ring_1 (k:A ring) /\ ~(z = ring_1 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ring_order k (z:A) = 5` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_POW_RING_ORDER];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_order k (ring_1 k:A) = 5` THEN
      REWRITE_TAC[RING_ORDER_1] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(rs_klein_v k u0 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rs_klein_datum] o
      check (fun th -> can (term_match [] `rs_klein_datum k a b (u:A)`)
                           (concl th))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(h:real->A) a`; `(h:real->A) b`; `u0:A`;
                 `(h:real->A) l`] RS_FAMILY_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A` (X_CHOOSE_THEN `d:num->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "rep"))))) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> (!i. i <= 20 ==> g((c:num->A) i) = c i) /\
            (!i. i <= 30 ==> g((d:num->A) i) = d i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a:real`; `b:real`; `l:real`;
                   `u0:A`; `z:A`; `c:num->A`; `d:num->A`; `g:A->A`]
      FPD_COEFFS_GALOIS_FIXED) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. i <= 20 ==> ?r. rational r /\ (h:real->A) r = c i) /\
    (!i. i <= 30 ==> ?r. rational r /\ (h:real->A) r = d i)`
  MP_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FPD_GALOIS_FIXED_RATIONAL THEN
    EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_TAC `ra:num->real` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
   (X_CHOOSE_TAC `rb:num->real` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
  EXISTS_TAC `\i. if i <= 20 then (ra:num->real) i else &0` THEN
  EXISTS_TAC `\i. if i <= 30 then (rb:num->real) i else &0` THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RATIONAL_NUM];
    GEN_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RATIONAL_NUM];
    ALL_TAC] THEN
  X_GEN_TAC `t:A` THEN DISCH_TAC THEN
  REMOVE_THEN "rep" (MP_TAC o SPEC `t:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  CONJ_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Traces under torsion isomorphisms; models by congruence.                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Traces of Frobenius: at a Frobenius element f over q both traces are      *)
(* a_q mod n, and the isomorphism transports the matrix of f.                *)
(* ------------------------------------------------------------------------- *)

let EC_TRACE_CONGRUENT_OF_TORSION_ISO = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 B1 B2 B3 B4 B6 n iso q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ~(ec_disc(integer_ring,B1,B2,B3,B4,B6) = &0) /\ prime n /\
        IMAGE iso (ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                    n) =
        ec_tors (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
                 ring_of_int k B4,ring_of_int k B6)
         n /\
        (!R1 R2. R1 IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6)
                        n /\
         R2 IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6)
                n ==>
         iso
          (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6)
            R1
            R2) =
         ec_add (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
                 ring_of_int k B4,ring_of_int k B6)
          (iso R1)
          (iso R2)) /\
        (!R1 R2. R1 IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6)
                        n /\
         R2 IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6)
                n /\ iso R1 = iso R2 ==> R1 = R2) /\
        (!g R. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
         R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6)
               n ==>
         iso (ec_map g R) = ec_map g (iso R)) /\
        prime q /\ ~(q = n) /\
        ~((&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        ~((&q:int) divides ec_disc(integer_ring,B1,B2,B3,B4,B6))
        ==> (&n:int) divides
             (ec_trace (integer_mod_ring q,B1 rem &q,B2 rem &q,B3 rem &q,
                        B4 rem &q,B6 rem &q)
               -
               ec_trace
               (integer_mod_ring q,A1 rem &q,A2 rem &q,A3 rem &q,A4 rem &q,
                A6 rem &q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(n = 0) /\ ~(q divides n)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ; DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `n:num`] EC_TORSION_BASIS_EXISTS) THEN
  ASM_SIMP_TAC[RING_OF_INT; GXA_EC_DISC_INT; DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` (X_CHOOSE_TAC `Q:(A#A)option`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`;
                 `B6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`;
                 `ring_of_int k B1:A`; `ring_of_int k B2:A`;
                 `ring_of_int k B3:A`; `ring_of_int k B4:A`;
                 `ring_of_int k B6:A`; `n:num`;
                 `iso:(A#A)option->(A#A)option`; `P:(A#A)option`;
                 `Q:(A#A)option`] EC_TORS_ISO_GALOIS_REP) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rep")) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] VALUATION_SUBRING_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `valuation_lies_over (k:A ring) (v,m) q` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[valuation_lies_over; INT_DIVIDES_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `f:A->A`) THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier(galois_group(subfield_generated k {},k)
                                          I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I (v,m) q
                      (f:A->A)` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `n:num`; `P:(A#A)option`;
                 `Q:(A#A)option`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    EC_GALOIS_REP_FROBENIUS) THEN
  MP_TAC(ISPECL [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`;
                 `B6:int`; `q:num`; `n:num`;
                 `(iso:(A#A)option->(A#A)option) P`;
                 `(iso:(A#A)option->(A#A)option) Q`;
                 `v:A->bool`; `m:A->bool`; `f:A->A`]
    EC_GALOIS_REP_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  USE_THEN "rep" (fun th -> ASM_SIMP_TAC[th]) THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[ec_trace; CARD_INTEGER_MOD_RING; PRIME_IMP_NZ] THEN
  REWRITE_TAC[INT_REM_EQ; int_congruent; int_divides]);;

(* ------------------------------------------------------------------------- *)
(* Semistability by congruence. Congruent models have congruent Delta and    *)
(* c4; at q not dividing n, q | Delta and q | c4 give q | c6, since          *)
(* 1728 Delta = c4^3 - c6^2.                                                 *)
(* ------------------------------------------------------------------------- *)

let TRM_CONG_NEG = prove
 (`!n x y:int. (x == y) (mod n) ==> (--x == --y) (mod n)`,
  INTEGER_TAC);;

let TRM_CONG_TAC =
  let rec tac g =
   (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
    MATCH_ACCEPT_TAC INT_CONG_REFL ORELSE
    (MATCH_MP_TAC INT_CONG_POW THEN tac) ORELSE
    (MATCH_MP_TAC TRM_CONG_NEG THEN tac) ORELSE
    (FIRST(map MATCH_MP_TAC [INT_CONG_ADD; INT_CONG_SUB; INT_CONG_MUL]) THEN
     CONJ_TAC THEN tac)) g in
  tac;;

let TRM_CONG_INVARIANTS = prove
 (`!q A1 A2 A3 A4 A6 B1 B2 B3 B4 B6:int.
        (B1 == A1) (mod q) /\ (B2 == A2) (mod q) /\ (B3 == A3) (mod q) /\
        (B4 == A4) (mod q) /\ (B6 == A6) (mod q)
        ==> (ec_disc(integer_ring,B1,B2,B3,B4,B6) ==
             ec_disc(integer_ring,A1,A2,A3,A4,A6)) (mod q) /\
            (ec_c4(integer_ring,B1,B2,B3,B4,B6) ==
             ec_c4(integer_ring,A1,A2,A3,A4,A6)) (mod q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_disc; ec_c4; ec_b2; ec_b4; ec_b6; ec_b8; ring_sub;
              INTEGER_RING; INTEGER_RING_OF_NUM; INTEGER_RING_POW] THEN
  CONJ_TAC THEN TRM_CONG_TAC);;

let TRM_C_RELATION_INT = prove
 (`!A1 A2 A3 A4 A6:int.
        &1728 * ec_disc(integer_ring,A1,A2,A3,A4,A6) =
        ec_c4(integer_ring,A1,A2,A3,A4,A6) pow 3 -
        ec_c6(integer_ring,A1,A2,A3,A4,A6) pow 2`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] EC_C_RELATION) THEN
  REWRITE_TAC[INTEGER_RING; IN_UNIV; INTEGER_RING_OF_NUM; INTEGER_RING_POW;
              ring_sub; INT_SUB]);;

let TRM_PRIME_DIVIDES_C6 = prove
 (`!q (D:int) (c4:int) (c6:int).
        prime q /\ &1728 * D = c4 pow 3 - c6 pow 2 /\
        &q divides D /\ &q divides c4
        ==> &q divides c6`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `c6:int`; `2`] PRIME_INT_DIVIDES_POW_EQ) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `&1728 * D = (c4:int) pow 3 - c6 pow 2` THEN
  UNDISCH_TAC `(&q:int) divides c4` THEN UNDISCH_TAC `(&q:int) divides D` THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN SPEC_TAC(`&q:int`,`p:int`) THEN
  CONV_TAC INTEGER_RULE);;

let EC_SEMISTABLE_OF_CONGRUENT = prove
 (`!A1 A2 A3 A4 A6 B1 B2 B3 B4 B6 (n:int).
        (!q. prime q /\
         (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) ==>
         ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        (B1 == A1) (mod n) /\ (B2 == A2) (mod n) /\ (B3 == A3) (mod n) /\
        (B4 == A4) (mod n) /\ (B6 == A6) (mod n) /\
        (!q. prime q /\
         ~((&q:int) divides n) /\
         (&q:int) divides ec_c4(integer_ring,B1,B2,B3,B4,B6) ==>
         ~((&q:int) divides ec_c6(integer_ring,B1,B2,B3,B4,B6)))
        ==> (!q. prime q /\
             (&q:int) divides ec_disc(integer_ring,B1,B2,B3,B4,B6) ==>
             ~((&q:int) divides ec_c4(integer_ring,B1,B2,B3,B4,B6)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ssA") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "c6"))))))) THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `(&q:int) divides n` THENL
   [MP_TAC(SPECL [`&q:int`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                  `A6:int`; `B1:int`; `B2:int`; `B3:int`; `B4:int`;
                  `B6:int`] TRM_CONG_INVARIANTS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC INT_CONG_INT_DIVIDES_MODULUS THEN
      EXISTS_TAC `n:int` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN (ASSUME_TAC o MATCH_MP (INTEGER_RULE
     `!q x y:int. (x == y) (mod q) ==> (q divides x <=> q divides y)`))) THEN
    ASM_REWRITE_TAC[] THEN REMOVE_THEN "ssA" MATCH_MP_TAC THEN
    ASM_SMT_TAC[];
    DISCH_TAC THEN REMOVE_THEN "c6" (MP_TAC o SPEC `q:num`) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`q:num`; `ec_disc(integer_ring,B1,B2,B3,B4,B6)`;
                  `ec_c4(integer_ring,B1,B2,B3,B4,B6)`;
                  `ec_c6(integer_ring,B1,B2,B3,B4,B6)`]
      TRM_PRIME_DIVIDES_C6) THEN
    ASM_REWRITE_TAC[TRM_C_RELATION_INT]]);;

(* ------------------------------------------------------------------------- *)
(* Integral models of y^2 = x^3 + A x + B by congruence: with                *)
(* A + 27 c4 = 46656 n m1 and B + 54 c6 = 93312 n m2, change a4 by 36 n m1   *)
(* and a6 by n (2 m2 + 3 m1 b2); the short model of the result is (A,B).     *)
(* ------------------------------------------------------------------------- *)

let TRM_EC_C4_INT = prove
 (`!A1 A2 A3 A4 A6:int.
        ec_c4(rational_field,real_of_int A1,real_of_int A2,real_of_int A3,
              real_of_int A4,real_of_int A6) =
        real_of_int(ec_c4(integer_ring,A1,A2,A3,A4,A6))`,
  REWRITE_TAC[ec_c4; ec_b2; ec_b4; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS; INTEGER_RING; INTEGER_RING_POW;
              INTEGER_RING_OF_NUM; ring_sub] THEN
  REWRITE_TAC[int_sub_th; int_add_th; int_mul_th; int_neg_th;
              int_of_num_th; int_pow_th] THEN
  REAL_ARITH_TAC);;

let TRM_EC_C6_INT = prove
 (`!A1 A2 A3 A4 A6:int.
        ec_c6(rational_field,real_of_int A1,real_of_int A2,real_of_int A3,
              real_of_int A4,real_of_int A6) =
        real_of_int(ec_c6(integer_ring,A1,A2,A3,A4,A6))`,
  REWRITE_TAC[ec_c6; ec_b2; ec_b4; ec_b6; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS; INTEGER_RING; INTEGER_RING_POW;
              INTEGER_RING_OF_NUM; ring_sub] THEN
  REWRITE_TAC[int_sub_th; int_add_th; int_mul_th; int_neg_th;
              int_of_num_th; int_pow_th] THEN
  REAL_ARITH_TAC);;

let TRM_SHORT_MODEL_INT = prove
 (`!A1 A2 A3 A4 A6 (A:int) (B:int).
        --(&27) * ec_c4(integer_ring,A1,A2,A3,A4,A6) = A /\
        --(&54) * ec_c6(integer_ring,A1,A2,A3,A4,A6) = B
        ==> ec_rational_model (&0,&0,&0,real_of_int A,real_of_int B)
             (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int A4,
              real_of_int A6)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC KODMIN_MODEL_SYM THEN
  REWRITE_TAC[RATIONAL_REAL_OF_INT; int_mul_th; int_neg_th; int_of_num_th] THEN
  REWRITE_TAC[GSYM TRM_EC_C4_INT; GSYM TRM_EC_C6_INT] THEN
  MATCH_MP_TAC EC_SHORT_MODEL THEN REWRITE_TAC[RATIONAL_REAL_OF_INT]);;

let TRM_SHORT_CORE = prove
 (`!A1 A2 A3 A4 A6 A B n m1 m2:int.
        A + &27 * ec_c4(integer_ring,A1,A2,A3,A4,A6) = (&46656 * n) * m1 /\
        B + &54 * ec_c6(integer_ring,A1,A2,A3,A4,A6) = (&93312 * n) * m2
        ==> --(&27) *
            ec_c4(integer_ring,A1,A2,A3,A4 + &36 * n * m1,
                  A6 + n * (&2 * m2 + &3 * m1 * (A1 pow 2 + &4 * A2))) = A /\
            --(&54) *
            ec_c6(integer_ring,A1,A2,A3,A4 + &36 * n * m1,
                  A6 + n * (&2 * m2 + &3 * m1 * (A1 pow 2 + &4 * A2))) = B`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ec_c4; ec_c6; ec_b2; ec_b4; ec_b6; ring_sub; INTEGER_RING;
              INTEGER_RING_OF_NUM; INTEGER_RING_POW] THEN
  CONV_TAC INT_RING);;

let EC_INTEGRAL_MODEL_OF_SHORT_CONGRUENT = prove
 (`!A1 A2 A3 A4 A6 (A:int) (B:int) (n:int).
        (&46656 * n) divides (A + &27 * ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        (&93312 * n) divides (B + &54 * ec_c6(integer_ring,A1,A2,A3,A4,A6))
        ==> ?C4 C6. ec_rational_model (&0,&0,&0,real_of_int A,real_of_int B)
             (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int C4,
              real_of_int C6) /\
            (C4 == A4) (mod n) /\
            (C6 == A6) (mod n) /\
            --(&27) * ec_c4(integer_ring,A1,A2,A3,C4,C6) = A /\
            --(&54) * ec_c6(integer_ring,A1,A2,A3,C4,C6) = B`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m1:int`)
    (X_CHOOSE_TAC `m2:int`)) THEN
  MP_TAC(SPECL [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `A:int`;
                `B:int`; `n:int`; `m1:int`; `m2:int`] TRM_SHORT_CORE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`A4 + &36 * n * m1:int`;
    `A6 + n * (&2 * m2 + &3 * m1 * (A1 pow 2 + &4 * A2)):int`] THEN
  ASM_SIMP_TAC[TRM_SHORT_MODEL_INT] THEN
  REWRITE_TAC[int_congruent] THEN CONJ_TAC THENL
   [EXISTS_TAC `&36 * m1:int`;
    EXISTS_TAC `&2 * m2 + &3 * m1 * (A1 pow 2 + &4 * A2):int`] THEN
  INT_ARITH_TAC);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_rsdescent_iface;;
type_invention_error := ellport_rsdescent_tie;;
