(* ========================================================================= *)
(* One level of the bundle statement on the two-chart model of X_1(M) over   *)
(* a base (k,w) at q with residue map onto kf: for model elements (ea,eb,m), *)
(* n > 0, a function g0 <> 0 of the Igusa field ig with n d0 = div g0, and   *)
(* g0 - 1 divisible by the squares of the residues of ea and eb at the       *)
(* places where these are not units, there are a bundle and a                *)
(* trivialization modulo q of its n-th power whose first generator g1 has    *)
(* the residue 1/g0, with g1 - 1 a nonunit of every other vertical           *)
(* valuation (S3E_LEVEL).                                                    *)
(*                                                                           *)
(* In the setting g6_point_setting of FLT/mg_g6_s3_place.ml                  *)
(* (G6S_LEVEL): the bundle is that of the divisor d0                         *)
(* (G6S_DIVISOR_BUNDLE; its support lies in the good places:                 *)
(* G6S_LEVEL_SUPPORT); in its n-th power (LIFT_BUNDLE_POW,                   *)
(* G6S_SECTIONS_POW) each of the four modules holds a section um + e vn      *)
(* with the residue 1/g0 or g0 (G6S_CHART_SECTION: by S3E_RESIDUE_SECTION    *)
(* of FLT/mg_g6_s3_alg.ml; the residue asked of vn times the residues        *)
(* of the inverse module lies in every place of the chart, by the orders at  *)
(* the places where the residue of e is a unit and by the congruences at     *)
(* the others); S3E_CERTIFICATE and S3E_OVERLAP give the three equations of  *)
(* the trivialization.                                                       *)
(*                                                                           *)
(* S3E_LEVEL stands on the theorem S3E_RESIDUE_FIELD of the file             *)
(* FLT/mg_g6_s3_resfield2.ml, which the point file needs.                    *)
(* ========================================================================= *)

let mg_g6_s3_level_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_s3_point.ml";;

let mg_g6_s3_level_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A function g0 with (g0 - 1)/e^2 in a place where e is a nonunit: g0 is a  *)
(* unit of the place, and 1/g0 has the same property.                        *)
(* ------------------------------------------------------------------------- *)

let G6S_NEAR_ONE_PLACE = prove
 (`!(k0:C ring) (kb:D ring) (hc:C->D) yp g0 e.
        curve_place (k0,kb) hc yp /\ g0 IN ring_carrier kb /\
        e IN valuation_nonunits kb yp /\ ~(e = ring_0 kb) /\
        ring_div kb (ring_sub kb g0 (ring_1 kb)) (ring_pow kb e 2) IN yp
        ==> g0 IN yp /\ ~(g0 IN valuation_nonunits kb yp) /\
            ~(g0 = ring_0 kb) /\ ring_inv kb g0 IN yp /\
            ring_div kb (ring_sub kb (ring_inv kb g0) (ring_1 kb))
                        (ring_pow kb e 2) IN yp`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN G6S_PLACE_TAC `yp:D->bool` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `(e:D) IN yp` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow kb (e:D) 2 = ring_mul kb e e`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; ring_div]) THEN
             REWRITE_TAC[th; ring_div])
  THENL [LFT_RING_WITH []; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul kb (ring_mul kb (e:D) e) (ring_inv kb (ring_mul kb e e)) =
    ring_1 kb /\
    ring_inv kb (ring_mul kb (e:D) e) IN ring_carrier kb`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_MUL_RINV THEN
      ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0];
      ASM_SIMP_TAC[RING_INV; RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub kb g0 (ring_1 kb:D) IN valuation_nonunits kb yp`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub kb g0 (ring_1 kb:D) =
      ring_mul kb
       (ring_mul kb (ring_sub kb g0 (ring_1 kb))
                    (ring_inv kb (ring_mul kb e e)))
       (ring_mul kb e e)`
    SUBST1_TAC THENL
     [LFT_RING_WITH
       [ASSUME
         `ring_mul kb (ring_mul kb (e:D) e)
                      (ring_inv kb (ring_mul kb e e)) = ring_1 kb`];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g0:D) IN yp` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `g0:D = ring_add kb (ring_sub kb g0 (ring_1 kb)) (ring_1 kb)`
    SUBST1_TAC THENL [LFT_RING_WITH []; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((g0:D) IN valuation_nonunits kb yp)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ASSUME
     `!y. y IN yp /\ ring_sub kb y (ring_1 kb) IN valuation_nonunits kb yp
          ==> ~(y IN valuation_nonunits (kb:D ring) yp)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(g0:D = ring_0 kb) /\ ring_inv kb g0 IN yp`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`kb:D ring`; `g0:D`] FIELD_MUL_RINV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_mul kb (ring_sub kb (ring_inv kb g0) (ring_1 kb:D))
                (ring_inv kb (ring_mul kb e e)) =
    ring_neg kb
     (ring_mul kb
       (ring_mul kb (ring_sub kb g0 (ring_1 kb))
                    (ring_inv kb (ring_mul kb e e)))
       (ring_inv kb g0))`
  SUBST1_TAC THENL
   [LFT_RING_WITH
     [ASSUME `ring_mul kb (g0:D) (ring_inv kb g0) = ring_1 kb`];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The support of the divisor d0 of the n-th root of div g0 lies in the      *)
(* good places: at a place where the residue of ea (of eb) is a nonunit, g0  *)
(* is a unit; a place without jb holds 1/jb, and there the residue of eb is  *)
(* a nonunit.                                                                *)
(* ------------------------------------------------------------------------- *)

let G6S_LEVEL_SUPPORT = prove
 (`!(r:A ring) (f:B ring) (h:A->B) pu j wj a1 a2 a12 w0 vert
    (k0:C ring) (kb:D ring) (hc:C->D) (rs:B->D) jb ea eb m n g0 d0 yp.
        g6_point_setting (r,f) h pu (j,wj) (a1,a2,a12) w0 vert
                         (k0,kb) hc rs jb (ea,eb,m) /\
        ~(n = 0) /\ g0 IN ring_carrier kb /\
        curve_place (k0,kb) hc yp /\
        &n * dest_frag d0 yp = curve_ord kb yp g0 /\
        ~(dest_frag d0 yp = &0) /\
        (!yp. curve_place (k0,kb) hc yp /\ jb IN yp /\
              rs ea IN valuation_nonunits kb yp
              ==> ring_div kb (ring_sub kb g0 (ring_1 kb))
                              (ring_pow kb (rs ea) 2) IN yp) /\
        (!yp. curve_place (k0,kb) hc yp /\ ring_inv kb jb IN yp /\
              rs eb IN valuation_nonunits kb yp
              ==> ring_div kb (ring_sub kb g0 (ring_1 kb))
                              (ring_pow kb (rs eb) 2) IN yp)
        ==> jb IN yp /\ ~(rs ea IN valuation_nonunits kb yp)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast(butlast l)) THEN
    LABEL_TAC "b1" (el 6 l) THEN LABEL_TAC "b2" (el 7 l)) THEN
  SUBGOAL_THEN `~(curve_ord kb yp (g0:D) = &0)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && type_of(lhs(concl th)) = `:int`)) THEN
    ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6S_CHART_PLACES_ALL) THEN
  G6S_SETUP_TAC THEN G6S_PLACE_TAC `yp:D->bool` THEN
  ASM_CASES_TAC `(jb:D) IN yp` THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k0:C ring`; `kb:D ring`; `hc:C->D`; `yp:D->bool`; `g0:D`;
      `(rs:B->D) ea`] G6S_NEAR_ONE_PLACE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "b1" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    UNDISCH_TAC `~(curve_ord kb yp (g0:D) = &0)` THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv kb (jb:D) IN valuation_nonunits kb yp`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv kb (jb:D) IN yp` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(rs:B->D) bw IN yp` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(rs:B->D) eb IN valuation_nonunits kb yp` ASSUME_TAC THENL
   [UNDISCH_THEN `ring_mul f wj bw:B = eb` (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:C ring`; `kb:D ring`; `hc:C->D`; `yp:D->bool`; `g0:D`;
    `(rs:B->D) eb`] G6S_NEAR_ONE_PLACE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "b2" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  UNDISCH_TAC `~(curve_ord kb yp (g0:D) = &0)` THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* One module nm of a chart a with inverse nm', an element um of nm near     *)
(* one, and a function t <> 0 whose order at the places cp of the chart is   *)
(* minus the bound dv of the residues of nm', with (t - 1)/(rs e)^2 in the   *)
(* places where rs e is a nonunit: nm holds vn with rs (um + e vn) = t.      *)
(* ------------------------------------------------------------------------- *)

let G6S_CHART_SECTION = prove
 (`!(r:A ring) (f:B ring) (h:A->B) pu a e nm nm' um w0 (k0:C ring)
    (kb:D ring) (hc:C->D) (rs:B->D) cp dv t.
        field f /\ field kb /\ ring_homomorphism (r,f) h /\
        a subring_of f /\ (!c. c IN ring_carrier r ==> h c IN a) /\
        w0 subring_of f /\ (!x. x IN a ==> x IN w0) /\
        ring_homomorphism (subring_generated f w0,kb) rs /\
        pu IN ring_carrier r /\ rs (h pu) = ring_0 kb /\
        e IN a /\ ~(rs e = ring_0 kb) /\
        chart_invertible (r,f) h a (nm,nm') /\
        (!x. x IN nm ==> x IN w0) /\ (!x. x IN nm' ==> x IN w0) /\
        um IN nm /\ um IN a /\ g6_near_one f (h pu) e a um /\
        t IN ring_carrier kb /\ ~(t = ring_0 kb) /\
        (!yq. cp yq
              ==> curve_place (k0,kb) hc yq /\
                  (!x. x IN a ==> rs x IN yq)) /\
        (!ph. ph IN ring_carrier kb /\ (!yq. cp yq ==> ph IN yq)
              ==> ?al. al IN a /\ rs al = ring_mul kb (rs e) ph) /\
        (!yq y. cp yq /\ y IN nm'
                ==> rs y = ring_0 kb \/ dv yq <= curve_ord kb yq (rs y)) /\
        (!yq. cp yq ==> curve_ord kb yq t = --(dv yq)) /\
        (!yq. cp yq /\ rs e IN valuation_nonunits kb yq
              ==> ring_div kb (ring_sub kb t (ring_1 kb))
                              (ring_pow kb (rs e) 2) IN yq)
        ==> ?vn. vn IN nm /\ rs (ring_add f um (ring_mul f e vn)) = t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) (0 -- 19)) THEN
    LABEL_TAC "cpl" (el 20 l) THEN LABEL_TAC "cc" (el 21 l) THEN
    LABEL_TAC "ord" (el 22 l) THEN LABEL_TAC "tord" (el 23 l) THEN
    LABEL_TAC "bad" (el 24 l)) THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP SUBRING_CLOSURE_RULES th)
    with Failure _ -> ALL_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`]
    RING_HOMOMORPHISM_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`f:B ring`; `kb:D ring`; `w0:B->bool`; `rs:B->D`]
    G6S_RESIDUE_MAP_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [chart_invertible]) THEN
  LFT_SUBMODULE_TAC THEN
  SUBGOAL_THEN `integral_domain (kb:D ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  UNDISCH_TAC `g6_near_one f ((h:A->B) pu) e a (um:B)` THEN
  REWRITE_TAC[g6_near_one] THEN
  DISCH_THEN(X_CHOOSE_THEN `al0:B` (X_CHOOSE_THEN `be0:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "nr" o AP_TERM `rs:B->D`))))) THEN
  SUBGOAL_THEN
   `(e:B) IN w0 /\ um IN w0 /\ al0 IN w0 /\ be0 IN w0 /\
    (h:A->B) pu IN w0 /\ h pu IN a`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(rs:B->D) e IN ring_carrier kb /\ rs (um:B) IN ring_carrier kb /\
    rs (be0:B) IN ring_carrier kb`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub kb ((rs:B->D) um) (ring_1 kb) =
    ring_mul kb (ring_mul kb (rs e) (rs e)) (rs (be0:B))`
  (LABEL_TAC "nk") THENL
   [REMOVE_THEN "nr" MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_MUL; RING_POW] THEN
    DISCH_THEN(fun th -> LFT_RING_WITH [th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kb:D ring`; `(rs:B->D) e`] FIELD_MUL_RINV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`kb:D ring`; `ring_mul kb ((rs:B->D) e) (rs e)`]
    FIELD_MUL_RINV) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_inv kb ((rs:B->D) e) IN ring_carrier kb /\
    ring_inv kb (ring_mul kb ((rs:B->D) e) (rs e)) IN ring_carrier kb`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN nm'
          ==> ?al:B. al IN a /\
                     (rs:B->D) al =
                     ring_mul kb
                      (ring_mul kb (ring_sub kb t (rs (um:B)))
                                   (ring_inv kb (rs (e:B))))
                      (rs y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(y:B) IN w0 /\ (rs:B->D) y IN ring_carrier kb /\
      ring_mul f um y IN a`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "cc" (MP_TAC o SPEC
     `ring_mul kb (ring_mul kb (ring_sub kb t ((rs:B->D) um)) (rs (y:B)))
                  (ring_inv kb (ring_mul kb (rs (e:B)) (rs e)))`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      X_GEN_TAC `yq:D->bool` THEN DISCH_TAC THEN
      USE_THEN "cpl" (MP_TAC o SPEC `yq:D->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      G6S_PLACE_TAC `yq:D->bool` THEN
      SUBGOAL_THEN `ring_mul kb ((rs:B->D) um) (rs (y:B)) IN yq`
      ASSUME_TAC THENL
       [SUBGOAL_THEN
         `ring_mul kb ((rs:B->D) um) (rs (y:B)) = rs (ring_mul f um y)`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[];
          MATCH_MP_TAC(ASSUME `!x:B. x IN a ==> (rs:B->D) x IN yq`) THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(rs:B->D) e IN yq /\ rs (um:B) IN yq /\ rs (be0:B) IN yq`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `(rs:B->D) e IN valuation_nonunits kb yq` THENL
       [USE_THEN "bad" (MP_TAC o SPEC `yq:D->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_pow kb ((rs:B->D) e) 2 = ring_mul kb (rs e) (rs e)`
        SUBST1_TAC THENL [LFT_RING_WITH []; ALL_TAC] THEN
        REWRITE_TAC[ring_div] THEN DISCH_TAC THEN
        SUBGOAL_THEN `~((rs:B->D) um IN valuation_nonunits kb yq)`
        ASSUME_TAC THENL
         [MATCH_MP_TAC(ASSUME
           `!y. y IN yq /\
                ring_sub kb y (ring_1 kb) IN valuation_nonunits kb yq
                ==> ~(y IN valuation_nonunits (kb:D ring) yq)`) THEN
          ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `~((rs:B->D) um = ring_0 kb) /\ ring_inv kb (rs um) IN yq`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `(rs:B->D) y IN yq` ASSUME_TAC THENL
         [MP_TAC(ISPECL [`kb:D ring`; `(rs:B->D) um`] FIELD_MUL_LINV) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
          SUBGOAL_THEN
           `(rs:B->D) y =
            ring_mul kb (ring_inv kb (rs (um:B)))
                        (ring_mul kb (rs um) (rs y))`
          SUBST1_TAC THENL
           [LFT_RING_WITH
             [ASSUME `ring_mul kb (ring_inv kb ((rs:B->D) um)) (rs um) =
                      ring_1 kb`];
            ASM_SIMP_TAC[]];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_mul kb (ring_mul kb (ring_sub kb t ((rs:B->D) um)) (rs (y:B)))
                      (ring_inv kb (ring_mul kb (rs (e:B)) (rs e))) =
          ring_mul kb
           (ring_sub kb
             (ring_mul kb (ring_sub kb t (ring_1 kb))
                          (ring_inv kb (ring_mul kb (rs e) (rs e))))
             (rs (be0:B)))
           (rs y)`
        SUBST1_TAC THENL
         [LFT_RING_WITH
           [ASSUME
             `ring_sub kb ((rs:B->D) um) (ring_1 kb) =
              ring_mul kb (ring_mul kb (rs e) (rs e)) (rs (be0:B))`;
            ASSUME
             `ring_mul kb (ring_mul kb ((rs:B->D) e) (rs e))
                          (ring_inv kb (ring_mul kb (rs e) (rs e))) =
              ring_1 kb`];
          ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_inv kb (ring_mul kb ((rs:B->D) e) (rs e)) IN yq`
      ASSUME_TAC THENL
       [SUBGOAL_THEN
         `~(ring_mul kb ((rs:B->D) e) (rs e) IN valuation_nonunits kb yq)`
        ASSUME_TAC THENL
         [DISCH_TAC THEN
          MP_TAC(SPECL [`(rs:B->D) e`; `(rs:B->D) e`]
           (G6S_PRIME_THM `yq:D->bool`)) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
          ALL_TAC] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_mul kb t ((rs:B->D) y) IN yq` ASSUME_TAC THENL
       [ASM_CASES_TAC `(rs:B->D) y = ring_0 kb` THENL
         [ASM_SIMP_TAC[RING_MUL_RZERO]; ALL_TAC] THEN
        MATCH_MP_TAC(ASSUME
         `!x. x IN ring_carrier kb /\ &0 <= curve_ord kb yq x
              ==> x IN (yq:D->bool)`) THEN
        CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
        MP_TAC(ISPECL
         [`k0:C ring`; `kb:D ring`; `hc:C->D`; `yq:D->bool`; `t:D`;
          `(rs:B->D) y`] CURVE_ORD_MUL) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "tord" (MP_TAC o SPEC `yq:D->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "ord" (MP_TAC o SPECL [`yq:D->bool`; `y:B`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
        INT_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul kb (ring_mul kb (ring_sub kb t ((rs:B->D) um)) (rs (y:B)))
                    (ring_inv kb (ring_mul kb (rs (e:B)) (rs e))) =
        ring_mul kb
         (ring_sub kb (ring_mul kb t (rs y)) (ring_mul kb (rs um) (rs y)))
         (ring_inv kb (ring_mul kb (rs e) (rs e)))`
      SUBST1_TAC THENL [LFT_RING_WITH []; ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `al:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `al:B` THEN ASM_REWRITE_TAC[] THEN
    LFT_RING_WITH
     [ASSUME `ring_mul kb ((rs:B->D) e) (ring_inv kb (rs e)) = ring_1 kb`;
      ASSUME
       `ring_mul kb (ring_mul kb ((rs:B->D) e) (rs e))
                    (ring_inv kb (ring_mul kb (rs e) (rs e))) =
        ring_1 kb`];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `a:B->bool`; `nm:B->bool`;
    `nm':B->bool`; `w0:B->bool`; `kb:D ring`; `rs:B->D`;
    `ring_mul kb (ring_sub kb t ((rs:B->D) um)) (ring_inv kb (rs (e:B)))`]
   S3E_RESIDUE_SECTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET] THEN LFT_MEM_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `vn:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `vn:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(vn:B) IN w0` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(rs:B->D) (ring_add f um (ring_mul f e vn)) =
    ring_add kb (rs um) (ring_mul kb (rs e) (rs vn))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  LFT_RING_WITH
   [ASSUME `ring_mul kb ((rs:B->D) e) (ring_inv kb (rs e)) = ring_1 kb`]);;

(* An element near one is 1 modulo p and e.                                  *)
let G6S_NEAR_ONE_LINEAR = prove
 (`!(f:B ring) p e a x.
        a subring_of f /\ p IN a /\ e IN a /\ g6_near_one f p e a x
        ==> ?al be. al IN a /\ be IN a /\
                    ring_sub f x (ring_1 f) =
                    ring_add f (ring_mul f p al) (ring_mul f e be)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[g6_near_one] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `al:B` (X_CHOOSE_THEN `be:B` STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  MAP_EVERY EXISTS_TAC [`al:B`; `ring_mul f e be:B`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    LFT_MEM_TAC;
    ASM_REWRITE_TAC[] THEN LFT_RING_WITH []]);;

(* ------------------------------------------------------------------------- *)
(* One level, in the setting.                                                *)
(* ------------------------------------------------------------------------- *)

let G6S_LEVEL = prove
 (`!(r:A ring) (f:B ring) (h:A->B) pu j wj a1 a2 a12 w0 vert
    (k0:C ring) (kb:D ring) (hc:C->D) (rs:B->D) jb ea eb m n g0 d0.
        g6_point_setting (r,f) h pu (j,wj) (a1,a2,a12) w0 vert
                         (k0,kb) hc rs jb (ea,eb,m) /\
        ~(n = 0) /\ g0 IN ring_carrier kb /\ ~(g0 = ring_0 kb) /\
        (!yp. ~(dest_frag d0 yp = &0) ==> curve_place (k0,kb) hc yp) /\
        (!yp. curve_place (k0,kb) hc yp
              ==> &n * dest_frag d0 yp = curve_ord kb yp g0) /\
        (!yp. curve_place (k0,kb) hc yp /\ jb IN yp /\
              rs ea IN valuation_nonunits kb yp
              ==> ring_div kb (ring_sub kb g0 (ring_1 kb))
                              (ring_pow kb (rs ea) 2) IN yp) /\
        (!yp. curve_place (k0,kb) hc yp /\ ring_inv kb jb IN yp /\
              rs eb IN valuation_nonunits kb yp
              ==> ring_div kb (ring_sub kb g0 (ring_1 kb))
                              (ring_pow kb (rs eb) 2) IN yp)
        ==> ?l1 l1' l2 l2' g1 g1' g2 g2'.
              lift_bundle (r,f) h (j,wj) (a1,a2) (l1,l1',l2,l2') /\
              lift_triv f (h pu) j (a1,a2)
               (ring_span (r,f) h (ring_setpow f l1 n),
                ring_span (r,f) h (ring_setpow f l1' n),
                ring_span (r,f) h (ring_setpow f l2 n),
                ring_span (r,f) h (ring_setpow f l2' n))
               (g1,g1',g2,g2') /\
              (!vw. vert vw ==> l1 SUBSET vw /\ l1' SUBSET vw) /\
              g1 IN w0 /\
              ring_mul kb (rs g1) g0 = ring_1 kb /\
              (!vw. vert vw /\ ~(vw = w0)
                    ==> ring_sub f g1 (ring_1 f) IN
                        valuation_nonunits f vw)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 2 l; el 3 l] THEN
    LABEL_TAC "sup" (el 4 l) THEN LABEL_TAC "nd" (el 5 l) THEN
    LABEL_TAC "b1" (el 6 l) THEN LABEL_TAC "b2" (el 7 l)) THEN
  MP_TAC(INST [`d0:(D->bool)frag`,`d:(D->bool)frag`]
   (SPEC_ALL G6S_DIVISOR_BUNDLE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `yp:D->bool` THEN DISCH_TAC THEN
    USE_THEN "sup" (MP_TAC o SPEC `yp:D->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ASM_REWRITE_TAC[] THEN MP_TAC(SPEC_ALL G6S_LEVEL_SUPPORT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "nd" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `l1:B->bool` (X_CHOOSE_THEN `l1':B->bool`
     (X_CHOOSE_THEN `l2:B->bool` (X_CHOOSE_THEN `l2':B->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s0"))))))] THEN
  SUBGOAL_THEN `?i. n = SUC i` (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THENL
   [UNDISCH_TAC `~(n = 0)` THEN MESON_TAC[num_CASES]; ALL_TAC] THEN
  SUBGOAL_THEN `lift_datum (r,f) (h:A->B) pu (j,wj) (a1,a2,a12)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `g6_point_setting (r,f) (h:A->B) pu (j,wj) (a1,a2,a12) w0 vert
                       (k0:C ring,kb:D ring) hc rs jb (ea,eb,m)` THEN
    SIMP_TAC[g6_point_setting];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `wj:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `l1:B->bool`; `l1':B->bool`; `l2:B->bool`;
    `l2':B->bool`; `i:num`] LIFT_BUNDLE_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "s0" (fun s0 -> FIRST_ASSUM(fun sth ->
    MP_TAC(SPEC `SUC i` (MATCH_MP G6S_SECTIONS_POW (CONJ sth s0))))) THEN
  DISCH_THEN(G6S_SECTIONS_TAC "p" `um1:B` `um1':B` `um2:B` `um2':B`) THEN
  ABBREV_TAC `nn1 = ring_span (r,f) (h:A->B) (ring_setpow f l1 (SUC i))` THEN
  ABBREV_TAC
   `nn1' = ring_span (r,f) (h:A->B) (ring_setpow f l1' (SUC i))` THEN
  ABBREV_TAC `nn2 = ring_span (r,f) (h:A->B) (ring_setpow f l2 (SUC i))` THEN
  ABBREV_TAC
   `nn2' = ring_span (r,f) (h:A->B) (ring_setpow f l2' (SUC i))` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6S_CHART_PLACES_ALL) THEN
  G6S_SETUP_TAC THEN
  USE_THEN "pv" (MP_TAC o SPEC `w0:B->bool`) THEN
  REWRITE_TAC[ASSUME `(vert:(B->bool)->bool) w0`; SUBSET] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lift_bundle] o
    check (fun th ->
      can (find_term (fun t -> t = `nn1:B->bool`)) (concl th))) THEN
  SUBGOAL_THEN
   `chart_invertible (r,f) (h:A->B) a1 (nn1',nn1) /\
    chart_invertible (r,f) (h:A->B) a2 (nn2',nn2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CHART_INVERTIBLE_SWAP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv kb (g0:D) IN ring_carrier kb /\
    ~(ring_inv kb g0 = ring_0 kb) /\
    ring_mul kb (ring_inv kb g0) g0 = ring_1 kb`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; FIELD_MUL_LINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!yq. curve_place (k0:C ring,kb:D ring) hc yq
         ==> curve_ord kb yq g0 = &(SUC i) * dest_frag d0 yq /\
             curve_ord kb yq (ring_inv kb g0) =
             --(&(SUC i) * dest_frag d0 yq)`
  ASSUME_TAC THENL
   [X_GEN_TAC `yq:D->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k0:C ring`; `kb:D ring`; `hc:C->D`; `yq:D->bool`; `g0:D`]
     CURVE_ORD_INV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "nd" (MP_TAC o SPEC `yq:D->bool`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "nd" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `(!yq. curve_place (k0:C ring,kb:D ring) hc yq /\ jb IN yq /\
          (rs:B->D) ea IN valuation_nonunits kb yq
          ==> ring_div kb (ring_sub kb (ring_inv kb g0) (ring_1 kb))
                          (ring_pow kb (rs ea) 2) IN yq) /\
    (!yq. curve_place (k0:C ring,kb:D ring) hc yq /\
          ring_inv kb jb IN yq /\
          (rs:B->D) eb IN valuation_nonunits kb yq
          ==> ring_div kb (ring_sub kb (ring_inv kb g0) (ring_1 kb))
                          (ring_pow kb (rs eb) 2) IN yq)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `yq:D->bool` THEN STRIP_TAC THENL
     [MP_TAC(ISPECL
       [`k0:C ring`; `kb:D ring`; `hc:C->D`; `yq:D->bool`; `g0:D`;
        `(rs:B->D) ea`] G6S_NEAR_ONE_PLACE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "b1" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        SIMP_TAC[]];
      MP_TAC(ISPECL
       [`k0:C ring`; `kb:D ring`; `hc:C->D`; `yq:D->bool`; `g0:D`;
        `(rs:B->D) eb`] G6S_NEAR_ONE_PLACE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "b2" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        SIMP_TAC[]]];
    ALL_TAC] THEN
  MAP_EVERY (fun (a,e,nm,nm',um,cp,dv,t,vn) ->
    MP_TAC(ISPECL
     [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; a; e; nm; nm'; um;
      `w0:B->bool`; `k0:C ring`; `kb:D ring`; `hc:C->D`; `rs:B->D`; cp; dv;
      t] G6S_CHART_SECTION) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GSYM CONJ_ASSOC; INT_NEG_NEG];
      DISCH_THEN(X_CHOOSE_THEN vn STRIP_ASSUME_TAC)])
   (let cp1 =
      `\yq:D->bool. curve_place (k0:C ring,kb:D ring) hc yq /\ jb IN yq`
    and cp2 =
      `\yq:D->bool. curve_place (k0:C ring,kb:D ring) hc yq /\
                    ring_inv kb jb IN yq`
    and dvp = `\yq:D->bool. &(SUC i) * dest_frag (d0:(D->bool)frag) yq`
    and dvm =
      `\yq:D->bool. --(&(SUC i) * dest_frag (d0:(D->bool)frag) yq)` in
    [`a1:B->bool`,`ea:B`,`nn1:B->bool`,`nn1':B->bool`,`um1:B`,cp1,dvp,
     `ring_inv kb (g0:D)`,`vn1:B`;
     `a1:B->bool`,`ea:B`,`nn1':B->bool`,`nn1:B->bool`,`um1':B`,cp1,dvm,
     `g0:D`,`vn1':B`;
     `a2:B->bool`,`eb:B`,`nn2:B->bool`,`nn2':B->bool`,`um2:B`,cp2,dvp,
     `ring_inv kb (g0:D)`,`vn2:B`;
     `a2:B->bool`,`eb:B`,`nn2':B->bool`,`nn2:B->bool`,`um2':B`,cp2,dvm,
     `g0:D`,`vn2':B`]) THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [chart_invertible] th)
    with Failure _ -> ALL_TAC) THEN
  LFT_SUBMODULE_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`l1:B->bool`; `l1':B->bool`; `l2:B->bool`; `l2':B->bool`;
    `ring_add f um1 (ring_mul f ea vn1):B`;
    `ring_add f um1' (ring_mul f ea vn1'):B`;
    `ring_add f um2 (ring_mul f eb vn2):B`;
    `ring_add f um2' (ring_mul f eb vn2'):B`] THEN
  REWRITE_TAC[lift_triv;
    ASSUME `ring_span (r,f) (h:A->B) (ring_setpow f l1 (SUC i)) = nn1`;
    ASSUME `ring_span (r,f) (h:A->B) (ring_setpow f l1' (SUC i)) = nn1'`;
    ASSUME `ring_span (r,f) (h:A->B) (ring_setpow f l2 (SUC i)) = nn2`;
    ASSUME `ring_span (r,f) (h:A->B) (ring_setpow f l2' (SUC i)) = nn2'`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    LFT_MEM_TAC; LFT_MEM_TAC; LFT_MEM_TAC; LFT_MEM_TAC;
    MP_TAC(ISPECL
     [`r:A ring`; `f:B ring`; `h:A->B`; `a1:B->bool`; `nn1:B->bool`;
      `nn1':B->bool`; `w0:B->bool`; `kb:D ring`; `rs:B->D`; `(h:A->B) pu`;
      `ea:B`; `um1:B`; `um1':B`; `vn1:B`; `vn1':B`] S3E_CERTIFICATE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET] THEN MATCH_MP_TAC G6S_NEAR_ONE_LINEAR THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC G6S_NEAR_ONE_MUL THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC];
    MP_TAC(ISPECL
     [`r:A ring`; `f:B ring`; `h:A->B`; `a2:B->bool`; `nn2:B->bool`;
      `nn2':B->bool`; `w0:B->bool`; `kb:D ring`; `rs:B->D`; `(h:A->B) pu`;
      `eb:B`; `um2:B`; `um2':B`; `vn2:B`; `vn2':B`] S3E_CERTIFICATE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET] THEN MATCH_MP_TAC G6S_NEAR_ONE_LINEAR THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC G6S_NEAR_ONE_MUL THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC];
    MP_TAC(ISPECL
     [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `wj:B`; `a1:B->bool`;
      `a2:B->bool`; `a12:B->bool`; `nn1:B->bool`; `nn1':B->bool`;
      `nn2:B->bool`; `nn2':B->bool`; `w0:B->bool`; `kb:D ring`; `rs:B->D`;
      `ea:B`; `eb:B`; `m:num`; `um1:B`; `um1':B`; `um2:B`; `vn1:B`;
      `vn2:B`] S3E_OVERLAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET] THEN REPEAT CONJ_TAC THEN
      MATCH_MP_TAC G6S_NEAR_ONE_LINEAR THEN ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC];
    USE_THEN "s0"
     (MP_TAC o CONJUNCT1 o REWRITE_RULE[g6_divisor_sections]) THEN
    REWRITE_TAC[SUBSET] THEN SIMP_TAC[];
    LFT_MEM_TAC;
    ASM_REWRITE_TAC[];
    X_GEN_TAC `vw:B->bool` THEN STRIP_TAC THEN
    G6S_VERT_TAC `vw:B->bool` THEN
    MP_TAC(SPEC `vw:B->bool` (ASSUME
     `!vw. vert vw /\ ~(vw = w0)
           ==> (ea:B) IN valuation_nonunits f vw /\
               eb IN valuation_nonunits f vw`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "pv" (MP_TAC o SPEC `vw:B->bool`) THEN
    REWRITE_TAC[ASSUME `(vert:(B->bool)->bool) vw`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`f:B ring`; `(h:A->B) pu`; `ea:B`; `a1:B->bool`; `um1:B`]
     G6S_NEAR_ONE_LINEAR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `al:B` (X_CHOOSE_THEN `be:B`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `ring_sub f (ring_add f um1 (ring_mul f ea vn1)) (ring_1 f):B =
      ring_add f (ring_mul f ((h:A->B) pu) al)
                 (ring_mul f ea (ring_add f be vn1))`
    SUBST1_TAC THENL
     [LFT_RING_WITH
       [ASSUME
         `ring_sub f um1 (ring_1 f):B =
          ring_add f (ring_mul f ((h:A->B) pu) al) (ring_mul f ea be)`];
      ALL_TAC] THEN
    SUBGOAL_THEN `(al:B) IN vw /\ be IN vw /\ vn1 IN vw`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* One level on the two-chart model of X_1(M) over a base.                   *)
(* ------------------------------------------------------------------------- *)

(* The product and the one of the Igusa field are those of the Laurent       *)
(* field.                                                                    *)
let G6S_RING_OPS_X1 = prove
 (`!(kf:C ring) M.
        ring_mul (x1_function_field_c kf M) = ring_mul (laurent_field kf) /\
        ring_1 (x1_function_field_c kf M) = ring_1 (laurent_field kf)`,
  REWRITE_TAC[x1_function_field_c; QEXP_FUNCTION_FIELD_C;
              SUBFIELD_GENERATED]);;

let S3E_LEVEL = G6S_PROVE
 ( `!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) q M ea eb m n
   g0 d0.
     gauss_q_base q (k,w) (kf,pr) /\ IMAGE pr w = ring_carrier kf /\
     ring_homomorphism (rational_field,k) h /\
     ring_adic_limits (subring_generated k w)
                      (ring_of_num (subring_generated k w) q) /\
     ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
     5 <= M DIV q /\
     g6_model_elements q (k,w) (kf,pr) h M (ea,eb,m) /\ ~(n = 0) /\
     (let ig = x1_function_field_c kf M and jb = modular_jq kf
      and res = laurent_gauss_residue (k,w) (kf,pr) in
      g0 IN ring_carrier ig /\ ~(g0 = ring_0 ig) /\
      d0 IN group_carrier
             (free_abelian_group
               {yp | curve_place (kf,ig) (laurent_const kf) yp}) /\
      (!yp. curve_place (kf,ig) (laurent_const kf) yp
            ==> &n * dest_frag d0 yp = curve_ord ig yp g0) /\
      (!yp. curve_place (kf,ig) (laurent_const kf) yp /\ jb IN yp /\
            res ea IN valuation_nonunits ig yp
            ==> ring_div ig (ring_sub ig g0 (ring_1 ig))
                            (ring_pow ig (res ea) 2) IN yp) /\
      (!yp. curve_place (kf,ig) (laurent_const kf) yp /\
            ring_inv ig jb IN yp /\
            res eb IN valuation_nonunits ig yp
            ==> ring_div ig (ring_sub ig g0 (ring_1 ig))
                            (ring_pow ig (res eb) 2) IN yp))
     ==> let fk = x1_function_field_bar k h M
         and rr = subring_generated k w and jf = modular_jq k in
         let a1 = ring_carrier
                   (two_chart_chart_alg (rr,fk) (laurent_const k) {jf})
         and a2 = ring_carrier
                   (two_chart_chart_alg (rr,fk) (laurent_const k)
                     {ring_inv fk jf})
         and w0 = laurent_gauss_ring (k,w) fk in
         ?l1 l1' l2 l2' g1 g1' g2 g2'.
           lift_bundle (rr,fk) (laurent_const k) (jf,ring_inv fk jf)
             (a1,a2) (l1,l1',l2,l2') /\
           lift_triv fk (laurent_const k (ring_of_num k q)) jf (a1,a2)
            (ring_span (rr,fk) (laurent_const k) (ring_setpow fk l1 n),
             ring_span (rr,fk) (laurent_const k) (ring_setpow fk l1' n),
             ring_span (rr,fk) (laurent_const k) (ring_setpow fk l2 n),
             ring_span (rr,fk) (laurent_const k) (ring_setpow fk l2' n))
            (g1,g1',g2,g2') /\
           (!vw. vertical_valuation (k,w) fk jf vw
                 ==> l1 SUBSET vw /\ l1' SUBSET vw) /\
           g1 IN w0 /\
           ring_mul (laurent_field kf)
             (laurent_gauss_residue (k,w) (kf,pr) g1) g0 =
           ring_1 (laurent_field kf) /\
           (!vw. vertical_valuation (k,w) fk jf vw /\ ~(vw = w0)
                 ==> ring_sub fk g1 (ring_1 fk) IN
                     valuation_nonunits fk vw)`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL G6S_X1_SETTING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `!yp. ~(dest_frag d0 yp = &0)
         ==> curve_place (kf,x1_function_field_c (kf:C ring) M)
                         (laurent_const kf) yp`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `d0 IN group_carrier
             (free_abelian_group
               {yp | curve_place (kf,x1_function_field_c (kf:C ring) M)
                                 (laurent_const kf) yp})` THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; frag_support; SUBSET] THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC_ALL o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] G6S_LEVEL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED;
              ISPECL [`kf:C ring`; `M:num`] G6S_RING_OPS_X1] THEN
  DISCH_THEN ACCEPT_TAC);;

the_interface := mg_g6_s3_level_saved_interface;;
type_invention_error := mg_g6_s3_level_saved_tie;;
