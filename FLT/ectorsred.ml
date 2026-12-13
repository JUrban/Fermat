(* ========================================================================= *)
(* Reduction of torsion points of Weierstrass curves over valuation rings:  *)
(* the characteristic-2 3-torsion lemma behind the equivariant torsion      *)
(* reduction.                                                               *)
(* ========================================================================= *)

needs "ANT/valuation_ring.ml";;
needs "Elliptic/tatemod.ml";;

(* ------------------------------------------------------------------------- *)
(* On y^2 + t x y = x^3 + t^5 over a field of characteristic 2, with t a     *)
(* nonzero nonunit of the valuation subring v, a point of order dividing 3   *)
(* gives t = u * mu^8 with u a unit of v.                                    *)
(* ------------------------------------------------------------------------- *)

let EC_CHAR2_TORSION3_UNIT_MUL_POW8 =
  let UCF_PSI3_ALG = prove
   (`!f t x0 y0 l:A.
       field f /\ ring_of_num f 2 = ring_0 f /\
       t IN ring_carrier f /\ x0 IN ring_carrier f /\ y0 IN ring_carrier f /\
       l IN ring_carrier f /\
       ring_mul f l
         (ring_add f (ring_mul f (ring_of_num f 2) y0)
                     (ring_add f (ring_mul f t x0) (ring_0 f))) =
       ring_sub f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x0 2))
            (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f (ring_0 f)
              x0))
                        (ring_0 f)))
         (ring_mul f t y0) /\
       ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f t l))
                  (ring_add f (ring_0 f) (ring_add f x0 x0)) = x0 /\
       ring_add f (ring_pow f y0 2)
         (ring_add f (ring_mul f t (ring_mul f x0 y0)) (ring_mul f (ring_0 f)
           y0)) =
       ring_add f (ring_pow f x0 3)
         (ring_add f (ring_mul f (ring_0 f) (ring_pow f x0 2))
                     (ring_add f (ring_mul f (ring_0 f) x0) (ring_pow f t 5)))
       ==> ring_add f (ring_add f (ring_pow f x0 4)
                                  (ring_mul f (ring_pow f t 2) (ring_pow f x0
                                    3)))
                      (ring_pow f t 7) = ring_0 f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_add f (ring_add f (ring_add f
            (ring_mul f (ring_of_num f 3) (ring_pow f x0 4))
            (ring_mul f (ring_pow f t 2) (ring_pow f x0 3)))
            (ring_mul f (ring_of_num f 12) (ring_mul f (ring_pow f t 5) x0)))
            (ring_pow f t 7) = ring_0 (f:A ring)` MP_TAC THENL
     [MP_TAC(RING_RULE
       `ring_add f (ring_pow f y0 2)
         (ring_add f (ring_mul f t (ring_mul f x0 y0)) (ring_mul f (ring_0 f)
           y0)) =
       ring_add f (ring_pow f x0 3)
         (ring_add f (ring_mul f (ring_0 f) (ring_pow f x0 2))
                     (ring_add f (ring_mul f (ring_0 f) x0) (ring_pow f t 5)))
                       /\
      ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f t l))
                  (ring_add f (ring_0 f) (ring_add f x0 x0)) = x0 /\
      ring_mul f l
         (ring_add f (ring_mul f (ring_of_num f 2) y0)
                     (ring_add f (ring_mul f t x0) (ring_0 f))) =
       ring_sub f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x0 2))
            (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f (ring_0 f)
              x0))
                        (ring_0 f)))
         (ring_mul f t y0) ==>
        ring_add f (ring_add f (ring_add f
            (ring_mul f (ring_of_num f 3) (ring_pow f x0 4))
            (ring_mul f (ring_pow f t 2) (ring_pow f x0 3)))
            (ring_mul f (ring_of_num f 12) (ring_mul f (ring_pow f t 5) x0)))
            (ring_pow f t 7) = ring_0 (f:A ring)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(RING_RULE
     `ring_add f (ring_add f (ring_pow f x0 4)
                                  (ring_mul f (ring_pow f t 2) (ring_pow f x0
                                    3)))
                      (ring_pow f (t:A) 7) =
      ring_sub f (ring_add f (ring_add f (ring_add f
            (ring_mul f (ring_of_num f 3) (ring_pow f x0 4))
            (ring_mul f (ring_pow f t 2) (ring_pow f x0 3)))
            (ring_mul f (ring_of_num f 12) (ring_mul f (ring_pow f t 5) x0)))
            (ring_pow f t 7))
       (ring_mul f (ring_of_num f 2) (ring_add f (ring_pow f x0 4)
            (ring_mul f (ring_of_num f 6) (ring_mul f (ring_pow f t 5)
              x0))))`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC); in
  let UCF_PSI3 = prove
   (`!f t x0 y0:A.
       field f /\ ring_char f = 2 /\ t IN ring_carrier f /\ ~(t = ring_0 f) /\
       SOME(x0,y0) IN ec_tors(f,t,ring_0 f,ring_0 f,ring_0 f,ring_pow f t 5) 3
       ==> x0 IN ring_carrier f /\ y0 IN ring_carrier f /\ ~(x0 = ring_0 f) /\
           ring_add f (ring_pow f y0 2) (ring_mul f t (ring_mul f x0 y0)) =
           ring_add f (ring_pow f x0 3) (ring_pow f t 5) /\
           ring_add f (ring_add f (ring_pow f x0 4)
                                  (ring_mul f (ring_pow f t 2) (ring_pow f x0
                                    3)))
                      (ring_pow f t 7) = ring_0 f`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN
    SUBGOAL_THEN `ring_of_num f 2 = ring_0 (f:A ring)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `!y:A. y IN ring_carrier f ==> ring_add f y y = ring_0 f`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(RING_RULE `ring_add f y y = ring_mul f (ring_of_num f 2) (y:A)`)
        THEN
      ASM_SIMP_TAC[RING_MUL_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a b:A. a IN ring_carrier f /\ b IN ring_carrier f /\
                          ~(b = ring_0 f) ==> ring_mul f (ring_div f a b) b = a`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_RID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `t:A`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
                   `ring_pow f t 5:A`] EC_GROUP) THEN
    ASM_SIMP_TAC[RING_0; RING_POW] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ec_add(f,t,ring_0 f,ring_0 f,ring_0 f,ring_pow f t 5) (SOME(x0:A,y0:A))
       (ec_add(f,t,ring_0 f,ring_0 f,ring_0 f,ring_pow f t 5) (SOME(x0,y0))
          (SOME(x0,y0))) = NONE`
    MP_TAC THENL
     [UNDISCH_TAC `group_pow (ec_group(f,t,ring_0 f,ring_0 f,ring_0 f,
                     ring_pow f t 5)) (SOME(x0:A,y0:A)) 3 = NONE` THEN
      ASM_REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; group_pow] THEN
      REWRITE_TAC[ec_add];
      ALL_TAC] THEN
    REWRITE_TAC[ec_add] THEN
    COND_CASES_TAC THENL
     [REWRITE_TAC[ec_add] THEN MESON_TAC[option_DISTINCT]; ALL_TAC] THEN
    SUBGOAL_THEN `~(x0 = ring_0 (f:A ring))` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_0];
      ALL_TAC] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[ec_add] THEN
    COND_CASES_TAC THENL
     [ALL_TAC;
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN SMT_TAC[option_DISTINCT]] THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (K ALL_TAC)) THEN
    FIRST_ASSUM(fun th ->
      let tm = find_term (fun u ->
        try fst(dest_const(fst(strip_comb u))) = "ring_div" &&
            length(snd(strip_comb u)) = 3
        with Failure _ -> false) (lhs(concl th)) in
      MP_TAC(ISPECL [`f:A ring`; `t:A`; `x0:A`; `y0:A`; tm] UCF_PSI3_ALG)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [REWRITE_TAC[ring_div] THEN RING_CARRIER_TAC THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
         [RING_CARRIER_TAC THEN ASM_REWRITE_TAC[];
          RING_CARRIER_TAC THEN ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL;
                       RING_0; FIELD_MUL_EQ_0]]];
      DISCH_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(RING_RULE
     `ring_add f (ring_pow f y0 2)
         (ring_add f (ring_mul f t (ring_mul f x0 y0)) (ring_mul f (ring_0 f)
           y0)) =
       ring_add f (ring_pow f x0 3)
         (ring_add f (ring_mul f (ring_0 f) (ring_pow f x0 2))
                     (ring_add f (ring_mul f (ring_0 f) x0) (ring_pow f t 5)))
      ==> ring_add f (ring_pow f y0 2) (ring_mul f t (ring_mul f x0 y0)) =
          ring_add f (ring_pow f x0 3) (ring_pow f (t:A) 5)`) THEN
    ASM_REWRITE_TAC[]); in
  let UCF_VAL_Z = prove
   (`!f v t z:A.
       valuation_subring f v /\ t IN v /\ ~(ring_inv f t IN v) /\
       z IN ring_carrier f /\ ~(z = ring_0 f) /\
       ring_pow f z 4 = ring_add f (ring_mul f t z) t
       ==> z IN v /\ ~(ring_inv f z IN v)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[valuation_subring] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:A) IN ring_carrier f` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_inv f z IN (v:A->bool))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(ring_inv f t IN (v:A->bool))` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_inv f (t:A) =
        ring_add f (ring_pow f (ring_inv f z) 3) (ring_pow f (ring_inv f z) 4)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_RINV_UNIQUE THEN
        ASM_SIMP_TAC[RING_ADD; RING_POW; RING_INV] THEN
        MP_TAC(ISPECL [`f:A ring`; `z:A`] FIELD_MUL_LINV) THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`f:A ring`; `z:A`] RING_INV) THEN ASM_REWRITE_TAC[] THEN
        SPEC_TAC(`ring_inv f z:A`,`w:A`) THEN GEN_TAC THEN REPEAT DISCH_TAC THEN
        MP_TAC(RING_RULE
         `ring_pow f z 4 = ring_add f (ring_mul f t z) t /\
          ring_mul f w z = ring_1 f
          ==> ring_mul f t (ring_add f (ring_pow f w 3) (ring_pow f w 4)) =
              ring_1 (f:A ring)`) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_POW]];
      ALL_TAC] THEN
    ASM_MESON_TAC[]); in
  let UCF_VAL_ETA = prove
   (`!f v z e:A.
       valuation_subring f v /\ z IN v /\ e IN ring_carrier f /\
       ring_add f (ring_add f (ring_pow f e 2) (ring_mul f z e)) (ring_1 f) =
       ring_0 f
       ==> ~(e = ring_0 f) /\ e IN v /\ ring_inv f e IN v`,
    REPEAT GEN_TAC THEN REWRITE_TAC[valuation_subring] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:A) IN ring_carrier f` ASSUME_TAC THENL
     [ASM_MESON_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `~(e = ring_0 (f:A ring))` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(RING_RULE
       `ring_add f (ring_add f (ring_pow f (ring_0 f) 2)
          (ring_mul f z (ring_0 f))) (ring_1 f) = ring_0 f
        ==> ring_1 f = ring_0 (f:A ring)`) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[field];
      ALL_TAC] THEN
    SUBGOAL_THEN `(e:A) IN v \/ ring_inv f e IN v` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `e:A`] FIELD_MUL_LINV) THEN ASM_REWRITE_TAC[]
      THEN
    MP_TAC(ISPECL [`f:A ring`; `e:A`] RING_INV) THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_inv f e:A`,`w:A`) THEN GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(e:A) IN v` ASSUME_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(RING_RULE
       `ring_add f (ring_add f (ring_pow f e 2) (ring_mul f z e)) (ring_1 f) =
        ring_0 f /\ ring_mul f w e = ring_1 f
        ==> e = ring_neg f (ring_add f z (w:A))`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[IN_SUBRING_NEG; IN_SUBRING_ADD];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(RING_RULE
     `ring_add f (ring_add f (ring_pow f e 2) (ring_mul f z e)) (ring_1 f) =
      ring_0 f /\ ring_mul f w e = ring_1 f
      ==> w = ring_neg f (ring_add f e (z:A))`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_NEG; IN_SUBRING_ADD]); in
  let UCF_VAL_ONEADD = prove
   (`!f v z:A.
       valuation_subring f v /\ z IN v /\ ~(z = ring_0 f) /\
       ~(ring_inv f z IN v)
       ==> ring_inv f (ring_add f (ring_1 f) z) IN v`,
    REPEAT GEN_TAC THEN REWRITE_TAC[valuation_subring] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:A) IN ring_carrier f` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    ABBREV_TAC `s = ring_add f (ring_1 f) (z:A)` THEN
    SUBGOAL_THEN `(s:A) IN ring_carrier f /\ s IN v` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN
      ASM_SIMP_TAC[RING_ADD; RING_1; IN_SUBRING_ADD; IN_SUBRING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(s = ring_0 (f:A ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(ring_inv f z IN (v:A->bool))` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_inv f (z:A) = z` (fun th -> ASM_REWRITE_TAC[th]) THEN
      MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(RING_RULE `ring_add f (ring_1 f) z = s /\ s = ring_0 f
                        ==> ring_mul f z z = ring_1 (f:A ring)`) THEN
      ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `s:A`] FIELD_MUL_LINV) THEN
    MP_TAC(ISPECL [`f:A ring`; `z:A`] FIELD_MUL_LINV) THEN
    MP_TAC(ISPECL [`f:A ring`; `s:A`] RING_INV) THEN
    MP_TAC(ISPECL [`f:A ring`; `z:A`] RING_INV) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(ring_inv f z IN (v:A->bool))` THEN
    SPEC_TAC(`ring_inv f z:A`,`u:A`) THEN SPEC_TAC(`ring_inv f s:A`,`w:A`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `~(ring_mul f z w = ring_0 (f:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN DISCH_TAC THEN
      UNDISCH_TAC `ring_mul f w s = ring_1 (f:A ring)` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO] THEN ASM_MESON_TAC[field];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul f z w IN v \/ ring_inv f (ring_mul f z w) IN (v:A->bool)`
    MP_TAC THENL [ASM_MESON_TAC[RING_MUL]; ALL_TAC] THEN
    STRIP_TAC THENL
     [MP_TAC(RING_RULE `ring_add f (ring_1 f) z = s /\ ring_mul f w s = ring_1 f
                       ==> w = ring_sub f (ring_1 f) (ring_mul f z (w:A))`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_1];
      UNDISCH_TAC `~(u IN (v:A->bool))` THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      MP_TAC(ISPECL [`f:A ring`; `ring_mul f z w:A`] FIELD_MUL_LINV) THEN
      MP_TAC(ISPECL [`f:A ring`; `ring_mul f z w:A`] RING_INV) THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      UNDISCH_TAC `ring_inv f (ring_mul f z w) IN (v:A->bool)` THEN
      SPEC_TAC(`ring_inv f (ring_mul f z w):A`,`q:A`) THEN
      REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
      MP_TAC(RING_RULE
       `ring_add f (ring_1 f) z = s /\ ring_mul f w s = ring_1 f /\
        ring_mul f u z = ring_1 f /\ ring_mul f q (ring_mul f z w) = ring_1 f
        ==> u = ring_sub f q (ring_1 (f:A ring))`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_1]]); in
  prove
  (`!f v t x0 y0:A.
     field f /\ ring_char f = 2 /\ valuation_subring f v /\
     t IN v /\ ~(t = ring_0 f) /\ ~(ring_inv f t IN v) /\
     SOME(x0,y0) IN
     ec_tors(f,t,ring_0 f,ring_0 f,ring_0 f,ring_pow f t 5) 3
     ==> ?mu u. mu IN ring_carrier f /\
                u IN v /\ ~(u = ring_0 f) /\ ring_inv f u IN v /\
                t = ring_mul f u (ring_pow f mu 8)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    SUBGOAL_THEN `(t:A) IN ring_carrier f` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `t:A`; `x0:A`; `y0:A`] UCF_PSI3) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!y:A. y IN ring_carrier f ==> ring_add f y y = ring_0 f`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_of_num f 2 = ring_0 (f:A ring)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(RING_RULE `ring_add f y y = ring_mul f (ring_of_num f 2) (y:A)`)
        THEN
      ASM_SIMP_TAC[RING_MUL_LZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `x0:A`] FIELD_MUL_LINV) THEN
    MP_TAC(ISPECL [`f:A ring`; `x0:A`] RING_INV) THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_inv f x0:A`,`r:A`) THEN GEN_TAC THEN REPEAT DISCH_TAC THEN
    ABBREV_TAC `z = ring_mul f (ring_pow f t 2) (r:A)` THEN
    ABBREV_TAC `e = ring_mul f (ring_mul f t y0) (ring_pow f (r:A) 2)` THEN
    SUBGOAL_THEN `(z:A) IN ring_carrier f /\ (e:A) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["z"; "e"] THEN CONJ_TAC THEN
      RING_CARRIER_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow f z 4 = ring_add f (ring_mul f t z) (t:A)`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `ring_add f (ring_mul f t z) (t:A)` (ASSUME
       `!y:A. y IN ring_carrier f ==> ring_add f y y = ring_0 f`)) THEN
      ANTS_TAC THENL [RING_CARRIER_TAC THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      MP_TAC(RING_RULE
       `ring_add f (ring_add f (ring_pow f x0 4)
          (ring_mul f (ring_pow f t 2) (ring_pow f x0 3))) (ring_pow f t 7) =
        ring_0 f /\
        ring_mul f r x0 = ring_1 f /\
        ring_mul f (ring_pow f t 2) r = z
        ==> ring_add f (ring_pow f z 4) (ring_add f (ring_mul f t z) t) =
          ring_0 (f:A ring)`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(RING_RULE
       `ring_pow f z 4 =
        ring_sub f (ring_add f (ring_add f (ring_pow f z 4) (ring_add f
          (ring_mul f t z) t))
                              (ring_add f (ring_mul f t z) t))
                   (ring_add f (ring_add f (ring_mul f t z) t) (ring_add f
                     (ring_mul f t z) t):A)`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_ADD_LZERO; RING_SUB_RZERO; RING_ADD; RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add f (ring_add f (ring_pow f e 2) (ring_mul f z e)) (ring_1 f) =
      ring_0 (f:A ring)`
    ASSUME_TAC THENL
     [MP_TAC(RING_RULE
       `ring_add f (ring_add f (ring_pow f x0 4)
          (ring_mul f (ring_pow f t 2) (ring_pow f x0 3))) (ring_pow f t 7) =
        ring_0 f /\
        ring_add f (ring_pow f y0 2) (ring_mul f t (ring_mul f x0 y0)) =
        ring_add f (ring_pow f x0 3) (ring_pow f t 5) /\
        ring_mul f r x0 = ring_1 f /\
        ring_mul f (ring_pow f t 2) r = z /\
        ring_mul f (ring_mul f t y0) (ring_pow f r 2) = e
        ==> ring_add f (ring_add f (ring_pow f e 2) (ring_mul f z e))
              (ring_1 f) = ring_0 (f:A ring)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(z = ring_0 (f:A ring))` ASSUME_TAC THENL
     [MP_TAC(RING_RULE
       `ring_pow f z 4 = ring_add f (ring_mul f t z) t /\ z = ring_0 f
        ==> t = ring_0 (f:A ring)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `v:A->bool`; `t:A`; `z:A`] UCF_VAL_Z) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `v:A->bool`; `z:A`; `e:A`] UCF_VAL_ETA) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `v:A->bool`; `z:A`] UCF_VAL_ONEADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(ring_add f (ring_1 f) z = ring_0 (f:A ring))` ASSUME_TAC
      THENL
     [DISCH_TAC THEN
      MP_TAC(RING_RULE
       `ring_pow f z 4 = ring_add f (ring_mul f t z) t /\
        ring_add f (ring_1 f) z = ring_0 f ==> ring_1 f = ring_0 (f:A ring)`)
          THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[field];
      ALL_TAC] THEN
    EXISTS_TAC `ring_add f e (ring_1 f):A` THEN
    EXISTS_TAC `ring_mul f (ring_inv f (ring_add f (ring_1 f) z))
                           (ring_pow f (ring_inv f e) 4):A` THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_add f (ring_1 f) z:A`] FIELD_MUL_LINV) THEN
    MP_TAC(ISPECL [`f:A ring`; `e:A`] FIELD_MUL_LINV) THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_add f (ring_1 f) z:A`] RING_INV) THEN
    MP_TAC(ISPECL [`f:A ring`; `e:A`] RING_INV) THEN
    ASM_SIMP_TAC[RING_ADD; RING_1] THEN
    UNDISCH_TAC `ring_inv f (ring_add f (ring_1 f) z) IN (v:A->bool)` THEN
    UNDISCH_TAC `ring_inv f e IN (v:A->bool)` THEN
    SPEC_TAC(`ring_inv f (ring_add f (ring_1 f) z):A`,`a:A`) THEN
    SPEC_TAC(`ring_inv f e:A`,`b:A`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `ring_pow f (ring_add f e (ring_1 f)) 2 = ring_mul f z (e:A)`
    ASSUME_TAC THENL
     [MP_TAC(MP (ISPEC `e:A` (ASSUME
       `!y:A. y IN ring_carrier f ==> ring_add f y y = ring_0 f`))
       (ASSUME `(e:A) IN ring_carrier f`)) THEN
      DISCH_TAC THEN
      MP_TAC(ISPEC `ring_mul f z e:A` (ASSUME
       `!y:A. y IN ring_carrier f ==> ring_add f y y = ring_0 f`)) THEN
      ANTS_TAC THENL [RING_CARRIER_TAC THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      MP_TAC(RING_RULE
       `ring_add f (ring_add f (ring_pow f e 2) (ring_mul f z e)) (ring_1 f) =
        ring_0 f /\ ring_add f e e = ring_0 f /\
        ring_add f (ring_mul f z e) (ring_mul f z e) = ring_0 f
        ==> ring_pow f (ring_add f e (ring_1 f)) 2 = ring_mul f z (e:A)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW];
      DISCH_TAC THEN
      MP_TAC(RING_RULE
       `ring_mul f a (ring_add f (ring_1 f) z) = ring_1 f /\
        ring_mul f b e = ring_1 f /\
        ring_mul f a (ring_pow f b 4) = ring_0 f
        ==> ring_1 f = ring_0 (f:A ring)`) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[field];
      SUBGOAL_THEN
       `ring_inv f (ring_mul f a (ring_pow f b 4)) =
        ring_mul f (ring_add f (ring_1 f) z) (ring_pow f e 4):A`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_RINV_UNIQUE THEN
        REPEAT CONJ_TAC THENL
         [RING_CARRIER_TAC THEN ASM_REWRITE_TAC[];
          RING_CARRIER_TAC THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MP_TAC(RING_RULE
         `ring_mul f a (ring_add f (ring_1 f) z) = ring_1 f /\
          ring_mul f b e = ring_1 f
          ==> ring_mul f (ring_mul f a (ring_pow f b 4))
                (ring_mul f (ring_add f (ring_1 f) z) (ring_pow f e 4)) =
              ring_1 (f:A ring)`) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW; IN_SUBRING_ADD;
                     IN_SUBRING_1]];
      MP_TAC(RING_RULE
       `ring_pow f (ring_add f e (ring_1 f)) 2 = ring_mul f z e /\
        ring_pow f z 4 = ring_add f (ring_mul f t z) t /\
        ring_mul f a (ring_add f (ring_1 f) z) = ring_1 f /\
        ring_mul f b e = ring_1 f
        ==> t = ring_mul f (ring_mul f a (ring_pow f b 4))
                  (ring_pow f (ring_add f e (ring_1 f)) 8):A`) THEN
      ASM_REWRITE_TAC[]]);;
