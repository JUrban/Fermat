(* ========================================================================= *)
(* Hecke degeneracy maps on base changes of the full modular function field. *)
(* Let l be a field with a ring homomorphism h from the rationals. The field *)
(* x0_function_field_full rational_field n is generated over the rationals   *)
(* by the q-expansions j(q^d) for d dividing n, and its base change to l is  *)
(* x0_function_field_full l n (X0_FUNCTION_FIELD_FULL_BASE_CHANGE). The two  *)
(* degeneracy maps from level n to level n * m are the inclusion             *)
(* hecke_alpha_bar and the q-expansion by m, hecke_beta_bar, which sends     *)
(* j(q^d) to j(q^(m d)). The arithmetic Galois action of a ring automorphism *)
(* sg of l is laurent_coeffmap (l,l) sg, as in modcurve_galdescent.ml; both  *)
(* maps commute with it, and hecke_beta_bar commutes with the coefficient    *)
(* embedding laurent_coeffmap (rational_field,l) h.                          *)
(* ========================================================================= *)

needs "Multivariate/transcendentals.ml";;
needs "FLT/modcurve_phi.ml";;

(* ------------------------------------------------------------------------- *)
(* The degeneracy map alpha from level n to level n * m: the inclusion.      *)
(* ------------------------------------------------------------------------- *)

let hecke_alpha_bar = new_definition
 `hecke_alpha_bar (l:B ring) (n:num) (m:num)
    (x:((1->num)->B)#((1->num)->B)->bool) = x`;;

(* ------------------------------------------------------------------------- *)
(* The degeneracy map beta from level n to level n * m: the q-expansion by m *)
(* (a ring homomorphism of the Laurent field,                                *)
(* RING_HOMOMORPHISM_LAURENT_QEXPAND).                                       *)
(* ------------------------------------------------------------------------- *)

let hecke_beta_bar = new_definition
 `hecke_beta_bar (l:B ring) (n:num) (m:num)
    (x:((1->num)->B)#((1->num)->B)->bool) = laurent_qexpand l m x`;;

(* ------------------------------------------------------------------------- *)
(* The inclusion maps the base change of level n into that of level n * m.   *)
(* ------------------------------------------------------------------------- *)

let HECKE_ALPHA_BAR_IN = prove
 (`!(l:B ring) (h:real->B) n m x.
        field l /\ ring_homomorphism(rational_field,l) h /\
        x IN ring_carrier(laurent_base_change (rational_field,l) h
                           (x0_function_field_full rational_field n))
        ==> hecke_alpha_bar l n m x IN
            ring_carrier(laurent_base_change (rational_field,l) h
                          (x0_function_field_full rational_field (n * m)))`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD;
               hecke_alpha_bar] THEN
  REWRITE_TAC[x0_function_field_full] THEN
  MATCH_MP_TAC(SET_RULE `(a:D->bool) SUBSET b ==> x IN a ==> x IN b`) THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
  MATCH_MP_TAC(SET_RULE
   `(b:D->bool) SUBSET c ==> a UNION b SUBSET a UNION c`) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[DIVIDES_RMUL]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion by m maps the base change of level n into that of level n *)
(* * m.                                                                      *)
(* ------------------------------------------------------------------------- *)

let HECKE_BETA_BAR_IN = prove
 (`!(l:B ring) (h:real->B) n m x.
        field l /\ ring_homomorphism(rational_field,l) h /\ ~(m = 0) /\
        x IN ring_carrier(laurent_base_change (rational_field,l) h
                           (x0_function_field_full rational_field n))
        ==> hecke_beta_bar l n m x IN
            ring_carrier(laurent_base_change (rational_field,l) h
                          (x0_function_field_full rational_field (n * m)))`,
  let lemma = prove
   (`!(L:C ring) f s t.
        field L /\ ring_monomorphism(L,L) f /\
        IMAGE f (ring_carrier L INTER s) SUBSET t
        ==> IMAGE f (ring_carrier(subfield_generated L s)) SUBSET
            ring_carrier(subfield_generated L t)`,
    REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
     [SUBFIELD_GENERATED_RESTRICT] THEN
    MP_TAC(ISPECL [`L:C ring`; `L:C ring`; `f:C->C`;
                   `ring_carrier L INTER (s:C->bool)`]
      SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[INTER_SUBSET; FIELD_SUBFIELD_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER] THEN
    X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_monomorphism]) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_MESON_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o
        REWRITE_RULE[SUBSET; FORALL_IN_IMAGE; IN_INTER]) THEN
      ASM_REWRITE_TAC[]]) in
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD;
               hecke_beta_bar] THEN
  SUBGOAL_THEN `field(laurent_field(l:B ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `m:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(laurent_field(l:B ring),laurent_field l)
                  (laurent_qexpand l m)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field(l:B ring)`; `laurent_field(l:B ring)`;
                   `laurent_qexpand (l:B ring) m`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1(laurent_field(l:B ring))`) THEN
    ASM_SMT_TAC[RING_1; RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  REWRITE_TAC[x0_function_field_full] THEN
  MATCH_MP_TAC(SET_RULE
   `IMAGE (f:D->E) a SUBSET b ==> x IN a ==> f x IN b`) THEN
  REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(SET_RULE
   `IMAGE (f:D->E) b SUBSET t /\ IMAGE f c SUBSET t
    ==> IMAGE f (s INTER (b UNION c)) SUBSET t`) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST] THEN
    MATCH_MP_TAC(SET_RULE `(x:D) IN s ==> x IN s UNION t`) THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND; MODULAR_JQ] THEN
    MATCH_MP_TAC(SET_RULE `(x:D) IN t ==> x IN s UNION t`) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `m * d:num` THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN
    UNDISCH_TAC `(d:num) divides n` THEN CONV_TAC NUMBER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* Beta commutes with the coefficient embedding of the rational Laurent      *)
(* field.                                                                    *)
(* ------------------------------------------------------------------------- *)

let HECKE_BETA_BAR_COEFFEMB = prove
 (`!(l:B ring) (h:real->B) n m x.
        field l /\ ring_homomorphism(rational_field,l) h /\ ~(m = 0) /\
        x IN ring_carrier(x0_function_field_full rational_field n)
        ==> hecke_beta_bar l n m (laurent_coeffmap (rational_field,l) h x) =
            laurent_coeffmap (rational_field,l) h
              (laurent_qexpand rational_field m x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_beta_bar] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC LAURENT_COEFFEMB_QEXPAND THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `x IN ring_carrier(x0_function_field_full rational_field n)` THEN
  REWRITE_TAC[x0_function_field_full] THEN
  MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Beta commutes with the arithmetic Galois action.                          *)
(* ------------------------------------------------------------------------- *)

let ARITHMETIC_GALOIS_SMUL_HECKE_BETA_BAR = prove
 (`!(l:B ring) (h:real->B) n m sg x.
        field l /\ ring_homomorphism(rational_field,l) h /\ ~(m = 0) /\
        ring_automorphism l sg /\
        x IN ring_carrier(laurent_base_change (rational_field,l) h
                           (x0_function_field_full rational_field n))
        ==> laurent_coeffmap (l,l) sg (hecke_beta_bar l n m x) =
            hecke_beta_bar l n m (laurent_coeffmap (l,l) sg x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_beta_bar] THEN
  MATCH_MP_TAC LAURENT_COEFFMAP_QEXPAND THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ring_automorphism (l:B ring) sg` THEN
    SIMP_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    UNDISCH_TAC
     `x IN ring_carrier(laurent_base_change (rational_field,l) (h:real->B)
                         (x0_function_field_full rational_field n))` THEN
    REWRITE_TAC[laurent_base_change] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* Alpha commutes with the arithmetic Galois action.                         *)
(* ------------------------------------------------------------------------- *)

let ARITHMETIC_GALOIS_SMUL_HECKE_ALPHA_BAR = prove
 (`!(l:B ring) n m (sg:B->B) x.
        laurent_coeffmap (l,l) sg (hecke_alpha_bar l n m x) =
        hecke_alpha_bar l n m (laurent_coeffmap (l,l) sg x)`,
  REWRITE_TAC[hecke_alpha_bar]);;
