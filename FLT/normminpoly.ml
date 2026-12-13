(* ========================================================================= *)
(* Norms by minimal polynomials and fixed vectors of semilinear Galois       *)
(* actions. For a finite extension (k,l) and x of degree [l:k], the norm     *)
(* of c - x is the minimal polynomial of x at c                              *)
(* (ALGEBRA_NORM_SUB_MINIMAL_POLYNOMIAL); a family a, b with                 *)
(* sum a(f) * s(b(f)) = delta(s,I) on the Galois group                       *)
(* (GALOIS_GROUP_DELTA_FAMILY); and a module over l with a semilinear        *)
(* Galois action is spanned by its fixed vectors                             *)
(* (MODULE_SPAN_SEMILINEAR_FIXED_POINTS).                                    *)
(* ========================================================================= *)

needs "Library/fieldtheory.ml";;
needs "Library/modules.ml";;
needs "Library/galois.ml";;

(* ------------------------------------------------------------------------- *)
(* The norm of c - x for an element x of degree [l:k] is the value at        *)
(* c of the minimal polynomial of x (the general form of                     *)
(* NUMBER_FIELD_NORM_SUB_MINIMAL_POLYNOMIAL in ANT/numfield.ml).             *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_NORM_SUB_MINIMAL_POLYNOMIAL = prove
 (`!(h:A->B) k l x c.
        finite_extension(k,l) h /\ x IN ring_carrier l /\
        c IN ring_carrier k /\
        poly_deg k (minimal_polynomial (k,l) h x) = extension_degree (k,l) h
        ==> algebra_norm (k,l) h (ring_sub l (h c) x) =
            poly_eval k (minimal_polynomial (k,l) h x) c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `g:num->B` o MATCH_MP FINITE_EXTENSION_FREE_BASIS)
    THEN
  SUBGOAL_THEN `algebraic_over (k,l) (h:A->B) x` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
    REWRITE_TAC[algebraic_extension] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
     `extension_degree (k,l) (h:A->B)`; `g:num->B`; `c:A`; `x:B`]
     ALGEBRA_NORM_SUB_CHARPOLY) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[field_extension; ring_monomorphism];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
     `extension_degree (k,l) (h:A->B)`; `g:num->B`; `x:B`]
     FIELD_CHARPOLY_MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `extension_degree
     (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l)
     (I:B->B) = 1`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `I:B->B`; `k:A ring`;
      `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `l:B ring`] EXTENSION_DEGREE_TOWER_LAW) THEN
    ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION;
                 FIELD_EXTENSION_SUBFIELD_GENERATED; I_O_ID] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      EXTENSION_DEGREE_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `(m:num) = m * d <=> m * 1 = m * d`;
                EQ_MULT_LCANCEL] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
    MINIMAL_POLYNOMIAL) THEN
  ASM_SIMP_TAC[POLY_POW_ALT; RING_POW_1]);;

(* ------------------------------------------------------------------------- *)
(* For a finite extension (k,l) there are a, b on the Galois group with      *)
(* sum over f of a(f) * s(b(f)) = 1 if s = I, else 0, for every s in the     *)
(* Galois group (by Dedekind independence, a non-zero maximal minor of the   *)
(* array s(x) and solving a linear system).                                  *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_DELTA_FAMILY = prove
 (`!(h:A->B) k l.
        finite_extension(k,l) h
        ==> ?a b. (!f. f IN group_carrier(galois_group(k,l) h)
                       ==> a f IN ring_carrier l /\ b f IN ring_carrier l) /\
                  !s. s IN group_carrier(galois_group(k,l) h)
                      ==> ring_sum l (group_carrier(galois_group(k,l) h))
                            (\f. ring_mul l (a f) (s (b f))) =
                          if s = I then ring_1 l else ring_0 l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_GALOIS_GROUP) THEN
  SUBGOAL_THEN
   `!f x. f IN group_carrier(galois_group(k,l) (h:A->B)) /\
          x IN ring_carrier l ==> f x IN ring_carrier l`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GALOIS_GROUP] THEN MESON_TAC[PERMUTES_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `group_carrier(galois_group(k,l) (h:A->B))`;
                 `ring_carrier l:B->bool`; `\(f:B->B) (x:B). f x`]
    RING_DET_MINOR_SELECTION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC GALOIS_GROUP_INDEPENDENT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(B->B)->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:B ring`; `group_carrier(galois_group(k,l) (h:A->B))`;
                 `\(f:B->B) (t:B->B). f ((g:(B->B)->B) t)`;
                 `\f:B->B. if f = I then ring_1 l else ring_0 (l:B ring)`]
    RING_MATRIX_SOLVE) THEN
  ASM_SIMP_TAC[FIELD_UNIT; RING_DET] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_0; RING_1]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(B->B)->B` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`c:(B->B)->B`; `g:(B->B)->B`] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
    [GSYM(MATCH_MP th (ASSUME `(s:B->B) IN group_carrier(galois_group(k,l)
      (h:A->B))`))]) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SMT_TAC[RING_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* For a finite extension (k,l), a module V over l with a semilinear         *)
(* action rho of the Galois group is spanned over l by its fixed vectors (no *)
(* Galois hypothesis is needed).                                             *)
(* ------------------------------------------------------------------------- *)

let MODULE_SPAN_SEMILINEAR_FIXED_POINTS = prove
 (`!(h:A->B) k l (G:C group) (e:B->C->C) (rho:(B->B)->C->C).
        finite_extension(k,l) h /\ module l (G,e) /\
        (!s. s IN group_carrier(galois_group(k,l) h)
             ==> group_homomorphism(G,G) (rho s)) /\
        (!s a v. s IN group_carrier(galois_group(k,l) h) /\
                 a IN ring_carrier l /\ v IN group_carrier G
                 ==> rho s (e a v) = e (s a) (rho s v)) /\
        (!v. v IN group_carrier G ==> rho I v = v) /\
        (!s t v. s IN group_carrier(galois_group(k,l) h) /\
                 t IN group_carrier(galois_group(k,l) h) /\
                 v IN group_carrier G
                 ==> rho (s o t) v = rho s (rho t v))
        ==> module_span l (G,e)
              {v | v IN group_carrier G /\
                   !s. s IN group_carrier(galois_group(k,l) h)
                       ==> rho s v = v} =
            group_carrier G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_GALOIS_GROUP) THEN
  SUBGOAL_THEN
   `!f x. f IN group_carrier(galois_group(k,l) (h:A->B)) /\
          x IN ring_carrier l ==> f x IN ring_carrier l`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GALOIS_GROUP] THEN MESON_TAC[PERMUTES_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(I:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`
  ASSUME_TAC THENL
   [SMT_TAC[GROUP_ID; GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t. s IN group_carrier(galois_group(k,l) (h:A->B)) /\
          t IN group_carrier(galois_group(k,l) h)
          ==> s o t IN group_carrier(galois_group(k,l) h)`
  ASSUME_TAC THENL
   [SMT_TAC[GROUP_MUL; GALOIS_GROUP]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_def]) THEN
  SUBGOAL_THEN
   `!s v. s IN group_carrier(galois_group(k,l) (h:A->B)) /\
          v IN group_carrier G ==> (rho:(B->B)->C->C) s v IN group_carrier G`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [GSYM SUBSET_ANTISYM_EQ] THEN
  ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `v:C` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `a:(B->B)->B` (X_CHOOSE_THEN `b:(B->B)->B`
    STRIP_ASSUME_TAC) o MATCH_MP GALOIS_GROUP_DELTA_FAMILY) THEN
  SUBGOAL_THEN
   `!w t. w IN group_carrier G /\
          t IN group_carrier(galois_group(k,l) (h:A->B))
          ==> (rho:(B->B)->C->C) t
                (group_sum G (group_carrier(galois_group(k,l) h))
                  (\s. rho s w)) =
              group_sum G (group_carrier(galois_group(k,l) h)) (\s. rho s w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:C group`; `G:C group`; `(rho:(B->B)->C->C) t`;
                   `group_carrier(galois_group(k,l) (h:A->B))`;
                   `\s. (rho:(B->B)->C->C) s w`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[o_DEF] THEN
    TRANS_TAC EQ_TRANS
     `group_sum G (group_carrier(galois_group(k,l) (h:A->B)))
        (\s. (rho:(B->B)->C->C) (t o s) w)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(t:B->B) o inverse t = I /\ inverse t o t = I`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[PERMUTES_INVERSES_o; IN_GALOIS_GROUP]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:C group`; `\s:B->B. (t:B->B) o s`;
                   `\s:B->B. (rho:(B->B)->C->C) s w`;
                   `group_carrier(galois_group(k,l) (h:A->B))`]
      GROUP_SUM_IMAGE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`x:B->B`; `y:B->B`] THEN
      STRIP_TAC THEN
      UNDISCH_TAC `(t:B->B) o (x:B->B) = t o (y:B->B)` THEN
      DISCH_THEN(MP_TAC o AP_TERM `(o) (inverse(t:B->B)):(B->B)->(B->B)`) THEN
      ASM_REWRITE_TAC[o_ASSOC; I_O_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (\s:B->B. (t:B->B) o s)
        (group_carrier(galois_group(k,l) (h:A->B))) =
      group_carrier(galois_group(k,l) h)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:B->B` THEN
      EQ_TAC THENL [STRIP_TAC THEN ASM_SIMP_TAC[]; DISCH_TAC] THEN
      EXISTS_TAC `inverse(t:B->B) o (y:B->B)` THEN
      ASM_SIMP_TAC[GALOIS_GROUP_INVERSE; o_ASSOC; I_O_ID];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `v = group_sum G (group_carrier(galois_group(k,l) (h:A->B)))
          (\f. (e:B->C->C) (a f)
                 (group_sum G (group_carrier(galois_group(k,l) h))
                   (\s. (rho:(B->B)->C->C) s (e (b f) v))))`
  SUBST1_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC IN_SUBGROUP_SUM THEN
    MP_TAC(ISPECL [`l:B ring`; `(G:C group,(e:B->C->C))`;
      `{v | v IN group_carrier G /\
            !s. s IN group_carrier(galois_group(k,l) (h:A->B))
                ==> (rho:(B->B)->C->C) s v = v}`] SUBMODULE_MODULE_SPAN) THEN
    ASM_REWRITE_TAC[submodule] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:B->B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; GROUP_SUM] THEN
    CONJ_TAC THENL [MESON_TAC[]; ASM_SIMP_TAC[]]] THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `group_sum G (group_carrier(galois_group(k,l) (h:A->B)))
      (\f. group_sum G (group_carrier(galois_group(k,l) h))
             (\s. (e:B->C->C) (ring_mul l (a f) (s (b f)))
                    ((rho:(B->B)->C->C) s v)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:C group`; `G:C group`; `(e:B->C->C) (a(f:B->B))`;
                   `group_carrier(galois_group(k,l) (h:A->B))`;
                   `\s. (rho:(B->B)->C->C) s ((e:B->C->C) (b(f:B->B)) (v:C))`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
      ASM_SMT_TAC[GROUP_HOMOMORPHISM_MODULE_SMUL];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:C group`; `group_carrier(galois_group(k,l) (h:A->B))`;
                 `group_carrier(galois_group(k,l) (h:A->B))`;
                 `\(f:B->B) (s:B->B). (e:B->C->C) (ring_mul l (a f) (s (b f)))
                        ((rho:(B->B)->C->C) s v)`]
    ABELIAN_GROUP_SUM_SWAP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SMT_TAC[RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum G (group_carrier(galois_group(k,l) (h:A->B)))
      (\s. if s = I then (v:C) else group_id (G:C group))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `G:C group`; `e:B->C->C`;
                   `group_carrier(galois_group(k,l) (h:A->B))`;
                   `\f:B->B. ring_mul l (a f) ((s:B->B) (b f))`;
                   `(rho:(B->B)->C->C) s v`] MODULE_RING_SUM_SMUL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[MODULE_1_SMUL; MODULE_0_SMUL];
    MATCH_MP_TAC GROUP_SUM_DELTA THEN ASM_REWRITE_TAC[]]);;
