(* ========================================================================= *)
(* Lemmas around the ordinary line of a lift of a two-dimensional            *)
(* representation: lengths from killed functionals, the local data at a      *)
(* place of an algebraic closure of Q, the matrix form of the ordinary       *)
(* condition, and lifts with the same traces.                                *)
(*                                                                           *)
(*  PID_LOCAL_LENGTH_QUOTIENT_LE_KILLED_FUNCTIONAL                           *)
(*      over a local principal ideal domain l, not a field: if a functional  *)
(*      y on a module H with values in l / m^(n+1) is killed by c <> 0 and   *)
(*      its kernel lies in a submodule K, then H / K has finite length, at   *)
(*      most the length of l / (c)                                           *)
(*  LENGTH_COTANGENT_LE_ADD_OF_KILLED_FUNCTIONALS                            *)
(*      for a surjection th : r -> t of l-algebras and a point x0 of t: if   *)
(*      at every level n there is a homomorphism lam on the functionals of   *)
(*      the cotangent module of r at x0 o th with values in l / m^(n+1),     *)
(*      killed by c <> 0, whose kernel consists of functionals that vanish   *)
(*      on the kernel of the map to the cotangent module of t at x0, then    *)
(*      length Phi_r <= length Phi_t + length l / (c)                        *)
(*  FLAT_GALOIS_MODULE_PLACE_OF_RAT_LOCALIZED                                *)
(*      a Galois module that is flat over the localization of Z at p is flat *)
(*      over the valuation ring of a place over p in its decomposition field *)
(*  QBAR_DECOMPOSITION_DISCRETE_GROUP_MODULE                                 *)
(*      a representation that depends on the restriction to the maximal      *)
(*      extension unramified outside S only and is a discrete module of its  *)
(*      Galois group is a discrete module of the decomposition group of a    *)
(*      place, a topological group in the subspace topology that contains    *)
(*      the inertia group                                                    *)
(*  ordinary_condition D N (a,h,p) rho                                       *)
(*      the lift rho over a has a line a u, u with a unit coordinate, stable *)
(*      under D, on whose quotient N acts trivially                          *)
(*  ORDINARY_CONDITION_OF_MATRIX_ORDINARY_LINE                               *)
(*      the matrix form: the first column of a matrix P of unit determinant  *)
(*      over a local ring spans such a line                                  *)
(*  RING_MATRIX_COMMUTANT_ABSOLUTELY_IRREDUCIBLE                             *)
(*      a matrix over a field that commutes with an absolutely irreducible   *)
(*      representation is a scalar                                           *)
(*  LIFTS_SAME_TRACES_SAME_DEFORMATION_CLASS                                 *)
(*      two lifts of an absolutely irreducible representation to a local     *)
(*      ring that have the same traces lie in one deformation class          *)
(*  ORDINARY_LINE_CONJUGATE                                                  *)
(*      the matrix form of a line that is stable under D, with trivial       *)
(*      action of I0 and the scalar alpha at one element sg on the quotient, *)
(*      passes from r1 to r2 when c r1 = r2 c, with c P in the place of P    *)
(*  LIFTS_SAME_TRACES_ORDINARY_LINE                                          *)
(*      so it passes between two lifts with the same traces of an absolutely *)
(*      irreducible representation                                           *)
(*                                                                           *)
(* The definition is that of FLT/ordinaryplain.ml and the theorems are       *)
(* those of FLT/ladderord.ml and (the sixth and the seventh) of              *)
(* FLT/tracegen.ml, with the same names, statements and proofs, where        *)
(* they stand among universal deformation rings and ladders of levels; here  *)
(* they need the files on cotangent modules, on places of an algebraic       *)
(* closure of Q, on flat Galois modules and on matrices of lifts only.       *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 9 theorems of this file are kept.    *)

let ordinaryline_lemmas_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/artinlocal.ml";;
type_invention_error := false;;
needs "FLT/deformation.ml";;
type_invention_error := false;;
needs "FLT/contcohomology.ml";;
type_invention_error := false;;
needs "FLT/matrixdeformations.ml";;
type_invention_error := false;;
needs "FLT/infgalois.ml";;
type_invention_error := false;;
needs "FLT/qbar.ml";;
type_invention_error := false;;
needs "FLT/localfield_tame.ml";;
type_invention_error := false;;
needs "FLT/galrep.ml";;
type_invention_error := false;;
needs "FLT/tameqbar.ml";;
type_invention_error := false;;
needs "FLT/galrepcond.ml";;
type_invention_error := false;;
needs "FLT/inertiaprocyclic.ml";;
type_invention_error := false;;
needs "FLT/finflat.ml";;
type_invention_error := false;;
needs "FLT/numcrit.ml";;
type_invention_error := ordinaryline_lemmas_saved_tie;;

let ordinaryline_lemmas_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Length bounds from killed functionals. Over a local principal ideal       *)
(* domain: a module that embeds, modulo a submodule, into the elements of    *)
(* l / m^(n+1) killed by c has length at most that of l / (c).               *)
(* ------------------------------------------------------------------------- *)

let PID_LOCAL_LENGTH_QUOTIENT_LE_KILLED_FUNCTIONAL = prove
 (`!(l:L ring) m (H:B group) (e:L->B->B) K y n c.
        PID l /\ local_ring l /\ ~field l /\ maximal_ideal l m /\
        module l (H,e) /\ submodule l (H,e) K /\
        module_homomorphism l
          ((H,e),quotient_module (ring_module l) (ideal_pow l m (SUC n))) y /\
        c IN ring_carrier l /\ ~(c = ring_0 l) /\
        (!x. x IN group_carrier H
             ==> SND(quotient_module (ring_module l) (ideal_pow l m (SUC n)))
                   c (y x) =
                 group_id(FST(quotient_module (ring_module l)
                                (ideal_pow l m (SUC n))))) /\
        (!x. x IN group_carrier H /\
             y x = group_id(FST(quotient_module (ring_module l)
                                  (ideal_pow l m (SUC n))))
             ==> x IN K)
        ==> finite_length_module l (quotient_module (H,e) K) /\
            module_length l (quotient_module (H,e) K) <=
            module_length l
              (quotient_module (ring_module l) (ideal_generated l {c}))`,
  let b7k_stage1 =
    REPEAT GEN_TAC THEN
    ABBREV_TAC `j = ideal_pow (l:L ring) m (SUC n)` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ring_ideal (l:L ring) j` ASSUME_TAC THENL
     [EXPAND_TAC "j" THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `module (l:L ring) (quotient_module (ring_module l) j)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_QUOTIENT_RING_MODULE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `finite_length_module (l:L ring) (quotient_module (ring_module l) j)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `?pi:L. pi IN ring_carrier(l:L ring) /\
                    ideal_generated l {pi} = m`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `PID(l:L ring)` THEN REWRITE_TAC[PID; principal_ideal] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
        ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL];
        ALL_TAC] THEN
      EXPAND_TAC "j" THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `m:L->bool`)) THEN
      ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL] THEN
      MATCH_MP_TAC PID_LOCAL_QUOTIENT_RING_FINITE_LENGTH THEN
      ASM_SIMP_TAC[RING_POW] THEN
      SUBGOAL_THEN `integral_domain(l:L ring)` ASSUME_TAC THENL
       [ASM_MESON_TAC[PID]; ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; NOT_SUC] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `maximal_ideal (l:L ring) (m:L->bool)` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `m:L->bool`)) THEN
      ASM_REWRITE_TAC[IDEAL_GENERATED_0; MAXIMAL_IDEAL_0];
      ALL_TAC] in
  b7k_stage1 THEN
  MP_TAC(ISPECL [`l:L ring`; `j:L->bool`] QUOTIENT_RING_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_span (l:L ring)
      (FST(quotient_module (ring_module l) j),
       SND(quotient_module (ring_module l) j))
      (IMAGE (\i:num. right_coset (ring_additive_group l) (j:L->bool)
                        (ring_1 l)) {0}) =
    group_carrier(FST(quotient_module (ring_module l) j))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_CLAUSES] THEN
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`l:L ring`; `FST(quotient_module (ring_module (l:L ring)) j)`;
      `SND(quotient_module (ring_module (l:L ring)) j)`;
      `right_coset (ring_additive_group l) (j:L->bool) (ring_1 l)`]
     MODULE_SPAN_SING)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[RING_1];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:L->bool` THEN
    EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `a:L` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a:L` THEN ASM_SIMP_TAC[RING_1; RING_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`l:L ring`; `FST(quotient_module (ring_module (l:L ring)) j)`;
    `SND(quotient_module (ring_module (l:L ring)) j)`;
    `SND(quotient_module (ring_module (l:L ring)) j) c`; `{0}`;
    `\i:num. right_coset (ring_additive_group l) (j:L->bool) (ring_1 l)`;
    `\i:num j:num. (c:L)`] MODULE_LENGTH_KERNEL_LE_DET)) THEN
  SUBGOAL_THEN `ring_det (l:L ring) {0} (\i:num j:num. (c:L)) = c`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RING_DET_SING]; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_SING; IN_SING] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`l:L ring`; `FST(quotient_module (ring_module (l:L ring)) j)`;
        `SND(quotient_module (ring_module (l:L ring)) j)`; `c:L`]
       MODULE_HOMOMORPHISM_SCALAR)) THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `ring_1 l:L` THEN REWRITE_TAC[RING_1];
      FIRST_ASSUM(fun th ->
        if can (find_term (fun t -> try fst(dest_const t) = "module_span"
                                    with Failure _ -> false)) (concl th)
        then MP_TAC(REWRITE_RULE[PAIR] th) else NO_TAC) THEN
      ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[GROUP_SUM_SING] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "group_carrier"
                                 with Failure _ -> false)) (concl th))) THEN
      ASM_SIMP_TAC[RING_1; RING_MUL_RID] THEN
      REWRITE_TAC[IN_ELIM_THM; NOT_EXISTS_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `c:L`) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC PID_LOCAL_QUOTIENT_RING_FINITE_LENGTH THEN
      ASM_REWRITE_TAC[]];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `submodule (l:L ring) (quotient_module (ring_module l) j)
      (group_kernel
        (FST (quotient_module (ring_module l) j),
         FST (quotient_module (ring_module l) j))
       (SND (quotient_module (ring_module l) j) c))`
  ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`l:L ring`; `FST(quotient_module (ring_module (l:L ring)) j)`;
      `SND(quotient_module (ring_module (l:L ring)) j)`;
      `FST(quotient_module (ring_module (l:L ring)) j)`;
      `SND(quotient_module (ring_module (l:L ring)) j)`;
      `SND(quotient_module (ring_module (l:L ring)) j) c`]
     SUBMODULE_GROUP_KERNEL)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`l:L ring`; `FST(quotient_module (ring_module (l:L ring)) j)`;
      `SND(quotient_module (ring_module (l:L ring)) j)`; `c:L`]
     MODULE_HOMOMORPHISM_SCALAR)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `H:B group`; `e:L->B->B`;
    `subgroup_generated (FST(quotient_module (ring_module (l:L ring)) j))
       (group_kernel
        (FST (quotient_module (ring_module l) j),
         FST (quotient_module (ring_module l) j))
       (SND (quotient_module (ring_module l) j) c))`;
    `SND(quotient_module (ring_module (l:L ring)) j)`;
    `y:B->L->bool`; `K:B->bool`] MODULE_LENGTH_QUOTIENT_LE_KERNEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_kernel; IN_ELIM_THM] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `(y:B->L->bool) x IN
        group_carrier(FST(quotient_module (ring_module (l:L ring)) j))`
      MP_TAC THENL
       [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
         [`l:L ring`; `H:B group`; `e:L->B->B`;
          `FST(quotient_module (ring_module (l:L ring)) j)`;
          `SND(quotient_module (ring_module (l:L ring)) j)`;
          `y:B->L->bool`] MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM)) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM; SUBGROUP_GENERATED] THEN
      X_GEN_TAC `x:B` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `K:B->bool`)) (concl th))) THEN
      ASM_REWRITE_TAC[]];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LE_TRANS]]);;

(* ------------------------------------------------------------------------- *)
(* The cotangent module of r at x0 o th against that of t at x0, level by    *)
(* level, through LENGTH_COTANGENT_LE_OF_LEVEL_BOUNDS of                     *)
(* FLT/numcrit.ml.                                                           *)
(* ------------------------------------------------------------------------- *)

let LENGTH_COTANGENT_LE_ADD_OF_KILLED_FUNCTIONALS = prove
 (`!(l:L ring) (r:A ring) (t:B ring) h k th x0 m c.
        PID l /\ local_ring l /\ maximal_ideal l m /\ ~field l /\
        noetherian_ring r /\
        ring_homomorphism(l,r) h /\ ring_homomorphism(l,t) k /\
        ring_homomorphism(r,t) th /\ ring_homomorphism(t,l) x0 /\
        IMAGE th (ring_carrier r) = ring_carrier t /\
        (!c. c IN ring_carrier l ==> th(h c) = k c) /\
        (!c. c IN ring_carrier l ==> x0(k c) = c) /\
        finite_length_module l (cotangent_module l (t,k) x0) /\
        c IN ring_carrier l /\ ~(c = ring_0 l) /\
        (!n. ?lam.
               module_homomorphism l
                 (hom_module l
                    (cotangent_module l (r,h) (x0 o th),
                     quotient_module (ring_module l) (ideal_pow l m (SUC n))),
                  quotient_module (ring_module l) (ideal_pow l m (SUC n)))
                 lam /\
               (!f. f IN group_carrier(FST(hom_module l
                           (cotangent_module l (r,h) (x0 o th),
                            quotient_module (ring_module l)
                              (ideal_pow l m (SUC n)))))
                    ==> SND(quotient_module (ring_module l)
                              (ideal_pow l m (SUC n))) c (lam f) =
                        group_id(FST(quotient_module (ring_module l)
                                       (ideal_pow l m (SUC n))))) /\
               (!f. f IN group_carrier(FST(hom_module l
                           (cotangent_module l (r,h) (x0 o th),
                            quotient_module (ring_module l)
                              (ideal_pow l m (SUC n))))) /\
                    lam f = group_id(FST(quotient_module (ring_module l)
                                           (ideal_pow l m (SUC n))))
                    ==> !z. z IN
                            {right_coset
                              (subgroup_generated (ring_additive_group r)
                                 (ring_kernel(r,l) (x0 o th)))
                              (ideal_pow r (ring_kernel(r,l) (x0 o th)) 2) a
                                |a|
                             a IN ring_kernel(r,l) (x0 o th) /\
                             th a IN ideal_pow t (ring_kernel(t,l) x0) 2}
                            ==> f z =
                                group_id(FST(quotient_module (ring_module l)
                                               (ideal_pow l m (SUC n))))))
        ==> finite_length_module l (cotangent_module l (r,h) (x0 o th)) /\
            module_length l (cotangent_module l (r,h) (x0 o th)) <=
            module_length l (cotangent_module l (t,k) x0) +
            module_length l
              (quotient_module (ring_module l) (ideal_generated l {c}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LENGTH_COTANGENT_LE_OF_LEVEL_BOUNDS THEN
  EXISTS_TAC `m:L->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:num` THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `lam:((A->bool)->L->bool)->L->bool`
    STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  SUBGOAL_THEN `ring_homomorphism(r:A ring,l:L ring)
                ((x0:B->L) o (th:A->B))` ASSUME_TAC
  THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `t:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`l:L ring`; `m:L->bool`;
    `FST(hom_module (l:L ring)
           (cotangent_module l (r:A ring,h) ((x0:B->L) o (th:A->B)),
            quotient_module (ring_module l) (ideal_pow l m (SUC n))))`;
    `SND(hom_module (l:L ring)
           (cotangent_module l (r:A ring,h) ((x0:B->L) o (th:A->B)),
            quotient_module (ring_module l) (ideal_pow l m (SUC n))))`;
    `{f | f IN group_carrier(FST(hom_module l
                (cotangent_module l (r:A ring,h) ((x0:B->L) o (th:A->B)),
                 quotient_module (ring_module l) (ideal_pow l m (SUC n))))) /\
          !z. z IN
              {right_coset
                (subgroup_generated (ring_additive_group r)
                   (ring_kernel(r,l) (x0 o th)))
                (ideal_pow r (ring_kernel(r,l) (x0 o th)) 2) a |a|
               a IN ring_kernel(r,l) (x0 o th) /\
               th a IN ideal_pow (t:B ring) (ring_kernel(t,l) x0) 2}
              ==> f z =
                  group_id(FST(quotient_module (ring_module l)
                                 (ideal_pow l m (SUC n))))}`;
    `lam:((A->bool)->L->bool)->L->bool`; `n:num`; `c:L`]
   PID_LOCAL_LENGTH_QUOTIENT_LE_KILLED_FUNCTIONAL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `module (l:L ring)
        (cotangent_module l (r:A ring,h) ((x0:B->L) o (th:A->B))) /\
      module l (quotient_module (ring_module l) (ideal_pow l m (SUC n)))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[MODULE_COTANGENT_MODULE; MODULE_QUOTIENT_RING_MODULE;
                   RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[MODULE_HOM_MODULE]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOM_MODULE_VANISHING THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[COTANGENT_MODULE_CLAUSES] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `f:(A->bool)->L->bool` THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [IN_ELIM_THM] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "right_coset"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* At a place over p: flatness over the localization of Z at p gives         *)
(* flatness over the valuation ring of the place in its decomposition        *)
(* field, by base change.                                                    *)
(* ------------------------------------------------------------------------- *)

let FLAT_GALOIS_MODULE_PLACE_OF_RAT_LOCALIZED = prove
 (`!(l:B ring) p v m (M:V group) act.
        ring_char l = 0 /\ algebraically_closed_field l /\
        galois_extension(subfield_generated l {},l) I /\ prime p /\
        valuation_lies_over l (v,m) p /\
        flat_galois_module (subring_generated l (rat_localized_at l p),l)
          (\x. x) M act
        ==> flat_galois_module
              (subring_generated l
                (v INTER
                 fixed_field l
                  (group_carrier
                    (decomposition_group(subfield_generated l {},l) I
                      (m INTER ring_carrier(ring_of_integers l))))),
               l) I M act`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check
                (fun th -> concl th =
                 `valuation_lies_over (l:B ring) (v,m) p`)) THEN
  ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`] RAT_LOCALIZED_AT_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`; `v:B->bool`; `m:B->bool`]
    QBAR_DECOMPOSITION_FIELD_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:B`,`:A`] FLAT_GALOIS_MODULE_BASE_CHANGE) THEN
  MAP_EVERY EXISTS_TAC
   [`subring_generated l (rat_localized_at l p:B->bool)`;
    `\x:B. x`; `\x:B. x`] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INCLUSION] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ; RING_HOMOMORPHISM_INCLUSION;
               CARRIER_SUBRING_GENERATED_SUBRING; IMAGE_ID] THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`; `v:B->bool`; `m:B->bool`]
    RAT_LOCALIZED_AT_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [I_DEF] THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION];
    REWRITE_TAC[I_THM]]] THEN
  MATCH_MP_TAC(SET_RULE
   `t SUBSET u ==> (v:B->bool) INTER t SUBSET v INTER u`) THEN
  TRANS_TAC SUBSET_TRANS
   `fixed_field l
     (group_carrier(galois_group(subfield_generated (l:B ring) {},l) I))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`; `subfield_generated (l:B ring) {}`; `l:B ring`]
      IMAGE_SUBSET_FIXED_FIELD_GALOIS_GROUP) THEN
    REWRITE_TAC[IMAGE_I] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION;
                  ALGEBRAIC_IMP_FIELD_EXTENSION; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    MATCH_MP_TAC FIXED_FIELD_ANTIMONO THEN
    REWRITE_TAC[decomposition_group] THEN
    MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED]]);;

(* ------------------------------------------------------------------------- *)
(* Lifts with the same traces. A matrix that commutes with an absolutely     *)
(* irreducible representation over a field is a scalar.                      *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_COMMUTANT_ABSOLUTELY_IRREDUCIBLE = prove
 (`!(k:K ring) (G:H group) (rb:H->K^N^N) c.
        field k /\
        group_homomorphism (G,general_linear_group k) rb /\
        absolutely_irreducible_group_module k G
          (free_module k {i | i < dimindex(:N)}) (matrix_action k rb) /\
        ring_matrix k c /\
        (!g. g IN group_carrier G
             ==> ring_matrix_mul k c (rb g) = ring_matrix_mul k (rb g) c)
        ==> ?lam. lam IN ring_carrier k /\ c = ring_matrix_scalar k lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`;
                 `G:H group`;
                 `FST(free_module (k:K ring) {i | i < dimindex(:N)})`;
                 `SND(free_module (k:K ring) {i | i < dimindex(:N)})`;
                 `matrix_action k (rb:H->K^N^N)`]
    ABSOLUTELY_IRREDUCIBLE_GROUP_MODULE) THEN
  ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; FINITE_NUMSEG_LT] THEN
  DISCH_THEN(MP_TAC o SPEC
    `unshift_vector o ring_matrix_vector_mul k (c:K^N^N) o shift_vector` o
    CONJUNCT2) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[group_module_homomorphism] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_MATRIX_SHIFT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`g:H`; `x:num->K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix k ((rb:H->K^N^N) g)` ASSUME_TAC THENL
     [ASM_MESON_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o
                MATCH_MP SHIFT_VECTOR_IN_RING_VECTOR_FREE_MODULE) THEN
    REWRITE_TAC[matrix_action; o_THM; SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
    AP_TERM_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_MATRIX_VECTOR_MUL_ASSOC o
      lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_MATRIX_VECTOR_MUL_ASSOC o
      rand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:K` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `lam:K` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_MATRIX_EQ_VECTOR_MUL_BASIS THEN
  EXISTS_TAC `k:K ring` THEN ASM_SIMP_TAC[RING_MATRIX_SCALAR] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `unshift_vector(ring_vector_basis k j:K^N)`) THEN
  SIMP_TAC[UNSHIFT_VECTOR_IN_FREE_MODULE; RING_VECTOR_RING_VECTOR_BASIS] THEN
  MP_TAC(ISPECL [`k:K ring`;
                 `(\g. ring_matrix_scalar k lam):H->K^N^N`;
                 `g0:H`;
                 `lam:K`;
                 `unshift_vector(ring_vector_basis k j:K^N)`]
    MATRIX_ACTION_SCALAR) THEN
  ASM_SIMP_TAC[UNSHIFT_VECTOR_IN_FREE_MODULE;
               RING_VECTOR_RING_VECTOR_BASIS] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[matrix_action; o_THM; SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
  DISCH_THEN(MP_TAC o AP_TERM `shift_vector:(num->K)->K^N`) THEN
  REWRITE_TAC[SHIFT_VECTOR_UNSHIFT_VECTOR]);;

(* ------------------------------------------------------------------------- *)
(* Two lifts of an absolutely irreducible representation to a local ring     *)
(* with the same traces are strictly equivalent (Carayol's theorem,          *)
(* CARAYOL_THEOREM of Library/representations.ml).                           *)
(* ------------------------------------------------------------------------- *)

let LIFTS_SAME_TRACES_SAME_DEFORMATION_CLASS = prove
 (`!(G:H group) (k:K ring) (rb:H->K^N^N) (b:B ring) pb (r1:H->B^N^N) r2.
        field k /\ ring_epimorphism(b,k) pb /\
        ring_kernel(b,k) pb = {x | x IN ring_carrier b /\ ~ring_unit b x} /\
        group_homomorphism (G,general_linear_group k) rb /\
        group_homomorphism (G,general_linear_group b) r1 /\
        group_homomorphism (G,general_linear_group b) r2 /\
        (!g. g IN group_carrier G ==> ring_matrix_map pb (r1 g) = rb g) /\
        (!g. g IN group_carrier G ==> ring_matrix_map pb (r2 g) = rb g) /\
        absolutely_irreducible_group_module k G
          (free_module k {i | i < dimindex(:N)}) (matrix_action k rb) /\
        (!g. g IN group_carrier G
             ==> ring_matrix_trace b (r1 g) = ring_matrix_trace b (r2 g))
        ==> deformation_class G (dimindex(:N)) k (matrix_action k rb) b pb
              (matrix_action b r1) =
            deformation_class G (dimindex(:N)) k (matrix_action k rb) b pb
              (matrix_action b r2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(b:B ring,k:K ring) pb` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_epimorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 b:B = ring_0 b)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`b:B ring`;
                   `k:K ring`;
                   `pb:B->K`] RING_HOMOMORPHISM_1) THEN
    MP_TAC(ISPECL [`b:B ring`;
                   `k:K ring`;
                   `pb:B->K`] RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix b ((r1:H->B^N^N) g) /\ ring_matrix b
         ((r2:H->B^N^N) g) /\
            ring_matrix k ((rb:H->K^N^N) g)`
  (LABEL_TAC "rm") THENL
   [ASM_MESON_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`b:B ring`;
    `k:K ring`;
    `pb:B->K`;
    `G:H group`;
    `{i:num | i < dimindex(:N)}`;
    `matrix_action b (r1:H->B^N^N)`;
    `matrix_action b (r2:H->B^N^N)`;
    `matrix_action k (rb:H->K^N^N)`] CARAYOL_THEOREM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; GROUP_MODULE_MATRIX_ACTION] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`g:H`; `x:num->B`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`b:B ring`;
                     `k:K ring`;
                     `pb:B->K`;
                     `r1:H->B^N^N`;
                     `g:H`;
                     `x:num->B`] MATRIX_ACTION_RESIDUE) THEN
      ASM_SIMP_TAC[residue_vector] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[matrix_action];
      X_GEN_TAC `g:H` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_CHARACTER_MATRIX_ACTION]];
    DISCH_THEN(X_CHOOSE_THEN `f:(num->B)->num->B` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`b:B ring`;
                 `G:H group`;
                 `r1:H->B^N^N`;
                 `r2:H->B^N^N`;
                 `f:(num->B)->num->B`]
                   GROUP_MODULE_ISOMORPHISM_MATRIX_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN
    (X_CHOOSE_THEN `c:B^N^N`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cint"))) THEN
  SUBGOAL_THEN `ring_matrix b (c:B^N^N) /\ ring_unit b (ring_matrix_det b c)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(c:B^N^N) IN group_carrier(general_linear_group b)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`;
                 `G:H group`;
                 `rb:H->K^N^N`;
                 `ring_matrix_map (pb:B->K) (c:B^N^N)`]
    RING_MATRIX_COMMUTANT_ABSOLUTELY_IRREDUCIBLE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MAP_RING_MATRIX] THEN
    CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `b:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `g:H` THEN DISCH_TAC THEN
  USE_THEN "rm" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `g:H` th)
    (ASSUME `(g:H) IN group_carrier G`))) THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term ((=) `r1:H->B^N^N`)) (concl th) &&
      can (find_term ((=) `rb:H->K^N^N`)) (concl th) &&
      not(can (find_term ((=) `r2:H->B^N^N`)) (concl th))
      then MP_TAC(MP (SPEC `g:H` th) (ASSUME `(g:H) IN group_carrier G`))
      else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term ((=) `r2:H->B^N^N`)) (concl th) &&
      can (find_term ((=) `rb:H->K^N^N`)) (concl th) &&
      not(can (find_term ((=) `r1:H->B^N^N`)) (concl th))
      then MP_TAC(MP (SPEC `g:H` th) (ASSUME `(g:H) IN group_carrier G`))
      else NO_TAC) THEN
  DISCH_THEN(fun e2 -> DISCH_THEN(fun e1 ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM e1] THEN
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM e2])) THEN
  MP_TAC(ISPECL [`b:B ring`;
                 `k:K ring`;
                 `pb:B->K`;
                 `c:B^N^N`;
                 `(r1:H->B^N^N) g`] RING_MATRIX_MAP_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`b:B ring`;
                 `k:K ring`;
                 `pb:B->K`;
                 `(r2:H->B^N^N) g`;
                 `c:B^N^N`] RING_MATRIX_MAP_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN USE_THEN "cint" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:K` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_unit k (lam:K)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`b:B ring`;
                   `k:K ring`;
                   `pb:B->K`;
                   `c:B^N^N`]
      RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`b:B ring`;
                   `k:K ring`;
                   `pb:B->K`;
                   `ring_matrix_det b (c:B^N^N)`]
                     RING_UNIT_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_UNIT_POW_EQ; DIMINDEX_NONZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `?a:B. a IN ring_carrier b /\ pb a:K = lam`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_epimorphism(b:B ring,k:K ring) pb` THEN
    REWRITE_TAC[ring_epimorphism] THEN STRIP_TAC THEN
    UNDISCH_TAC `IMAGE (pb:B->K) (ring_carrier b) = ring_carrier k` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN DISCH_THEN(MP_TAC o SPEC `lam:K`)
      THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit b (a:B)` ASSUME_TAC THENL
   [ASM_CASES_TAC `ring_unit b (a:B)` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `a IN ring_kernel(b:B ring,k:K ring) pb` MP_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_unit k (ring_0 k:K)` THEN
    REWRITE_TAC[RING_UNIT_0; TRIVIAL_RING_10] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:H group`;
                 `k:K ring`;
                 `rb:H->K^N^N`;
                 `b:B ring`;
                 `pb:B->K`;
                 `r1:H->B^N^N`;
                 `r2:H->B^N^N`] DEFORMATION_CLASS_MATRIX_ACTION_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `u = ring_inv b (a:B)` THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier b /\ ring_unit b u /\
                ring_mul b u a = ring_1 b` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SIMP_TAC[RING_INV; RING_UNIT_INV; RING_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(pb:B->K) u IN ring_carrier k /\
                ring_mul k (pb u) lam = ring_1 k /\
                pb (ring_0 b) = ring_0 k` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th =
                  `ring_homomorphism(b:B ring,k:K ring) pb`
      then REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th] THEN
           MP_TAC(SPECL [`u:B`; `a:B`] (MATCH_MP RING_HOMOMORPHISM_MUL th))
             THEN
           MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 th) THEN
           RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN
           ASM SET_TAC[]
      else NO_TAC);
    ALL_TAC] THEN
  EXISTS_TAC `ring_matrix_mul b (ring_matrix_scalar b u) (c:B^N^N)` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM GENERAL_LINEAR_GROUP] THEN
    MATCH_MP_TAC GROUP_MUL THEN
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR];
    MP_TAC(ISPECL [`b:B ring`;
                   `k:K ring`;
                   `pb:B->K`;
                   `ring_matrix_scalar b u:B^N^N`;
                   `c:B^N^N`]
      RING_MATRIX_MAP_MUL) THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `ring_matrix_map pb (ring_matrix_scalar b (u:B)):K^N^N =
                  ring_matrix_scalar k (pb u)` SUBST1_TAC THENL
     [SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT;
               RING_MATRIX_SCALAR_COMPONENT] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_MUL; RING_MATRIX_SCALAR_1];
    X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    USE_THEN "rm" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `g:H` th)
      (ASSUME `(g:H) IN group_carrier G`))) THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR] THEN
    USE_THEN "cint" (fun th -> REWRITE_TAC[MP (SPEC `g:H` th)
      (ASSUME `(g:H) IN group_carrier G`)]) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The matrix form of the line under conjugation: if c r1 = r2 c and the     *)
(* first column of P spans the line of r1, then the first column of c P      *)
(* spans the line of r2, with the same scalar at sg on the quotient.         *)
(* ------------------------------------------------------------------------- *)

let ORDINARY_LINE_CONJUGATE = prove
 (`!(a:R ring) (G:H group) (r1:H->R^2^2) r2 (c:R^2^2) (D:H->bool) (I0:H->bool)
    (P:R^2^2) (sg:H) (alpha:R).
        c IN group_carrier(general_linear_group a) /\
        (!g. g IN group_carrier G
             ==> ring_matrix a (r1 g) /\ ring_matrix a (r2 g) /\
                 ring_matrix_mul a c (r1 g) = ring_matrix_mul a (r2 g) c) /\
        D SUBSET group_carrier G /\ I0 SUBSET group_carrier G /\
        sg IN group_carrier G /\
        ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
        (!g. g IN D
             ==> ring_matrix_vector_mul a (r1 g) (lambda i. P$i$1) IN
                 ring_vector_line a (lambda i. P$i$1)) /\
        (!g x. g IN I0 /\ ring_vector a x
               ==> ((lambda i. ring_sub a (ring_matrix_vector_mul a (r1 g) x$i)
                                 (x$i)):R^2) IN
                   ring_vector_line a (lambda i. P$i$1)) /\
        alpha IN ring_carrier a /\
        (!x. ring_vector a x
             ==> ((lambda i. ring_sub a (ring_matrix_vector_mul a (r1 sg) x$i)
                               (ring_mul a alpha (x$i))):R^2) IN
                 ring_vector_line a (lambda i. P$i$1))
        ==> ring_matrix a (ring_matrix_mul a c P) /\
            ring_unit a (ring_matrix_det a (ring_matrix_mul a c P)) /\
            (!g. g IN D
                 ==> ring_matrix_vector_mul a (r2 g)
                       (lambda i. (ring_matrix_mul a c P)$i$1) IN
                     ring_vector_line a
                       (lambda i. (ring_matrix_mul a c P)$i$1)) /\
            (!g x. g IN I0 /\ ring_vector a x
                   ==> ((lambda i. ring_sub a
                                     (ring_matrix_vector_mul a (r2 g) x$i)
                                     (x$i)):R^2) IN
                       ring_vector_line a
                         (lambda i. (ring_matrix_mul a c P)$i$1)) /\
            (!x. ring_vector a x
                 ==> ((lambda i. ring_sub a
                                   (ring_matrix_vector_mul a (r2 sg) x$i)
                                   (ring_mul a alpha (x$i))):R^2) IN
                     ring_vector_line a
                       (lambda i. (ring_matrix_mul a c P)$i$1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix a (c:R^2^2) /\ ring_unit a (ring_matrix_det a c)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(c:R^2^2) IN group_carrier(general_linear_group a)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier (G:H group)
        ==> (r2:H->R^2^2) g =
            ring_matrix_mul a (c:R^2^2)
              (ring_matrix_mul a ((r1:H->R^2^2) g) (ring_matrix_inv a c))`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:H` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `r2:H->R^2^2`)) (concl th) &&
      can (find_term ((=) `c:R^2^2`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV] THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV;
                 RING_MATRIX_MUL_RINV; RING_MATRIX_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_vector a ((lambda i. (P:R^2^2)$i$1):R^2)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_VECTOR_MATRIX_COLUMN THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier (G:H group) ==> ring_matrix a ((r1:H->R^2^2) g)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_DET_MUL; RING_UNIT_MUL] THEN
  MP_TAC(ISPECL [`a:R ring`; `c:R^2^2`; `P:R^2^2`; `1`]
    RING_MATRIX_MUL_COLUMN) THEN
  REWRITE_TAC[DIMINDEX_2; ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:H) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`a:R ring`; `c:R^2^2`; `(r1:H->R^2^2) g`;
                   `(r2:H->R^2^2) g`; `(lambda i. (P:R^2^2)$i$1):R^2`]
      RING_VECTOR_LINE_CONJUGATE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`g:H`; `x:R^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g:H) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`a:R ring`; `c:R^2^2`; `(r1:H->R^2^2) g`;
                   `(r2:H->R^2^2) g`; `(lambda i. (P:R^2^2)$i$1):R^2`]
      RING_VECTOR_LINE_CONJUGATE) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `y:R^2` THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    MP_TAC(ISPECL [`a:R ring`; `c:R^2^2`; `(r1:H->R^2^2) sg`;
                   `(r2:H->R^2^2) sg`; `(lambda i. (P:R^2^2)$i$1):R^2`]
      RING_VECTOR_LINE_CONJUGATE) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `alpha:R` o CONJUNCT2 o CONJUNCT2 o CONJUNCT2)
      THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* So the line passes between two lifts with the same traces: they are       *)
(* conjugate by a matrix that reduces to the identity.                       *)
(* ------------------------------------------------------------------------- *)

let LIFTS_SAME_TRACES_ORDINARY_LINE = prove
 (`!(G:H group) (G0:E group) (res:E->H) (k:K ring) (rb:H->K^2^2) (l:L ring)
    (pl:L->K) (r1:H->L^2^2) r2 (D:E->bool) (I0:E->bool) (P:L^2^2) (sg:E)
    (alpha:L).
        field k /\ residue_map (l,k) pl /\
        group_homomorphism (G,general_linear_group k) rb /\
        absolutely_irreducible_group_module k G
          (free_module k {i | i < 2}) (matrix_action k rb) /\
        group_homomorphism (G,general_linear_group l) r1 /\
        group_homomorphism (G,general_linear_group l) r2 /\
        (!g. g IN group_carrier G ==> ring_matrix_map pl (r1 g) = rb g) /\
        (!g. g IN group_carrier G ==> ring_matrix_map pl (r2 g) = rb g) /\
        (!g. g IN group_carrier G
             ==> ring_matrix_trace l (r1 g) = ring_matrix_trace l (r2 g)) /\
        (!g. g IN group_carrier G0 ==> res g IN group_carrier G) /\
        D SUBSET group_carrier G0 /\ I0 SUBSET group_carrier G0 /\
        sg IN group_carrier G0 /\
        ring_matrix l P /\ ring_unit l (ring_matrix_det l P) /\
        (!g. g IN D
             ==> ring_matrix_vector_mul l (r1(res g)) (lambda i. P$i$1) IN
                 ring_vector_line l (lambda i. P$i$1)) /\
        (!g x. g IN I0 /\ ring_vector l x
               ==> ((lambda i. ring_sub l
                                 (ring_matrix_vector_mul l (r1(res g)) x$i)
                                 (x$i)):L^2) IN
                   ring_vector_line l (lambda i. P$i$1)) /\
        alpha IN ring_carrier l /\
        (!x. ring_vector l x
             ==> ((lambda i. ring_sub l
                               (ring_matrix_vector_mul l (r1(res sg)) x$i)
                               (ring_mul l alpha (x$i))):L^2) IN
                 ring_vector_line l (lambda i. P$i$1))
        ==> ?P':L^2^2. ring_matrix l P' /\ ring_unit l (ring_matrix_det l P')
          /\
                 (!g. g IN D
                      ==> ring_matrix_vector_mul l (r2(res g))
                            (lambda i. P'$i$1) IN
                          ring_vector_line l (lambda i. P'$i$1)) /\
                 (!g x. g IN I0 /\ ring_vector l x
                        ==> ((lambda i. ring_sub l
                                (ring_matrix_vector_mul l (r2(res g)) x$i)
                                (x$i)):L^2) IN
                            ring_vector_line l (lambda i. P'$i$1)) /\
                 (!x. ring_vector l x
                      ==> ((lambda i. ring_sub l
                              (ring_matrix_vector_mul l (r2(res sg)) x$i)
                              (ring_mul l alpha (x$i))):L^2) IN
                          ring_vector_line l (lambda i. P'$i$1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(l:L ring,k:K ring) pl /\
                ring_epimorphism(l,k) pl /\
                ring_kernel(l,k) pl =
                  {x | x IN ring_carrier l /\ ~ring_unit l x}`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [residue_map] o check (fun th ->
      (try fst(dest_const(fst(strip_comb(concl th)))) = "residue_map" with
       Failure _ -> false))) THEN
    SIMP_TAC[ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `deformation_class (G:H group) 2 (k:K ring) (matrix_action k (rb:H->K^2^2))
    (l:L ring) pl
      (matrix_action l (r1:H->L^2^2)) =
    deformation_class G 2 k (matrix_action k rb) l pl
      (matrix_action l (r2:H->L^2^2))`
  MP_TAC THENL
   [MP_TAC(REWRITE_RULE[DIMINDEX_2] (ISPECL
     [`G:H group`; `k:K ring`; `rb:H->K^2^2`; `l:L ring`; `pl:L->K`;
      `r1:H->L^2^2`; `r2:H->L^2^2`]
     (INST_TYPE [`:2`,`:N`] LIFTS_SAME_TRACES_SAME_DEFORMATION_CLASS))) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[DIMINDEX_2] (ISPECL
   [`G:H group`; `2`; `k:K ring`; `matrix_action k (rb:H->K^2^2)`;
    `l:L ring`; `pl:L->K`;
    `matrix_action (l:L ring) (r1:H->L^2^2)`;
    `matrix_action (l:L ring) (r2:H->L^2^2)`]
   DEFORMATION_CLASS_EQ)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[DIMINDEX_2]
      (INST_TYPE [`:2`,`:N`] DEFORMATION_LIFT_MATRIX_ACTION)) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(REWRITE_RULE[DIMINDEX_2] (ISPECL
   [`G:H group`; `l:L ring`; `k:K ring`; `pl:L->K`; `r1:H->L^2^2`;
    `r2:H->L^2^2`]
   (INST_TYPE [`:2`,`:N`] STRICTLY_EQUIVALENT_LIFTS_MATRIX_ACTION))) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN
                  SUBST1_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:L^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`l:L ring`; `G0:E group`; `\g:E. (r1:H->L^2^2) (res g)`;
    `\g:E. (r2:H->L^2^2) (res g)`;
    `c:L^2^2`; `D:E->bool`; `I0:E->bool`; `P:L^2^2`; `sg:E`; `alpha:L`]
   ORDINARY_LINE_CONJUGATE)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `g:E` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(res:E->H) g IN group_carrier G` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `G:H group` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `G:H group` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(fun th -> if is_forall(concl th) &&
          can (find_term ((=) `c:L^2^2`)) (concl th)
        then MATCH_MP_TAC th else NO_TAC) THEN
      FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  EXISTS_TAC `ring_matrix_mul (l:L ring) (c:L^2^2) (P:L^2^2)` THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

the_interface := ordinaryline_lemmas_saved_interface;;
type_invention_error := ordinaryline_lemmas_saved_tie;;
