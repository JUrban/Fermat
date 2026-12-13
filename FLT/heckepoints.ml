(* ========================================================================= *)
(* The points of T_m. The file needs FLT/heckereduced.ml and                 *)
(* FLT/dvrpoints.ml.                                                         *)
(*                                                                           *)
(*   HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE (for T_m): for O a DVR     *)
(*   with a residue map onto a finite field, adically complete at its kernel *)
(*   and of characteristic 0, and HA with a free Z-basis of nonzero          *)
(*   discriminant, there are local O-algebra maps from T_m =                 *)
(*   hecke_local_algebra O HA k pl theta into complete DVRs with finite      *)
(*   residue fields and characteristic 0, finite over O with local structure *)
(*   maps, that are jointly injective.                                       *)
(*                                                                           *)
(*   HECKE_LOCAL_ALGEBRA_LOCAL_HOM_RESIDUE: an O-algebra map from T_m to a   *)
(*   local O-algebra with a local structure map is local, and on the image   *)
(*   of HA it reduces to theta followed by the map of residue fields.        *)
(*                                                                           *)
(*   FREE_BASIS_IMP_MODULE_BASIS (generic): the image of a free basis is a   *)
(*   module basis.                                                           *)
(* ========================================================================= *)

needs "FLT/heckereduced.ml";;
needs "FLT/dvrpoints.ml";;

(* ------------------------------------------------------------------------- *)
(* Free bases as module bases (FREE_BASIS_IMP_MODULE_BASIS; generic, the     *)
(* converse of FREE_BASIS_MODULE_BASIS of Library/vectorspaces.ml): the      *)
(* image of a free basis w of n elements is a module basis of the algebra    *)
(* module. For a relation over a finite subset t of the image, choose for    *)
(* each x in t an index ix(x) < n with w(ix(x)) = x; the relation becomes    *)
(* one in the free basis, with coefficient c(w i) at the indices in the      *)
(* image of ix and 0 elsewhere (RING_SUM_RESTRICT_SET, RING_SUM_IMAGE), so   *)
(* its coefficients vanish.                                                  *)
(* ------------------------------------------------------------------------- *)

let FREE_BASIS_IMP_MODULE_BASIS = prove
 (`!(r:A ring) (s:B ring) (h:A->B) n w.
        ring_homomorphism(r,s) h /\ free_basis (r,s) h n w
        ==> module_basis r (algebra_module (r,s) h) (IMAGE w {i | i < n})`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[algebra_module] o
    MATCH_MP MODULE_SPAN_ALGEBRA_MODULE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [free_basis]) THEN
  ASM_REWRITE_TAC[module_basis; module_independent; algebra_module;
                  RING_ADDITIVE_GROUP] THEN
  SUBGOAL_THEN `IMAGE (w:num->B) {i | i < n} SUBSET ring_carrier s`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:B->bool`; `c:B->A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?ix:B->num. !x. x IN t ==> ix x < n /\ (w:num->B)(ix x) = x`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      UNDISCH_TAC `t SUBSET IMAGE (w:num->B) {i | i < n}` THEN
      REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `\i. if i IN IMAGE (ix:B->num) t then (c:B->A)((w:num->B) i)
          else ring_0 r` o check (fun th ->
       is_forall(concl th) &&
       type_of(fst(dest_forall(concl th))) = `:num->A`)) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
        REWRITE_TAC[RING_0] THEN
        FIRST_X_ASSUM(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC o
          GEN_REWRITE_RULE I [IN_IMAGE]) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum s {i | i < n}
          (\i. if i IN IMAGE (ix:B->num) t
               then ring_mul s ((h:A->B)((c:B->A)((w:num->B) i))) (w i)
               else ring_0 s)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        FIRST_ASSUM(fun th ->
          REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
        MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[GSYM RING_SUM_RESTRICT_SET] THEN
      SUBGOAL_THEN
       `{i | i IN {i | i < n} /\ i IN IMAGE (ix:B->num) t} = IMAGE ix t`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      UNDISCH_TAC
       `group_sum (ring_additive_group s) t
          (\x. ring_mul s ((h:A->B) ((c:B->A) x)) x) = ring_0 s` THEN
      ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
      ASM_SIMP_TAC[o_THM];
      ALL_TAC] THEN
    DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(ix:B->num) x`) THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[RING_SPAN_SUBSET] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
    is_forall(concl th) && type_of(fst(dest_forall(concl th))) = `:B`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_SPAN_SUM THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_SPAN_MUL THEN
  SUBGOAL_THEN `(c:num->A) i IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC RING_SPAN_INC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The points of T_m = hecke_local_algebra O HA k pl theta. O is a DVR with  *)
(* a residue map pl onto a finite field k, adically complete at the kernel   *)
(* of pl and of characteristic 0, theta : HA -> k, and HA has a free Z-basis *)
(* with nonzero discriminant (which makes the Hecke algebra reduced). T_m is *)
(* local and free over O (HECKE_LOCAL_ALGEBRA_STRUCTURE,                     *)
(* FREE_BASIS_MODULE_BASIS) and reduced (HECKE_LOCAL_ALGEBRA_REDUCED), so    *)
(* FREE_REDUCED_LOCAL_COMPLETE_DVR_POINTS gives local O-algebra maps chi_i : *)
(* T_m -> A_i, i < n, into complete DVRs with finite residue fields and      *)
(* characteristic 0, finite over O with local structure maps, that are       *)
(* jointly injective.                                                        *)
(* ------------------------------------------------------------------------- *)

let HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE = prove
 (`!(O:B ring) (HA:A ring) (k:K ring) (pl:B->K) (theta:A->K) m w.
        residue_map (O,k) pl /\ DVR O /\
        adically_complete O (ring_kernel (O,k) pl) /\
        FINITE(ring_carrier k) /\ ring_char O = 0 /\
        ring_homomorphism(HA,k) theta /\
        free_basis (integer_ring,HA) (ring_of_int HA) m w /\
        ~(basis_discriminant (integer_ring,HA) (ring_of_int HA) m w = &0)
        ==> ?n (A:num->(((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)#
                        ((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)
                        ->bool) ring) hA chi.
              (!i. i < n
                   ==> DVR(A i) /\
                       (?M. maximal_ideal (A i) M /\
                            adically_complete (A i) M /\
                            FINITE(ring_carrier(quotient_ring (A i) M))) /\
                       ring_char(A i) = 0 /\
                       ring_homomorphism(O,A i) (hA i) /\
                       finite_algebra (O,A i) (hA i) /\
                       (!c. c IN ring_carrier O /\ ring_unit (A i) (hA i c)
                            ==> ring_unit O c) /\
                       ring_homomorphism
                        (hecke_local_algebra O HA k pl theta,A i) (chi i) /\
                       (!c. c IN ring_carrier O
                            ==> chi i
                                  (hecke_local_structure O HA k pl theta c) =
                                hA i c) /\
                       (!x. x IN ring_carrier
                                   (hecke_local_algebra O HA k pl theta) /\
                            ring_unit (A i) (chi i x)
                            ==> ring_unit (hecke_local_algebra O HA k pl theta)
                                          x)) /\
              (!x. x IN ring_carrier(hecke_local_algebra O HA k pl theta) /\
                   (!i. i < n ==> chi i x = ring_0 (A i))
                   ==> x = ring_0 (hecke_local_algebra O HA k pl theta))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `k:K ring`; `pl:B->K`;
                 `theta:A->K`] HECKE_LOCAL_ALGEBRA_STRUCTURE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `DVR (O:B ring)` THEN SIMP_TAC[DVR; PID_IMP_NOETHERIAN_RING];
      EXISTS_TAC `IMAGE (w:num->A) {i | i < m}` THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
      MATCH_MP_TAC FREE_BASIS_IMP_MODULE_BASIS THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `k:K ring`; `pl:B->K`;
                 `theta:A->K`; `m:num`; `w:num->A`]
    HECKE_LOCAL_ALGEBRA_REDUCED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `DVR (O:B ring)` THEN
    SIMP_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ABBREV_TAC `Tm = hecke_local_algebra (O:B ring) (HA:A ring) (k:K ring)
                     pl theta` THEN
  ABBREV_TAC `hT = hecke_local_structure (O:B ring) (HA:A ring) (k:K ring)
                     pl theta` THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`O:B ring`;
     `Tm:(((B#A->int)->bool)#((B#A->int)->bool)->bool) ring`;
     `hT:B->((B#A->int)->bool)#((B#A->int)->bool)->bool`;
     `s:(((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool`]
    (REWRITE_RULE[algebra_module] FREE_BASIS_MODULE_BASIS)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC
    `wT:num->((B#A->int)->bool)#((B#A->int)->bool)->bool`) THEN
  MP_TAC(ISPECL [`O:B ring`; `k:K ring`; `pl:B->K`;
     `Tm:(((B#A->int)->bool)#((B#A->int)->bool)->bool) ring`;
     `hT:B->((B#A->int)->bool)#((B#A->int)->bool)->bool`;
     `CARD(s:(((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)`;
     `wT:num->((B#A->int)->bool)#((B#A->int)->bool)->bool`]
    FREE_REDUCED_LOCAL_COMPLETE_DVR_POINTS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RESIDUE_MAP_IMP_LOCAL_RING]; ALL_TAC] THEN
  DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* O-algebra maps out of T_m. For a ring O' with a residue map pl' onto l, a *)
(* homomorphism h : O -> O' with local structure (units of O' in the image   *)
(* come from units of O), and e : k -> l with e o pl = pl' o h on O, every   *)
(* homomorphism psi : T_m -> O' compatible with h is local                   *)
(* (INTEGRAL_LOCAL_ALGEBRA_POINT_LOCAL, T_m being finite over O) and         *)
(* pl'(psi(pi t)) = e(theta t): with pl(c) = theta(t), pi(t) - hT(c) lies in *)
(* the kernel of the residue map of T_m, so psi of it is not a unit of O'.   *)
(* ------------------------------------------------------------------------- *)

let HECKE_LOCAL_ALGEBRA_LOCAL_HOM_RESIDUE = prove
 (`!(O:B ring) (HA:A ring) (k:K ring) (pl:B->K) (theta:A->K)
    (O':C ring) (l:L ring) (pl':C->L) (h:B->C) (e:K->L) psi.
        residue_map (O,k) pl /\ noetherian_ring O /\
        adically_complete O (ring_kernel (O,k) pl) /\
        ring_homomorphism(HA,k) theta /\
        (?b. FINITE b /\
             module_basis integer_ring
               (algebra_module (integer_ring,HA) (ring_of_int HA)) b) /\
        residue_map (O',l) pl' /\ ring_homomorphism(O,O') h /\
        (!c. c IN ring_carrier O /\ ring_unit O' (h c) ==> ring_unit O c) /\
        (!c. c IN ring_carrier O ==> e(pl c) = pl'(h c)) /\
        ring_homomorphism(hecke_local_algebra O HA k pl theta,O') psi /\
        (!c. c IN ring_carrier O
             ==> psi(hecke_local_structure O HA k pl theta c) = h c)
        ==> (!x. x IN ring_carrier(hecke_local_algebra O HA k pl theta) /\
                 ring_unit O' (psi x)
                 ==> ring_unit (hecke_local_algebra O HA k pl theta) x) /\
            (!t. t IN ring_carrier HA
                 ==> pl'(psi(hecke_local_projection O HA k pl theta t)) =
                     e(theta t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `k:K ring`; `pl:B->K`;
                 `theta:A->K`] HECKE_LOCAL_ALGEBRA_STRUCTURE) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `Tm = hecke_local_algebra (O:B ring) (HA:A ring) (k:K ring)
                     pl theta` THEN
  ABBREV_TAC `hT = hecke_local_structure (O:B ring) (HA:A ring) (k:K ring)
                     pl theta` THEN
  ABBREV_TAC `pT = hecke_local_residue (O:B ring) (HA:A ring) (k:K ring)
                     pl theta` THEN
  ABBREV_TAC `piT = hecke_local_projection (O:B ring) (HA:A ring) (k:K ring)
                     pl theta` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL [`O:B ring`;
     `Tm:(((B#A->int)->bool)#((B#A->int)->bool)->bool) ring`;
     `hT:B->((B#A->int)->bool)#((B#A->int)->bool)->bool`;
     `s:(((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool`]
    (REWRITE_RULE[algebra_module] FREE_BASIS_MODULE_BASIS)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC
    `wT:num->((B#A->int)->bool)#((B#A->int)->bool)->bool`) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier Tm /\ ring_unit (O':C ring) (psi x)
        ==> ring_unit (Tm:(((B#A->int)->bool)#((B#A->int)->bool)->bool) ring)
                      x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`O:B ring`; `Tm:(((B#A->int)->bool)#((B#A->int)->bool)->bool) ring`;
      `O':C ring`; `hT:B->((B#A->int)->bool)#((B#A->int)->bool)->bool`;
      `h:B->C`; `psi:(((B#A->int)->bool)#((B#A->int)->bool)->bool)->C`]
     INTEGRAL_LOCAL_ALGEBRA_POINT_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RESIDUE_MAP_IMP_LOCAL_RING];
      ASM_SMT_TAC[RESIDUE_MAP_IMP_LOCAL_RING];
      ASM_SMT_TAC[RESIDUE_MAP_IMP_LOCAL_RING];
      MATCH_MP_TAC FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION THEN
      MATCH_MP_TAC FREE_BASIS_FINITE_ALGEBRA THEN
      MAP_EVERY EXISTS_TAC
       [`CARD(s:(((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)`;
        `wT:num->((B#A->int)->bool)#((B#A->int)->bool)->bool`] THEN
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `t:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(piT:A->((B#A->int)->bool)#((B#A->int)->bool)->bool) t IN
    ring_carrier Tm /\
    (pT:(((B#A->int)->bool)#((B#A->int)->bool)->bool)->K) (piT t) =
    (theta:A->K) t`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `HA:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?c:B. c IN ring_carrier O /\ pl c = (theta:A->K) t`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `residue_map (O,k) (pl:B->K)` THEN
    REWRITE_TAC[residue_map; ring_epimorphism] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `(theta:A->K) t`) THEN
    SUBGOAL_THEN `(theta:A->K) t IN ring_carrier k` (fun th -> REWRITE_TAC[th])
    THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(hT:B->((B#A->int)->bool)#((B#A->int)->bool)->bool) c IN ring_carrier Tm`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `O:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
      (Tm:(((B#A->int)->bool)#((B#A->int)->bool)->bool) ring,k:K ring)
      (pT:(((B#A->int)->bool)#((B#A->int)->bool)->bool)->K) /\
    ring_homomorphism (O':C ring,l:L ring) pl'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `residue_map
          (Tm:(((B#A->int)->bool)#((B#A->int)->bool)->bool) ring,k:K ring)
          (pT:(((B#A->int)->bool)#((B#A->int)->bool)->bool)->K)`;
      UNDISCH_TAC `residue_map (O':C ring,l:L ring) pl'`] THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~ring_unit (Tm:(((B#A->int)->bool)#((B#A->int)->bool)->bool) ring)
       (ring_sub Tm
          ((piT:A->((B#A->int)->bool)#((B#A->int)->bool)->bool) t)
          ((hT:B->((B#A->int)->bool)#((B#A->int)->bool)->bool) c))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Tm:(((B#A->int)->bool)#((B#A->int)->bool)->bool) ring`;
                   `k:K ring`;
                   `pT:(((B#A->int)->bool)#((B#A->int)->bool)->bool)->K`;
                   `ring_sub (Tm:(((B#A->int)->bool)#((B#A->int)->bool)->bool)
                       ring)
                      ((piT:A->((B#A->int)->bool)#((B#A->int)->bool)->bool) t)
                      ((hT:B->((B#A->int)->bool)#((B#A->int)->bool)->bool) c)`]
      RESIDUE_MAP_UNIT) THEN
    ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
      `ring_homomorphism
         (Tm:(((B#A->int)->bool)#((B#A->int)->bool)->bool) ring,k:K ring)
         (pT:(((B#A->int)->bool)#((B#A->int)->bool)->bool)->K)`))
      (CONJ (ASSUME `(piT:A->((B#A->int)->bool)#((B#A->int)->bool)->bool) t IN
                     ring_carrier Tm`)
            (ASSUME `(hT:B->((B#A->int)->bool)#((B#A->int)->bool)->bool) c
                     IN ring_carrier Tm`))] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_SUB_REFL THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `HA:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(psi:(((B#A->int)->bool)#((B#A->int)->bool)->bool)->C)
      (ring_sub (Tm:(((B#A->int)->bool)#((B#A->int)->bool)->bool) ring)
         ((piT:A->((B#A->int)->bool)#((B#A->int)->bool)->bool) t)
         ((hT:B->((B#A->int)->bool)#((B#A->int)->bool)->bool) c)) =
    ring_sub O' (psi (piT t)) ((h:B->C) c)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
      `ring_homomorphism
         (Tm:(((B#A->int)->bool)#((B#A->int)->bool)->bool) ring,O':C ring)
         (psi:(((B#A->int)->bool)#((B#A->int)->bool)->bool)->C)`))
      (CONJ (ASSUME `(piT:A->((B#A->int)->bool)#((B#A->int)->bool)->bool) t IN
                     ring_carrier Tm`)
            (ASSUME `(hT:B->((B#A->int)->bool)#((B#A->int)->bool)->bool) c
                     IN ring_carrier Tm`))] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(psi:(((B#A->int)->bool)#((B#A->int)->bool)->bool)->C)
      ((piT:A->((B#A->int)->bool)#((B#A->int)->bool)->bool) t) IN
    ring_carrier O' /\ (h:B->C) c IN ring_carrier O'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `Tm:(((B#A->int)->bool)#((B#A->int)->bool)->bool) ring`;
      EXISTS_TAC `O:B ring`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~ring_unit (O':C ring) (ring_sub O'
      ((psi:(((B#A->int)->bool)#((B#A->int)->bool)->bool)->C)
         ((piT:A->((B#A->int)->bool)#((B#A->int)->bool)->bool) t))
      ((h:B->C) c))`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      rator(lhs(concl th)) =
        `psi:(((B#A->int)->bool)#((B#A->int)->bool)->bool)->C`)) THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `~ring_unit (Tm:(((B#A->int)->bool)#((B#A->int)->bool)->bool) ring)
         (ring_sub Tm
            ((piT:A->((B#A->int)->bool)#((B#A->int)->bool)->bool) t)
            ((hT:B->((B#A->int)->bool)#((B#A->int)->bool)->bool) c))` THEN
    REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O':C ring`; `l:L ring`; `pl':C->L`;
                 `ring_sub O'
                    ((psi:(((B#A->int)->bool)#((B#A->int)->bool)->bool)->C)
                     ((piT:A->((B#A->int)->bool)#((B#A->int)->bool)->bool) t))
                    ((h:B->C) c)`] RESIDUE_MAP_UNIT) THEN
  ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
    `ring_homomorphism (O':C ring,l:L ring) pl'`))
    (CONJ (ASSUME `(psi:(((B#A->int)->bool)#((B#A->int)->bool)->bool)->C)
                     ((piT:A->((B#A->int)->bool)#((B#A->int)->bool)->bool) t) IN
                   ring_carrier O'`)
          (ASSUME `(h:B->C) c IN ring_carrier O'`))] THEN
  SUBGOAL_THEN
   `(pl':C->L) ((psi:(((B#A->int)->bool)#((B#A->int)->bool)->bool)->C)
       ((piT:A->((B#A->int)->bool)#((B#A->int)->bool)->bool) t)) IN
    ring_carrier l /\ pl'((h:B->C) c) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `O':C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:B` o check (fun th ->
    is_forall(concl th) &&
    is_eq(rand(snd(dest_forall(concl th)))) &&
    is_comb(lhs(rand(snd(dest_forall(concl th))))) &&
    rator(lhs(rand(snd(dest_forall(concl th))))) = `e:K->L`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[]);;
