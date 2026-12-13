(* ========================================================================= *)
(* Bases of fixed vectors for semilinear Galois actions.                     *)
(* For a Galois extension l/k (possibly infinite) and a module V over l      *)
(* with a semilinear action rho of the Galois group in which every vector    *)
(* is fixed by the subgroup fixing some finite subextension E, the l-span    *)
(* of the fixed vectors is all of V; if V is finite free over l, it has a    *)
(* finite basis of fixed vectors. The proof passes to a finite Galois        *)
(* subfield m containing E (normal closure),                                 *)
(* the vectors W fixed by Gal(l/m), and the finite descent lemma             *)
(* MODULE_SPAN_SEMILINEAR_FIXED_POINTS of FLT/normminpoly.ml applied to      *)
(* W over m with the action of Gal(m/k) through lifts to Gal(l/k)            *)
(* (GALOIS_GROUP_RESTRICTION). No new definitions, overloads or infixes.     *)
(* ========================================================================= *)

needs "Library/galois.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "FLT/normminpoly.ml";;
needs "FLT/restrictscalars.ml";;
needs "FLT/finitefreemodule.ml";;

let galoisdescentbasis_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A finite subextension E of a Galois extension l/k lies in a finite        *)
(* Galois subfield of l (a normal closure of E inside l).                    *)
(* ------------------------------------------------------------------------- *)

let FINITE_GALOIS_SUBFIELDS_FINITE_SUBEXTENSION = prove
 (`!(h:A->B) k l E.
        galois_extension(k,l) h /\ E subfield_of l /\
        IMAGE h (ring_carrier k) SUBSET E /\
        finite_extension(k,subfield_generated l E) h
        ==> ?e. e IN finite_galois_subfields(k,l) h /\ E SUBSET e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_FINITELY_GENERATED_EXTENSION) THEN
  REWRITE_TAC[finitely_generated_extension] THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `b:B->bool`]
    FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN TRANS_TAC SUBSET_TRANS `E:B->bool` THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:B->bool` THEN
  REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `IMAGE (h:A->B) (ring_carrier k) UNION b`;
                 `E:B->bool`] SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; UNION_SUBSET] THEN
  DISCH_THEN(MP_TAC o AP_TERM `ring_carrier:B ring->B->bool`) THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[UNION_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Galois descent of spans: for a semilinear action rho of Gal(l/k) on       *)
(* an l-module in which each vector is fixed by the subgroup fixing a        *)
(* finite subextension, the fixed vectors span the module over l.            *)
(* ------------------------------------------------------------------------- *)

let MODULE_SPAN_SEMILINEAR_FIXED_POINTS_GALOIS = prove
 (`!(h:A->B) k l (G:C group) (e:B->C->C) (rho:(B->B)->C->C).
        galois_extension(k,l) h /\ module l (G,e) /\
        (!s. s IN group_carrier(galois_group(k,l) h)
             ==> group_homomorphism(G,G) (rho s)) /\
        (!s a v. s IN group_carrier(galois_group(k,l) h) /\
                 a IN ring_carrier l /\ v IN group_carrier G
                 ==> rho s (e a v) = e (s a) (rho s v)) /\
        (!v. v IN group_carrier G ==> rho I v = v) /\
        (!s t v. s IN group_carrier(galois_group(k,l) h) /\
                 t IN group_carrier(galois_group(k,l) h) /\
                 v IN group_carrier G
                 ==> rho (s o t) v = rho s (rho t v)) /\
        (!v. v IN group_carrier G
             ==> ?E. E subfield_of l /\ IMAGE h (ring_carrier k) SUBSET E /\
                     finite_extension(k,subfield_generated l E) h /\
                     !s. s IN group_carrier(galois_group(k,l) h) /\
                         (!x. x IN E ==> s x = x)
                         ==> rho s v = v)
        ==> module_span l (G,e)
              {v | v IN group_carrier G /\
                   !s. s IN group_carrier(galois_group(k,l) h)
                       ==> rho s v = v} =
            group_carrier G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [GSYM SUBSET_ANTISYM_EQ] THEN
  ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `v:C` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `E:B->bool`]
    FINITE_GALOIS_SUBFIELDS_FINITE_SUBEXTENSION) THEN
  ASM_REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!a. a IN ring_carrier k ==> (h:A->B) a IN m` ASSUME_TAC
  THENL [ASM_SMT_TAC[SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `m SUBSET ring_carrier(l:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `m:B->bool`]
    GALOIS_GROUP_RESTRICTION) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; group_epimorphism] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `m:B->bool`]
    GALOIS_GROUP_RESTRICTION_NORMAL) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_NORMAL_EXTENSION; normal_extension;
                  algebraic_extension];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(galois_group(subfield_generated l m,l) I)
        ==> s IN group_carrier(galois_group(k,l) (h:A->B)) /\
            !x. x IN m ==> s x = x`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:B->B` THEN REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; I_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `W = {w | w IN group_carrier G /\
             !u. u IN group_carrier(galois_group(subfield_generated l m,l) I)
                 ==> (rho:(B->B)->C->C) u w = w}` THEN
  SUBGOAL_THEN
   `!s t w. s IN group_carrier(galois_group(k,l) (h:A->B)) /\
            t IN group_carrier(galois_group(k,l) h) /\
            (!x. x IN m ==> s x = t x) /\ w IN W
            ==> (rho:(B->B)->C->C) s w = rho t w`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(s:B->B) permutes ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC `s IN group_carrier(galois_group(k,l) (h:A->B))` THEN
      SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `inverse (s:B->B) o t IN group_carrier(galois_group(k,l) (h:A->B))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `inverse (s:B->B) o t =
        group_mul (galois_group(k,l) (h:A->B))
                  (group_inv (galois_group(k,l) h) s) t`
      SUBST1_TAC THENL
       [REWRITE_TAC[GALOIS_GROUP]; ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `inverse (s:B->B) o t IN
      group_carrier(galois_group(subfield_generated l m,l) I)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `inverse (s:B->B) o t IN group_carrier(galois_group(k,l) (h:A->B))`
      THEN REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; I_THM; o_THM] THEN
      STRIP_TAC THEN ASM_SMT_TAC[PERMUTES_INVERSES];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:B->B) o (inverse s o (t:B->B)) = t`
    (SUBST1_TAC o SYM) THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN ASM_SMT_TAC[PERMUTES_INVERSES];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s w. s IN group_carrier(galois_group(k,l) (h:A->B)) /\ w IN W
          ==> (rho:(B->B)->C->C) s w IN W`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(w:C) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(w:C) IN W` THEN EXPAND_TAC "W" THEN
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(rho:(B->B)->C->C) s w IN group_carrier G` ASSUME_TAC
    THENL
     [SUBGOAL_THEN `group_homomorphism(G,G) ((rho:(B->B)->C->C) s)` MP_TAC
      THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:B->B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:B->B` o check (is_forall o concl) o
      check (fun th -> free_in `I:B->B` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(rho:(B->B)->C->C) u (rho s w) = rho (u o s) w` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `u o (s:B->B) = group_mul (galois_group(k,l) (h:A->B)) u s`
    SUBST1_TAC THENL [REWRITE_TAC[GALOIS_GROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!tu. tu IN group_carrier(galois_group(k,subfield_generated l m) h)
          ==> ?s. s IN group_carrier(galois_group(k,l) (h:A->B)) /\
                  !x. x IN m ==> s x = tu x`
  MP_TAC THENL
   [SUBGOAL_THEN
     `group_carrier(galois_group(k,subfield_generated l m) (h:A->B)) =
      IMAGE (\f:B->B. \x. if x IN m then f x else x)
            (group_carrier(galois_group(k,l) h))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
    EXISTS_TAC `s:B->B` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `lft:(B->B)->(B->B)`) THEN
  SUBGOAL_THEN `(v:C) IN W` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:B->B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:B->B` o check (is_forall o concl) o
      check (fun th -> free_in `I:B->B` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `module (subfield_generated l m) (G:C group,e:B->C->C)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated l (m:B->bool)`; `l:B ring`; `I:B->B`;
                   `(G:C group,e:B->C->C)`] RESTRICT_SCALARS_MODULE) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION; restrict_scalars;
                    FST; SND; I_THM; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN group_carrier(galois_group(subfield_generated l m,l) I)
        ==> group_homomorphism(G,G) ((rho:(B->B)->C->C) u)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(W:C->bool) subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[group_homomorphism; SUBSET;
      FORALL_IN_IMAGE]) THEN
    DISCH_TAC THEN ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule (subfield_generated l m) (G:C group,e:B->C->C) W`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[submodule; CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
    EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:B`; `x:C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
    X_GEN_TAC `u:B->B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:B->B` o check (is_forall o concl) o
      check (fun th -> free_in `I:B->B` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (m:B->bool)`;
                 `subgroup_generated G (W:C->bool)`; `e:B->C->C`;
                 `\tu:B->B. \w:C. (rho:(B->B)->C->C) (lft tu) w`]
    MODULE_SPAN_SEMILINEAR_FIXED_POINTS) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CARRIER_SUBFIELD_GENERATED_SUBFIELD; ETA_AX] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `tu:B->B` THEN DISCH_TAC THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_BETWEEN_SUBGROUPS THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
      MAP_EVERY X_GEN_TAC [`tu:B->B`; `a:B`; `w:C`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(w:C) IN group_carrier G /\ (a:B) IN ring_carrier l`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[]];
      X_GEN_TAC `w:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(w:C) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `I IN group_carrier(galois_group(k,subfield_generated l m) (h:A->B)) /\
        I IN group_carrier(galois_group(k,l) h)`
      STRIP_ASSUME_TAC THENL
       [SMT_TAC[GALOIS_GROUP; GROUP_ID]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(rho:(B->B)->C->C) I w` THEN
      CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC; ASM_SIMP_TAC[]] THEN
      ASM_SIMP_TAC[I_THM];
      MAP_EVERY X_GEN_TAC [`s:B->B`; `t:B->B`; `w:C`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(w:C) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `s o t IN group_carrier(galois_group(k,subfield_generated l m)
                                (h:A->B)) /\
        (lft s:B->B) o lft t IN group_carrier(galois_group(k,l) h)`
      STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[GALOIS_GROUP; GROUP_MUL]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `(rho:(B->B)->C->C) ((lft:(B->B)->B->B) s o lft t) w` THEN
      CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC; ASM_SIMP_TAC[]] THEN
      ASM_SIMP_TAC[o_THM] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(t:B->B) x IN m` ASSUME_TAC THENL
       [UNDISCH_TAC
         `t IN group_carrier(galois_group(k,subfield_generated l m)
                                (h:A->B))` THEN
        REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
        ASM_SMT_TAC[PERMUTES_IN_IMAGE];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC
   `Tf = {w | w IN W /\
             !tu. tu IN group_carrier(galois_group(k,subfield_generated l m)
                                          (h:A->B))
                   ==> (rho:(B->B)->C->C) (lft tu) w = w}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(Tf:C->bool) SUBSET W` ASSUME_TAC THENL
   [EXPAND_TAC "Tf" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(v:C) IN module_span (l:B ring) (G:C group,e:B->C->C) Tf` MP_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated l (m:B->bool)`; `l:B ring`; `I:B->B`;
                   `(G:C group,e:B->C->C)`; `Tf:C->bool`]
       RESTRICT_SCALARS_MODULE_SPAN_SUBSET) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION; restrict_scalars;
                    FST; SND; I_THM; ETA_AX] THEN
    MATCH_MP_TAC(SET_RULE `(x:C) IN s ==> s SUBSET t ==> x IN t`) THEN
    MP_TAC(ISPECL [`subfield_generated l (m:B->bool)`; `G:C group`;
                   `e:B->C->C`; `W:C->bool`; `Tf:C->bool`]
      MODULE_SPAN_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:C) IN s ==> x IN t`) THEN
  MATCH_MP_TAC MODULE_SPAN_MONO THEN EXPAND_TAC "Tf" THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `w:C` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:C) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(w:C) IN W` THEN UNDISCH_TAC `(W:C->bool) subgroup_of G` THEN
    SIMP_TAC[subgroup_of; SUBSET];
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\x. if x IN m then (s:B->B) x else x) IN
    group_carrier(galois_group(k,subfield_generated l m) (h:A->B))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `IMAGE (\f:B->B. \x. if x IN m then f x else x)
            (group_carrier(galois_group(k,l) (h:A->B))) =
      group_carrier(galois_group(k,subfield_generated l m) h)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `s:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(rho:(B->B)->C->C) (lft (\x. if x IN m then (s:B->B) x else x)) w` THEN
  CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC; ASM_SIMP_TAC[]] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* V finite free over l is finite_free_module l (G,e); rho sigma is an       *)
(* additive map (group_homomorphism(G,G)); the product of the Galois group   *)
(* is composition and its unit is I; a finite subextension E is E            *)
(* subfield_of l containing the image of k with                              *)
(* finite_extension(k,subfield_generated l E) h; the basis is a finite set b *)
(* with module_basis l (G,e) b (its size is the dimension).                  *)
(* ------------------------------------------------------------------------- *)

let MODULE_EXISTS_BASIS_FORALL_SEMILINEAR_APPLY_EQ_OF_ISGALOIS = prove
 (`!(h:A->B) k l (G:C group) (e:B->C->C) (rho:(B->B)->C->C).
        galois_extension(k,l) h /\ module l (G,e) /\
        finite_free_module l (G,e) /\
        (!s. s IN group_carrier(galois_group(k,l) h)
             ==> group_homomorphism(G,G) (rho s)) /\
        (!s a v. s IN group_carrier(galois_group(k,l) h) /\
                 a IN ring_carrier l /\ v IN group_carrier G
                 ==> rho s (e a v) = e (s a) (rho s v)) /\
        (!v. v IN group_carrier G ==> rho I v = v) /\
        (!s t v. s IN group_carrier(galois_group(k,l) h) /\
                 t IN group_carrier(galois_group(k,l) h) /\
                 v IN group_carrier G
                 ==> rho (s o t) v = rho s (rho t v)) /\
        (!v. v IN group_carrier G
             ==> ?E. E subfield_of l /\ IMAGE h (ring_carrier k) SUBSET E /\
                     finite_extension(k,subfield_generated l E) h /\
                     !s. s IN group_carrier(galois_group(k,l) h) /\
                         (!x. x IN E ==> s x = x)
                         ==> rho s v = v)
        ==> ?b. FINITE b /\ module_basis l (G,e) b /\
                !s v. s IN group_carrier(galois_group(k,l) h) /\ v IN b
                      ==> rho s v = v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `G:C group`;
                 `e:B->C->C`; `rho:(B->B)->C->C`]
    MODULE_SPAN_SEMILINEAR_FIXED_POINTS_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_NORMAL_EXTENSION; normal_extension;
                  algebraic_extension; field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `G:C group`; `e:B->C->C`;
    `{v | v IN group_carrier G /\
          !s. s IN group_carrier(galois_group(k,l) (h:A->B))
              ==> (rho:(B->B)->C->C) s v = v}`]
   MODULE_SPANNING_CONTAINS_BASIS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:C->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:C->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `(G:C group,e:B->C->C)`; `b:C->bool`]
      FINITE_FREE_MODULE_BASIS_CARD) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL [ASM_SMT_TAC[field]; SIMP_TAC[]];
    ASM SET_TAC[]]);;

the_interface := galoisdescentbasis_saved_interface;;
