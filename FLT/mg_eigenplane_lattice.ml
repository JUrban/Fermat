(* ========================================================================= *)
(* The lattice of the eigenplane of a newform over a complete discrete       *)
(* valuation ring O: the plane of FLT/mg_eigenplane_field.ml over the        *)
(* fraction field of O meets O (x) T (T the Tate module of J_0(M) at p) in a *)
(* free O-module of rank 2.                                                  *)
(*                                                                           *)
(* 1. A lattice G in a vector                                                *)
(*    space H (a module with a finite basis over a principal ideal domain r, *)
(*    carried by a semilinear map th to a basis of H over the fraction field *)
(*    of r) meets a subspace W with a finite basis in a free module of the   *)
(*    same rank, on a basis that th carries to a basis of W                  *)
(*    (MODULE_LATTICE_MATCHED_BASES).                                        *)
(* 2. The Tate module of J_0(n) has a finite basis over the p-adic integers  *)
(*    (TATE_MODULE_JZERO_FINITE_BASIS).                                      *)
(* 3. The lattice of the eigenplane (MG_EIGENPLANE_LATTICE): for a discrete  *)
(*    valuation ring O of characteristic 0 with fraction field fK and        *)
(*    homomorphisms i0 of the p-adic integers and iota of the ring of the    *)
(*    a_l(f) into O, the map theta : O (x) T -> fK (x) T, c (x) x -> c (x)   *)
(*    x, and a basis d of two elements of the O-module of the z in O (x) T   *)
(*    with theta z in the eigenplane, which theta carries to a basis of the  *)
(*    eigenplane.                                                            *)
(*                                                                           *)
(* No new definitions. Numeral priority: num, pinned after the needs; the    *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

needs "FLT/mg_eigenplane_field.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/mg_dvr_finite_free.ml";;

let mg_eigenplane_lattice_saved_interface = !the_interface;;
let mg_eigenplane_lattice_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* A type abbreviation for this file only (removed at the end): the elements *)
(* of a base change to a ring on C of a module on B over a ring on A.        *)

new_type_abbrev("mgl_t",`:(C#B->A)->bool`);;

(* ------------------------------------------------------------------------- *)
(* 1. The lattice of a subspace.                                             *)
(* ------------------------------------------------------------------------- *)

let MODULE_LATTICE_MATCHED_BASES = prove
 (`!(r:A ring) (k:C ring) (h:A->C) (G:B group) (e:A->B->B)
    (H:D group) (f:C->D->D) (th:B->D) b W c.
        PID r /\ field_of_fractions (r,k) h /\
        module r (G,e) /\ module k (H,f) /\
        module_homomorphism r ((G,e),(H,\a. f (h a))) th /\
        FINITE b /\ module_basis r (G,e) b /\
        module_basis k (H,f) (IMAGE th b) /\
        (!x y. x IN b /\ y IN b /\ th x = th y ==> x = y) /\
        submodule k (H,f) W /\
        FINITE c /\ module_basis k (subgroup_generated H W,f) c
        ==> ?d. FINITE d /\ CARD d = CARD c /\
                module_basis r
                 (subgroup_generated G
                   {x | x IN group_carrier G /\ th x IN W},e) d /\
                module_basis k (subgroup_generated H W,f) (IMAGE th d) /\
                (!x y. x IN d /\ y IN d /\ th x = th y ==> x = y)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "pid fof mg mh thh fb bg bh inj sub fc cb" THEN
  USE_THEN "fof" (STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  ABBREV_TAC
   `t1 = module_tensor r
          (algebra_module (r:A ring,k:C ring) h,(G:B group,e:A->B->B))
          (ring_1 k)` THEN
  ABBREV_TAC
   `BM = base_change_module (r:A ring,k:C ring) h (G:B group,e:A->B->B)` THEN
  SUBGOAL_THEN `module k (BM:mgl_t group#(C->mgl_t->mgl_t))`
  (LABEL_TAC "mb") THENL
   [EXPAND_TAC "BM" THEN MATCH_MP_TAC MODULE_BASE_CHANGE_MODULE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The linear map psi of the base change with psi (1 (x) x) = th x. *)
  MP_TAC(ISPECL
   [`r:A ring`; `k:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `H:D group`; `f:C->D->D`; `th:B->D`] BASE_CHANGE_MODULE_UNIVERSAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `psi:mgl_t->D`
   (CONJUNCTS_THEN2 (LABEL_TAC "ph") (LABEL_TAC "pt" o CONJUNCT1))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`; `b:B->bool`]
   MODULE_BASIS_BASE_CHANGE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "bb" o CONJUNCT1) THEN
  USE_THEN "bg" (LABEL_TAC "bsub" o REWRITE_RULE[SUBSET] o
    MATCH_MP MODULE_BASIS_SUBSET) THEN
  (* psi is an isomorphism: it carries a basis to a basis. *)
  SUBGOAL_THEN
   `module_isomorphism k (BM,((H:D group),(f:C->D->D))) (psi:mgl_t->D)`
  (LABEL_TAC "iso") THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISM_MATCHED_BASIS THEN
    EXISTS_TAC `IMAGE (t1:B->mgl_t) b` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN USE_THEN "fb" ACCEPT_TAC;
      SUBGOAL_THEN
       `IMAGE (psi:mgl_t->D) (IMAGE (t1:B->mgl_t) b) = IMAGE (th:B->D) b`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC(SET_RULE
         `(!x:A. x IN s ==> (f:A->B) x = u x) ==> IMAGE f s = IMAGE u s`) THEN
        REWRITE_TAC[o_THM] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        USE_THEN "pt" MATCH_MP_TAC THEN USE_THEN "bsub" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "bh" ACCEPT_TAC];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:B) IN group_carrier G /\ (y:B) IN group_carrier G`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN USE_THEN "bsub" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "pt" (fun pt -> REWRITE_TAC
       [MATCH_MP pt (ASSUME `(x:B) IN group_carrier G`);
        MATCH_MP pt (ASSUME `(y:B) IN group_carrier G`)]) THEN
      DISCH_TAC THEN AP_TERM_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* Its inverse chi; the subspace W' = chi W of the base change and its    *)
  (* basis chi c.                                                           *)
  MP_TAC(ISPECL
   [`k:C ring`; `BM:mgl_t group#(C->mgl_t->mgl_t)`;
    `(H:D group,f:C->D->D)`; `psi:mgl_t->D`]
   MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(X_CHOOSE_THEN `chi:D->mgl_t`
   (CONJUNCTS_THEN2 (LABEL_TAC "ci")
     (CONJUNCTS_THEN2 (LABEL_TAC "cp") (LABEL_TAC "pc")))) THEN
  USE_THEN "sub" (LABEL_TAC "wsub" o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  ABBREV_TAC `W' = IMAGE (chi:D->mgl_t) W` THEN
  MP_TAC(ISPECL
   [`k:C ring`; `H:D group`; `f:C->D->D`;
    `FST(BM:mgl_t group#(C->mgl_t->mgl_t))`;
    `SND(BM:mgl_t group#(C->mgl_t->mgl_t))`; `chi:D->mgl_t`;
    `W:D->bool`; `W':mgl_t->bool`; `\x:D. x`; `\x:mgl_t. x`; `c:D->bool`]
   MODULE_DET_ISOMORPHIC_SUBMODULE) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_HOMOMORPHISM_ID] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sw")
   (CONJUNCTS_THEN2 (LABEL_TAC "cw") (LABEL_TAC "cinj" o CONJUNCT1))) THEN
  (* The lattice of W' in G. *)
  MP_TAC(ISPECL
   [`r:A ring`; `k:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`; `b:B->bool`;
    `W':mgl_t->bool`; `IMAGE (chi:D->mgl_t) c`]
   BASE_CHANGE_MODULE_LATTICE_MATCHED_BASES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN USE_THEN "fc" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:B->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "fd") (CONJUNCTS_THEN2 (LABEL_TAC "cd")
     (CONJUNCTS_THEN2 (LABEL_TAC "dl") (LABEL_TAC "dw"))))) THEN
  SUBGOAL_THEN
   `!x:B. x IN group_carrier G
          ==> (t1:B->mgl_t) x IN
              group_carrier(FST(BM:mgl_t group#(C->mgl_t->mgl_t)))`
  (LABEL_TAC "t1in") THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `k:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
     MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    REWRITE_TAC[FST];
    ALL_TAC] THEN
  (* 1 (x) x lies in W' exactly when th x lies in W. *)
  SUBGOAL_THEN
   `{x:B | x IN group_carrier G /\ (t1:B->mgl_t) x IN W'} =
    {x | x IN group_carrier G /\ (th:B->D) x IN W}`
  (fun eq -> REMOVE_THEN "dl" (LABEL_TAC "dl" o REWRITE_RULE[eq])) THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
    ASM_CASES_TAC `(x:B) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "W'" THEN REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `w:D`
       (CONJUNCTS_THEN2 (LABEL_TAC "xw") (LABEL_TAC "ww"))) THEN
      SUBGOAL_THEN `(th:B->D) x = w` (fun eq -> ASM_REWRITE_TAC[eq]) THEN
      USE_THEN "pt" (fun pt -> REWRITE_TAC
       [GSYM(MATCH_MP pt (ASSUME `(x:B) IN group_carrier G`))]) THEN
      USE_THEN "xw" SUBST1_TAC THEN USE_THEN "pc" MATCH_MP_TAC THEN
      USE_THEN "wsub" MATCH_MP_TAC THEN USE_THEN "ww" ACCEPT_TAC;
      DISCH_TAC THEN EXISTS_TAC `(th:B->D) x` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "pt" (fun pt -> REWRITE_TAC
       [GSYM(MATCH_MP pt (ASSUME `(x:B) IN group_carrier G`))]) THEN
      CONV_TAC SYM_CONV THEN USE_THEN "cp" MATCH_MP_TAC THEN
      USE_THEN "t1in" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* Back to H by psi: W = psi W', and th d = psi (1 (x) d) is a basis.     *)
  SUBGOAL_THEN `IMAGE (psi:mgl_t->D) W' = W` (LABEL_TAC "pw") THENL
   [EXPAND_TAC "W'" THEN REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC(SET_RULE `(!x:A. x IN s ==> f x = x) ==> IMAGE f s = s`) THEN
    REWRITE_TAC[o_THM] THEN X_GEN_TAC `w:D` THEN DISCH_TAC THEN
    USE_THEN "pc" MATCH_MP_TAC THEN USE_THEN "wsub" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:C ring`; `FST(BM:mgl_t group#(C->mgl_t->mgl_t))`;
    `SND(BM:mgl_t group#(C->mgl_t->mgl_t))`; `H:D group`; `f:C->D->D`;
    `psi:mgl_t->D`; `W':mgl_t->bool`; `W:D->bool`; `\x:mgl_t. x`;
    `\x:D. x`; `IMAGE (t1:B->mgl_t) d`]
   MODULE_DET_ISOMORPHIC_SUBMODULE) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_HOMOMORPHISM_ID] THEN ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN USE_THEN "fd" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tb")
   (LABEL_TAC "pinj" o CONJUNCT1)) THEN
  SUBGOAL_THEN `!x:B. x IN d ==> x IN group_carrier G`
  (LABEL_TAC "dsub") THENL
   [USE_THEN "dl" (MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (psi:mgl_t->D) (IMAGE (t1:B->mgl_t) d) = IMAGE (th:B->D) d`
  (fun eq -> REMOVE_THEN "tb" (LABEL_TAC "tb" o REWRITE_RULE[eq])) THENL
   [REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN s ==> (f:A->B) x = u x) ==> IMAGE f s = IMAGE u s`) THEN
    REWRITE_TAC[o_THM] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "pt" MATCH_MP_TAC THEN USE_THEN "dsub" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `d:B->bool` THEN
  USE_THEN "fd" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "dl" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "tb" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [USE_THEN "cd" SUBST1_TAC THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    USE_THEN "fc" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "cinj" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    MATCH_MP_TAC BASE_CHANGE_MODULE_UNIT_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `k:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
      `b:B->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G /\ (y:B) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "dsub" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "pinj" MATCH_MP_TAC THEN
    USE_THEN "pt" (fun pt -> REWRITE_TAC
     [MATCH_MP pt (ASSUME `(x:B) IN group_carrier G`);
      MATCH_MP pt (ASSUME `(y:B) IN group_carrier G`)]) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* 2. The Tate module of J_0(n) has a finite basis over the p-adic integers: *)
(* it is finitely generated and has no torsion.                              *)
(* ------------------------------------------------------------------------- *)

let TATE_MODULE_JZERO_FINITE_BASIS = prove
 (`!(l:B ring) (h:real->B) n p.
     algebraically_closed_field l /\ ring_homomorphism(rational_field,l) h /\
     ~(n = 0) /\ prime p
     ==> ?b. FINITE b /\
             module_basis (padic_integer_ring p)
               (tate_module (jzero l h n) p,
                tate_module_smul (jzero l h n) p) b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(jzero (l:B ring) (h:real->B) n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[jzero] THEN MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
    REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `tate_module (jzero (l:B ring) (h:real->B) n) p`;
    `tate_module_smul (jzero (l:B ring) (h:real->B) n) p`]
   PID_TORSION_FREE_FREE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_PADIC_TATE_MODULE; TATE_MODULE_PADIC_TORSION_FREE;
               MODULE_FINITE_PADIC_INT_TATE_MODULE_JZERO] THEN
  ASM_MESON_TAC[DVR]);;

(* ------------------------------------------------------------------------- *)
(* 3. The lattice of the eigenplane over a discrete valuation ring.          *)
(* ------------------------------------------------------------------------- *)

(* The elements of J_0(M) over a field on Q, and of the base changes of its  *)
(* Tate module to rings on B and on C.                                       *)

new_type_abbrev("mgl_jz",
 `:((((1->num)->Q)#((1->num)->Q)->bool)->bool)frag->bool`);;
new_type_abbrev("mgl_oz",`:(B#(num->mgl_jz)->num->int->bool)->bool`);;
new_type_abbrev("mgl_kz",`:(C#(num->mgl_jz)->num->int->bool)->bool`);;

let MG_EIGENPLANE_LATTICE = prove
 (`!(k:Q ring) (h:real->Q) (O:B ring) M (fm:complex->complex) p sp
    (iota:complex->B) (i0:(num->int->bool)->B) (fK:C ring) (emb:B->C).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ newform M 2 fm /\ qcoefficient (&1) fm 1 = Cx(&1) /\
     prime p /\ FINITE sp /\
     DVR O /\ ring_char O = 0 /\ field_of_fractions (O,fK) emb /\
     ring_homomorphism (padic_integer_ring p,O) i0 /\
     ring_homomorphism
      (subring_generated complex_ring
         {qcoefficient (&1) fm q | prime q /\ ~(q divides M) /\ ~(q IN sp)},O)
             iota
     ==> let tm = (tate_module (jzero k h M) p,
                   tate_module_smul (jzero k h M) p)
         and zp = padic_integer_ring p in
         let go = base_change_module (zp,O) i0 tm
         and bc = base_change_module (zp,fK) (\a. emb (i0 a)) tm
         and hekk = \t. base_change_map (zp,fK) (\a. emb (i0 a)) (tm,tm)
                      (\x (n:num). hecke_module_bar k h M t (x n)) in
         let wl = {w | w IN group_carrier(FST bc) /\
                       !l. prime l /\ ~(l divides M) /\ ~(l IN sp)
                           ==> hekk (hecke_gen l) w =
                               SND bc (emb (iota (qcoefficient (&1) fm l))) w}
                                   in
         ?th d.
           module_homomorphism O (go,(FST bc,(\c. SND bc (emb c)))) th /\
           (!c x. c IN ring_carrier O /\
                  x IN group_carrier(tate_module (jzero k h M) p)
                  ==> th (module_tensor zp (algebra_module (zp,O) i0,tm)
                            c x) =
                      module_tensor zp
                       (algebra_module (zp,fK) (\a. emb (i0 a)),tm)
                       (emb c) x) /\
           d HAS_SIZE 2 /\
           module_basis O
            (subgroup_generated (FST go)
              {z | z IN group_carrier(FST go) /\ th z IN wl},SND go) d /\
           module_basis fK (subgroup_generated (FST bc) wl,SND bc)
            (IMAGE th d) /\
           (!x y. x IN d /\ y IN d /\ th x = th y ==> x = y)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "acf alg mz nf a1 pl fps dvr ch fof hi hio" THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  USE_THEN "fof" (STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  USE_THEN "dvr" (LABEL_TAC "pid" o CONJUNCT1 o REWRITE_RULE[DVR]) THEN
  SUBGOAL_THEN `ring_char (fK:C ring) = 0` (LABEL_TAC "chk") THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    USE_THEN "ch" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (padic_integer_ring p,fK)
      (\a. (emb:B->C) ((i0:(num->int->bool)->B) a)) /\
    ring_homomorphism
     (subring_generated complex_ring
        {qcoefficient (&1) fm q | prime q /\ ~(q divides M) /\ ~(q IN sp)},fK)
     (\z. (emb:B->C) ((iota:complex->B) z))`
  (DESTRUCT_TAC "hj hph") THENL
   [CONJ_TAC THENL
     [USE_THEN "hi" (fun hi -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_COMPOSE
        (CONJ hi (ASSUME `ring_homomorphism (O:B ring,fK:C ring) emb`))));
      USE_THEN "hio" (fun hi -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_COMPOSE
        (CONJ hi (ASSUME `ring_homomorphism (O:B ring,fK:C ring) emb`))))]
    THEN REWRITE_TAC[o_DEF] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field (k:Q ring) /\ ring_homomorphism (rational_field,k) (h:real->Q)`
  (DESTRUCT_TAC "fld hom") THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD THEN
      USE_THEN "acf" ACCEPT_TAC;
      USE_THEN "alg" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [algebraic_extension]) THEN
      REWRITE_TAC[field_extension] THEN
      DISCH_THEN(ACCEPT_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
        CONJUNCT2 o CONJUNCT2)];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(jzero (k:Q ring) (h:real->Q) M)`
  (LABEL_TAC "ab") THENL
   [REWRITE_TAC[jzero] THEN MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
    REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  USE_THEN "ab" (fun ab -> USE_THEN "pl" (fun pl ->
    LABEL_TAC "mt" (MATCH_MP MODULE_PADIC_TATE_MODULE (CONJ ab pl)))) THEN
  (* A finite basis of T, the plane, and the map theta. *)
  MP_TAC(ISPECL [`k:Q ring`; `h:real->Q`; `M:num`; `p:num`]
    TATE_MODULE_JZERO_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:(num->mgl_jz)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "fbs") (LABEL_TAC "bbs"))) THEN
  USE_THEN "bbs" (LABEL_TAC "bsub" o REWRITE_RULE[SUBSET] o
    MATCH_MP MODULE_BASIS_SUBSET) THEN
  MP_TAC(ISPECL
   [`k:Q ring`; `h:real->Q`; `M:num`; `fm:complex->complex`; `p:num`;
    `sp:num->bool`; `fK:C ring`;
    `\a. (emb:B->C) ((i0:(num->int->bool)->B) a)`;
    `\z. (emb:B->C) ((iota:complex->B) z)`]
   MG_EIGENPLANE_TATE_MODULE_JZERO_FIELD) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "sub" (CONJUNCT1 th) THEN MP_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:mgl_kz->bool` (CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o REWRITE_RULE[HAS_SIZE]) (LABEL_TAC "cb"))) THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `padic_integer_ring p`; `O:B ring`; `fK:C ring`;
    `i0:(num->int->bool)->B`;
    `\a. (emb:B->C) ((i0:(num->int->bool)->B) a)`;
    `\a:num->int->bool. a`; `emb:B->C`;
    `(tate_module (jzero (k:Q ring) (h:real->Q) M) p,
      tate_module_smul (jzero k h M) p)`;
    `(tate_module (jzero (k:Q ring) (h:real->Q) M) p,
      tate_module_smul (jzero k h M) p)`;
    `\x:num->mgl_jz. x`] BASE_CHANGE_SEMILINEAR_MAP) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID; MODULE_HOMOMORPHISM_ID; ETA_AX;
                  FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `th:mgl_oz->mgl_kz`
   (CONJUNCTS_THEN2 (LABEL_TAC "tho") (LABEL_TAC "tht" o CONJUNCT1))) THEN
  (* The modules and their bases on both sides. *)
  USE_THEN "hi" (fun hi -> USE_THEN "mt" (fun mt ->
   USE_THEN "bbs" (fun bb -> USE_THEN "fbs" (fun fb ->
    LABEL_TAC "mgo" (MATCH_MP MODULE_BASE_CHANGE_MODULE (CONJ hi mt)) THEN
    LABEL_TAC "bo" (CONJUNCT1(MATCH_MP MODULE_BASIS_BASE_CHANGE_MODULE
      (CONJ hi (CONJ mt (CONJ bb fb))))))))) THEN
  USE_THEN "hj" (fun hj -> USE_THEN "mt" (fun mt ->
   USE_THEN "bbs" (fun bb -> USE_THEN "fbs" (fun fb ->
    let bth = MATCH_MP MODULE_BASIS_BASE_CHANGE_MODULE
      (CONJ hj (CONJ mt (CONJ bb fb))) in
    LABEL_TAC "mbc" (MATCH_MP MODULE_BASE_CHANGE_MODULE (CONJ hj mt)) THEN
    LABEL_TAC "bk" (CONJUNCT1 bth) THEN
    LABEL_TAC "ik" (MP (CONJUNCT2 bth)
      (MATCH_MP FIELD_IMP_NONTRIVIAL_RING
        (ASSUME `field (fK:C ring)`))))))) THEN
  ABBREV_TAC
   `t1o = module_tensor (padic_integer_ring p)
           (algebra_module (padic_integer_ring p,(O:B ring))
              (i0:(num->int->bool)->B),
            (tate_module (jzero (k:Q ring) (h:real->Q) M) p,
             tate_module_smul (jzero k h M) p)) (ring_1 O)` THEN
  ABBREV_TAC
   `t1k = module_tensor (padic_integer_ring p)
           (algebra_module (padic_integer_ring p,(fK:C ring))
              (\a. (emb:B->C) ((i0:(num->int->bool)->B) a)),
            (tate_module (jzero (k:Q ring) (h:real->Q) M) p,
             tate_module_smul (jzero k h M) p)) (ring_1 fK)` THEN
  SUBGOAL_THEN
   `!x:num->mgl_jz. x IN bs ==> (th:mgl_oz->mgl_kz) (t1o x) = t1k x`
  (LABEL_TAC "tt") THENL
   [X_GEN_TAC `x:num->mgl_jz` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["t1o"; "t1k"] THEN
    USE_THEN "tht" (MP_TAC o SPECL [`ring_1 (O:B ring)`; `x:num->mgl_jz`])
    THEN REWRITE_TAC[RING_1] THEN ANTS_TAC THENL
     [USE_THEN "bsub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_1);
    ALL_TAC] THEN
  (* The lattice of the plane. *)
  ABBREV_TAC
   `go = base_change_module (padic_integer_ring p,(O:B ring))
          (i0:(num->int->bool)->B)
          (tate_module (jzero (k:Q ring) (h:real->Q) M) p,
           tate_module_smul (jzero k h M) p)` THEN
  ABBREV_TAC
   `bc = base_change_module (padic_integer_ring p,(fK:C ring))
          (\a. (emb:B->C) ((i0:(num->int->bool)->B) a))
          (tate_module (jzero (k:Q ring) (h:real->Q) M) p,
           tate_module_smul (jzero k h M) p)` THEN
  USE_THEN "sub" (fun sub ->
    let t = rand(concl sub) in
    ABBREV_TAC(mk_eq(mk_var("wl",type_of t),t))) THEN
  MP_TAC(ISPECL
   [`O:B ring`; `fK:C ring`; `emb:B->C`;
    `FST(go:mgl_oz group#(B->mgl_oz->mgl_oz))`;
    `SND(go:mgl_oz group#(B->mgl_oz->mgl_oz))`;
    `FST(bc:mgl_kz group#(C->mgl_kz->mgl_kz))`;
    `SND(bc:mgl_kz group#(C->mgl_kz->mgl_kz))`;
    `th:mgl_oz->mgl_kz`; `IMAGE (t1o:(num->mgl_jz)->mgl_oz) bs`;
    `wl:mgl_kz->bool`; `c:mgl_kz->bool`] MODULE_LATTICE_MATCHED_BASES) THEN
  ASM_REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN USE_THEN "fbs" ACCEPT_TAC;
      SUBGOAL_THEN
       `IMAGE (th:mgl_oz->mgl_kz) (IMAGE (t1o:(num->mgl_jz)->mgl_oz) bs) =
        IMAGE (t1k:(num->mgl_jz)->mgl_kz) bs`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC(SET_RULE
         `(!x:A. x IN s ==> (f:A->B) x = u x) ==> IMAGE f s = IMAGE u s`) THEN
        REWRITE_TAC[o_THM] THEN USE_THEN "tt" ACCEPT_TAC;
        USE_THEN "bk" ACCEPT_TAC];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `x:num->mgl_jz` THEN DISCH_TAC THEN
      X_GEN_TAC `y:num->mgl_jz` THEN DISCH_TAC THEN
      USE_THEN "tt" (fun tt -> REWRITE_TAC
       [MATCH_MP tt (ASSUME `(x:num->mgl_jz) IN bs`);
        MATCH_MP tt (ASSUME `(y:num->mgl_jz) IN bs`)]) THEN
      DISCH_TAC THEN AP_TERM_TAC THEN USE_THEN "ik" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:mgl_oz->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "fd") (CONJUNCTS_THEN2 (LABEL_TAC "cd")
     (CONJUNCTS_THEN2 (LABEL_TAC "dl") (CONJUNCTS_THEN2 (LABEL_TAC "dw")
       (LABEL_TAC "dinj")))))) THEN
  MAP_EVERY EXISTS_TAC [`th:mgl_oz->mgl_kz`; `d:mgl_oz->bool`] THEN
  ASM_REWRITE_TAC[HAS_SIZE]);;

do_list remove_type_abbrev ["mgl_t"; "mgl_jz"; "mgl_oz"; "mgl_kz"];;
the_interface := mg_eigenplane_lattice_saved_interface;;
type_invention_error := mg_eigenplane_lattice_saved_tie;;
