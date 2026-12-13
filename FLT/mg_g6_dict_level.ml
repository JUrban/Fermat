(* ========================================================================= *)
(* The Kummer residue of torsion classes of J_1(M) at a prime q that divides *)
(* M exactly once: the change of level.                                      *)
(*                                                                           *)
(* G6_RHO_LEVEL_UP: data (d,f) of a class at the level n over K_r are data   *)
(* (d,f^m) at the level n m over the same K_r; the residue of a power is the *)
(* power of the residue (LAURENT_GAUSS_RESIDUE_HOMOMORPHISM); and if f is a  *)
(* constant times an n-th power modulo the nonunits of a vertical valuation, *)
(* f^m is a constant times an (n m)-th power there, the constant ct^m having *)
(* again a residue algebraic over the residue field of the constants: the    *)
(* residue field of the constants embeds into that of the valuation, and a   *)
(* power of an algebraic element is algebraic (ALGEBRAIC_OVER_POW).          *)
(*                                                                           *)
(* The valuation ring of K_r and its residue map come from the setting       *)
(* (G6D_KR_VALUATION).                                                       *)
(* ========================================================================= *)

let mg_g6_dict_level_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_dict_local.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_gauss.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curveconstgenus.ml";;
type_invention_error := mg_g6_dict_level_saved_tie;;

let mg_g6_dict_level_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. Powers of data and of residues.                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Data (d,f) at the level n are data (d,f^a) at the level n a.              *)
(* ------------------------------------------------------------------------- *)

let G6D_LEVEL_DATA_POW = prove
 (`!(k:B ring) (h:real->B) (c:C ring) (em:B->C) M n a kr y d f.
        field kr /\
        jone_level_data (k,h) (c,em) M n kr (y,d,f)
        ==> jone_level_data (k,h) (c,em) M (n * a) kr
              (y,d,ring_pow (x1_function_field_bar kr (em o h) M) f a)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[jone_level_data; LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC
   `fk = x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field (fk:g6d_lc ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kr:C ring`; `(em:B->C) o (h:real->B)`; `M:num`]
      X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[field_extension];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:g6d_lc->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`kr:C ring`; `fk:g6d_lc ring`; `laurent_const (kr:C ring)`;
                   `w:g6d_lc->bool`; `f:g6d_lc`; `a:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:g6d_lc->bool` o check (fun th ->
      is_forall(concl th) && free_in `n:num` (concl th))) THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC INT_RING;
    MAP_EVERY EXISTS_TAC
     [`e:(g6d_lb->bool)frag`; `dc:(g6d_lc->bool)frag`;
      `ec:(g6d_lc->bool)frag`; `u:g6d_lc`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Gauss ring is closed under powers and the residue of a power is the   *)
(* power of the residue.                                                     *)
(* ------------------------------------------------------------------------- *)

let LAURENT_GAUSS_RESIDUE_POW = prove
 (`!(k:A ring) w (kf:C ring) pr s f a.
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr) /\
        f IN laurent_gauss_ring (k,w)
               (subfield_generated (laurent_field k) s)
        ==> ring_pow (subfield_generated (laurent_field k) s) f a IN
            laurent_gauss_ring (k,w)
              (subfield_generated (laurent_field k) s) /\
            laurent_gauss_residue (k,w) (kf,pr)
              (ring_pow (subfield_generated (laurent_field k) s) f a) =
            ring_pow (laurent_field kf)
              (laurent_gauss_residue (k,w) (kf,pr) f) a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`;
                 `s:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    LAURENT_GAUSS_RING_SUBRING) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
                 `s:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    LAURENT_GAUSS_RESIDUE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `fn = subfield_generated (laurent_field (k:A ring)) s` THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated fn (laurent_gauss_ring (k:A ring,w) fn)`;
    `f:((1->num)->A)#((1->num)->A)->bool`; `a:num`] RING_POW) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               RING_POW_SUBRING_GENERATED] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o
    SPECL [`f:((1->num)->A)#((1->num)->A)->bool`; `a:num`] o
    MATCH_MP RING_HOMOMORPHISM_POW) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               RING_POW_SUBRING_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* The same for the function field of X_1(M) over k (it is generated as a    *)
(* subfield of the Laurent field); what the setting gives for K_r.           *)
(* ------------------------------------------------------------------------- *)

let G6D_X1_GAUSS_POW = prove
 (`!(k:A ring) w (kf:C ring) pr (gq:real->A) M f a.
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr) /\
        f IN laurent_gauss_ring (k,w) (x1_function_field_bar k gq M)
        ==> ring_pow (x1_function_field_bar k gq M) f a IN
            laurent_gauss_ring (k,w) (x1_function_field_bar k gq M) /\
            laurent_gauss_residue (k,w) (kf,pr)
              (ring_pow (x1_function_field_bar k gq M) f a) =
            ring_pow (laurent_field kf)
              (laurent_gauss_residue (k,w) (kf,pr) f) a`,
  REWRITE_TAC[x1_function_field_bar; laurent_base_change] THEN
  REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC LAURENT_GAUSS_RESIDUE_POW);;

let G6D_RHO_SETTING = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D) r.
        g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr)
        ==> field (padic_unramified_subfield q c hq r) /\
            ring_homomorphism
             (rational_field,padic_unramified_subfield q c hq r) (em o h) /\
            ring_homomorphism (padic_unramified_subfield q c hq r,c) I /\
            valuation_subring (padic_unramified_subfield q c hq r)
              (padic_integral_closure q c hq INTER
               ring_carrier(padic_unramified_subfield q c hq r)) /\
            valuation_residue_map
              (padic_unramified_subfield q c hq r,
               padic_integral_closure q c hq INTER
               ring_carrier(padic_unramified_subfield q c hq r)) (kf,pr)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6D_SETTING_FACTS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [g6_setting]) THEN
  MP_TAC(ISPECL [`c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `q:num`; `r:num`; `(em:B->C) o (h:real->B)`]
    G6D_UNRAMIFIED_SUBFIELD) THEN
  MP_TAC(ISPECL [`c:C ring`;
                 `hq:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `q:num`; `r:num`; `kf:D ring`; `pr:C->D`]
    G6D_KR_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The residue relation at the level n a: the first clause of the change of  *)
(* level, for any exponent a.                                                *)
(* ------------------------------------------------------------------------- *)

let G6D_RHO_POW = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D)
    n a y gr.
        g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\
        g6_rho (k,h) (M,q) (c,hq) em (kf,pr) n y gr
        ==> g6_rho (k,h) (M,q) (c,hq) em (kf,pr) (n * a) y
              (ring_pow (laurent_field kf) gr a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[g6_rho; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:num` THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(g6d_lc->bool)frag`
    (X_CHOOSE_THEN `f:g6d_lc` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `r:num` o MATCH_MP G6D_RHO_SETTING) THEN
  ABBREV_TAC `kr = padic_unramified_subfield q (c:C ring) hq r` THEN
  ABBREV_TAC
   `wr = padic_integral_closure q (c:C ring) hq INTER
         ring_carrier (kr:C ring)` THEN
  ABBREV_TAC
   `fk = x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M` THEN
  MAP_EVERY EXISTS_TAC
   [`d:(g6d_lc->bool)frag`; `ring_pow fk (f:g6d_lc) a`] THEN
  SUBGOAL_THEN `(f:g6d_lc) IN ring_carrier fk` ASSUME_TAC THENL
   [UNDISCH_TAC `(f:g6d_lc) IN laurent_gauss_ring (kr:C ring,wr) fk` THEN
    SIMP_TAC[laurent_gauss_ring; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kr:C ring`; `wr:C->bool`; `kf:D ring`; `pr:C->D`;
                 `(em:B->C) o (h:real->B)`; `M:num`; `f:g6d_lc`; `a:num`]
    G6D_X1_GAUSS_POW) THEN
  MP_TAC(ISPECL [`kr:C ring`; `wr:C->bool`; `kf:D ring`; `pr:C->D`;
                 `(em:B->C) o (h:real->B)`; `M:num`;
                 `ring_inv fk (f:g6d_lc)`; `a:num`]
    G6D_X1_GAUSS_POW) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_POW_INV] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "fk" THEN MATCH_MP_TAC G6D_LEVEL_DATA_POW THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Section 2. Powers modulo the nonunits of a valuation ring.                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* In a valuation ring, x = y modulo the nonunits gives x^a = y^a modulo     *)
(* the nonunits.                                                             *)
(* ------------------------------------------------------------------------- *)

let VALUATION_NONUNITS_POW_SUB = prove
 (`!(fn:A ring) vw x y a.
        valuation_subring fn vw /\ x IN vw /\ y IN vw /\
        ring_sub fn x y IN valuation_nonunits fn vw
        ==> ring_sub fn (ring_pow fn x a) (ring_pow fn y a) IN
            valuation_nonunits fn vw`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALUATION_NONUNITS_CLAUSES) THEN
  SUBGOAL_THEN `!z:A. z IN vw ==> z IN ring_carrier fn` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SPEC_TAC(`a:num`,`a:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[ring_pow; RING_SUB_REFL; RING_1]; ALL_TAC] THEN
  REWRITE_TAC[ring_pow] THEN
  SUBGOAL_THEN
   `ring_sub fn (ring_mul fn x (ring_pow fn x a))
                (ring_mul fn y (ring_pow fn y a)):A =
    ring_add fn
     (ring_mul fn x (ring_sub fn (ring_pow fn x a) (ring_pow fn y a)))
     (ring_mul fn (ring_sub fn x y) (ring_pow fn y a))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_sub r (ring_mul r x xa) (ring_mul r y ya):A =
      ring_add r (ring_mul r x (ring_sub r xa ya))
                 (ring_mul r (ring_sub r x y) ya)`) THEN
    ASM_SIMP_TAC[RING_POW];
    ASM_MESON_TAC[IN_SUBRING_POW]]);;

(* ========================================================================= *)
(* Section 3. Algebraic residues at a valuation over a valuation of the      *)
(* constants.                                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let w be a valuation subring of k and vw one of fn, and cst : k -> fn a   *)
(* ring homomorphism that maps w into vw and the nonunits of w into those of *)
(* vw. Then the residue field of w embeds into the residue field of vw       *)
(* (QUOTIENT_RING_UNIVERSAL).                                                *)
(* ------------------------------------------------------------------------- *)

let VALUATION_RESIDUE_FIELD_EMBEDDING = prove
 (`!(k:A ring) w (fn:B ring) vw (cst:A->B).
        valuation_subring k w /\ valuation_subring fn vw /\
        ring_homomorphism (k,fn) cst /\
        (!a. a IN w ==> cst a IN vw) /\
        (!a. a IN valuation_nonunits k w
             ==> cst a IN valuation_nonunits fn vw)
        ==> ?io. field_extension
                  (quotient_ring (subring_generated k w)
                                 (valuation_nonunits k w),
                   quotient_ring (subring_generated fn vw)
                                 (valuation_nonunits fn vw)) io /\
                 !a. a IN w
                     ==> io (ring_coset (subring_generated k w)
                               (valuation_nonunits k w) a) =
                         ring_coset (subring_generated fn vw)
                               (valuation_nonunits fn vw) (cst a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `maximal_ideal (subring_generated (k:A ring) w)
                  (valuation_nonunits k w) /\
    maximal_ideal (subring_generated (fn:B ring) vw)
                  (valuation_nonunits fn vw) /\
    ring_carrier (subring_generated (k:A ring) w) = w /\
    ring_carrier (subring_generated (fn:B ring) vw) = vw /\
    valuation_nonunits (k:A ring) w SUBSET w`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_NONUNITS_MAXIMAL_IDEAL;
                 VALUATION_NONUNITS_CLAUSES] THEN
    CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    ASM_SMT_TAC[valuation_subring];
    ALL_TAC] THEN
  ABBREV_TAC `rw = subring_generated (k:A ring) w` THEN
  ABBREV_TAC `mw = valuation_nonunits (k:A ring) w` THEN
  ABBREV_TAC `rv = subring_generated (fn:B ring) vw` THEN
  ABBREV_TAC `mv = valuation_nonunits (fn:B ring) vw` THEN
  SUBGOAL_THEN `ring_ideal (rw:A ring) mw /\ ring_ideal (rv:B ring) mv`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (rw:A ring,rv:B ring) cst` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["rw"; "rv"] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rw:A ring`; `quotient_ring (rv:B ring) mv`; `mw:A->bool`;
                 `ring_coset (rv:B ring) mv o (cst:A->B)`]
    QUOTIENT_RING_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `rv:B ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
      REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM; o_THM] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(a:A) IN w` ASSUME_TAC THENL
       [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `io:(A->bool)->(B->bool)` THEN
  REWRITE_TAC[o_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[field_extension] THEN ASM_SIMP_TAC[FIELD_QUOTIENT_RING] THEN
  MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING; FIELD_IMP_NONTRIVIAL_RING]);;

(* ------------------------------------------------------------------------- *)
(* In that situation, with io the embedding of the residue fields: a         *)
(* polynomial p with coefficients in w takes a value among the nonunits of   *)
(* vw at t exactly when its reduction vanishes at the residue of t           *)
(* (RING_COSET_POLY_EXTEND, POLY_EXTEND_COMPOSE_COEFFS).                     *)
(* ------------------------------------------------------------------------- *)

let VALUATION_RESIDUE_POLY_EVAL = prove
 (`!(k:A ring) w (fn:B ring) vw (cst:A->B) io t p.
        valuation_subring k w /\ valuation_subring fn vw /\
        ring_homomorphism (k,fn) cst /\
        (!a. a IN w ==> cst a IN vw) /\
        field_extension
         (quotient_ring (subring_generated k w) (valuation_nonunits k w),
          quotient_ring (subring_generated fn vw)
                        (valuation_nonunits fn vw)) io /\
        (!a. a IN w
             ==> io (ring_coset (subring_generated k w)
                       (valuation_nonunits k w) a) =
                 ring_coset (subring_generated fn vw)
                       (valuation_nonunits fn vw) (cst a)) /\
        t IN vw /\ p IN ring_carrier(poly_ring k (:1)) /\ (!m. p m IN w)
        ==> (poly_extend (k,fn) cst (\i:1. t) p IN valuation_nonunits fn vw <=>
             poly_extend
              (quotient_ring (subring_generated k w) (valuation_nonunits k w),
               quotient_ring (subring_generated fn vw)
                             (valuation_nonunits fn vw)) io
              (\i:1. ring_coset (subring_generated fn vw)
                       (valuation_nonunits fn vw) t)
              (ring_coset (subring_generated k w) (valuation_nonunits k w) o
               p) =
             ring_0 (quotient_ring (subring_generated fn vw)
                                   (valuation_nonunits fn vw)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `maximal_ideal (subring_generated (k:A ring) w)
                  (valuation_nonunits k w) /\
    maximal_ideal (subring_generated (fn:B ring) vw)
                  (valuation_nonunits fn vw) /\
    ring_carrier (subring_generated (k:A ring) w) = w /\
    ring_carrier (subring_generated (fn:B ring) vw) = vw /\
    w subring_of (k:A ring) /\ vw subring_of (fn:B ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_NONUNITS_MAXIMAL_IDEAL] THEN
    SUBGOAL_THEN `w subring_of (k:A ring) /\ vw subring_of (fn:B ring)`
    MP_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(p:(1->num)->A) IN
    ring_carrier(poly_ring (subring_generated (k:A ring) w) (:1))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_CARRIER_POLY_SUBRING_GENERATED; IN_INTER;
                 IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated (k:A ring) w,fn:B ring) cst`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `rw = subring_generated (k:A ring) w` THEN
  ABBREV_TAC `mw = valuation_nonunits (k:A ring) w` THEN
  ABBREV_TAC `rv = subring_generated (fn:B ring) vw` THEN
  ABBREV_TAC `mv = valuation_nonunits (fn:B ring) vw` THEN
  SUBGOAL_THEN `ring_ideal (rw:A ring) mw /\ ring_ideal (rv:B ring) mv`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`rw:A ring`; `quotient_ring (rw:A ring) mw`;
    `quotient_ring (rv:B ring) mv`; `ring_coset (rw:A ring) mw`;
    `io:(A->bool)->(B->bool)`; `\i:1. ring_coset (rv:B ring) mv t`;
    `p:(1->num)->A`] POLY_EXTEND_COMPOSE_COEFFS) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`rw:A ring`; `quotient_ring (rv:B ring) mv`; `(:1)`;
    `(io:(A->bool)->(B->bool)) o ring_coset (rw:A ring) mw`;
    `ring_coset (rv:B ring) mv o (cst:A->B)`;
    `\i:1. ring_coset (rv:B ring) mv t`;
    `\i:1. ring_coset (rv:B ring) mv t`; `p:(1->num)->A`]
    POLY_EXTEND_EQ) THEN
  ASM_SIMP_TAC[o_THM; IN_UNIV] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `rv:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`rw:A ring`; `fn:B ring`; `cst:A->B`; `vw:B->bool`;
                 `mv:B->bool`; `t:B`; `p:(1->num)->A`]
    RING_COSET_POLY_EXTEND) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (SUBST1_TAC o SYM)) THEN
  EXPAND_TAC "rw" THEN REWRITE_TAC[POLY_EXTEND_FROM_SUBRING_GENERATED] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of a polynomial in one variable are its values.          *)
(* ------------------------------------------------------------------------- *)

let FORALL_COEFF_IN = prove
 (`!(p:(1->num)->A) s. (!i. coeff i p IN s) <=> (!m. p m IN s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COEFF] THEN EQ_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:1->num` THEN
  SUBGOAL_THEN `m = (\v:1. (m:1->num) one)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[one]; ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* So an element t of vw is a root, modulo the nonunits, of a polynomial     *)
(* over w with a unit coefficient exactly when its residue is algebraic      *)
(* over the residue field of w. For the converse the coefficients of a       *)
(* polynomial over the residue field are lifted to w, 0 to 0.                *)
(* ------------------------------------------------------------------------- *)

let VALUATION_RESIDUE_ALGEBRAIC = prove
 (`!(k:A ring) w (fn:B ring) vw (cst:A->B) io t.
        valuation_subring k w /\ valuation_subring fn vw /\
        ring_homomorphism (k,fn) cst /\
        (!a. a IN w ==> cst a IN vw) /\
        field_extension
         (quotient_ring (subring_generated k w) (valuation_nonunits k w),
          quotient_ring (subring_generated fn vw)
                        (valuation_nonunits fn vw)) io /\
        (!a. a IN w
             ==> io (ring_coset (subring_generated k w)
                       (valuation_nonunits k w) a) =
                 ring_coset (subring_generated fn vw)
                       (valuation_nonunits fn vw) (cst a)) /\
        t IN vw
        ==> ((?p. p IN ring_carrier(poly_ring k (:1)) /\
                  (!i. coeff i p IN w) /\
                  (?i. ~(coeff i p IN valuation_nonunits k w)) /\
                  poly_extend (k,fn) cst (\i:1. t) p IN
                  valuation_nonunits fn vw) <=>
             algebraic_over
              (quotient_ring (subring_generated k w) (valuation_nonunits k w),
               quotient_ring (subring_generated fn vw)
                             (valuation_nonunits fn vw)) io
              (ring_coset (subring_generated fn vw)
                          (valuation_nonunits fn vw) t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `fn:B ring`; `vw:B->bool`;
                 `cst:A->B`; `io:(A->bool)->(B->bool)`; `t:B`]
    VALUATION_RESIDUE_POLY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `maximal_ideal (subring_generated (k:A ring) w)
                  (valuation_nonunits k w) /\
    maximal_ideal (subring_generated (fn:B ring) vw)
                  (valuation_nonunits fn vw) /\
    ring_carrier (subring_generated (k:A ring) w) = w /\
    ring_carrier (subring_generated (fn:B ring) vw) = vw /\
    w subring_of (k:A ring) /\ vw subring_of (fn:B ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_NONUNITS_MAXIMAL_IDEAL] THEN
    SUBGOAL_THEN `w subring_of (k:A ring) /\ vw subring_of (fn:B ring)`
    MP_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:(1->num)->A.
        p IN ring_carrier(poly_ring (subring_generated (k:A ring) w) (:1)) <=>
        p IN ring_carrier(poly_ring k (:1)) /\ (!m. p m IN w)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_CARRIER_POLY_SUBRING_GENERATED; IN_INTER;
                 IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `rw = subring_generated (k:A ring) w` THEN
  ABBREV_TAC `mw = valuation_nonunits (k:A ring) w` THEN
  ABBREV_TAC `rv = subring_generated (fn:B ring) vw` THEN
  ABBREV_TAC `mv = valuation_nonunits (fn:B ring) vw` THEN
  SUBGOAL_THEN
   `ring_ideal (rw:A ring) mw /\ ring_ideal (rv:B ring) mv /\
    ring_homomorphism (rw,quotient_ring rw mw) (ring_coset (rw:A ring) mw) /\
    ring_homomorphism (rv,quotient_ring rv mv) (ring_coset (rv:B ring) mv)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  REWRITE_TAC[algebraic_over] THEN
  SUBGOAL_THEN
   `ring_coset (rv:B ring) mv t IN ring_carrier(quotient_ring rv mv)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `rv:B ring` THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!m. (p:(1->num)->A) m IN w` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM FORALL_COEFF_IN]; ALL_TAC] THEN
    EXISTS_TAC `ring_coset (rw:A ring) mw o (p:(1->num)->A)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `rw:A ring` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[CONJUNCT2 POLY_RING; POLY_0] THEN
      DISCH_THEN(MP_TAC o C AP_THM `\v:1. (i:num)`) THEN
      REWRITE_TAC[o_THM; GSYM COEFF] THEN
      ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL];
      FIRST_X_ASSUM(fun th ->
        MP_TAC(SPEC `p:(1->num)->A` th) THEN ASM_SIMP_TAC[] THEN NO_TAC)];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `qb:(1->num)->(A->bool)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?pre. pre (ring_0 (quotient_ring (rw:A ring) mw)) = ring_0 k /\
          !u. u IN ring_carrier(quotient_ring rw mw)
              ==> pre u IN w /\ ring_coset rw mw (pre u:A) = u`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\u. if u = ring_0 (quotient_ring (rw:A ring) mw) then ring_0 k
          else @a:A. a IN w /\ ring_coset rw mw a = u` THEN
    REWRITE_TAC[] THEN X_GEN_TAC `u:A->bool` THEN DISCH_TAC THEN
    COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o check (fun th ->
        free_in `mw:A->bool` (concl th))) THEN
      EXPAND_TAC "rw" THEN REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      CONV_TAC SELECT_CONV THEN
      UNDISCH_TAC `(u:A->bool) IN ring_carrier(quotient_ring rw mw)` THEN
      ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_RING; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `(pre:(A->bool)->A) o (qb:(1->num)->(A->bool))` THEN
  SUBGOAL_THEN
   `(!m. (qb:(1->num)->(A->bool)) m IN
         ring_carrier(quotient_ring (rw:A ring) mw)) /\
    FINITE {m | ~(qb m = ring_0 (quotient_ring rw mw))} /\
    (!m. ~(monomial (:1) m) ==> qb m = ring_0 (quotient_ring rw mw))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(qb:(1->num)->(A->bool)) IN
      ring_carrier(poly_ring (quotient_ring (rw:A ring) mw) (:1))` THEN
    REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. (pre:(A->bool)->A) ((qb:(1->num)->(A->bool)) m) IN w /\
        ring_coset (rw:A ring) mw (pre (qb m)) = qb m`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(pre:(A->bool)->A) o (qb:(1->num)->(A->bool)) IN
    ring_carrier(poly_ring k (:1)) /\
    (!m. (pre o qb) m IN w) /\
    ring_coset (rw:A ring) mw o (pre o qb) = qb`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM; o_THM] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC
         `{m | ~((qb:(1->num)->(A->bool)) m =
                 ring_0 (quotient_ring (rw:A ring) mw))}` THEN
        ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ASM_SMT_TAC[]];
      ASM_REWRITE_TAC[o_THM];
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN ASM_REWRITE_TAC[o_THM]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FORALL_COEFF_IN] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `~((qb:(1->num)->(A->bool)) =
        ring_0 (poly_ring (quotient_ring (rw:A ring) mw) (:1)))` THEN
    REWRITE_TAC[CONJUNCT2 POLY_RING; POLY_0] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [FUN_EQ_THM] THEN
    REWRITE_TAC[NOT_FORALL_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `m:1->num`) THEN
    EXISTS_TAC `(m:1->num) one` THEN REWRITE_TAC[COEFF; o_THM] THEN
    SUBGOAL_THEN `(\v:1. (m:1->num) one) = m` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[one]; ALL_TAC] THEN
    MP_TAC(ISPECL [`rw:A ring`; `mw:A->bool`;
                   `(pre:(A->bool)->A) ((qb:(1->num)->(A->bool)) m)`]
      RING_COSET_EQ_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[QUOTIENT_RING_0];
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `(pre:(A->bool)->A) o (qb:(1->num)->(A->bool))` th) THEN
      ASM_REWRITE_TAC[] THEN NO_TAC)]);;

(* ------------------------------------------------------------------------- *)
(* Hence a power of such a root is such a root: the residue of a power is    *)
(* the power of the residue, and powers of algebraic elements are algebraic  *)
(* (ALGEBRAIC_OVER_POW).                                                     *)
(* ------------------------------------------------------------------------- *)

let VALUATION_RESIDUE_ROOT_POW = prove
 (`!(k:A ring) w (fn:B ring) vw (cst:A->B) t a.
        valuation_subring k w /\ valuation_subring fn vw /\
        ring_homomorphism (k,fn) cst /\
        (!x. x IN w ==> cst x IN vw) /\
        (!x. x IN valuation_nonunits k w
             ==> cst x IN valuation_nonunits fn vw) /\
        t IN vw /\
        (?p. p IN ring_carrier(poly_ring k (:1)) /\
             (!i. coeff i p IN w) /\
             (?i. ~(coeff i p IN valuation_nonunits k w)) /\
             poly_extend (k,fn) cst (\i:1. t) p IN valuation_nonunits fn vw)
        ==> ?p. p IN ring_carrier(poly_ring k (:1)) /\
                (!i. coeff i p IN w) /\
                (?i. ~(coeff i p IN valuation_nonunits k w)) /\
                poly_extend (k,fn) cst (\i:1. ring_pow fn t a) p IN
                valuation_nonunits fn vw`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `fn:B ring`; `vw:B->bool`;
                 `cst:A->B`] VALUATION_RESIDUE_FIELD_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `io:(A->bool)->(B->bool)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `vw subring_of (fn:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow fn (t:B) a IN vw` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBRING_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `fn:B ring`; `vw:B->bool`;
                 `cst:A->B`; `io:(A->bool)->(B->bool)`;
                 `ring_pow fn (t:B) a`] VALUATION_RESIDUE_ALGEBRAIC) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `fn:B ring`; `vw:B->bool`;
                 `cst:A->B`; `io:(A->bool)->(B->bool)`; `t:B`]
    VALUATION_RESIDUE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated (fn:B ring) vw,
      quotient_ring (subring_generated fn vw) (valuation_nonunits fn vw))
     (ring_coset (subring_generated fn vw) (valuation_nonunits fn vw)) /\
    ring_carrier (subring_generated (fn:B ring) vw) = vw`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN
    MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN
    ASM_SIMP_TAC[VALUATION_NONUNITS_MAXIMAL_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated (fn:B ring) vw`;
    `quotient_ring (subring_generated (fn:B ring) vw)
                   (valuation_nonunits fn vw)`;
    `ring_coset (subring_generated (fn:B ring) vw)
                (valuation_nonunits fn vw)`] RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
  DISCH_THEN(MP_TAC o SPECL [`t:B`; `a:num`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC ALGEBRAIC_OVER_POW THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Section 4. The change of level upwards.                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A function f that is, at every vertical valuation other than the Gauss    *)
(* valuation, congruent to ct ps^n with ps a unit and the residue of ct      *)
(* algebraic over the residue field of the constants, has its power f^a      *)
(* congruent to ct^a ps^(n a), and the residue of ct^a is algebraic.         *)
(* ------------------------------------------------------------------------- *)

let G6D_VERTICAL_KUMMER_TRIVIAL_POW = prove
 (`!(k:C ring) w (fn:g6d_lc ring) jf f n a.
        valuation_subring k w /\
        ring_homomorphism (k,fn) (laurent_const k) /\
        f IN ring_carrier fn /\
        vertical_kummer_trivial n (k,w) fn jf f
        ==> vertical_kummer_trivial (n * a) (k,w) fn jf (ring_pow fn f a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[vertical_kummer_trivial] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2"))))) THEN
  SUBGOAL_THEN
   `!vw. vertical_valuation (k:C ring,w) fn jf vw
         ==> vw subring_of fn /\ f IN vw /\
             ring_pow fn (f:g6d_lc) a IN vw /\
             ring_inv fn (ring_pow fn f a) IN vw`
  (LABEL_TAC "c3") THENL
   [X_GEN_TAC `vw:g6d_lc->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "c1" (MP_TAC o SPEC `vw:g6d_lc->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [vertical_valuation]) THEN
    SUBGOAL_THEN `(vw:g6d_lc->bool) subring_of fn` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_INV_POW; IN_SUBRING_POW];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "c3" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  X_GEN_TAC `vw:g6d_lc->bool` THEN STRIP_TAC THEN
  REMOVE_THEN "c2" (MP_TAC o SPEC `vw:g6d_lc->bool`) THEN
  REMOVE_THEN "c3" (MP_TAC o SPEC `vw:g6d_lc->bool`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [vertical_valuation]) THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:g6d_lc` (X_CHOOSE_THEN `ct:g6d_lc`
   (X_CHOOSE_THEN `p:(1->num)->C`
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
  SUBGOAL_THEN `!z:g6d_lc. z IN vw ==> z IN ring_carrier fn` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:C ring`; `w:C->bool`; `fn:g6d_lc ring`;
                 `vw:g6d_lc->bool`; `laurent_const (k:C ring)`;
                 `ct:g6d_lc`; `a:num`] VALUATION_RESIDUE_ROOT_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `p:(1->num)->C` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `p2:(1->num)->C`
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))] THEN
  MAP_EVERY EXISTS_TAC
   [`ps:g6d_lc`; `ring_pow fn (ct:g6d_lc) a`; `p2:(1->num)->C`] THEN
  ASM_SIMP_TAC[IN_SUBRING_POW] THEN
  SUBGOAL_THEN
   `ring_mul fn (ring_pow fn (ct:g6d_lc) a) (ring_pow fn ps (n * a)) =
    ring_pow fn (ring_mul fn ct (ring_pow fn ps n)) a`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_MUL];
    MATCH_MP_TAC VALUATION_NONUNITS_POW_SUB THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW]]);;

(* ------------------------------------------------------------------------- *)
(* The good residue relation at the level n a, for any exponent a.           *)
(* ------------------------------------------------------------------------- *)

let G6D_RHO_GOOD_POW = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D)
    n a y gr.
        g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\
        g6_rho_good (k,h) (M,q) (c,hq) em (kf,pr) n y gr
        ==> g6_rho_good (k,h) (M,q) (c,hq) em (kf,pr) (n * a) y
              (ring_pow (laurent_field kf) gr a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[g6_rho_good; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:num` THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(g6d_lc->bool)frag`
    (X_CHOOSE_THEN `f:g6d_lc` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `r:num` o MATCH_MP G6D_RHO_SETTING) THEN
  ABBREV_TAC `kr = padic_unramified_subfield q (c:C ring) hq r` THEN
  ABBREV_TAC
   `wr = padic_integral_closure q (c:C ring) hq INTER
         ring_carrier (kr:C ring)` THEN
  ABBREV_TAC
   `fk = x1_function_field_bar (kr:C ring) ((em:B->C) o (h:real->B)) M` THEN
  MAP_EVERY EXISTS_TAC
   [`d:(g6d_lc->bool)frag`; `ring_pow fk (f:g6d_lc) a`] THEN
  SUBGOAL_THEN `(f:g6d_lc) IN ring_carrier fk` ASSUME_TAC THENL
   [UNDISCH_TAC `(f:g6d_lc) IN laurent_gauss_ring (kr:C ring,wr) fk` THEN
    SIMP_TAC[laurent_gauss_ring; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (kr:C ring,fk:g6d_lc ring) (laurent_const kr)`
  ASSUME_TAC THENL
   [EXPAND_TAC "fk" THEN MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kr:C ring`; `wr:C->bool`; `kf:D ring`; `pr:C->D`;
                 `(em:B->C) o (h:real->B)`; `M:num`; `f:g6d_lc`; `a:num`]
    G6D_X1_GAUSS_POW) THEN
  MP_TAC(ISPECL [`kr:C ring`; `wr:C->bool`; `kf:D ring`; `pr:C->D`;
                 `(em:B->C) o (h:real->B)`; `M:num`;
                 `ring_inv fk (f:g6d_lc)`; `a:num`]
    G6D_X1_GAUSS_POW) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_POW_INV] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [EXPAND_TAC "fk" THEN MATCH_MP_TAC G6D_LEVEL_DATA_POW THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC G6D_VERTICAL_KUMMER_TRIVIAL_POW THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The change of level upwards: from the level p^e to the level p^(e+j) the  *)
(* residue is raised to the power p^j.                                       *)
(* ------------------------------------------------------------------------- *)

let G6_RHO_LEVEL_UP = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D)
    p e j y gr.
       g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\
       prime p /\ ~(p = q)
       ==> (g6_rho (k,h) (M,q) (c,hq) em (kf,pr) (p EXP e) y gr
            ==> g6_rho (k,h) (M,q) (c,hq) em (kf,pr) (p EXP (e + j)) y
                  (ring_pow (x1_function_field_c kf M) gr (p EXP j))) /\
           (g6_rho_good (k,h) (M,q) (c,hq) em (kf,pr) (p EXP e) y gr
            ==> g6_rho_good (k,h) (M,q) (c,hq) em (kf,pr) (p EXP (e + j)) y
                  (ring_pow (x1_function_field_c kf M) gr (p EXP j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[EXP_ADD; x1_function_field_c; QEXP_FUNCTION_FIELD_C;
              RING_POW_SUBFIELD_GENERATED] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC G6D_RHO_POW; MATCH_MP_TAC G6D_RHO_GOOD_POW] THEN
  MAP_EVERY EXISTS_TAC [`v:B->bool`; `m:B->bool`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_g6_dict_level_saved_interface;;
type_invention_error := mg_g6_dict_level_saved_tie;;
