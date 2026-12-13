(* ========================================================================= *)
(* THE TORIC PART OF THE TORSION OF J_0(N q) AT q IS STABLE UNDER THE        *)
(* DECOMPOSITION GROUP.                                                      *)
(*                                                                           *)
(*  - JZERO_DECOMPOSITION_GROUP_CLASS_FROBENIUS_POW: an                      *)
(*    element of the decomposition group at (v,m) moves a class of J_0(n) as *)
(*    a power of a Frobenius element times an element of the inertia group   *)
(*    does (the class is fixed by the automorphisms that fix a subfield of   *)
(*    finite degree: JZERO_EXISTS_FINITE_FIXING_FIELD; on that subfield the  *)
(*    element is such a product: QBAR_FROBENIUS_POW_MUL_INERTIA_FIXING).     *)
(*  In the setting x0nq_join_setting (FLT/mg_x0inst_setting.ml):             *)
(*  - X0NQ_FROBENIUS_TORIC: a Frobenius element maps toric n into itself: it *)
(*    is an automorphism of the covering (X0NQ_FROBENIUS_AUTOMORPHISM), so   *)
(*    it keeps the good classes and the trivial pair                         *)
(*    (CURVE_COVER_AUTOMORPHISM_TORIC), and it commutes with the Hecke       *)
(*    algebra.                                                               *)
(*  - X0NQ_TORIC_DECOMPOSITION: the decomposition group maps toric n into    *)
(*    itself (the inertia group fixes it: X0NQ_FIN_INERTIA_FIXED).           *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0inst_decomp_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0inst_parts.ml";;
type_invention_error := true;;

let mg_x0inst_decomp_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An element sg of the decomposition group moves a given class x of J_0(n)  *)
(* as a power of a Frobenius element times an element of inertia does: x is  *)
(* fixed by the automorphisms that fix a subfield e of finite degree, and on *)
(* e the element sg agrees with ITER j fr o ti. (The proof of                *)
(* QBAR_DECOMPOSITION_GROUP_PLACE_FROBENIUS_POW with a class in the place of *)
(* a place.)                                                                 *)
(* ------------------------------------------------------------------------- *)

let JZERO_DECOMPOSITION_GROUP_CLASS_FROBENIUS_POW = prove
 (`!(k0:B ring) (hq:real->B) n q v m sg x.
        algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\
        prime q /\ valuation_lies_over k0 (v,m) q /\ ~(n = 0) /\
        sg IN group_carrier(decomposition_group (rational_field,k0) hq m) /\
        x IN group_carrier(jzero k0 hq n)
        ==> ?j fr ti.
              is_frobenius_at (rational_field,k0) hq (v,m) q fr /\
              ti IN group_carrier(inertia_group (rational_field,k0) hq
                                    (subring_generated k0 v) m) /\
              ring_automorphism k0 (ITER j fr o ti) /\
              IMAGE (frag_extend (frag_of o
                 IMAGE (laurent_coeffmap (k0,k0) sg))) x =
              IMAGE (frag_extend (frag_of o
                 IMAGE (laurent_coeffmap (k0,k0) (ITER j fr o ti)))) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[field_extension; ring_monomorphism] o
    CONJUNCT1 o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(rational_field,subfield_generated k0 {}) (hq:real->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[field_extension; FIELD_RATIONAL_FIELD;
                 FIELD_SUBFIELD_GENERATED] THEN
    ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension(subfield_generated k0 {},k0) (I:B->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_CLOSURE_CHAR_0_GALOIS THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`hq:real->B`; `I:B->B`; `rational_field`;
                   `subfield_generated (k0:B ring) {}`; `k0:B ring`]
      ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
    ASM_REWRITE_TAC[I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`] GALOIS_GROUP_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `decomposition_group (rational_field,k0) (hq:real->B) m =
    decomposition_group (subfield_generated k0 {},k0) I m /\
    inertia_group (rational_field,k0) hq (subring_generated k0 v) m =
    inertia_group (subfield_generated k0 {},k0) I (subring_generated k0 v) m`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[decomposition_group; inertia_group]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`; `v:B->bool`; `m:B->bool`]
    QBAR_IS_FROBENIUS_AT_RATIONAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `fr:B->B`) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `n:num`;
                 `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
    JZERO_EXISTS_FINITE_FIXING_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
     (LABEL_TAC "fixW"))))) THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC
   (LAND_CONV o RATOR_CONV o RAND_CONV o RAND_CONV o RAND_CONV)
   [GSYM(MATCH_MP CARRIER_SUBFIELD_GENERATED_SUBFIELD th)]) THEN
  REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `finite_extension(subfield_generated k0 {},subfield_generated k0 e)
                    (I:B->B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`hq:real->B`; `I:B->B`; `rational_field`;
                   `subfield_generated (k0:B ring) {}`;
                   `subfield_generated (k0:B ring) e`]
      FINITE_EXTENSION_EQ_IMAGE) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[IMAGE_I; RATIONAL_FIELD_CLAUSES] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[field_extension; FIELD_SUBFIELD_GENERATED] THEN
    MP_TAC(ISPECL [`subfield_generated (k0:B ring) {}`; `k0:B ring`;
                   `ring_carrier(subfield_generated (k0:B ring) e)`; `I:B->B`]
      RING_MONOMORPHISM_INTO_SUBRING) THEN
    REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED; IMAGE_I] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; field_extension];
      UNDISCH_TAC
       `field_extension (rational_field,subfield_generated k0 e)
                        (hq:real->B)` THEN
      REWRITE_TAC[field_extension; ring_monomorphism; ring_homomorphism] THEN
      ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  (* Everything over the prime subfield.                                   *)
  UNDISCH_TAC `is_frobenius_at (rational_field,k0) hq (v,m) q (fr:B->B)` THEN
  UNDISCH_TAC
   `sg IN group_carrier(decomposition_group (rational_field,k0)
                          (hq:real->B) m)` THEN
  ASM_REWRITE_TAC[is_frobenius_at] THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `fr IN group_carrier(galois_group(subfield_generated k0 {},k0) (I:B->B)) /\
    sg IN group_carrier(galois_group(subfield_generated k0 {},k0) (I:B->B))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`fr IN group_carrier
              (decomposition_group(subfield_generated k0 {},k0) (I:B->B) m)`;
      `sg IN group_carrier
              (decomposition_group(subfield_generated k0 {},k0)
                 (I:B->B) m)`] THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `q:num`; `v:B->bool`; `m:B->bool`; `fr:B->B`;
                 `sg:B->B`; `e:B->bool`]
    QBAR_FROBENIUS_POW_MUL_INERTIA_FIXING) THEN
  ASM_REWRITE_TAC[is_frobenius_at] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `ti:B->B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fix")))) THEN
  SUBGOAL_THEN
   `ti IN group_carrier(galois_group(subfield_generated k0 {},k0) (I:B->B))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ti IN group_carrier
             (inertia_group(subfield_generated k0 {},k0) (I:B->B)
                (subring_generated k0 v) m)` THEN
    REWRITE_TAC[inertia_group] THEN
    MESON_TAC[REWRITE_RULE[SUBSET] GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (galois_group(subfield_generated k0 {},k0) (I:B->B))
      (group_pow (galois_group(subfield_generated k0 {},k0) I) fr j) ti IN
    group_carrier(galois_group(subfield_generated k0 {},k0) I)`
  (LABEL_TAC "a1") THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (galois_group(subfield_generated k0 {},k0) (I:B->B))
     (group_inv (galois_group(subfield_generated k0 {},k0) I)
       (group_mul (galois_group(subfield_generated k0 {},k0) I)
          (group_pow (galois_group(subfield_generated k0 {},k0) I) fr j) ti))
     sg IN
    group_carrier(galois_group(subfield_generated k0 {},k0) I)`
  (LABEL_TAC "a2") THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (galois_group(subfield_generated k0 {},k0) (I:B->B)) fr j =
    ITER j fr`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`galois_group(subfield_generated k0 {},k0) (I:B->B)`;
                   `fr:B->B`; `j:num`] GROUP_POW_FUNCTION_GROUP) THEN
    REWRITE_TAC[CONJUNCT2 GALOIS_GROUP; ITER_COMPOSE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ITER j fr o ti) IN
    group_carrier(galois_group(subfield_generated k0 {},k0) (I:B->B)) /\
    (inverse (ITER j fr o ti) o sg) IN
    group_carrier(galois_group(subfield_generated k0 {},k0) (I:B->B)) /\
    (!c. c IN e ==> (inverse (ITER j (fr:B->B) o ti) o sg) c = c)`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "fix" MP_TAC THEN REMOVE_THEN "a2" MP_TAC THEN
    REMOVE_THEN "a1" MP_TAC THEN
    ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_automorphism k0 (ITER j (fr:B->B) o ti) /\
    (ITER j (fr:B->B) o ti) permutes ring_carrier k0 /\
    ring_automorphism k0 (inverse (ITER j (fr:B->B) o ti) o sg)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_GALOIS_GROUP]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`j:num`; `fr:B->B`; `ti:B->B`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(sg:B->B) = (ITER j fr o (ti:B->B)) o (inverse (ITER j fr o ti) o sg)`
   (fun th -> GEN_REWRITE_TAC
     (LAND_CONV o RATOR_CONV o funpow 5 RAND_CONV) [th])
  THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_INVERSES) THEN
    REWRITE_TAC[o_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `n:num`]
    JZERO_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[group_action; CONJUNCT2 GALOIS_GROUP] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ITER j (fr:B->B) o (ti:B->B)`;
    `inverse (ITER j (fr:B->B) o (ti:B->B)) o (sg:B->B)`;
    `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] o
   CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN USE_THEN "fixW" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE DECOMPOSITION GROUP ON THE TORIC PART.                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A Frobenius element at (v,m) maps toric n into itself.                    *)
(* ------------------------------------------------------------------------- *)

let X0NQ_FROBENIUS_TORIC = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> !n fr x.
              is_frobenius_at (rational_field,k0) hq (v,m) q fr /\
              x IN x0nq_toric k k0 hq N q v red sp mm xs n
              ==> IMAGE (frag_extend (frag_of o
                    IMAGE (laurent_coeffmap (k0,k0) fr))) x IN
                  x0nq_toric k k0 hq N q v red sp mm xs n`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  X0NQ_HECKE_FACTS_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fr") MP_TAC) THEN
  SUBGOAL_THEN
   `fr IN group_carrier(galois_group (rational_field,k0) (hq:real->B))`
  (LABEL_TAC "fg") THENL
   [USE_THEN "dg" MATCH_MP_TAC THEN
    USE_THEN "fr" (MP_TAC o GEN_REWRITE_RULE I [is_frobenius_at]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "gh" (MP_TAC o SPEC `fr:B->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "hf")] THEN
  USE_THEN "hf" (STRIP_ASSUME_TAC o
    REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  (* fr is an automorphism of the covering: good classes, trivial pairs *)
  USE_THEN "set" MP_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "abv"; Xv "sp"; Xv "sppic"; Xv "k"; Xv "red"; Xv "redbar";
    Xv "iota"; Xv "w1"; Xv "r1"; Xv "w2"; Xv "r2"; Xv "mm"; Xv "adom";
    Xv "t1"; Xv "t2"; Xv "qe"; Xv "wd"; Xv "xs"; Xv "fr"]
   X0NQ_FROBENIUS_AUTOMORPHISM THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pe:num->num` (LABEL_TAC "aut" o CONJUNCT1)) THEN
  USE_THEN "cov" (fun cov -> USE_THEN "aut" (fun aut ->
    LABEL_TAC "kg" (REWRITE_RULE[GSYM x0nq_cover_good]
      (MATCH_MP CURVE_COVER_AUTOMORPHISM_KEEPS_GOOD (CONJ cov aut))) THEN
    LABEL_TAC "kt" (REWRITE_RULE[GSYM x0nq_cover_good; GSYM x0nq_cover_pair]
      (MATCH_MP CURVE_COVER_AUTOMORPHISM_TORIC (CONJ cov aut))))) THEN
  X0NQ_JOIN_SETTING_CLOSE_TAC THEN REMOVE_THEN "aut" (K ALL_TAC) THEN
  REWRITE_TAC[x0nq_toric; x0nq_fin] THEN COND_CASES_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; IN_SING] THENL
   [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ft")) ASSUME_TAC) THEN
  SUBGOAL_THEN `x0nq_cover_good (k:A ring) (k0:B ring) hq N q v red sp x`
  (LABEL_TAC "gx") THENL
   [USE_THEN "ft" (MP_TAC o SPEC `ring_1 hecke_alg`) THEN
    REWRITE_TAC[RING_1] THEN
    USE_THEN "md" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL th]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    GEN_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "gc" (MG_X8_SPECL_TAC [Xv "fr"; Xv "t"; Xv "x"]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    CONJ_TAC THENL
     [USE_THEN "kg" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      USE_THEN "md" (fun md -> USE_THEN "hf" (fun hf -> ASM_SIMP_TAC
       [GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW hf);
        MATCH_MP MODULE_SMUL md]))];
    USE_THEN "kt" (MP_TAC o SPEC
     `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The decomposition group at (v,m) maps toric n into itself: an element sg  *)
(* moves a class x of toric n as ITER j fr o ti does, fr a Frobenius element *)
(* and ti in the inertia group; ti fixes x and fr keeps toric n.             *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TORIC_DECOMPOSITION = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> !n sg x.
              sg IN group_carrier
                     (decomposition_group (rational_field,k0) hq m) /\
              x IN x0nq_toric k k0 hq N q v red sp mm xs n
              ==> IMAGE (frag_extend (frag_of o
                    IMAGE (laurent_coeffmap (k0,k0) sg))) x IN
                  x0nq_toric k k0 hq N q v red sp mm xs n`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  X0NQ_HECKE_FACTS_TAC THEN
  USE_THEN "set" (LABEL_TAC "ft" o MATCH_MP X0NQ_FROBENIUS_TORIC) THEN
  USE_THEN "set" (LABEL_TAC "sub" o MATCH_MP X0NQ_TORIC_FIN_SUBGROUPS) THEN
  USE_THEN "set" (LABEL_TAC "fix" o MATCH_MP X0NQ_FIN_INERTIA_FIXED) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) IN
    group_carrier(jzero (k0:B ring) hq (N * q)) /\
    x IN x0nq_fin (k:A ring) k0 hq N q v red sp n`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "sub" (MP_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* sg moves x as a Frobenius power times an element of inertia *)
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N * q`; `q:num`; `v:B->bool`; `m:B->bool`;
    `sg:B->B`;
    `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   JZERO_DECOMPOSITION_GROUP_CLASS_FROBENIUS_POW) THEN
  ANTS_TAC THENL
   [USE_THEN "set" MP_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN
    USE_THEN "pq" (fun th -> MESON_TAC[th; PRIME_0]);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `fr:B->B`
   (X_CHOOSE_THEN `ti:B->B` (CONJUNCTS_THEN2 (LABEL_TAC "fr")
     (CONJUNCTS_THEN2 (LABEL_TAC "ti")
       (CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC)))))) THEN
  SUBGOAL_THEN
   `fr IN group_carrier(galois_group (rational_field,k0) (hq:real->B)) /\
    ti IN group_carrier(galois_group (rational_field,k0) (hq:real->B))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "dg" MATCH_MP_TAC THEN
      USE_THEN "fr" (MP_TAC o GEN_REWRITE_RULE I [is_frobenius_at]) THEN
      SIMP_TAC[];
      USE_THEN "ig" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`] JZERO_GALOIS_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[group_action; CONJUNCT2 GALOIS_GROUP] THEN
  DISCH_THEN(LABEL_TAC "act" o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!j. (ITER j (fr:B->B) o (ti:B->B)) IN
        group_carrier(galois_group (rational_field,k0) (hq:real->B)) /\
        IMAGE (frag_extend (frag_of o
           IMAGE (laurent_coeffmap (k0:B ring,k0) (ITER j fr o ti))))
          (x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) IN
        x0nq_toric (k:A ring) k0 hq N q v red sp mm xs n`
  (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THENL
   [SUBGOAL_THEN `ITER 0 (fr:B->B) o (ti:B->B) = ti` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; ITER]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "fix" (MG_X8_SPECL_TAC [Xv "n"; Xv "x"; Xv "ti"]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `ITER (SUC j) (fr:B->B) o (ti:B->B) = fr o (ITER j fr o ti)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; ITER]; ALL_TAC] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`galois_group (rational_field,k0) (hq:real->B)`; `fr:B->B`;
        `ITER j (fr:B->B) o (ti:B->B)`] GROUP_MUL) THEN
      ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP];
      USE_THEN "act" (MP_TAC o SPECL
       [`fr:B->B`; `ITER j (fr:B->B) o (ti:B->B)`;
        `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "ft" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

the_interface := mg_x0inst_decomp_saved_interface;;
type_invention_error := mg_x0inst_decomp_saved_tie;;
