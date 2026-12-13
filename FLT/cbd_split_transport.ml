(* ========================================================================= *)
(* Transport of the local objects at a prime of l by an element of the       *)
(* Galois group (the Langlands-Tunnell theorem: cyclic base change for GL2   *)
(* by a cuspidal simple trace formula; the first of two files).              *)
(*                                                                           *)
(* Setting: l over k a cyclic extension of number fields of prime degree     *)
(* (cbd_cyclic_extension (k,l) h sg), q a nonzero prime of the integers of   *)
(* l. The element sg maps q onto the prime IMAGE sg q and induces the        *)
(* isomorphism adic_completion_field_hom (O,O) sg q (IMAGE sg q) of the      *)
(* completed fields K_q -> K_(sg q) (O the ring of integers of l); T_q is    *)
(* its entrywise map on 2 x 2 matrices.                                      *)
(*                                                                           *)
(* In the order of the file:                                                 *)
(*  1. Entrywise maps of an isomorphism of topological                       *)
(*     rings on the general linear groups; double cosets and hecke_indicator *)
(*     under an isomorphism of groups; the completions of inverse            *)
(*     isomorphisms of Dedekind domains at a prime; the image of a Haar      *)
(*     measure under an isomorphism of topological groups.                   *)
(*  2. LS_TRANSPORT_LOCAL_GROUP: T_q is an isomorphism of groups and a       *)
(*     homeomorphism GL2(K_q) -> GL2(K_(sg q)), takes the integral group and *)
(*     the Iwahori group onto those at sg q, and is the component at sg q of *)
(*     the action of sg on GL2 of the adeles (LSP_LOCAL_MAPS: with the       *)
(*     inverse map; LSP_INTEGRAL_SET_IMAGE, LSP_IWAHORI_IMAGE,               *)
(*     LSP_LOCAL_AT).                                                        *)
(*  3. LS_TRANSPORT_REGULAR_IWAHORI: the regular Iwahori functions           *)
(*     correspond. The image of the chosen uniformizer is a unit times the   *)
(*     chosen uniformizer (LSP_UNIFORMIZER_TRANSPORT), and the diagonal      *)
(*     matrix of a unit lies in the Iwahori group, so the double cosets      *)
(*     correspond (LSP_REGULAR_INDICATOR, LSP_S_INDICATOR,                   *)
(*     LSP_OM_INDICATOR).                                                    *)
(*  4. The Haar measure: the image of local_haar l q under T_q is local_haar *)
(*     l (IMAGE sg q) (LSP_LOCAL_HAAR_PUSHFORWARD: both are Haar measures    *)
(*     that give the integral group the measure 1), and the two Iwahori      *)
(*     groups have the same volume (LSP_IWAHORI_VOLUME).                     *)
(*                                                                           *)
(* The statements on the Iwahori operators, on conv_op and on pure tensors   *)
(* over l (LS_TRANSPORT_IWAHORI, LS_TRANSPORT_CONV_OP,                       *)
(* LS_TRANSPORT_PURE_TEST_FN, LS_PURE_ABOVE_EXISTS) are in                   *)
(* FLT/cbd_split_transport_pure.ml, which loads this file and uses           *)
(* some of its lemmas (LSP_INTEGERS_ISOMORPHISMS, LSP_S_INDICATOR,           *)
(* LSP_OM_INDICATOR, LSP_EMBED_IN, LSP_IWAHORI_VOLUME).                      *)
(*                                                                           *)
(* Loading: after FLT/cbd_defs.ml, FLT/localhaar.ml (local_haar),            *)
(* FLT/twistedcutshift.ml (the completion of an element of the Galois        *)
(* group) and FLT/splitfibre.ml (a Haar measure is determined by its         *)
(* value on one set). The file sets the numeral priorities after its needs   *)
(* lines and restores the interface at the end; type_invention_error is off  *)
(* for the needs lines and on for the text.                                  *)
(* ========================================================================= *)

let cbd_split_transport_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/localhaar.ml";;
type_invention_error := false;;
needs "FLT/twistedcutshift.ml";;
type_invention_error := false;;
needs "FLT/splitfibre.ml";;
type_invention_error := true;;

let cbd_split_transport_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* Part 1. General lemmas.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Inverse isomorphisms of topological rings give, entrywise, inverse        *)
(* isomorphisms of the general linear groups that are inverse                *)
(* homeomorphisms. (The case of one ring is                                  *)
(* CR_ADELIC_GL_ISOMORPHISMS_RING_MATRIX_MAP of FLT/cbd_real_adelic.ml,      *)
(* which is not in the closure of this file.)                                *)
(* ------------------------------------------------------------------------- *)

let GENERAL_LINEAR_ISOMORPHISMS_RING_MATRIX_MAP = prove
 (`!(r:A ring) (s:B ring) (top:A topology) (top':B topology)
    (f:A->B) (f':B->A).
        ring_homomorphism (r,s) f /\ ring_homomorphism (s,r) f' /\
        (!x. x IN ring_carrier r ==> f'(f x) = x) /\
        (!y. y IN ring_carrier s ==> f(f' y) = y) /\
        topspace top = ring_carrier r /\ topspace top' = ring_carrier s /\
        continuous_map (top,top') f /\ continuous_map (top',top) f'
        ==> group_isomorphisms
              (general_linear_group r:(A^N^N)group,general_linear_group s)
              (ring_matrix_map f,ring_matrix_map f') /\
            homeomorphic_maps
              (general_linear_topology r top:(A^N^N)topology,
               general_linear_topology s top')
              (ring_matrix_map f,ring_matrix_map f')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[group_isomorphisms; homeomorphic_maps;
              TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP;
               CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM RING_MATRIX_MAP_ID] THEN
  MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
  FIRST [EXISTS_TAC `r:A ring`; EXISTS_TAC `s:B ring`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The double coset u c e u of an element c times an element e of the        *)
(* subgroup u is the double coset of c; an isomorphism of groups carries     *)
(* the indicator of the double coset u c u to that of the images.            *)
(* ------------------------------------------------------------------------- *)

let DOUBLE_COSET_RMUL_SUBSET = prove
 (`!(G:A group) u c e.
        u subgroup_of G /\ c IN group_carrier G /\ e IN u
        ==> group_setmul G (right_coset G u (group_mul G c e)) u SUBSET
            group_setmul G (right_coset G u c) u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[subgroup_of; SUBSET] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_DOUBLE_COSET] THEN X_GEN_TAC `x:A` THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `group_mul G e b:A`] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL]);;

let HECKE_INDICATOR_RMUL_SUBGROUP = prove
 (`!(G:A group) u (r0:R ring) c e.
        u subgroup_of G /\ c IN group_carrier G /\ e IN u
        ==> hecke_indicator G u r0 (group_mul G c e) =
            hecke_indicator G u r0 c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_indicator; FUN_EQ_THM] THEN
  X_GEN_TAC `x:A` THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `(e:A) IN group_carrier G /\ group_inv G e IN u`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  EQ_TAC THEN SPEC_TAC(`x:A`,`x:A`) THEN REWRITE_TAC[GSYM SUBSET] THENL
   [MATCH_MP_TAC DOUBLE_COSET_RMUL_SUBSET THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `group_mul G c e:A`;
                   `group_inv G e:A`] DOUBLE_COSET_RMUL_SUBSET) THEN
    ASM_SIMP_TAC[GROUP_MUL; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                 GROUP_MUL_RINV; GROUP_MUL_RID]]);;

let HECKE_INDICATOR_GROUP_ISOMORPHISM = prove
 (`!(G:A group) (H:B group) (f:A->B) u (r0:R ring) c x.
        group_isomorphism (G,H) f /\ u SUBSET group_carrier G /\
        c IN group_carrier G /\ x IN group_carrier G
        ==> hecke_indicator H (IMAGE f u) r0 (f c) (f x) =
            hecke_indicator G u r0 c x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hom"))
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")))
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!y:A. y IN u ==> y IN group_carrier G` (LABEL_TAC "sub")
  THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[hecke_indicator; IN_DOUBLE_COSET] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a':B` (X_CHOOSE_THEN `b':B` MP_TAC)) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a1:A` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b1:A` STRIP_ASSUME_TAC) MP_TAC)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`a1:A`; `b1:A`] THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL];
    DISCH_THEN(X_CHOOSE_THEN `a1:A` (X_CHOOSE_THEN `b1:A`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`(f:A->B) a1`; `(f:A->B) b1`] THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE; GROUP_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Entrywise maps along a commuting square.                                  *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MAP_SQUARE = prove
 (`!(r:A ring) (f1:A->B) (f2:B->D) (f3:A->C) (f4:C->D) (m:A^N^M).
        ring_matrix r m /\
        (!x. x IN ring_carrier r ==> f2(f1 x) = f4(f3 x))
        ==> ring_matrix_map f2 (ring_matrix_map f1 m) =
            ring_matrix_map f4 (ring_matrix_map f3 m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_matrix_map (\x:A. (f2:B->D)(f1 x)) (m:A^N^M)` THEN
  CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
  MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
  EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two irreducible elements of a discrete valuation ring divide the          *)
(* same elements.                                                            *)
(* ------------------------------------------------------------------------- *)

let DVR_IRREDUCIBLE_DIVIDES_EQ = prove
 (`!(R:A ring) p w a.
        DVR R /\ ring_irreducible R p /\ ring_irreducible R w
        ==> (ring_divides R p a <=> ring_divides R w a)`,
  SUBGOAL_THEN
   `!(R:A ring) p w a.
        DVR R /\ ring_irreducible R p /\ ring_irreducible R w /\
        ring_divides R p a
        ==> ring_divides R w a`
   (fun th -> MESON_TAC[th]) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:A ring`; `w:A`; `p:A`] DVR_IRREDUCIBLE_ASSOCIATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC RING_DIVIDES_TRANS THEN EXISTS_TAC `p:A` THEN CONJ_TAC THENL
   [REWRITE_TAC[ring_divides] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[RING_IRREDUCIBLE_IN_CARRIER];
      ASM_MESON_TAC[RING_IRREDUCIBLE_IN_CARRIER];
      EXISTS_TAC `u:A` THEN ASM_MESON_TAC[RING_UNIT_IN_CARRIER]];
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The topology of a completed field lives on its carrier.                   *)
(* ------------------------------------------------------------------------- *)

let TOPSPACE_ADIC_COMPLETION_FIELD_TOPOLOGY = prove
 (`!(r:A ring) P.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
        ==> topspace(adic_completion_field_topology r P) =
            ring_carrier(fraction_ring(adic_completion_ring r P))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  SIMP_TAC[topological_ring]);;

(* ------------------------------------------------------------------------- *)
(* For inverse isomorphisms f, f' of Dedekind domains r, s and a nonzero     *)
(* prime P of r, the completions of f at P and of f' at f(P) are inverse     *)
(* isomorphisms of the completed fields K_P and K_(f P), and inverse         *)
(* homeomorphisms of their topologies.                                       *)
(* ------------------------------------------------------------------------- *)

let ADIC_COMPLETION_FIELD_HOM_ISOMORPHISMS = prove
 (`!(r:A ring) (s:B ring) (f:A->B) (f':B->A) P.
        dedekind_domain r /\ dedekind_domain s /\
        ring_isomorphisms (r,s) (f,f') /\
        prime_ideal r P /\ ~(P = {ring_0 r})
        ==> prime_ideal s (IMAGE f P) /\ ~(IMAGE f P = {ring_0 s}) /\
            IMAGE f' (IMAGE f P) = P /\
            ring_isomorphisms
              (fraction_ring(adic_completion_ring r P),
               fraction_ring(adic_completion_ring s (IMAGE f P)))
              (adic_completion_field_hom (r,s) f P (IMAGE f P),
               adic_completion_field_hom (s,r) f' (IMAGE f P) P) /\
            homeomorphic_maps
              (adic_completion_field_topology r P,
               adic_completion_field_topology s (IMAGE f P))
              (adic_completion_field_hom (r,s) f P (IMAGE f P),
               adic_completion_field_hom (s,r) f' (IMAGE f P) P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RING_ISOMORPHISMS_ISOMORPHISM]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `f:A->B`]
    RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(P:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_IDEAL_IMP_SUBSET THEN
    MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (f':B->A) (IMAGE (f:A->B) P) = P` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(P:A->bool) SUBSET ring_carrier r`;
      `!x:A. x IN ring_carrier r ==> (f':B->A)(f x) = x`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{a:B | a IN ring_carrier s /\ (f':B->A) a IN P} = IMAGE (f:A->B) P`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `r:A ring`; `f':B->A`]
      RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `IMAGE (f:A->B) P` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `f:A->B`; `P:A->bool`;
                 `IMAGE (f:A->B) P`] ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`s:B ring`; `r:A ring`; `f':B->A`; `IMAGE (f:A->B) P`;
                 `P:A->bool`] ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier(fraction_ring(adic_completion_ring r P))
         ==> adic_completion_field_hom (s,r) (f':B->A) (IMAGE f P) P
              (adic_completion_field_hom (r,s) (f:A->B) P (IMAGE f P) x) =
             x) /\
    (!y. y IN ring_carrier
               (fraction_ring(adic_completion_ring s (IMAGE f P)))
         ==> adic_completion_field_hom (r,s) (f:A->B) P (IMAGE f P)
              (adic_completion_field_hom (s,r) (f':B->A) (IMAGE f P) P y) =
             y)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `s:B ring`; `r:A ring`; `f:A->B`; `f':B->A`;
        `P:A->bool`; `IMAGE (f:A->B) P`; `P:A->bool`;
        `x:(num->A->bool)#(num->A->bool)->bool`]
       ADIC_COMPLETION_FIELD_HOM_COMPOSE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`r:A ring`; `r:A ring`; `I:A->A`; `(f':B->A) o (f:A->B)`;
        `P:A->bool`; `P:A->bool`] ADIC_COMPLETION_FIELD_HOM_EQ) THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; o_THM; I_THM] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_I THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`s:B ring`; `r:A ring`; `s:B ring`; `f':B->A`; `f:A->B`;
        `IMAGE (f:A->B) P`; `P:A->bool`; `IMAGE (f:A->B) P`;
        `y:(num->B->bool)#(num->B->bool)->bool`]
       ADIC_COMPLETION_FIELD_HOM_COMPOSE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`s:B ring`; `s:B ring`; `I:B->B`; `(f:A->B) o (f':B->A)`;
        `IMAGE (f:A->B) P`; `IMAGE (f:A->B) P`]
       ADIC_COMPLETION_FIELD_HOM_EQ) THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; o_THM; I_THM] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_I THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topspace(adic_completion_field_topology r (P:A->bool)) =
    ring_carrier(fraction_ring(adic_completion_ring r P)) /\
    topspace(adic_completion_field_topology s (IMAGE (f:A->B) P)) =
    ring_carrier(fraction_ring(adic_completion_ring s (IMAGE f P)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
        ADIC_COMPLETION_FIELD_TOPOLOGY);
      MP_TAC(ISPECL [`s:B ring`; `IMAGE (f:A->B) P`]
        ADIC_COMPLETION_FIELD_TOPOLOGY)] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN SIMP_TAC[topological_ring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map
     (adic_completion_field_topology r P,
      adic_completion_field_topology s (IMAGE f P))
     (adic_completion_field_hom (r,s) (f:A->B) P (IMAGE f P)) /\
    continuous_map
     (adic_completion_field_topology s (IMAGE f P),
      adic_completion_field_topology r P)
     (adic_completion_field_hom (s,r) (f':B->A) (IMAGE f P) P)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[adic_completion_field_hom] THEN CONJ_TAC THEN
    MATCH_MP_TAC DEDEKIND_ADIC_COMPLETION_FIELD_MAP_CONTINUOUS THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ring_isomorphisms; homeomorphic_maps] THEN
  ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

(* The indicator of a double coset u' c' u' of the image group is the        *)
(* indicator of u c u when the image of c is c' times an element of u'.      *)

let HECKE_INDICATOR_ISOMORPHISM_RMUL = prove
 (`!(G:A group) (H:B group) (f:A->B) u u' (r0:R ring) c c' e x.
        group_isomorphism (G,H) f /\ u subgroup_of G /\ IMAGE f u = u' /\
        c IN group_carrier G /\ x IN group_carrier G /\
        c' IN group_carrier H /\ e IN u' /\ f c = group_mul H c' e
        ==> hecke_indicator H u' r0 c' (f x) = hecke_indicator G u r0 c x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `H:B group`; `f:A->B`; `u:A->bool`; `r0:R ring`;
    `c:A`; `x:A`] HECKE_INDICATOR_GROUP_ISOMORPHISM) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC HECKE_INDICATOR_RMUL_SUBGROUP THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "u'" THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `G:A group` THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* The image measure of m under an isomorphism of groups f gives IMAGE f t   *)
(* the measure of t; the image of a Haar measure under an isomorphism of     *)
(* topological groups is the Haar measure with the same normalization. (The  *)
(* second needs HAAR_MEASURE_UNIQUE_NORMALIZED of FLT/splitfibre.ml.)        *)
(* ------------------------------------------------------------------------- *)

let PUSHFORWARD_MEASURE_VALUE_IMAGE = prove
 (`!(G:A group) (H:B group) (f:A->B) (m:A measure_space) t.
        group_isomorphism (G,H) f /\ measure_carrier m = group_carrier G /\
        t SUBSET group_carrier G
        ==> measure_value (pushforward_measure f (group_carrier H) m)
                          (IMAGE f t) =
            measure_value m t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (f:A->B) t SUBSET group_carrier H` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A->B`; `group_carrier (H:B group)`; `m:A measure_space`]
    PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]) THEN
  AP_TERM_TAC THEN ASM SET_TAC[]);;

let HAAR_MEASURE_PUSHFORWARD_NORMALIZED = prove
 (`!(G:A group) (H:B group) top top' (f:A->B) m m' s.
        haar_measure G top m /\ haar_measure H top' m' /\
        second_countable top' /\
        group_isomorphism (G,H) f /\ homeomorphic_map (top,top') f /\
        s SUBSET group_carrier G /\
        measure_value m' (IMAGE f s) = measure_value m s /\
        ~(measure_value m s = &0)
        ==> pushforward_measure f (group_carrier H) m = m'`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HAAR_MEASURE_UNIQUE_NORMALIZED THEN
  MAP_EVERY EXISTS_TAC
   [`H:B group`; `top':B topology`; `IMAGE (f:A->B) s`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC PUSHFORWARD_MEASURE_VALUE_IMAGE THEN
    EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `haar_measure (G:A group) top m` THEN
    REWRITE_TAC[haar_measure; left_invariant_measure] THEN SIMP_TAC[]]);;

(* ========================================================================= *)
(* Part 2. The transport of GL2 of the completion at a prime q of l by an    *)
(* element of the Galois group: LS_TRANSPORT_LOCAL_GROUP.                    *)
(* ========================================================================= *)

(* The inverse of an element of the Galois group, pointwise.                 *)

let LSP_GALOIS_INVERSE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg.
        sg IN group_carrier(galois_group (k,l) h)
        ==> group_inv (galois_group (k,l) h) sg IN
            group_carrier(galois_group (k,l) h) /\
            (!x. group_inv (galois_group (k,l) h) sg (sg x) = x) /\
            (!x. sg(group_inv (galois_group (k,l) h) sg x) = x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
  DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_INVERSES o CONJUNCT1) THEN
  REWRITE_TAC[GALOIS_GROUP] THEN SIMP_TAC[]);;

(* An element of the Galois group and its inverse on the ring of integers.   *)

let LSP_INTEGERS_ISOMORPHISMS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg.
        sg IN group_carrier(galois_group (k,l) h)
        ==> ring_automorphism l sg /\
            ring_automorphism l (group_inv (galois_group (k,l) h) sg) /\
            ring_isomorphism (ring_of_integers l,ring_of_integers l) sg /\
            ring_isomorphism (ring_of_integers l,ring_of_integers l)
              (group_inv (galois_group (k,l) h) sg) /\
            ring_isomorphisms (ring_of_integers l,ring_of_integers l)
              (sg,group_inv (galois_group (k,l) h) sg)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    LSP_GALOIS_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `sg' = group_inv (galois_group (k:A ring,l:B ring) h) sg` THEN
  STRIP_TAC THEN
  REWRITE_TAC[RING_ISOMORPHISMS_ISOMORPHISM; GSYM ring_automorphism] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM;
                IN_GALOIS_GROUP]);;

(* The entrywise maps of the completion of sg at q and of its inverse at     *)
(* IMAGE sg q are inverse isomorphisms of groups and inverse homeomorphisms. *)

let LSP_LOCAL_MAPS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg q.
        number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
        prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l})
        ==> prime_ideal (ring_of_integers l) (IMAGE sg q) /\
            ~(IMAGE sg q = {ring_0 l}) /\
            IMAGE (group_inv (galois_group (k,l) h) sg) (IMAGE sg q) = q /\
            group_isomorphisms
             (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers l) q)),
              general_linear_group
               (fraction_ring
                 (adic_completion_ring (ring_of_integers l) (IMAGE sg q))))
             (ring_matrix_map
               (adic_completion_field_hom
                 (ring_of_integers l,ring_of_integers l) sg q (IMAGE sg q))
              :((num->B->bool)#(num->B->bool)->bool)^2^2
               ->((num->B->bool)#(num->B->bool)->bool)^2^2,
              ring_matrix_map
               (adic_completion_field_hom
                 (ring_of_integers l,ring_of_integers l)
                 (group_inv (galois_group (k,l) h) sg) (IMAGE sg q) q)) /\
            homeomorphic_maps
             (general_linear_topology
               (fraction_ring(adic_completion_ring (ring_of_integers l) q))
               (adic_completion_field_topology (ring_of_integers l) q),
              general_linear_topology
               (fraction_ring
                 (adic_completion_ring (ring_of_integers l) (IMAGE sg q)))
               (adic_completion_field_topology (ring_of_integers l)
                 (IMAGE sg q)))
             (ring_matrix_map
               (adic_completion_field_hom
                 (ring_of_integers l,ring_of_integers l) sg q (IMAGE sg q))
              :((num->B->bool)#(num->B->bool)->bool)^2^2
               ->((num->B->bool)#(num->B->bool)->bool)^2^2,
              ring_matrix_map
               (adic_completion_field_hom
                 (ring_of_integers l,ring_of_integers l)
                 (group_inv (galois_group (k,l) h) sg) (IMAGE sg q) q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    LSP_GALOIS_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `sg' = group_inv (galois_group (k:A ring,l:B ring) h) sg` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_isomorphisms (ring_of_integers l,ring_of_integers l)
                      ((sg:B->B),(sg':B->B))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_ISOMORPHISMS_ISOMORPHISM; GSYM ring_automorphism] THEN
    ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (l:B ring)`; `ring_of_integers (l:B ring)`;
    `sg:B->B`; `sg':B->B`; `q:B->bool`]
   ADIC_COMPLETION_FIELD_HOM_ISOMORPHISMS) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GENERAL_LINEAR_ISOMORPHISMS_RING_MATRIX_MAP THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_isomorphisms; homeomorphic_maps]) THEN
  ASM_SIMP_TAC[TOPSPACE_ADIC_COMPLETION_FIELD_TOPOLOGY;
               DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]);;

(* The image of the integral points under a map that is compatible with an   *)
(* isomorphism of the rings of integers.                                     *)

let LSP_GL_IMAGE_SQUARE = prove
 (`!(r1:A ring) (r2:B ring) (ph:A->B) (j1:A->C) (j2:B->D) (ft:C->D).
        ring_isomorphism (r1,r2) ph /\
        (!y. y IN ring_carrier r1 ==> ft(j1 y) = j2(ph y))
        ==> IMAGE (ring_matrix_map ft)
              (IMAGE (ring_matrix_map j1)
                 (group_carrier(general_linear_group r1):(A^N^N)->bool)) =
            IMAGE (ring_matrix_map j2)
              (group_carrier(general_linear_group r2))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP IMAGE_RING_MATRIX_MAP_GL) THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
  X_GEN_TAC `x:A^N^N` THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; o_THM] THEN
  STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_SQUARE THEN
  EXISTS_TAC `r1:A ring` THEN ASM_SIMP_TAC[]);;

(* The ideal of the chosen irreducible element of a discrete valuation ring  *)
(* corresponds under an isomorphism (it is the maximal ideal).               *)

let LSP_IWAHORI_IDEAL_ISOMORPHISM = prove
 (`!(r1:A ring) (r2:B ring) (ph:A->B) a.
        DVR r1 /\ DVR r2 /\ ring_isomorphism (r1,r2) ph /\
        a IN ring_carrier r1
        ==> (ph a IN ideal_generated r2
                      {ring_pow r2 (@w. ring_irreducible r2 w) 1} <=>
             a IN ideal_generated r1
                   {ring_pow r1 (@w. ring_irreducible r1 w) 1})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_irreducible r1 (@w:A. ring_irreducible r1 w) /\
    ring_irreducible r2 (@w:B. ring_irreducible r2 w)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC DVR_EXISTS_IRREDUCIBLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `p1 = @w:A. ring_irreducible r1 w` THEN
  ABBREV_TAC `p2 = @w:B. ring_irreducible r2 w` THEN
  SUBGOAL_THEN `(p1:A) IN ring_carrier r1 /\ (p2:B) IN ring_carrier r2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IRREDUCIBLE_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_1; IDEAL_GENERATED_SING; IN_ELIM_THM] THEN
  SUBGOAL_THEN `ring_irreducible r2 ((ph:A->B) p1)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r1:A ring`; `r2:B ring`; `ph:A->B`; `p1:A`]
      RING_IRREDUCIBLE_ISOMORPHIC_IMAGE_EQ) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_divides r2 ((ph:A->B) p1) (ph a)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DVR_IRREDUCIBLE_DIVIDES_EQ THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_DIVIDES_ISOMORPHIC_IMAGE_EQ THEN ASM_REWRITE_TAC[]]);;

(* Hence the Iwahori groups (local_congruence_subgroup_0 at the chosen       *)
(* irreducible element, exponent 1) correspond.                              *)

let LSP_CONGRUENCE_SUBGROUP_0_ISOMORPHISM = prove
 (`!(r1:A ring) (r2:B ring) (ph:A->B) (j1:A->C) (j2:B->D) (ft:C->D).
        DVR r1 /\ DVR r2 /\ ring_isomorphism (r1,r2) ph /\
        (!y. y IN ring_carrier r1 ==> ft(j1 y) = j2(ph y))
        ==> IMAGE (ring_matrix_map ft)
              (local_congruence_subgroup_0 r1 j1
                 (@w. ring_irreducible r1 w) 1) =
            local_congruence_subgroup_0 r2 j2
              (@w. ring_irreducible r2 w) 1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[local_congruence_subgroup_0] THEN
  SUBGOAL_THEN
   `!y:A^2^2.
        y IN group_carrier(general_linear_group r1)
        ==> ((ring_matrix_map (ph:A->B) y)$2$1 IN
             ideal_generated r2
               {ring_pow r2 (@w. ring_irreducible r2 w) 1} <=>
             y$2$1 IN
             ideal_generated r1
               {ring_pow r1 (@w. ring_irreducible r1 w) 1})`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A^2^2` THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; ring_matrix] THEN STRIP_TAC THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
    MATCH_MP_TAC LSP_IWAHORI_IDEAL_ISOMORPHISM THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[DIMINDEX_2] THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `i1 = ideal_generated r1
           {ring_pow r1 (@w:A. ring_irreducible r1 w) 1}` THEN
  ABBREV_TAC
   `i2 = ideal_generated r2
           {ring_pow r2 (@w:B. ring_irreducible r2 w) 1}` THEN
  SUBGOAL_THEN
   `{y:B^2^2 | y IN group_carrier(general_linear_group r2) /\
               y$2$1 IN i2} =
    IMAGE (ring_matrix_map (ph:A->B))
     {y:A^2^2 | y IN group_carrier(general_linear_group r1) /\
                y$2$1 IN i1}`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r1:A ring`; `r2:B ring`; `ph:A->B`]
      (INST_TYPE [`:2`,`:N`] IMAGE_RING_MATRIX_MAP_GL)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `z:B^2^2` THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `y:A^2^2` STRIP_ASSUME_TAC) MP_TAC) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      EXISTS_TAC `y:A^2^2` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `y:A^2^2` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[] THEN
      EXISTS_TAC `y:A^2^2` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
  X_GEN_TAC `x:A^2^2` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_GENERAL_LINEAR_GROUP; o_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_MATRIX_MAP_SQUARE THEN
  EXISTS_TAC `r1:A ring` THEN ASM_SIMP_TAC[]);;

(* The integral group and the Iwahori group at q go onto those at IMAGE sg q *)
(* (GALOIS_ADIC_COMPLETION_HOM_ISO of FLT/twistedcutshift.ml: the            *)
(* completion of sg is an isomorphism of the completed rings of integers,    *)
(* compatible with the maps into the completed fields).                      *)

let LSP_INTEGRAL_SET_IMAGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg q.
        number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
        prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l})
        ==> IMAGE (ring_matrix_map
                    (adic_completion_field_hom
                      (ring_of_integers l,ring_of_integers l) sg q
                      (IMAGE sg q)))
                  (local_integral_set l q) =
            local_integral_set l (IMAGE sg q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
    GALOIS_ADIC_COMPLETION_HOM_ISO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
  MATCH_MP_TAC LSP_GL_IMAGE_SQUARE THEN
  EXISTS_TAC
   `adic_completion_ring_hom (ring_of_integers l) (IMAGE sg q)
      (sg:B->B)` THEN
  ASM_REWRITE_TAC[]);;

let LSP_IWAHORI_IMAGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg q.
        number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
        prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l})
        ==> IMAGE (ring_matrix_map
                    (adic_completion_field_hom
                      (ring_of_integers l,ring_of_integers l) sg q
                      (IMAGE sg q)))
                  (cbd_iwahori l q) =
            cbd_iwahori l (IMAGE sg q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
    GALOIS_ADIC_COMPLETION_HOM_ISO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[cbd_iwahori] THEN
  MATCH_MP_TAC LSP_CONGRUENCE_SUBGROUP_0_ISOMORPHISM THEN
  EXISTS_TAC
   `adic_completion_ring_hom (ring_of_integers l) (IMAGE sg q)
      (sg:B->B)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers (l:B ring)`; `q:B->bool`]
      DEDEKIND_ADIC_COMPLETION);
    MP_TAC(ISPECL [`ring_of_integers (l:B ring)`; `IMAGE (sg:B->B) q`]
      DEDEKIND_ADIC_COMPLETION)] THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]);;

(* The component at IMAGE sg q of the action of sg on a matrix over the      *)
(* adeles is the transport of the component at q.                            *)

let LSP_LOCAL_AT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg q x.
        number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
        prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l})
        ==> local_at l (IMAGE sg q) (sigma_adelic_act l sg x) =
            ring_matrix_map
              (adic_completion_field_hom
                (ring_of_integers l,ring_of_integers l) sg q (IMAGE sg q))
              (local_at l q x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_isomorphism (ring_of_integers l,ring_of_integers l) (sg:B->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ring_automorphism] THEN
    ASM_MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[local_at; sigma_adelic_act; ring_matrix_map; adele_transport;
              CART_EQ] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA] THEN
  MATCH_MP_TAC FINITE_ADELE_TRANSPORT_COMPONENT THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* LS_TRANSPORT_LOCAL_GROUP.                                                 *)
(* ------------------------------------------------------------------------- *)

let LS_TRANSPORT_LOCAL_GROUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (q:B->bool).
      cbd_cyclic_extension (k,l) h sg /\
      prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l})
      ==> prime_ideal (ring_of_integers l) (IMAGE sg q) /\
          ~(IMAGE sg q = {ring_0 l}) /\
          group_isomorphism
           (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers l) q)),
            general_linear_group
             (fraction_ring
               (adic_completion_ring (ring_of_integers l) (IMAGE sg q))))
           (ring_matrix_map
             (adic_completion_field_hom
               (ring_of_integers l,ring_of_integers l) sg q (IMAGE sg q))
            :((num->B->bool)#(num->B->bool)->bool)^2^2
             ->((num->B->bool)#(num->B->bool)->bool)^2^2) /\
          homeomorphic_map
           (general_linear_topology
             (fraction_ring(adic_completion_ring (ring_of_integers l) q))
             (adic_completion_field_topology (ring_of_integers l) q),
            general_linear_topology
             (fraction_ring
               (adic_completion_ring (ring_of_integers l) (IMAGE sg q)))
             (adic_completion_field_topology (ring_of_integers l)
               (IMAGE sg q)))
           (ring_matrix_map
             (adic_completion_field_hom
               (ring_of_integers l,ring_of_integers l) sg q (IMAGE sg q))
            :((num->B->bool)#(num->B->bool)->bool)^2^2
             ->((num->B->bool)#(num->B->bool)->bool)^2^2) /\
          IMAGE (ring_matrix_map
                  (adic_completion_field_hom
                    (ring_of_integers l,ring_of_integers l) sg q
                    (IMAGE sg q)))
                (local_integral_set l q) =
          local_integral_set l (IMAGE sg q) /\
          IMAGE (ring_matrix_map
                  (adic_completion_field_hom
                    (ring_of_integers l,ring_of_integers l) sg q
                    (IMAGE sg q)))
                (cbd_iwahori l q) =
          cbd_iwahori l (IMAGE sg q) /\
          (!x. x IN group_carrier(general_linear_group(adele_ring l))
               ==> local_at l (IMAGE sg q) (sigma_adelic_act l sg x) =
                   ring_matrix_map
                    (adic_completion_field_hom
                      (ring_of_integers l,ring_of_integers l) sg q
                      (IMAGE sg q))
                    (local_at l q x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
    LSP_LOCAL_MAPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o
      MATCH_MP GROUP_ISOMORPHISMS_IMP_ISOMORPHISM);
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP HOMEOMORPHIC_MAPS_IMP_MAP);
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
      LSP_INTEGRAL_SET_IMAGE) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
      LSP_IWAHORI_IMAGE) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
      LSP_LOCAL_AT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ========================================================================= *)
(* Part 3. The uniformizer and the double cosets of the Iwahori group:       *)
(* LS_TRANSPORT_REGULAR_IWAHORI.                                             *)
(* ========================================================================= *)

(* A nonzero element of an integral domain is a unit of its field of         *)
(* fractions.                                                                *)

let LSP_FRACTIONATE_UNIT = prove
 (`!(r:A ring) a.
        integral_domain r /\ a IN ring_carrier r /\ ~(a = ring_0 r)
        ==> ring_unit (fraction_ring r)
                      (ring_fractionate r {a | ring_regular r a} a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[fraction_ring] THEN
  MATCH_MP_TAC RING_UNIT_FRACTIONATE THEN
  REWRITE_TAC[RING_MULTSYS_REGULAR; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR]);;

(* An isomorphism of discrete valuation rings takes the chosen irreducible   *)
(* element to a unit times the chosen irreducible element.                   *)

let LSP_UNIFORMIZER = prove
 (`!(r1:A ring) (r2:B ring) (ph:A->B).
        DVR r1 /\ DVR r2 /\ ring_isomorphism (r1,r2) ph
        ==> ?e. ring_unit r2 e /\
                ph (@w. ring_irreducible r1 w) =
                ring_mul r2 (@w. ring_irreducible r2 w) e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_irreducible r1 (@w:A. ring_irreducible r1 w) /\
    ring_irreducible r2 (@w:B. ring_irreducible r2 w)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC DVR_EXISTS_IRREDUCIBLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC DVR_IRREDUCIBLE_ASSOCIATES THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r1:A ring`; `r2:B ring`; `ph:A->B`;
                 `@w:A. ring_irreducible r1 w`]
    RING_IRREDUCIBLE_ISOMORPHIC_IMAGE_EQ) THEN
  ASM_SIMP_TAC[RING_IRREDUCIBLE_IN_CARRIER]);;

(* The matrix diag(e,1) of a unit e of r lies in every group                 *)
(* local_congruence_subgroup_0 of r.                                         *)

let LSP_DIAG_UNIT_IN_CONGRUENCE = prove
 (`!(r:A ring) (k:B ring) (j:A->B) p n e.
        ring_homomorphism (r,k) j /\ ring_unit r e
        ==> ring_mat2 (j e) (ring_0 k) (ring_0 k) (ring_1 k) IN
            local_congruence_subgroup_0 r j p n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  REWRITE_TAC[local_congruence_subgroup_0; IN_IMAGE] THEN
  EXISTS_TAC `ring_mat2 (e:A) (ring_0 r) (ring_0 r) (ring_1 r)` THEN
  ASM_REWRITE_TAC[RING_MATRIX_MAP_MAT2; IN_ELIM_THM;
                  IN_GENERAL_LINEAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RID; RING_MUL_LZERO; RING_SUB_RZERO;
               IN_RING_IDEAL_0; RING_IDEAL_IDEAL_GENERATED]);;

(* The images of the three matrices diag(a^n,1), [0 1; 1 0], [0 1; a 0]      *)
(* under a ring homomorphism ft with ft a = b u.                             *)

let LSP_DIAG_POW_TRANSPORT = prove
 (`!(r:C ring) (r':D ring) (ft:C->D) a b u n.
        ring_homomorphism (r,r') ft /\ a IN ring_carrier r /\
        b IN ring_carrier r' /\ u IN ring_carrier r' /\
        ft a = ring_mul r' b u
        ==> ring_matrix_map ft
              (ring_mat2 (ring_pow r a n) (ring_0 r) (ring_0 r) (ring_1 r)) =
            ring_matrix_mul r'
              (ring_mat2 (ring_pow r' b n) (ring_0 r') (ring_0 r')
                         (ring_1 r'))
              (ring_mat2 (ring_pow r' u n) (ring_0 r') (ring_0 r')
                         (ring_1 r'))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_MAT2; RING_MATRIX_MUL_MAT2; RING_POW;
               RING_0; RING_1; RING_MUL_POW; RING_MUL_RZERO; RING_MUL_LZERO;
               RING_ADD_RZERO; RING_ADD_LZERO; RING_MUL_LID; RING_MUL_RID;
               RING_MUL]);;

let LSP_OM_TRANSPORT = prove
 (`!(r:C ring) (r':D ring) (ft:C->D) a b u.
        ring_homomorphism (r,r') ft /\
        b IN ring_carrier r' /\ u IN ring_carrier r' /\
        ft a = ring_mul r' b u
        ==> ring_matrix_map ft
              (ring_mat2 (ring_0 r) (ring_1 r) a (ring_0 r)) =
            ring_matrix_mul r'
              (ring_mat2 (ring_0 r') (ring_1 r') b (ring_0 r'))
              (ring_mat2 u (ring_0 r') (ring_0 r') (ring_1 r'))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_MAT2; RING_MATRIX_MUL_MAT2;
               RING_0; RING_1; RING_MUL_RZERO; RING_MUL_LZERO;
               RING_ADD_RZERO; RING_ADD_LZERO; RING_MUL_LID; RING_MUL_RID;
               RING_MUL]);;

(* The completed ring of integers at a nonzero prime p of l, its chosen      *)
(* irreducible element and the Iwahori group.                                *)

let LSP_LOCAL_RING_FACTS = prove
 (`!(l:B ring) p.
        number_field l /\ prime_ideal (ring_of_integers l) p /\
        ~(p = {ring_0 l})
        ==> DVR(adic_completion_ring (ring_of_integers l) p) /\
            integral_domain(adic_completion_ring (ring_of_integers l) p) /\
            ring_homomorphism
             (adic_completion_ring (ring_of_integers l) p,
              fraction_ring(adic_completion_ring (ring_of_integers l) p))
             (ring_fractionate (adic_completion_ring (ring_of_integers l) p)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers l) p) a}) /\
            ring_irreducible (adic_completion_ring (ring_of_integers l) p)
             (@wq. ring_irreducible
                    (adic_completion_ring (ring_of_integers l) p) wq) /\
            ring_unit
             (fraction_ring(adic_completion_ring (ring_of_integers l) p))
             (ring_fractionate (adic_completion_ring (ring_of_integers l) p)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers l) p) a}
               (@wq. ring_irreducible
                      (adic_completion_ring (ring_of_integers l) p) wq)) /\
            cbd_iwahori l p subgroup_of
            general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers l) p)) /\
            (!e. ring_unit (adic_completion_ring (ring_of_integers l) p) e
                 ==> ring_mat2
                      (ring_fractionate
                        (adic_completion_ring (ring_of_integers l) p)
                        {a | ring_regular
                              (adic_completion_ring (ring_of_integers l) p)
                              a}
                        e)
                      (ring_0(fraction_ring
                        (adic_completion_ring (ring_of_integers l) p)))
                      (ring_0(fraction_ring
                        (adic_completion_ring (ring_of_integers l) p)))
                      (ring_1(fraction_ring
                        (adic_completion_ring (ring_of_integers l) p))) IN
                     cbd_iwahori l p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (l:B ring)`; `p:B->bool`]
    DEDEKIND_ADIC_COMPLETION) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[cbd_iwahori] THEN
  ABBREV_TAC `op = adic_completion_ring (ring_of_integers (l:B ring)) p` THEN
  SUBGOAL_THEN `integral_domain (op:(num->B->bool)ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (op,fraction_ring op)
      (ring_fractionate op {a:num->B->bool | ring_regular op a})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_irreducible op (@wq:num->B->bool. ring_irreducible op wq)`
  ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN MATCH_MP_TAC DVR_EXISTS_IRREDUCIBLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LSP_FRACTIONATE_UNIT THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_irreducible op (@wq:num->B->bool. ring_irreducible op wq)` THEN
    REWRITE_TAC[ring_irreducible] THEN SIMP_TAC[];
    MATCH_MP_TAC LOCAL_CONGRUENCE_SUBGROUP_0 THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `e:num->B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC LSP_DIAG_UNIT_IN_CONGRUENCE THEN ASM_REWRITE_TAC[]]);;

(* The image of the chosen uniformizer at q is the chosen uniformizer at     *)
(* IMAGE sg q times a unit of the completed ring of integers.                *)

let LSP_UNIFORMIZER_TRANSPORT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg q.
        number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
        prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l})
        ==> ring_homomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers l) q),
              fraction_ring
               (adic_completion_ring (ring_of_integers l) (IMAGE sg q)))
             (adic_completion_field_hom
               (ring_of_integers l,ring_of_integers l) sg q (IMAGE sg q)) /\
            ?e. ring_unit
                 (adic_completion_ring (ring_of_integers l) (IMAGE sg q)) e /\
                adic_completion_field_hom
                 (ring_of_integers l,ring_of_integers l) sg q (IMAGE sg q)
                 (ring_fractionate
                   (adic_completion_ring (ring_of_integers l) q)
                   {a | ring_regular
                         (adic_completion_ring (ring_of_integers l) q) a}
                   (@wq. ring_irreducible
                          (adic_completion_ring (ring_of_integers l) q) wq)) =
                ring_mul
                 (fraction_ring
                   (adic_completion_ring (ring_of_integers l) (IMAGE sg q)))
                 (ring_fractionate
                   (adic_completion_ring (ring_of_integers l) (IMAGE sg q))
                   {a | ring_regular
                         (adic_completion_ring (ring_of_integers l)
                           (IMAGE sg q)) a}
                   (@wq. ring_irreducible
                          (adic_completion_ring (ring_of_integers l)
                            (IMAGE sg q)) wq))
                 (ring_fractionate
                   (adic_completion_ring (ring_of_integers l) (IMAGE sg q))
                   {a | ring_regular
                         (adic_completion_ring (ring_of_integers l)
                           (IMAGE sg q)) a}
                   e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
    GALOIS_ADIC_COMPLETION_HOM_ISO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `q:B->bool`] LSP_LOCAL_RING_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `IMAGE (sg:B->B) q`] LSP_LOCAL_RING_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers (l:B ring)) q`;
    `adic_completion_ring (ring_of_integers (l:B ring)) (IMAGE (sg:B->B) q)`;
    `adic_completion_ring_hom (ring_of_integers l) (IMAGE sg q) (sg:B->B)`]
   LSP_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `e:num->B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASSUM_LIST(fun thl ->
    ASM_SIMP_TAC(mapfilter (MATCH_MP RING_HOMOMORPHISM_MUL) thl @
                 [RING_IRREDUCIBLE_IN_CARRIER; RING_UNIT_IN_CARRIER])));;

(* The three indicators of double cosets of the Iwahori group under an       *)
(* isomorphism ft of fields that takes a to b times the image of a unit of   *)
(* the ring r2 (general form: k1, k2 the fields, u, u' the groups, j2 the    *)
(* map of r2 into k2).                                                       *)

let LSP_REGULAR_INDICATOR = prove
 (`!(r2:B ring) (k1:C ring) (k2:D ring) (j2:B->D) (ft:C->D) u u' a b n x.
        group_isomorphism (general_linear_group k1,general_linear_group k2)
                          (ring_matrix_map ft:C^2^2->D^2^2) /\
        ring_homomorphism (k1,k2) ft /\
        u subgroup_of general_linear_group k1 /\
        IMAGE (ring_matrix_map ft) u = u' /\
        ring_homomorphism (r2,k2) j2 /\
        ring_unit k1 a /\ ring_unit k2 b /\
        (?e. ring_unit r2 e /\ ft a = ring_mul k2 b (j2 e)) /\
        (!e. ring_unit r2 e
             ==> ring_mat2 (j2 e) (ring_0 k2) (ring_0 k2) (ring_1 k2) IN u') /\
        x IN group_carrier(general_linear_group k1)
        ==> hecke_indicator (general_linear_group k2) u' complex_ring
              (ring_mat2 (ring_pow k2 b n) (ring_0 k2) (ring_0 k2)
                         (ring_1 k2))
              (ring_matrix_map ft x) =
            hecke_indicator (general_linear_group k1) u complex_ring
              (ring_mat2 (ring_pow k1 a n) (ring_0 k1) (ring_0 k1)
                         (ring_1 k1))
              x`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HECKE_INDICATOR_ISOMORPHISM_RMUL THEN
  EXISTS_TAC
   `ring_mat2 (ring_pow k2 ((j2:B->D) e) n) (ring_0 k2) (ring_0 k2)
              (ring_1 k2)` THEN
  ASM_REWRITE_TAC[ETA_AX] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_POW; RING_0; RING_1;
                 RING_UNIT_IN_CARRIER; RING_MUL_RID; RING_MUL_LZERO;
                 RING_SUB_RZERO; RING_UNIT_POW];
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_POW; RING_0; RING_1;
                 RING_UNIT_IN_CARRIER; RING_MUL_RID; RING_MUL_LZERO;
                 RING_SUB_RZERO; RING_UNIT_POW];
    SUBGOAL_THEN
     `ring_pow k2 ((j2:B->D) e) n = j2 (ring_pow r2 e n)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(fun th ->
        MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW th)) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_UNIT_POW]];
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    MATCH_MP_TAC LSP_DIAG_POW_TRANSPORT THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_UNIT_IN_CARRIER]]);;

let LSP_S_INDICATOR = prove
 (`!(k1:C ring) (k2:D ring) (ft:C->D) u u' x.
        group_isomorphism (general_linear_group k1,general_linear_group k2)
                          (ring_matrix_map ft:C^2^2->D^2^2) /\
        ring_homomorphism (k1,k2) ft /\
        u subgroup_of general_linear_group k1 /\
        IMAGE (ring_matrix_map ft) u = u' /\
        x IN group_carrier(general_linear_group k1)
        ==> hecke_indicator (general_linear_group k2) u' complex_ring
              (ring_mat2 (ring_0 k2) (ring_1 k2) (ring_1 k2) (ring_0 k2))
              (ring_matrix_map ft x) =
            hecke_indicator (general_linear_group k1) u complex_ring
              (ring_mat2 (ring_0 k1) (ring_1 k1) (ring_1 k1) (ring_0 k1))
              x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  MP_TAC(ISPECL
   [`general_linear_group (k1:C ring):(C^2^2)group`;
    `general_linear_group (k2:D ring):(D^2^2)group`;
    `ring_matrix_map (ft:C->D):C^2^2->D^2^2`; `u:C^2^2->bool`;
    `complex_ring`;
    `ring_mat2 (ring_0 k1) (ring_1 k1) (ring_1 k1) (ring_0 (k1:C ring))`;
    `x:C^2^2`] HECKE_INDICATOR_GROUP_ISOMORPHISM) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; RING_MATRIX_MAP_MAT2] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  SIMP_TAC[RING_0; RING_1; RING_MUL_LZERO; RING_MUL_LID; RING_SUB_LZERO;
           RING_UNIT_NEG; RING_UNIT_1]);;

let LSP_OM_INDICATOR = prove
 (`!(r2:B ring) (k1:C ring) (k2:D ring) (j2:B->D) (ft:C->D) u u' a b x.
        group_isomorphism (general_linear_group k1,general_linear_group k2)
                          (ring_matrix_map ft:C^2^2->D^2^2) /\
        ring_homomorphism (k1,k2) ft /\
        u subgroup_of general_linear_group k1 /\
        IMAGE (ring_matrix_map ft) u = u' /\
        ring_homomorphism (r2,k2) j2 /\
        ring_unit k1 a /\ ring_unit k2 b /\
        (?e. ring_unit r2 e /\ ft a = ring_mul k2 b (j2 e)) /\
        (!e. ring_unit r2 e
             ==> ring_mat2 (j2 e) (ring_0 k2) (ring_0 k2) (ring_1 k2) IN u') /\
        x IN group_carrier(general_linear_group k1)
        ==> hecke_indicator (general_linear_group k2) u' complex_ring
              (ring_mat2 (ring_0 k2) (ring_1 k2) b (ring_0 k2))
              (ring_matrix_map ft x) =
            hecke_indicator (general_linear_group k1) u complex_ring
              (ring_mat2 (ring_0 k1) (ring_1 k1) a (ring_0 k1))
              x`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HECKE_INDICATOR_ISOMORPHISM_RMUL THEN
  EXISTS_TAC
   `ring_mat2 ((j2:B->D) e) (ring_0 k2) (ring_0 k2) (ring_1 k2)` THEN
  ASM_SIMP_TAC[ETA_AX] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
                 RING_UNIT_IN_CARRIER; RING_MUL_LZERO; RING_MUL_LID;
                 RING_SUB_LZERO; RING_UNIT_NEG];
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
                 RING_UNIT_IN_CARRIER; RING_MUL_LZERO; RING_MUL_LID;
                 RING_SUB_LZERO; RING_UNIT_NEG];
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    MATCH_MP_TAC LSP_OM_TRANSPORT THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_UNIT_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* LS_TRANSPORT_REGULAR_IWAHORI.                                             *)
(* ------------------------------------------------------------------------- *)

let LS_TRANSPORT_REGULAR_IWAHORI = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (q:B->bool) (n:num) x.
      cbd_cyclic_extension (k,l) h sg /\
      prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l}) /\
      x IN group_carrier
            (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers l) q)))
      ==> cbd_regular_iwahori l (IMAGE sg q) n
            (ring_matrix_map
              (adic_completion_field_hom
                (ring_of_integers l,ring_of_integers l) sg q (IMAGE sg q))
              x) =
          cbd_regular_iwahori l q n x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
    LSP_LOCAL_MAPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISMS_IMP_ISOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
    LSP_IWAHORI_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
    LSP_UNIFORMIZER_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:B ring`; `q:B->bool`] LSP_LOCAL_RING_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `IMAGE (sg:B->B) q`] LSP_LOCAL_RING_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[cbd_regular_iwahori] THEN
  MATCH_MP_TAC(INST_TYPE [`:num->B->bool`,`:B`] LSP_REGULAR_INDICATOR) THEN
  MAP_EVERY EXISTS_TAC
   [`adic_completion_ring (ring_of_integers (l:B ring)) (IMAGE (sg:B->B) q)`;
    `ring_fractionate
      (adic_completion_ring (ring_of_integers (l:B ring)) (IMAGE (sg:B->B) q))
      {a | ring_regular
            (adic_completion_ring (ring_of_integers l) (IMAGE sg q)) a}`] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Part 4. The Haar measure: the image of local_haar under the transport.    *)
(* ========================================================================= *)

(* An embedded element of GL2 of a completion lies in GL2 of the adeles.     *)

let LSP_EMBED_IN = prove
 (`!(l:B ring) p (x:((num->B->bool)#(num->B->bool)->bool)^2^2).
        x IN group_carrier
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers l) p)))
        ==> finite_gl_embedding l
              (local_gl_embedding (ring_of_integers l) p x) IN
            group_carrier(general_linear_group(adele_ring l))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `l:B ring`
    (INST_TYPE [`:2`,`:N`] GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING)) THEN
  MP_TAC(ISPECL [`ring_of_integers (l:B ring)`; `p:B->bool`]
    (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_LOCAL_GL_EMBEDDING)) THEN
  REWRITE_TAC[group_monomorphism; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  MESON_TAC[]);;

(* The terms of the local groups at q and at IMAGE sg q, their topologies    *)
(* and the transport, for the tactics below.                                 *)

let lsp_glq =
 `general_linear_group
    (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) q))
  :(((num->B->bool)#(num->B->bool)->bool)^2^2)group`;;

let lsp_glq' =
 `general_linear_group
    (fraction_ring
      (adic_completion_ring (ring_of_integers (l:B ring))
        (IMAGE (sg:B->B) q)))
  :(((num->B->bool)#(num->B->bool)->bool)^2^2)group`;;

let lsp_topq =
 `general_linear_topology
    (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) q))
    (adic_completion_field_topology (ring_of_integers l) q)
  :(((num->B->bool)#(num->B->bool)->bool)^2^2)topology`;;

let lsp_topq' =
 `general_linear_topology
    (fraction_ring
      (adic_completion_ring (ring_of_integers (l:B ring))
        (IMAGE (sg:B->B) q)))
    (adic_completion_field_topology (ring_of_integers l) (IMAGE sg q))
  :(((num->B->bool)#(num->B->bool)->bool)^2^2)topology`;;

let lsp_trq =
 `ring_matrix_map
    (adic_completion_field_hom
      (ring_of_integers (l:B ring),ring_of_integers l) (sg:B->B) q
      (IMAGE sg q))
  :((num->B->bool)#(num->B->bool)->bool)^2^2
   ->((num->B->bool)#(num->B->bool)->bool)^2^2`;;

(* The carrier of local_haar, and the transport as a map of carriers.        *)

let LSP_LOCAL_HAAR_CARRIER = prove
 (`!(l:B ring) p.
        number_field l /\ prime_ideal (ring_of_integers l) p /\
        ~(p = {ring_0 l})
        ==> haar_measure
             (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers l) p)))
             (general_linear_topology
               (fraction_ring(adic_completion_ring (ring_of_integers l) p))
               (adic_completion_field_topology (ring_of_integers l) p))
             (local_haar l p) /\
            measure_value (local_haar l p) (local_integral_set l p) = &1 /\
            measure_carrier(local_haar l p) =
            group_carrier
             (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers l) p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `p:B->bool`] LOCAL_HAAR) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  REWRITE_TAC[left_invariant_measure] THEN SIMP_TAC[]);;

(* The image of local_haar l q under the transport is local_haar at          *)
(* IMAGE sg q (both give the integral group the measure 1).                  *)

let LSP_LOCAL_HAAR_PUSHFORWARD = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg q.
        number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
        prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l})
        ==> pushforward_measure
             (ring_matrix_map
               (adic_completion_field_hom
                 (ring_of_integers l,ring_of_integers l) sg q (IMAGE sg q)))
             (group_carrier
               (general_linear_group
                 (fraction_ring
                   (adic_completion_ring (ring_of_integers l)
                     (IMAGE sg q)))))
             (local_haar l q) =
            local_haar l (IMAGE sg q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
    LSP_LOCAL_MAPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `q:B->bool`] LSP_LOCAL_HAAR_CARRIER) THEN
  MP_TAC(ISPECL [`l:B ring`; `IMAGE (sg:B->B) q`] LSP_LOCAL_HAAR_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_NORMALIZED THEN
  MAP_EVERY EXISTS_TAC
   [lsp_glq; lsp_topq; lsp_topq'; `local_integral_set (l:B ring) q`] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
    LSP_INTEGRAL_SET_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC
      SECOND_COUNTABLE_GENERAL_LINEAR_ADIC_COMPLETION_FIELD_TOPOLOGY THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS;
                 RING_OF_INTEGERS];
    FIRST_ASSUM(MATCH_ACCEPT_TAC o
      MATCH_MP GROUP_ISOMORPHISMS_IMP_ISOMORPHISM);
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP HOMEOMORPHIC_MAPS_IMP_MAP);
    REWRITE_TAC[local_integral_set; integral_units_set; SUBSET;
                IN_ELIM_THM] THEN
    SIMP_TAC[]]);;

(* The two Iwahori groups have the same volume.                              *)

let LSP_IWAHORI_VOLUME = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg q.
        number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
        prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l})
        ==> measure_value (local_haar l (IMAGE sg q))
                          (cbd_iwahori l (IMAGE sg q)) =
            measure_value (local_haar l q) (cbd_iwahori l q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
    LSP_LOCAL_MAPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISMS_IMP_ISOMORPHISM) THEN
  MP_TAC(ISPECL [`l:B ring`; `q:B->bool`] LSP_LOCAL_HAAR_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`l:B ring`; `q:B->bool`] LSP_LOCAL_RING_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
             el 5 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
    LSP_LOCAL_HAAR_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
    LSP_IWAHORI_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC PUSHFORWARD_MEASURE_VALUE_IMAGE THEN
  EXISTS_TAC lsp_glq THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_split_transport_saved_interface;;
type_invention_error := cbd_split_transport_saved_tie;;
