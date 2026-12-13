(* ========================================================================= *)
(* Transport by an element of the Galois group of the Iwahori operators, of  *)
(* conv_op and of pure test functions over l, and pure tensors over l with   *)
(* prescribed components (the Langlands-Tunnell theorem: cyclic base change  *)
(* for GL2 by a cuspidal simple trace formula; the second of two files: it   *)
(* continues FLT/cbd_split_transport.ml and keeps the numbering of its       *)
(* parts).                                                                   *)
(*                                                                           *)
(* Setting: l over k a cyclic extension of number fields of prime degree     *)
(* (cbd_cyclic_extension (k,l) h sg), q a nonzero prime of the integers of   *)
(* l. The element sg maps q onto the prime IMAGE sg q and induces the        *)
(* isomorphism adic_completion_field_hom (O,O) sg q (IMAGE sg q) of the      *)
(* completed fields K_q -> K_(sg q) (O the ring of integers of l); T_q is    *)
(* its entrywise map on 2 x 2 matrices.                                      *)
(*                                                                           *)
(* In the order of the file:                                                 *)
(*  4. (second half) LS_TRANSPORT_IWAHORI: the twist by sg carries the       *)
(*     Iwahori operators cbd_iwahori_s, cbd_iwahori_om at IMAGE sg q to      *)
(*     those at q. The image of local_haar l q under T_q is local_haar l     *)
(*     (IMAGE sg q) (LSP_LOCAL_HAAR_PUSHFORWARD of the first file), so the   *)
(*     change of variable needs no integrability and the identities hold for *)
(*     every function v (LSP_TRANSPORT_IWAHORI_GEN).                         *)
(*  5. LS_TRANSPORT_CONV_OP: conv_op and the twist by sg (the change of      *)
(*     variable y -> sg y of STF_SIGMA_HAAR).                                *)
(*  6. LS_TRANSPORT_PURE_TEST_FN: the twist of a pure test function with a   *)
(*     unit factorization (pa, pf, psl) over s is a pure test function over  *)
(*     the primes that sg takes into s, with the cut-off transport of pa,    *)
(*     the factor pf composed with the transport of the finite adeles, and   *)
(*     the components psl (IMAGE sg q) composed with T_q.                    *)
(*  7. LS_PURE_ABOVE_EXISTS: pure tensors over l with prescribed components  *)
(*     at the primes above a finite set of primes of k (from STF_PURE_EXISTS *)
(*     at the field l, a theorem of FLT/cbd_stf_testfn.ml, and               *)
(*     LS_ABOVE_PURE of FLT/cbd_split_above.ml).                             *)
(*                                                                           *)
(* The file uses STF_SIGMA_ACTION, STF_SIGMA_HAAR (FLT/cbd_stf_twisted.ml);  *)
(* LS_ARCH_TRANSPORT_CUTOFF (FLT/cbd_split_tensors.ml).                      *)
(* STF_PURE_EXISTS and STF_ARCH_ALGEBRA_TEST_FACTOR (the members of the      *)
(* archimedean algebra are archimedean test factors) are theorems of         *)
(* FLT/cbd_stf_testfn.ml.                                                    *)
(*                                                                           *)
(* Loading: after FLT/cbd_defs.ml, FLT/localhaar.ml,                         *)
(* FLT/idele_haarexist.ml (a Haar measure of the ideles),                    *)
(* FLT/twistedcutshift.ml (the transport of an embedded local element),      *)
(* the first file, FLT/cbd_stf_testfn.ml, FLT/cbd_split_above.ml             *)
(* (LS_ABOVE_PURE and the pullback of locally constant functions with        *)
(* compact support along a homeomorphism), FLT/cbd_split_tensors.ml and      *)
(* FLT/cbd_stf_twisted.ml.                                                   *)
(* The file sets the numeral priorities after its needs lines and restores   *)
(* the interface at the end; type_invention_error is off for the needs lines *)
(* and on for the text.                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 21 theorems of this file are kept.  *)

let cbd_split_transport_pure_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/localhaar.ml";;
type_invention_error := false;;
needs "FLT/idele_haarexist.ml";;
type_invention_error := false;;
needs "FLT/twistedcutshift.ml";;
type_invention_error := false;;
needs "FLT/cbd_split_transport.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
type_invention_error := false;;
needs "FLT/cbd_split_above.ml";;
(* LS_ARCH_TRANSPORT_CUTOFF.                                                 *)
type_invention_error := false;;
needs "FLT/cbd_split_tensors.ml";;
(* STF_SIGMA_ACTION, STF_SIGMA_HAAR.                                         *)
type_invention_error := false;;
needs "FLT/cbd_stf_twisted.ml";;
type_invention_error := true;;

let cbd_split_transport_pure_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* Part 4, second half. The Iwahori operators: LS_TRANSPORT_IWAHORI.         *)
(* ========================================================================= *)

(* The change of variable y = T_q x in the integral of an Iwahori operator:  *)
(* iq, iq' are functions on the two local groups that correspond, gx is an   *)
(* element of GL2 of the adeles.                                             *)

let LSP_IWAHORI_INTEGRAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg q
    (v:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex)
    (iq:((num->B->bool)#(num->B->bool)->bool)^2^2->complex) iq' gx.
        cbd_cyclic_extension (k,l) h sg /\
        prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l}) /\
        (!x. x IN group_carrier
                   (general_linear_group
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers l) q)))
             ==> iq'(ring_matrix_map
                      (adic_completion_field_hom
                        (ring_of_integers l,ring_of_integers l) sg q
                        (IMAGE sg q)) x) = iq x) /\
        gx IN group_carrier(general_linear_group(adele_ring l))
        ==> measure_integral (local_haar l q)
              (\x. (if ring_matrix_mul (adele_ring l) gx
                         (finite_gl_embedding l
                           (local_gl_embedding (ring_of_integers l) q x)) IN
                       group_carrier(general_linear_group(adele_ring l))
                    then v(sigma_adelic_act l sg
                            (ring_matrix_mul (adele_ring l) gx
                              (finite_gl_embedding l
                                (local_gl_embedding (ring_of_integers l) q
                                   x))))
                    else Cx(&0)) * iq x) =
            measure_integral (local_haar l (IMAGE sg q))
              (\y. v(ring_matrix_mul (adele_ring l)
                      (sigma_adelic_act l sg gx)
                      (finite_gl_embedding l
                        (local_gl_embedding (ring_of_integers l)
                           (IMAGE sg q) y))) * iq' y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
    LSP_LOCAL_MAPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISMS_IMP_ISOMORPHISM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`l:B ring`; `q:B->bool`] LSP_LOCAL_HAAR_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
    LSP_LOCAL_HAAR_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  W(fun (asl,w) -> MP_TAC(ISPECL
     [lsp_trq; mk_icomb(`group_carrier:(Z)group->Z->bool`,lsp_glq');
      `local_haar (l:B ring) q`; rand(rand w)]
     MEASURE_INTEGRAL_PUSHFORWARD)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `(!x. x IN measure_carrier m ==> (f1:Z->complex) x = f2 x)
    ==> measure_integral m f1 = measure_integral m f2`) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  X_GEN_TAC `x:((num->B->bool)#(num->B->bool)->bool)^2^2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN; LSP_EMBED_IN] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
    SIGMA_ADELIC_ACT_LOCAL_EMBED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  W(fun (asl,w) ->
    let t = rand(lhand w) in
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; rand(rator t); rand t;
      `ring_1(adele_ring (l:B ring))`] STF_SIGMA_ACTION)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_1; LSP_EMBED_IN];
    DISCH_THEN(ACCEPT_TAC o el 4 o CONJUNCTS)]);;

(* ------------------------------------------------------------------------- *)
(* LS_TRANSPORT_IWAHORI. The identities hold for every function v (the image *)
(* of the Haar measure is the Haar measure itself, so no integrability       *)
(* enters): LSP_TRANSPORT_IWAHORI_GEN; LS_TRANSPORT_IWAHORI has the          *)
(* hypothesis that v is continuous.                                          *)
(* ------------------------------------------------------------------------- *)

let LSP_TRANSPORT_IWAHORI_GEN = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (q:B->bool)
    (v:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex).
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l})
     ==> cbd_iwahori_s l q
           (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                then v(sigma_adelic_act l sg x) else Cx(&0)) =
         (\x. if x IN group_carrier(general_linear_group(adele_ring l))
              then cbd_iwahori_s l (IMAGE sg q) v (sigma_adelic_act l sg x)
              else Cx(&0)) /\
         cbd_iwahori_om l q
           (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                then v(sigma_adelic_act l sg x) else Cx(&0)) =
         (\x. if x IN group_carrier(general_linear_group(adele_ring l))
              then cbd_iwahori_om l (IMAGE sg q) v (sigma_adelic_act l sg x)
              else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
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
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
    LSP_IWAHORI_VOLUME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THEN
  REWRITE_TAC[cbd_iwahori_s; cbd_iwahori_om; FUN_EQ_THM] THEN
  X_GEN_TAC
   `gx:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2` THEN
  ASM_CASES_TAC
   `(gx:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring (l:B ring)))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `gx:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;
    `gx:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;
    `ring_1(adele_ring (l:B ring))`] STF_SIGMA_ACTION) THEN
  ASM_REWRITE_TAC[RING_UNIT_1] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC LSP_IWAHORI_INTEGRAL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:((num->B->bool)#(num->B->bool)->bool)^2^2` THEN
  DISCH_TAC THENL
   [MATCH_MP_TAC LSP_S_INDICATOR THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(INST_TYPE [`:num->B->bool`,`:B`] LSP_OM_INDICATOR) THEN
    MAP_EVERY EXISTS_TAC
     [`adic_completion_ring (ring_of_integers (l:B ring))
         (IMAGE (sg:B->B) q)`;
      `ring_fractionate
        (adic_completion_ring (ring_of_integers (l:B ring))
          (IMAGE (sg:B->B) q))
        {a | ring_regular
              (adic_completion_ring (ring_of_integers l) (IMAGE sg q))
              a}`] THEN
    ASM_REWRITE_TAC[]]);;

let LS_TRANSPORT_IWAHORI = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (q:B->bool)
    (v:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex).
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l}) /\
     continuous_map
       (general_linear_topology (adele_ring l) (adele_topology l),euclidean) v
     ==> cbd_iwahori_s l q
           (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                then v(sigma_adelic_act l sg x) else Cx(&0)) =
         (\x. if x IN group_carrier(general_linear_group(adele_ring l))
              then cbd_iwahori_s l (IMAGE sg q) v (sigma_adelic_act l sg x)
              else Cx(&0)) /\
         cbd_iwahori_om l q
           (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                then v(sigma_adelic_act l sg x) else Cx(&0)) =
         (\x. if x IN group_carrier(general_linear_group(adele_ring l))
              then cbd_iwahori_om l (IMAGE sg q) v (sigma_adelic_act l sg x)
              else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`;
    `v:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex`]
   LSP_TRANSPORT_IWAHORI_GEN) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Part 5. LS_TRANSPORT_CONV_OP: the change of variable y -> sg y in the     *)
(* convolution integral (STF_SIGMA_HAAR, STF_SIGMA_ACTION).                  *)
(* ========================================================================= *)

let LS_TRANSPORT_CONV_OP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B)
    (ph:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex)
    (v:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex)
    x.
      cbd_cyclic_extension (k,l) h sg /\
      x IN group_carrier(general_linear_group(adele_ring l))
      ==> conv_op l ph (\y. v(sigma_adelic_act l sg y)) x =
          conv_op l
            (\y. ph(sigma_adelic_act l
                      (group_inv (galois_group (k,l) h) sg) y))
            v (sigma_adelic_act l sg x)`,
  let pt = `:(((B->complex)->complex)#
              ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`
  and mt = `:(((B->complex)->complex)#
              ((B->bool)->(num->B->bool)#(num->B->bool)->bool))
             measure_space` in
  let x = mk_var("x",pt) and y = mk_var("y",pt)
  and one = `ring_1(adele_ring (l:B ring))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; x; x; one]
    STF_SIGMA_ACTION) THEN
  ASM_REWRITE_TAC[RING_UNIT_1] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[conv_op; right_convolution;
                  el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  MP_TAC(ISPEC `l:B ring` EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD) THEN
  MP_TAC(ISPEC `l:B ring` ADELE_RING_HAAR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC (mk_var("mA",mt))) THEN
  DISCH_THEN(X_CHOOSE_TAC (mk_var("nuz",mt))) THEN
  W(fun (asl,w) ->
    MP_TAC(SPEC (rand(rand w))
     (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
              mk_var("nuz",mt); mk_var("mA",mt)] STF_SIGMA_HAAR))) THEN
  DISCH_THEN(MP_TAC o SPEC_ALL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT1) THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `(!x. x IN measure_carrier m ==> (f1:Z->complex) x = f2 x)
    ==> measure_integral m f1 = measure_integral m f2`) THEN
  ASM_SIMP_TAC[STF_HAAR_ADELE_GL2] THEN X_GEN_TAC y THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; x; y; one]
    STF_SIGMA_ACTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_UNIT_1];
    DISCH_THEN(SUBST1_TAC o el 4 o CONJUNCTS)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; y; y; one]
    STF_SIGMA_ACTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_UNIT_1];
    DISCH_THEN(SUBST1_TAC o el 2 o CONJUNCTS)] THEN
  REFL_TAC);;

(* ========================================================================= *)
(* Part 6. LS_TRANSPORT_PURE_TEST_FN: the twist of a pure test function.     *)
(* ========================================================================= *)

(* The primes that sg takes into a finite set s of nonzero primes.           *)

let LSP_TWIST_PRIMES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg s.
        number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
        FINITE s /\
        (!p. p IN s
             ==> prime_ideal (ring_of_integers l) p /\ ~(p = {ring_0 l}))
        ==> FINITE {q | prime_ideal (ring_of_integers l) q /\
                        IMAGE sg q IN s} /\
            (!q. prime_ideal (ring_of_integers l) q /\ IMAGE sg q IN s
                 ==> ~(q = {ring_0 l})) /\
            (!q q'. prime_ideal (ring_of_integers l) q /\
                    prime_ideal (ring_of_integers l) q' /\
                    IMAGE sg q = IMAGE sg q'
                    ==> q = q') /\
            IMAGE (IMAGE sg)
                  {q | prime_ideal (ring_of_integers l) q /\
                       IMAGE sg q IN s} = s /\
            (!p. prime_ideal (ring_of_integers l) p /\ ~(p = {ring_0 l})
                 ==> ?q. prime_ideal (ring_of_integers l) q /\
                         ~(q = {ring_0 l}) /\ IMAGE sg q = p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sp")))) THEN
  SUBGOAL_THEN
   `ring_isomorphism (ring_of_integers l,ring_of_integers l) (sg:B->B)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[LSP_INTEGERS_ISOMORPHISMS]; ALL_TAC] THEN
  SUBGOAL_THEN `(sg:B->B) (ring_0 l) = ring_0 l` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o
      MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (l:B ring)`; `ring_of_integers (l:B ring)`; `sg:B->B`]
   RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fwd") (LABEL_TAC "bwd")) THEN
  SUBGOAL_THEN
   `!q q':B->bool.
        prime_ideal (ring_of_integers l) q /\
        prime_ideal (ring_of_integers l) q' /\
        IMAGE (sg:B->B) q = IMAGE sg q'
        ==> q = q'`
  (LABEL_TAC "inj") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(q:B->bool) SUBSET ring_carrier(ring_of_integers l) /\
      (q':B->bool) SUBSET ring_carrier(ring_of_integers l)`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_IDEAL_IMP_SUBSET THEN
      MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `IMAGE (sg:B->B) q = IMAGE sg q'` THEN
    UNDISCH_TAC
     `ring_isomorphism (ring_of_integers l,ring_of_integers l)
                       (sg:B->B)` THEN
    REWRITE_TAC[RING_ISOMORPHISM] THEN SET_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`IMAGE (sg:B->B)`; `s:(B->bool)->bool`;
      `{q:B->bool | prime_ideal (ring_of_integers l) q}`]
     FINITE_IMAGE_INJ_GENERAL) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    X_GEN_TAC `q:B->bool` THEN STRIP_TAC THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "sp" (MP_TAC o SPEC `IMAGE (sg:B->B) {ring_0 l}`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[IMAGE_CLAUSES];
    USE_THEN "inj" ACCEPT_TAC;
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `p:B->bool` THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      USE_THEN "sp" (MP_TAC o SPEC `p:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "bwd" (MP_TAC o SPEC `p:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      EXISTS_TAC
       `{a:B | a IN ring_carrier(ring_of_integers l) /\
               (sg:B->B) a IN p}` THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `p:B->bool` THEN STRIP_TAC THEN
    USE_THEN "bwd" (MP_TAC o SPEC `p:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    EXISTS_TAC
     `{a:B | a IN ring_carrier(ring_of_integers l) /\ (sg:B->B) a IN p}` THEN
    ASM_REWRITE_TAC[]]);;

(* The archimedean and the finite part of the action of sg on a matrix over  *)
(* the adeles.                                                               *)

let LSP_SIGMA_PARTS = prove
 (`!(l:B ring) sg
    (x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2).
        ((lambda i j. FST((sigma_adelic_act l sg x)$i$j))
         :((B->complex)->complex)^2^2) =
        ring_matrix_map (infinite_adele_transport (l,l) sg)
                        (lambda i j. FST(x$i$j)) /\
        ((lambda i j. SND((sigma_adelic_act l sg x)$i$j))
         :((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) =
        ring_matrix_map
          (finite_adele_transport (ring_of_integers l,ring_of_integers l) sg)
          (lambda i j. SND(x$i$j))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[sigma_adelic_act; ring_matrix_map; adele_transport;
              CART_EQ] THEN
  CONJ_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA]);;

(* The parts of an element of GL2 of the adeles, and the component at a      *)
(* prime of an element of GL2 of the finite adeles, lie in the groups.       *)

let LSP_GL_PARTS = prove
 (`!(l:B ring)
    (x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2).
        x IN group_carrier(general_linear_group(adele_ring l))
        ==> ((lambda i j. FST(x$i$j)):((B->complex)->complex)^2^2) IN
            group_carrier(general_linear_group(infinite_adele_ring l)) /\
            ((lambda i j. SND(x$i$j))
             :((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) IN
            group_carrier
             (general_linear_group(finite_adele_ring(ring_of_integers l)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING; ring_matrix_map]);;

let LSP_FIN_PART_LOCAL = prove
 (`!(l:B ring) p
    (y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
        y IN group_carrier
              (general_linear_group(finite_adele_ring(ring_of_integers l))) /\
        prime_ideal (ring_of_integers l) p /\ ~(p = {ring_0 l})
        ==> ((lambda i j. (y$i$j) p)
             :((num->B->bool)#(num->B->bool)->bool)^2^2) IN
            group_carrier
             (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers l) p)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (l:B ring)`; `p:B->bool`]
    RING_HOMOMORPHISM_FINITE_ADELE_COMPONENT) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(ISPEC
   `y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`
   (MATCH_MP
     (REWRITE_RULE[IMP_CONJ] RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP)
     th))) THEN
  ASM_REWRITE_TAC[ring_matrix_map]);;

(* The component at IMAGE sg q of the transport of a matrix over the finite  *)
(* adeles is the transport of the component at q.                            *)

let LSP_FIN_COMPONENT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg q
    (y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
        number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
        prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l})
        ==> ((lambda i j.
               ((ring_matrix_map
                  (finite_adele_transport
                    (ring_of_integers l,ring_of_integers l) sg) y)$i$j)
               (IMAGE sg q))
             :((num->B->bool)#(num->B->bool)->bool)^2^2) =
            ring_matrix_map
              (adic_completion_field_hom
                (ring_of_integers l,ring_of_integers l) sg q (IMAGE sg q))
              (lambda i j. (y$i$j) q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_isomorphism (ring_of_integers l,ring_of_integers l) (sg:B->B)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[LSP_INTEGERS_ISOMORPHISMS]; ALL_TAC] THEN
  REWRITE_TAC[ring_matrix_map; CART_EQ] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA] THEN
  MATCH_MP_TAC FINITE_ADELE_TRANSPORT_COMPONENT THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

(* An element of the local group at q is integral exactly when its           *)
(* transport is.                                                             *)

let LSP_INTEGRAL_SET_IFF = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg q x.
        number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
        prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l}) /\
        x IN group_carrier
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers l) q)))
        ==> (ring_matrix_map
              (adic_completion_field_hom
                (ring_of_integers l,ring_of_integers l) sg q (IMAGE sg q))
              x IN local_integral_set l (IMAGE sg q) <=>
             x IN local_integral_set l q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
    LSP_INTEGRAL_SET_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
    LSP_LOCAL_MAPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o el 3 o CONJUNCTS) THEN
  REWRITE_TAC[group_isomorphisms] THEN
  DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `local_integral_set (l:B ring) q SUBSET
    group_carrier
     (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers l) q)))`
  MP_TAC THENL
   [REWRITE_TAC[local_integral_set; integral_units_set; SUBSET;
                IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(x:((num->B->bool)#(num->B->bool)->bool)^2^2) IN
    group_carrier
     (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers l) q)))` THEN
  REWRITE_TAC[IN_IMAGE; SUBSET] THEN MESON_TAC[]);;

(* The transport of GL2 of the finite adeles by sg and by its inverse:       *)
(* inverse isomorphisms of groups and inverse homeomorphisms.                *)

let LSP_FIN_TRANSPORT_MAPS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg.
        number_field l /\ sg IN group_carrier(galois_group (k,l) h)
        ==> group_isomorphisms
             (general_linear_group(finite_adele_ring(ring_of_integers l)),
              general_linear_group(finite_adele_ring(ring_of_integers l)))
             (ring_matrix_map
               (finite_adele_transport
                 (ring_of_integers l,ring_of_integers l) sg)
              :((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
               ->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2,
              ring_matrix_map
               (finite_adele_transport
                 (ring_of_integers l,ring_of_integers l)
                 (group_inv (galois_group (k,l) h) sg))) /\
            homeomorphic_maps
             (general_linear_topology
               (finite_adele_ring(ring_of_integers l))
               (finite_adele_topology(ring_of_integers l)),
              general_linear_topology
               (finite_adele_ring(ring_of_integers l))
               (finite_adele_topology(ring_of_integers l)))
             (ring_matrix_map
               (finite_adele_transport
                 (ring_of_integers l,ring_of_integers l) sg)
              :((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
               ->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2,
              ring_matrix_map
               (finite_adele_transport
                 (ring_of_integers l,ring_of_integers l)
                 (group_inv (galois_group (k,l) h) sg)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    LSP_INTEGERS_ISOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `sg' = group_inv (galois_group (k:A ring,l:B ring) h) sg` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers (l:B ring)`; `ring_of_integers (l:B ring)`;
    `sg:B->B`; `sg':B->B`] FINITE_ADELE_TRANSPORT_ISOMORPHISMS) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[ring_isomorphisms] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC GENERAL_LINEAR_ISOMORPHISMS_RING_MATRIX_MAP THEN
  ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS] THEN
  CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_FINITE_ADELE_TRANSPORT THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]);;

(* The action of sg and of its inverse on GL2 of the adeles is continuous.   *)

let LSP_SIGMA_CONTINUOUS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg.
        number_field l /\ sg IN group_carrier(galois_group (k,l) h)
        ==> continuous_map
             (general_linear_topology (adele_ring l) (adele_topology l),
              general_linear_topology (adele_ring l) (adele_topology l))
             (sigma_adelic_act l sg) /\
            continuous_map
             (general_linear_topology (adele_ring l) (adele_topology l),
              general_linear_topology (adele_ring l) (adele_topology l))
             (sigma_adelic_act l (group_inv (galois_group (k,l) h) sg))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_SIGMA_ADELIC_ACT THEN
  ASM_MESON_TAC[LSP_INTEGERS_ISOMORPHISMS]);;

(* Terms for the tactics of this part: the types of the matrices over the    *)
(* adeles, the finite adeles and a completion; the topologies; the           *)
(* transports and their inverses; the component of a finite matrix.          *)

let lsp_ad_ty =
 `:(((B->complex)->complex)#
    ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;;
let lsp_fin_ty =
 `:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;;
let lsp_loc_ty = `:((num->B->bool)#(num->B->bool)->bool)^2^2`;;

let lsp_topil =
 `general_linear_topology (adele_ring (l:B ring)) (adele_topology l)
  :((((B->complex)->complex)#
     ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)topology`;;

let lsp_gftop =
 `general_linear_topology
    (finite_adele_ring(ring_of_integers (l:B ring)))
    (finite_adele_topology(ring_of_integers l))
  :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)topology`;;

let lsp_tfin =
 `ring_matrix_map
    (finite_adele_transport
      (ring_of_integers (l:B ring),ring_of_integers l) (sg:B->B))
  :((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
   ->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;;

let lsp_tfin' =
 `ring_matrix_map
    (finite_adele_transport
      (ring_of_integers (l:B ring),ring_of_integers l)
      (group_inv (galois_group (k:A ring,l) (h:A->B)) (sg:B->B)))
  :((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2
   ->((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`;;

let lsp_trq' =
 `ring_matrix_map
    (adic_completion_field_hom
      (ring_of_integers (l:B ring),ring_of_integers l)
      (group_inv (galois_group (k:A ring,l) (h:A->B)) (sg:B->B))
      (IMAGE sg q) q)
  :((num->B->bool)#(num->B->bool)->bool)^2^2
   ->((num->B->bool)#(num->B->bool)->bool)^2^2`;;

let lsp_sgi =
 `sigma_adelic_act (l:B ring)
    (group_inv (galois_group (k:A ring,l) (h:A->B)) (sg:B->B))
  :(((B->complex)->complex)#
    ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
   ->(((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;;

let lsp_one = `ring_1(adele_ring (l:B ring))`;;

let lsp_comp (y:term) (p:term) =
  vsubst [y,mk_var("y",lsp_fin_ty); p,`p:B->bool`]
   `(lambda i j.
       ((y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)$i$j)
       (p:B->bool))
    :((num->B->bool)#(num->B->bool)->bool)^2^2`;;

(* The twist of a continuous function with compact support on GL2 of the     *)
(* adeles (v composed with the action of sg, cut off outside the group) is   *)
(* continuous with compact support.                                          *)

let LSP_TWIST_CONTINUOUS_COMPACT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg
    (v:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex).
        cbd_cyclic_extension (k,l) h sg /\
        continuous_map
         (general_linear_topology (adele_ring l) (adele_topology l),
          euclidean) v /\
        (?c. compact_in
              (general_linear_topology (adele_ring l) (adele_topology l)) c /\
             !gx. ~(gx IN c) ==> v gx = Cx(&0))
        ==> continuous_map
             (general_linear_topology (adele_ring l) (adele_topology l),
              euclidean)
             (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                  then v(sigma_adelic_act l sg x) else Cx(&0)) /\
            (?c. compact_in
                  (general_linear_topology (adele_ring l) (adele_topology l))
                  c /\
                 !gx. ~(gx IN c)
                      ==> (if gx IN group_carrier
                                     (general_linear_group(adele_ring l))
                           then v(sigma_adelic_act l sg gx) else Cx(&0)) =
                          Cx(&0))`,
  let gx = mk_var("gx",lsp_ad_ty) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN (mk_var("c",mk_fun_ty lsp_ad_ty bool_ty))
     STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    LSP_SIGMA_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `(v:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex) o
      sigma_adelic_act (l:B ring) sg` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; o_THM] THEN SIMP_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC lsp_topil THEN ASM_REWRITE_TAC[]];
    EXISTS_TAC
     (mk_comb(mk_icomb(`IMAGE:(Z->Y)->(Z->bool)->Y->bool`,lsp_sgi),
              mk_var("c",mk_fun_ty lsp_ad_ty bool_ty))) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC lsp_topil THEN ASM_REWRITE_TAC[];
      X_GEN_TAC gx THEN DISCH_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC (mk_comb(`sigma_adelic_act (l:B ring) sg`,gx)) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                     gx; gx; lsp_one] STF_SIGMA_ACTION) THEN
      ASM_REWRITE_TAC[RING_UNIT_1] THEN SIMP_TAC[]]]);;

(* The twist of a function that is bi-invariant under a subset lev of the    *)
(* group that sg maps into itself is bi-invariant under lev.                 *)

let LSP_TWIST_BI_INVARIANT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg lev
    (v:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex).
        cbd_cyclic_extension (k,l) h sg /\
        lev SUBSET group_carrier(general_linear_group(adele_ring l)) /\
        (!x. x IN lev ==> sigma_adelic_act l sg x IN lev) /\
        is_bi_invariant_under l lev v
        ==> is_bi_invariant_under l lev
             (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                  then v(sigma_adelic_act l sg x) else Cx(&0))`,
  let x = mk_var("x",lsp_ad_ty) and gx = mk_var("gx",lsp_ad_ty) in
  REPEAT GEN_TAC THEN REWRITE_TAC[is_bi_invariant_under] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "stab") (LABEL_TAC "inv")))) THEN
  MAP_EVERY X_GEN_TAC [x; gx] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   (mk_comb(mk_comb(mk_const("IN",[lsp_ad_ty,aty]),x),
            `group_carrier(general_linear_group(adele_ring (l:B ring)))
             :(((B->complex)->complex)#
               ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
              ->bool`))
  ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN
  REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                 gx; x; lsp_one] STF_SIGMA_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_UNIT_1]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[el 4 (CONJUNCTS th)] THEN
    ASSUME_TAC(el 0 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                 x; gx; lsp_one] STF_SIGMA_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_UNIT_1]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[el 4 (CONJUNCTS th)]) THEN
  USE_THEN "inv" (MP_TAC o SPECL
   [mk_comb(`sigma_adelic_act (l:B ring) sg`,x);
    mk_comb(`sigma_adelic_act (l:B ring) sg`,gx)]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "stab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)]]);;

(* The twist of a finite test factor, and of a local test function.          *)

let LSP_TWIST_FIN_FACTOR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg pf.
        number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
        is_fin_test_factor l pf
        ==> is_fin_test_factor l
             (\y. pf(ring_matrix_map
                      (finite_adele_transport
                        (ring_of_integers l,ring_of_integers l) sg) y))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_fin_test_factor; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    LSP_FIN_TRANSPORT_MAPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(INST_TYPE [lsp_fin_ty,`:B`]
    LOCALLY_CONSTANT_COMPACT_SUPPORT_PULLBACK) THEN
  MAP_EVERY EXISTS_TAC
   [lsp_gftop; lsp_tfin;
    `pf:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HOMEOMORPHIC_MAPS_IMP_MAP THEN
  EXISTS_TAC lsp_tfin' THEN ASM_REWRITE_TAC[]);;

let LSP_TWIST_LOCAL_TEST_FN = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg q fv.
        number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
        prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l}) /\
        is_local_test_fn l (IMAGE sg q) fv
        ==> is_local_test_fn l q
             (\y. fv(ring_matrix_map
                      (adic_completion_field_hom
                        (ring_of_integers l,ring_of_integers l) sg q
                        (IMAGE sg q)) y))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_local_test_fn; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
    LSP_LOCAL_MAPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 4 o CONJUNCTS) THEN
  MATCH_MP_TAC(INST_TYPE [lsp_loc_ty,`:B`]
    LOCALLY_CONSTANT_COMPACT_SUPPORT_PULLBACK) THEN
  MAP_EVERY EXISTS_TAC
   [lsp_topq'; lsp_trq;
    `fv:((num->B->bool)#(num->B->bool)->bool)^2^2->complex`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HOMEOMORPHIC_MAPS_IMP_MAP THEN
  EXISTS_TAC lsp_trq' THEN ASM_REWRITE_TAC[]);;

(* The three clauses of is_unit_factorization that relate the finite factor  *)
(* to the components: for the transported factor pf o (transport) and the    *)
(* set of the primes that sg takes into s.                                   *)

let LSP_TWIST_PRODUCT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg s pf
    (psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex).
        number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
        FINITE s /\
        (!p. p IN s
             ==> prime_ideal (ring_of_integers l) p /\ ~(p = {ring_0 l})) /\
        (!y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2.
             y IN group_carrier
                   (general_linear_group
                     (finite_adele_ring(ring_of_integers l))) /\
             (!p. prime_ideal (ring_of_integers l) p /\ ~(p = {ring_0 l}) /\
                  ~(p IN s)
                  ==> (lambda i j. (y$i$j) p) IN local_integral_set l p)
             ==> pf y = cproduct s (\p. psl p (lambda i j. (y$i$j) p)))
        ==> !y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2.
                y IN group_carrier
                      (general_linear_group
                        (finite_adele_ring(ring_of_integers l))) /\
                (!q. prime_ideal (ring_of_integers l) q /\
                     ~(q = {ring_0 l}) /\
                     ~(q IN {q | prime_ideal (ring_of_integers l) q /\
                                 IMAGE sg q IN s})
                     ==> (lambda i j. (y$i$j) q) IN local_integral_set l q)
                ==> pf(ring_matrix_map
                        (finite_adele_transport
                          (ring_of_integers l,ring_of_integers l) sg) y) =
                    cproduct {q | prime_ideal (ring_of_integers l) q /\
                                  IMAGE sg q IN s}
                      (\q. psl (IMAGE sg q)
                             (ring_matrix_map
                               (adic_completion_field_hom
                                 (ring_of_integers l,ring_of_integers l)
                                 sg q (IMAGE sg q))
                               (lambda i j. (y$i$j) q)))`,
  let y = mk_var("y",lsp_fin_ty) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sp")
     (LABEL_TAC "prod"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                 `s:(B->bool)->bool`] LSP_TWIST_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nz")
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") (CONJUNCTS_THEN2 (LABEL_TAC "img")
     (LABEL_TAC "sur"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    LSP_FIN_TRANSPORT_MAPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[GROUP_ISOMORPHISMS] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(LABEL_TAC "tin" o CONJUNCT1) THEN
  X_GEN_TAC y THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yint")) THEN
  USE_THEN "prod" (MP_TAC o SPEC (mk_comb(lsp_tfin,y))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `p:B->bool` THEN STRIP_TAC THEN
    USE_THEN "sur" (MP_TAC o SPEC `p:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:B->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                   `q:B->bool`; y] LSP_FIN_COMPONENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                   `q:B->bool`; lsp_comp y `q:B->bool`]
      LSP_INTEGRAL_SET_IFF) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LSP_FIN_PART_LOCAL THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "yint" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "img" (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM th]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CPRODUCT_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `q:B->bool` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN STRIP_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC LSP_FIN_COMPONENT THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "nz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let LSP_TWIST_VANISH = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg s
    (pf:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex).
        number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
        (!y. y IN group_carrier
                   (general_linear_group
                     (finite_adele_ring(ring_of_integers l))) /\
             (?p. prime_ideal (ring_of_integers l) p /\ ~(p = {ring_0 l}) /\
                  ~(p IN s) /\
                  ~((lambda i j. (y$i$j) p) IN local_integral_set l p))
             ==> pf y = Cx(&0))
        ==> !y. y IN group_carrier
                      (general_linear_group
                        (finite_adele_ring(ring_of_integers l))) /\
                (?q. prime_ideal (ring_of_integers l) q /\
                     ~(q = {ring_0 l}) /\
                     ~(q IN {q | prime_ideal (ring_of_integers l) q /\
                                 IMAGE sg q IN s}) /\
                     ~((lambda i j. (y$i$j) q) IN local_integral_set l q))
                ==> pf(ring_matrix_map
                        (finite_adele_transport
                          (ring_of_integers l,ring_of_integers l) sg) y) =
                    Cx(&0)`,
  let y = mk_var("y",lsp_fin_ty) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "van"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    LSP_FIN_TRANSPORT_MAPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[GROUP_ISOMORPHISMS] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(LABEL_TAC "tin" o CONJUNCT1) THEN
  X_GEN_TAC y THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `q:B->bool` STRIP_ASSUME_TAC)) THEN
  USE_THEN "van" MATCH_MP_TAC THEN CONJ_TAC THENL
   [USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `IMAGE (sg:B->B) q` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
    LSP_LOCAL_MAPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)]) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [IN_ELIM_THM] o
      check (is_neg o concl)) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                   `q:B->bool`; y] LSP_FIN_COMPONENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                   `q:B->bool`; lsp_comp y `q:B->bool`]
      LSP_INTEGRAL_SET_IFF) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LSP_FIN_PART_LOCAL THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[]]);;

let LSP_TWIST_FACTORIZATION = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg
    (ph:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex)
    (pa:((B->complex)->complex)^2^2->complex)
    (pf:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex).
        cbd_cyclic_extension (k,l) h sg /\
        (!x. x IN group_carrier(general_linear_group(adele_ring l))
             ==> ph x = pa(lambda i j. FST(x$i$j)) *
                        pf(lambda i j. SND(x$i$j)))
        ==> !x. x IN group_carrier(general_linear_group(adele_ring l))
                ==> (if x IN group_carrier
                              (general_linear_group(adele_ring l))
                     then ph(sigma_adelic_act l sg x) else Cx(&0)) =
                    (if ((lambda i j. FST(x$i$j))
                         :((B->complex)->complex)^2^2) IN
                        group_carrier
                         (general_linear_group(infinite_adele_ring l))
                     then pa(ring_matrix_map
                              (infinite_adele_transport (l,l) sg)
                              (lambda i j. FST(x$i$j)))
                     else Cx(&0)) *
                    pf(ring_matrix_map
                        (finite_adele_transport
                          (ring_of_integers l,ring_of_integers l) sg)
                        (lambda i j. SND(x$i$j)))`,
  let x = mk_var("x",lsp_ad_ty) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fac")) THEN
  X_GEN_TAC x THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                 x; x; lsp_one] STF_SIGMA_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_UNIT_1]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  USE_THEN "fac" (MP_TAC o SPEC
    (mk_comb(`sigma_adelic_act (l:B ring) sg`,x))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "fac" (K ALL_TAC) THEN
  ASM_SIMP_TAC[LSP_GL_PARTS; LSP_SIGMA_PARTS]);;

(* ------------------------------------------------------------------------- *)
(* LS_TRANSPORT_PURE_TEST_FN. The archimedean factor of the twist is the     *)
(* cut-off transport of LS_ARCH_TRANSPORT_CUTOFF, a member of the            *)
(* archimedean algebra and so an archimedean test factor                     *)
(* (STF_ARCH_ALGEBRA_TEST_FACTOR).                                           *)
(* ------------------------------------------------------------------------- *)

let LS_TRANSPORT_PURE_TEST_FN = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) sl lev s ph pa pf psl.
     cbd_cyclic_extension (k,l) h sg /\ cbd_level l sl lev /\
     (!x. x IN lev ==> sigma_adelic_act l sg x IN lev) /\
     cbd_pure_test_fn l (cbd_ktypes l) lev s ph /\
     is_unit_factorization l s ph pa pf psl /\
     pa IN cbd_arch_algebra l (cbd_ktypes l)
     ==> cbd_pure_test_fn l (cbd_ktypes l) lev
           {q | prime_ideal (ring_of_integers l) q /\ IMAGE sg q IN s}
           (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                then ph(sigma_adelic_act l sg x) else Cx(&0)) /\
         is_unit_factorization l
           {q | prime_ideal (ring_of_integers l) q /\ IMAGE sg q IN s}
           (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                then ph(sigma_adelic_act l sg x) else Cx(&0))
           (\y. if y IN group_carrier
                         (general_linear_group(infinite_adele_ring l))
                then pa(ring_matrix_map (infinite_adele_transport (l,l) sg) y)
                else Cx(&0))
           (\y. pf(ring_matrix_map
                    (finite_adele_transport
                      (ring_of_integers l,ring_of_integers l) sg) y))
           (\q y. psl (IMAGE sg q)
                    (ring_matrix_map
                      (adic_completion_field_hom
                        (ring_of_integers l,ring_of_integers l) sg q
                        (IMAGE sg q)) y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lev")
   (CONJUNCTS_THEN2 (LABEL_TAC "stab") (CONJUNCTS_THEN2 (LABEL_TAC "pure")
     (CONJUNCTS_THEN2 (LABEL_TAC "uf") ASSUME_TAC))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  USE_THEN "lev" (ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
    CONJUNCT1 o REWRITE_RULE[cbd_level]) THEN
  USE_THEN "pure" (MP_TAC o REWRITE_RULE[cbd_pure_test_fn]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sp")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "supp")
     (CONJUNCTS_THEN2 (LABEL_TAC "inv") (K ALL_TAC)))))) THEN
  USE_THEN "uf" (STRIP_ASSUME_TAC o
    REWRITE_RULE[is_unit_factorization; RING_OF_INTEGERS]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                 `s:(B->bool)->bool`] LSP_TWIST_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nz") (K ALL_TAC))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `pa:((B->complex)->complex)^2^2->complex`]
   LS_ARCH_TRANSPORT_CUTOFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[is_unit_factorization; RING_OF_INTEGERS] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(INST_TYPE [`:B`,`:A`] STF_ARCH_ALGEBRA_TEST_FACTOR) THEN
      EXISTS_TAC `cbd_ktypes (l:B ring)` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC LSP_TWIST_FIN_FACTOR THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `q:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN MATCH_MP_TAC LSP_TWIST_LOCAL_TEST_FN THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC LSP_TWIST_PRODUCT THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC LSP_TWIST_VANISH THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC LSP_TWIST_FACTORIZATION THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[]];
    DISCH_TAC THEN REWRITE_TAC[cbd_pure_test_fn] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
      `ph:(((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
          ->complex`] LSP_TWIST_CONTINUOUS_COMPACT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "nz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC LSP_TWIST_BI_INVARIANT THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(fun th ->
        let hd,args = strip_comb(concl th) in
        if is_const hd && fst(dest_const hd) = "is_unit_factorization" &&
           length args = 6
        then MAP_EVERY EXISTS_TAC [el 3 args; el 4 args; el 5 args]
        else NO_TAC) THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_split_transport_pure_saved_interface;;
type_invention_error := cbd_split_transport_pure_saved_tie;;
