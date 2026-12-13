(* ========================================================================= *)
(* The local layer of the discharge of poitou_tate_gw_q                      *)
(* (FLT/greenbergwiles.ml) at the finite places. Its local group at a prime  *)
(* q is the decomposition group Gq of a place (v,m) of Qbar over q, with the *)
(* subspace Krull topology, acting through a homomorphism iv into the global *)
(* group G; the local theorems (FLT/localfield_euler.ml, and                 *)
(* CFT_LOCAL_EULER_P and CFT_LOCAL_DUALITY) are about Gal(c/Q_q) for an      *)
(* algebraic closure c of Q_q. This file moves them to Gq.                   *)
(*                                                                           *)
(* Every place over q is the place of some embedding of Qbar into c          *)
(* (QBAR_PADIC_EMBEDDING_PLACE_EXISTS), so local_galois_to_global identifies *)
(* Gal(c/Q_q) with Gq as topological groups, compatibly with the cyclotomic  *)
(* characters (QBAR_DECOMPOSITION_GROUP_LOCAL_GALOIS_GROUP). Cohomology of a *)
(* discrete G-module pulled back to Gq is then that of Gal(c/Q_q) in every   *)
(* degree (QBAR_DECOMPOSITION_GROUP_COHOMOLOGY_LOCAL), which gives           *)
(* finiteness and the local Euler characteristics                            *)
(* (QBAR_DECOMPOSITION_GROUP_EULER_CHARACTERISTIC for q not the              *)
(* characteristic, _P for q the characteristic, by CFT_LOCAL_EULER_P) and    *)
(* local duality on Gq (QBAR_DECOMPOSITION_GROUP_LOCAL_DUALITY, by           *)
(* CFT_LOCAL_DUALITY). The two theorems are used at the type instance        *)
(* needed (B the type of Q_p; for CFT_LOCAL_EULER_P also C the closure       *)
(* type of ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH).                              *)
(*                                                                           *)
(* Data at the primes of a level: for a number field LL inside qb, every     *)
(* nonzero prime W of O_LL carries local data in the per-W form of the       *)
(* CFT_BRAUER_RECIPROCITY text, one closure c and hq for each rational prime *)
(* (QBAR_PADIC_EMBEDDING_PRIME_IDEALS); given a place over q and an          *)
(* embedding with that place, every W over q is the text prime of a Galois   *)
(* conjugate of the embedding (QBAR_PADIC_EMBEDDING_PRIME_IDEAL_CONJUGATE).  *)
(* Both rest on the text prime of an embedding being the trace on O_LL of    *)
(* the maximal ideal of its place (PADIC_EMBEDDING_PLACE_PRIME_IDEAL).       *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 9 theorems of this file are kept.    *)

needs "FLT/localfield_l2g.ml";;
needs "FLT/localfield_euler.ml";;
needs "FLT/galrep.ml";;
needs "FLT/localfield_duality.ml";;
needs "FLT/localfield_eulerp.ml";;

(* ------------------------------------------------------------------------- *)
(* Places over q and p-adic embeddings. Every place (v,m) of Qbar over q is  *)
(* the place of an embedding of Qbar into an algebraic closure c of Q_q      *)
(* (QBAR_PADIC_EMBEDDING_PLACE_EXISTS): take any embedding                   *)
(* (PADIC_EMBEDDING_EXISTS) and compose it with an element of Gal(Qbar/Q)    *)
(* carrying (v,m) to its place (QBAR_VALUATION_SUBRING_TRANSITIVE), the      *)
(* argument of QBAR_DECOMPOSITION_KUMMER_ROOTS_COHOMOLOGY_1 in               *)
(* FLT/kummerlocal.ml. By LOCAL_GALOIS_TO_GLOBAL_DECOMPOSITION_ISOMORPHISM,  *)
(* Gal(c/Q_q) and the decomposition group Gq of (v,m) are then isomorphic as *)
(* topological groups, both profinite, by a map l that preserves the         *)
(* cyclotomic characters, for c of the type given by                         *)
(* ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH                                        *)
(* (QBAR_DECOMPOSITION_GROUP_LOCAL_GALOIS_GROUP).                            *)
(* For a number field LL inside Qbar, the text prime of an embedding j is    *)
(* O_LL INTER the maximal ideal of its place                                 *)
(* (PADIC_EMBEDDING_PLACE_PRIME_IDEAL); a valuation ring dominating (O_LL,   *)
(* W) (VALUATION_SUBRING_DOMINATES) and QBAR_PADIC_EMBEDDING_PLACE_EXISTS    *)
(* give data at every prime W of O_LL (QBAR_PADIC_EMBEDDING_PRIME_IDEALS),   *)
(* and QBAR_VALUATION_SUBRING_TRANSITIVE gives them by conjugating one       *)
(* embedding (QBAR_PADIC_EMBEDDING_PRIME_IDEAL_CONJUGATE).                   *)
(* ------------------------------------------------------------------------- *)

let QBAR_PADIC_EMBEDDING_PLACE_EXISTS = prove
 (`!(k:A ring) p v m (c:C ring) h.
        ring_char k = 0 /\ algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ algebraic_extension(padic_number_field p,c) h /\
        algebraically_closed_field c /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n)
        ==> ?e. ring_monomorphism(k,c) e /\
                {x | x IN ring_carrier k /\
                     integral_element (padic_integer_ring p,c)
                      (h o padic_integer_inclusion p) (e x)} = v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`; `k:A ring`]
   PADIC_EMBEDDING_EXISTS) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:A->C`) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`; `k:A ring`;
                 `e:A->C`] PADIC_EMBEDDING_PLACE) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
  ABBREV_TAC
   `ve = {x | x IN ring_carrier k /\
              integral_element (padic_integer_ring p,c)
               (h o padic_integer_inclusion p) ((e:A->C) x)}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `me:A->bool`) ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `ve:A->bool`; `me:A->bool`]
    QBAR_VALUATION_SUBRING_TRANSITIVE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(e:A->C) o (f:A->A)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_ISOMORPHISM_IMP_MONOMORPHISM THEN
    REWRITE_TAC[GSYM ring_automorphism] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o check
     (fun th -> can (term_match [] `(f:A->A) IN group_carrier G`) (concl th)))
    THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN `(f:A->A) permutes ring_carrier k /\ v SUBSET ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o check
       (fun th -> can (term_match [] `(f:A->A) IN group_carrier G`)
                      (concl th))) THEN SIMP_TAC[];
      UNDISCH_TAC `valuation_subring (k:A ring) v` THEN
      SIMP_TAC[valuation_subring; subring_of]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:A` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  TRANS_TAC EQ_TRANS `(x:A) IN ring_carrier k /\ (f:A->A) x IN ve` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `ve:A->bool` &&
      is_comb(lhand(concl th)) &&
      name_of(rator(lhand(concl th))) = "GSPEC")) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`f:A->A`; `ring_carrier(k:A ring)`; `x:A`]
      PERMUTES_IN_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC TAUT;
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `ve:A->bool` &&
      is_comb(lhand(concl th)) &&
      name_of(fst(strip_comb(lhand(concl th)))) = "IMAGE")) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    MP_TAC(ISPECL [`f:A->A`; `ring_carrier(k:A ring)`]
      PERMUTES_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[UNWIND_THM1] THEN
    UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN SET_TAC[]]);;

let PADIC_EMBEDDING_PLACE_PRIME_IDEAL = prove
 (`!(qb:A ring) e q (c:C ring) h j b mb.
    field qb /\ e subfield_of qb /\ number_field(subfield_generated qb e) /\
    prime q /\ algebraic_extension(padic_number_field q,c) h /\
    ring_monomorphism(qb,c) j /\
    {x | x IN ring_carrier qb /\
         integral_element (padic_integer_ring q,c)
           (h o padic_integer_inclusion q) (j x)} = b /\
    maximal_ideal (subring_generated qb b) mb /\
    ring_carrier(ring_of_integers(subfield_generated qb e)) SUBSET b
    ==> ring_carrier(ring_of_integers(subfield_generated qb e)) INTER mb =
        {x | x IN ring_carrier(ring_of_integers(subfield_generated qb e)) /\
             (x = ring_0 qb \/
              ~integral_element (padic_integer_ring q,c)
                 (h o padic_integer_inclusion q) (ring_inv c (j x)))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `qb:A ring`; `j:A->C`] PADIC_EMBEDDING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `b:A->bool`; `mb:A->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC
   `(x:A) IN ring_carrier(ring_of_integers(subfield_generated qb e))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:A) IN b` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `x = ring_0 (qb:A ring)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier qb` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:A) IN b` THEN EXPAND_TAC "b" THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  EXPAND_TAC "b" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN `ring_unit qb (x:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_INV; RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let QBAR_PADIC_EMBEDDING_PRIME_IDEALS = prove
 (`!(qb:A ring) e.
    ring_char qb = 0 /\ algebraically_closed_field qb /\
    galois_extension(subfield_generated qb {},qb) I /\
    e subfield_of qb /\ number_field(subfield_generated qb e)
    ==> ?q (c:(A->bool)->(((num->int->bool)#(num->int->bool)->bool)#num) ring)
         hq j.
          (!W. W IN
                {W | prime_ideal (ring_of_integers (subfield_generated qb e))
                           W /\
                         ~(W = {ring_0 (subfield_generated qb e)})}
               ==> prime (q W) /\ ring_of_num qb (q W) IN W /\
                   algebraic_extension(padic_number_field (q W),c W) (hq W) /\
                   algebraically_closed_field (c W) /\
                   ring_monomorphism(qb,c W) (j W) /\
                   W = {x | x IN
                            ring_carrier(ring_of_integers
                                  (subfield_generated qb e))
                            /\
                            (x = ring_0 qb \/
                             ~integral_element (padic_integer_ring (q W),c W)
                                (hq W o padic_integer_inclusion (q W))
                                (ring_inv (c W) (j W x)))}) /\
          (!W W'. W IN
                {W | prime_ideal (ring_of_integers (subfield_generated qb e))
                              W /\
                            ~(W = {ring_0 (subfield_generated qb e)})} /\
                  W' IN {W | prime_ideal
                        (ring_of_integers (subfield_generated qb e))
                               W /\
                             ~(W = {ring_0 (subfield_generated qb e)})} /\
                  q W = q W'
                  ==> c W = c W' /\ hq W = hq W')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?(ccl:num-> (((num-> int-> bool)#(num-> int-> bool)-> bool)#num) ring)
       (hh:num-> ((num-> int-> bool)#(num-> int-> bool)-> bool)->
         ((num-> int-> bool)#(num-> int-> bool)-> bool)#num).
      !q. prime q
          ==> algebraic_extension(padic_number_field q,ccl q) (hh q) /\
              algebraically_closed_field (ccl q)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `q:num` THEN
    ASM_CASES_TAC `prime q` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `padic_number_field q` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH)
        THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[PADIC_NUMBER_FIELD; field_of_fractions]; MESON_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `OL =
      ring_carrier(ring_of_integers(subfield_generated qb e:A ring))` THEN
  SUBGOAL_THEN
   `(OL:A->bool) subring_of qb /\
    subring_generated qb OL = ring_of_integers(subfield_generated qb e)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `subfield_generated qb e:A ring`
        (CONJUNCT1 RING_OF_INTEGERS_SUBRING)) THEN
      ASM_REWRITE_TAC[subring_of; CONJUNCT2 SUBFIELD_GENERATED] THEN
      MP_TAC(ISPECL [`qb:A ring`; `e:A->bool`]
        RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
      SET_TAC[];
      DISCH_TAC THEN
      REWRITE_TAC[RINGS_EQ; CONJUNCT2 SUBRING_GENERATED; RING_OF_INTEGERS;
                  CONJUNCT2 SUBFIELD_GENERATED] THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!W. ?qW (jW:A->(((num->int->bool)#(num->int->bool)->bool)#num)).
        prime_ideal (ring_of_integers (subfield_generated qb e)) W /\
        ~(W = {ring_0 (subfield_generated qb e)})
        ==> prime qW /\ ring_of_num qb qW IN W /\
            ring_monomorphism(qb,(ccl:num->
              (((num->int->bool)#(num->int->bool)->bool)#num) ring) qW) jW /\
            W = {x | x IN OL /\
                     (x = ring_0 qb \/
                      ~integral_element (padic_integer_ring qW,ccl qW)
                         ((hh:num->((num->int->bool)#(num->int->bool)->bool)->
                              ((num->int->bool)#(num->int->bool)->bool)#num) qW
                                  o
                          padic_integer_inclusion qW)
                         (ring_inv (ccl qW) (jW x)))}`
  MP_TAC THENL
   [X_GEN_TAC `W:A->bool` THEN
    ASM_CASES_TAC
     `prime_ideal (ring_of_integers (subfield_generated qb e)) W /\
      ~(W = {ring_0 (subfield_generated qb (e:A->bool))})` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`subfield_generated qb e:A ring`; `W:A->bool`]
      RING_OF_INTEGERS_PRIME_IDEAL_ABOVE) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM; RING_OF_NUM_SUBFIELD_GENERATED] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`qb:A ring`; `OL:A->bool`; `W:A->bool`]
      VALUATION_SUBRING_DOMINATES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A->bool` (X_CHOOSE_THEN `mb:A->bool`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `!n. ring_of_int (qb:A ring) n IN (mb:A->bool) <=> &p divides
        n`
    ASSUME_TAC THENL
     [X_GEN_TAC `n:int` THEN
      MP_TAC(ISPECL [`ring_of_integers(subfield_generated qb e:A ring)`;
                     `W:A->bool`; `p:num`] RING_OF_INT_IN_PRIME_IDEAL) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS; RING_OF_NUM_SUBFIELD_GENERATED;
                      RING_OF_INT_SUBFIELD_GENERATED] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      SUBGOAL_THEN `ring_of_int (qb:A ring) n IN (OL:A->bool)` MP_TAC THENL
       [EXPAND_TAC "OL" THEN
        MP_TAC(ISPECL [`subfield_generated qb e:A ring`; `n:int`]
          RING_OF_INT_IN_RING_OF_INTEGERS) THEN
        REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED];
        UNDISCH_TAC `(OL:A->bool) INTER mb = W` THEN SET_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`qb:A ring`; `p:num`; `b:A->bool`; `mb:A->bool`;
      `(ccl:num->(((num->int->bool)#(num->int->bool)->bool)#num) ring) p`;
      `(hh:num->((num->int->bool)#(num->int->bool)->bool)->
            ((num->int->bool)#(num->int->bool)->bool)#num) p`]
      QBAR_PADIC_EMBEDDING_PLACE_EXISTS) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `jw:A->(((num->int->bool)#(num->int->bool)->bool)#num)`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `jw:A->(((num->int->bool)#(num->int->bool)->bool)#num)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`qb:A ring`; `e:A->bool`; `p:num`;
      `(ccl:num->(((num->int->bool)#(num->int->bool)->bool)#num) ring) p`;
      `(hh:num->((num->int->bool)#(num->int->bool)->bool)->
            ((num->int->bool)#(num->int->bool)->bool)#num) p`;
      `jw:A->(((num->int->bool)#(num->int->bool)->bool)#num)`;
      `b:A->bool`; `mb:A->bool`] PADIC_EMBEDDING_PLACE_PRIME_IDEAL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `qf:(A->bool)->num` (X_CHOOSE_TAC
    `jf:(A->bool)->A->(((num->int->bool)#(num->int->bool)->bool)#num)`)) THEN
  MAP_EVERY EXISTS_TAC
   [`qf:(A->bool)->num`;
    `\W. (ccl:num->(((num->int->bool)#(num->int->bool)->bool)#num) ring)
           ((qf:(A->bool)->num) W)`;
    `\W. (hh:num->((num->int->bool)#(num->int->bool)->bool)->
             ((num->int->bool)#(num->int->bool)->bool)#num)
           ((qf:(A->bool)->num) W)`;
    `jf:(A->bool)->A->(((num->int->bool)#(num->int->bool)->bool)#num)`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `W:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `W:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM ACCEPT_TAC;
    SIMP_TAC[]]);;

let QBAR_PADIC_EMBEDDING_PRIME_IDEAL_CONJUGATE = prove
 (`!(qb:A ring) e q v m (c:C ring) h j W.
    ring_char qb = 0 /\ algebraically_closed_field qb /\
    galois_extension(subfield_generated qb {},qb) I /\
    e subfield_of qb /\ number_field(subfield_generated qb e) /\
    prime q /\ valuation_lies_over qb (v,m) q /\
    algebraic_extension(padic_number_field q,c) h /\
    algebraically_closed_field c /\ ring_monomorphism(qb,c) j /\
    {x | x IN ring_carrier qb /\
         integral_element (padic_integer_ring q,c)
           (h o padic_integer_inclusion q) (j x)} = v /\
    prime_ideal (ring_of_integers(subfield_generated qb e)) W /\
    ~(W = {ring_0 (subfield_generated qb e)}) /\
    ring_of_num qb q IN W
    ==> ?s. s IN group_carrier
                   (galois_group(subfield_generated qb {},qb) I) /\
            ring_monomorphism(qb,c) (j o s) /\
            W = {x | x IN
                  ring_carrier(ring_of_integers(subfield_generated qb e)) /\
                     (x = ring_0 qb \/
                      ~integral_element (padic_integer_ring q,c)
                         (h o padic_integer_inclusion q)
                         (ring_inv c ((j o s) x)))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  UNDISCH_TAC `valuation_lies_over (qb:A ring) (v,m) q` THEN
  ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME] THEN STRIP_TAC THEN
  ABBREV_TAC
   `OL = ring_carrier(ring_of_integers(subfield_generated qb e:A ring))` THEN
  SUBGOAL_THEN
   `(OL:A->bool) subring_of qb /\
    subring_generated qb OL = ring_of_integers(subfield_generated qb e)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `subfield_generated qb e:A ring`
        (CONJUNCT1 RING_OF_INTEGERS_SUBRING)) THEN
      ASM_REWRITE_TAC[subring_of; CONJUNCT2 SUBFIELD_GENERATED] THEN
      MP_TAC(ISPECL [`qb:A ring`; `e:A->bool`]
        RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
      SET_TAC[];
      DISCH_TAC THEN
      REWRITE_TAC[RINGS_EQ; CONJUNCT2 SUBRING_GENERATED; RING_OF_INTEGERS;
                  CONJUNCT2 SUBFIELD_GENERATED] THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `OL:A->bool`; `W:A->bool`]
    VALUATION_SUBRING_DOMINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A->bool` (X_CHOOSE_THEN `mb:A->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!n. ring_of_int (qb:A ring) n IN (mb:A->bool) <=> &q divides n`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:int` THEN
    MP_TAC(ISPECL [`ring_of_integers(subfield_generated qb e:A ring)`;
                   `W:A->bool`; `q:num`] RING_OF_INT_IN_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; RING_OF_NUM_SUBFIELD_GENERATED;
                    RING_OF_INT_SUBFIELD_GENERATED] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    SUBGOAL_THEN `ring_of_int (qb:A ring) n IN (OL:A->bool)` MP_TAC THENL
     [EXPAND_TAC "OL" THEN
      MP_TAC(ISPECL [`subfield_generated qb e:A ring`; `n:int`]
        RING_OF_INT_IN_RING_OF_INTEGERS) THEN
      REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED];
      UNDISCH_TAC `(OL:A->bool) INTER mb = W` THEN SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `b:A->bool`; `mb:A->bool`;
                 `v:A->bool`; `m:A->bool`] QBAR_VALUATION_SUBRING_TRANSITIVE)
                     THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `s:A->A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_automorphism qb (s:A->A)` ASSUME_TAC THENL
   [UNDISCH_TAC `(s:A->A) IN group_carrier
      (galois_group(subfield_generated qb {},qb) I)` THEN
    SIMP_TAC[IN_GALOIS_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(qb,c) ((j:A->C) o (s:A->A))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN EXISTS_TAC `qb:A ring` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_ISOMORPHISM_IMP_MONOMORPHISM THEN
    ASM_REWRITE_TAC[GSYM ring_automorphism];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier qb /\
         integral_element (padic_integer_ring q,c)
           ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
            padic_integer_inclusion q) (((j:A->C) o (s:A->A)) x)} = b`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(s:A->A) permutes ring_carrier qb /\
                  (b:A->bool) SUBSET ring_carrier qb`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
      [UNDISCH_TAC `(s:A->A) IN group_carrier
         (galois_group(subfield_generated qb {},qb) I)` THEN
       SIMP_TAC[IN_GALOIS_GROUP];
       UNDISCH_TAC `valuation_subring (qb:A ring) b` THEN
       SIMP_TAC[valuation_subring; subring_of]];
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; o_THM] THEN X_GEN_TAC `x:A` THEN
    TRANS_TAC EQ_TRANS `(x:A) IN ring_carrier qb /\ (s:A->A) x IN v` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `v:A->bool` &&
        is_comb(lhand(concl th)) &&
        name_of(rator(lhand(concl th))) = "GSPEC")) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`s:A->A`; `ring_carrier(qb:A ring)`; `x:A`]
        PERMUTES_IN_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC TAUT;
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `v:A->bool` &&
        is_comb(lhand(concl th)) &&
        name_of(fst(strip_comb(lhand(concl th)))) = "IMAGE")) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      MP_TAC(ISPECL [`s:A->A`; `ring_carrier(qb:A ring)`]
        PERMUTES_INJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[UNWIND_THM1] THEN
      UNDISCH_TAC `(b:A->bool) SUBSET ring_carrier qb` THEN SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `e:A->bool`; `q:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `(j:A->C) o (s:A->A)`; `b:A->bool`; `mb:A->bool`]
    PADIC_EMBEDDING_PLACE_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[]);;

let QBAR_DECOMPOSITION_GROUP_LOCAL_GALOIS_GROUP = prove
 (`!(qb:A ring) q v m (Gq:(A->A)group) (topq:(A->A)topology).
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime q /\ valuation_lies_over qb (v,m) q /\
        Gq = decomposition_group(subfield_generated qb {},qb) I
               (m INTER ring_carrier(ring_of_integers qb)) /\
        topq = subtopology
                (krull_topology(subfield_generated qb {},qb) I)
                (group_carrier Gq)
        ==> ?(c:(((num->int->bool)#(num->int->bool)->bool)#num) ring) h l l'.
              algebraic_extension(padic_number_field q,c) h /\
              algebraically_closed_field c /\
              galois_extension(padic_number_field q,c) h /\
              profinite_group (galois_group(padic_number_field q,c) h)
                (krull_topology(padic_number_field q,c) h) /\
              profinite_group Gq topq /\
              group_isomorphism(galois_group(padic_number_field q,c) h,Gq) l /\
              group_isomorphism(Gq,galois_group(padic_number_field q,c) h) l' /\
              homeomorphic_maps(krull_topology(padic_number_field q,c) h,topq)
                (l,l') /\
              (!t n. t IN
                     group_carrier(galois_group(padic_number_field q,c) h) /\
                     ~(n = 0)
                     ==> cyclotomic_character qb n (l t) =
                         cyclotomic_character c n t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    is_var(lhs(concl th)) && fst(dest_var(lhs(concl th))) = "topq")) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    is_var(lhs(concl th)) && fst(dest_var(lhs(concl th))) = "Gq")) THEN
  UNDISCH_TAC `valuation_lies_over (qb:A ring) (v,m) q` THEN
  ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(padic_number_field q)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PADIC_NUMBER_FIELD; field_of_fractions]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`
   (X_CHOOSE_THEN
     `h:((num->int->bool)#(num->int->bool)->bool)->
        ((num->int->bool)#(num->int->bool)->bool)#num`
     STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `q:num`; `v:A->bool`; `m:A->bool`;
    `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)#num`]
   QBAR_PADIC_EMBEDDING_PLACE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->((num->int->bool)#(num->int->bool)->bool)#num`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`q:num`; `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)#num`; `qb:A ring`;
    `e:A->((num->int->bool)#(num->int->bool)->bool)#num`; `m:A->bool`]
   LOCAL_GALOIS_TO_GLOBAL_DECOMPOSITION_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `D = decomposition_group(subfield_generated qb {},qb) I
          (m INTER ring_carrier(ring_of_integers (qb:A ring)))` THEN
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_TAC `l':(A->A)->(((num->int->bool)#(num->int->bool)->bool)#num)->
                      (((num->int->bool)#(num->int->bool)->bool)#num)`)) THEN
  MAP_EVERY EXISTS_TAC
   [`c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)#num`;
    `local_galois_to_global (qb,c)
       (e:A->((num->int->bool)#(num->int->bool)->bool)#num)`;
    `l':(A->A)->(((num->int->bool)#(num->int->bool)->bool)#num)->
                (((num->int->bool)#(num->int->bool)->bool)#num)`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `galois_extension(padic_number_field q,
       c:(((num->int->bool)#(num->int->bool)->bool)#num) ring)
     (h:((num->int->bool)#(num->int->bool)->bool)->
        ((num->int->bool)#(num->int->bool)->bool)#num)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[galois_extension; ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_isomorphism (D,galois_group(padic_number_field q,
       c:(((num->int->bool)#(num->int->bool)->bool)#num) ring)
       (h:((num->int->bool)#(num->int->bool)->bool)->
          ((num->int->bool)#(num->int->bool)->bool)#num))
      (l':(A->A)->(((num->int->bool)#(num->int->bool)->bool)#num)->
                  (((num->int->bool)#(num->int->bool)->bool)#num))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_ISOMORPHISM_INVERSE THEN
    EXISTS_TAC
     `local_galois_to_global (qb,c)
        (e:A->((num->int->bool)#(num->int->bool)->bool)#num)` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [homeomorphic_maps] o check (fun th ->
        can (term_match [] `homeomorphic_maps (a,b) (f:A->B,g)`)
            (concl th))) THEN
    REWRITE_TAC[krull_topology; TOPSPACE_POINTWISE_TOPOLOGY];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PROFINITE_GALOIS_GROUP THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION];
    DISCH_TAC THEN
    MATCH_MP_TAC(INST_TYPE
      [`:(((num->int->bool)#(num->int->bool)->bool)#num)->
         (((num->int->bool)#(num->int->bool)->bool)#num)`,`:B`]
      PROFINITE_GROUP_HOMEOMORPHIC_ISOMORPHISM) THEN
    MAP_EVERY EXISTS_TAC
     [`galois_group(padic_number_field q,
         c:(((num->int->bool)#(num->int->bool)->bool)#num) ring)
         (h:((num->int->bool)#(num->int->bool)->bool)->
            ((num->int->bool)#(num->int->bool)->bool)#num)`;
      `krull_topology(padic_number_field q,
         c:(((num->int->bool)#(num->int->bool)->bool)#num) ring)
         (h:((num->int->bool)#(num->int->bool)->bool)->
            ((num->int->bool)#(num->int->bool)->bool)#num)`;
      `l':(A->A)->(((num->int->bool)#(num->int->bool)->bool)#num)->
                  (((num->int->bool)#(num->int->bool)->bool)#num)`] THEN
    ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN CONJ_TAC THENL
     [REWRITE_TAC[krull_topology; TOPSPACE_POINTWISE_TOPOLOGY] THEN
      EXPAND_TAC "D" THEN
      REWRITE_TAC[decomposition_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET;
                  SET_RULE `(s:(A->A)->bool) INTER t = t <=> t SUBSET s`];
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [HOMEOMORPHIC_MAPS_SYM] o
        check (fun th -> can (term_match []
          `homeomorphic_maps (a,b) (f:A->B,g)`) (concl th))) THEN
      SMT_TAC[HOMEOMORPHIC_MAPS_MAP]];
    MAP_EVERY X_GEN_TAC
     [`t:(((num->int->bool)#(num->int->bool)->bool)#num)->
         (((num->int->bool)#(num->int->bool)->bool)#num)`; `n:num`] THEN
    STRIP_TAC THEN MATCH_MP_TAC LOCAL_GALOIS_TO_GLOBAL_CYCLOTOMIC_CHARACTER THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    ASM_SMT_TAC[IN_GALOIS_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* Transport of cohomology. Along a module isomorphism, finiteness and       *)
(* dimension carry over (MODULE_ISOMORPHISM_FINITE_DIMENSION of              *)
(* Library/vectorspaces.ml). A discrete G-module M with a continuous         *)
(* homomorphism iv : Gq -> G is a discrete Gq-module, and its cohomology is  *)
(* isomorphic in every degree to that of the Gal(c/Q_q)-module M with the    *)
(* action through iv o l (QBAR_DECOMPOSITION_GROUP_COHOMOLOGY_LOCAL).        *)
(* ------------------------------------------------------------------------- *)

let QBAR_DECOMPOSITION_GROUP_COHOMOLOGY_LOCAL = prove
 (`!(qb:Q ring) q v m (Gq:(Q->Q)group) (topq:(Q->Q)topology)
    (G:H group) (top:H topology) (iv:(Q->Q)->H)
    (k:A ring) (M:D group#(A->D->D)) (act:H->D->D).
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime q /\ valuation_lies_over qb (v,m) q /\
        Gq = decomposition_group(subfield_generated qb {},qb) I
               (m INTER ring_carrier(ring_of_integers qb)) /\
        topq = subtopology
                (krull_topology(subfield_generated qb {},qb) I)
                (group_carrier Gq) /\
        topological_group G top /\ discrete_group_module k G top M act /\
        group_homomorphism(Gq,G) iv /\ continuous_map(topq,top) iv
        ==> profinite_group Gq topq /\
            discrete_group_module k Gq topq M (\g. act(iv g)) /\
            ?(c:(((num->int->bool)#(num->int->bool)->bool)#num) ring) h l.
              algebraic_extension(padic_number_field q,c) h /\
              algebraically_closed_field c /\
              galois_extension(padic_number_field q,c) h /\
              profinite_group (galois_group(padic_number_field q,c) h)
                (krull_topology(padic_number_field q,c) h) /\
              discrete_group_module k (galois_group(padic_number_field q,c) h)
                (krull_topology(padic_number_field q,c) h) M
                (\t. act(iv(l t))) /\
              !n. ?f. module_isomorphism k
                       (group_continuous_cohomology Gq topq M (\g. act(iv g)) n,
                        group_continuous_cohomology
                         (galois_group(padic_number_field q,c) h)
                         (krull_topology(padic_number_field q,c) h)
                         M (\t. act(iv(l t))) n) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    is_var(lhs(concl th)) && fst(dest_var(lhs(concl th))) = "topq")) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    is_var(lhs(concl th)) && fst(dest_var(lhs(concl th))) = "Gq")) THEN
  MP_TAC(ISPECL [`qb:Q ring`; `q:num`; `v:Q->bool`; `m:Q->bool`;
    `decomposition_group(subfield_generated qb {},qb) I
       (m INTER ring_carrier(ring_of_integers (qb:Q ring)))`;
    `subtopology (krull_topology(subfield_generated qb {},qb) I)
      (group_carrier(decomposition_group(subfield_generated qb {},qb) I
         (m INTER ring_carrier(ring_of_integers (qb:Q ring)))))`]
    QBAR_DECOMPOSITION_GROUP_LOCAL_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `Dq = decomposition_group(subfield_generated qb {},qb) I
          (m INTER ring_carrier(ring_of_integers (qb:Q ring)))` THEN
  ABBREV_TAC
   `topd = subtopology (krull_topology(subfield_generated qb {},qb) I)
             (group_carrier(Dq:(Q->Q)group))` THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)#num`;
    `l:((((num->int->bool)#(num->int->bool)->bool)#num)->
        (((num->int->bool)#(num->int->bool)->bool)#num))->Q->Q`;
    `l':(Q->Q)->(((num->int->bool)#(num->int->bool)->bool)#num)->
                (((num->int->bool)#(num->int->bool)->bool)#num)`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `discrete_group_module (k:A ring) (Dq:(Q->Q)group) (topd:(Q->Q)topology)
      (M:D group#(A->D->D)) (\g. (act:H->D->D)((iv:(Q->Q)->H) g))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
    MAP_EVERY EXISTS_TAC [`G:H group`; `top:H topology`] THEN
    ASM_SMT_TAC[profinite_group];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `topspace(krull_topology(padic_number_field q,
       c:(((num->int->bool)#(num->int->bool)->bool)#num) ring)
       (h:((num->int->bool)#(num->int->bool)->bool)->
          ((num->int->bool)#(num->int->bool)->bool)#num)) =
    group_carrier(galois_group(padic_number_field q,c) h) /\
    topspace(topd:(Q->Q)topology) = group_carrier(Dq:(Q->Q)group)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[krull_topology; TOPSPACE_POINTWISE_TOPOLOGY] THEN
    MAP_EVERY EXPAND_TAC ["topd"; "Dq"] THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; krull_topology;
                TOPSPACE_POINTWISE_TOPOLOGY] THEN
    REWRITE_TAC[decomposition_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET;
                SET_RULE `(s:(Q->Q)->bool) INTER t = t <=> t SUBSET s`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. discrete_group_module (k:A ring)
          (galois_group(padic_number_field q,
             c:(((num->int->bool)#(num->int->bool)->bool)#num) ring)
             (h:((num->int->bool)#(num->int->bool)->bool)->
                ((num->int->bool)#(num->int->bool)->bool)#num))
          (krull_topology(padic_number_field q,c) h) (M:D group#(A->D->D))
          (\t. (act:H->D->D)((iv:(Q->Q)->H)
             ((l:((((num->int->bool)#(num->int->bool)->bool)#num)->
                  (((num->int->bool)#(num->int->bool)->bool)#num))->Q->Q)
              t))) /\
        ?f. module_isomorphism k
             (group_continuous_cohomology (Dq:(Q->Q)group) (topd:(Q->Q)topology)
                M (\g. act(iv g)) n,
              group_continuous_cohomology
                (galois_group(padic_number_field q,c) h)
                (krull_topology(padic_number_field q,c) h)
                M (\t. act(iv(l t))) n) f`
  MP_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL
     [`k:A ring`; `Dq:(Q->Q)group`; `topd:(Q->Q)topology`;
      `galois_group(padic_number_field q,
         c:(((num->int->bool)#(num->int->bool)->bool)#num) ring)
         (h:((num->int->bool)#(num->int->bool)->bool)->
            ((num->int->bool)#(num->int->bool)->bool)#num)`;
      `krull_topology(padic_number_field q,
         c:(((num->int->bool)#(num->int->bool)->bool)#num) ring)
         (h:((num->int->bool)#(num->int->bool)->bool)->
            ((num->int->bool)#(num->int->bool)->bool)#num)`;
      `M:D group#(A->D->D)`; `\g. (act:H->D->D)((iv:(Q->Q)->H) g)`;
      `l:((((num->int->bool)#(num->int->bool)->bool)#num)->
          (((num->int->bool)#(num->int->bool)->bool)#num))->Q->Q`;
      `l':(Q->Q)->(((num->int->bool)#(num->int->bool)->bool)#num)->
                  (((num->int->bool)#(num->int->bool)->bool)#num)`;
      `n:num`] GROUP_CONTINUOUS_COHOMOLOGY_HOMEOMORPHIC_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [homeomorphic_maps] o
        check (fun th -> can (term_match []
          `homeomorphic_maps (a,b) (f:Q->B,g)`) (concl th))) THEN
      ASM_SIMP_TAC[];
      SMT_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_AND_THM; SKOLEM_THM] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)#num`;
    `l:((((num->int->bool)#(num->int->bool)->bool)#num)->
        (((num->int->bool)#(num->int->bool)->bool)#num))->Q->Q`] THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Local duality. Let c, l and its inverse l' be as in                       *)
(* QBAR_DECOMPOSITION_GROUP_LOCAL_GALOIS_GROUP, invf an r-isomorphism of     *)
(* H^2(Gal(c/Q_q),r(1)) onto r, and chi a character of G with chi(iv g) the  *)
(* cyclotomic character of g on Gq; let Ms be the dual of M twisted by chi.  *)
(* By CFT_LOCAL_DUALITY, for i <= 2 the map x |-> (y |-> invf(x' cup         *)
(* y')), where x' and y' are the images of x and y in the cohomology of      *)
(* Gal(c/Q_q), is an isomorphism of H^i(Gq,M) onto the dual of               *)
(* H^(2-i)(Gq,Ms) (QBAR_DECOMPOSITION_GROUP_LOCAL_DUALITY). The data c, l,   *)
(* l' and invf are arguments, so that the reciprocity law can be applied     *)
(* with the same ones.                                                       *)
(* ------------------------------------------------------------------------- *)

let QBAR_DECOMPOSITION_GROUP_LOCAL_DUALITY = prove
 (`!(qb:Q ring) q v m (Gq:(Q->Q)group) (topq:(Q->Q)topology)
    (G:H group) (top:H topology) (iv:(Q->Q)->H)
    (r:A ring) p (M:D group#(A->D->D)) (act:H->D->D) (chi:H->A)
    (c:C ring) hq l l' invf.
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime q /\ valuation_lies_over qb (v,m) q /\
        Gq = decomposition_group(subfield_generated qb {},qb) I
               (m INTER ring_carrier(ring_of_integers qb)) /\
        topq = subtopology
                (krull_topology(subfield_generated qb {},qb) I)
                (group_carrier Gq) /\
        algebraic_extension(padic_number_field q,c) hq /\
        algebraically_closed_field c /\
        group_isomorphism(galois_group(padic_number_field q,c) hq,Gq) l /\
        homeomorphic_maps(krull_topology(padic_number_field q,c) hq,topq)
          (l,l') /\
        (!t n. t IN group_carrier(galois_group(padic_number_field q,c) hq) /\
               ~(n = 0)
               ==> cyclotomic_character qb n (l t) =
                   cyclotomic_character c n t) /\
        prime p /\ field r /\ FINITE(ring_carrier r) /\ ring_char r = p /\
        topological_group G top /\ discrete_group_module r G top M act /\
        FINITE(group_carrier(FST M)) /\
        group_homomorphism(G,unit_group r) chi /\
        discrete_group_module r G top (dual_module r M)
          (hom_module_action G M act (\g. ring_mul r (chi g))) /\
        group_homomorphism(Gq,G) iv /\ continuous_map(topq,top) iv /\
        (!g. g IN group_carrier Gq
             ==> chi(iv g) = ring_of_int r (cyclotomic_character qb p g)) /\
        module_isomorphism r
          (group_continuous_cohomology (galois_group(padic_number_field q,c) hq)
             (krull_topology(padic_number_field q,c) hq)
             (ring_additive_group r,ring_mul r)
             (\g a. ring_mul r (ring_of_int r (cyclotomic_character c p g)) a)
             2,
           (ring_additive_group r,ring_mul r)) invf
        ==> !i. i <= 2
                ==> module_isomorphism r
                     (group_continuous_cohomology Gq topq M (\g. act(iv g)) i,
                      dual_module r
                       (group_continuous_cohomology Gq topq (dual_module r M)
                          (\g. hom_module_action G M act
                                 (\g. ring_mul r (chi g)) (iv g))
                          (2 - i)))
                     (\x. RESTRICTION
                           (group_carrier(FST(group_continuous_cohomology
                              Gq topq (dual_module r M)
                              (\g. hom_module_action G M act
                                     (\g. ring_mul r (chi g)) (iv g))
                              (2 - i))))
                           (\y. invf(group_continuous_cup_product
                                  (galois_group(padic_number_field q,c) hq)
                                  (krull_topology(padic_number_field q,c) hq)
                                  (ring_additive_group r,ring_mul r)
                                  (\g a. ring_mul r
                                          (ring_of_int r
                                            (cyclotomic_character c p g)) a)
                                  (hom_module_action
                                     (galois_group(padic_number_field q,c) hq)
                                     M (\t. act(iv(l t)))
                                     (\g a. ring_mul r
                                             (ring_of_int r
                                               (cyclotomic_character c p g))
                                             a))
                                  (\(m:D) (f:D->A). f m) i (2 - i)
                                  (group_continuous_compatible_cohomology_map
                                     (galois_group(padic_number_field q,c) hq)
                                     (krull_topology(padic_number_field q,c) hq)
                                     M (\t. act(iv(l t))) i l (\x. x) x)
                                  (group_continuous_compatible_cohomology_map
                                     (galois_group(padic_number_field q,c) hq)
                                     (krull_topology(padic_number_field q,c) hq)
                                     (dual_module r M)
                                     (hom_module_action
                                        (galois_group(padic_number_field q,c)
                                           hq)
                                        M (\t. act(iv(l t)))
                                        (\g a. ring_mul r
                                                (ring_of_int r
                                                  (cyclotomic_character c p g))
                                                a))
                                     (2 - i) l (\x. x) y))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJ (INST_TYPE
   [`:(num->int->bool)#(num->int->bool)->bool`,`:B`]
   CFT_LOCAL_DUALITY)) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    is_var(lhs(concl th)) && fst(dest_var(lhs(concl th))) = "topq")) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    is_var(lhs(concl th)) && fst(dest_var(lhs(concl th))) = "Gq")) THEN
  ABBREV_TAC
   `Dq = decomposition_group(subfield_generated qb {},qb) I
          (m INTER ring_carrier(ring_of_integers (qb:Q ring)))` THEN
  ABBREV_TAC
   `topd = subtopology (krull_topology(subfield_generated qb {},qb) I)
             (group_carrier(Dq:(Q->Q)group))` THEN
  ABBREV_TAC `Gal = galois_group(padic_number_field q,c:C ring)
                (hq:((num->int->bool)#(num->int->bool)->bool)->C)` THEN
  ABBREV_TAC `kr = krull_topology(padic_number_field q,c:C ring)
                (hq:((num->int->bool)#(num->int->bool)->bool)->C)` THEN
  SUBGOAL_THEN
   `field(padic_number_field q) /\ field(c:C ring) /\
    galois_extension(padic_number_field q,c:C ring)
      (hq:((num->int->bool)#(num->int->bool)->bool)->C) /\
    profinite_group (Gal:(C->C)group) (kr:(C->C)topology) /\
    topspace kr = group_carrier Gal /\
    topspace(topd:(Q->Q)topology) = group_carrier(Dq:(Q->Q)group)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Gal"; "kr"; "topd"; "Dq"] THEN
    REWRITE_TAC[krull_topology; TOPSPACE_POINTWISE_TOPOLOGY;
                TOPSPACE_SUBTOPOLOGY] THEN
    REWRITE_TAC[decomposition_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET;
                SET_RULE `(s:(Q->Q)->bool) INTER t = t <=> t SUBSET s`] THEN
    REWRITE_TAC[GSYM krull_topology] THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; galois_extension;
                 ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR;
                 PROFINITE_GALOIS_GROUP] THEN
    ASM_SMT_TAC[PADIC_NUMBER_FIELD; field_of_fractions];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [homeomorphic_maps]) THEN
  SUBGOAL_THEN `group_isomorphism(Dq:(Q->Q)group,Gal:(C->C)group) l'`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_ISOMORPHISM_INVERSE THEN
    EXISTS_TAC `l:(C->C)->Q->Q` THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `profinite_group (Dq:(Q->Q)group) (topd:(Q->Q)topology)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:C->C`,`:B`]
      PROFINITE_GROUP_HOMEOMORPHIC_ISOMORPHISM) THEN
    MAP_EVERY EXISTS_TAC [`Gal:(C->C)group`; `kr:(C->C)topology`;
                          `l':(Q->Q)->C->C`] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[HOMEOMORPHIC_MAPS_SYM; HOMEOMORPHIC_MAPS_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r (Dq:(Q->Q)group) (topd:(Q->Q)topology)
      (M:D group#(A->D->D)) (\g. (act:H->D->D)((iv:(Q->Q)->H) g)) /\
    discrete_group_module r Dq topd (dual_module r M)
      (\g. hom_module_action (G:H group) M act (\g. ring_mul r ((chi:H->A) g))
             (iv g))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC DISCRETE_GROUP_MODULE_PULLBACK THEN
    MAP_EVERY EXISTS_TAC [`G:H group`; `top:H topology`] THEN
    ASM_SMT_TAC[profinite_group];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(Gal:(C->C)group,Dq:(Q->Q)group) l /\
    group_homomorphism(Dq,Gal) (l':(Q->Q)->C->C) /\
    group_homomorphism(Gal,G:H group) ((iv:(Q->Q)->H) o l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `Dq:(Q->Q)group` THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t y. t IN group_carrier(Gal:(C->C)group) /\
          y IN group_carrier(FST(dual_module r (M:D group#(A->D->D))))
          ==> hom_module_action Gal M (\t. (act:H->D->D)((iv:(Q->Q)->H)(l t)))
                (\g a. ring_mul r (ring_of_int r (cyclotomic_character c p g))
                         a) t y =
              hom_module_action (G:H group) M act
                (\g. ring_mul r ((chi:H->A) g)) (iv(l t)) y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[hom_module_action] THEN
    AP_TERM_TAC THEN ABS_TAC THEN
    SUBGOAL_THEN `(l:(C->C)->Q->Q) t IN group_carrier(Dq:(Q->Q)group)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_inv (G:H group) ((iv:(Q->Q)->H)((l:(C->C)->Q->Q) t)) =
      iv(l(group_inv (Gal:(C->C)group) t))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[GROUP_HOMOMORPHISM_INV; o_THM]; ALL_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(l:(C->C)->Q->Q) t` o check (fun th ->
      is_forall(concl th) && can (find_term (fun u -> is_const u &&
        fst(dest_const u) = "ring_of_int")) (concl th) &&
      length(fst(strip_forall(concl th))) = 1)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (M:D group#(A->D->D)) /\ module r (dual_module r M)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; group_module; MODULE_DUAL_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. discrete_group_module r (Gal:(C->C)group) (kr:(C->C)topology)
          (M:D group#(A->D->D)) (\t. (act:H->D->D)((iv:(Q->Q)->H)(l t))) /\
        module_isomorphism r
         (group_continuous_cohomology (Dq:(Q->Q)group) (topd:(Q->Q)topology)
            M (\g. act(iv g)) n,
          group_continuous_cohomology Gal kr M (\t. act(iv(l t))) n)
         (group_continuous_compatible_cohomology_map Gal kr M
            (\t. act(iv(l t))) n l (\x. x))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `Dq:(Q->Q)group`; `topd:(Q->Q)topology`;
      `Gal:(C->C)group`; `kr:(C->C)topology`;
      `M:D group#(A->D->D)`; `\g. (act:H->D->D)((iv:(Q->Q)->H) g)`;
      `l:(C->C)->Q->Q`; `l':(Q->Q)->C->C`; `n:num`]
     GROUP_CONTINUOUS_COHOMOLOGY_HOMEOMORPHIC_ISOMORPHISM) THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module r (Gal:(C->C)group) (kr:(C->C)topology)
      (dual_module r (M:D group#(A->D->D)))
      (hom_module_action Gal M (\t. (act:H->D->D)((iv:(Q->Q)->H)(l t)))
         (\g a. ring_mul r (ring_of_int r (cyclotomic_character c p g)) a))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `Gal:(C->C)group`; `kr:(C->C)topology`;
      `dual_module r (M:D group#(A->D->D))`;
      `\t. hom_module_action (G:H group) (M:D group#(A->D->D)) act
             (\g. ring_mul r ((chi:H->A) g))
             ((iv:(Q->Q)->H)((l:(C->C)->Q->Q) t))`;
      `dual_module r (M:D group#(A->D->D))`;
      `hom_module_action (Gal:(C->C)group) (M:D group#(A->D->D))
         (\t. (act:H->D->D)((iv:(Q->Q)->H)((l:(C->C)->Q->Q) t)))
         (\g a. ring_mul (r:A ring)
                  (ring_of_int r (cyclotomic_character (c:C ring) p g)) a)`;
      `\y:D->A. y`] DISCRETE_GROUP_MODULE_TRANSPORT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[MODULE_ISOMORPHISM_ID] THEN
    ASM_SIMP_TAC[MODULE_DUAL_MODULE] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `Dq:(Q->Q)group`; `topd:(Q->Q)topology`;
        `Gal:(C->C)group`; `kr:(C->C)topology`;
        `dual_module r (M:D group#(A->D->D))`;
        `\g. hom_module_action (G:H group) (M:D group#(A->D->D)) act
               (\g. ring_mul r ((chi:H->A) g)) ((iv:(Q->Q)->H) g)`;
        `l:(C->C)->Q->Q`] DISCRETE_GROUP_MODULE_PULLBACK) THEN
      ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
      ANTS_TAC THENL [ASM_SMT_TAC[profinite_group]; REWRITE_TAC[]];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION o CONJUNCT1 o
      GEN_REWRITE_RULE I [discrete_group_module] o check (fun th ->
        concl th =
        `discrete_group_module r (G:H group) (top:H topology)
          (dual_module r (M:D group#(A->D->D)))
          (hom_module_action G M (act:H->D->D)
             (\g. ring_mul r ((chi:H->A) g)))`)) THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. module_isomorphism r
         (group_continuous_cohomology (Dq:(Q->Q)group) (topd:(Q->Q)topology)
            (dual_module r (M:D group#(A->D->D)))
            (\g. hom_module_action (G:H group) M (act:H->D->D)
                   (\g. ring_mul r ((chi:H->A) g)) ((iv:(Q->Q)->H) g)) n,
          group_continuous_cohomology (Gal:(C->C)group) (kr:(C->C)topology)
            (dual_module r M)
            (hom_module_action Gal M (\t. act(iv((l:(C->C)->Q->Q) t)))
               (\g a. ring_mul r (ring_of_int r (cyclotomic_character c p g))
                        a)) n)
         (group_continuous_compatible_cohomology_map Gal kr (dual_module r M)
            (hom_module_action Gal M (\t. act(iv(l t)))
               (\g a. ring_mul r (ring_of_int r (cyclotomic_character c p g))
                        a)) n l (\x. x))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC GROUP_CONTINUOUS_COHOMOLOGY_ISOMORPHISM THEN
    EXISTS_TAC `l':(Q->Q)->C->C` THEN EXISTS_TAC `\x:D->A. x` THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM;
                 MODULE_HOMOMORPHISM_ID] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o ISPECL
   [`q:num`; `padic_number_field q`; `c:C ring`;
    `I:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)`;
    `hq:((num->int->bool)#(num->int->bool)->bool)->C`; `p:num`; `r:A ring`;
    `M:D group#(A->D->D)`;
    `\t. (act:H->D->D)((iv:(Q->Q)->H)((l:(C->C)->Q->Q) t))`;
    `invf:(((num->C->C)->A)->bool)->A`] o check (fun th ->
      is_forall(concl th) && can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "group_continuous_cup_product")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    ASM_REWRITE_TAC[RING_ISOMORPHISM_I];
    DISCH_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. module r
         (group_continuous_cohomology (Dq:(Q->Q)group) (topd:(Q->Q)topology)
          (dual_module r (M:D group#(A->D->D)))
          (\g. hom_module_action (G:H group) M (act:H->D->D)
                 (\g. ring_mul r ((chi:H->A) g)) ((iv:(Q->Q)->H) g)) n) /\
        module r
         (group_continuous_cohomology (Gal:(C->C)group) (kr:(C->C)topology)
          (dual_module r M)
          (hom_module_action Gal M (\t. act(iv((l:(C->C)->Q->Q) t)))
             (\g a. ring_mul r (ring_of_int r (cyclotomic_character c p g)) a))
          n) /\
        module r (group_continuous_cohomology Dq topd M (\g. act(iv g)) n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `i <= 2`) o SPEC `i:num` o
    check (fun th ->
    is_forall(concl th) && can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "group_continuous_cup_product")) (concl th))) THEN
  FIRST_ASSUM(MP_TAC o SPEC `2 - i` o check (fun th ->
    is_forall(concl th) && not(is_conj(snd(dest_forall(concl th)))) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "group_continuous_compatible_cohomology_map"))
      (concl th))) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o SPEC `i:num` o check (fun th ->
    is_forall(concl th) && is_conj(snd(dest_forall(concl th))) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "group_continuous_compatible_cohomology_map"))
      (concl th))) THEN
  REPEAT DISCH_TAC THEN
  W(fun (asl,w) ->
    let thlf = snd(el 0 asl) and thpsi = snd(el 1 asl)
    and thphi = snd(el 2 asl) and mods = snd(el 3 asl) in
    let m2 = SPEC `2 - i` mods in
    let thdpsi = MATCH_MP MODULE_ISOMORPHISM_DUAL_MODULE_MAP
      (CONJ (CONJUNCT1 m2) (CONJ (CONJUNCT1(CONJUNCT2 m2)) thpsi)) in
    let thc1 = MATCH_MP MODULE_ISOMORPHISM_COMPOSE (CONJ thphi thlf) in
    let thc2 = MATCH_MP MODULE_ISOMORPHISM_COMPOSE (CONJ thc1 thdpsi) in
    MATCH_MP_TAC MODULE_ISOMORPHISM_EQ_GEN THEN
    EXISTS_TAC (rand(concl thc2)) THEN REWRITE_TAC[thc2] THEN
    CONJ_TAC THENL [REWRITE_TAC[CONJUNCT2(CONJUNCT2(SPEC `i:num` mods))];
                    ALL_TAC] THEN
    X_GEN_TAC `x:((num->Q->Q)->D)->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM; dual_module_map] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `y:((num->Q->Q)->D->A)->bool` THEN DISCH_TAC THEN
    MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER
             (MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM thpsi)) THEN
    DISCH_THEN(MP_TAC o SPEC `y:((num->Q->Q)->D->A)->bool`) THEN
    ASM_SIMP_TAC[RESTRICTION]));;
