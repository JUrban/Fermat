(* ========================================================================= *)
(* Flatness over Z_p and over Z_(p). For a prime p and a field extension h   *)
(* of Q_p = padic_number_field p into c, Z_p = padic_integer_ring p sits in  *)
(* c through h o padic_integer_inclusion p as a domain in which every        *)
(* nonzero element divides a power of p and Z is dense: every x in Z_p is N  *)
(* + p^n d (PADIC_INTEGER_RING_APPROXIMATION, by localfield.ml's             *)
(* DEDEKIND_ADIC_COMPLETION_APPROX; PADIC_INTEGER_RING_EMBEDDED). For a      *)
(* monomorphism e: k -> c from a field of characteristic 0, with c algebraic *)
(* over Q_p, the copy rat_localized_at k p of Z_(p) is the set of x in the   *)
(* prime field with e x integral over Z_p, and e maps it into Z_p            *)
(* (PADIC_EMBEDDING_RAT_LOCALIZED_AT, by localfield_l2g.ml's                 *)
(* PADIC_EMBEDDING_PLACE and PADIC_EMBEDDING_PRIME_SUBFIELD_IN_IMAGE). Let k *)
(* be Galois over its prime field, c algebraically closed and algebraic over *)
(* Q_p, and M a finite abelian group on which G, the Galois group of Z_(p)   *)
(* in k, acts by automorphisms at finite level. If M is a flat Galois module *)
(* over Z_p in c for the action through local_galois_to_global (k,c) e, it   *)
(* is a flat Galois module over Z_(p) (FLAT_GALOIS_MODULE_OF_PADIC, L2 =>    *)
(* global at module level), by flatrep.ml's two-field descent                *)
(* FLAT_GALOIS_MODULE_DESCENT_EMBEDDING, with the descent hypothesis for Z_p *)
(* in c from finflat.ml's FIELD_OF_FRACTIONS_GALOIS_DESCENT. Conversely, for *)
(* k algebraically closed, flatness over Z_(p) gives flatness over Z_p       *)
(* (FLAT_GALOIS_MODULE_IMP_PADIC, by finflat.ml's                            *)
(* FLAT_GALOIS_MODULE_CHANGE_FIELD along e and                               *)
(* FLAT_GALOIS_MODULE_BASE_CHANGE along Z_(p) -> Z_p). At the matrix level,  *)
(* galois_rep_flat_at_padic is the L2 form of flatrep.ml's                   *)
(* galois_rep_flat_at, with every finite level module flat over Z_p for the  *)
(* action through local_galois_to_global; it implies galois_rep_flat_at      *)
(* (GALOIS_REP_FLAT_AT_OF_PADIC) and, for l algebraically closed, is         *)
(* equivalent to it (GALOIS_REP_FLAT_AT_PADIC_IFF).                          *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 7 theorems of this file are kept.    *)

needs "FLT/flatrep.ml";;
needs "FLT/localfield_l2g.ml";;

(* ------------------------------------------------------------------------- *)
(* Z_p inside an extension of Q_p, and the copy of Z_(p). Z is dense in Z_p  *)
(* and every nonzero element of the DVR Z_p divides a power of p             *)
(* (flatrep.ml's DVR_DIVIDES_UNIFORMIZER_POW). An element of the prime field *)
(* of k lies in Z_(p) exactly when its image is integral over Z_p            *)
(* (localfield_l2g.ml's PADIC_EMBEDDING_PLACE with flatrep.ml's              *)
(* RAT_LOCALIZED_AT_PLACE). Its image lies in h(Q_p)                         *)
(* (PADIC_EMBEDDING_PRIME_SUBFIELD_IN_IMAGE), so for an element of Z_(p) it  *)
(* lies in Z_p, which is integrally closed (flatrep.ml's                     *)
(* INTEGRALLY_CLOSED_INTEGRAL_IMAGE).                                        *)
(* ------------------------------------------------------------------------- *)

let PADIC_INTEGER_RING_APPROXIMATION = prove
 (`!p n x.
        prime p /\ x IN ring_carrier(padic_integer_ring p)
        ==> ?N d. d IN ring_carrier(padic_integer_ring p) /\
                  ring_sub (padic_integer_ring p) x (padic_integer_map p N) =
                  ring_mul (padic_integer_ring p)
                   (ring_pow (padic_integer_ring p)
                     (padic_integer_map p (&p)) n) d`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `ideal_generated integer_ring {&p:int}`;
                 `x:num->(int->bool)`; `n:num`]
    DEDEKIND_ADIC_COMPLETION_APPROX) THEN
  ASM_SIMP_TAC[GSYM padic_integer_ring; GSYM padic_integer_map;
               DEDEKIND_INTEGER_RING; INTEGER_RING_PRIME_IDEAL_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `N:int` THEN
  SUBGOAL_THEN `padic_integer_map p (&p) IN ring_carrier(padic_integer_ring p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `integer_ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ideal_pow")) (concl th) &&
    can (find_term ((=) `N:int`)) (concl th))) THEN
  ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL; IN_IDEAL_GENERATED_SING_EQ; RING_POW;
               ring_divides] THEN
  MESON_TAC[]);;

let PADIC_INTEGER_RING_EMBEDDED = prove
 (`!p (c:C ring) h.
        prime p /\ field_extension(padic_number_field p,c) h
        ==> integral_domain(padic_integer_ring p) /\
            ring_monomorphism(padic_integer_ring p,c)
              (h o padic_integer_inclusion p) /\
            (!a. a IN ring_carrier(padic_integer_ring p) /\
                 ~(a = ring_0(padic_integer_ring p))
                 ==> ?s d. d IN ring_carrier(padic_integer_ring p) /\
                           ring_mul c ((h o padic_integer_inclusion p) a)
                             ((h o padic_integer_inclusion p) d) =
                           ring_pow c (ring_of_num c p) s) /\
            (!n a. a IN ring_carrier(padic_integer_ring p)
                   ==> ?N d. d IN ring_carrier(padic_integer_ring p) /\
                             ring_sub c ((h o padic_integer_inclusion p) a)
                               (ring_of_int c N) =
                             ring_mul c (ring_pow c (ring_of_num c p) n)
                               ((h o padic_integer_inclusion p) d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PADIC_NUMBER_FIELD) THEN
  REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `padic_number_field p` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[field_extension];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
                  padic_integer_inclusion p` THEN
  SUBGOAL_THEN
   `!N. (u:(num->int->bool)->C) (padic_integer_map p N) = ring_of_int c N`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `padic_integer_ring p`;
                   `padic_integer_map p`] RING_HOMOMORPHISM_RING_OF_INT) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    DISCH_THEN(MP_TAC o SPEC `N:int`) THEN
    REWRITE_TAC[INTEGER_RING_OF_INT; I_THM] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_ACCEPT_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT (ASSUME
     `ring_homomorphism(padic_integer_ring p,c)
        (u:(num->int->bool)->C)`));
    ALL_TAC] THEN
  SUBGOAL_THEN `padic_integer_map p (&p) IN ring_carrier(padic_integer_ring p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `integer_ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. (u:(num->int->bool)->C)
          (ring_pow (padic_integer_ring p) (padic_integer_map p (&p)) s) =
        ring_pow c (ring_of_num c p) s`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`padic_integer_map p (&p)`; `s:num`]
     (MATCH_MP RING_HOMOMORPHISM_POW (ASSUME
       `ring_homomorphism(padic_integer_ring p,c)
          (u:(num->int->bool)->C)`))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM RING_OF_INT_OF_NUM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `a:num->int->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `padic_integer_map p (&p)`;
                   `a:num->int->bool`] DVR_DIVIDES_UNIFORMIZER_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN `d:num->int->bool`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`s:num`; `d:num->int->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `(u:(num->int->bool)->C)
        (ring_mul (padic_integer_ring p) a d)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
       `ring_homomorphism(padic_integer_ring p,c)
          (u:(num->int->bool)->C)`)) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`n:num`; `a:num->int->bool`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`p:num`; `n:num`; `a:num->int->bool`]
      PADIC_INTEGER_RING_APPROXIMATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:int` (X_CHOOSE_THEN `d:num->int->bool`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`N:int`; `d:num->int->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `padic_integer_map p N IN ring_carrier(padic_integer_ring p)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `integer_ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; INTEGER_RING; IN_UNIV];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(u:(num->int->bool)->C)
        (ring_sub (padic_integer_ring p) a (padic_integer_map p N))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`a:num->int->bool`; `padic_integer_map p N`]
       (MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
         `ring_homomorphism(padic_integer_ring p,c)
            (u:(num->int->bool)->C)`))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul c ((u:(num->int->bool)->C)
                    (ring_pow (padic_integer_ring p)
                      (padic_integer_map p (&p)) n)) (u d)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
       `ring_homomorphism(padic_integer_ring p,c)
          (u:(num->int->bool)->C)`)) THEN
      ASM_SIMP_TAC[RING_POW];
      ASM_REWRITE_TAC[]]]);;

let PADIC_EMBEDDING_RAT_LOCALIZED_AT = prove
 (`!p (c:C ring) h (k:A ring) e.
        ring_char k = 0 /\ field k /\ prime p /\
        algebraic_extension(padic_number_field p,c) h /\
        ring_monomorphism(k,c) e
        ==> rat_localized_at k p =
            {x | x IN ring_carrier(subfield_generated k {}) /\
                 integral_element (padic_integer_ring p,c)
                  (h o padic_integer_inclusion p) (e x)} /\
            !x. x IN rat_localized_at k p
                ==> e x IN IMAGE (h o padic_integer_inclusion p)
                                 (ring_carrier(padic_integer_ring p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th = `ring_monomorphism(k:A ring,c:C ring) e`)) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `k:A ring`; `e:A->C`] PADIC_EMBEDDING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `v = {x | x IN ring_carrier k /\
             integral_element (padic_integer_ring p,c)
              ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
               padic_integer_inclusion p) ((e:A->C) x)}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:A->bool`) ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    RAT_LOCALIZED_AT_PLACE) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN EXPAND_TAC "v" THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `(e:A->C) x`] INTEGRALLY_CLOSED_INTEGRAL_IMAGE) THEN
  REWRITE_TAC[GSYM padic_number_field; GSYM padic_integer_inclusion] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[INTEGER_ADIC_COMPLETION; DVR; PID_IMP_INTEGRALLY_CLOSED];
    ASM_SMT_TAC[field_extension];
    MATCH_MP_TAC PADIC_EMBEDDING_PRIME_SUBFIELD_IN_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `k:A ring`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Flatness over Z_p and over Z_(p). FLAT_GALOIS_MODULE_OF_PADIC applies     *)
(* FLAT_GALOIS_MODULE_DESCENT_EMBEDDING with R = Z_(p), rc = Z_p, uc = h o   *)
(* padic_integer_inclusion p, L = local_galois_to_global (k,c) e (which maps *)
(* every automorphism t of c into G with e o L t = t o e,                    *)
(* LOCAL_GALOIS_TO_GLOBAL) and pr = p. The G-fixed elements of k lie in the  *)
(* prime field since k is Galois over it, so those with image integral over  *)
(* Z_p lie in Z_(p); the stabilizers are Galois-closed at finite level       *)
(* (flatrep.ml's GALOIS_ACTION_FINITE_LEVEL_CLOSED_STABILIZERS).             *)
(* ------------------------------------------------------------------------- *)

let FLAT_GALOIS_MODULE_OF_PADIC = prove
 (`!(k:A ring) p (c:C ring) h e (M:V group) (act:(A->A)->V->V).
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\ prime p /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        ring_monomorphism(k,c) e /\
        abelian_group M /\ FINITE(group_carrier M) /\
        group_action
         (galois_group(subring_generated k (rat_localized_at k p),k) (\x. x))
         (group_carrier M) act /\
        (!g. g IN group_carrier
                   (galois_group(subring_generated k (rat_localized_at k p),k)
                                (\x. x))
             ==> group_homomorphism(M,M) (act g)) /\
        (?s. FINITE s /\ s SUBSET ring_carrier k /\
             !g. g IN group_carrier
                        (galois_group
                          (subring_generated k (rat_localized_at k p),k)
                          (\x. x)) /\
                 (!x. x IN s ==> g x = x)
                 ==> !y. y IN group_carrier M ==> act g y = y) /\
        flat_galois_module (padic_integer_ring p,c)
         (h o padic_integer_inclusion p) M
         (\t. act(local_galois_to_global (k,c) e t))
        ==> flat_galois_module
             (subring_generated k (rat_localized_at k p),k) (\x. x) M act`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Z = rat_localized_at (k:A ring) p` THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION;
                  ALGEBRAIC_IMP_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th = `ring_monomorphism(k:A ring,c:C ring) e`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    galois_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION; galois_extension;
                 ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `k:A ring`; `e:A->C`] PADIC_EMBEDDING_RAT_LOCALIZED_AT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  DISCH_THEN(ASSUME_TAC o GEN `x:A` o snd o EQ_IMP_RULE o SPEC `x:A`) THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th =
      `ring_monomorphism(padic_integer_ring p,c:C ring) u`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_of_num k p IN (Z:A->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `rat_localized_at k p = (Z:A->bool)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[rat_localized_at] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`&p:int`; `&1:int`] THEN
    REWRITE_TAC[INT_DIVIDES_ONE; RING_OF_INT_OF_NUM] THEN CONJ_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_EQ; INT_ARITH `~(&p:int = -- &1)`] THEN
      ASM_SMT_TAC[PRIME_1];
      REWRITE_TAC[RING_OF_NUM_1] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_DIV_1 THEN REWRITE_TAC[RING_OF_NUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k p = ring_0 (k:A ring))` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_char (k:A ring) = 0` THEN REWRITE_TAC[RING_CHAR_EQ_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_SMT_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!N. ring_of_int k N IN (Z:A->bool)` ASSUME_TAC THENL
   [GEN_TAC THEN UNDISCH_TAC `rat_localized_at k p = (Z:A->bool)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[rat_localized_at] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`N:int`; `&1:int`] THEN
    REWRITE_TAC[INT_DIVIDES_ONE; RING_OF_INT_OF_NUM] THEN CONJ_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_EQ; INT_ARITH `~(&p:int = -- &1)`] THEN
      ASM_SMT_TAC[PRIME_1];
      REWRITE_TAC[RING_OF_NUM_1] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_DIV_1 THEN REWRITE_TAC[RING_OF_INT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->C)(ring_of_num k p) = ring_of_num c p /\
    !N. (e:A->C)(ring_of_int k N) = ring_of_int c N`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM;
                  RING_HOMOMORPHISM_RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier c /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c) u)
             ==> t y = y)
        ==> ?a b. a IN ring_carrier(padic_integer_ring p) /\
                  b IN ring_carrier(padic_integer_ring p) /\
                  ~(b = ring_0(padic_integer_ring p)) /\
                  ring_mul c (u b) y = (u:(num->int->bool)->C) a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `padic_number_field p`;
                   `c:C ring`; `padic_integer_inclusion p`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`; `y:C`]
      FIELD_OF_FRACTIONS_GALOIS_DESCENT) THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier k /\
        (!g. g IN group_carrier
                   (galois_group(subring_generated k Z,k) (\x. x))
             ==> g y = y) /\
        integral_element (padic_integer_ring p,c) u ((e:A->C) y)
        ==> y IN (Z:A->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "subfield_generated")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`] FIXED_FIELD_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[IN_FIXED_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_integer_ring p,c) u)
        ==> local_galois_to_global (k,c) e t IN
            group_carrier(galois_group(subring_generated k Z,k) (\x. x)) /\
            !x. x IN ring_carrier k
                ==> (e:A->C)(local_galois_to_global (k,c) e t x) = t(e x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LOCAL_GALOIS_TO_GLOBAL THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x g. x IN group_carrier M /\
          g IN group_carrier
                (galois_group(subring_generated k Z,k) (\x:A. x)) /\
          (!y. y IN fixed_field k
                     {f | f IN group_carrier
                                 (galois_group(subring_generated k Z,k)
                                              (\x. x)) /\
                          act f x = x}
               ==> g y = y)
          ==> (act:(A->A)->V->V) g x = x`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GALOIS_ACTION_FINITE_LEVEL_CLOSED_STABILIZERS THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `group_action (galois_group(subring_generated k Z,k) (\x:A. x))
                     (group_carrier M) (act:(A->A)->V->V)` THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `s:A->bool`)) (concl th))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n a. a IN ring_carrier(padic_integer_ring p)
          ==> ?z d. z IN (Z:A->bool) /\
                    d IN ring_carrier(padic_integer_ring p) /\
                    ring_sub c (u a) ((e:A->C) z) =
                    ring_mul c (ring_pow c (ring_of_num c p) n) (u d)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n:num`; `a:num->int->bool`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `a:num->int->bool`] o
      check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_of_int")) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_sub")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:int` (X_CHOOSE_THEN `d:num->int->bool`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`ring_of_int (k:A ring) N`; `d:num->int->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "galois_group")) (lhs(concl th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `Z:A->bool`;
                 `padic_integer_ring p`; `u:(num->int->bool)->C`;
                 `local_galois_to_global (k:A ring,c:C ring) e`;
                 `ring_of_num (k:A ring) p`; `M:V group`;
                 `act:(A->A)->V->V`]
    FLAT_GALOIS_MODULE_DESCENT_EMBEDDING) THEN
  ASM_REWRITE_TAC[]);;

let FLAT_GALOIS_MODULE_IMP_PADIC = prove
 (`!(k:A ring) p (c:C ring) h e (M:V group) (act:(A->A)->V->V).
        ring_char k = 0 /\ algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\ prime p /\
        algebraic_extension(padic_number_field p,c) h /\
        ring_monomorphism(k,c) e /\
        flat_galois_module
         (subring_generated k (rat_localized_at k p),k) (\x. x) M act
        ==> flat_galois_module (padic_integer_ring p,c)
             (h o padic_integer_inclusion p) M
             (\t. act(local_galois_to_global (k,c) e t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                  ALGEBRAIC_IMP_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th = `ring_monomorphism(k:A ring,c:C ring) e`)) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `k:A ring`; `e:A->C`] PADIC_EMBEDDING_RAT_LOCALIZED_AT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION] THEN STRIP_TAC THEN
  ABBREV_TAC `Z = rat_localized_at (k:A ring) p` THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subring_generated k (Z:A->bool)`; `k:A ring`; `c:C ring`;
                 `\x:A. x`; `e:A->C`;
                 `local_galois_to_global (k:A ring,c:C ring) e`;
                 `M:V group`; `act:(A->A)->V->V`]
    FLAT_GALOIS_MODULE_CHANGE_FIELD) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION] THEN ANTS_TAC THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    MATCH_MP_TAC LOCAL_GALOIS_TO_GLOBAL THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`e:A->C`; `u:(num->int->bool)->C`;
                 `subring_generated k (Z:A->bool)`; `padic_integer_ring p`;
                 `c:C ring`] RING_HOMOMORPHISM_MONOMORPHISM_FACTOR) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
               CARRIER_SUBRING_GENERATED_SUBRING] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `f:A->num->int->bool` STRIP_ASSUME_TAC)] THEN
  MATCH_MP_TAC FLAT_GALOIS_MODULE_BASE_CHANGE THEN
  MAP_EVERY EXISTS_TAC
   [`subring_generated k (Z:A->bool)`; `f:A->num->int->bool`;
    `(e:A->C) o (\x:A. x)`] THEN
  ASM_SIMP_TAC[o_THM; CARRIER_SUBRING_GENERATED_SUBRING;
               RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* The matrix level. galois_rep_flat_at_padic (k,l) h a j r p (c,hc,e) is    *)
(* the L2 form of flatrep.ml's galois_rep_flat_at: a/j is finite, and for    *)
(* every ideal J of a with a/J finite the level module (a/J)^N is a flat     *)
(* Galois module over Z_p in c for the action of the Galois group of c       *)
(* through local_galois_to_global (l,c) e. The good-reduction and Tate-curve *)
(* models are finite flat over Z_p, with the Galois group acting on the      *)
(* points through local_galois_to_global, and for a = Z_p the ideals J with  *)
(* a/J finite are the p^n Z_p. For (k,h) = (k0,I) and an adic representation *)
(* over a local Noetherian ring, it gives galois_rep_flat_at                 *)
(* (GALOIS_REP_FLAT_AT_OF_PADIC, at each level by                            *)
(* FLAT_GALOIS_MODULE_OF_PADIC, the level being finite as in flatrep.ml's    *)
(* GALOIS_REP_FLAT_AT_PLACE_IFF), and for l algebraically closed the two are *)
(* equivalent (GALOIS_REP_FLAT_AT_PADIC_IFF, by FLAT_GALOIS_MODULE_IMP_PADIC *)
(* in the other direction).                                                  *)
(* ------------------------------------------------------------------------- *)

let galois_rep_flat_at_padic = new_definition
 `galois_rep_flat_at_padic (k:A ring,l:B ring) (h:A->B) (a:R ring) j
                           (r:(B->B)->R^N^N) p (c:C ring,hc,e) <=>
        FINITE(ring_carrier(quotient_ring a j)) /\
        !J. ring_ideal a J /\ FINITE(ring_carrier(quotient_ring a J))
            ==> flat_galois_module
                  (padic_integer_ring p,c) (hc o padic_integer_inclusion p)
                  (FST(free_module (quotient_ring a J)
                                   {i | i < dimindex(:N)}))
                  (\t. matrix_action (quotient_ring a J)
                         (\g. ring_matrix_map (ring_coset a J) (r g))
                         (local_galois_to_global (l,c) e t))`;;

let GALOIS_REP_FLAT_AT_OF_PADIC = prove
 (`!(l:B ring) (a:R ring) j (r:(B->B)->R^N^N) p (c:C ring) hc e.
        ring_char l = 0 /\
        galois_extension(subfield_generated l {},l) I /\ prime p /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) hc /\
        ring_monomorphism(l,c) e /\
        local_ring a /\ noetherian_ring a /\ proper_ideal a j /\
        galois_rep_adic (subfield_generated l {},l) I a j r /\
        galois_rep_flat_at_padic (subfield_generated l {},l) I
          a j r p (c,hc,e)
        ==> galois_rep_flat_at (subfield_generated l {},l) I
              a j r p`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[galois_rep_flat_at; galois_rep_flat_at_padic] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `J:R->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `J:R->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION;
                  ALGEBRAIC_IMP_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  ABBREV_TAC
   `rho = \g. ring_matrix_map (ring_coset a J) ((r:(B->B)->R^N^N) g)` THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated l {},l) I,
      general_linear_group(quotient_ring a J))
     (rho:(B->B)->(R->bool)^N^N)`
  ASSUME_TAC THENL
   [EXPAND_TAC "rho" THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `a:R ring` THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_ring a (J:R->bool)`;
                 `galois_group(subfield_generated l {},l) (I:B->B)`;
                 `rho:(B->B)->(R->bool)^N^N`] GROUP_MODULE_MATRIX_ACTION) THEN
  ASM_REWRITE_TAC[group_module] THEN STRIP_TAC THEN
  MATCH_MP_TAC FLAT_GALOIS_MODULE_OF_PADIC THEN
  MAP_EVERY EXISTS_TAC
   [`c:C ring`; `hc:((num->int->bool)#(num->int->bool)->bool)->C`;
    `e:B->C`] THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`quotient_ring a (J:R->bool)`;
      `FST(free_module (quotient_ring a (J:R->bool)) {i | i < dimindex(:N)})`;
      `SND(free_module (quotient_ring a (J:R->bool)) {i | i < dimindex(:N)})`]
     MODULE_IMP_ABELIAN_GROUP) THEN
    ASM_REWRITE_TAC[PAIR];
    MATCH_MP_TAC FINITE_FREE_MODULE THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPEC `quotient_ring a (J:R->bool)`
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL [`a:R ring`; `j:R->bool`; `J:R->bool`]
      IDEAL_POW_SUBSET_FINITE_QUOTIENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o
      GEN_REWRITE_RULE I [galois_rep_adic_continuous]) THEN
    REWRITE_TAC[galois_rep_finite_level; GENERAL_LINEAR_GROUP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:B->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:B->B` THEN STRIP_TAC THEN
    X_GEN_TAC `y:num->R->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix a ((r:(B->B)->R^N^N) g)` ASSUME_TAC THENL
     [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group(subfield_generated l {},l) (I:B->B)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(rho:(B->B)->(R->bool)^N^N) g =
      rho (group_id(galois_group(subfield_generated l {},l) I))`
    ASSUME_TAC THENL
     [MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_OF_ID (ASSUME
       `group_homomorphism
         (galois_group(subfield_generated l {},l) I,
          general_linear_group(quotient_ring a J))
         (rho:(B->B)->(R->bool)^N^N)`)) THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
      EXPAND_TAC "rho" THEN REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM(MATCH_MP RING_MATRIX_MAP_1 (MATCH_MP
        RING_HOMOMORPHISM_RING_COSET (ASSUME `ring_ideal a (J:R->bool)`)))] THEN
      MP_TAC(ISPECL [`a:R ring`; `J:R->bool`; `(r:(B->B)->R^N^N) g`;
                     `ring_matrix_1 a:R^N^N`]
        RING_MATRIX_MAP_RING_COSET_EQ) THEN
      ASM_REWRITE_TAC[RING_MATRIX_1] THEN DISCH_THEN SUBST1_TAC THEN
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `ideal_pow a j n SUBSET (J:R->bool)`)) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:B->B` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `ideal_pow a j n:R->bool`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM(MATCH_MP RING_MATRIX_MAP_1 (MATCH_MP
        RING_HOMOMORPHISM_RING_COSET
        (ISPECL [`a:R ring`; `j:R->bool`; `n:num`] RING_IDEAL_IDEAL_POW)))] THEN
      MP_TAC(ISPECL [`a:R ring`; `ideal_pow a j n:R->bool`;
                     `(r:(B->B)->R^N^N) g`; `ring_matrix_1 a:R^N^N`]
        RING_MATRIX_MAP_RING_COSET_EQ) THEN
      ASM_REWRITE_TAC[RING_MATRIX_1; RING_IDEAL_IDEAL_POW] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `matrix_action (quotient_ring a J) (rho:(B->B)->(R->bool)^N^N)
        (group_id(galois_group(subfield_generated l {},l) I)) y` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[matrix_action] THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [group_action] o check (fun th ->
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "group_action")) (concl th))) THEN
      FIRST_ASSUM ACCEPT_TAC]]);;
