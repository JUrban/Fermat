(* ========================================================================= *)
(* Galois groups of algebraic closures of finite fields (Neukirch, Algebraic *)
(* Number Theory, Chap. IV, section 2, Example 5, p. 272). Let k be a finite *)
(* field with q elements and l an algebraically                              *)
(* closed field algebraic over k. The layers {x | x IN ring_carrier l /\     *)
(* x^(q^n) = x} are subfields with q^n elements containing h(k)              *)
(* (FINITE_FIELD_ALGEBRAIC_CLOSURE_LAYER), hence of degree n over k, and     *)
(* every finite subset of l lies in one (FINITE_FIELD_LAYERS_COVER). For any *)
(* normal extension of a finite field the Galois group is abelian            *)
(* (ABELIAN_GALOIS_GROUP_FINITE_FIELD) and contains the Frobenius x |-> x^q  *)
(* (FROBENIUS_IN_GALOIS_GROUP_FINITE_FIELD). On the degree n layer each      *)
(* element of the Galois group is a unique power of the Frobenius            *)
(* (GALOIS_GROUP_FINITE_FIELD_EXPONENT), and these exponents make            *)
(* galois_group (k,l) h, with the Krull topology, a procyclic group          *)
(* presented by the Frobenius (PROCYCLIC_PRESENTATION_GALOIS_FINITE_FIELD):  *)
(* Gal(F_q-bar/F_q) = Z-hat with the Frobenius as 1, so procyclic.ml's       *)
(* H^1_cont of a procyclic group and its count of unramified classes apply   *)
(* to the residue Galois groups of local fields. The results without         *)
(* topology, from the layers to GALOIS_GROUP_FINITE_FIELD_EXPONENT, are in   *)
(* Library/finite_fields.ml.                                                 *)
(* ========================================================================= *)

needs "Library/finite_fields.ml";;
needs "FLT/infgalois.ml";;
needs "FLT/procyclic.ml";;

(* ------------------------------------------------------------------------- *)
(* The Frobenius and Gal(F_q-bar/F_q) = Z-hat. For a normal extension of a   *)
(* finite field, the Frobenius \x. if x IN ring_carrier l then x^q else x is *)
(* in the Galois group: it restricts to each finite Galois subfield as       *)
(* galois.ml's GALOIS_GROUP_FROBENIUS, and infgalois.ml's                    *)
(* GALOIS_GROUP_COMPATIBLE_RESTRICTIONS glues these                          *)
(* (FROBENIUS_IN_GALOIS_GROUP_FINITE_FIELD); the Galois group is abelian     *)
(* since its restrictions to finite Galois subfields are cyclic              *)
(* (finite_fields.ml's ABELIAN_GALOIS_GROUP_FINITE_FIELD). For l             *)
(* algebraically closed, every element f acts on the degree n layer as       *)
(* x |-> x^(q^j) for a unique j < n (finite_fields.ml's                      *)
(* GALOIS_GROUP_FINITE_FIELD_EXPONENT), and n, f |-> &j is a procyclic       *)
(* presentation with the Frobenius as generator                              *)
(* (PROCYCLIC_PRESENTATION_GALOIS_FINITE_FIELD): homomorphisms onto the      *)
(* discrete Z/n, compatible under divisibility, whose kernels Gal(l/layer)   *)
(* form a base at 1 (Neukirch's G(F_q^n|F_q) = Z/nZ and the projective       *)
(* limit).                                                                   *)
(* ------------------------------------------------------------------------- *)

let FROBENIUS_IN_GALOIS_GROUP_FINITE_FIELD = prove
 (`!(h:A->B) k l.
        FINITE(ring_carrier k) /\ normal_extension(k,l) h
        ==> (\x. if x IN ring_carrier l
                 then ring_pow l x (CARD(ring_carrier k)) else x)
            IN group_carrier(galois_group(k,l) h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field_extension(k:A ring,l:B ring) h` ASSUME_TAC THENL
   [ASM_MESON_TAC[NORMAL_IMP_ALGEBRAIC_EXTENSION;
                  ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL
   [`h:A->B`; `k:A ring`; `l:B ring`;
    `\e. {\x. if x IN e then ring_pow l x (CARD(ring_carrier(k:A ring)))
              else (x:B)}`]
   GALOIS_GROUP_COMPATIBLE_RESTRICTIONS) THEN
  ASM_REWRITE_TAC[NOT_INSERT_EMPTY; SING_SUBSET; IMAGE_CLAUSES; IN_SING] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `e:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `e:B->bool`]
                    FINITE_GALOIS_SUBFIELDS_FINITE_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o
        GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS]) THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (e:B->bool)`]
                    GALOIS_GROUP_FROBENIUS) THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                   RING_POW_SUBFIELD_GENERATED;
                   FIELD_EXTENSION_INTO_SUBFIELD_GENERATED];
      MAP_EVERY X_GEN_TAC [`e:B->bool`; `e':B->bool`] THEN STRIP_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
      ASM_CASES_TAC `(x:B) IN e` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x:B) IN e'` (fun th -> REWRITE_TAC[th]) THEN
      ASM SET_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `g:B->B` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `(\x. if x IN ring_carrier l
         then ring_pow l x (CARD(ring_carrier(k:A ring))) else x) = (g:B->B)`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN COND_CASES_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
                  FINITE_GALOIS_SUBFIELDS_ELEMENT) THEN
    ASM_SIMP_TAC[FINITE_FIELD_NORMAL_IMP_GALOIS] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:B->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o C AP_THM `x:B`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    MP_TAC(ISPECL [`h:A->B`; `g:B->B`; `k:A ring`; `l:B ring`]
                  GALOIS_GROUP_PERMUTES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x:B` o CONJUNCT1 o
      GEN_REWRITE_RULE I [permutes]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let PROCYCLIC_PRESENTATION_GALOIS_FINITE_FIELD = prove
 (`!(h:A->B) k l.
        FINITE(ring_carrier k) /\ algebraic_extension(k,l) h /\
        algebraically_closed_field l
        ==> procyclic_presentation (galois_group(k,l) h)
             (krull_topology(k,l) h)
             (\x. if x IN ring_carrier l
                  then ring_pow l x (CARD(ring_carrier k)) else x)
             (\n f. &(@j. j < n /\
                          !x. x IN ring_carrier l /\
                              ring_pow l x (CARD(ring_carrier k) EXP n) = x
                              ==> f x =
                                  ring_pow l x (CARD(ring_carrier k) EXP j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(k:A ring,l:B ring) h /\ normal_extension(k,l) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                 ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  ABBREV_TAC `q = CARD(ring_carrier(k:A ring))` THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
                FROBENIUS_IN_GALOIS_GROUP_FINITE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `p = \n (f:B->B).
          &(@j. j < n /\
                !x. x IN ring_carrier l /\ ring_pow l x (q EXP n) = x
                    ==> f x = ring_pow l x (q EXP j)):int` THEN
  SUBGOAL_THEN
   `!n f j. ~(n = 0) /\ f IN group_carrier(galois_group(k,l) (h:A->B))
            ==> ((p:num->(B->B)->int) n f = &j <=>
                 j < n /\
                 !x. x IN ring_carrier l /\ ring_pow l x (q EXP n) = x
                     ==> f x = ring_pow l x (q EXP j))`
  (LABEL_TAC "p") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "p" THEN REWRITE_TAC[INT_OF_NUM_EQ] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `f:B->B`]
                  GALOIS_GROUP_FINITE_FIELD_EXPONENT) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `i:num`) ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(@j. j < n /\
           !x. x IN ring_carrier l /\ ring_pow l x (q EXP n) = x
               ==> (f:B->B) x = ring_pow l x (q EXP j)) = i`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SELECT_UNIQUE THEN REWRITE_TAC[] THEN
      X_GEN_TAC `y:num` THEN EQ_TAC THENL
       [DISCH_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      EQ_TAC THENL
       [DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n f. ~(n = 0) /\ f IN group_carrier(galois_group(k,l) (h:A->B))
          ==> ?j. j < n /\ (p:num->(B->B)->int) n f = &j`
  (LABEL_TAC "p0") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `f:B->B`]
                  GALOIS_GROUP_FINITE_FIELD_EXPONENT) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `i:num` o CONJUNCT1) THEN
    EXISTS_TAC `i:num` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[procyclic_presentation] THEN
  ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; ABELIAN_GALOIS_GROUP_FINITE_FIELD] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!f. f IN group_carrier(galois_group(k,l) (h:A->B))
          ==> (p:num->(B->B)->int) n f IN group_carrier(integer_mod_group n)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "p0" (MP_TAC o SPECL [`n:num`; `f:B->B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[INTEGER_MOD_GROUP; LE_1; IN_ELIM_THM; INT_POS;
                   INT_OF_NUM_LT];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      REWRITE_TAC[INTEGER_MOD_GROUP;
                  (CONJUNCT2 o CONJUNCT2 o CONJUNCT2) GALOIS_GROUP] THEN
      MAP_EVERY X_GEN_TAC [`f:B->B`; `g:B->B`] THEN STRIP_TAC THEN
      USE_THEN "p0" (MP_TAC o SPECL [`n:num`; `f:B->B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      USE_THEN "p0" (MP_TAC o SPECL [`n:num`; `g:B->B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_REM] THEN
      SUBGOAL_THEN
       `(f:B->B) o (g:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `f:B->B`; `g:B->B`]
                      GROUP_MUL) THEN
        ASM_REWRITE_TAC[(CONJUNCT2 o CONJUNCT2 o CONJUNCT2) GALOIS_GROUP];
        ALL_TAC] THEN
      USE_THEN "p" (fun th -> ASM_SIMP_TAC[th; MOD_LT_EQ]) THEN
      SUBGOAL_THEN
       `!x. x IN ring_carrier l /\ ring_pow l x (q EXP n) = x
            ==> (f:B->B) x = ring_pow l x (q EXP i)`
      (LABEL_TAC "f") THENL
       [USE_THEN "p" (MP_TAC o SPECL [`n:num`; `f:B->B`; `i:num`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!x. x IN ring_carrier l /\ ring_pow l x (q EXP n) = x
            ==> (g:B->B) x = ring_pow l x (q EXP j)`
      (LABEL_TAC "g") THENL
       [USE_THEN "p" (MP_TAC o SPECL [`n:num`; `g:B->B`; `j:num`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `x:B` THEN STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
      MP_TAC(MATCH_MP FINITE_FIELD_LAYER_POW
       (CONJ (ASSUME `(x:B) IN ring_carrier l`)
             (ASSUME `ring_pow l (x:B) (q EXP n) = x`))) THEN
      DISCH_THEN(fun th ->
        ASSUME_TAC(MP (SPEC `i + j:num` (CONJUNCT1(CONJUNCT2 th)))
                      (ASSUME `~(n = 0)`)) THEN
        ASSUME_TAC(SPEC `q EXP j` (CONJUNCT2(CONJUNCT2 th)))) THEN
      USE_THEN "g" (fun th -> REWRITE_TAC[MATCH_MP th
        (CONJ (ASSUME `(x:B) IN ring_carrier l`)
              (ASSUME `ring_pow l (x:B) (q EXP n) = x`))]) THEN
      SUBGOAL_THEN
       `(f:B->B) (ring_pow l x (q EXP j)) =
        ring_pow l (ring_pow l x (q EXP j)) (q EXP i)`
      SUBST1_TAC THENL
       [USE_THEN "f" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW];
        ASM_SIMP_TAC[RING_POW_POW; GSYM EXP_ADD] THEN
        REWRITE_TAC[ARITH_RULE `j + i:num = i + j`] THEN ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[CONTINUOUS_MAP_INTO_DISCRETE_TOPOLOGY_FIBRES] THEN
      REWRITE_TAC[krull_topology; TOPSPACE_POINTWISE_TOPOLOGY] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:int` THEN
      ASM_SIMP_TAC[INTEGER_MOD_GROUP; LE_1; IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `?j. (y:int) = &j /\ j < n`
       (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
      THENL
       [EXISTS_TAC `num_of_int y` THEN
        ASM_SIMP_TAC[INT_OF_NUM_OF_INT; GSYM INT_OF_NUM_LT];
        ALL_TAC] THEN
      MATCH_MP_TAC(MESON[]
       `!t. (s:(B->B)->bool) = t /\ open_in (top:(B->B)topology) t
            ==> open_in top s`) THEN
      EXISTS_TAC
       `{f | f IN group_carrier(galois_group(k,l) (h:A->B)) /\
             !x. x IN {x | x IN ring_carrier l /\ ring_pow l x (q EXP n) = x}
                 ==> f x = (\x. ring_pow l x (q EXP j)) x}` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `f:B->B` THEN
        ASM_CASES_TAC
         `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))` THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "p" (fun th -> ASM_SIMP_TAC[th]);
        MATCH_MP_TAC OPEN_IN_POINTWISE_TOPOLOGY_AGREE THEN
        MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`]
                      FINITE_FIELD_ALGEBRAIC_CLOSURE_LAYER) THEN
        ASM_SIMP_TAC[HAS_SIZE]];
      USE_THEN "p" (fun th -> ASM_SIMP_TAC[th; INT_OF_NUM_REM; MOD_LT_EQ]) THEN
      X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:B ring`; `q:num`; `n:num`; `x:B`]
                    FINITE_FIELD_LAYER_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `1` o CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[EXP_1]];
    MAP_EVERY X_GEN_TAC [`m:num`; `n:num`; `f:B->B`] THEN STRIP_TAC THEN
    USE_THEN "p0" (MP_TAC o SPECL [`n:num`; `f:B->B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_REM] THEN
    CONV_TAC SYM_CONV THEN
    USE_THEN "p" (fun th -> ASM_SIMP_TAC[th; MOD_LT_EQ]) THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier l /\ ring_pow l x (q EXP n) = x
          ==> (f:B->B) x = ring_pow l x (q EXP j)`
    ASSUME_TAC THENL
     [USE_THEN "p" (MP_TAC o SPECL [`n:num`; `f:B->B`; `j:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `t:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    MP_TAC(ISPECL [`l:B ring`; `q:num`; `m:num`; `x:B`]
                  FINITE_FIELD_LAYER_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `t:num`)
     (MP_TAC o SPEC `j:num` o CONJUNCT1)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `w:(B->B)->bool` THEN
    REWRITE_TAC[(CONJUNCT1 o CONJUNCT2) GALOIS_GROUP] THEN
    REWRITE_TAC[krull_topology] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`group_carrier(galois_group(k,l) (h:A->B))`;
                   `w:(B->B)->bool`; `I:B->B`]
                  POINTWISE_TOPOLOGY_NEIGHBOURHOOD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `s INTER ring_carrier(l:B ring)`]
                  FINITE_FIELD_LAYERS_COVER) THEN
    ASM_SIMP_TAC[FINITE_INTER; INTER_SUBSET] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:B->B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; I_THM] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier l /\ ring_pow l x (q EXP n) = x
          ==> (f:B->B) x = x`
    ASSUME_TAC THENL
     [USE_THEN "p" (MP_TAC o SPECL [`n:num`; `f:B->B`; `0`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[EXP] THEN SIMP_TAC[RING_POW_1];
      ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(x:B) IN ring_carrier l` THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
      ASM SET_TAC[];
      MP_TAC(ISPECL [`h:A->B`; `f:B->B`; `k:A ring`; `l:B ring`]
                    GALOIS_GROUP_PERMUTES) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `x:B` o CONJUNCT1 o
        GEN_REWRITE_RULE I [permutes]) THEN
      ASM_REWRITE_TAC[]]]);;
