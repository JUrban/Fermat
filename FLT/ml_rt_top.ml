(* ========================================================================= *)
(* MODULARITY LIFTING ON RINGS OF TRACES: THE TOPS.                          *)
(*                                                                           *)
(* The definitions are those of FLT/ml_rt_defs.ml and                        *)
(* FLT/ml_rt_types.ml: the type (Smin,ins,lin,zl,cp) of a lift               *)
(* (ml_lift_type), a Hecke datum (ml_hecke_datum), a point with its pairing  *)
(* (ml_hecke_point, ml_hecke_pairing), the link of two levels                *)
(* (ml_rung_link), and the state of a level: the module is free over the     *)
(* Hecke ring, the Hecke ring is a complete intersection over l              *)
(* (ml_ci_over), and every lift of the type over a finite local l-algebra    *)
(* on a type B has the traces of a point of the Hecke ring                   *)
(* (ml_rt_universal).                                                        *)
(*                                                                           *)
(* A top is a chain of levels: the minimal level, an insert chain above it   *)
(* (at each level one more prime qi j at which nothing is asked), a          *)
(* junction, a line chain (at each level one more prime tl j with a line),   *)
(* and in one case the passage from the flat to the ordinary condition at p. *)
(*                                                                           *)
(*   ML_RT2          the condition at p flat or strictly ordinary (cp = 0 or *)
(*       cp = 1): the module of the top level is free over its Hecke ring,   *)
(*       and every lift of r over l of the top type has the traces of a      *)
(*       point of that ring;                                                 *)
(*   ML_RT2_FLAT, ML_RT2_STRICT   its instances at cp = 0 and at cp = 1;     *)
(*   ML_RT2_ORD      the same for the ordinary condition at p, one level     *)
(*       above the chains at the flat condition.                             *)
(*                                                                           *)
(* The proof. The state of the minimal level is ML_RT_MIN of                 *)
(* FLT/ml_rt_min.ml. Downward induction along the insert chain by            *)
(* ML_RT_RUNG_INSERT (ML_RT2_INSERT_CHAIN). The Hecke datum and the state    *)
(* pass along the isomorphism of the junction                                *)
(* (ML_HECKE_DATUM_RING_ISOMORPHISM, ML_RT_STATE_RING_ISOMORPHISM). Downward *)
(* induction along the line chain by ML_RT_RUNG_LINE (ML_RT2_LINE_CHAIN).    *)
(* For the ordinary condition ML_RT_RUNG_P. At the top level the state on    *)
(* the type of l is applied to l as an algebra over itself. The induction    *)
(* carries the state on the one type (L->bool)#(L->bool), on which a rung    *)
(* reads the state of its lower level, and on the type wanted at the top. A  *)
(* rung is applied at a Frobenius element of the place of its prime          *)
(* (ML_RT2_FROBENIUS_ELEMENT, ML_RT2_INSERT_STEP, ML_RT2_LINE_STEP).         *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the overloading interface at its end.                                     *)
(* ========================================================================= *)

let ml_rt_top_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* ML_RT_MIN; in its closure ml_lift_type, ml_hecke_datum, ml_ci_over,
   ml_rt_universal, ml_tw_datum (FLT/ml_rt_defs.ml), tw_set
   (FLT/twtower.ml), mlxb_label_conjuncts (FLT/tracelifts.ml),
   IS_FROBENIUS_AT_EXISTS, IS_FROBENIUS_AT_RING_OF_INTEGERS,
   GALOIS_REP_EQUIV_REFL (FLT/galrep.ml), RESIDUE_MAP_EPIMORPHIC_IMAGE
   (FLT/artinlocal.ml) *)
needs "FLT/ml_rt_min.ml";;
type_invention_error := false;;
(* ml_hecke_pairing, ML_LIFT_TYPE_BASE_CHANGE, ML_LIFT_TYPE_EQUIV,
   ML_LIFT_LINES_OF_PLACES *)
needs "FLT/ml_rt_types.ml";;
type_invention_error := false;;
(* ML_RT_RUNG_INSERT *)
needs "FLT/ml_rt_rung_insert.ml";;
type_invention_error := false;;
(* ML_RT_RUNG_LINE *)
needs "FLT/ml_rt_rung_line.ml";;
type_invention_error := false;;
(* ML_RT_RUNG_P *)
needs "FLT/ml_rt_rung_atp.ml";;
needs "FLT/qbarunram_reps.ml";;
type_invention_error := true;;

let ml_rt_top_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Tools. A goal a1 /\ ... /\ an is split along the conjunction, one tactic  *)
(* for each part (the last tactic takes what is left). A theorem-tactic is   *)
(* applied to the conjunction of the assumptions with the given labels. A    *)
(* theorem is specialized at the terms given for the names of its variables. *)
(* A theorem A ==> C is applied to the conjunction of labelled assumptions   *)
(* (which must be A as it stands).                                           *)
(* ------------------------------------------------------------------------- *)

let rec ml_rt2_conjs (tacs:tactic list) : tactic =
  match tacs with
    [] -> ALL_TAC
  | [t] -> t
  | t::rest -> CONJ_TAC THENL [t; ml_rt2_conjs rest];;

let ml_rt2_asms (ls:string list) (ttac:thm_tactic) : tactic =
  fun (asl,w) ->
    ttac (end_itlist CONJ (map (fun l -> assoc l asl) ls)) (asl,w);;

let ml_rt2_spec (al:(string*term) list) (th:thm) : thm =
  ISPECL (map (fun v -> assoc (fst(dest_var v)) al)
              (fst(strip_forall(concl th)))) th;;

let ml_rt2_mp (th:thm) (ls:string list) (ttac:thm_tactic) : tactic =
  ml_rt2_asms ls (fun cth -> ttac (MP th cth));;

(* ========================================================================= *)
(* CHAINS OF LEVELS: THE SETS OF PRIMES, THE DOWNWARD INDUCTION, A FROBENIUS *)
(* ELEMENT AT A PLACE.                                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The primes f j with i <= j < n of a level i of a chain of n levels: none  *)
(* at the level n; the prime f i more than at the level SUC i; all of them   *)
(* at the level 0.                                                           *)
(* ------------------------------------------------------------------------- *)

let ML_RT2_INDEX_SET_EMPTY = prove
 (`!(f:num->A) n. {f j | j | n <= j /\ j < n} = {}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY;
              ARITH_RULE `n <= j /\ j < n <=> F`]);;

let ML_RT2_INDEX_SET_ZERO = prove
 (`!(f:num->A) n. {f j | j | 0 <= j /\ j < n} = {f j | j | j < n}`,
  REWRITE_TAC[LE_0]);;

let ML_RT2_INDEX_SET_INSERT = prove
 (`!(f:num->A) i n.
        i < n
        ==> {f j | j | i <= j /\ j < n} =
            f i INSERT {f j | j | SUC i <= j /\ j < n}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN
  X_GEN_TAC `y:A` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC `j:num = i` THENL
     [DISJ1_TAC THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC];
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
     (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THENL
     [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[LE_REFL];
      EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Induction down a chain: from the level n and from every level SUC j to    *)
(* the level j below it.                                                     *)
(* ------------------------------------------------------------------------- *)

let ML_RT2_DOWNWARD_INDUCTION = prove
 (`!P n. P n /\ (!j. j < n /\ P (SUC j) ==> P j)
         ==> !j. j <= n ==> P j`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "base") (LABEL_TAC "down")) THEN
  SUBGOAL_THEN `!d j. j + d = n ==> (P:num->bool) j` (LABEL_TAC "all") THENL
   [INDUCT_TAC THEN X_GEN_TAC `j:num` THEN REWRITE_TAC[ADD_CLAUSES] THENL
     [DISCH_THEN SUBST1_TAC THEN USE_THEN "base" ACCEPT_TAC;
      DISCH_TAC THEN USE_THEN "down" MATCH_MP_TAC THEN CONJ_TAC THENL
       [ASM_ARITH_TAC;
        FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_ARITH_TAC)]];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "all" MATCH_MP_TAC THEN EXISTS_TAC `n - j:num` THEN
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A Frobenius element at a place (v,m) over a prime q, given on the ring of *)
(* integers (IS_FROBENIUS_AT_EXISTS, IS_FROBENIUS_AT_RING_OF_INTEGERS of     *)
(* FLT/galrep.ml).                                                           *)
(* ------------------------------------------------------------------------- *)

let ML_RT2_FROBENIUS_ELEMENT = prove
 (`!(qb:A ring) q v m.
        qbar_setting qb /\ prime q /\ valuation_lies_over qb (v,m) q
        ==> ?f. f IN group_carrier
                      (decomposition_group (subfield_generated qb {},qb) I
                         (m INTER ring_carrier (ring_of_integers qb))) /\
                (!x. x IN ring_carrier (ring_of_integers qb)
                     ==> ring_sub qb (f x) (ring_pow qb x q) IN m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `v:A->bool`; `m:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:A->A` THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `q:num`;
                 `f:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ========================================================================= *)
(* A BASIS OVER AN ISOMORPHIC RING.                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A basis of an r-module is a basis of the same group as a module over an   *)
(* isomorphic ring r' whose action e' (f a) = e a goes through the           *)
(* isomorphism f. The submodules are the same, and a relation over r' is the *)
(* image of a relation over r.                                               *)
(* ------------------------------------------------------------------------- *)

let MODULE_BASIS_RING_ISOMORPHISM_ACTION = prove
 (`!(r:A ring) (r':C ring) (G:B group) (e:A->B->B) (e':C->B->B) (f:A->C) b.
        ring_isomorphism (r,r') f /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier G
               ==> e' (f a) x = e a x) /\
        module_basis r (G,e) b
        ==> module_basis r' (G,e') b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_basis; ring_isomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `f':C->A` MP_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "act")
      (CONJUNCTS_THEN2 (LABEL_TAC "ind") (LABEL_TAC "span")))) THEN
  REWRITE_TAC[ring_isomorphisms] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fh") (CONJUNCTS_THEN2
    (LABEL_TAC "gh") (CONJUNCTS_THEN2 (LABEL_TAC "gf") (LABEL_TAC "fg")))) THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier r ==> (f:A->C) a IN ring_carrier r') /\
    (!y. y IN ring_carrier r' ==> (f':C->A) y IN ring_carrier r)`
  (CONJUNCTS_THEN2 (LABEL_TAC "fin") (LABEL_TAC "gin")) THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "ind" (MP_TAC o GEN_REWRITE_RULE I [module_independent]) THEN
    REWRITE_TAC[module_independent] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ind2")) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`t:B->bool`; `c:B->C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!y:B. y IN t
            ==> y IN group_carrier G /\ (c:B->C) y IN ring_carrier r' /\
                (f':C->A) (c y) IN ring_carrier r /\ (f:A->C) (f' (c y)) = c y`
    (LABEL_TAC "ty") THENL
     [GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `(c:B->C) y IN ring_carrier r'` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    USE_THEN "ind2" (MP_TAC o SPECL
     [`t:B->bool`; `\x:B. (f':C->A) ((c:B->C) x)`]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        can (find_term (fun c -> is_const c &&
               fst(dest_const c) = "group_sum")) (concl th))) THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      USE_THEN "ty" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(y:B) IN t`)) THEN
      USE_THEN "act" (fun th -> MP_TAC(MATCH_MP th (CONJ
        (ASSUME `(f':C->A) ((c:B->C) y) IN ring_carrier r`)
        (ASSUME `(y:B) IN group_carrier G`)))) THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `(c:B->C) y`)) THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    DISCH_THEN(fun th -> X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MP_TAC(SPEC `x:B` th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "ty" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(x:B) IN t`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `(c:B->C) x`)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "span" (SUBST1_TAC o SYM) THEN REWRITE_TAC[module_span] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `t:B->bool` THEN
  MATCH_MP_TAC(TAUT `(a <=> b) ==> (a /\ c <=> b /\ c)`) THEN
  REWRITE_TAC[submodule] THEN
  ASM_CASES_TAC `(t:B->bool) subgroup_of G` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
    USE_THEN "act" (MP_TAC o SPECL [`a:A`; `x:B`]) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:C`; `x:B`] THEN STRIP_TAC THEN
    USE_THEN "fg" (fun th -> ASSUME_TAC(MATCH_MP th
      (ASSUME `(a:C) IN ring_carrier r'`))) THEN
    USE_THEN "gin" (fun th -> ASSUME_TAC(MATCH_MP th
      (ASSUME `(a:C) IN ring_carrier r'`))) THEN
    USE_THEN "act" (MP_TAC o SPECL [`(f':C->A) a`; `x:B`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM SET_TAC[]]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `a:C`)) THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* THE JUNCTION OF TWO CHAINS: A HECKE DATUM AND THE STATE OF A LEVEL ALONG  *)
(* AN ISOMORPHISM OF THE HECKE RING.                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The type of a lift depends on the values of the representation on the     *)
(* Galois group only (ML_LIFT_TYPE_EQUIV of FLT/ml_rt_types.ml with the      *)
(* unit matrix).                                                             *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_TYPE_EQ = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl cp
    (a:B ring) pa rho rho'.
        qbar_setting qb /\ prime p /\ residue_map (a,k) pa /\
        ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (a,pa) rho /\
        (!s. s IN group_carrier
                   (galois_group (subfield_generated qb {},qb) I)
             ==> rho' s = rho s)
        ==> ml_lift_type qb (k,r) p (Smin,ins,lin,zl,cp) (a,pa) rho'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts ["qs"; "pp"; "resa"; "ty"; "eq"]) THEN
  USE_THEN "ty" (LABEL_TAC "hr" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic] o CONJUNCT1 o
    GEN_REWRITE_RULE I [ml_lift_type]) THEN
  USE_THEN "ty" (LABEL_TAC "lf" o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [ml_lift_type]) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group (subfield_generated (qb:A ring) {},qb) I,
      general_linear_group (a:B ring)) (rho':(A->A)->B^2^2)`
  (LABEL_TAC "hr'") THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `rho:(A->A)->B^2^2` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `p:num`; `Smin:num->bool`;
    `ins:num->bool`; `lin:num->bool`; `zl:num->K`; `cp:num`; `a:B ring`;
    `pa:B->K`; `rho:(A->A)->B^2^2`; `rho':(A->A)->B^2^2`]
   ML_LIFT_TYPE_EQUIV) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MP_TAC(ISPECL
     [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
      `a:B ring`; `rho:(A->A)->B^2^2`] GALOIS_REP_EQUIV_REFL) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[galois_rep_equiv] THEN
    DISCH_THEN(X_CHOOSE_THEN `cm:B^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cj"))) THEN
    EXISTS_TAC `cm:B^2^2` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    USE_THEN "eq" (fun th -> SUBST1_TAC(MATCH_MP th (ASSUME
     `(s:A->A) IN group_carrier
        (galois_group (subfield_generated (qb:A ring) {},qb) I)`))) THEN
    USE_THEN "cj" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    USE_THEN "eq" (fun th -> SUBST1_TAC(MATCH_MP th (ASSUME
     `(s:A->A) IN group_carrier
        (galois_group (subfield_generated (qb:A ring) {},qb) I)`))) THEN
    USE_THEN "lf" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A HECKE DATUM ALONG AN ISOMORPHISM. Let sJ be an isomorphism of the Hecke *)
(* ring Th onto a ring Th2 that carries the structure map, the residue map,  *)
(* the representation (on the Galois group) and the action on the module.    *)
(* Then Th2 with these is a Hecke datum of the same type, with the same set  *)
(* Fr. The type by ML_LIFT_TYPE_BASE_CHANGE and ML_LIFT_TYPE_EQ; the         *)
(* generation by SUBRING_GENERATED_BY_HOMOMORPHIC_IMAGE.                     *)
(* ------------------------------------------------------------------------- *)

let ML_HECKE_DATUM_RING_ISOMORPHISM = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl cp
    (l:L ring) pl (Th:T ring) hT pT rhoT Fr (Mo:X group) eT
    (Th2:Z ring) hT2 pT2 rhoT2 (Mo2:X group) eT2 (sJ:T->Z).
        qbar_setting qb /\ prime p /\ FINITE(ring_carrier k) /\
        ml_hecke_datum qb (k,r) p (Smin,ins,lin,zl,cp) (l,pl) (Th,hT,pT) rhoT
          Fr (Mo,eT) /\
        (ring_isomorphism (Th,Th2) sJ /\
         (!c. c IN ring_carrier l ==> hT2 c = sJ (hT c)) /\
         (!a. a IN ring_carrier Th ==> pT2 (sJ a) = pT a) /\
         (!f. f IN group_carrier
                    (galois_group (subfield_generated qb {},qb) I)
              ==> rhoT2 f = ring_matrix_map sJ (rhoT f)) /\
         Mo2 = Mo /\
         (!a x. a IN ring_carrier Th /\ x IN group_carrier Mo
                ==> eT2 (sJ a) x = eT a x))
        ==> ml_hecke_datum qb (k,r) p (Smin,ins,lin,zl,cp) (l,pl)
              (Th2,hT2,pT2) rhoT2 Fr (Mo2,eT2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts ["qs"; "pp"; "fink"; "hd"; "junc"]) THEN
  USE_THEN "junc" (mlxb_label_conjuncts
   ["iso"; "jh"; "jp"; "jr"; "jm"; "je"]) THEN
  USE_THEN "jm" SUBST1_TAC THEN
  USE_THEN "hd" (mlxb_label_conjuncts
   ["resT"; "hT"; "vT"; "finT"; "tT"; "frs"; "genT"; "modH"; "nz"; "basM"] o
    GEN_REWRITE_RULE I [ml_hecke_datum]) THEN
  USE_THEN "iso" (LABEL_TAC "epi" o
    MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM) THEN
  USE_THEN "iso" (X_CHOOSE_THEN `sI:Z->T`
    (mlxb_label_conjuncts ["hs"; "hi"; "is"; "si"] o
     GEN_REWRITE_RULE I [ring_isomorphisms]) o
    GEN_REWRITE_RULE I [ring_isomorphism]) THEN
  SUBGOAL_THEN `residue_map (Th2:Z ring,k:K ring) pT2`
  (LABEL_TAC "res2") THENL
   [MP_TAC(ISPECL
     [`Th:T ring`; `Th2:Z ring`; `k:K ring`; `pT:T->K`; `pT2:Z->K`;
      `sJ:T->Z`] RESIDUE_MAP_EPIMORPHIC_IMAGE) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l:L ring,Th2:Z ring) hT2`
  (LABEL_TAC "hT2") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(sJ:T->Z) o (hT:L->T)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `Th:T ring` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[o_THM] THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier l ==> (hT:L->T) c IN ring_carrier Th) /\
    (!y. y IN ring_carrier Th2 ==> (sI:Z->T) y IN ring_carrier Th)`
  (CONJUNCTS_THEN2 (LABEL_TAC "hTc") (LABEL_TAC "sIc")) THENL
   [CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `l:L ring`; EXISTS_TAC `Th2:Z ring`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "tT" (LABEL_TAC "hrT" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic] o CONJUNCT1 o
    GEN_REWRITE_RULE I [ml_lift_type]) THEN
  SUBGOAL_THEN
   `!s. s IN Fr
        ==> s IN group_carrier
                  (galois_group (subfield_generated (qb:A ring) {},qb) I) /\
            ((rhoT:(A->A)->T^2^2) s)$1$1 IN ring_carrier Th /\
            (rhoT s)$2$2 IN ring_carrier Th`
  (LABEL_TAC "ent") THENL
   [X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(s:A->A) IN group_carrier
        (galois_group (subfield_generated (qb:A ring) {},qb) I)`
    ASSUME_TAC THENL
     [USE_THEN "frs" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`galois_group (subfield_generated (qb:A ring) {},qb) I`; `Th:T ring`;
      `rhoT:(A->A)->T^2^2`; `s:A->A`]
     GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[ring_matrix] THEN
    DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th THEN
      REWRITE_TAC[DIMINDEX_2] THEN ARITH_TAC);
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [ml_hecke_datum] THEN
  ml_rt2_conjs
   [USE_THEN "res2" ACCEPT_TAC;
    USE_THEN "hT2" ACCEPT_TAC;
    (* the residue map on the image of l *)
    X_GEN_TAC `c:L` THEN DISCH_TAC THEN
    USE_THEN "jh" (fun th -> SUBST1_TAC(MATCH_MP th
      (ASSUME `(c:L) IN ring_carrier l`))) THEN
    USE_THEN "jp" (fun th -> MP_TAC(SPEC `(hT:L->T) c` th)) THEN
    ANTS_TAC THENL
     [USE_THEN "hTc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "vT" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* a basis of Th2 over l: the image of a basis of Th *)
    USE_THEN "finT" (X_CHOOSE_THEN `bT:T->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    EXISTS_TAC `IMAGE (sJ:T->Z) bT` THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL
     [`l:L ring`; `ring_additive_group (Th:T ring)`;
      `\(c:L) (t:T). ring_mul Th (hT c) t`;
      `ring_additive_group (Th2:Z ring)`;
      `\(c:L) (t:Z). ring_mul Th2 (hT2 c) t`; `sJ:T->Z`; `bT:T->bool`]
     MODULE_BASIS_ISOMORPHIC_IMAGE) THEN
    ml_rt2_conjs
     [MP_TAC(ISPECL [`l:L ring`; `Th:T ring`; `hT:L->T`]
        MODULE_ALGEBRA_MODULE) THEN
      ASM_REWRITE_TAC[algebra_module];
      MP_TAC(ISPECL [`l:L ring`; `Th2:Z ring`; `hT2:L->Z`]
        MODULE_ALGEBRA_MODULE) THEN
      ASM_REWRITE_TAC[algebra_module];
      REWRITE_TAC[module_isomorphism; module_homomorphism; GROUP_ISOMORPHISM;
                  GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP] THEN
      USE_THEN "hs" (STRIP_ASSUME_TAC o
        GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      USE_THEN "epi" (ASSUME_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [ring_epimorphism]) THEN
      ASM_REWRITE_TAC[SUBSET_REFL] THEN CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`c:L`; `x:T`] THEN STRIP_TAC THEN
        USE_THEN "jh" (fun th -> SUBST1_TAC(MATCH_MP th
          (ASSUME `(c:L) IN ring_carrier l`))) THEN
        USE_THEN "hs" (MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
        CONJ_TAC THENL
         [USE_THEN "hTc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        MAP_EVERY X_GEN_TAC [`x:T`; `y:T`] THEN STRIP_TAC THEN
        USE_THEN "is" (fun th ->
          SUBST1_TAC(SYM(MATCH_MP th
            (ASSUME `(x:T) IN ring_carrier Th`))) THEN
          SUBST1_TAC(SYM(MATCH_MP th
            (ASSUME `(y:T) IN ring_carrier Th`)))) THEN
        AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC];
    (* the type: along sJ, then on the Galois group *)
    MP_TAC(ISPECL
     [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `p:num`; `Smin:num->bool`;
      `ins:num->bool`; `lin:num->bool`; `zl:num->K`; `cp:num`; `Th2:Z ring`;
      `pT2:Z->K`; `\s. ring_matrix_map (sJ:T->Z) ((rhoT:(A->A)->T^2^2) s)`;
      `rhoT2:(A->A)->Z^2^2`] ML_LIFT_TYPE_EQ) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MP_TAC(ISPECL
       [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `p:num`;
        `Smin:num->bool`; `ins:num->bool`; `lin:num->bool`; `zl:num->K`;
        `cp:num`; `Th:T ring`; `pT:T->K`; `Th2:Z ring`; `pT2:Z->K`;
        `sJ:T->Z`; `rhoT:(A->A)->T^2^2`] ML_LIFT_TYPE_BASE_CHANGE) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      BETA_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    USE_THEN "frs" ACCEPT_TAC;
    (* Th2 is generated by the image of l and the traces at Fr *)
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
    USE_THEN "epi" (fun th -> GEN_REWRITE_TAC LAND_CONV
      [SYM(CONJUNCT2(GEN_REWRITE_RULE I [ring_epimorphism] th))]) THEN
    USE_THEN "genT" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    MP_TAC(ISPECL
     [`Th:T ring`; `Th2:Z ring`; `sJ:T->Z`;
      `IMAGE (hT:L->T) (ring_carrier l) UNION
       {ring_add Th (((rhoT:(A->A)->T^2^2) gg)$1$1) ((rhoT gg)$2$2) |
        gg IN Fr}`]
     SUBRING_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:T` THEN
      DISCH_THEN(DISJ_CASES_THEN2
       (X_CHOOSE_THEN `c:L` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
       (X_CHOOSE_THEN `s:A->A`
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THENL
       [USE_THEN "hTc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC RING_ADD THEN
        USE_THEN "ent" (fun th -> REWRITE_TAC[MATCH_MP th
          (ASSUME `(s:A->A) IN Fr`)])];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC SUBRING_GENERATED_MONO THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:T` THEN
    DISCH_THEN(DISJ_CASES_THEN2
     (X_CHOOSE_THEN `c:L` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
     (X_CHOOSE_THEN `s:A->A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THENL
     [DISJ1_TAC THEN EXISTS_TAC `c:L` THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      CONV_TAC SYM_CONV THEN USE_THEN "jh" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN EXISTS_TAC `s:A->A` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "ent" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `(s:A->A) IN Fr`))) THEN
      USE_THEN "jr" (fun th -> SUBST1_TAC(MATCH_MP th (ASSUME
       `(s:A->A) IN group_carrier
          (galois_group (subfield_generated (qb:A ring) {},qb) I)`))) THEN
      SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
      USE_THEN "hs" (MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    (* the module over Th2: through the inverse of sJ *)
    MP_TAC(ISPECL [`Th2:Z ring`; `Mo:X group`; `eT2:Z->X->X`;
                   `\a:Z. (eT:T->X->X) ((sI:Z->T) a)`] MODULE_EQ) THEN
    ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`a:Z`; `x:X`] THEN STRIP_TAC THEN BETA_TAC THEN
      USE_THEN "si" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV)
         [SYM(MATCH_MP th (ASSUME `(a:Z) IN ring_carrier Th2`))]) THEN
      USE_THEN "je" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "sIc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`Th2:Z ring`; `Th:T ring`; `sI:Z->T`; `Mo:X group`;
                   `eT:T->X->X`] MODULE_RESTRICT_SCALARS) THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "nz" ACCEPT_TAC;
    (* a basis of the module over l: the same set *)
    USE_THEN "basM" (X_CHOOSE_THEN `bM:X->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    EXISTS_TAC `bM:X->bool` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:L ring`; `l:L ring`; `Mo:X group`;
      `\(c:L) (x:X). (eT:T->X->X) (hT c) x`;
      `\(c:L) (x:X). (eT2:Z->X->X) (hT2 c) x`; `\c:L. c`; `bM:X->bool`]
     MODULE_BASIS_RING_ISOMORPHISM_ACTION) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ml_rt2_conjs
     [MATCH_ACCEPT_TAC RING_ISOMORPHISM_ID;
      MAP_EVERY X_GEN_TAC [`c:L`; `x:X`] THEN STRIP_TAC THEN BETA_TAC THEN
      USE_THEN "jh" (fun th -> SUBST1_TAC(MATCH_MP th
        (ASSUME `(c:L) IN ring_carrier l`))) THEN
      USE_THEN "je" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "hTc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* THE STATE OF A LEVEL ALONG AN ISOMORPHISM. In the setting of              *)
(* ML_HECKE_DATUM_RING_ISOMORPHISM: if the module is free over Th, Th is a   *)
(* complete intersection over l, and every lift of a type on the type B has  *)
(* the traces of a point of Th, then the same holds for Th2: the same basis  *)
(* (MODULE_BASIS_RING_ISOMORPHISM_ACTION), the presentation followed by sJ,  *)
(* and the point preceded by the inverse of sJ.                              *)
(* ------------------------------------------------------------------------- *)

let ML_RT_STATE_RING_ISOMORPHISM = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin ins lin zl cp
    (l:L ring) pl (Th:T ring) hT pT rhoT Fr (Mo:X group) eT
    (Th2:Z ring) hT2 pT2 rhoT2 (Mo2:X group) eT2 (sJ:T->Z).
        ml_hecke_datum qb (k,r) p (Smin,ins,lin,zl,cp) (l,pl) (Th,hT,pT) rhoT
          Fr (Mo,eT) /\
        (ring_isomorphism (Th,Th2) sJ /\
         (!c. c IN ring_carrier l ==> hT2 c = sJ (hT c)) /\
         (!a. a IN ring_carrier Th ==> pT2 (sJ a) = pT a) /\
         (!f. f IN group_carrier
                    (galois_group (subfield_generated qb {},qb) I)
              ==> rhoT2 f = ring_matrix_map sJ (rhoT f)) /\
         Mo2 = Mo /\
         (!a x. a IN ring_carrier Th /\ x IN group_carrier Mo
                ==> eT2 (sJ a) x = eT a x)) /\
        ((?b. FINITE b /\ module_basis Th (Mo,eT) b) /\
         ml_ci_over l (Th,hT) /\
         ml_rt_universal qb (k,r) p (Smin,ins,lin,zl,cp) (l,pl) (Th,hT) rhoT
           (:B))
        ==> (?b. FINITE b /\ module_basis Th2 (Mo2,eT2) b) /\
            ml_ci_over l (Th2,hT2) /\
            ml_rt_universal qb (k,r) p (Smin,ins,lin,zl,cp) (l,pl) (Th2,hT2)
              rhoT2 (:B)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts ["hd"; "junc"; "st"]) THEN
  USE_THEN "junc" (mlxb_label_conjuncts
   ["iso"; "jh"; "jp"; "jr"; "jm"; "je"]) THEN
  USE_THEN "jm" SUBST1_TAC THEN
  USE_THEN "st" (mlxb_label_conjuncts ["bas"; "ci"; "univ"]) THEN
  USE_THEN "hd" (mlxb_label_conjuncts
   ["resT"; "hT"; "vT"; "finT"; "tT"; "frs"; "genT"; "modH"; "nz"; "basM"] o
    GEN_REWRITE_RULE I [ml_hecke_datum]) THEN
  USE_THEN "tT" (LABEL_TAC "hrT" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic] o CONJUNCT1 o
    GEN_REWRITE_RULE I [ml_lift_type]) THEN
  USE_THEN "iso" (X_CHOOSE_THEN `sI:Z->T`
    (mlxb_label_conjuncts ["hs"; "hi"; "is"; "si"] o
     GEN_REWRITE_RULE I [ring_isomorphisms]) o
    GEN_REWRITE_RULE I [ring_isomorphism]) THEN
  ml_rt2_conjs
   [(* the basis *)
    USE_THEN "bas" (X_CHOOSE_THEN `bM:X->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    EXISTS_TAC `bM:X->bool` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`Th:T ring`; `Th2:Z ring`; `Mo:X group`; `eT:T->X->X`; `eT2:Z->X->X`;
      `sJ:T->Z`; `bM:X->bool`] MODULE_BASIS_RING_ISOMORPHISM_ACTION) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* the presentation, followed by sJ *)
    USE_THEN "ci" MP_TAC THEN
    REWRITE_TAC[ml_ci_over; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`nv:num`; `fv:num->(num->num)->L`;
      `gq:(((num->num)->L)->bool)->T`] THEN
    DISCH_THEN(mlxb_label_conjuncts ["fin"; "giso"; "gc"]) THEN
    MAP_EVERY EXISTS_TAC
     [`nv:num`; `fv:num->(num->num)->L`;
      `(sJ:T->Z) o (gq:(((num->num)->L)->bool)->T)`] THEN
    ml_rt2_conjs
     [USE_THEN "fin" ACCEPT_TAC;
      MATCH_MP_TAC RING_ISOMORPHISM_COMPOSE THEN EXISTS_TAC `Th:T ring` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `c:L` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      USE_THEN "gc" (fun th -> SUBST1_TAC(MATCH_MP th
        (ASSUME `(c:L) IN ring_carrier l`))) THEN
      CONV_TAC SYM_CONV THEN USE_THEN "jh" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    (* the point of Th2: the point of Th after the inverse of sJ *)
    USE_THEN "univ" MP_TAC THEN REWRITE_TAC[ml_rt_universal] THEN
    DISCH_THEN(LABEL_TAC "u") THEN
    MAP_EVERY X_GEN_TAC
     [`a:B ring`; `ha:L->B`; `pa:B->K`; `rho:(A->A)->B^2^2`] THEN
    DISCH_THEN(fun th -> USE_THEN "u" (MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:T->B`
     (mlxb_label_conjuncts ["hx"; "xc"; "xt"])) THEN
    EXISTS_TAC `(x:T->B) o (sI:Z->T)` THEN
    ml_rt2_conjs
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `Th:T ring` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `c:L` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      USE_THEN "jh" (fun th -> SUBST1_TAC(MATCH_MP th
        (ASSUME `(c:L) IN ring_carrier l`))) THEN
      USE_THEN "is" (fun th -> MP_TAC(SPEC `(hT:L->T) c` th)) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `l:L ring` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "xc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
      USE_THEN "xt" (fun th -> SUBST1_TAC(SYM(MATCH_MP th (ASSUME
       `(s:A->A) IN group_carrier
          (galois_group (subfield_generated (qb:A ring) {},qb) I)`)))) THEN
      USE_THEN "jr" (fun th -> SUBST1_TAC(MATCH_MP th (ASSUME
       `(s:A->A) IN group_carrier
          (galois_group (subfield_generated (qb:A ring) {},qb) I)`))) THEN
      AP_TERM_TAC THEN
      MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
      EXISTS_TAC `Th:T ring` THEN CONJ_TAC THENL
       [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
        EXISTS_TAC
         `galois_group (subfield_generated (qb:A ring) {},qb) I` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `y:T` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
        AP_TERM_TAC THEN USE_THEN "is" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC]]]);;

(* ========================================================================= *)
(* THE RUNGS WITH THEIR FROBENIUS ELEMENT. In a chain the link of two levels *)
(* is given for every Frobenius element at the place of the prime of the     *)
(* rung; one exists (ML_RT2_FROBENIUS_ELEMENT), and the rung theorem is      *)
(* applied to it.                                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The insert rung (ML_RT_RUNG_INSERT of FLT/ml_rt_rung_insert.ml) for       *)
(* the types without lines: from the level 1 of the type (Smin,ins,{},zl,cp) *)
(* to the level 0 of the type (Smin,q INSERT ins,{},zl,cp).                  *)
(* ------------------------------------------------------------------------- *)

let ML_RT2_INSERT_STEP = prove
 (`!(B0:X->X->L) (B1:Y->Y->L) (Fr0:(A->A)->bool) (Fr1:(A->A)->bool)
    (Mo0:X group) (Mo1:Y group) (Mr:A->bool) (Smin:num->bool) (Th0:T ring)
    (Th1:C ring) (Vr:A->bool) (cp:num) (dl:C) (eT0:T->X->X) (eT1:C->Y->Y)
    (hT0:L->T) (hT1:L->C) (im:Y->X) (ins:num->bool) (jm:X->Y) (k:K ring)
    (l:L ring) (p:num) (pT0:T->K) (pT1:C->K) (piT0:T->L) (piT1:C->L)
    (pl:L->K) (q:num) (qb:A ring) (r:(A->A)->K^2^2) (rhoT0:(A->A)->T^2^2)
    (rhoT1:(A->A)->C^2^2) (zl:num->K).
        (qbar_setting qb /\ prime p /\ ~(p = 2) /\
         field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
         residual_galois_rep (subfield_generated qb {},qb) I k r /\
         galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k
           r /\
         galois_rep_odd (subfield_generated qb {},qb) I k r) /\
        (residue_map (l,k) pl /\ noetherian_ring l /\
         adically_complete l (ring_kernel (l,k) pl) /\ PID l /\ ~field l) /\
        (prime q /\ ~(q = p) /\ ~(q IN Smin) /\ ~(q IN ins)) /\
        valuation_lies_over qb (Vr,Mr) q /\
        (ml_hecke_datum qb (k,r) p (Smin,ins,{},zl,cp) (l,pl) (Th1,hT1,pT1)
           rhoT1 Fr1 (Mo1,eT1) /\
         ml_hecke_pairing k (l,pl) (Th1,hT1,pT1) (Mo1,eT1) B1 piT1) /\
        (ml_hecke_datum qb (k,r) p (Smin,q INSERT ins,{},zl,cp) (l,pl)
           (Th0,hT0,pT0) rhoT0 Fr0 (Mo0,eT0) /\
         ml_hecke_point k (l,pl) (Th0,hT0,pT0) (Mo0,eT0) B0 piT0) /\
        (!f. f IN group_carrier
                   (decomposition_group (subfield_generated qb {},qb) I
                      (Mr INTER ring_carrier (ring_of_integers qb))) /\
             (!x. x IN ring_carrier (ring_of_integers qb)
                  ==> ring_sub qb (f x) (ring_pow qb x q) IN Mr)
             ==> ml_rung_link l (Th1,hT1,piT1) (Mo1,eT1) B1
                   (Th0,hT0,piT0) (Mo0,eT0) B0 im jm dl
                   (ring_mul l (ring_sub l (ring_of_num l q) (ring_1 l))
                      (ring_sub l
                         (ring_pow l
                            (ring_matrix_trace l
                               (ring_matrix_map piT1 (rhoT1 f))) 2)
                         (ring_pow l
                            (ring_add l (ring_of_num l q) (ring_1 l)) 2)))) /\
        (!gg. gg IN group_carrier
                     (galois_group (subfield_generated qb {},qb) I)
              ==> ring_matrix_trace l (ring_matrix_map piT0 (rhoT0 gg)) =
                  ring_matrix_trace l (ring_matrix_map piT1 (rhoT1 gg))) /\
        ((?b. FINITE b /\ module_basis Th1 (Mo1,eT1) b) /\
         ml_ci_over l (Th1,hT1) /\
         ml_rt_universal qb (k,r) p (Smin,ins,{},zl,cp) (l,pl) (Th1,hT1)
           rhoT1 (:(L->bool)#(L->bool))) /\
        (cp = 0 \/ cp = 1 \/ cp = 2)
        ==> (?b. FINITE b /\ module_basis Th0 (Mo0,eT0) b) /\
            ml_ci_over l (Th0,hT0) /\
            ml_rt_universal qb (k,r) p (Smin,q INSERT ins,{},zl,cp) (l,pl)
              (Th0,hT0) rhoT0 (:B)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["frame"; "coeff"; "pq"; "place"; "lower"; "upper"; "link"; "traces";
    "st1"; "cpc"]) THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `Vr:A->bool`; `Mr:A->bool`]
    ML_RT2_FROBENIUS_ELEMENT) THEN
  ANTS_TAC THENL
   [ml_rt2_conjs
     [USE_THEN "frame" (ACCEPT_TAC o CONJUNCT1);
      USE_THEN "pq" (ACCEPT_TAC o CONJUNCT1);
      USE_THEN "place" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` (LABEL_TAC "frob")) THEN
  MP_TAC(ISPECL
   [`B0:X->X->L`; `B1:Y->Y->L`; `Fr0:(A->A)->bool`; `Fr1:(A->A)->bool`;
    `Mo0:X group`; `Mo1:Y group`; `Mr:A->bool`; `Smin:num->bool`;
    `Th0:T ring`; `Th1:C ring`; `Vr:A->bool`; `cp:num`; `dl:C`;
    `eT0:T->X->X`; `eT1:C->Y->Y`; `f:A->A`; `hT0:L->T`; `hT1:L->C`;
    `im:Y->X`; `ins:num->bool`; `jm:X->Y`; `k:K ring`; `l:L ring`;
    `{}:num->bool`; `p:num`; `pT0:T->K`; `pT1:C->K`; `piT0:T->L`;
    `piT1:C->L`; `pl:L->K`; `q:num`; `qb:A ring`; `r:(A->A)->K^2^2`;
    `rhoT0:(A->A)->T^2^2`; `rhoT1:(A->A)->C^2^2`; `zl:num->K`]
   ML_RT_RUNG_INSERT) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ml_rt2_conjs
   [USE_THEN "frame" ACCEPT_TAC;
    USE_THEN "coeff" ACCEPT_TAC;
    REWRITE_TAC[NOT_IN_EMPTY];
    USE_THEN "pq" (fun th -> REWRITE_TAC[th; NOT_IN_EMPTY]);
    CONJ_TAC THENL
     [USE_THEN "place" ACCEPT_TAC; USE_THEN "frob" ACCEPT_TAC];
    USE_THEN "lower" ACCEPT_TAC;
    USE_THEN "upper" ACCEPT_TAC;
    USE_THEN "link" (fun lk -> USE_THEN "frob" (fun fr ->
      ACCEPT_TAC(MP (SPEC `f:A->A` lk) fr)));
    USE_THEN "traces" ACCEPT_TAC;
    USE_THEN "st1" ACCEPT_TAC;
    USE_THEN "cpc" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The line rung (ML_RT_RUNG_LINE of FLT/ml_rt_rung_line.ml): from the       *)
(* level 1 of the type (Smin,ins,lin,zl,cp) to the level 0 of the type       *)
(* (Smin,ins,t INSERT lin,zl,cp); the equation of the scalar al is given for *)
(* every Frobenius element at the place.                                     *)
(* ------------------------------------------------------------------------- *)

let ML_RT2_LINE_STEP = prove
 (`!(B0:X->X->L) (B1:Y->Y->L) (Fr0:(A->A)->bool) (Fr1:(A->A)->bool)
    (Mo0:X group) (Mo1:Y group) (Mr:A->bool) (Smin:num->bool) (Th0:T ring)
    (Th1:C ring) (Vr:A->bool) (al:L) (cp:num) (dl:C) (eT0:T->X->X)
    (eT1:C->Y->Y) (hT0:L->T) (hT1:L->C) (im:Y->X) (ins:num->bool) (jm:X->Y)
    (k:K ring) (l:L ring) (lin:num->bool) (p:num) (pT0:T->K) (pT1:C->K)
    (piT0:T->L) (piT1:C->L) (pl:L->K) (qb:A ring) (r:(A->A)->K^2^2)
    (rhoT0:(A->A)->T^2^2) (rhoT1:(A->A)->C^2^2) (t:num) (zl:num->K).
        (qbar_setting qb /\ prime p /\ ~(p = 2) /\
         field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
         residual_galois_rep (subfield_generated qb {},qb) I k r /\
         galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k
           r /\
         galois_rep_odd (subfield_generated qb {},qb) I k r) /\
        (residue_map (l,k) pl /\ noetherian_ring l /\
         adically_complete l (ring_kernel (l,k) pl) /\ PID l /\ ~field l) /\
        (!t'. t' IN t INSERT lin
              ==> prime t' /\
                  !v m f. valuation_lies_over qb (v,m) t' /\
                          is_frobenius_at (subfield_generated qb {},qb) I
                            (v,m) t' f
                          ==> ~(ring_matrix_det k (r f) =
                                ring_mul k (zl t') (zl t'))) /\
        (~(t = p) /\ ~(t IN Smin) /\ ~(t IN ins) /\ ~(t IN lin)) /\
        valuation_lies_over qb (Vr,Mr) t /\
        (ml_hecke_datum qb (k,r) p (Smin,ins,lin,zl,cp) (l,pl) (Th1,hT1,pT1)
           rhoT1 Fr1 (Mo1,eT1) /\
         ml_hecke_pairing k (l,pl) (Th1,hT1,pT1) (Mo1,eT1) B1 piT1) /\
        (ml_hecke_datum qb (k,r) p (Smin,ins,t INSERT lin,zl,cp) (l,pl)
           (Th0,hT0,pT0) rhoT0 Fr0 (Mo0,eT0) /\
         ml_hecke_point k (l,pl) (Th0,hT0,pT0) (Mo0,eT0) B0 piT0) /\
        (al IN ring_carrier l /\ pl al = zl t) /\
        (!f. f IN group_carrier
                   (decomposition_group (subfield_generated qb {},qb) I
                      (Mr INTER ring_carrier (ring_of_integers qb))) /\
             (!x. x IN ring_carrier (ring_of_integers qb)
                  ==> ring_sub qb (f x) (ring_pow qb x t) IN Mr)
             ==> ring_add l
                   (ring_sub l (ring_pow l al 2)
                      (ring_mul l
                         (ring_matrix_trace l
                            (ring_matrix_map piT1 (rhoT1 f))) al))
                   (ring_of_num l t) = ring_0 l) /\
        ml_rung_link l (Th1,hT1,piT1) (Mo1,eT1) B1 (Th0,hT0,piT0) (Mo0,eT0)
          B0 im jm dl (ring_sub l (ring_pow l al 2) (ring_1 l)) /\
        (!gg. gg IN group_carrier
                     (galois_group (subfield_generated qb {},qb) I)
              ==> ring_matrix_trace l (ring_matrix_map piT0 (rhoT0 gg)) =
                  ring_matrix_trace l (ring_matrix_map piT1 (rhoT1 gg))) /\
        ((?b. FINITE b /\ module_basis Th1 (Mo1,eT1) b) /\
         ml_ci_over l (Th1,hT1) /\
         ml_rt_universal qb (k,r) p (Smin,ins,lin,zl,cp) (l,pl) (Th1,hT1)
           rhoT1 (:(L->bool)#(L->bool))) /\
        (cp = 0 \/ cp = 1 \/ cp = 2)
        ==> (?b. FINITE b /\ module_basis Th0 (Mo0,eT0) b) /\
            ml_ci_over l (Th0,hT0) /\
            ml_rt_universal qb (k,r) p (Smin,ins,t INSERT lin,zl,cp) (l,pl)
              (Th0,hT0) rhoT0 (:B)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["frame"; "coeff"; "lines"; "nt"; "place"; "lower"; "upper"; "al";
    "aleq"; "link"; "traces"; "st1"; "cpc"]) THEN
  USE_THEN "lines" (fun th -> LABEL_TAC "pt" (CONJUNCT1 (MP (SPEC `t:num` th)
    (EQT_ELIM(REWRITE_CONV[IN_INSERT] `(t:num) IN t INSERT lin`))))) THEN
  MP_TAC(ISPECL [`qb:A ring`; `t:num`; `Vr:A->bool`; `Mr:A->bool`]
    ML_RT2_FROBENIUS_ELEMENT) THEN
  ANTS_TAC THENL
   [ml_rt2_conjs
     [USE_THEN "frame" (ACCEPT_TAC o CONJUNCT1);
      USE_THEN "pt" ACCEPT_TAC;
      USE_THEN "place" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` (LABEL_TAC "frob")) THEN
  MP_TAC(ISPECL
   [`B0:X->X->L`; `B1:Y->Y->L`; `Fr0:(A->A)->bool`; `Fr1:(A->A)->bool`;
    `Mo0:X group`; `Mo1:Y group`; `Mr:A->bool`; `Smin:num->bool`;
    `Th0:T ring`; `Th1:C ring`; `Vr:A->bool`; `al:L`; `cp:num`; `dl:C`;
    `eT0:T->X->X`; `eT1:C->Y->Y`; `f:A->A`; `hT0:L->T`; `hT1:L->C`;
    `im:Y->X`; `ins:num->bool`; `jm:X->Y`; `k:K ring`; `l:L ring`;
    `lin:num->bool`; `p:num`; `pT0:T->K`; `pT1:C->K`; `piT0:T->L`;
    `piT1:C->L`; `pl:L->K`; `qb:A ring`; `r:(A->A)->K^2^2`;
    `rhoT0:(A->A)->T^2^2`; `rhoT1:(A->A)->C^2^2`; `t:num`; `zl:num->K`]
   ML_RT_RUNG_LINE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ml_rt2_conjs
   [USE_THEN "frame" ACCEPT_TAC;
    USE_THEN "coeff" ACCEPT_TAC;
    USE_THEN "lines" ACCEPT_TAC;
    USE_THEN "nt" ACCEPT_TAC;
    CONJ_TAC THENL
     [USE_THEN "place" ACCEPT_TAC; USE_THEN "frob" ACCEPT_TAC];
    USE_THEN "lower" ACCEPT_TAC;
    USE_THEN "upper" ACCEPT_TAC;
    ml_rt2_conjs
     [USE_THEN "al" (ACCEPT_TAC o CONJUNCT1);
      USE_THEN "al" (ACCEPT_TAC o CONJUNCT2);
      USE_THEN "aleq" (fun th -> USE_THEN "frob" (fun fr ->
        ACCEPT_TAC(MP (SPEC `f:A->A` th) fr)))];
    USE_THEN "link" ACCEPT_TAC;
    USE_THEN "traces" ACCEPT_TAC;
    USE_THEN "st1" ACCEPT_TAC;
    USE_THEN "cpc" ACCEPT_TAC]);;

(* ========================================================================= *)
(* THE TWO CHAINS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The frame of the types with lines for the primes tl j, jx <= j < nl, of a *)
(* level of the line chain: from the clause at the one place M (tl j) over   *)
(* each of them (ML_LIFT_LINES_OF_PLACES of FLT/ml_rt_types.ml).             *)
(* ------------------------------------------------------------------------- *)

let ML_RT2_LINES = prove
 (`!(M:num->A->bool) (Smin:num->bool) (Vq:num->A->bool) (jx:num) (k:K ring)
    (ni:num) (nl:num) (p:num) (qb:A ring) (qi:num->num) (r:(A->A)->K^2^2)
    (tl:num->num) (zl:num->K).
        (qbar_setting qb /\ prime p /\ ~(p = 2) /\
         field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
         residual_galois_rep (subfield_generated qb {},qb) I k r /\
         galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k
           r /\
         galois_rep_odd (subfield_generated qb {},qb) I k r) /\
        (!q. prime q ==> valuation_lies_over qb (Vq q,M q) q) /\
        (((!j. j < nl
               ==> prime (tl j) /\ ~(tl j = p) /\ ~(tl j IN Smin) /\
                   (!i. i < ni ==> ~(tl j = qi i))) /\
          (!i j. i < j /\ j < nl ==> ~(tl i = tl j))) /\
         (!j. j < nl
              ==> !f. f IN group_carrier
                             (decomposition_group
                                (subfield_generated qb {},qb) I
                                (M (tl j) INTER
                                 ring_carrier (ring_of_integers qb))) /\
                      (!x. x IN ring_carrier (ring_of_integers qb)
                           ==> ring_sub qb (f x) (ring_pow qb x (tl j)) IN
                               M (tl j))
                      ==> ~(ring_matrix_det k (r f) =
                            ring_mul k (zl (tl j)) (zl (tl j)))))
        ==> !t. t IN {tl j | j | jx <= j /\ j < nl}
                ==> prime t /\
                    !v m f. valuation_lies_over qb (v,m) t /\
                            is_frobenius_at (subfield_generated qb {},qb) I
                              (v,m) t f
                            ==> ~(ring_matrix_det k (r f) =
                                  ring_mul k (zl t) (zl t))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
    (LABEL_TAC "places") (CONJUNCTS_THEN2 (CONJUNCTS_THEN2
      (LABEL_TAC "pr") (K ALL_TAC)) (LABEL_TAC "two")))) THEN
  MATCH_MP_TAC ML_LIFT_LINES_OF_PLACES THEN
  MAP_EVERY EXISTS_TAC [`Vq:num->A->bool`; `M:num->A->bool`] THEN
  ASM_REWRITE_TAC[FORALL_IN_GSPEC] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  USE_THEN "pr" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "places" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "two" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* THE INSERT CHAIN. From the state of the minimal level ni (a finite basis  *)
(* of the module over the Hecke ring, a complete intersection, the traces of *)
(* every lift of the type on the types (L->bool)#(L->bool) and B) to the     *)
(* same at every level ki <= ni: downward induction by the insert rungs; the *)
(* state of the level SUC ki on the one type (L->bool)#(L->bool) gives the   *)
(* state of the level ki on every type.                                      *)
(* ------------------------------------------------------------------------- *)

let ML_RT2_INSERT_CHAIN = prove
 (`!(BI:num->X->X->L) (FrI:num->(A->A)->bool) (M:num->A->bool)
    (MoI:num->X group) (Smin:num->bool) (ThI:num->T ring) (Vq:num->A->bool)
    (cp:num) (dlI:num->T) (eTI:num->T->X->X) (hTI:num->L->T)
    (imI:num->X->X) (jmI:num->X->X) (k:K ring) (l:L ring) (ni:num) (p:num)
    (pTI:num->T->K) (piTI:num->T->L) (pl:L->K) (qb:A ring) (qi:num->num)
    (r:(A->A)->K^2^2) (rT:num->(A->A)->T^2^2) (zl:num->K).
        (qbar_setting qb /\ prime p /\ ~(p = 2) /\
         field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
         residual_galois_rep (subfield_generated qb {},qb) I k r /\
         galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k
           r /\
         galois_rep_odd (subfield_generated qb {},qb) I k r) /\
        (residue_map (l,k) pl /\ noetherian_ring l /\
         adically_complete l (ring_kernel (l,k) pl) /\ PID l /\ ~field l) /\
        (!q. prime q ==> valuation_lies_over qb (Vq q,M q) q) /\
        ((!j. j < ni ==> prime (qi j) /\ ~(qi j = p) /\ ~(qi j IN Smin)) /\
         (!i j. i < j /\ j < ni ==> ~(qi i = qi j))) /\
        (!ki. ki <= ni
              ==> ml_hecke_datum qb (k,r) p
                    (Smin,{qi j | j | ki <= j /\ j < ni},{},zl,cp) (l,pl)
                    (ThI ki,hTI ki,pTI ki) (rT ki) (FrI ki)
                    (MoI ki,eTI ki)) /\
        (!ki. ki < ni
              ==> ml_hecke_point k (l,pl) (ThI ki,hTI ki,pTI ki)
                    (MoI ki,eTI ki) (BI ki) (piTI ki) /\
                  ml_hecke_pairing k (l,pl)
                    (ThI (SUC ki),hTI (SUC ki),pTI (SUC ki))
                    (MoI (SUC ki),eTI (SUC ki)) (BI (SUC ki))
                    (piTI (SUC ki)) /\
                  (!f. f IN group_carrier
                             (decomposition_group
                                (subfield_generated qb {},qb) I
                                (M (qi ki) INTER
                                 ring_carrier (ring_of_integers qb))) /\
                       (!x. x IN ring_carrier (ring_of_integers qb)
                            ==> ring_sub qb (f x) (ring_pow qb x (qi ki)) IN
                                M (qi ki))
                       ==> ml_rung_link l
                             (ThI (SUC ki),hTI (SUC ki),piTI (SUC ki))
                             (MoI (SUC ki),eTI (SUC ki)) (BI (SUC ki))
                             (ThI ki,hTI ki,piTI ki) (MoI ki,eTI ki) (BI ki)
                             (imI ki) (jmI ki) (dlI ki)
                             (ring_mul l
                                (ring_sub l (ring_of_num l (qi ki))
                                   (ring_1 l))
                                (ring_sub l
                                   (ring_pow l
                                      (ring_matrix_trace l
                                         (ring_matrix_map (piTI (SUC ki))
                                            (rT (SUC ki) f))) 2)
                                   (ring_pow l
                                      (ring_add l (ring_of_num l (qi ki))
                                         (ring_1 l)) 2)))) /\
                  (!gg. gg IN group_carrier
                               (galois_group (subfield_generated qb {},qb)
                                  I)
                        ==> ring_matrix_trace l
                              (ring_matrix_map (piTI ki) (rT ki gg)) =
                            ring_matrix_trace l
                              (ring_matrix_map (piTI (SUC ki))
                                 (rT (SUC ki) gg)))) /\
        (cp = 0 \/ cp = 1 \/ cp = 2) /\
        ((?b. FINITE b /\ module_basis (ThI ni) (MoI ni,eTI ni) b) /\
         ml_ci_over l (ThI ni,hTI ni) /\
         ml_rt_universal qb (k,r) p (Smin,{},{},zl,cp) (l,pl)
           (ThI ni,hTI ni) (rT ni) (:(L->bool)#(L->bool))) /\
        ((?b. FINITE b /\ module_basis (ThI ni) (MoI ni,eTI ni) b) /\
         ml_ci_over l (ThI ni,hTI ni) /\
         ml_rt_universal qb (k,r) p (Smin,{},{},zl,cp) (l,pl)
           (ThI ni,hTI ni) (rT ni) (:B))
        ==> !ki. ki <= ni
                 ==> ((?b. FINITE b /\
                           module_basis (ThI ki) (MoI ki,eTI ki) b) /\
                      ml_ci_over l (ThI ki,hTI ki) /\
                      ml_rt_universal qb (k,r) p
                        (Smin,{qi j | j | ki <= j /\ j < ni},{},zl,cp)
                        (l,pl) (ThI ki,hTI ki) (rT ki)
                        (:(L->bool)#(L->bool))) /\
                     ((?b. FINITE b /\
                           module_basis (ThI ki) (MoI ki,eTI ki) b) /\
                      ml_ci_over l (ThI ki,hTI ki) /\
                      ml_rt_universal qb (k,r) p
                        (Smin,{qi j | j | ki <= j /\ j < ni},{},zl,cp)
                        (l,pl) (ThI ki,hTI ki) (rT ki) (:B))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["frame"; "coeff"; "places"; "primesI"; "datI"; "rungI"; "cpc"; "stD";
    "stB"]) THEN
  W(fun (asl,w) ->
     let v,bod = dest_forall w in
     MP_TAC(ISPECL [mk_abs(v,rand bod); `ni:num`]
       ML_RT2_DOWNWARD_INDUCTION)) THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ML_RT2_INDEX_SET_EMPTY] THEN
    CONJ_TAC THENL [USE_THEN "stD" ACCEPT_TAC; USE_THEN "stB" ACCEPT_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `ki:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lt")
    (LABEL_TAC "ih" o CONJUNCT1)) THEN
  USE_THEN "lt" (fun lt -> LABEL_TAC "seq"
    (MATCH_MP (ISPEC `qi:num->num` ML_RT2_INDEX_SET_INSERT) lt)) THEN
  USE_THEN "seq" SUBST1_TAC THEN
  USE_THEN "lt" (fun lt -> USE_THEN "datI" (fun th ->
    USE_THEN "seq" (fun sq ->
      LABEL_TAC "d0" (SUBS [sq]
        (MP (SPEC `ki:num` th) (MATCH_MP LT_IMP_LE lt))) THEN
      LABEL_TAC "d1" (MP (SPEC `SUC ki` th)
        (GEN_REWRITE_RULE I [GSYM LE_SUC_LT] lt))))) THEN
  USE_THEN "lt" (fun lt -> USE_THEN "rungI" (fun th ->
    mlxb_label_conjuncts ["pt0"; "pr1"; "lnk"; "trc"]
      (MP (SPEC `ki:num` th) lt))) THEN
  USE_THEN "lt" (fun lt -> USE_THEN "primesI" (fun th ->
    LABEL_TAC "pq" (MATCH_MP (CONJUNCT1 th) lt))) THEN
  (let inst = ml_rt2_spec
    ["B0",`(BI:num->X->X->L) ki`; "B1",`(BI:num->X->X->L) (SUC ki)`;
     "Fr0",`(FrI:num->(A->A)->bool) ki`;
     "Fr1",`(FrI:num->(A->A)->bool) (SUC ki)`;
     "Mo0",`(MoI:num->X group) ki`; "Mo1",`(MoI:num->X group) (SUC ki)`;
     "Mr",`(M:num->A->bool) ((qi:num->num) ki)`; "Smin",`Smin:num->bool`;
     "Th0",`(ThI:num->T ring) ki`; "Th1",`(ThI:num->T ring) (SUC ki)`;
     "Vr",`(Vq:num->A->bool) ((qi:num->num) ki)`; "cp",`cp:num`;
     "dl",`(dlI:num->T) ki`; "eT0",`(eTI:num->T->X->X) ki`;
     "eT1",`(eTI:num->T->X->X) (SUC ki)`; "hT0",`(hTI:num->L->T) ki`;
     "hT1",`(hTI:num->L->T) (SUC ki)`; "im",`(imI:num->X->X) ki`;
     "ins",`{(qi:num->num) j | j | SUC ki <= j /\ j < ni}`;
     "jm",`(jmI:num->X->X) ki`; "k",`k:K ring`; "l",`l:L ring`;
     "p",`p:num`; "pT0",`(pTI:num->T->K) ki`;
     "pT1",`(pTI:num->T->K) (SUC ki)`; "piT0",`(piTI:num->T->L) ki`;
     "piT1",`(piTI:num->T->L) (SUC ki)`; "pl",`pl:L->K`;
     "q",`(qi:num->num) ki`; "qb",`qb:A ring`; "r",`r:(A->A)->K^2^2`;
     "rhoT0",`(rT:num->(A->A)->T^2^2) ki`;
     "rhoT1",`(rT:num->(A->A)->T^2^2) (SUC ki)`; "zl",`zl:num->K`] in
   CONJ_TAC THENL
    [MP_TAC(inst (INST_TYPE [`:(L->bool)#(L->bool)`,`:B`]
       ML_RT2_INSERT_STEP));
     MP_TAC(inst ML_RT2_INSERT_STEP)]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ml_rt2_conjs
   [USE_THEN "frame" ACCEPT_TAC;
    USE_THEN "coeff" ACCEPT_TAC;
    USE_THEN "pq" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_ELIM_THM; NOT_EXISTS_THM;
                TAUT `~(a /\ b) <=> a ==> ~b`] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    USE_THEN "primesI" (MATCH_MP_TAC o CONJUNCT2) THEN ASM_ARITH_TAC;
    USE_THEN "places" MATCH_MP_TAC THEN
    USE_THEN "pq" (ACCEPT_TAC o CONJUNCT1);
    CONJ_TAC THENL [USE_THEN "d1" ACCEPT_TAC; USE_THEN "pr1" ACCEPT_TAC];
    CONJ_TAC THENL [USE_THEN "d0" ACCEPT_TAC; USE_THEN "pt0" ACCEPT_TAC];
    USE_THEN "lnk" ACCEPT_TAC;
    USE_THEN "trc" ACCEPT_TAC;
    USE_THEN "ih" ACCEPT_TAC;
    USE_THEN "cpc" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* THE LINE CHAIN. From a Hecke datum and the state of the level nl (the     *)
(* junction; no prime with a line yet) to a Hecke datum and the state at     *)
(* every level jx <= nl: downward induction by the line rungs; the frame of  *)
(* the types with lines by ML_RT2_LINES.                                     *)
(* ------------------------------------------------------------------------- *)

let ML_RT2_LINE_CHAIN = prove
 (`!(BL:num->X->X->L) (FrL:num->(A->A)->bool) (Frn:(A->A)->bool)
    (M:num->A->bool) (MoL:num->X group) (Smin:num->bool) (ThL:num->Z ring)
    (Vq:num->A->bool) (alL:num->L) (cp:num) (dlL:num->Z) (eTL:num->Z->X->X)
    (hTL:num->L->Z) (ioL:num->X->X) (joL:num->X->X) (k:K ring) (l:L ring)
    (ni:num) (nl:num) (p:num) (pTL:num->Z->K) (piTL:num->Z->L) (pl:L->K)
    (qb:A ring) (qi:num->num) (r:(A->A)->K^2^2) (rL:num->(A->A)->Z^2^2)
    (tl:num->num) (zl:num->K).
        (qbar_setting qb /\ prime p /\ ~(p = 2) /\
         field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
         residual_galois_rep (subfield_generated qb {},qb) I k r /\
         galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k
           r /\
         galois_rep_odd (subfield_generated qb {},qb) I k r) /\
        (residue_map (l,k) pl /\ noetherian_ring l /\
         adically_complete l (ring_kernel (l,k) pl) /\ PID l /\ ~field l) /\
        (!q. prime q ==> valuation_lies_over qb (Vq q,M q) q) /\
        (((!j. j < nl
               ==> prime (tl j) /\ ~(tl j = p) /\ ~(tl j IN Smin) /\
                   (!i. i < ni ==> ~(tl j = qi i))) /\
          (!i j. i < j /\ j < nl ==> ~(tl i = tl j))) /\
         (!j. j < nl
              ==> !f. f IN group_carrier
                             (decomposition_group
                                (subfield_generated qb {},qb) I
                                (M (tl j) INTER
                                 ring_carrier (ring_of_integers qb))) /\
                      (!x. x IN ring_carrier (ring_of_integers qb)
                           ==> ring_sub qb (f x) (ring_pow qb x (tl j)) IN
                               M (tl j))
                      ==> ~(ring_matrix_det k (r f) =
                            ring_mul k (zl (tl j)) (zl (tl j))))) /\
        ml_hecke_datum qb (k,r) p (Smin,{qi j | j | j < ni},{},zl,cp) (l,pl)
          (ThL nl,hTL nl,pTL nl) (rL nl) Frn (MoL nl,eTL nl) /\
        (!jx. jx < nl
              ==> ml_hecke_datum qb (k,r) p
                    (Smin,{qi j | j | j < ni},
                     {tl j | j | jx <= j /\ j < nl},zl,cp) (l,pl)
                    (ThL jx,hTL jx,pTL jx) (rL jx) (FrL jx)
                    (MoL jx,eTL jx)) /\
        (!jx. jx < nl
              ==> ml_hecke_point k (l,pl) (ThL jx,hTL jx,pTL jx)
                    (MoL jx,eTL jx) (BL jx) (piTL jx) /\
                  ml_hecke_pairing k (l,pl)
                    (ThL (SUC jx),hTL (SUC jx),pTL (SUC jx))
                    (MoL (SUC jx),eTL (SUC jx)) (BL (SUC jx))
                    (piTL (SUC jx)) /\
                  (alL jx IN ring_carrier l /\ pl (alL jx) = zl (tl jx)) /\
                  (!f. f IN group_carrier
                             (decomposition_group
                                (subfield_generated qb {},qb) I
                                (M (tl jx) INTER
                                 ring_carrier (ring_of_integers qb))) /\
                       (!x. x IN ring_carrier (ring_of_integers qb)
                            ==> ring_sub qb (f x) (ring_pow qb x (tl jx)) IN
                                M (tl jx))
                       ==> ring_add l
                             (ring_sub l (ring_pow l (alL jx) 2)
                                (ring_mul l
                                   (ring_matrix_trace l
                                      (ring_matrix_map (piTL (SUC jx))
                                         (rL (SUC jx) f)))
                                   (alL jx)))
                             (ring_of_num l (tl jx)) = ring_0 l) /\
                  ml_rung_link l
                    (ThL (SUC jx),hTL (SUC jx),piTL (SUC jx))
                    (MoL (SUC jx),eTL (SUC jx)) (BL (SUC jx))
                    (ThL jx,hTL jx,piTL jx) (MoL jx,eTL jx) (BL jx)
                    (ioL jx) (joL jx) (dlL jx)
                    (ring_sub l (ring_pow l (alL jx) 2) (ring_1 l)) /\
                  (!gg. gg IN group_carrier
                               (galois_group (subfield_generated qb {},qb)
                                  I)
                        ==> ring_matrix_trace l
                              (ring_matrix_map (piTL jx) (rL jx gg)) =
                            ring_matrix_trace l
                              (ring_matrix_map (piTL (SUC jx))
                                 (rL (SUC jx) gg)))) /\
        (cp = 0 \/ cp = 1 \/ cp = 2) /\
        ((?b. FINITE b /\ module_basis (ThL nl) (MoL nl,eTL nl) b) /\
         ml_ci_over l (ThL nl,hTL nl) /\
         ml_rt_universal qb (k,r) p (Smin,{qi j | j | j < ni},{},zl,cp)
           (l,pl) (ThL nl,hTL nl) (rL nl) (:(L->bool)#(L->bool))) /\
        ((?b. FINITE b /\ module_basis (ThL nl) (MoL nl,eTL nl) b) /\
         ml_ci_over l (ThL nl,hTL nl) /\
         ml_rt_universal qb (k,r) p (Smin,{qi j | j | j < ni},{},zl,cp)
           (l,pl) (ThL nl,hTL nl) (rL nl) (:B))
        ==> !jx. jx <= nl
                 ==> (?Fr. ml_hecke_datum qb (k,r) p
                             (Smin,{qi j | j | j < ni},
                              {tl j | j | jx <= j /\ j < nl},zl,cp) (l,pl)
                             (ThL jx,hTL jx,pTL jx) (rL jx) Fr
                             (MoL jx,eTL jx)) /\
                     ((?b. FINITE b /\
                           module_basis (ThL jx) (MoL jx,eTL jx) b) /\
                      ml_ci_over l (ThL jx,hTL jx) /\
                      ml_rt_universal qb (k,r) p
                        (Smin,{qi j | j | j < ni},
                         {tl j | j | jx <= j /\ j < nl},zl,cp)
                        (l,pl) (ThL jx,hTL jx) (rL jx)
                        (:(L->bool)#(L->bool))) /\
                     ((?b. FINITE b /\
                           module_basis (ThL jx) (MoL jx,eTL jx) b) /\
                      ml_ci_over l (ThL jx,hTL jx) /\
                      ml_rt_universal qb (k,r) p
                        (Smin,{qi j | j | j < ni},
                         {tl j | j | jx <= j /\ j < nl},zl,cp)
                        (l,pl) (ThL jx,hTL jx) (rL jx) (:B))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["frame"; "coeff"; "places"; "primesL"; "dn"; "datL"; "rungL"; "cpc";
    "stD"; "stB"]) THEN
  W(fun (asl,w) ->
     let v,bod = dest_forall w in
     MP_TAC(ISPECL [mk_abs(v,rand bod); `nl:num`]
       ML_RT2_DOWNWARD_INDUCTION)) THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ML_RT2_INDEX_SET_EMPTY] THEN
    ml_rt2_conjs
     [EXISTS_TAC `Frn:(A->A)->bool` THEN USE_THEN "dn" ACCEPT_TAC;
      USE_THEN "stD" ACCEPT_TAC;
      USE_THEN "stB" ACCEPT_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `jx:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lt") (fun th ->
    X_CHOOSE_THEN `Fr1:(A->A)->bool` (LABEL_TAC "d1") (CONJUNCT1 th) THEN
    LABEL_TAC "ih" (CONJUNCT1(CONJUNCT2 th)))) THEN
  USE_THEN "lt" (fun lt -> LABEL_TAC "seq"
    (MATCH_MP (ISPEC `tl:num->num` ML_RT2_INDEX_SET_INSERT) lt)) THEN
  USE_THEN "seq" SUBST1_TAC THEN
  USE_THEN "lt" (fun lt -> USE_THEN "datL" (fun th ->
    USE_THEN "seq" (fun sq ->
      LABEL_TAC "d0" (SUBS [sq] (MP (SPEC `jx:num` th) lt))))) THEN
  USE_THEN "lt" (fun lt -> USE_THEN "rungL" (fun th ->
    mlxb_label_conjuncts ["pt0"; "pr1"; "al"; "aleq"; "lnk"; "trc"]
      (MP (SPEC `jx:num` th) lt))) THEN
  USE_THEN "lt" (fun lt -> USE_THEN "primesL" (fun th ->
    LABEL_TAC "pt4" (MATCH_MP (CONJUNCT1(CONJUNCT1 th)) lt))) THEN
  ml_rt2_mp (SPEC_ALL ML_RT2_LINES) ["frame"; "places"; "primesL"]
    (fun th -> USE_THEN "seq" (fun sq ->
       LABEL_TAC "lines" (SUBS [sq] th))) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `(FrL:num->(A->A)->bool) jx` THEN USE_THEN "d0" ACCEPT_TAC;
    ALL_TAC] THEN
  (let inst = ml_rt2_spec
    ["B0",`(BL:num->X->X->L) jx`; "B1",`(BL:num->X->X->L) (SUC jx)`;
     "Fr0",`(FrL:num->(A->A)->bool) jx`; "Fr1",`Fr1:(A->A)->bool`;
     "Mo0",`(MoL:num->X group) jx`; "Mo1",`(MoL:num->X group) (SUC jx)`;
     "Mr",`(M:num->A->bool) ((tl:num->num) jx)`; "Smin",`Smin:num->bool`;
     "Th0",`(ThL:num->Z ring) jx`; "Th1",`(ThL:num->Z ring) (SUC jx)`;
     "Vr",`(Vq:num->A->bool) ((tl:num->num) jx)`; "al",`(alL:num->L) jx`;
     "cp",`cp:num`; "dl",`(dlL:num->Z) jx`;
     "eT0",`(eTL:num->Z->X->X) jx`; "eT1",`(eTL:num->Z->X->X) (SUC jx)`;
     "hT0",`(hTL:num->L->Z) jx`; "hT1",`(hTL:num->L->Z) (SUC jx)`;
     "im",`(ioL:num->X->X) jx`; "ins",`{(qi:num->num) j | j | j < ni}`;
     "jm",`(joL:num->X->X) jx`; "k",`k:K ring`; "l",`l:L ring`;
     "lin",`{(tl:num->num) j | j | SUC jx <= j /\ j < nl}`; "p",`p:num`;
     "pT0",`(pTL:num->Z->K) jx`; "pT1",`(pTL:num->Z->K) (SUC jx)`;
     "piT0",`(piTL:num->Z->L) jx`; "piT1",`(piTL:num->Z->L) (SUC jx)`;
     "pl",`pl:L->K`; "qb",`qb:A ring`; "r",`r:(A->A)->K^2^2`;
     "rhoT0",`(rL:num->(A->A)->Z^2^2) jx`;
     "rhoT1",`(rL:num->(A->A)->Z^2^2) (SUC jx)`; "t",`(tl:num->num) jx`;
     "zl",`zl:num->K`] in
   CONJ_TAC THENL
    [MP_TAC(inst (INST_TYPE [`:(L->bool)#(L->bool)`,`:B`]
       ML_RT2_LINE_STEP));
     MP_TAC(inst ML_RT2_LINE_STEP)]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ml_rt2_conjs
   [USE_THEN "frame" ACCEPT_TAC;
    USE_THEN "coeff" ACCEPT_TAC;
    USE_THEN "lines" ACCEPT_TAC;
    ml_rt2_conjs
     [USE_THEN "pt4" (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2);
      USE_THEN "pt4" (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2);
      REWRITE_TAC[IN_ELIM_THM; NOT_EXISTS_THM;
                  TAUT `~(a /\ b) <=> a ==> ~b`] THEN
      USE_THEN "pt4" (ACCEPT_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2);
      REWRITE_TAC[IN_ELIM_THM; NOT_EXISTS_THM;
                  TAUT `~(a /\ b) <=> a ==> ~b`] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      USE_THEN "primesL" (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
      ASM_ARITH_TAC];
    USE_THEN "places" MATCH_MP_TAC THEN
    USE_THEN "pt4" (ACCEPT_TAC o CONJUNCT1);
    CONJ_TAC THENL [USE_THEN "d1" ACCEPT_TAC; USE_THEN "pr1" ACCEPT_TAC];
    CONJ_TAC THENL [USE_THEN "d0" ACCEPT_TAC; USE_THEN "pt0" ACCEPT_TAC];
    USE_THEN "al" ACCEPT_TAC;
    USE_THEN "aleq" ACCEPT_TAC;
    USE_THEN "lnk" ACCEPT_TAC;
    USE_THEN "trc" ACCEPT_TAC;
    USE_THEN "ih" ACCEPT_TAC;
    USE_THEN "cpc" ACCEPT_TAC]);;

(* ========================================================================= *)
(* THE TOPS.                                                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The two chains in the setting of a top, with the condition cpt at p (the  *)
(* variable cp or the numeral 0) and with the type bty: from the assumptions *)
(* labelled as the antecedents of a top ("cp01": cpt is 0 or 1; "cpc": cpt   *)
(* is 0, 1 or 2; genb the label of the generation clause for bty) to the     *)
(* Hecke datum "dT", for some set of elements, and the states "tD", "tB" of  *)
(* the level 0 of the line chain on the types (L->bool)#(L->bool) and bty.   *)
(* The minimal level by ML_RT_MIN, then the insert chain, the junction and   *)
(* the line chain.                                                           *)
(* ------------------------------------------------------------------------- *)

let ml_rt2_chains_tac (cpt:term) (bty:hol_type) (genb:string) : tactic =
  let dty = `:(L->bool)#(L->bool)` in
  let at_cp = INST [cpt,`cp:num`] in
  let min_at (ty:hol_type) =
    ml_rt2_spec
     ["Fr",`(FrI:num->(A->A)->bool) ni`; "Mo",`(MoI:num->X group) ni`;
      "Sg",`Sg:(A->bool)->bool`; "Smin",`Smin:num->bool`;
      "Th",`(ThI:num->T ring) ni`; "cp",cpt;
      "eT",`(eTI:num->T->X->X) ni`; "hT",`(hTI:num->L->T) ni`;
      "k",`k:K ring`; "l",`l:L ring`; "p",`p:num`;
      "pT",`(pTI:num->T->K) ni`; "pl",`pl:L->K`; "qb",`qb:A ring`;
      "r",`r:(A->A)->K^2^2`; "rhoT",`(rT:num->(A->A)->T^2^2) ni`;
      "rr",`rr:num`; "sp",`sp:num->bool`; "zl",`zl:num->K`]
     (INST_TYPE [ty,`:B`] ML_RT_MIN)
  and junc_at (th:thm) =
    ml_rt2_spec
     ["qb",`qb:A ring`; "k",`k:K ring`; "r",`r:(A->A)->K^2^2`; "p",`p:num`;
      "Smin",`Smin:num->bool`; "ins",`{(qi:num->num) j | j | j < ni}`;
      "lin",`{}:num->bool`; "zl",`zl:num->K`; "cp",cpt; "l",`l:L ring`;
      "pl",`pl:L->K`; "Th",`(ThI:num->T ring) 0`;
      "hT",`(hTI:num->L->T) 0`; "pT",`(pTI:num->T->K) 0`;
      "rhoT",`(rT:num->(A->A)->T^2^2) 0`;
      "Fr",`(FrI:num->(A->A)->bool) 0`; "Mo",`(MoI:num->X group) 0`;
      "eT",`(eTI:num->T->X->X) 0`; "Th2",`(ThL:num->Z ring) nl`;
      "hT2",`(hTL:num->L->Z) nl`; "pT2",`(pTL:num->Z->K) nl`;
      "rhoT2",`(rL:num->(A->A)->Z^2^2) nl`; "Mo2",`(MoL:num->X group) nl`;
      "eT2",`(eTL:num->Z->X->X) nl`; "sJ",`sJ:T->Z`] th
  and zeroI = ISPECL [`qi:num->num`; `ni:num`] ML_RT2_INDEX_SET_ZERO
  and zeroL = ISPECL [`tl:num->num`; `nl:num`] ML_RT2_INDEX_SET_ZERO in
  USE_THEN "frame" (mlxb_label_conjuncts
   ["qs"; "pp"; "p2"; "fk"; "fink"; "chk"; "res"; "irr"; "odd"]) THEN
  (* the minimal level *)
  USE_THEN "datI" (fun th -> LABEL_TAC "dmin"
    (REWRITE_RULE[ML_RT2_INDEX_SET_EMPTY]
      (MP (SPEC `ni:num` th) (SPEC `ni:num` LE_REFL)))) THEN
  ml_rt2_mp (min_at dty)
    ["frame"; "coeff"; "ssp"; "cp01"; "dmin"; "gen1"; "gen2"; "t3h"]
    (LABEL_TAC "sDn") THEN
  ml_rt2_mp (min_at bty)
    ["frame"; "coeff"; "ssp"; "cp01"; "dmin"; "gen1"; genb; "t3h"]
    (LABEL_TAC "sBn") THEN
  (* the insert chain *)
  ml_rt2_mp (at_cp (SPEC_ALL (INST_TYPE [bty,`:B`] ML_RT2_INSERT_CHAIN)))
    ["frame"; "coeff"; "places"; "primesI"; "datI"; "rungI"; "cpc"; "sDn";
     "sBn"]
    (fun th -> CONJUNCTS_THEN2 (LABEL_TAC "sD0") (LABEL_TAC "sB0")
       (SUBS [zeroI] (MP (SPEC `0` th) (SPEC `ni:num` LE_0)))) THEN
  (* the junction *)
  USE_THEN "datI" (fun th -> LABEL_TAC "d0"
    (SUBS [zeroI] (MP (SPEC `0` th) (SPEC `ni:num` LE_0)))) THEN
  ml_rt2_mp (junc_at ML_HECKE_DATUM_RING_ISOMORPHISM)
    ["qs"; "pp"; "fink"; "d0"; "junc"] (LABEL_TAC "dn") THEN
  ml_rt2_mp (junc_at (INST_TYPE [dty,`:B`] ML_RT_STATE_RING_ISOMORPHISM))
    ["d0"; "junc"; "sD0"] (LABEL_TAC "sDj") THEN
  ml_rt2_mp (junc_at (INST_TYPE [bty,`:B`] ML_RT_STATE_RING_ISOMORPHISM))
    ["d0"; "junc"; "sB0"] (LABEL_TAC "sBj") THEN
  (* the line chain *)
  ml_rt2_mp
    (INST [`(FrI:num->(A->A)->bool) 0`,`Frn:(A->A)->bool`]
      (at_cp (SPEC_ALL (INST_TYPE [bty,`:B`] ML_RT2_LINE_CHAIN))))
    ["frame"; "coeff"; "places"; "primesL"; "dn"; "datL"; "rungL"; "cpc";
     "sDj"; "sBj"]
    (fun th -> mlxb_label_conjuncts ["dT"; "tD"; "tB"]
       (SUBS [zeroL] (MP (SPEC `0` th) (SPEC `nl:num` LE_0))));;

(* ------------------------------------------------------------------------- *)
(* The last step: from the state on the type L (label lb) of the top level   *)
(* to the conclusion of a top: the module is free, and a lift rw of the type *)
(* over l itself (a finite algebra over itself, with the identity) has the   *)
(* traces of a point.                                                        *)
(* ------------------------------------------------------------------------- *)

let ml_rt2_point_tac (lb:string) : tactic =
  USE_THEN lb (mlxb_label_conjuncts ["bas"; "ci"; "univ"]) THEN
  CONJ_TAC THENL [USE_THEN "bas" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `rw:(A->A)->L^2^2` THEN DISCH_TAC THEN
  USE_THEN "univ" (MP_TAC o
    SPECL [`l:L ring`; `\c:L. c`; `pl:L->K`; `rw:(A->A)->L^2^2`] o
    GEN_REWRITE_RULE I [ml_rt_universal]) THEN
  ANTS_TAC THENL
   [ml_rt2_conjs
     [USE_THEN "coeff" (ACCEPT_TAC o CONJUNCT1);
      REWRITE_TAC[finite_algebra; RING_HOMOMORPHISM_ID; ALGEBRA_MODULE_ID;
                  FINITELY_GENERATED_RING_MODULE];
      REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[]];;

(* ------------------------------------------------------------------------- *)
(* THE TOP FOR THE FLAT AND THE STRICTLY ORDINARY CONDITION AT p (cp = 0 or  *)
(* cp = 1). The frame; a place (Vq q,M q) over every prime; the minimal      *)
(* level ni of the insert chain with the generation by rr elements of the    *)
(* rings with a lift of the type with nothing asked at a Taylor-Wiles set    *)
(* (on three types of test rings) and a Taylor-Wiles datum for every level   *)
(* and every such set; the insert chain: the Hecke data of the levels        *)
(* ki <= ni of the types (Smin,{qi j | ki <= j < ni},{},zl,cp), and for      *)
(* ki < ni the point of the level ki, the point with its pairing of the      *)
(* level SUC ki, the link of the two levels for every Frobenius element at   *)
(* the place M (qi ki), and the equal traces of the two points; the junction *)
(* sJ of the top of the insert chain with the level nl of the line chain;    *)
(* the line chain: the same for the levels jx < nl of the types              *)
(* (Smin,{qi j | j < ni},{tl j | jx <= j < nl},zl,cp), with the scalars      *)
(* alL jx over zl (tl jx). Then the module of the level 0 of the line chain  *)
(* is free over its Hecke ring, and every lift rw of r over l of the top     *)
(* type has the traces of a point of that Hecke ring.                        *)
(* ------------------------------------------------------------------------- *)

let ML_RT2 = prove
 (`!(BI:num->X->X->L) (BL:num->X->X->L) (FrI:num->(A->A)->bool)
    (FrL:num->(A->A)->bool) (M:num->A->bool) (MoI:num->X group)
    (MoL:num->X group) (Sg:(A->bool)->bool) (Smin:num->bool)
    (ThI:num->T ring) (ThL:num->Z ring) (Vq:num->A->bool) (alL:num->L)
    (cp:num) (dlI:num->T) (dlL:num->Z) (eTI:num->T->X->X)
    (eTL:num->Z->X->X) (hTI:num->L->T) (hTL:num->L->Z) (imI:num->X->X)
    (ioL:num->X->X) (jmI:num->X->X) (joL:num->X->X) (k:K ring) (l:L ring)
    (ni:num) (nl:num) (p:num) (pTI:num->T->K) (pTL:num->Z->K)
    (piTI:num->T->L) (piTL:num->Z->L) (pl:L->K) (qb:A ring) (qi:num->num)
    (r:(A->A)->K^2^2) (rL:num->(A->A)->Z^2^2) (rT:num->(A->A)->T^2^2)
    (rr:num) (sJ:T->Z) (sp:num->bool) (tl:num->num) (zl:num->K).
        (qbar_setting qb /\ prime p /\ ~(p = 2) /\
         field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
         residual_galois_rep (subfield_generated qb {},qb) I k r /\
         galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k
           r /\
         galois_rep_odd (subfield_generated qb {},qb) I k r) /\
        (residue_map (l,k) pl /\ noetherian_ring l /\
         adically_complete l (ring_kernel (l,k) pl) /\ PID l /\ ~field l) /\
        (!q. prime q ==> valuation_lies_over qb (Vq q,M q) q) /\
        ((!j. j < ni ==> prime (qi j) /\ ~(qi j = p) /\ ~(qi j IN Smin)) /\
         (!i j. i < j /\ j < ni ==> ~(qi i = qi j))) /\
        Smin SUBSET sp /\
        (!n. 1 <= n
             ==> ?Q. tw_set qb k r Sg p n Q /\ CARD Q = rr /\
                     DISJOINT Q sp /\
                     !(a:((Y->Y)#T) ring) ha pa rho.
                        residue_map (a,k) pa /\ finite_algebra (l,a) ha /\
                        (!c. c IN ring_carrier l ==> pa(ha c) = pl c) /\
                        ml_lift_type qb (k,r) p (Smin,Q,{},zl,cp) (a,pa)
                          rho /\
                        (!u u'. u IN EXTENSIONAL (ring_carrier a) /\
                                u' IN EXTENSIONAL (ring_carrier a) /\
                                ring_homomorphism (a,dual_numbers_ring k) u /\
                                ring_homomorphism
                                  (a,dual_numbers_ring k) u' /\
                                (!y. y IN ring_carrier l
                                     ==> u (ha y) = u' (ha y)) /\
                                (!s. s IN group_carrier
                                           (galois_group
                                              (subfield_generated qb {},qb)
                                              I)
                                     ==> u (ring_matrix_trace a (rho s)) =
                                         u' (ring_matrix_trace a (rho s)))
                                ==> u = u')
                        ==> ?x:num->(Y->Y)#T.
                              (!i. i < rr ==> x i IN ring_kernel (a,k) pa) /\
                              IMAGE (powser_extend (l,a)
                                       (ring_kernel (a,k) pa) ha x)
                                    (ring_carrier
                                      (powser_ring l {i:num | i < rr})) =
                              ring_carrier a) /\
        (!n. 1 <= n
             ==> ?Q. tw_set qb k r Sg p n Q /\ CARD Q = rr /\
                     DISJOINT Q sp /\
                     !(a:((Y->Y)#(((L->bool)#(L->bool))#T)) ring) ha pa rho.
                        residue_map (a,k) pa /\ finite_algebra (l,a) ha /\
                        (!c. c IN ring_carrier l ==> pa(ha c) = pl c) /\
                        ml_lift_type qb (k,r) p (Smin,Q,{},zl,cp) (a,pa)
                          rho /\
                        (!u u'. u IN EXTENSIONAL (ring_carrier a) /\
                                u' IN EXTENSIONAL (ring_carrier a) /\
                                ring_homomorphism (a,dual_numbers_ring k) u /\
                                ring_homomorphism
                                  (a,dual_numbers_ring k) u' /\
                                (!y. y IN ring_carrier l
                                     ==> u (ha y) = u' (ha y)) /\
                                (!s. s IN group_carrier
                                           (galois_group
                                              (subfield_generated qb {},qb)
                                              I)
                                     ==> u (ring_matrix_trace a (rho s)) =
                                         u' (ring_matrix_trace a (rho s)))
                                ==> u = u')
                        ==> ?x:num->(Y->Y)#(((L->bool)#(L->bool))#T).
                              (!i. i < rr ==> x i IN ring_kernel (a,k) pa) /\
                              IMAGE (powser_extend (l,a)
                                       (ring_kernel (a,k) pa) ha x)
                                    (ring_carrier
                                      (powser_ring l {i:num | i < rr})) =
                              ring_carrier a) /\
        (!n. 1 <= n
             ==> ?Q. tw_set qb k r Sg p n Q /\ CARD Q = rr /\
                     DISJOINT Q sp /\
                     !(a:((Y->Y)#(L#T)) ring) ha pa rho.
                        residue_map (a,k) pa /\ finite_algebra (l,a) ha /\
                        (!c. c IN ring_carrier l ==> pa(ha c) = pl c) /\
                        ml_lift_type qb (k,r) p (Smin,Q,{},zl,cp) (a,pa)
                          rho /\
                        (!u u'. u IN EXTENSIONAL (ring_carrier a) /\
                                u' IN EXTENSIONAL (ring_carrier a) /\
                                ring_homomorphism (a,dual_numbers_ring k) u /\
                                ring_homomorphism
                                  (a,dual_numbers_ring k) u' /\
                                (!y. y IN ring_carrier l
                                     ==> u (ha y) = u' (ha y)) /\
                                (!s. s IN group_carrier
                                           (galois_group
                                              (subfield_generated qb {},qb)
                                              I)
                                     ==> u (ring_matrix_trace a (rho s)) =
                                         u' (ring_matrix_trace a (rho s)))
                                ==> u = u')
                        ==> ?x:num->(Y->Y)#(L#T).
                              (!i. i < rr ==> x i IN ring_kernel (a,k) pa) /\
                              IMAGE (powser_extend (l,a)
                                       (ring_kernel (a,k) pa) ha x)
                                    (ring_carrier
                                      (powser_ring l {i:num | i < rr})) =
                              ring_carrier a) /\
        (!n Q. 1 <= n /\ tw_set qb k r Sg p n Q /\ DISJOINT Q sp
               ==> ?(TQ:(Y->Y) ring) hQ pQ rhoQ (MQ:Y group) dq kq lam0.
                     ml_tw_datum qb (k,r) p (Smin,zl,cp) (l,pl)
                       (ThI ni,hTI ni) (rT ni) (MoI ni,eTI ni) n Q
                       (TQ,hQ,pQ) rhoQ MQ (dq,kq) lam0) /\
        (!ki. ki <= ni
              ==> ml_hecke_datum qb (k,r) p
                    (Smin,{qi j | j | ki <= j /\ j < ni},{},zl,cp) (l,pl)
                    (ThI ki,hTI ki,pTI ki) (rT ki) (FrI ki)
                    (MoI ki,eTI ki)) /\
        (!ki. ki < ni
              ==> ml_hecke_point k (l,pl) (ThI ki,hTI ki,pTI ki)
                    (MoI ki,eTI ki) (BI ki) (piTI ki) /\
                  ml_hecke_pairing k (l,pl)
                    (ThI (SUC ki),hTI (SUC ki),pTI (SUC ki))
                    (MoI (SUC ki),eTI (SUC ki)) (BI (SUC ki))
                    (piTI (SUC ki)) /\
                  (!f. f IN group_carrier
                             (decomposition_group
                                (subfield_generated qb {},qb) I
                                (M (qi ki) INTER
                                 ring_carrier (ring_of_integers qb))) /\
                       (!x. x IN ring_carrier (ring_of_integers qb)
                            ==> ring_sub qb (f x) (ring_pow qb x (qi ki)) IN
                                M (qi ki))
                       ==> ml_rung_link l
                             (ThI (SUC ki),hTI (SUC ki),piTI (SUC ki))
                             (MoI (SUC ki),eTI (SUC ki)) (BI (SUC ki))
                             (ThI ki,hTI ki,piTI ki) (MoI ki,eTI ki) (BI ki)
                             (imI ki) (jmI ki) (dlI ki)
                             (ring_mul l
                                (ring_sub l (ring_of_num l (qi ki))
                                   (ring_1 l))
                                (ring_sub l
                                   (ring_pow l
                                      (ring_matrix_trace l
                                         (ring_matrix_map (piTI (SUC ki))
                                            (rT (SUC ki) f))) 2)
                                   (ring_pow l
                                      (ring_add l (ring_of_num l (qi ki))
                                         (ring_1 l)) 2)))) /\
                  (!gg. gg IN group_carrier
                               (galois_group (subfield_generated qb {},qb)
                                  I)
                        ==> ring_matrix_trace l
                              (ring_matrix_map (piTI ki) (rT ki gg)) =
                            ring_matrix_trace l
                              (ring_matrix_map (piTI (SUC ki))
                                 (rT (SUC ki) gg)))) /\
        (((!j. j < nl
               ==> prime (tl j) /\ ~(tl j = p) /\ ~(tl j IN Smin) /\
                   (!i. i < ni ==> ~(tl j = qi i))) /\
          (!i j. i < j /\ j < nl ==> ~(tl i = tl j))) /\
         (!j. j < nl
              ==> !f. f IN group_carrier
                             (decomposition_group
                                (subfield_generated qb {},qb) I
                                (M (tl j) INTER
                                 ring_carrier (ring_of_integers qb))) /\
                      (!x. x IN ring_carrier (ring_of_integers qb)
                           ==> ring_sub qb (f x) (ring_pow qb x (tl j)) IN
                               M (tl j))
                      ==> ~(ring_matrix_det k (r f) =
                            ring_mul k (zl (tl j)) (zl (tl j))))) /\
        (ring_isomorphism (ThI 0,ThL nl) sJ /\
         (!c. c IN ring_carrier l ==> hTL nl c = sJ (hTI 0 c)) /\
         (!a. a IN ring_carrier (ThI 0) ==> pTL nl (sJ a) = pTI 0 a) /\
         (!f. f IN group_carrier
                    (galois_group (subfield_generated qb {},qb) I)
              ==> rL nl f = ring_matrix_map sJ (rT 0 f)) /\
         MoL nl = MoI 0 /\
         (!a x. a IN ring_carrier (ThI 0) /\ x IN group_carrier (MoI 0)
                ==> eTL nl (sJ a) x = eTI 0 a x)) /\
        (!jx. jx < nl
              ==> ml_hecke_datum qb (k,r) p
                    (Smin,{qi j | j | j < ni},
                     {tl j | j | jx <= j /\ j < nl},zl,cp) (l,pl)
                    (ThL jx,hTL jx,pTL jx) (rL jx) (FrL jx)
                    (MoL jx,eTL jx)) /\
        (!jx. jx < nl
              ==> ml_hecke_point k (l,pl) (ThL jx,hTL jx,pTL jx)
                    (MoL jx,eTL jx) (BL jx) (piTL jx) /\
                  ml_hecke_pairing k (l,pl)
                    (ThL (SUC jx),hTL (SUC jx),pTL (SUC jx))
                    (MoL (SUC jx),eTL (SUC jx)) (BL (SUC jx))
                    (piTL (SUC jx)) /\
                  (alL jx IN ring_carrier l /\ pl (alL jx) = zl (tl jx)) /\
                  (!f. f IN group_carrier
                             (decomposition_group
                                (subfield_generated qb {},qb) I
                                (M (tl jx) INTER
                                 ring_carrier (ring_of_integers qb))) /\
                       (!x. x IN ring_carrier (ring_of_integers qb)
                            ==> ring_sub qb (f x) (ring_pow qb x (tl jx)) IN
                                M (tl jx))
                       ==> ring_add l
                             (ring_sub l (ring_pow l (alL jx) 2)
                                (ring_mul l
                                   (ring_matrix_trace l
                                      (ring_matrix_map (piTL (SUC jx))
                                         (rL (SUC jx) f)))
                                   (alL jx)))
                             (ring_of_num l (tl jx)) = ring_0 l) /\
                  ml_rung_link l
                    (ThL (SUC jx),hTL (SUC jx),piTL (SUC jx))
                    (MoL (SUC jx),eTL (SUC jx)) (BL (SUC jx))
                    (ThL jx,hTL jx,piTL jx) (MoL jx,eTL jx) (BL jx)
                    (ioL jx) (joL jx) (dlL jx)
                    (ring_sub l (ring_pow l (alL jx) 2) (ring_1 l)) /\
                  (!gg. gg IN group_carrier
                               (galois_group (subfield_generated qb {},qb)
                                  I)
                        ==> ring_matrix_trace l
                              (ring_matrix_map (piTL jx) (rL jx gg)) =
                            ring_matrix_trace l
                              (ring_matrix_map (piTL (SUC jx))
                                 (rL (SUC jx) gg)))) /\
        (cp = 0 \/ cp = 1)
        ==> (?b. FINITE b /\ module_basis (ThL 0) (MoL 0,eTL 0) b) /\
            (!rw. ml_lift_type qb (k,r) p
                    (Smin,{qi j | j | j < ni},{tl j | j | j < nl},zl,cp)
                    (l,pl) rw
                  ==> ?x. ring_homomorphism (ThL 0,l) x /\
                          (!c. c IN ring_carrier l ==> x (hTL 0 c) = c) /\
                          (!f. f IN group_carrier
                                     (galois_group
                                        (subfield_generated qb {},qb) I)
                               ==> ring_matrix_trace l
                                     (ring_matrix_map x (rL 0 f)) =
                                   ring_matrix_trace l (rw f)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["frame"; "coeff"; "places"; "primesI"; "ssp"; "gen1"; "gen2"; "gen3";
    "t3h"; "datI"; "rungI"; "primesL"; "junc"; "datL"; "rungL";
    "cp01"]) THEN
  SUBGOAL_THEN `cp = 0 \/ cp = 1 \/ cp = 2` (LABEL_TAC "cpc") THENL
   [USE_THEN "cp01" MP_TAC THEN CONV_TAC TAUT; ALL_TAC] THEN
  ml_rt2_chains_tac `cp:num` `:L` "gen3" THEN
  ml_rt2_point_tac "tB");;

(* ------------------------------------------------------------------------- *)
(* The instances at the flat condition (cp = 0) and at the strictly ordinary *)
(* condition (cp = 1): ML_RT2 at the numeral, with its last antecedent       *)
(* proved.                                                                   *)
(* ------------------------------------------------------------------------- *)

let ml_rt2_instance (c:term) : thm =
  let avs = fst(strip_forall(concl ML_RT2)) in
  let cpv = find (fun v -> fst(dest_var v) = "cp") avs in
  let th = INST [c,cpv] (SPECL avs ML_RT2) in
  let rec cut n tm =
    if n = 1 then lhand tm else mk_conj(lhand tm,cut (n - 1) (rand tm)) in
  let rec fill n dth ath =
    if n = 1 then CONJ ath dth
    else CONJ (CONJUNCT1 ath) (fill (n - 1) dth (CONJUNCT2 ath)) in
  let rec last n tm = if n = 1 then tm else last (n - 1) (rand tm) in
  let ant = lhand(concl th) in
  let dth = ARITH_RULE (last 16 ant) in
  let ant' = cut 15 ant in
  GENL (filter (fun v -> not(v = cpv)) avs)
       (DISCH ant' (MP th (fill 15 dth (ASSUME ant'))));;

let ML_RT2_FLAT = ml_rt2_instance `0`;;

let ML_RT2_STRICT = ml_rt2_instance `1`;;

(* ------------------------------------------------------------------------- *)
(* THE TOP FOR THE ORDINARY CONDITION AT p. The two chains at the flat       *)
(* condition (cp = 0) as in ML_RT2, then the rung at p on the level 0 of the *)
(* line chain: the point with its pairing of that level, the ordinary level  *)
(* (Tho, rTo, Moo) of the type with cp = 2 with its point, the link of the   *)
(* two levels with the constant alpha^2 - 1, the equal traces, and the frame *)
(* P0 of the point of the ordinary level at the place M p with the element   *)
(* sg of the decomposition group acting by alpha modulo the line. Then Moo   *)
(* is free over Tho, and every lift rw of r over l of the ordinary top type  *)
(* has the traces of a point of Tho (ML_RT_RUNG_P of                         *)
(* FLT/ml_rt_rung_atp.ml on the state of the chains).                        *)
(* ------------------------------------------------------------------------- *)

let ML_RT2_ORD = prove
 (`!(BI:num->X->X->L) (BL:num->X->X->L) (Bo:W->W->L)
    (FrI:num->(A->A)->bool) (FrL:num->(A->A)->bool) (Fro:(A->A)->bool)
    (M:num->A->bool) (MoI:num->X group) (MoL:num->X group) (Moo:W group)
    (P0:L^2^2) (Sg:(A->bool)->bool) (Smin:num->bool) (ThI:num->T ring)
    (ThL:num->Z ring) (Tho:U ring) (Vq:num->A->bool) (alL:num->L)
    (alpha:L) (dl:Z) (dlI:num->T) (dlL:num->Z) (eTI:num->T->X->X)
    (eTL:num->Z->X->X) (eTo:U->W->W) (hTI:num->L->T) (hTL:num->L->Z)
    (hTo:L->U) (im:X->W) (imI:num->X->X) (ioL:num->X->X) (jm:W->X)
    (jmI:num->X->X) (joL:num->X->X) (k:K ring) (l:L ring) (ni:num)
    (nl:num) (p:num) (pTI:num->T->K) (pTL:num->Z->K) (pTo:U->K)
    (piTI:num->T->L) (piTL:num->Z->L) (piTo:U->L) (pl:L->K) (qb:A ring)
    (qi:num->num) (r:(A->A)->K^2^2) (rL:num->(A->A)->Z^2^2)
    (rT:num->(A->A)->T^2^2) (rTo:(A->A)->U^2^2) (rr:num) (sJ:T->Z)
    (sg:A->A) (sp:num->bool) (tl:num->num) (zl:num->K).
        (qbar_setting qb /\ prime p /\ ~(p = 2) /\
         field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
         residual_galois_rep (subfield_generated qb {},qb) I k r /\
         galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k
           r /\
         galois_rep_odd (subfield_generated qb {},qb) I k r) /\
        (residue_map (l,k) pl /\ noetherian_ring l /\
         adically_complete l (ring_kernel (l,k) pl) /\ PID l /\ ~field l) /\
        (!q. prime q ==> valuation_lies_over qb (Vq q,M q) q) /\
        ((!j. j < ni ==> prime (qi j) /\ ~(qi j = p) /\ ~(qi j IN Smin)) /\
         (!i j. i < j /\ j < ni ==> ~(qi i = qi j))) /\
        Smin SUBSET sp /\
        (!n. 1 <= n
             ==> ?Q. tw_set qb k r Sg p n Q /\ CARD Q = rr /\
                     DISJOINT Q sp /\
                     !(a:((Y->Y)#T) ring) ha pa rho.
                        residue_map (a,k) pa /\ finite_algebra (l,a) ha /\
                        (!c. c IN ring_carrier l ==> pa(ha c) = pl c) /\
                        ml_lift_type qb (k,r) p (Smin,Q,{},zl,0) (a,pa)
                          rho /\
                        (!u u'. u IN EXTENSIONAL (ring_carrier a) /\
                                u' IN EXTENSIONAL (ring_carrier a) /\
                                ring_homomorphism (a,dual_numbers_ring k) u /\
                                ring_homomorphism
                                  (a,dual_numbers_ring k) u' /\
                                (!y. y IN ring_carrier l
                                     ==> u (ha y) = u' (ha y)) /\
                                (!s. s IN group_carrier
                                           (galois_group
                                              (subfield_generated qb {},qb)
                                              I)
                                     ==> u (ring_matrix_trace a (rho s)) =
                                         u' (ring_matrix_trace a (rho s)))
                                ==> u = u')
                        ==> ?x:num->(Y->Y)#T.
                              (!i. i < rr ==> x i IN ring_kernel (a,k) pa) /\
                              IMAGE (powser_extend (l,a)
                                       (ring_kernel (a,k) pa) ha x)
                                    (ring_carrier
                                      (powser_ring l {i:num | i < rr})) =
                              ring_carrier a) /\
        (!n. 1 <= n
             ==> ?Q. tw_set qb k r Sg p n Q /\ CARD Q = rr /\
                     DISJOINT Q sp /\
                     !(a:((Y->Y)#(((L->bool)#(L->bool))#T)) ring) ha pa rho.
                        residue_map (a,k) pa /\ finite_algebra (l,a) ha /\
                        (!c. c IN ring_carrier l ==> pa(ha c) = pl c) /\
                        ml_lift_type qb (k,r) p (Smin,Q,{},zl,0) (a,pa)
                          rho /\
                        (!u u'. u IN EXTENSIONAL (ring_carrier a) /\
                                u' IN EXTENSIONAL (ring_carrier a) /\
                                ring_homomorphism (a,dual_numbers_ring k) u /\
                                ring_homomorphism
                                  (a,dual_numbers_ring k) u' /\
                                (!y. y IN ring_carrier l
                                     ==> u (ha y) = u' (ha y)) /\
                                (!s. s IN group_carrier
                                           (galois_group
                                              (subfield_generated qb {},qb)
                                              I)
                                     ==> u (ring_matrix_trace a (rho s)) =
                                         u' (ring_matrix_trace a (rho s)))
                                ==> u = u')
                        ==> ?x:num->(Y->Y)#(((L->bool)#(L->bool))#T).
                              (!i. i < rr ==> x i IN ring_kernel (a,k) pa) /\
                              IMAGE (powser_extend (l,a)
                                       (ring_kernel (a,k) pa) ha x)
                                    (ring_carrier
                                      (powser_ring l {i:num | i < rr})) =
                              ring_carrier a) /\
        (!n Q. 1 <= n /\ tw_set qb k r Sg p n Q /\ DISJOINT Q sp
               ==> ?(TQ:(Y->Y) ring) hQ pQ rhoQ (MQ:Y group) dq kq lam0.
                     ml_tw_datum qb (k,r) p (Smin,zl,0) (l,pl)
                       (ThI ni,hTI ni) (rT ni) (MoI ni,eTI ni) n Q
                       (TQ,hQ,pQ) rhoQ MQ (dq,kq) lam0) /\
        (!ki. ki <= ni
              ==> ml_hecke_datum qb (k,r) p
                    (Smin,{qi j | j | ki <= j /\ j < ni},{},zl,0) (l,pl)
                    (ThI ki,hTI ki,pTI ki) (rT ki) (FrI ki)
                    (MoI ki,eTI ki)) /\
        (!ki. ki < ni
              ==> ml_hecke_point k (l,pl) (ThI ki,hTI ki,pTI ki)
                    (MoI ki,eTI ki) (BI ki) (piTI ki) /\
                  ml_hecke_pairing k (l,pl)
                    (ThI (SUC ki),hTI (SUC ki),pTI (SUC ki))
                    (MoI (SUC ki),eTI (SUC ki)) (BI (SUC ki))
                    (piTI (SUC ki)) /\
                  (!f. f IN group_carrier
                             (decomposition_group
                                (subfield_generated qb {},qb) I
                                (M (qi ki) INTER
                                 ring_carrier (ring_of_integers qb))) /\
                       (!x. x IN ring_carrier (ring_of_integers qb)
                            ==> ring_sub qb (f x) (ring_pow qb x (qi ki)) IN
                                M (qi ki))
                       ==> ml_rung_link l
                             (ThI (SUC ki),hTI (SUC ki),piTI (SUC ki))
                             (MoI (SUC ki),eTI (SUC ki)) (BI (SUC ki))
                             (ThI ki,hTI ki,piTI ki) (MoI ki,eTI ki) (BI ki)
                             (imI ki) (jmI ki) (dlI ki)
                             (ring_mul l
                                (ring_sub l (ring_of_num l (qi ki))
                                   (ring_1 l))
                                (ring_sub l
                                   (ring_pow l
                                      (ring_matrix_trace l
                                         (ring_matrix_map (piTI (SUC ki))
                                            (rT (SUC ki) f))) 2)
                                   (ring_pow l
                                      (ring_add l (ring_of_num l (qi ki))
                                         (ring_1 l)) 2)))) /\
                  (!gg. gg IN group_carrier
                               (galois_group (subfield_generated qb {},qb)
                                  I)
                        ==> ring_matrix_trace l
                              (ring_matrix_map (piTI ki) (rT ki gg)) =
                            ring_matrix_trace l
                              (ring_matrix_map (piTI (SUC ki))
                                 (rT (SUC ki) gg)))) /\
        (((!j. j < nl
               ==> prime (tl j) /\ ~(tl j = p) /\ ~(tl j IN Smin) /\
                   (!i. i < ni ==> ~(tl j = qi i))) /\
          (!i j. i < j /\ j < nl ==> ~(tl i = tl j))) /\
         (!j. j < nl
              ==> !f. f IN group_carrier
                             (decomposition_group
                                (subfield_generated qb {},qb) I
                                (M (tl j) INTER
                                 ring_carrier (ring_of_integers qb))) /\
                      (!x. x IN ring_carrier (ring_of_integers qb)
                           ==> ring_sub qb (f x) (ring_pow qb x (tl j)) IN
                               M (tl j))
                      ==> ~(ring_matrix_det k (r f) =
                            ring_mul k (zl (tl j)) (zl (tl j))))) /\
        (ring_isomorphism (ThI 0,ThL nl) sJ /\
         (!c. c IN ring_carrier l ==> hTL nl c = sJ (hTI 0 c)) /\
         (!a. a IN ring_carrier (ThI 0) ==> pTL nl (sJ a) = pTI 0 a) /\
         (!f. f IN group_carrier
                    (galois_group (subfield_generated qb {},qb) I)
              ==> rL nl f = ring_matrix_map sJ (rT 0 f)) /\
         MoL nl = MoI 0 /\
         (!a x. a IN ring_carrier (ThI 0) /\ x IN group_carrier (MoI 0)
                ==> eTL nl (sJ a) x = eTI 0 a x)) /\
        (!jx. jx < nl
              ==> ml_hecke_datum qb (k,r) p
                    (Smin,{qi j | j | j < ni},
                     {tl j | j | jx <= j /\ j < nl},zl,0) (l,pl)
                    (ThL jx,hTL jx,pTL jx) (rL jx) (FrL jx)
                    (MoL jx,eTL jx)) /\
        (!jx. jx < nl
              ==> ml_hecke_point k (l,pl) (ThL jx,hTL jx,pTL jx)
                    (MoL jx,eTL jx) (BL jx) (piTL jx) /\
                  ml_hecke_pairing k (l,pl)
                    (ThL (SUC jx),hTL (SUC jx),pTL (SUC jx))
                    (MoL (SUC jx),eTL (SUC jx)) (BL (SUC jx))
                    (piTL (SUC jx)) /\
                  (alL jx IN ring_carrier l /\ pl (alL jx) = zl (tl jx)) /\
                  (!f. f IN group_carrier
                             (decomposition_group
                                (subfield_generated qb {},qb) I
                                (M (tl jx) INTER
                                 ring_carrier (ring_of_integers qb))) /\
                       (!x. x IN ring_carrier (ring_of_integers qb)
                            ==> ring_sub qb (f x) (ring_pow qb x (tl jx)) IN
                                M (tl jx))
                       ==> ring_add l
                             (ring_sub l (ring_pow l (alL jx) 2)
                                (ring_mul l
                                   (ring_matrix_trace l
                                      (ring_matrix_map (piTL (SUC jx))
                                         (rL (SUC jx) f)))
                                   (alL jx)))
                             (ring_of_num l (tl jx)) = ring_0 l) /\
                  ml_rung_link l
                    (ThL (SUC jx),hTL (SUC jx),piTL (SUC jx))
                    (MoL (SUC jx),eTL (SUC jx)) (BL (SUC jx))
                    (ThL jx,hTL jx,piTL jx) (MoL jx,eTL jx) (BL jx)
                    (ioL jx) (joL jx) (dlL jx)
                    (ring_sub l (ring_pow l (alL jx) 2) (ring_1 l)) /\
                  (!gg. gg IN group_carrier
                               (galois_group (subfield_generated qb {},qb)
                                  I)
                        ==> ring_matrix_trace l
                              (ring_matrix_map (piTL jx) (rL jx gg)) =
                            ring_matrix_trace l
                              (ring_matrix_map (piTL (SUC jx))
                                 (rL (SUC jx) gg)))) /\
        ml_hecke_pairing k (l,pl) (ThL 0,hTL 0,pTL 0) (MoL 0,eTL 0) (BL 0)
          (piTL 0) /\
        (ml_hecke_datum qb (k,r) p
           (Smin,{qi j | j | j < ni},{tl j | j | j < nl},zl,2) (l,pl)
           (Tho,hTo,pTo) rTo Fro (Moo,eTo) /\
         ml_hecke_point k (l,pl) (Tho,hTo,pTo) (Moo,eTo) Bo piTo) /\
        ml_rung_link l (ThL 0,hTL 0,piTL 0) (MoL 0,eTL 0) (BL 0)
          (Tho,hTo,piTo) (Moo,eTo) Bo im jm dl
          (ring_sub l (ring_pow l alpha 2) (ring_1 l)) /\
        (!gg. gg IN group_carrier
                     (galois_group (subfield_generated qb {},qb) I)
              ==> ring_matrix_trace l (ring_matrix_map piTo (rTo gg)) =
                  ring_matrix_trace l
                    (ring_matrix_map (piTL 0) (rL 0 gg))) /\
        ring_matrix l P0 /\
        ring_unit l (ring_matrix_det l P0) /\
        (!s. s IN group_carrier
                    (decomposition_group (subfield_generated qb {},qb) I
                       (M p INTER ring_carrier (ring_of_integers qb)))
             ==> ring_matrix_vector_mul l (ring_matrix_map piTo (rTo s))
                   (lambda i. P0$i$1) IN
                 ring_vector_line l (lambda i. P0$i$1)) /\
        (!s x. s IN group_carrier
                      (inertia_group (subfield_generated qb {},qb) I
                         (ring_of_integers qb)
                         (M p INTER ring_carrier (ring_of_integers qb))) /\
               ring_vector l x
               ==> ((lambda i. ring_sub l
                       (ring_matrix_vector_mul l
                          (ring_matrix_map piTo (rTo s)) x$i)
                       (x$i)):L^2) IN
                   ring_vector_line l (lambda i. P0$i$1)) /\
        sg IN group_carrier
                (decomposition_group (subfield_generated qb {},qb) I
                   (M p INTER ring_carrier (ring_of_integers qb))) /\
        alpha IN ring_carrier l /\
        (!x. ring_vector l x
             ==> ((lambda i. ring_sub l
                     (ring_matrix_vector_mul l
                        (ring_matrix_map piTo (rTo sg)) x$i)
                     (ring_mul l alpha (x$i))):L^2) IN
                 ring_vector_line l (lambda i. P0$i$1))
        ==> (?b. FINITE b /\ module_basis Tho (Moo,eTo) b) /\
            (!rw. ml_lift_type qb (k,r) p
                    (Smin,{qi j | j | j < ni},{tl j | j | j < nl},zl,2)
                    (l,pl) rw
                  ==> ?x. ring_homomorphism (Tho,l) x /\
                          (!c. c IN ring_carrier l ==> x (hTo c) = c) /\
                          (!f. f IN group_carrier
                                     (galois_group
                                        (subfield_generated qb {},qb) I)
                               ==> ring_matrix_trace l
                                     (ring_matrix_map x (rTo f)) =
                                   ring_matrix_trace l (rw f)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mlxb_label_conjuncts
   ["frame"; "coeff"; "places"; "primesI"; "ssp"; "gen1"; "gen2"; "t3h";
    "datI"; "rungI"; "primesL"; "junc"; "datL"; "rungL"; "pair0"; "ordlev";
    "lnko"; "trco"; "locp"]) THEN
  LABEL_TAC "cp01" (ARITH_RULE `0 = 0 \/ 0 = 1`) THEN
  LABEL_TAC "cpc" (ARITH_RULE `0 = 0 \/ 0 = 1 \/ 0 = 2`) THEN
  ml_rt2_chains_tac `0` `:(L->bool)#(L->bool)` "gen2" THEN
  USE_THEN "dT" (X_CHOOSE_THEN `Fr1:(A->A)->bool` (fun th ->
    USE_THEN "pair0" (fun pr -> LABEL_TAC "low" (CONJ th pr)))) THEN
  ml_rt2_mp (INST [`0`,`jx:num`] (SPEC_ALL ML_RT2_LINES))
    ["frame"; "places"; "primesL"]
    (fun th -> LABEL_TAC "lines"
      (SUBS [ISPECL [`tl:num->num`; `nl:num`] ML_RT2_INDEX_SET_ZERO] th)) THEN
  USE_THEN "places" (fun th -> USE_THEN "pp" (fun pp ->
    LABEL_TAC "plp" (MATCH_MP th pp))) THEN
  ml_rt2_mp
    (ISPECL
      [`Bo:W->W->L`; `(BL:num->X->X->L) 0`; `Fro:(A->A)->bool`;
       `Fr1:(A->A)->bool`; `Moo:W group`; `(MoL:num->X group) 0`;
       `(M:num->A->bool) p`; `P0:L^2^2`; `Smin:num->bool`; `Tho:U ring`;
       `(ThL:num->Z ring) 0`; `(Vq:num->A->bool) p`; `alpha:L`; `dl:Z`;
       `eTo:U->W->W`; `(eTL:num->Z->X->X) 0`; `hTo:L->U`;
       `(hTL:num->L->Z) 0`; `im:X->W`; `{(qi:num->num) j | j | j < ni}`;
       `jm:W->X`; `k:K ring`; `l:L ring`;
       `{(tl:num->num) j | j | j < nl}`; `p:num`; `pTo:U->K`;
       `(pTL:num->Z->K) 0`; `piTo:U->L`; `(piTL:num->Z->L) 0`; `pl:L->K`;
       `qb:A ring`; `r:(A->A)->K^2^2`; `rTo:(A->A)->U^2^2`;
       `(rL:num->(A->A)->Z^2^2) 0`; `sg:A->A`; `zl:num->K`]
      (INST_TYPE [`:L`,`:B`] ML_RT_RUNG_P))
    ["frame"; "coeff"; "lines"; "plp"; "low"; "ordlev"; "lnko"; "trco";
     "locp"; "tD"]
    (LABEL_TAC "tO") THEN
  ml_rt2_point_tac "tO");;

the_interface := ml_rt_top_saved_interface;;
type_invention_error := ml_rt_top_saved_tie;;
