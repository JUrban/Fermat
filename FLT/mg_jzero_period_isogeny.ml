(* ========================================================================= *)
(* The Tate module of J_0(N) and the period lattice of the cusp forms of     *)
(* weight 2 of Gamma_0(N), up to a power of p.                               *)
(*                                                                           *)
(* For k algebraically closed and algebraic over the rationals, N <> 0 and   *)
(* p a prime (JZERO_TATE_MODULE_PERIOD_LATTICE_ISOGENY): there are a map e   *)
(* and a number m such that e is a homomorphism of modules over the p-adic   *)
(* integers from the Tate module of J_0(N) at p to the base change X to the  *)
(* p-adic integers of the lattice of the periods of the cusp forms of weight *)
(* 2 of Gamma_0(N) (gamma0_period_lattice_group N), e is injective, p^m X    *)
(* lies in the image of e, and e carries the action of an element t of       *)
(* hecke_alg on the Tate module to the base change of the lattice map of     *)
(* gamma0_hecke_proj N t.                                                    *)
(*                                                                           *)
(* The proof compares the two sides inside the rational Tate module V, a     *)
(* module over the p-adic numbers. With TT the Hecke algebra of the cusp     *)
(* forms (gamma0_hecke_algebra N {}) and bT a finite basis of TT over the    *)
(* integers:                                                                 *)
(* 1. V is a module over TT, an element s acting as any t of hecke_alg with  *)
(*    gamma0_hecke_proj N t = s (the relations of the cusp forms hold on     *)
(*    J_0(N): CJ1_HREL of FLT/mg_jzero_heckehom.ml).                         *)
(* 2. There are b0, b1 in V such that the vectors s b0, s b1 (s in bT) span  *)
(*    V over the p-adic numbers and are independent                          *)
(*    (JZERO_RATIONAL_TATE_MODULE_HECKE_COORDINATES): V has a basis of two   *)
(*    elements over its rational Hecke algebra (FLT/                         *)
(*    mg_jzero_ranktwo.ml), every element of that algebra is a combination   *)
(*    of the operators of bT, and these are independent (FLT/                *)
(*    mg_jzero_lindep.ml, with the faithfulness of FLT/                      *)
(*    mg_jzero_heckefaith.ml). Where J_0(N) is trivial, TT is the zero ring. *)
(* 3. The lattice has elements v, w and a number d <> 0 such that d x is     *)
(*    s v + t w with unique s, t in TT for every x (FLT/                     *)
(*    modcurve_periodlatticefree.ml); x |-> (s b0 + t b1) / d is a           *)
(*    homomorphism of TT-modules from the lattice to V, and it extends to a  *)
(*    homomorphism k of modules over the p-adic integers from X to V.        *)
(* 4. k is injective; a power of p carries the Tate module into k X and      *)
(*    another one carries k X into the Tate module (both have finite bases); *)
(*    e x is the element of X with k (e x) = p^m x.                          *)
(*                                                                           *)
(* General lemmas (no modular curves):                                       *)
(* MODULE_QUASI_INVERSE_COMMON_TARGET, MODULE_SPAN_SCALED_IMAGE,             *)
(* MODULE_HOMOMORPHISM_PAIR_MULTIPLE,                                        *)
(* OPERATOR_SUBALGEBRA_BASIS_PAIR_COORDINATES.                               *)
(*                                                                           *)
(* No new definitions. Numeral priority: num, pinned after the needs; the    *)
(* interface and the flag type_invention_error are restored at the end.      *)
(* ========================================================================= *)

let mg_jzero_period_isogeny_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_rb_jzero.ml";;
type_invention_error := false;;
needs "FLT/modcurve_periodlatticefree.ml";;
type_invention_error := false;;
needs "FLT/mg_jzero_heckehom.ml";;
type_invention_error := false;;
needs "FLT/mg_jzero_heckefaith.ml";;
type_invention_error := false;;
needs "FLT/mg_jzero_lindep.ml";;
type_invention_error := false;;
needs "FLT/mg_tate_in_rational.ml";;
type_invention_error := false;;
needs "FLT/mg_trivial_tate.ml";;
type_invention_error := false;;
needs "FLT/mg_tate_hecke_torsion.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_lift_bundle1.ml";;
needs "FLT/module_scalars_lemmas.ml";;

let mg_jzero_period_isogeny_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* A quasi-inverse into a common module. Let j : T -> V and k : X -> V be    *)
(* injective homomorphisms of modules over a ring, c and c' scalars such     *)
(* that c y = 0 only for y = 0 in V, every c j(x) a value of k and every c'  *)
(* k(z) a value of j. Then the map e with k (e x) = c j(x) is an injective   *)
(* homomorphism T -> X whose image holds (c c') X, and it intertwines        *)
(* operators that j and k intertwine with one operator of V that commutes    *)
(* with c.                                                                   *)
(* ========================================================================= *)

let MODULE_QUASI_INVERSE_COMMON_TARGET = prove
 (`!(r:A ring) (Tg:B group) (eT:A->B->B) (Xg:C group) (eX:A->C->C)
    (Vg:D group) (eV:A->D->D) (j:B->D) (k:C->D) c c'.
        module r (Tg,eT) /\ module r (Xg,eX) /\ module r (Vg,eV) /\
        c IN ring_carrier r /\ c' IN ring_carrier r /\
        module_homomorphism r ((Tg,eT),(Vg,eV)) j /\
        module_homomorphism r ((Xg,eX),(Vg,eV)) k /\
        (!x. x IN group_carrier Tg /\ j x = group_id Vg
             ==> x = group_id Tg) /\
        (!z. z IN group_carrier Xg /\ k z = group_id Vg
             ==> z = group_id Xg) /\
        (!y. y IN group_carrier Vg /\ eV c y = group_id Vg
             ==> y = group_id Vg) /\
        (!x. x IN group_carrier Tg
             ==> ?z. z IN group_carrier Xg /\ k z = eV c (j x)) /\
        (!z. z IN group_carrier Xg
             ==> ?x. x IN group_carrier Tg /\ j x = eV c' (k z))
        ==> ?e. module_homomorphism r ((Tg,eT),(Xg,eX)) e /\
                (!x. x IN group_carrier Tg ==> k (e x) = eV c (j x)) /\
                (!x. x IN group_carrier Tg /\ e x = group_id Xg
                     ==> x = group_id Tg) /\
                (!z. z IN group_carrier Xg
                     ==> ?x. x IN group_carrier Tg /\
                             e x = eX (ring_mul r c c') z) /\
                (!(u:B->B) (u':C->C) (uv:D->D).
                    (!x. x IN group_carrier Tg
                         ==> u x IN group_carrier Tg /\ j (u x) = uv (j x)) /\
                    (!z. z IN group_carrier Xg
                         ==> u' z IN group_carrier Xg /\
                             k (u' z) = uv (k z)) /\
                    (!y. y IN group_carrier Vg ==> uv (eV c y) = eV c (uv y))
                    ==> !x. x IN group_carrier Tg ==> e (u x) = u' (e x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mt") (CONJUNCTS_THEN2
   (LABEL_TAC "mx") (CONJUNCTS_THEN2 (LABEL_TAC "mv") (CONJUNCTS_THEN2
    (LABEL_TAC "cc") (CONJUNCTS_THEN2 (LABEL_TAC "cc'") (CONJUNCTS_THEN2
     (LABEL_TAC "jh") (CONJUNCTS_THEN2 (LABEL_TAC "kh") (CONJUNCTS_THEN2
      (LABEL_TAC "jinj") (CONJUNCTS_THEN2 (LABEL_TAC "kinj")
       (CONJUNCTS_THEN2 (LABEL_TAC "tf") (CONJUNCTS_THEN2
        (LABEL_TAC "cof") (LABEL_TAC "cof'")))))))))))) THEN
  (* the rules of j and k *)
  USE_THEN "jh" (fun th ->
    LABEL_TAC "jg" (CONJUNCT1(REWRITE_RULE[module_homomorphism] th)) THEN
    LABEL_TAC "js" (CONJUNCT2(REWRITE_RULE[module_homomorphism] th))) THEN
  USE_THEN "kh" (fun th ->
    LABEL_TAC "kg" (CONJUNCT1(REWRITE_RULE[module_homomorphism] th)) THEN
    LABEL_TAC "ks" (CONJUNCT2(REWRITE_RULE[module_homomorphism] th))) THEN
  USE_THEN "jg" (fun th ->
    let t = REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] th in
    LABEL_TAC "jc" (CONJUNCT1 t) THEN
    LABEL_TAC "jm" (CONJUNCT2(CONJUNCT2(CONJUNCT2 t)))) THEN
  USE_THEN "kg" (fun th ->
    let t = REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] th in
    LABEL_TAC "kc" (CONJUNCT1 t) THEN
    LABEL_TAC "k1" (CONJUNCT1(CONJUNCT2 t)) THEN
    LABEL_TAC "km" (CONJUNCT2(CONJUNCT2(CONJUNCT2 t)))) THEN
  USE_THEN "mt" (LABEL_TAC "tsm" o MATCH_MP MODULE_SMUL) THEN
  USE_THEN "mx" (LABEL_TAC "xsm" o MATCH_MP MODULE_SMUL) THEN
  USE_THEN "mv" (LABEL_TAC "vsm" o MATCH_MP MODULE_SMUL) THEN
  USE_THEN "mv" (LABEL_TAC "vmm" o GSYM o MATCH_MP MODULE_MUL_SMUL) THEN
  USE_THEN "mv" (LABEL_TAC "vdm" o MATCH_MP MODULE_SMUL_MUL) THEN
  (* k is injective on the carrier *)
  SUBGOAL_THEN
   `!z z'. z IN group_carrier Xg /\ z' IN group_carrier Xg /\
           (k:C->D) z = k z' ==> z = z'`
  (LABEL_TAC "kq") THENL
   [SUBGOAL_THEN `group_monomorphism (Xg:C group,Vg:D group) (k:C->D)`
    MP_TAC THENL
     [REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
       [USE_THEN "kg" ACCEPT_TAC; USE_THEN "kinj" ACCEPT_TAC];
      REWRITE_TAC[group_monomorphism] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  ABBREV_TAC
   `e = \x:B. @z:C. z IN group_carrier Xg /\
                    (k:C->D) z = (eV:A->D->D) c ((j:B->D) x)` THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier Tg
        ==> (e:B->C) x IN group_carrier Xg /\
            (k:C->D) (e x) = eV (c:A) ((j:B->D) x)`
  (LABEL_TAC "es") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN EXPAND_TAC "e" THEN
    REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
    USE_THEN "cof" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier Tg ==> (e:B->C) x IN group_carrier Xg) /\
    (!x. x IN group_carrier Tg
         ==> (k:C->D) (e x) = eV (c:A) ((j:B->D) x))`
  (CONJUNCTS_THEN2 (LABEL_TAC "ec") (LABEL_TAC "ek")) THENL
   [CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "es" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `e:B->C` THEN
  REPEAT CONJ_TAC THENL
   [(* e is a homomorphism of modules *)
    REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "ec" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "x") (LABEL_TAC "y")) THEN
      USE_THEN "kq" MATCH_MP_TAC THEN
      SUBGOAL_THEN `group_mul Tg (x:B) y IN group_carrier Tg`
      (LABEL_TAC "xy") THENL
       [MG_LSIMP_TAC ["x"; "y"] [GROUP_MUL]; ALL_TAC] THEN
      MG_LSIMP_TAC ["x"; "y"; "xy"; "ec"; "ek"; "jc"; "jm"; "km"; "vdm";
                    "cc"] [GROUP_MUL];
      MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a") (LABEL_TAC "x")) THEN
      USE_THEN "kq" MATCH_MP_TAC THEN
      MG_LSIMP_TAC ["a"; "x"; "ec"; "ek"; "jc"; "js"; "ks"; "tsm"; "xsm";
                    "vmm"; "cc"] [] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_REWRITE_TAC[]];
    (* its rule *)
    USE_THEN "ek" ACCEPT_TAC;
    (* e is injective *)
    X_GEN_TAC `x:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "x") (LABEL_TAC "e0")) THEN
    USE_THEN "jinj" MATCH_MP_TAC THEN
    CONJ_TAC THENL [USE_THEN "x" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "tf" MATCH_MP_TAC THEN
    CONJ_TAC THENL [MG_LSIMP_TAC ["x"; "jc"] []; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(k:C->D) ((e:B->C) x)` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "ek" MATCH_MP_TAC THEN
      USE_THEN "x" ACCEPT_TAC;
      USE_THEN "e0" SUBST1_TAC THEN USE_THEN "k1" ACCEPT_TAC];
    (* the image of e holds (c c') X *)
    X_GEN_TAC `z:C` THEN DISCH_THEN(LABEL_TAC "z") THEN
    USE_THEN "cof'" (MP_TAC o SPEC `z:C`) THEN
    ANTS_TAC THENL [USE_THEN "z" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B`
     (CONJUNCTS_THEN2 (LABEL_TAC "x") (LABEL_TAC "jx"))) THEN
    EXISTS_TAC `x:B` THEN
    CONJ_TAC THENL [USE_THEN "x" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "kq" MATCH_MP_TAC THEN
    SUBGOAL_THEN `ring_mul r (c:A) c' IN ring_carrier r`
    (LABEL_TAC "ccc") THENL
     [MG_LSIMP_TAC ["cc"; "cc'"] [RING_MUL]; ALL_TAC] THEN
    MG_LSIMP_TAC ["z"; "x"; "jx"; "ccc"; "cc"; "cc'"; "ec"; "ek"; "kc";
                  "ks"; "xsm"; "vmm"] [];
    (* e intertwines *)
    MAP_EVERY X_GEN_TAC [`u:B->B`; `u':C->C`; `uv:D->D`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uj") (CONJUNCTS_THEN2
     (LABEL_TAC "uk") (LABEL_TAC "uc"))) THEN
    X_GEN_TAC `x:B` THEN DISCH_THEN(LABEL_TAC "x") THEN
    USE_THEN "kq" MATCH_MP_TAC THEN
    MG_LSIMP_TAC ["x"; "uj"; "uk"; "uc"; "ec"; "ek"; "jc"] []]);;

(* ========================================================================= *)
(* If c f(x) is a value of the homomorphism j for every x of a spanning set, *)
(* then for every x of the module (f : M -> V and j : M' -> V homomorphisms  *)
(* of modules, c a scalar).                                                  *)
(* ========================================================================= *)

let MODULE_SPAN_SCALED_IMAGE = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (H:C group) (e':A->C->C)
    (Vg:D group) (eV:A->D->D) (f:B->D) (j:C->D) c sp.
        module r (G,e) /\ module r (H,e') /\ module r (Vg,eV) /\
        c IN ring_carrier r /\
        module_homomorphism r ((G,e),(Vg,eV)) f /\
        module_homomorphism r ((H,e'),(Vg,eV)) j /\
        module_span r (G,e) sp = group_carrier G /\
        (!x. x IN sp /\ x IN group_carrier G
             ==> ?x'. x' IN group_carrier H /\ j x' = eV c (f x))
        ==> !x. x IN group_carrier G
                ==> ?x'. x' IN group_carrier H /\ j x' = eV c (f x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mg") (CONJUNCTS_THEN2
   (LABEL_TAC "mh") (CONJUNCTS_THEN2 (LABEL_TAC "mv") (CONJUNCTS_THEN2
    (LABEL_TAC "cc") (CONJUNCTS_THEN2 (LABEL_TAC "fh") (CONJUNCTS_THEN2
     (LABEL_TAC "jh") (CONJUNCTS_THEN2 (LABEL_TAC "sp")
      (LABEL_TAC "gen")))))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `e':A->C->C`; `Vg:D group`;
                 `eV:A->D->D`; `j:C->D`] SUBMODULE_GROUP_IMAGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "s1")] THEN
  MP_TAC(ISPECL [`r:A ring`; `Vg:D group`; `eV:A->D->D`; `c:A`;
                 `group_image (H:C group,Vg:D group) (j:C->D)`]
    SUBMODULE_SMUL_PREIMAGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "s2")] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `Vg:D group`;
                 `eV:A->D->D`; `f:B->D`;
                 `{y | y IN group_carrier Vg /\
                       (eV:A->D->D) c y IN
                       group_image (H:C group,Vg:D group) (j:C->D)}`]
    SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "s3")] THEN
  USE_THEN "s3" (MP_TAC o SPEC `sp:B->bool` o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] MODULE_SPAN_MINIMAL)) THEN
  USE_THEN "sp" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; group_image; IN_IMAGE] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "x") (LABEL_TAC "xs")) THEN
    USE_THEN "x" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [USE_THEN "fh" (MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "x" ACCEPT_TAC;
      USE_THEN "gen" (MP_TAC o SPEC `x:B`) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; MESON_TAC[]]];
    DISCH_THEN(fun th -> X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MP_TAC(SPEC `x:B` th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ========================================================================= *)
(* A module G in which d x is a combination s v + t w of two elements v, w   *)
(* for every x, the coefficients being unique. For any two elements b0, b1   *)
(* of a module H there is a homomorphism of modules f : G -> H with f x = s  *)
(* b0 + t b1 whenever                                                        *)
(* d x = s v + t w; so f (s v) = d (s b0) and f (s w) = d (s b1).            *)
(* ========================================================================= *)

let MODULE_HOMOMORPHISM_PAIR_MULTIPLE = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (H:C group) (e':A->C->C)
    (v:B) (w:B) (d:num) (b0:C) (b1:C).
        module r (G,e) /\ module r (H,e') /\
        v IN group_carrier G /\ w IN group_carrier G /\
        b0 IN group_carrier H /\ b1 IN group_carrier H /\
        (!x. x IN group_carrier G
             ==> ?s t. s IN ring_carrier r /\ t IN ring_carrier r /\
                       group_pow G x d = group_mul G (e s v) (e t w)) /\
        (!s t. s IN ring_carrier r /\ t IN ring_carrier r /\
               group_mul G (e s v) (e t w) = group_id G
               ==> s = ring_0 r /\ t = ring_0 r)
        ==> ?f. module_homomorphism r ((G,e),(H,e')) f /\
                (!x s t. x IN group_carrier G /\
                         s IN ring_carrier r /\ t IN ring_carrier r /\
                         group_pow G x d = group_mul G (e s v) (e t w)
                         ==> f x = group_mul H (e' s b0) (e' t b1)) /\
                (!s. s IN ring_carrier r
                     ==> f (e s v) = group_pow H (e' s b0) d) /\
                (!s. s IN ring_carrier r
                     ==> f (e s w) = group_pow H (e' s b1) d)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mg") (CONJUNCTS_THEN2
   (LABEL_TAC "mh") (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2
    (LABEL_TAC "w") (CONJUNCTS_THEN2 (LABEL_TAC "b0") (CONJUNCTS_THEN2
     (LABEL_TAC "b1") (CONJUNCTS_THEN2 (LABEL_TAC "gen")
      (LABEL_TAC "ker")))))))) THEN
  USE_THEN "mg" (LABEL_TAC "ag" o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  USE_THEN "mh" (LABEL_TAC "ah" o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  USE_THEN "mg" (LABEL_TAC "gsm" o MATCH_MP MODULE_SMUL) THEN
  USE_THEN "mg" (LABEL_TAC "gadd" o MATCH_MP MODULE_ADD_SMUL) THEN
  USE_THEN "mg" (LABEL_TAC "gmul" o MATCH_MP MODULE_MUL_SMUL) THEN
  USE_THEN "mg" (LABEL_TAC "gsub" o MATCH_MP MODULE_SUB_SMUL) THEN
  USE_THEN "mg" (LABEL_TAC "gdm" o MATCH_MP MODULE_SMUL_MUL) THEN
  USE_THEN "mg" (LABEL_TAC "gpow" o GSYM o MATCH_MP MODULE_SMUL_POW) THEN
  USE_THEN "mh" (LABEL_TAC "hsm" o MATCH_MP MODULE_SMUL) THEN
  USE_THEN "mh" (LABEL_TAC "hadd" o MATCH_MP MODULE_ADD_SMUL) THEN
  USE_THEN "mh" (LABEL_TAC "hmul" o MATCH_MP MODULE_MUL_SMUL) THEN
  USE_THEN "mh" (LABEL_TAC "hdm" o MATCH_MP MODULE_SMUL_MUL) THEN
  (* the coefficients are unique *)
  SUBGOAL_THEN
   `!s t s' t'.
        s IN ring_carrier r /\ t IN ring_carrier r /\
        s' IN ring_carrier r /\ t' IN ring_carrier r /\
        group_mul G ((e:A->B->B) s v) (e t w) =
        group_mul G (e s' v) (e t' w)
        ==> s = s' /\ t = t'`
  (LABEL_TAC "uq") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s") (CONJUNCTS_THEN2
     (LABEL_TAC "t") (CONJUNCTS_THEN2 (LABEL_TAC "s'") (CONJUNCTS_THEN2
      (LABEL_TAC "t'") (LABEL_TAC "eq"))))) THEN
    USE_THEN "ker" (MP_TAC o SPECL
     [`ring_sub r (s:A) s'`; `ring_sub r (t:A) t'`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MG_LSIMP_TAC ["s"; "s'"] [RING_SUB];
        MG_LSIMP_TAC ["t"; "t'"] [RING_SUB];
        MG_LSIMP_TAC ["s"; "t"; "s'"; "t'"; "v"; "w"; "gsub"] [] THEN
        MP_TAC(ISPECL
         [`G:B group`; `(e:A->B->B) s v`; `(e:A->B->B) s' v`;
          `(e:A->B->B) t w`; `(e:A->B->B) t' w`]
         ABELIAN_GROUP_MUL_DIV_DIV) THEN
        ANTS_TAC THENL
         [MG_LSIMP_TAC ["ag"; "s"; "t"; "s'"; "t'"; "v"; "w"; "gsm"] [];
          DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "eq" SUBST1_TAC THEN MATCH_MP_TAC GROUP_DIV_REFL THEN
        MG_LSIMP_TAC ["s'"; "t'"; "v"; "w"; "gsm"] [GROUP_MUL]];
      MG_LSIMP_TAC ["s"; "t"; "s'"; "t'"] [RING_SUB_EQ_0]];
    ALL_TAC] THEN
  ABBREV_TAC
   `f = \x:B. @y:C. ?s t:A.
            s IN ring_carrier r /\ t IN ring_carrier r /\
            group_pow G x d = group_mul G (e s (v:B)) (e t w) /\
            y = group_mul H (e' s (b0:C)) (e' t b1)` THEN
  SUBGOAL_THEN
   `!x s t. x IN group_carrier G /\
            s IN ring_carrier r /\ t IN ring_carrier r /\
            group_pow G x d = group_mul G ((e:A->B->B) s v) (e t w)
            ==> (f:B->C) x = group_mul H ((e':A->C->C) s b0) (e' t b1)`
  (LABEL_TAC "rule") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "x") (CONJUNCTS_THEN2
     (LABEL_TAC "s") (CONJUNCTS_THEN2 (LABEL_TAC "t") (LABEL_TAC "eq")))) THEN
    EXPAND_TAC "f" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `y:C` THEN REWRITE_TAC[] THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `s1:A` (X_CHOOSE_THEN `t1:A`
       (CONJUNCTS_THEN2 (LABEL_TAC "s1") (CONJUNCTS_THEN2 (LABEL_TAC "t1")
         (CONJUNCTS_THEN2 (LABEL_TAC "eq1") SUBST1_TAC))))) THEN
      USE_THEN "uq" (MP_TAC o SPECL [`s1:A`; `t1:A`; `s:A`; `t:A`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        USE_THEN "eq1" (SUBST1_TAC o SYM) THEN USE_THEN "eq" ACCEPT_TAC;
        DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN REFL_TAC];
      DISCH_THEN SUBST1_TAC THEN MAP_EVERY EXISTS_TAC [`s:A`; `t:A`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REFL_TAC];
    ALL_TAC] THEN
  (* the values at the multiples of v and of w *)
  SUBGOAL_THEN
   `(!s. s IN ring_carrier r
         ==> (f:B->C) ((e:A->B->B) s v) =
             group_pow H ((e':A->C->C) s b0) d) /\
    (!s. s IN ring_carrier r
         ==> (f:B->C) ((e:A->B->B) s w) =
             group_pow H ((e':A->C->C) s b1) d)`
  (LABEL_TAC "fvw") THENL
   [CONJ_TAC THEN X_GEN_TAC `s:A` THEN DISCH_THEN(LABEL_TAC "s") THENL
     [USE_THEN "rule" (MP_TAC o SPECL
       [`(e:A->B->B) s v`; `ring_mul r (ring_of_num r d) (s:A)`;
        `ring_0 r:A`]);
      USE_THEN "rule" (MP_TAC o SPECL
       [`(e:A->B->B) s w`; `ring_0 r:A`;
        `ring_mul r (ring_of_num r d) (s:A)`])] THEN
    (ANTS_TAC THENL
      [REPEAT CONJ_TAC THENL
        [MG_LSIMP_TAC ["s"; "v"; "w"; "gsm"] [];
         MG_LSIMP_TAC ["s"] [RING_MUL; RING_OF_NUM; RING_0];
         MG_LSIMP_TAC ["s"] [RING_MUL; RING_OF_NUM; RING_0];
         USE_THEN "mg" (fun th -> MG_LSIMP_TAC ["s"; "v"; "w"; "gsm"]
          [MATCH_MP MODULE_MUL_SMUL th; MATCH_MP MODULE_OF_NUM_SMUL th;
           MATCH_MP MODULE_0_SMUL th; RING_OF_NUM; GROUP_MUL_LID;
           GROUP_MUL_RID; GROUP_POW])];
       DISCH_THEN SUBST1_TAC THEN
       USE_THEN "mh" (fun th -> MG_LSIMP_TAC ["s"; "b0"; "b1"; "hsm"]
        [MATCH_MP MODULE_MUL_SMUL th; MATCH_MP MODULE_OF_NUM_SMUL th;
         MATCH_MP MODULE_0_SMUL th; RING_OF_NUM; GROUP_MUL_LID;
         GROUP_MUL_RID; GROUP_POW])]);
    ALL_TAC] THEN
  EXISTS_TAC `f:B->C` THEN
  REPEAT CONJ_TAC THENL
   [ALL_TAC;
    USE_THEN "rule" ACCEPT_TAC;
    USE_THEN "fvw" (ACCEPT_TAC o CONJUNCT1);
    USE_THEN "fvw" (ACCEPT_TAC o CONJUNCT2)] THEN
  (* the coefficients of x, and f x by the rule *)
  let COEFF_TAC x s t ls lt le =
    USE_THEN "gen" (MP_TAC o SPEC x) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN s (X_CHOOSE_THEN t
     (CONJUNCTS_THEN2 (LABEL_TAC ls) (CONJUNCTS_THEN2 (LABEL_TAC lt)
       (LABEL_TAC le))))) THEN
    USE_THEN "rule" (MP_TAC o SPECL [x; s; t]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] in
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_THEN(LABEL_TAC "x") THEN
    COEFF_TAC `x:B` `s:A` `t:A` "s" "t" "xe" THEN
    MG_LSIMP_TAC ["s"; "t"; "b0"; "b1"; "hsm"] [GROUP_MUL];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "x") (LABEL_TAC "y")) THEN
    COEFF_TAC `x:B` `s:A` `t:A` "s" "t" "xe" THEN
    COEFF_TAC `y:B` `s':A` `t':A` "s'" "t'" "ye" THEN
    USE_THEN "rule" (MP_TAC o SPECL
     [`group_mul G (x:B) y`; `ring_add r (s:A) s'`;
      `ring_add r (t:A) t'`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MG_LSIMP_TAC ["x"; "y"] [GROUP_MUL];
        MG_LSIMP_TAC ["s"; "s'"] [RING_ADD];
        MG_LSIMP_TAC ["t"; "t'"] [RING_ADD];
        MG_LSIMP_TAC ["x"; "y"; "ag"; "xe"; "ye"; "s"; "t"; "s'"; "t'";
                      "v"; "w"; "gadd"] [ABELIAN_GROUP_MUL_POW] THEN
        MATCH_MP_TAC ABELIAN_GROUP_MUL_MUL_SWAP THEN
        MG_LSIMP_TAC ["ag"; "s"; "t"; "s'"; "t'"; "v"; "w"; "gsm"] []];
      DISCH_THEN SUBST1_TAC] THEN
    MG_LSIMP_TAC ["s"; "t"; "s'"; "t'"; "b0"; "b1"; "hadd"] [] THEN
    MATCH_MP_TAC ABELIAN_GROUP_MUL_MUL_SWAP THEN
    MG_LSIMP_TAC ["ah"; "s"; "t"; "s'"; "t'"; "b0"; "b1"; "hsm"] [];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a") (LABEL_TAC "x")) THEN
    COEFF_TAC `x:B` `s:A` `t:A` "s" "t" "xe" THEN
    USE_THEN "rule" (MP_TAC o SPECL
     [`(e:A->B->B) a x`; `ring_mul r (a:A) s`; `ring_mul r (a:A) t`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MG_LSIMP_TAC ["a"; "x"; "gsm"] [];
        MG_LSIMP_TAC ["a"; "s"] [RING_MUL];
        MG_LSIMP_TAC ["a"; "t"] [RING_MUL];
        MG_LSIMP_TAC ["a"; "x"; "s"; "t"; "v"; "w"; "xe"; "gsm"; "gmul";
                      "gdm"; "gpow"] []];
      DISCH_THEN SUBST1_TAC] THEN
    MG_LSIMP_TAC ["a"; "s"; "t"; "b0"; "b1"; "hsm"; "hmul"; "hdm"] []]);;

(* ========================================================================= *)
(* Let {b0,b1} be a basis of a module V over the algebra of operators        *)
(* generated by a commuting family rr, every element of the algebra a        *)
(* combination of the operators rr (w k), k in a finite set, and these       *)
(* operators independent over the ring of scalars. Then the vectors          *)
(* rr (w k) b0, rr (w k) b1 span V over the scalars and are independent.     *)
(* ========================================================================= *)

let OPERATOR_SUBALGEBRA_BASIS_PAIR_COORDINATES = prove
 (`!(l:L ring) (Vg:B group) (e:L->B->B) (II:I->bool) (rr:I->B->B)
    (ks:K->bool) (w:K->I) (b0:B) (b1:B).
        (module l (Vg,e) /\
         (!i. i IN II ==> module_homomorphism l ((Vg,e),(Vg,e)) (rr i)) /\
         (!i i' x. i IN II /\ i' IN II /\ x IN group_carrier Vg
                   ==> rr i (rr i' x) = rr i' (rr i x))) /\
        FINITE ks /\ (!k. k IN ks ==> w k IN II) /\
        (!t. t IN ring_carrier
                    (cohcarrier_heckedata_op_subalgebra l (Vg,e) II rr)
             ==> ?q:K->L.
                   (!k. k IN ks ==> q k IN ring_carrier l) /\
                   !x. x IN group_carrier Vg
                       ==> t x =
                           group_sum Vg ks (\k. e (q k) (rr (w k) x))) /\
        (!c:K->L.
           (!k. k IN ks ==> c k IN ring_carrier l) /\
           (!x. x IN group_carrier Vg
                ==> group_sum Vg ks (\k. e (c k) (rr (w k) x)) =
                    group_id Vg)
           ==> !k. k IN ks ==> c k = ring_0 l) /\
        ~(b0 = b1) /\
        module_basis (cohcarrier_heckedata_op_subalgebra l (Vg,e) II rr)
                     (Vg,(\t y. t y)) {b0,b1}
        ==> b0 IN group_carrier Vg /\ b1 IN group_carrier Vg /\
            (!y. y IN group_carrier Vg
                 ==> ?a0 a1:K->L.
                       (!k. k IN ks
                            ==> a0 k IN ring_carrier l /\
                                a1 k IN ring_carrier l) /\
                       y = group_mul Vg
                            (group_sum Vg ks (\k. e (a0 k) (rr (w k) b0)))
                            (group_sum Vg ks (\k. e (a1 k) (rr (w k) b1)))) /\
            (!a0 a1:K->L.
               (!k. k IN ks
                    ==> a0 k IN ring_carrier l /\ a1 k IN ring_carrier l) /\
               group_mul Vg (group_sum Vg ks (\k. e (a0 k) (rr (w k) b0)))
                            (group_sum Vg ks (\k. e (a1 k) (rr (w k) b1))) =
               group_id Vg
               ==> !k. k IN ks ==> a0 k = ring_0 l /\ a1 k = ring_0 l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hy") (CONJUNCTS_THEN2
   (LABEL_TAC "fin") (CONJUNCTS_THEN2 (LABEL_TAC "wk") (CONJUNCTS_THEN2
    (LABEL_TAC "car") (CONJUNCTS_THEN2 (LABEL_TAC "oind") (CONJUNCTS_THEN2
     (LABEL_TAC "ne") (LABEL_TAC "bas"))))))) THEN
  USE_THEN "hy" (MP_TAC o MATCH_MP OPERATOR_SUBALGEBRA_FACTS) THEN
  ABBREV_TAC
   `Ra = cohcarrier_heckedata_op_subalgebra l (Vg:B group,e:L->B->B)
           (II:I->bool) (rr:I->B->B)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f1") (CONJUNCTS_THEN2
   (LABEL_TAC "f2") (CONJUNCTS_THEN2 (LABEL_TAC "f3") (CONJUNCTS_THEN2
    (LABEL_TAC "f4") (CONJUNCTS_THEN2 (LABEL_TAC "f5") (CONJUNCTS_THEN2
     (LABEL_TAC "f6") (CONJUNCTS_THEN2 (LABEL_TAC "f7") (CONJUNCTS_THEN2
      (LABEL_TAC "f8") (CONJUNCTS_THEN2 (LABEL_TAC "f9")
       (LABEL_TAC "f10")))))))))) THEN
  USE_THEN "hy" (LABEL_TAC "rh" o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!i x. i IN II /\ x IN group_carrier Vg
          ==> (rr:I->B->B) i x IN group_carrier Vg`
  (LABEL_TAC "rc") THENL
   [MAP_EVERY X_GEN_TAC [`i:I`; `x:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "i") (LABEL_TAC "x")) THEN
    MP_TAC(ISPECL
     [`l:L ring`; `(Vg:B group,e:L->B->B)`; `(Vg:B group,e:L->B->B)`;
      `(rr:I->B->B) i`] MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    REWRITE_TAC[FST] THEN ANTS_TAC THENL
     [USE_THEN "rh" MATCH_MP_TAC THEN USE_THEN "i" ACCEPT_TAC;
      DISCH_THEN MATCH_MP_TAC THEN USE_THEN "x" ACCEPT_TAC];
    ALL_TAC] THEN
  (* a combination of the rr (w k) is an element of the algebra *)
  SUBGOAL_THEN
   `!a:K->L.
        (!k. k IN ks ==> a k IN ring_carrier l)
        ==> ?t. t IN ring_carrier (Ra:(B->B)ring) /\
                !y. y IN group_carrier Vg
                    ==> t y =
                        group_sum Vg ks
                         (\k. (e:L->B->B) (a k) ((rr:I->B->B) (w k) y))`
  (LABEL_TAC "mem") THENL
   [X_GEN_TAC `a:K->L` THEN DISCH_THEN(LABEL_TAC "a") THEN
    EXISTS_TAC
     `ring_sum (Ra:(B->B)ring) ks
       (\k:K. ring_mul Ra
               (RESTRICTION (group_carrier Vg) ((e:L->B->B) (a k)))
               (RESTRICTION (group_carrier Vg) ((rr:I->B->B) (w k))))` THEN
    REWRITE_TAC[RING_SUM] THEN X_GEN_TAC `y:B` THEN
    DISCH_THEN(LABEL_TAC "y") THEN
    MP_TAC(ISPECL
     [`Ra:(B->B)ring`; `Vg:B group`; `\(t:B->B) (y:B). t y`; `ks:K->bool`;
      `\k:K. ring_mul (Ra:(B->B)ring)
               (RESTRICTION (group_carrier Vg) ((e:L->B->B) (a k)))
               (RESTRICTION (group_carrier Vg) ((rr:I->B->B) (w k)))`;
      `y:B`] MODULE_RING_SUM_SMUL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "f10" ACCEPT_TAC;
        USE_THEN "fin" ACCEPT_TAC;
        X_GEN_TAC `k:K` THEN DISCH_THEN(LABEL_TAC "k") THEN
        MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
         [USE_THEN "f8" MATCH_MP_TAC THEN USE_THEN "a" MATCH_MP_TAC THEN
          USE_THEN "k" ACCEPT_TAC;
          USE_THEN "f7" MATCH_MP_TAC THEN USE_THEN "wk" MATCH_MP_TAC THEN
          USE_THEN "k" ACCEPT_TAC];
        USE_THEN "y" ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `k:K` THEN
    DISCH_THEN(LABEL_TAC "k") THEN
    USE_THEN "f6" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `(rr:I->B->B) ((w:K->I) k) y IN group_carrier Vg`
    (LABEL_TAC "ry") THENL
     [USE_THEN "rc" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "wk" MATCH_MP_TAC THEN USE_THEN "k" ACCEPT_TAC;
        USE_THEN "y" ACCEPT_TAC];
      ALL_TAC] THEN
    MG_LSIMP_TAC ["y"; "ry"] [RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`Ra:(B->B)ring`; `Vg:B group`; `\(t:B->B) (y:B). t y`; `b0:B`; `b1:B`]
   MODULE_BASIS_PAIR_IMP_COORDINATES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b0") (CONJUNCTS_THEN2
   (LABEL_TAC "b1") (CONJUNCTS_THEN2 (LABEL_TAC "sp") (LABEL_TAC "ind")))) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "b0" ACCEPT_TAC;
    USE_THEN "b1" ACCEPT_TAC;
    (* the span *)
    X_GEN_TAC `y:B` THEN DISCH_THEN(LABEL_TAC "y") THEN
    USE_THEN "sp" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [USE_THEN "y" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t0:B->B` (X_CHOOSE_THEN `t1:B->B`
     (CONJUNCTS_THEN2 (LABEL_TAC "t0") (CONJUNCTS_THEN2 (LABEL_TAC "t1")
       SUBST1_TAC)))) THEN
    USE_THEN "car" (MP_TAC o SPEC `t0:B->B`) THEN
    ANTS_TAC THENL [USE_THEN "t0" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q0:K->L`
     (CONJUNCTS_THEN2 (LABEL_TAC "q0") (LABEL_TAC "v0"))) THEN
    USE_THEN "car" (MP_TAC o SPEC `t1:B->B`) THEN
    ANTS_TAC THENL [USE_THEN "t1" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q1:K->L`
     (CONJUNCTS_THEN2 (LABEL_TAC "q1") (LABEL_TAC "v1"))) THEN
    MAP_EVERY EXISTS_TAC [`q0:K->L`; `q1:K->L`] THEN CONJ_TAC THENL
     [X_GEN_TAC `k:K` THEN DISCH_THEN(LABEL_TAC "k") THEN
      MG_LSIMP_TAC ["k"; "q0"; "q1"] [];
      MG_LSIMP_TAC ["b0"; "b1"; "v0"; "v1"] []];
    (* the independence *)
    MAP_EVERY X_GEN_TAC [`a0:K->L`; `a1:K->L`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "aa") (LABEL_TAC "rel")) THEN
    SUBGOAL_THEN
     `(!k. k IN ks ==> (a0:K->L) k IN ring_carrier l) /\
      (!k. k IN ks ==> (a1:K->L) k IN ring_carrier l)`
    (CONJUNCTS_THEN2 (LABEL_TAC "a0") (LABEL_TAC "a1")) THENL
     [CONJ_TAC THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
      REMOVE_THEN "aa" (MP_TAC o SPEC `k:K`) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "mem" (MP_TAC o SPEC `a0:K->L`) THEN
    ANTS_TAC THENL [USE_THEN "a0" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t0:B->B`
     (CONJUNCTS_THEN2 (LABEL_TAC "t0") (LABEL_TAC "v0"))) THEN
    USE_THEN "mem" (MP_TAC o SPEC `a1:K->L`) THEN
    ANTS_TAC THENL [USE_THEN "a1" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t1:B->B`
     (CONJUNCTS_THEN2 (LABEL_TAC "t1") (LABEL_TAC "v1"))) THEN
    USE_THEN "ind" (MP_TAC o SPECL [`t0:B->B`; `t1:B->B`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "t0" ACCEPT_TAC;
        USE_THEN "t1" ACCEPT_TAC;
        MG_LSIMP_TAC ["b0"; "b1"; "v0"; "v1"; "rel"] []];
      ALL_TAC] THEN
    USE_THEN "f2" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "z0") (LABEL_TAC "z1")) THEN
    X_GEN_TAC `k:K` THEN DISCH_THEN(LABEL_TAC "k") THEN CONJ_TAC THENL
     [USE_THEN "oind" (MP_TAC o SPEC `a0:K->L`) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [USE_THEN "a0" ACCEPT_TAC; ALL_TAC] THEN
        X_GEN_TAC `x:B` THEN DISCH_THEN(LABEL_TAC "x") THEN
        USE_THEN "v0" (MP_TAC o SPEC `x:B`) THEN
        ANTS_TAC THENL
         [USE_THEN "x" ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
        USE_THEN "z0" SUBST1_TAC THEN MG_LSIMP_TAC ["x"] [RESTRICTION];
        DISCH_THEN MATCH_MP_TAC THEN USE_THEN "k" ACCEPT_TAC];
      USE_THEN "oind" (MP_TAC o SPEC `a1:K->L`) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [USE_THEN "a1" ACCEPT_TAC; ALL_TAC] THEN
        X_GEN_TAC `x:B` THEN DISCH_THEN(LABEL_TAC "x") THEN
        USE_THEN "v1" (MP_TAC o SPEC `x:B`) THEN
        ANTS_TAC THENL
         [USE_THEN "x" ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
        USE_THEN "z1" SUBST1_TAC THEN MG_LSIMP_TAC ["x"] [RESTRICTION];
        DISCH_THEN MATCH_MP_TAC THEN USE_THEN "k" ACCEPT_TAC]]]);;

(* ========================================================================= *)
(* J_0(N). Type abbreviations for this part (removed at the end): the        *)
(* classes of J_0(N) over k, the p-adic integers and numbers, the elements   *)
(* of the period lattice, of the Hecke algebra of the cusp forms, of         *)
(* hecke_alg, and of the base change of the lattice to the p-adic integers;  *)
(* the sequences of classes, the rational Tate module and that base change   *)
(* as modules.                                                               *)
(* ========================================================================= *)

new_type_abbrev("mgz_cl",
  `:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`);;
new_type_abbrev("mgz_zp",`:num->int->bool`);;
new_type_abbrev("mgz_qp",`:(num->int->bool)#(num->int->bool)->bool`);;
new_type_abbrev("mgz_la",`:(complex->complex)->complex`);;
new_type_abbrev("mgz_tt",`:(complex->complex)->complex->complex`);;
new_type_abbrev("mgz_ha",`:(num->num)->int`);;
new_type_abbrev("mgz_xt",
  `:((num->int->bool)#((complex->complex)->complex)->int)->bool`);;
new_type_abbrev("mgz_tv",`:num->mgz_cl`);;
new_type_abbrev("mgz_vq",`:(mgz_tv)group#(mgz_qp->mgz_tv->mgz_tv)`);;
new_type_abbrev("mgz_xm",`:(mgz_xt)group#(mgz_zp->mgz_xt->mgz_xt)`);;

(* ------------------------------------------------------------------------- *)
(* The rational Tate module of J_0(N) is a module over hecke_alg and, as the *)
(* relations of the cusp forms hold on J_0(N), over the Hecke algebra of the *)
(* cusp forms of weight 2 of Gamma_0(N): an element acts as any of its       *)
(* preimages under gamma0_hecke_proj N.                                      *)
(* ------------------------------------------------------------------------- *)

let JZERO_RATIONAL_TATE_MODULE_HECKE_MODULE = prove
 (`!(k:B ring) (h:real->B) N p.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p
        ==> abelian_group (jzero k h N) /\
            module (padic_number_field p)
                   (rational_tate_module (jzero k h N) p) /\
            module hecke_alg
             (FST(rational_tate_module (jzero k h N) p),
              rational_hecke_rep (hecke_module_bar k h N)) /\
            module (gamma0_hecke_algebra N {})
             (FST(rational_tate_module (jzero k h N) p),
              (\b. rational_hecke_rep (hecke_module_bar k h N)
                    (@a. a IN ring_carrier hecke_alg /\
                         gamma0_hecke_proj N a = b))) /\
            (!a y. a IN ring_carrier hecke_alg /\
                   y IN group_carrier
                         (FST(rational_tate_module (jzero k h N) p))
                   ==> rational_hecke_rep (hecke_module_bar k h N)
                        (@a'. a' IN ring_carrier hecke_alg /\
                              gamma0_hecke_proj N a' =
                              gamma0_hecke_proj N a) y =
                       rational_hecke_rep (hecke_module_bar k h N) a y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ac") (CONJUNCTS_THEN2
   (LABEL_TAC "ae") (CONJUNCTS_THEN2 (LABEL_TAC "n0") (LABEL_TAC "pp")))) THEN
  USE_THEN "ac" (LABEL_TAC "fk" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  USE_THEN "fk" (LABEL_TAC "mj" o SPECL [`h:real->B`; `N:num`] o
    MATCH_MP MODULE_HECKE_MODULE_BAR) THEN
  USE_THEN "mj" (LABEL_TAC "ag" o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL
   [`jzero (k:B ring) (h:real->B) N`; `p:num`;
    `hecke_module_bar (k:B ring) (h:real->B) N`]
   RATIONAL_HECKE_REP_ENDOMORPHISMS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mv") (CONJUNCTS_THEN2
   (LABEL_TAC "rh") (LABEL_TAC "rcm"))) THEN
  MP_TAC(ISPECL
   [`jzero (k:B ring) (h:real->B) N`; `p:num`;
    `hecke_module_bar (k:B ring) (h:real->B) N`]
   RATIONAL_HECKE_REP_CLAUSES) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2
   (LABEL_TAC "c2") (CONJUNCTS_THEN2 (LABEL_TAC "c3") (CONJUNCTS_THEN2
    (LABEL_TAC "c4") (LABEL_TAC "c5"))))) THEN
  SUBGOAL_THEN
   `module hecke_alg
     (FST(rational_tate_module (jzero (k:B ring) (h:real->B) N) p),
      rational_hecke_rep (hecke_module_bar k h N))`
  (LABEL_TAC "mhv") THENL
   [REWRITE_TAC[module_def] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "mv" (ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP_GEN);
      USE_THEN "c2" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC
       [`a:mgz_ha`; `x:num->mgz_cl`; `y:num->mgz_cl`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a") ASSUME_TAC) THEN
      USE_THEN "rh" (MP_TAC o SPEC `a:mgz_ha`) THEN
      ANTS_TAC THENL [USE_THEN "a" ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      REWRITE_TAC[group_homomorphism] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "c4" ACCEPT_TAC;
      USE_THEN "c5" ACCEPT_TAC;
      X_GEN_TAC `y:num->mgz_cl` THEN DISCH_TAC THEN
      REWRITE_TAC[rational_hecke_rep] THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
      REWRITE_TAC[] THEN
      USE_THEN "mj" (MATCH_MP_TAC o MATCH_MP MODULE_1_SMUL) THEN
      USE_THEN "c1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a y. a IN ring_carrier hecke_alg /\
          gamma0_hecke_proj N a = ring_0 (gamma0_hecke_algebra N {}) /\
          y IN group_carrier
                (FST(rational_tate_module (jzero (k:B ring) (h:real->B) N) p))
          ==> rational_hecke_rep (hecke_module_bar k h N) a y =
              group_id (FST(rational_tate_module (jzero k h N) p))`
  (LABEL_TAC "kill") THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[rational_hecke_rep; RATIONAL_TATE_MODULE_MUL_ID] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `a:mgz_ha`]
      CJ1_HREL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "c1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`hecke_alg`; `gamma0_hecke_algebra N {}`; `gamma0_hecke_proj N`;
    `FST(rational_tate_module (jzero (k:B ring) (h:real->B) N) p)`;
    `rational_hecke_rep (hecke_module_bar (k:B ring) (h:real->B) N)`]
   MODULE_RING_EPIMORPHISM_KILLED_DESCENT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ring_epimorphism; GAMMA0_HECKE_PROJ_HOMOMORPHISM;
                GAMMA0_HECKE_PROJ_IMAGE] THEN
    CONJ_TAC THENL
     [USE_THEN "mhv" ACCEPT_TAC; USE_THEN "kill" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lift")
   (LABEL_TAC "mtv" o CONJUNCT1)) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "ag" ACCEPT_TAC; USE_THEN "mv" ACCEPT_TAC;
    USE_THEN "mhv" ACCEPT_TAC; USE_THEN "mtv" ACCEPT_TAC;
    USE_THEN "lift" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* With bT a finite basis of the Hecke algebra of the cusp forms over the    *)
(* integers and lf s a preimage of s in hecke_alg: the operator of every t   *)
(* of hecke_alg on the rational Tate module is an integer combination of the *)
(* operators of the lf s, s in bT.                                           *)
(* ------------------------------------------------------------------------- *)

let JZERO_HECKE_REP_BASIS_COMBINATION = prove
 (`!(k:B ring) (h:real->B) N p (bT:mgz_tt->bool) (lf:mgz_tt->mgz_ha) t.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
        FINITE bT /\
        module_basis integer_ring
         (algebra_module (integer_ring,gamma0_hecke_algebra N {})
                         (ring_of_int (gamma0_hecke_algebra N {}))) bT /\
        (!s. s IN bT
             ==> lf s IN ring_carrier hecke_alg /\
                 gamma0_hecke_proj N (lf s) = s) /\
        t IN ring_carrier hecke_alg
        ==> ?q. (!s. s IN bT ==> q s IN ring_carrier(padic_number_field p)) /\
                !y. y IN group_carrier
                          (FST(rational_tate_module (jzero k h N) p))
                    ==> rational_hecke_rep (hecke_module_bar k h N) t y =
                        group_sum (FST(rational_tate_module (jzero k h N) p))
                         bT
                         (\s. SND(rational_tate_module (jzero k h N) p) (q s)
                               (rational_hecke_rep (hecke_module_bar k h N)
                                  (lf s) y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ac") (CONJUNCTS_THEN2
   (LABEL_TAC "ae") (CONJUNCTS_THEN2 (LABEL_TAC "n0") (CONJUNCTS_THEN2
    (LABEL_TAC "pp") (CONJUNCTS_THEN2 (LABEL_TAC "fin") (CONJUNCTS_THEN2
     (LABEL_TAC "bas") (CONJUNCTS_THEN2 (LABEL_TAC "lf")
      (LABEL_TAC "t")))))))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `p:num`]
    JZERO_RATIONAL_TATE_MODULE_HECKE_MODULE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `Vq = rational_tate_module (jzero (k:B ring) (h:real->B) N) p` THEN
  ABBREV_TAC
   `rr = rational_hecke_rep (hecke_module_bar (k:B ring) (h:real->B) N)` THEN
  ABBREV_TAC
   `ps = \b:mgz_tt. (rr:mgz_ha->(num->mgz_cl)->num->mgz_cl)
                    (@a. a IN ring_carrier hecke_alg /\
                         gamma0_hecke_proj N a = b)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ag") (CONJUNCTS_THEN2
   (LABEL_TAC "mv") (CONJUNCTS_THEN2 (LABEL_TAC "mhv") (CONJUNCTS_THEN2
    (LABEL_TAC "mtv") (LABEL_TAC "lift"))))) THEN
  SUBGOAL_THEN
   `module (padic_number_field p)
     (FST(Vq:(num->mgz_cl)group#(mgz_qp->(num->mgz_cl)->num->mgz_cl)),
      SND Vq)`
  (LABEL_TAC "mvp") THENL [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a y. a IN ring_carrier hecke_alg /\
          y IN group_carrier
                (FST(Vq:(num->mgz_cl)group#
                        (mgz_qp->(num->mgz_cl)->num->mgz_cl)))
          ==> (ps:mgz_tt->(num->mgz_cl)->num->mgz_cl)
                (gamma0_hecke_proj N a) y =
              (rr:mgz_ha->(num->mgz_cl)->num->mgz_cl) a y`
  (LABEL_TAC "psr") THENL
   [EXPAND_TAC "ps" THEN REWRITE_TAC[] THEN USE_THEN "lift" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "bas" (LABEL_TAC "bsub" o
    REWRITE_RULE[RING_ADDITIVE_GROUP; SUBSET] o
    MATCH_MP MODULE_BASIS_SUBSET o REWRITE_RULE[algebra_module]) THEN
  SUBGOAL_THEN
   `gamma0_hecke_proj N (t:mgz_ha) IN
    ring_carrier (gamma0_hecke_algebra N {})`
  (LABEL_TAC "pt") THENL
   [MP_TAC(SPEC `N:num` GAMMA0_HECKE_PROJ_HOMOMORPHISM) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN USE_THEN "t" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`;
    `algebra_module (integer_ring,gamma0_hecke_algebra N {})
                    (ring_of_int (gamma0_hecke_algebra N {}))`;
    `bT:mgz_tt->bool`; `gamma0_hecke_proj N (t:mgz_ha)`]
   MODULE_BASIS_COORDINATES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
      USE_THEN "fin" ACCEPT_TAC;
      USE_THEN "bas" ACCEPT_TAC;
      REWRITE_TAC[algebra_module; FST; RING_ADDITIVE_GROUP] THEN
      USE_THEN "pt" ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[algebra_module; FST; SND; RING_ADDITIVE_GROUP; INTEGER_RING;
              IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:mgz_tt->int` (LABEL_TAC "ce")) THEN
  EXISTS_TAC `\s:mgz_tt. ring_of_int (padic_number_field p) (c s)` THEN
  REWRITE_TAC[RING_OF_INT] THEN X_GEN_TAC `y:num->mgz_cl` THEN
  DISCH_THEN(LABEL_TAC "y") THEN
  TRANS_TAC EQ_TRANS
   `(ps:mgz_tt->(num->mgz_cl)->num->mgz_cl) (gamma0_hecke_proj N t) y` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "psr" MATCH_MP_TAC THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "ce" (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th]) THEN
  USE_THEN "fin" (fun th ->
    REWRITE_TAC[MATCH_MP GROUP_SUM_RING_ADDITIVE_GROUP th]) THEN
  MP_TAC(ISPECL
   [`gamma0_hecke_algebra N {}`;
    `FST(Vq:(num->mgz_cl)group#(mgz_qp->(num->mgz_cl)->num->mgz_cl))`;
    `ps:mgz_tt->(num->mgz_cl)->num->mgz_cl`; `bT:mgz_tt->bool`;
    `\s:mgz_tt. ring_mul (gamma0_hecke_algebra N {})
                 (ring_of_int (gamma0_hecke_algebra N {}) (c s)) s`;
    `y:num->mgz_cl`] MODULE_RING_SUM_SMUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "mtv" ACCEPT_TAC;
      USE_THEN "fin" ACCEPT_TAC;
      X_GEN_TAC `s:mgz_tt` THEN DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN
      REWRITE_TAC[RING_OF_INT] THEN USE_THEN "bsub" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "y" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `s:mgz_tt` THEN
  DISCH_THEN(LABEL_TAC "s") THEN REWRITE_TAC[] THEN
  USE_THEN "bsub" (MP_TAC o SPEC `s:mgz_tt`) THEN
  ANTS_TAC THENL [USE_THEN "s" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "st")] THEN
  USE_THEN "lf" (MP_TAC o SPEC `s:mgz_tt`) THEN
  ANTS_TAC THENL
   [USE_THEN "s" ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ls") (LABEL_TAC "pl"))] THEN
  SUBGOAL_THEN
   `(ps:mgz_tt->(num->mgz_cl)->num->mgz_cl) s y =
    (rr:mgz_ha->(num->mgz_cl)->num->mgz_cl) ((lf:mgz_tt->mgz_ha) s) y`
  (LABEL_TAC "pe") THENL
   [USE_THEN "psr" (MP_TAC o SPECL
     [`(lf:mgz_tt->mgz_ha) s`; `y:num->mgz_cl`]) THEN
    USE_THEN "pl" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rr:mgz_ha->(num->mgz_cl)->num->mgz_cl) ((lf:mgz_tt->mgz_ha) s) y IN
    group_carrier
     (FST(Vq:(num->mgz_cl)group#(mgz_qp->(num->mgz_cl)->num->mgz_cl)))`
  (LABEL_TAC "ry") THENL
   [USE_THEN "pe" (SUBST1_TAC o SYM) THEN
    USE_THEN "mtv" (MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "mtv" (fun th -> MG_LSIMP_TAC ["st"; "y"; "pe"; "ry"]
   [MATCH_MP MODULE_MUL_SMUL th; MATCH_MP MODULE_OF_INT_SMUL th;
    RING_OF_INT]) THEN
  USE_THEN "mvp" (fun th -> MG_LSIMP_TAC ["ry"]
   [MATCH_MP MODULE_OF_INT_SMUL th]));;

(* ------------------------------------------------------------------------- *)
(* The operators of the lf s, s in bT, on the rational Tate module are       *)
(* independent over the p-adic numbers: an integer combination of the lf s   *)
(* that kills J_0(N) has projection 0 in the Hecke algebra of the cusp forms *)
(* (FLT/mg_jzero_heckefaith.ml), so its coefficients are 0; then the         *)
(* independence over the integers on J_0(N) gives the independence over the  *)
(* p-adic numbers (FLT/mg_jzero_lindep.ml, for a numbering of bT).           *)
(* ------------------------------------------------------------------------- *)

let JZERO_HECKE_REP_BASIS_INDEPENDENT = prove
 (`!(k:B ring) (h:real->B) N p (bT:mgz_tt->bool) (lf:mgz_tt->mgz_ha).
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
        (!q. prime q ==> hecke_inputs_along k h N q) /\
        hecke_operators_commute_bar k h N /\
        FINITE bT /\
        module_basis integer_ring
         (algebra_module (integer_ring,gamma0_hecke_algebra N {})
                         (ring_of_int (gamma0_hecke_algebra N {}))) bT /\
        (!s. s IN bT
             ==> lf s IN ring_carrier hecke_alg /\
                 gamma0_hecke_proj N (lf s) = s)
        ==> !c. (!s. s IN bT ==> c s IN ring_carrier(padic_number_field p)) /\
                (!y. y IN group_carrier
                           (FST(rational_tate_module (jzero k h N) p))
                     ==> group_sum
                          (FST(rational_tate_module (jzero k h N) p)) bT
                          (\s. SND(rational_tate_module (jzero k h N) p)
                                (c s)
                                (rational_hecke_rep
                                   (hecke_module_bar k h N) (lf s) y)) =
                         group_id(FST(rational_tate_module (jzero k h N) p)))
                ==> !s. s IN bT ==> c s = ring_0(padic_number_field p)`,
  let ph = SPEC `N:num` GAMMA0_HECKE_PROJ_HOMOMORPHISM in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ac") (CONJUNCTS_THEN2
   (LABEL_TAC "ae") (CONJUNCTS_THEN2 (LABEL_TAC "n0") (CONJUNCTS_THEN2
    (LABEL_TAC "pp") (CONJUNCTS_THEN2 (LABEL_TAC "inp") (CONJUNCTS_THEN2
     (LABEL_TAC "com") (CONJUNCTS_THEN2 (LABEL_TAC "fin") (CONJUNCTS_THEN2
      (LABEL_TAC "bas") (LABEL_TAC "lf"))))))))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `p:num`]
    JZERO_RATIONAL_TATE_MODULE_HECKE_MODULE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "agv" o MATCH_MP MODULE_IMP_ABELIAN_GROUP_GEN o
    CONJUNCT1 o CONJUNCT2) THEN
  (* a numbering of bT *)
  MP_TAC(ISPECL [`bT:mgz_tt->bool`; `CARD(bT:mgz_tt->bool)`]
    HAS_SIZE_INDEX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[HAS_SIZE]; ALL_TAC] THEN
  ABBREV_TAC `n = CARD(bT:mgz_tt->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->mgz_tt`
   (CONJUNCTS_THEN2 (LABEL_TAC "fi") (LABEL_TAC "fu"))) THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n /\ (f:num->mgz_tt) i = f j ==> i = j`
  (LABEL_TAC "finj") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "fu" (MP_TAC o SPEC `(f:num->mgz_tt) i`) THEN
    ANTS_TAC THENL
     [USE_THEN "fi" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `bT = IMAGE (f:num->mgz_tt) {i | i < n}`
  (LABEL_TAC "bim") THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:mgz_tt` THEN EQ_TAC THENL
     [DISCH_TAC THEN USE_THEN "fu" (MP_TAC o SPEC `x:mgz_tt`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `m:num`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      USE_THEN "fi" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n ==> (@m. m < n /\ (f:num->mgz_tt) m = f i) = i`
  (LABEL_TAC "fsel") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    X_GEN_TAC `m:num` THEN REWRITE_TAC[] THEN EQ_TAC THENL
     [STRIP_TAC THEN USE_THEN "finj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> (lf:mgz_tt->mgz_ha) ((f:num->mgz_tt) i) IN
            ring_carrier hecke_alg /\
            gamma0_hecke_proj N (lf (f i)) = f i`
  (LABEL_TAC "lfi") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN USE_THEN "lf" MATCH_MP_TAC THEN
    USE_THEN "fi" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `N:num`; `p:num`; `n:num`;
    `\i:num. (lf:mgz_tt->mgz_ha) ((f:num->mgz_tt) i)`]
   LINEAR_INDEPENDENT_RATIONAL_HECKE_REP_OF_LINEAR_INDEPENDENT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "i") THEN
      MG_LSIMP_TAC ["i"; "lfi"] [];
      ALL_TAC] THEN
    (* an integer relation on J_0(N) is trivial *)
    X_GEN_TAC `a:num->int` THEN DISCH_THEN(LABEL_TAC "kil") THEN
    MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`; `N:num`;
      `ring_sum hecke_alg {i | i < n}
        (\i. ring_mul hecke_alg (ring_of_int hecke_alg ((a:num->int) i))
                      ((lf:mgz_tt->mgz_ha) ((f:num->mgz_tt) i)))`]
     GAMMA0_HECKE_PROJ_EQ_ZERO_OF_KILLS_JZERO) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[RING_SUM];
        USE_THEN "kil" ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\i:num. ring_mul hecke_alg (ring_of_int hecke_alg ((a:num->int) i))
                        ((lf:mgz_tt->mgz_ha) ((f:num->mgz_tt) i))`;
      `{i:num | i < n}`] (MATCH_MP RING_HOMOMORPHISM_SUM ph)) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "i") THEN
      MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_OF_INT] THEN
      MG_LSIMP_TAC ["i"; "lfi"] [];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `ring_sum (gamma0_hecke_algebra N {}) {i | i < n}
       (gamma0_hecke_proj N o
        (\i. ring_mul hecke_alg (ring_of_int hecke_alg ((a:num->int) i))
                      ((lf:mgz_tt->mgz_ha) ((f:num->mgz_tt) i)))) =
      ring_sum (gamma0_hecke_algebra N {}) {i | i < n}
       (\i. ring_mul (gamma0_hecke_algebra N {})
              (ring_of_int (gamma0_hecke_algebra N {}) (a i)) (f i))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "i") THEN
      MG_LSIMP_TAC ["i"; "lfi"]
       [MATCH_MP RING_HOMOMORPHISM_MUL ph;
        MATCH_MP RING_HOMOMORPHISM_RING_OF_INT ph; RING_OF_INT];
      ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "rel") THEN
    USE_THEN "bas" (MP_TAC o CONJUNCT1 o
      REWRITE_RULE[module_basis; algebra_module]) THEN
    REWRITE_TAC[module_independent; RING_ADDITIVE_GROUP; INTEGER_RING;
                IN_UNIV] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`bT:mgz_tt->bool`;
      `\x:mgz_tt. (a:num->int) (@m. m < n /\ (f:num->mgz_tt) m = x)`] o
     CONJUNCT2) THEN
    REWRITE_TAC[SUBSET_REFL] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "fin" ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "fin" (fun th ->
        REWRITE_TAC[MATCH_MP GROUP_SUM_RING_ADDITIVE_GROUP th]) THEN
      USE_THEN "bim" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th]) THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN USE_THEN "finj" ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "rel" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
      REWRITE_TAC[IN_ELIM_THM; o_THM] THEN X_GEN_TAC `i:num` THEN
      DISCH_THEN(LABEL_TAC "i") THEN MG_LSIMP_TAC ["i"; "fsel"] [];
      ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "z") THEN X_GEN_TAC `i:num` THEN
    DISCH_THEN(LABEL_TAC "i") THEN
    USE_THEN "z" (MP_TAC o SPEC `(f:num->mgz_tt) i`) THEN
    ANTS_TAC THENL
     [USE_THEN "fi" MATCH_MP_TAC THEN USE_THEN "i" ACCEPT_TAC; ALL_TAC] THEN
    MG_LSIMP_TAC ["i"; "fsel"] [];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "lind") THEN X_GEN_TAC `c:mgz_tt->mgz_qp` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cc") (LABEL_TAC "crel")) THEN
  USE_THEN "lind" (MP_TAC o SPEC
   `\i:num. (c:mgz_tt->mgz_qp) ((f:num->mgz_tt) i)`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN USE_THEN "cc" MATCH_MP_TAC THEN
      USE_THEN "fi" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `y:num->mgz_cl` THEN DISCH_TAC THEN
    USE_THEN "crel" (MP_TAC o SPEC `y:num->mgz_cl`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "bim" (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RAND_CONV) [th]) THEN
    CONV_TAC SYM_CONV THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "agv" ACCEPT_TAC;
        REWRITE_TAC[IN_ELIM_THM] THEN USE_THEN "finj" ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "cz") THEN X_GEN_TAC `s:mgz_tt` THEN DISCH_TAC THEN
  USE_THEN "fu" (MP_TAC o SPEC `s:mgz_tt`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) o CONJUNCT1) THEN
  USE_THEN "cz" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The coordinates of the rational Tate module of J_0(N): there are b0, b1   *)
(* such that the vectors (lf s) b0, (lf s) b1, s in bT, span it over the     *)
(* p-adic numbers and are independent. Where J_0(N) is not trivial, {b0,b1}  *)
(* is the basis over the rational Hecke algebra of                           *)
(* FLT/mg_jzero_ranktwo.ml; where it is trivial, the Hecke algebra of        *)
(* the cusp forms is the zero ring and bT is empty.                          *)
(* ------------------------------------------------------------------------- *)

let JZERO_RATIONAL_TATE_MODULE_HECKE_COORDINATES = prove
 (`!(k:B ring) (h:real->B) N p (bT:mgz_tt->bool) (lf:mgz_tt->mgz_ha).
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
        (!q. prime q ==> hecke_inputs_along k h N q) /\
        hecke_operators_commute_bar k h N /\
        FINITE bT /\
        module_basis integer_ring
         (algebra_module (integer_ring,gamma0_hecke_algebra N {})
                         (ring_of_int (gamma0_hecke_algebra N {}))) bT /\
        (!s. s IN bT
             ==> lf s IN ring_carrier hecke_alg /\
                 gamma0_hecke_proj N (lf s) = s)
        ==> ?b0 b1.
              b0 IN group_carrier(FST(rational_tate_module (jzero k h N) p)) /\
              b1 IN group_carrier(FST(rational_tate_module (jzero k h N) p)) /\
              (!y. y IN group_carrier
                         (FST(rational_tate_module (jzero k h N) p))
                   ==> ?a0 a1.
                         (!s. s IN bT
                              ==> a0 s IN
                                  ring_carrier(padic_number_field p) /\
                                  a1 s IN
                                  ring_carrier(padic_number_field p)) /\
                         y = group_mul
                              (FST(rational_tate_module (jzero k h N) p))
                              (group_sum
                                (FST(rational_tate_module (jzero k h N) p)) bT
                                (\s. SND(rational_tate_module (jzero k h N) p)
                                      (a0 s)
                                      (rational_hecke_rep
                                        (hecke_module_bar k h N) (lf s) b0)))
                              (group_sum
                                (FST(rational_tate_module (jzero k h N) p)) bT
                                (\s. SND(rational_tate_module (jzero k h N) p)
                                      (a1 s)
                                      (rational_hecke_rep
                                        (hecke_module_bar k h N) (lf s)
                                        b1)))) /\
              (!a0 a1.
                 (!s. s IN bT
                      ==> a0 s IN ring_carrier(padic_number_field p) /\
                          a1 s IN ring_carrier(padic_number_field p)) /\
                 group_mul (FST(rational_tate_module (jzero k h N) p))
                  (group_sum (FST(rational_tate_module (jzero k h N) p)) bT
                    (\s. SND(rational_tate_module (jzero k h N) p) (a0 s)
                          (rational_hecke_rep
                            (hecke_module_bar k h N) (lf s) b0)))
                  (group_sum (FST(rational_tate_module (jzero k h N) p)) bT
                    (\s. SND(rational_tate_module (jzero k h N) p) (a1 s)
                          (rational_hecke_rep
                            (hecke_module_bar k h N) (lf s) b1))) =
                 group_id(FST(rational_tate_module (jzero k h N) p))
                 ==> !s. s IN bT
                         ==> a0 s = ring_0(padic_number_field p) /\
                             a1 s = ring_0(padic_number_field p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ac") (CONJUNCTS_THEN2
   (LABEL_TAC "ae") (CONJUNCTS_THEN2 (LABEL_TAC "n0") (CONJUNCTS_THEN2
    (LABEL_TAC "pp") (CONJUNCTS_THEN2 (LABEL_TAC "inp") (CONJUNCTS_THEN2
     (LABEL_TAC "com") (CONJUNCTS_THEN2 (LABEL_TAC "fin") (CONJUNCTS_THEN2
      (LABEL_TAC "bas") (LABEL_TAC "lf"))))))))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `p:num`]
    JZERO_RATIONAL_TATE_MODULE_HECKE_MODULE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ag") (CONJUNCTS_THEN2
   (LABEL_TAC "mv") (CONJUNCTS_THEN2 (LABEL_TAC "mhv") (K ALL_TAC)))) THEN
  USE_THEN "ac" (LABEL_TAC "fk" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  USE_THEN "fk" (LABEL_TAC "mj" o SPECL [`h:real->B`; `N:num`] o
    MATCH_MP MODULE_HECKE_MODULE_BAR) THEN
  ASM_CASES_TAC `trivial_group (jzero (k:B ring) (h:real->B) N)` THENL
   [(* J_0(N) trivial: bT is empty and the rational Tate module is trivial *)
    FIRST_X_ASSUM(LABEL_TAC "tr") THEN
    SUBGOAL_THEN `bT:mgz_tt->bool = {}` SUBST_ALL_TAC THENL
     [REWRITE_TAC[EXTENSION; NOT_IN_EMPTY] THEN X_GEN_TAC `s:mgz_tt` THEN
      DISCH_THEN(LABEL_TAC "s") THEN
      USE_THEN "lf" (MP_TAC o SPEC `s:mgz_tt`) THEN
      ANTS_TAC THENL
       [USE_THEN "s" ACCEPT_TAC;
        DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ls") (LABEL_TAC "pl"))] THEN
      MP_TAC(ISPECL
       [`k:B ring`; `h:real->B`; `N:num`; `(lf:mgz_tt->mgz_ha) s`]
       GAMMA0_HECKE_PROJ_EQ_ZERO_OF_KILLS_JZERO) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC; USE_THEN "ls" ACCEPT_TAC;
          X_GEN_TAC `x:mgz_cl` THEN DISCH_TAC THEN
          USE_THEN "mj" (MP_TAC o SPECL [`(lf:mgz_tt->mgz_ha) s`; `x:mgz_cl`] o
            MATCH_MP MODULE_SMUL) THEN
          ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          USE_THEN "tr" (fun th ->
            REWRITE_TAC[REWRITE_RULE[trivial_group] th; IN_SING])];
        USE_THEN "pl" (fun th -> REWRITE_TAC[th]) THEN
        DISCH_THEN(LABEL_TAC "s0")] THEN
      MP_TAC(ISPECL
       [`integer_ring`;
        `(ring_additive_group (gamma0_hecke_algebra N {}),
          (\a x. ring_mul (gamma0_hecke_algebra N {})
                   (ring_of_int (gamma0_hecke_algebra N {}) a) x))`;
        `bT:mgz_tt->bool`] MODULE_INDEPENDENT_NONZERO) THEN
      REWRITE_TAC[FST; RING_ADDITIVE_GROUP; NOT_IMP] THEN
      USE_THEN "s0" (fun th -> REWRITE_TAC[SYM th]) THEN
      USE_THEN "s" (fun th -> REWRITE_TAC[th]) THEN
      REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`integer_ring`; `gamma0_hecke_algebra N {}`;
          `ring_of_int (gamma0_hecke_algebra N {})`]
         MODULE_ALGEBRA_MODULE) THEN
        REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; algebra_module];
        MATCH_MP_TAC INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING THEN
        REWRITE_TAC[INTEGRAL_DOMAIN_INTEGER_RING];
        USE_THEN "bas" (ACCEPT_TAC o CONJUNCT1 o
          REWRITE_RULE[module_basis; algebra_module])];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`group_id(FST(rational_tate_module (jzero (k:B ring) (h:real->B) N) p))`;
      `group_id(FST(rational_tate_module (jzero (k:B ring) (h:real->B) N) p))`]
    THEN
    REWRITE_TAC[NOT_IN_EMPTY; GROUP_ID;
                CONJUNCT1(SPEC_ALL GROUP_SUM_CLAUSES_EXISTS)] THEN
    SIMP_TAC[GROUP_MUL_LID; GROUP_ID] THEN
    USE_THEN "tr" (MP_TAC o SPEC `p:num` o
      MATCH_MP TRIVIAL_GROUP_RATIONAL_TATE_MODULE) THEN
    REWRITE_TAC[trivial_group] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  (* J_0(N) not trivial: the basis over the rational Hecke algebra *)
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `p:num`]
    RATIONAL_TATE_MODULE_JZERO_RANK_TWO_NONTRIVIAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[rational_hecke_algebra] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:num->mgz_cl` (X_CHOOSE_THEN `b1:num->mgz_cl`
   (CONJUNCTS_THEN2 (LABEL_TAC "ne") (LABEL_TAC "bas2")))) THEN
  MAP_EVERY EXISTS_TAC [`b0:num->mgz_cl`; `b1:num->mgz_cl`] THEN
  MP_TAC(ISPECL
   [`jzero (k:B ring) (h:real->B) N`; `p:num`;
    `hecke_module_bar (k:B ring) (h:real->B) N`]
   RATIONAL_HECKE_REP_ENDOMORPHISMS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "re") THEN
  MP_TAC(ISPECL
   [`padic_number_field p`;
    `FST(rational_tate_module (jzero (k:B ring) (h:real->B) N) p)`;
    `SND(rational_tate_module (jzero (k:B ring) (h:real->B) N) p)`;
    `ring_carrier hecke_alg`;
    `rational_hecke_rep (hecke_module_bar (k:B ring) (h:real->B) N)`;
    `bT:mgz_tt->bool`; `lf:mgz_tt->mgz_ha`;
    `b0:num->mgz_cl`; `b1:num->mgz_cl`]
   OPERATOR_SUBALGEBRA_BASIS_PAIR_COORDINATES) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "re" (ACCEPT_TAC o CONJUNCT1);
    USE_THEN "re" (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2);
    USE_THEN "re" (ACCEPT_TAC o CONJUNCT2 o CONJUNCT2);
    USE_THEN "fin" ACCEPT_TAC;
    X_GEN_TAC `s:mgz_tt` THEN DISCH_THEN(LABEL_TAC "s") THEN
    MG_LSIMP_TAC ["s"; "lf"] [];
    (* every element of the algebra is a combination *)
    MP_TAC(ISPECL
     [`padic_number_field p`;
      `FST(rational_tate_module (jzero (k:B ring) (h:real->B) N) p)`;
      `SND(rational_tate_module (jzero (k:B ring) (h:real->B) N) p)`;
      `ring_carrier hecke_alg`;
      `rational_hecke_rep (hecke_module_bar (k:B ring) (h:real->B) N)`;
      `bT:mgz_tt->bool`; `lf:mgz_tt->mgz_ha`]
     OPERATOR_SUBALGEBRA_CARRIER_COMBINATIONS) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "re" (ACCEPT_TAC o CONJUNCT1);
        USE_THEN "fin" ACCEPT_TAC;
        X_GEN_TAC `s:mgz_tt` THEN DISCH_THEN(LABEL_TAC "s") THEN
        MG_LSIMP_TAC ["s"; "lf"] [];
        USE_THEN "re" (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2);
        USE_THEN "re" (ACCEPT_TAC o CONJUNCT2 o CONJUNCT2);
        EXISTS_TAC `ring_1 hecke_alg` THEN REWRITE_TAC[RING_1] THEN
        USE_THEN "mhv" (ACCEPT_TAC o MATCH_MP MODULE_1_SMUL);
        MAP_EVERY X_GEN_TAC [`i:mgz_ha`; `i':mgz_ha`] THEN STRIP_TAC THEN
        EXISTS_TAC `ring_mul hecke_alg (i:mgz_ha) i'` THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        X_GEN_TAC `x:num->mgz_cl` THEN DISCH_TAC THEN
        USE_THEN "mhv" (MATCH_MP_TAC o MATCH_MP MODULE_MUL_SMUL) THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `i:mgz_ha` THEN DISCH_TAC THEN
        MATCH_MP_TAC JZERO_HECKE_REP_BASIS_COMBINATION THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(fun th -> X_GEN_TAC `t:(num->mgz_cl)->num->mgz_cl` THEN
        DISCH_TAC THEN MP_TAC(SPEC `t:(num->mgz_cl)->num->mgz_cl` th)) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)];
    (* the operators of bT are independent *)
    MATCH_MP_TAC JZERO_HECKE_REP_BASIS_INDEPENDENT THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "ne" ACCEPT_TAC;
    USE_THEN "bas2" ACCEPT_TAC]);;

(* ========================================================================= *)
(* The theorem: the Tate module of J_0(N) is, compatibly with the Hecke      *)
(* algebra, a submodule of the base change X of the period lattice to the    *)
(* p-adic integers, and X / e(T) is killed by a power of p.                  *)
(*                                                                           *)
(* In the proof: Vq is the rational Tate module, rr t the operator of t in   *)
(* hecke_alg on it (the same function as on the Tate module Tm), ps s that   *)
(* of s in the Hecke algebra Th of the cusp forms, Lg the lattice with the   *)
(* maps he s, Xm its base change with the unit map un : Lg -> Xm, inc the    *)
(* inclusion of the p-adic integers zp into the p-adic numbers qp. The map   *)
(* fm : Lg -> Vq sends x to (s b0 + t b1) / d when d x = s v + t w, km is    *)
(* its extension to Xm; km is injective because d Xm lies in the sum of the  *)
(* spans sv, sw of the multiples of v and of w by the basis bT, on which km  *)
(* is given by independent vectors of Vq.                                    *)
(* ========================================================================= *)

let JZERO_TATE_MODULE_PERIOD_LATTICE_ISOGENY = prove
 (`!(k:B ring) (h:real->B) (N:num) (p:num).
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    (!q. prime q ==> hecke_inputs_along k h N q) /\
    hecke_operators_commute_bar k h N
    ==> ?e m.
          module_homomorphism (padic_integer_ring p)
           ((tate_module (jzero k h N) p,
             tate_module_smul (jzero k h N) p),
            base_change_module (integer_ring,padic_integer_ring p)
             (ring_of_int (padic_integer_ring p))
             (gamma0_period_lattice_group N,
              (\a x. group_zpow (gamma0_period_lattice_group N) x a))) e /\
          (!x. x IN group_carrier(tate_module (jzero k h N) p) /\
               e x =
               group_id
                (FST(base_change_module (integer_ring,padic_integer_ring p)
                      (ring_of_int (padic_integer_ring p))
                      (gamma0_period_lattice_group N,
                       (\a x. group_zpow (gamma0_period_lattice_group N)
                                         x a))))
               ==> x = group_id(tate_module (jzero k h N) p)) /\
          (!y. y IN group_carrier
                     (FST(base_change_module
                           (integer_ring,padic_integer_ring p)
                           (ring_of_int (padic_integer_ring p))
                           (gamma0_period_lattice_group N,
                            (\a x. group_zpow
                                    (gamma0_period_lattice_group N) x a))))
               ==> ?x. x IN group_carrier(tate_module (jzero k h N) p) /\
                       e x =
                       SND(base_change_module
                            (integer_ring,padic_integer_ring p)
                            (ring_of_int (padic_integer_ring p))
                            (gamma0_period_lattice_group N,
                             (\a x. group_zpow
                                     (gamma0_period_lattice_group N) x a)))
                          (ring_of_num (padic_integer_ring p) (p EXP m))
                          y) /\
          (!t x. t IN ring_carrier hecke_alg /\
                 x IN group_carrier(tate_module (jzero k h N) p)
                 ==> e (tate_hecke_rep (hecke_module_bar k h N) t x) =
                     base_change_map (integer_ring,padic_integer_ring p)
                      (ring_of_int (padic_integer_ring p))
                      ((gamma0_period_lattice_group N,
                        (\a x. group_zpow (gamma0_period_lattice_group N)
                                          x a)),
                       (gamma0_period_lattice_group N,
                        (\a x. group_zpow (gamma0_period_lattice_group N)
                                          x a)))
                      (gamma0_period_lattice_hecke_end N
                        (gamma0_hecke_proj N t)) (e x))`,
  let thr = prove
   (`!(e:mgz_ha->A->A) t. tate_hecke_rep e t = rational_hecke_rep e t`,
    REWRITE_TAC[tate_hecke_rep; rational_hecke_rep]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ac") (CONJUNCTS_THEN2
   (LABEL_TAC "ae") (CONJUNCTS_THEN2 (LABEL_TAC "n0") (CONJUNCTS_THEN2
    (LABEL_TAC "pp") (CONJUNCTS_THEN2 (LABEL_TAC "inp")
     (LABEL_TAC "com")))))) THEN
  REWRITE_TAC[thr] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `p:num`]
    JZERO_RATIONAL_TATE_MODULE_HECKE_MODULE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ag") (CONJUNCTS_THEN2
   (LABEL_TAC "mv") (CONJUNCTS_THEN2 (LABEL_TAC "mhv") (CONJUNCTS_THEN2
    (LABEL_TAC "mtv") (LABEL_TAC "lift"))))) THEN
  USE_THEN "pp" (MP_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM o
    MATCH_MP PADIC_NUMBER_FIELD) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "idz") (CONJUNCTS_THEN2
   (LABEL_TAC "fq") (CONJUNCTS_THEN2 (LABEL_TAC "im") (LABEL_TAC "ih")))) THEN
  USE_THEN "pp" (LABEL_TAC "chq" o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP PADIC_NUMBER_FIELD_FIELD) THEN
  (* a basis of the Hecke algebra of the cusp forms, with preimages *)
  MP_TAC(ISPECL [`N:num`; `{}:num->bool`]
    GAMMA0_HECKE_ALGEBRA_MODULE_BASIS) THEN
  ANTS_TAC THENL [USE_THEN "n0" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bT:mgz_tt->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "fin") (LABEL_TAC "bas"))) THEN
  USE_THEN "bas" (LABEL_TAC "bsub" o
    REWRITE_RULE[RING_ADDITIVE_GROUP; SUBSET] o
    MATCH_MP MODULE_BASIS_SUBSET o REWRITE_RULE[algebra_module]) THEN
  X_CHOOSE_THEN `lf:mgz_tt->mgz_ha` (LABEL_TAC "lfp")
   (REWRITE_RULE[SKOLEM_THM]
     (GEN_REWRITE_RULE ONCE_DEPTH_CONV [RIGHT_IMP_EXISTS_THM]
       (SPEC `N:num` GAMMA0_HECKE_PROJ_SURJECTIVE))) THEN
  SUBGOAL_THEN
   `!s. s IN bT
        ==> (lf:mgz_tt->mgz_ha) s IN ring_carrier hecke_alg /\
            gamma0_hecke_proj N (lf s) = s`
  (LABEL_TAC "lfb") THENL
   [X_GEN_TAC `s:mgz_tt` THEN DISCH_TAC THEN USE_THEN "lfp" MATCH_MP_TAC THEN
    USE_THEN "bsub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the coordinates of the rational Tate module *)
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `N:num`; `p:num`; `bT:mgz_tt->bool`;
    `lf:mgz_tt->mgz_ha`] JZERO_RATIONAL_TATE_MODULE_HECKE_COORDINATES) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:mgz_tv` (X_CHOOSE_THEN `b1:mgz_tv`
   (CONJUNCTS_THEN2 (LABEL_TAC "b0") (CONJUNCTS_THEN2 (LABEL_TAC "b1")
     (CONJUNCTS_THEN2 (LABEL_TAC "span") (LABEL_TAC "ind")))))) THEN
  (* the two generators of the lattice up to the multiple d *)
  MP_TAC(SPEC `N:num`
    MODULAR_EXISTS_NSMUL_EQ_SMUL_ADD_SMUL_PERIOD_LATTICE) THEN
  ANTS_TAC THENL [USE_THEN "n0" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:mgz_la` (X_CHOOSE_THEN `w:mgz_la`
   (X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2 (LABEL_TAC "v")
     (CONJUNCTS_THEN2 (LABEL_TAC "w") (CONJUNCTS_THEN2 (LABEL_TAC "d0")
       (CONJUNCTS_THEN2 (LABEL_TAC "gen") (LABEL_TAC "ker0")))))))) THEN
  MP_TAC(SPEC `N:num` GAMMA0_PERIOD_LATTICE_MODULE) THEN
  ANTS_TAC THENL [USE_THEN "n0" ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[gamma0_period_lattice_module] THEN
  DISCH_THEN(LABEL_TAC "mlt") THEN
  (* names for the objects *)
  ABBREV_TAC `zp = padic_integer_ring p` THEN
  ABBREV_TAC `qp = padic_number_field p` THEN
  ABBREV_TAC `inc = padic_integer_inclusion p` THEN
  ABBREV_TAC `Th = gamma0_hecke_algebra N {}` THEN
  ABBREV_TAC `Lg = gamma0_period_lattice_group N` THEN
  ABBREV_TAC `he = gamma0_period_lattice_hecke_end N` THEN
  ABBREV_TAC
   `Vq = rational_tate_module (jzero (k:B ring) (h:real->B) N) p` THEN
  ABBREV_TAC `Tm = tate_module (jzero (k:B ring) (h:real->B) N) p` THEN
  ABBREV_TAC `ts = tate_module_smul (jzero (k:B ring) (h:real->B) N) p` THEN
  ABBREV_TAC
   `rr = rational_hecke_rep (hecke_module_bar (k:B ring) (h:real->B) N)` THEN
  ABBREV_TAC
   `ps = \b:mgz_tt. (rr:mgz_ha->mgz_tv->mgz_tv)
                    (@a. a IN ring_carrier hecke_alg /\
                         gamma0_hecke_proj N a = b)` THEN
  ABBREV_TAC
   `Xm = base_change_module (integer_ring,(zp:mgz_zp ring)) (ring_of_int zp)
          ((Lg:mgz_la group),(\a x. group_zpow Lg x a))` THEN
  FIRST_X_ASSUM(LABEL_TAC "dXm") THEN
  ABBREV_TAC
   `un = module_tensor integer_ring
          (algebra_module (integer_ring,(zp:mgz_zp ring)) (ring_of_int zp),
           ((Lg:mgz_la group),(\a x. group_zpow Lg x a)))
          (ring_1 zp)` THEN
  FIRST_X_ASSUM(LABEL_TAC "dun") THEN
  (* the modules and the inclusion of the Tate module *)
  SUBGOAL_THEN `module (qp:mgz_qp ring) (FST(Vq:mgz_vq),SND Vq)`
  (LABEL_TAC "mvp") THENL [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  USE_THEN "ih" (fun ih -> USE_THEN "mvp" (fun mv ->
    LABEL_TAC "mvz" (MATCH_MP MODULE_RESTRICT_SCALARS (CONJ ih mv)))) THEN
  MP_TAC(ISPECL [`jzero (k:B ring) (h:real->B) N`; `p:num`]
    MODULE_PADIC_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mt") THEN
  MP_TAC(ISPECL [`jzero (k:B ring) (h:real->B) N`; `p:num`]
    TATE_MODULE_INCLUSION_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "jh") THEN
  MP_TAC(SPEC `N:num` GAMMA0_PERIOD_LATTICE_GROUP_INTEGER_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ml") THEN
  LABEL_TAC "hz"
   (ISPEC `zp:mgz_zp ring` RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
  MP_TAC(ISPECL
   [`integer_ring`; `zp:mgz_zp ring`; `ring_of_int (zp:mgz_zp ring)`;
    `((Lg:mgz_la group),(\a x. group_zpow Lg x a))`]
   MODULE_BASE_CHANGE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mx") THEN
  SUBGOAL_THEN `module (zp:mgz_zp ring) (FST(Xm:mgz_xm),SND Xm)`
  (LABEL_TAC "mxp") THENL [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `zp:mgz_zp ring`; `ring_of_int (zp:mgz_zp ring)`;
    `((Lg:mgz_la group),(\a x. group_zpow Lg x a))`]
   MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "unh") THEN
  (* the action of the Hecke algebra of the cusp forms on V *)
  SUBGOAL_THEN
   `!a y. a IN ring_carrier hecke_alg /\ y IN group_carrier(FST(Vq:mgz_vq))
          ==> (ps:mgz_tt->mgz_tv->mgz_tv) (gamma0_hecke_proj N a) y =
              (rr:mgz_ha->mgz_tv->mgz_tv) a y`
  (LABEL_TAC "psr") THENL
   [EXPAND_TAC "ps" THEN REWRITE_TAC[] THEN USE_THEN "lift" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s y. s IN ring_carrier Th /\ y IN group_carrier(FST(Vq:mgz_vq))
          ==> (ps:mgz_tt->mgz_tv->mgz_tv) s y =
              (rr:mgz_ha->mgz_tv->mgz_tv) ((lf:mgz_tt->mgz_ha) s) y`
  (LABEL_TAC "pss") THENL
   [MAP_EVERY X_GEN_TAC [`s:mgz_tt`; `y:mgz_tv`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s") (LABEL_TAC "y")) THEN
    USE_THEN "lfp" (MP_TAC o SPEC `s:mgz_tt`) THEN
    ANTS_TAC THENL [USE_THEN "s" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ls") (LABEL_TAC "pl")) THEN
    USE_THEN "psr" (MP_TAC o SPECL [`(lf:mgz_tt->mgz_ha) s`; `y:mgz_tv`]) THEN
    USE_THEN "pl" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the coefficients at v, w are unique: the lattice is a faithful module *)
  MP_TAC(SPEC `N:num` GAMMA0_PERIOD_LATTICE_HECKE_END_EQ_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fa") THEN
  SUBGOAL_THEN
   `!s t. s IN ring_carrier Th /\ t IN ring_carrier Th /\
          group_mul Lg ((he:mgz_tt->mgz_la->mgz_la) s v) (he t w) =
          group_id Lg
          ==> s = ring_0 Th /\ t = ring_0 Th`
  (LABEL_TAC "ker") THENL
   [MAP_EVERY X_GEN_TAC [`s:mgz_tt`; `t:mgz_tt`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s") (CONJUNCTS_THEN2
     (LABEL_TAC "t") (LABEL_TAC "e0"))) THEN
    USE_THEN "ker0" (MP_TAC o SPECL [`s:mgz_tt`; `t:mgz_tt`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MG_LSIMP_TAC ["s"; "t"; "fa"] [];
    ALL_TAC] THEN
  (* division by d in V *)
  SUBGOAL_THEN
   `!b. b IN group_carrier(FST(Vq:mgz_vq))
        ==> ?c. c IN group_carrier(FST Vq) /\ group_pow (FST Vq) c d = b`
  (LABEL_TAC "div") THENL
   [X_GEN_TAC `b:mgz_tv` THEN DISCH_THEN(LABEL_TAC "b") THEN
    EXISTS_TAC `SND(Vq:mgz_vq) (ring_inv qp (ring_of_num qp d)) b` THEN
    SUBGOAL_THEN
     `ring_of_num (qp:mgz_qp ring) d IN ring_carrier qp /\
      ring_inv qp (ring_of_num qp d) IN ring_carrier qp /\
      ring_mul qp (ring_of_num qp d) (ring_inv qp (ring_of_num qp d)) =
      ring_1 qp`
    (CONJUNCTS_THEN2 (LABEL_TAC "dq") (CONJUNCTS_THEN2 (LABEL_TAC "di")
      (LABEL_TAC "dm"))) THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[RING_OF_NUM];
        SIMP_TAC[RING_INV; RING_OF_NUM];
        MATCH_MP_TAC FIELD_MUL_RINV THEN
        USE_THEN "fq" (fun th -> REWRITE_TAC[th; RING_OF_NUM]) THEN
        USE_THEN "chq" (fun th ->
          REWRITE_TAC[REWRITE_RULE[RING_CHAR_EQ_0] th]) THEN
        USE_THEN "d0" ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "mvp" (fun th -> MG_LSIMP_TAC ["b"; "dq"; "di"; "dm"]
     [MATCH_MP MODULE_SMUL th; GSYM(MATCH_MP MODULE_OF_NUM_SMUL th);
      GSYM(MATCH_MP MODULE_MUL_SMUL th); MATCH_MP MODULE_1_SMUL th]);
    ALL_TAC] THEN
  USE_THEN "div" (MP_TAC o SPEC `b0:mgz_tv`) THEN
  ANTS_TAC THENL [USE_THEN "b0" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:mgz_tv`
   (CONJUNCTS_THEN2 (LABEL_TAC "c0") (LABEL_TAC "c0d"))) THEN
  USE_THEN "div" (MP_TAC o SPEC `b1:mgz_tv`) THEN
  ANTS_TAC THENL [USE_THEN "b1" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:mgz_tv`
   (CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c1d"))) THEN
  (* the homomorphism of the lattice into V *)
  MP_TAC(ISPECL
   [`Th:mgz_tt ring`; `Lg:mgz_la group`; `he:mgz_tt->mgz_la->mgz_la`;
    `FST(Vq:mgz_vq)`; `ps:mgz_tt->mgz_tv->mgz_tv`; `v:mgz_la`; `w:mgz_la`;
    `d:num`; `c0:mgz_tv`; `c1:mgz_tv`] MODULE_HOMOMORPHISM_PAIR_MULTIPLE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fm:mgz_la->mgz_tv`
   (CONJUNCTS_THEN2 (LABEL_TAC "fh") (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "fv0") (LABEL_TAC "fw0"))))) THEN
  SUBGOAL_THEN
   `(!s. s IN ring_carrier Th
         ==> (fm:mgz_la->mgz_tv) ((he:mgz_tt->mgz_la->mgz_la) s v) =
             (rr:mgz_ha->mgz_tv->mgz_tv) ((lf:mgz_tt->mgz_ha) s) b0) /\
    (!s. s IN ring_carrier Th
         ==> (fm:mgz_la->mgz_tv) ((he:mgz_tt->mgz_la->mgz_la) s w) =
             (rr:mgz_ha->mgz_tv->mgz_tv) ((lf:mgz_tt->mgz_ha) s) b1)`
  (CONJUNCTS_THEN2 (LABEL_TAC "fv") (LABEL_TAC "fw")) THENL
   [CONJ_TAC THEN X_GEN_TAC `s:mgz_tt` THEN DISCH_THEN(LABEL_TAC "s") THENL
     [USE_THEN "mtv" (fun th ->
        MG_LSIMP_TAC ["s"; "fv0"; "c0"; "c0d"; "b0"; "pss"]
         [GSYM(MATCH_MP MODULE_SMUL_POW th)]);
      USE_THEN "mtv" (fun th ->
        MG_LSIMP_TAC ["s"; "fw0"; "c1"; "c1d"; "b1"; "pss"]
         [GSYM(MATCH_MP MODULE_SMUL_POW th)])];
    ALL_TAC] THEN
  USE_THEN "fh" (LABEL_TAC "fg" o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  USE_THEN "fh" (LABEL_TAC "fc" o REWRITE_RULE[FST] o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  USE_THEN "fh" (LABEL_TAC "fl" o MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
  SUBGOAL_THEN
   `module_homomorphism integer_ring
     ((Lg:mgz_la group,(\a x. group_zpow Lg x a)),
      (FST(Vq:mgz_vq),
       (\a. SND Vq ((inc:mgz_zp->mgz_qp) (ring_of_int zp a)))))
     (fm:mgz_la->mgz_tv)`
  (LABEL_TAC "fz") THENL
   [REWRITE_TAC[module_homomorphism] THEN
    CONJ_TAC THENL [USE_THEN "fg" ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `x:mgz_la`] THEN
    DISCH_THEN(LABEL_TAC "x" o CONJUNCT2) THEN
    USE_THEN "fg" (fun fg -> USE_THEN "ih" (fun ih -> USE_THEN "mvp" (fun mv ->
      MG_LSIMP_TAC ["x"; "fc"]
       [MATCH_MP GROUP_HOMOMORPHISM_ZPOW fg;
        MATCH_MP RING_HOMOMORPHISM_RING_OF_INT ih;
        MATCH_MP MODULE_OF_INT_SMUL mv])));
    ALL_TAC] THEN
  (* its extension to the base change *)
  MP_TAC(ISPECL
   [`integer_ring`; `zp:mgz_zp ring`; `ring_of_int (zp:mgz_zp ring)`;
    `Lg:mgz_la group`; `\(a:int) (x:mgz_la). group_zpow Lg x a`;
    `FST(Vq:mgz_vq)`; `\a:mgz_zp. SND(Vq:mgz_vq) ((inc:mgz_zp->mgz_qp) a)`;
    `fm:mgz_la->mgz_tv`] BASE_CHANGE_MODULE_UNIVERSAL) THEN
  REWRITE_TAC[] THEN
  USE_THEN "dXm" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "dun" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `km:mgz_xt->mgz_tv`
   (CONJUNCTS_THEN2 (LABEL_TAC "kh") (LABEL_TAC "k1" o CONJUNCT1))) THEN
  SUBGOAL_THEN
   `module_homomorphism (zp:mgz_zp ring)
     ((FST(Xm:mgz_xm),SND Xm),
      (FST(Vq:mgz_vq),(\a. SND Vq ((inc:mgz_zp->mgz_qp) a))))
     (km:mgz_xt->mgz_tv)`
  (LABEL_TAC "khp") THENL [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  USE_THEN "khp" (LABEL_TAC "kg" o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  USE_THEN "khp" (LABEL_TAC "kc" o REWRITE_RULE[FST] o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  USE_THEN "khp" (LABEL_TAC "kl" o BETA_RULE o
    MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
  (* the Hecke operators on V over the p-adic integers; the span of X *)
  USE_THEN "ac" (LABEL_TAC "fk" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  USE_THEN "fk" (LABEL_TAC "mj" o SPECL [`h:real->B`; `N:num`] o
    MATCH_MP MODULE_HECKE_MODULE_BAR) THEN
  MP_TAC(ISPECL
   [`jzero (k:B ring) (h:real->B) N`; `p:num`;
    `hecke_module_bar (k:B ring) (h:real->B) N`]
   RATIONAL_HECKE_REP_ENDOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rqh" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier zp
        ==> (inc:mgz_zp->mgz_qp) a IN ring_carrier qp`
  (LABEL_TAC "ic") THENL
   [USE_THEN "ih" (MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier hecke_alg
        ==> module_homomorphism (zp:mgz_zp ring)
             ((FST(Vq:mgz_vq),(\a. SND Vq ((inc:mgz_zp->mgz_qp) a))),
              (FST Vq,(\a. SND Vq (inc a))))
             ((rr:mgz_ha->mgz_tv->mgz_tv) t)`
  (LABEL_TAC "rzh") THENL
   [X_GEN_TAC `t:mgz_ha` THEN DISCH_THEN(LABEL_TAC "t") THEN
    USE_THEN "rqh" (MP_TAC o SPEC `t:mgz_ha`) THEN
    ANTS_TAC THENL [USE_THEN "t" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; module_homomorphism] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th])
     (LABEL_TAC "rl")) THEN
    MAP_EVERY X_GEN_TAC [`a:mgz_zp`; `x:mgz_tv`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a") (LABEL_TAC "x")) THEN
    USE_THEN "rl" MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "ic" MATCH_MP_TAC THEN USE_THEN "a" ACCEPT_TAC;
      USE_THEN "x" ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `zp:mgz_zp ring`; `ring_of_int (zp:mgz_zp ring)`;
    `Lg:mgz_la group`; `\(a:int) (x:mgz_la). group_zpow Lg x a`]
   BASE_CHANGE_MODULE_SPAN_UNIT) THEN
  USE_THEN "dXm" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "dun" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "spu")] THEN
  USE_THEN "unh" (LABEL_TAC "uc" o REWRITE_RULE[FST] o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  USE_THEN "mlt" (LABEL_TAC "hc" o MATCH_MP MODULE_SMUL) THEN
  (* km intertwines the base change of the lattice map with the operator *)
  SUBGOAL_THEN
   `!t z. t IN ring_carrier hecke_alg /\ z IN group_carrier(FST(Xm:mgz_xm))
          ==> base_change_map (integer_ring,(zp:mgz_zp ring)) (ring_of_int zp)
               (((Lg:mgz_la group),(\a x. group_zpow Lg x a)),
                (Lg,(\a x. group_zpow Lg x a)))
               ((he:mgz_tt->mgz_la->mgz_la) (gamma0_hecke_proj N t)) z IN
              group_carrier(FST Xm) /\
              (km:mgz_xt->mgz_tv)
               (base_change_map (integer_ring,zp) (ring_of_int zp)
                 ((Lg,(\a x. group_zpow Lg x a)),
                  (Lg,(\a x. group_zpow Lg x a)))
                 (he (gamma0_hecke_proj N t)) z) =
              (rr:mgz_ha->mgz_tv->mgz_tv) t (km z)`
  (LABEL_TAC "keq") THENL
   [MAP_EVERY X_GEN_TAC [`t:mgz_ha`; `z:mgz_xt`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "t") (LABEL_TAC "z")) THEN
    SUBGOAL_THEN
     `gamma0_hecke_proj N (t:mgz_ha) IN ring_carrier (Th:mgz_tt ring)`
    (LABEL_TAC "st") THENL
     [MP_TAC(SPEC `N:num` GAMMA0_HECKE_PROJ_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN USE_THEN "t" ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `gamma0_hecke_proj N (t:mgz_ha)`]
      GAMMA0_PERIOD_LATTICE_HECKE_END_INTEGER_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "hl") THEN
    MP_TAC(ISPECL
     [`integer_ring`; `zp:mgz_zp ring`; `ring_of_int (zp:mgz_zp ring)`;
      `Lg:mgz_la group`; `\(a:int) (x:mgz_la). group_zpow Lg x a`;
      `Lg:mgz_la group`; `\(a:int) (x:mgz_la). group_zpow Lg x a`;
      `(he:mgz_tt->mgz_la->mgz_la) (gamma0_hecke_proj N t)`]
     BASE_CHANGE_MAP) THEN
    USE_THEN "dXm" (fun th -> REWRITE_TAC[th]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ABBREV_TAC
     `bm = base_change_map (integer_ring,(zp:mgz_zp ring)) (ring_of_int zp)
            (((Lg:mgz_la group),(\a x. group_zpow Lg x a)),
             (Lg,(\a x. group_zpow Lg x a)))
            ((he:mgz_tt->mgz_la->mgz_la) (gamma0_hecke_proj N t))` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bh") (fun th ->
      USE_THEN "dun" (fun du -> LABEL_TAC "bu"
       (REWRITE_RULE[du; RING_1] (SPEC `ring_1 (zp:mgz_zp ring)` th))))) THEN
    USE_THEN "bh" (LABEL_TAC "bc" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER)
    THEN
    CONJ_TAC THENL
     [USE_THEN "bc" MATCH_MP_TAC THEN USE_THEN "z" ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`zp:mgz_zp ring`; `Xm:mgz_xm`;
      `(FST(Vq:mgz_vq),(\a:mgz_zp. SND Vq ((inc:mgz_zp->mgz_qp) a)))`;
      `(km:mgz_xt->mgz_tv) o (bm:mgz_xt->mgz_xt)`;
      `((rr:mgz_ha->mgz_tv->mgz_tv) t) o (km:mgz_xt->mgz_tv)`]
     SUBMODULE_EQUALIZER) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "mx" ACCEPT_TAC;
        USE_THEN "mvz" ACCEPT_TAC;
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `Xm:mgz_xm` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC
         `(FST(Vq:mgz_vq),(\a:mgz_zp. SND Vq ((inc:mgz_zp->mgz_qp) a)))` THEN
        CONJ_TAC THENL
         [USE_THEN "kh" ACCEPT_TAC;
          USE_THEN "rzh" MATCH_MP_TAC THEN USE_THEN "t" ACCEPT_TAC]];
      DISCH_THEN(LABEL_TAC "eqz")] THEN
    MP_TAC(ISPECL
     [`zp:mgz_zp ring`; `Xm:mgz_xm`;
      `IMAGE (un:mgz_la->mgz_xt) (group_carrier Lg)`;
      `{x | x IN group_carrier(FST(Xm:mgz_xm)) /\
            ((km:mgz_xt->mgz_tv) o (bm:mgz_xt->mgz_xt)) x =
            ((rr:mgz_ha->mgz_tv->mgz_tv) t o km) x}`]
     MODULE_SPAN_MINIMAL_GEN) THEN
    USE_THEN "spu" (fun th -> REWRITE_TAC[th]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "eqz" ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE; IN_ELIM_THM; o_THM] THEN
      X_GEN_TAC `z':mgz_xt` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zx") (X_CHOOSE_THEN `x:mgz_la`
       (CONJUNCTS_THEN2 SUBST_ALL_TAC (LABEL_TAC "x")))) THEN
      CONJ_TAC THENL [USE_THEN "zx" ACCEPT_TAC; ALL_TAC] THEN
      MG_LSIMP_TAC ["x"; "t"; "st"; "bu"; "k1"; "hc"; "fl"; "fc"; "psr"] [];
      DISCH_THEN(MP_TAC o SPEC `z:mgz_xt` o
        REWRITE_RULE[SUBSET; IN_ELIM_THM; o_THM]) THEN
      USE_THEN "z" (fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  (* a finite basis of the lattice, the basis of X; X is torsion free *)
  MP_TAC(SPEC `N:num` GAMMA0_PERIOD_LATTICE_GROUP_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bL:mgz_la->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "finl") (LABEL_TAC "basl"))) THEN
  MP_TAC(ISPECL
   [`integer_ring`; `zp:mgz_zp ring`; `ring_of_int (zp:mgz_zp ring)`;
    `((Lg:mgz_la group),(\a x. group_zpow Lg x a))`; `bL:mgz_la->bool`]
   MODULE_BASIS_BASE_CHANGE_MODULE) THEN
  USE_THEN "dXm" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "dun" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "basx" o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`zp:mgz_zp ring`; `FST(Xm:mgz_xm)`; `SND(Xm:mgz_xm)`;
    `IMAGE (un:mgz_la->mgz_xt) bL`] MODULE_BASIS_TORSION_FREE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[PAIR] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "idz" ACCEPT_TAC;
      USE_THEN "mx" ACCEPT_TAC;
      MATCH_MP_TAC FINITE_IMAGE THEN USE_THEN "finl" ACCEPT_TAC;
      USE_THEN "basx" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "xt0" o REWRITE_RULE[IN_ELIM_THM; IN_SING] o
    GEN_REWRITE_RULE I [EXTENSION] o REWRITE_RULE[module_torsion]) THEN
  MP_TAC(SPEC `p:num` PADIC_INTEGER_RING_CHAR) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RING_CHAR_EQ_0] THEN DISCH_THEN(LABEL_TAC "chz") THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(Xm:mgz_xm)) /\
        SND Xm (ring_of_num zp d) z = group_id(FST Xm)
        ==> z = group_id(FST Xm)`
  (LABEL_TAC "xtf") THENL
   [X_GEN_TAC `z:mgz_xt` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zx") (LABEL_TAC "e0")) THEN
    USE_THEN "xt0" (SUBST1_TAC o SYM o SPEC `z:mgz_xt`) THEN
    CONJ_TAC THENL [USE_THEN "zx" ACCEPT_TAC; ALL_TAC] THEN
    EXISTS_TAC `ring_of_num (zp:mgz_zp ring) d` THEN
    REWRITE_TAC[RING_OF_NUM] THEN
    USE_THEN "chz" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL [USE_THEN "d0" ACCEPT_TAC; USE_THEN "e0" ACCEPT_TAC];
    ALL_TAC] THEN
  (* km of a combination *)
  SUBGOAL_THEN
   `!(c:mgz_tt->mgz_zp) (gf:mgz_tt->mgz_xt).
        (!s. s IN bT
             ==> c s IN ring_carrier zp /\
                 gf s IN group_carrier(FST(Xm:mgz_xm)))
        ==> (km:mgz_xt->mgz_tv)
             (group_sum (FST Xm) bT (\s. SND Xm (c s) (gf s))) =
            group_sum (FST(Vq:mgz_vq)) bT
             (\s. SND Vq ((inc:mgz_zp->mgz_qp) (c s)) (km (gf s)))`
  (LABEL_TAC "ksum") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cg") THEN
    MP_TAC(ISPECL
     [`FST(Xm:mgz_xm)`; `FST(Vq:mgz_vq)`; `km:mgz_xt->mgz_tv`;
      `bT:mgz_tt->bool`;
      `\s:mgz_tt. SND(Xm:mgz_xm) ((c:mgz_tt->mgz_zp) s)
                                 ((gf:mgz_tt->mgz_xt) s)`]
     GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "mxp" (ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP);
        USE_THEN "mvp" (ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP);
        USE_THEN "kg" ACCEPT_TAC;
        MATCH_MP_TAC FINITE_RESTRICT THEN USE_THEN "fin" ACCEPT_TAC;
        X_GEN_TAC `s:mgz_tt` THEN DISCH_THEN(LABEL_TAC "s") THEN
        REWRITE_TAC[] THEN
        USE_THEN "mxp" (MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
        USE_THEN "cg" MATCH_MP_TAC THEN USE_THEN "s" ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `s:mgz_tt` THEN
    DISCH_THEN(LABEL_TAC "s") THEN REWRITE_TAC[o_THM] THEN
    USE_THEN "kl" MATCH_MP_TAC THEN USE_THEN "cg" MATCH_MP_TAC THEN
    USE_THEN "s" ACCEPT_TAC;
    ALL_TAC] THEN
  (* the multiples of an element of the lattice by the Hecke algebra, in X *)
  USE_THEN "unh" (LABEL_TAC "ul" o REWRITE_RULE[INTEGER_RING; IN_UNIV] o
    BETA_RULE o MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
  SUBGOAL_THEN
   `!x s. x IN group_carrier Lg /\ s IN ring_carrier Th
          ==> (un:mgz_la->mgz_xt) ((he:mgz_tt->mgz_la->mgz_la) s x) IN
              module_span (zp:mgz_zp ring) (Xm:mgz_xm)
                          (IMAGE (\s. un (he s x)) bT)`
  (LABEL_TAC "sub") THENL
   [MAP_EVERY X_GEN_TAC [`x:mgz_la`; `s:mgz_tt`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "x") (LABEL_TAC "s")) THEN
    ABBREV_TAC
     `sp = module_span (zp:mgz_zp ring) (Xm:mgz_xm)
            (IMAGE (\s:mgz_tt. (un:mgz_la->mgz_xt)
                      ((he:mgz_tt->mgz_la->mgz_la) s x)) bT)` THEN
    FIRST_X_ASSUM(LABEL_TAC "dsp") THEN
    MP_TAC(ISPECL
     [`zp:mgz_zp ring`; `Xm:mgz_xm`;
      `IMAGE (\s:mgz_tt. (un:mgz_la->mgz_xt)
                ((he:mgz_tt->mgz_la->mgz_la) s x)) bT`]
     SUBMODULE_MODULE_SPAN) THEN
    ANTS_TAC THENL [USE_THEN "mx" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "dsp" (fun th -> REWRITE_TAC[th]) THEN
    GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
    REWRITE_TAC[submodule] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sg") (LABEL_TAC "ssm")) THEN
    SUBGOAL_THEN
     `!u. u IN bT
          ==> (un:mgz_la->mgz_xt) ((he:mgz_tt->mgz_la->mgz_la) u x) IN
              (sp:mgz_xt->bool)`
    (LABEL_TAC "gin") THENL
     [X_GEN_TAC `u:mgz_tt` THEN DISCH_THEN(LABEL_TAC "u") THEN
      USE_THEN "dsp" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET_GEN THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN CONJ_TAC THENL
       [X_GEN_TAC `q:mgz_tt` THEN DISCH_THEN(LABEL_TAC "q") THEN
        USE_THEN "uc" MATCH_MP_TAC THEN USE_THEN "hc" MATCH_MP_TAC THEN
        CONJ_TAC THENL
         [USE_THEN "bsub" MATCH_MP_TAC THEN USE_THEN "q" ACCEPT_TAC;
          USE_THEN "x" ACCEPT_TAC];
        EXISTS_TAC `u:mgz_tt` THEN REWRITE_TAC[] THEN
        USE_THEN "u" ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`integer_ring`;
      `algebra_module (integer_ring,(Th:mgz_tt ring)) (ring_of_int Th)`;
      `bT:mgz_tt->bool`; `s:mgz_tt`] MODULE_BASIS_COORDINATES) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
        REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
        USE_THEN "fin" ACCEPT_TAC;
        USE_THEN "bas" ACCEPT_TAC;
        REWRITE_TAC[algebra_module; FST; RING_ADDITIVE_GROUP] THEN
        USE_THEN "s" ACCEPT_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[algebra_module; FST; SND; RING_ADDITIVE_GROUP; INTEGER_RING;
                IN_UNIV] THEN
    USE_THEN "fin" (fun th ->
      REWRITE_TAC[MATCH_MP GROUP_SUM_RING_ADDITIVE_GROUP th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:mgz_tt->int` SUBST1_TAC) THEN
    MP_TAC(ISPECL
     [`Th:mgz_tt ring`; `Lg:mgz_la group`; `he:mgz_tt->mgz_la->mgz_la`;
      `bT:mgz_tt->bool`;
      `\y:mgz_tt. ring_mul Th (ring_of_int Th ((c:mgz_tt->int) y)) y`;
      `x:mgz_la`] MODULE_RING_SUM_SMUL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "mlt" ACCEPT_TAC;
        USE_THEN "fin" ACCEPT_TAC;
        X_GEN_TAC `u:mgz_tt` THEN DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN
        REWRITE_TAC[RING_OF_INT] THEN USE_THEN "bsub" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "x" ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`Lg:mgz_la group`; `FST(Xm:mgz_xm)`; `un:mgz_la->mgz_xt`;
      `bT:mgz_tt->bool`;
      `\i:mgz_tt. (he:mgz_tt->mgz_la->mgz_la)
                   (ring_mul Th (ring_of_int Th ((c:mgz_tt->int) i)) i) x`]
     GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "ml" (ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP);
        USE_THEN "mxp" (ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP);
        USE_THEN "unh" (ACCEPT_TAC o
          MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM);
        MATCH_MP_TAC FINITE_RESTRICT THEN USE_THEN "fin" ACCEPT_TAC;
        X_GEN_TAC `u:mgz_tt` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        USE_THEN "hc" MATCH_MP_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_OF_INT] THEN
          USE_THEN "bsub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "x" ACCEPT_TAC]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC IN_SUBGROUP_SUM THEN
    CONJ_TAC THENL [USE_THEN "sg" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `u:mgz_tt` THEN REWRITE_TAC[o_THM] THEN
    DISCH_THEN(LABEL_TAC "u" o CONJUNCT1) THEN
    SUBGOAL_THEN
     `u IN ring_carrier (Th:mgz_tt ring) /\
      (he:mgz_tt->mgz_la->mgz_la) u x IN group_carrier Lg`
    (CONJUNCTS_THEN2 (LABEL_TAC "ut") (LABEL_TAC "hu")) THENL
     [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
       [USE_THEN "bsub" MATCH_MP_TAC THEN USE_THEN "u" ACCEPT_TAC;
        DISCH_TAC THEN USE_THEN "hc" MATCH_MP_TAC THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; USE_THEN "x" ACCEPT_TAC]];
      ALL_TAC] THEN
    USE_THEN "mlt" (fun th -> MG_LSIMP_TAC ["ut"; "x"; "hu"; "ul"]
     [MATCH_MP MODULE_MUL_SMUL th; MATCH_MP MODULE_OF_INT_SMUL th;
      RING_OF_INT]) THEN
    USE_THEN "ssm" MATCH_MP_TAC THEN REWRITE_TAC[RING_OF_INT] THEN
    USE_THEN "gin" MATCH_MP_TAC THEN USE_THEN "u" ACCEPT_TAC;
    ALL_TAC] THEN
  (* the multiples of v and of w in X, and km on their combinations *)
  USE_THEN "unh" (LABEL_TAC "ug" o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  USE_THEN "ug" (LABEL_TAC "um" o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[group_homomorphism]) THEN
  USE_THEN "kg" (LABEL_TAC "kmul" o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[group_homomorphism]) THEN
  SUBGOAL_THEN
   `(!s. s IN bT
         ==> (un:mgz_la->mgz_xt) ((he:mgz_tt->mgz_la->mgz_la) s v) IN
             group_carrier(FST(Xm:mgz_xm))) /\
    (!s. s IN bT
         ==> (un:mgz_la->mgz_xt) ((he:mgz_tt->mgz_la->mgz_la) s w) IN
             group_carrier(FST(Xm:mgz_xm)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "g0c") (LABEL_TAC "g1c")) THENL
   [CONJ_TAC THEN X_GEN_TAC `s:mgz_tt` THEN DISCH_THEN(LABEL_TAC "s") THEN
    MG_LSIMP_TAC ["s"; "bsub"; "v"; "w"; "hc"; "uc"] [];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. (!s. s IN bT ==> (a:mgz_tt->mgz_zp) s IN ring_carrier zp)
         ==> (km:mgz_xt->mgz_tv)
              (group_sum (FST(Xm:mgz_xm)) bT
                (\s. SND Xm (a s)
                      ((un:mgz_la->mgz_xt)
                        ((he:mgz_tt->mgz_la->mgz_la) s v)))) =
             group_sum (FST(Vq:mgz_vq)) bT
              (\s. SND Vq ((inc:mgz_zp->mgz_qp) (a s))
                    ((rr:mgz_ha->mgz_tv->mgz_tv) ((lf:mgz_tt->mgz_ha) s)
                       b0))) /\
    (!a. (!s. s IN bT ==> (a:mgz_tt->mgz_zp) s IN ring_carrier zp)
         ==> (km:mgz_xt->mgz_tv)
              (group_sum (FST(Xm:mgz_xm)) bT
                (\s. SND Xm (a s)
                      ((un:mgz_la->mgz_xt)
                        ((he:mgz_tt->mgz_la->mgz_la) s w)))) =
             group_sum (FST(Vq:mgz_vq)) bT
              (\s. SND Vq ((inc:mgz_zp->mgz_qp) (a s))
                    ((rr:mgz_ha->mgz_tv->mgz_tv) ((lf:mgz_tt->mgz_ha) s)
                       b1)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "ksv") (LABEL_TAC "ksw")) THENL
   [CONJ_TAC THEN X_GEN_TAC `a:mgz_tt->mgz_zp` THEN
    DISCH_THEN(LABEL_TAC "a") THENL
     [USE_THEN "ksum" (MP_TAC o SPECL
       [`a:mgz_tt->mgz_zp`;
        `\s:mgz_tt. (un:mgz_la->mgz_xt)
                    ((he:mgz_tt->mgz_la->mgz_la) s v)`]);
      USE_THEN "ksum" (MP_TAC o SPECL
       [`a:mgz_tt->mgz_zp`;
        `\s:mgz_tt. (un:mgz_la->mgz_xt)
                    ((he:mgz_tt->mgz_la->mgz_la) s w)`])] THEN
    REWRITE_TAC[] THEN
    (ANTS_TAC THENL
      [X_GEN_TAC `s:mgz_tt` THEN DISCH_THEN(LABEL_TAC "s") THEN
       MG_LSIMP_TAC ["s"; "a"; "g0c"; "g1c"] [];
       DISCH_THEN SUBST1_TAC]) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `s:mgz_tt` THEN
    DISCH_THEN(LABEL_TAC "s") THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MG_LSIMP_TAC ["s"; "bsub"; "v"; "w"; "hc"; "k1"; "fv"; "fw"] [];
    ALL_TAC] THEN
  (* d X lies in the sum of the spans of the two families *)
  ABBREV_TAC
   `sv = module_span (zp:mgz_zp ring) (Xm:mgz_xm)
          (IMAGE (\s:mgz_tt. (un:mgz_la->mgz_xt)
                    ((he:mgz_tt->mgz_la->mgz_la) s v)) bT)` THEN
  FIRST_X_ASSUM(LABEL_TAC "dsv") THEN
  ABBREV_TAC
   `sw = module_span (zp:mgz_zp ring) (Xm:mgz_xm)
          (IMAGE (\s:mgz_tt. (un:mgz_la->mgz_xt)
                    ((he:mgz_tt->mgz_la->mgz_la) s w)) bT)` THEN
  FIRST_X_ASSUM(LABEL_TAC "dsw") THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(Xm:mgz_xm))
        ==> SND Xm (ring_of_num zp d) z IN
            group_setmul (FST Xm) (sv:mgz_xt->bool) sw`
  (LABEL_TAC "dW") THENL
   [MP_TAC(ISPECL
     [`zp:mgz_zp ring`; `FST(Xm:mgz_xm)`; `SND(Xm:mgz_xm)`;
      `sv:mgz_xt->bool`; `sw:mgz_xt->bool`] SUBMODULE_GROUP_SETMUL) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "mx" ACCEPT_TAC;
        USE_THEN "dsv" (SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN USE_THEN "mx" ACCEPT_TAC;
        USE_THEN "dsw" (SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN USE_THEN "mx" ACCEPT_TAC];
      DISCH_THEN(LABEL_TAC "sW")] THEN
    MP_TAC(ISPECL
     [`zp:mgz_zp ring`; `FST(Xm:mgz_xm)`; `SND(Xm:mgz_xm)`;
      `ring_of_num (zp:mgz_zp ring) d`;
      `group_setmul (FST(Xm:mgz_xm)) (sv:mgz_xt->bool) sw`]
     SUBMODULE_SMUL_PREIMAGE) THEN
    REWRITE_TAC[PAIR; RING_OF_NUM] THEN ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "sP")] THEN
    MP_TAC(ISPECL
     [`zp:mgz_zp ring`; `Xm:mgz_xm`;
      `IMAGE (un:mgz_la->mgz_xt) (group_carrier Lg)`;
      `{x | x IN group_carrier(FST(Xm:mgz_xm)) /\
            SND Xm (ring_of_num zp d) x IN
            group_setmul (FST Xm) (sv:mgz_xt->bool) sw}`]
     MODULE_SPAN_MINIMAL_GEN) THEN
    USE_THEN "spu" (fun th -> REWRITE_TAC[th]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "sP" ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `z':mgz_xt` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zx") (X_CHOOSE_THEN `x:mgz_la`
       (CONJUNCTS_THEN2 SUBST_ALL_TAC (LABEL_TAC "x")))) THEN
      CONJ_TAC THENL [USE_THEN "zx" ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "gen" (MP_TAC o SPEC `x:mgz_la`) THEN
      ANTS_TAC THENL [USE_THEN "x" ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `s:mgz_tt` (X_CHOOSE_THEN `t:mgz_tt`
       (CONJUNCTS_THEN2 (LABEL_TAC "s") (CONJUNCTS_THEN2 (LABEL_TAC "t")
         (LABEL_TAC "xe"))))) THEN
      REWRITE_TAC[IN_GROUP_SETMUL] THEN
      MAP_EVERY EXISTS_TAC
       [`(un:mgz_la->mgz_xt) ((he:mgz_tt->mgz_la->mgz_la) s v)`;
        `(un:mgz_la->mgz_xt) ((he:mgz_tt->mgz_la->mgz_la) t w)`] THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "dsv" (SUBST1_TAC o SYM) THEN
        USE_THEN "sub" MATCH_MP_TAC THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "dsw" (SUBST1_TAC o SYM) THEN
        USE_THEN "sub" MATCH_MP_TAC THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "mxp" (fun th -> USE_THEN "ug" (fun ug ->
          MG_LSIMP_TAC ["x"; "zx"; "xe"; "s"; "t"; "v"; "w"; "hc"; "um"]
           [MATCH_MP MODULE_OF_NUM_SMUL th;
            GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW ug)]))];
      DISCH_THEN(fun th -> X_GEN_TAC `z:mgz_xt` THEN DISCH_TAC THEN
        MP_TAC(SPEC `z:mgz_xt`
         (REWRITE_RULE[SUBSET; IN_ELIM_THM] th))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* km is injective *)
  SUBGOAL_THEN
   `!a. a IN ring_carrier zp /\ (inc:mgz_zp->mgz_qp) a = ring_0 qp
        ==> a = ring_0 zp`
  (LABEL_TAC "inz") THENL
   [X_GEN_TAC `a:mgz_zp` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a") (LABEL_TAC "a0")) THEN
    USE_THEN "im" (MATCH_MP_TAC o CONJUNCT2 o
      REWRITE_RULE[ring_monomorphism]) THEN
    USE_THEN "ih" (fun th ->
      REWRITE_TAC[RING_0; MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(Xm:mgz_xm)) /\
        (km:mgz_xt->mgz_tv) z = group_id(FST(Vq:mgz_vq))
        ==> z = group_id(FST Xm)`
  (LABEL_TAC "kinj") THENL
   [X_GEN_TAC `z:mgz_xt` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "z") (LABEL_TAC "kz")) THEN
    USE_THEN "xtf" MATCH_MP_TAC THEN
    CONJ_TAC THENL [USE_THEN "z" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "dW" (MP_TAC o SPEC `z:mgz_xt`) THEN
    ANTS_TAC THENL [USE_THEN "z" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[IN_GROUP_SETMUL] THEN
    DISCH_THEN(X_CHOOSE_THEN `z0:mgz_xt` (X_CHOOSE_THEN `z1:mgz_xt`
     (CONJUNCTS_THEN2 (LABEL_TAC "z0") (CONJUNCTS_THEN2 (LABEL_TAC "z1")
       (LABEL_TAC "dz"))))) THEN
    MP_TAC(ISPECL
     [`zp:mgz_zp ring`; `FST(Xm:mgz_xm)`; `SND(Xm:mgz_xm)`;
      `\s:mgz_tt. (un:mgz_la->mgz_xt) ((he:mgz_tt->mgz_la->mgz_la) s v)`;
      `bT:mgz_tt->bool`; `z0:mgz_xt`] MODULE_SPAN_IMAGE_GROUP_SUM_TOTAL) THEN
    REWRITE_TAC[PAIR] THEN USE_THEN "dsv" (fun th -> REWRITE_TAC[th]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a0:mgz_tt->mgz_zp`
     (CONJUNCTS_THEN2 (LABEL_TAC "a0") (LABEL_TAC "z0e"))) THEN
    MP_TAC(ISPECL
     [`zp:mgz_zp ring`; `FST(Xm:mgz_xm)`; `SND(Xm:mgz_xm)`;
      `\s:mgz_tt. (un:mgz_la->mgz_xt) ((he:mgz_tt->mgz_la->mgz_la) s w)`;
      `bT:mgz_tt->bool`; `z1:mgz_xt`] MODULE_SPAN_IMAGE_GROUP_SUM_TOTAL) THEN
    REWRITE_TAC[PAIR] THEN USE_THEN "dsw" (fun th -> REWRITE_TAC[th]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a1:mgz_tt->mgz_zp`
     (CONJUNCTS_THEN2 (LABEL_TAC "a1") (LABEL_TAC "z1e"))) THEN
    SUBGOAL_THEN
     `(z0:mgz_xt) IN group_carrier(FST(Xm:mgz_xm)) /\
      (z1:mgz_xt) IN group_carrier(FST Xm)`
    (CONJUNCTS_THEN2 (LABEL_TAC "z0x") (LABEL_TAC "z1x")) THENL
     [USE_THEN "z0e" SUBST1_TAC THEN USE_THEN "z1e" SUBST1_TAC THEN
      REWRITE_TAC[GROUP_SUM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(km:mgz_xt->mgz_tv) z0 =
      group_sum (FST(Vq:mgz_vq)) bT
       (\s. SND Vq ((inc:mgz_zp->mgz_qp) ((a0:mgz_tt->mgz_zp) s))
             ((rr:mgz_ha->mgz_tv->mgz_tv) ((lf:mgz_tt->mgz_ha) s) b0)) /\
      (km:mgz_xt->mgz_tv) z1 =
      group_sum (FST(Vq:mgz_vq)) bT
       (\s. SND Vq ((inc:mgz_zp->mgz_qp) ((a1:mgz_tt->mgz_zp) s))
             ((rr:mgz_ha->mgz_tv->mgz_tv) ((lf:mgz_tt->mgz_ha) s) b1))`
    (CONJUNCTS_THEN2 (LABEL_TAC "kz0") (LABEL_TAC "kz1")) THENL
     [CONJ_TAC THENL
       [USE_THEN "z0e" SUBST1_TAC THEN USE_THEN "ksv" MATCH_MP_TAC THEN
        USE_THEN "a0" ACCEPT_TAC;
        USE_THEN "z1e" SUBST1_TAC THEN USE_THEN "ksw" MATCH_MP_TAC THEN
        USE_THEN "a1" ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "ind" (MP_TAC o SPECL
     [`\s:mgz_tt. (inc:mgz_zp->mgz_qp) ((a0:mgz_tt->mgz_zp) s)`;
      `\s:mgz_tt. (inc:mgz_zp->mgz_qp) ((a1:mgz_tt->mgz_zp) s)`]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `s:mgz_tt` THEN DISCH_THEN(LABEL_TAC "s") THEN
        MG_LSIMP_TAC ["s"; "a0"; "a1"; "ic"] [];
        ALL_TAC] THEN
      USE_THEN "kz0" (SUBST1_TAC o SYM) THEN
      USE_THEN "kz1" (SUBST1_TAC o SYM) THEN
      TRANS_TAC EQ_TRANS
       `(km:mgz_xt->mgz_tv) (SND(Xm:mgz_xm) (ring_of_num zp d) z)` THEN
      CONJ_TAC THENL
       [USE_THEN "dz" SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
        USE_THEN "kmul" MATCH_MP_TAC THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "mvp" (fun th -> MG_LSIMP_TAC ["z"; "kl"; "kz"; "ic"]
         [RING_OF_NUM; MATCH_MP MODULE_SMUL_ID th])];
      DISCH_THEN(LABEL_TAC "az")] THEN
    SUBGOAL_THEN
     `(z0:mgz_xt) = group_id(FST(Xm:mgz_xm)) /\
      (z1:mgz_xt) = group_id(FST Xm)`
    (CONJUNCTS_THEN2 (LABEL_TAC "z0i") (LABEL_TAC "z1i")) THENL
     [CONJ_TAC THENL
       [USE_THEN "z0e" SUBST1_TAC; USE_THEN "z1e" SUBST1_TAC] THEN
      TRANS_TAC EQ_TRANS
       `group_sum (FST(Xm:mgz_xm)) bT (\s:mgz_tt. group_id(FST Xm))` THEN
      (CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[GROUP_SUM_ID]]) THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `s:mgz_tt` THEN
      DISCH_THEN(LABEL_TAC "s") THEN REWRITE_TAC[] THEN
      USE_THEN "az" (MP_TAC o SPEC `s:mgz_tt`) THEN
      (ANTS_TAC THENL [USE_THEN "s" ACCEPT_TAC; ALL_TAC]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "i0") (LABEL_TAC "i1")) THEN
      USE_THEN "mxp" (fun th ->
        MG_LSIMP_TAC ["s"; "a0"; "a1"; "i0"; "i1"; "inz"; "g0c"; "g1c"]
         [MATCH_MP MODULE_0_SMUL th]);
      ALL_TAC] THEN
    USE_THEN "dz" SUBST1_TAC THEN
    MG_LSIMP_TAC ["z0i"; "z1i"] [GROUP_MUL_LID; GROUP_ID];
    ALL_TAC] THEN
  (* V has no torsion; the Tate module inside V; sums in V *)
  MP_TAC(ISPECL
   [`hecke_alg`; `jzero (k:B ring) (h:real->B) N`;
    `hecke_module_bar (k:B ring) (h:real->B) N`; `p:num`]
   TATE_HECKE_REP_IN_TATE_MODULE) THEN
  REWRITE_TAC[thr] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rt") THEN
  SUBGOAL_THEN
   `!a y. a IN ring_carrier qp /\ ~(a = ring_0 qp) /\
          y IN group_carrier(FST(Vq:mgz_vq)) /\
          SND Vq a y = group_id(FST Vq)
          ==> y = group_id(FST Vq)`
  (LABEL_TAC "vtf") THENL
   [MAP_EVERY X_GEN_TAC [`a:mgz_qp`; `y:mgz_tv`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a") (CONJUNCTS_THEN2
     (LABEL_TAC "an") (CONJUNCTS_THEN2 (LABEL_TAC "y") (LABEL_TAC "ay")))) THEN
    SUBGOAL_THEN
     `ring_inv qp (a:mgz_qp) IN ring_carrier qp /\
      ring_mul qp (ring_inv qp a) a = ring_1 qp`
    (CONJUNCTS_THEN2 (LABEL_TAC "ia") (LABEL_TAC "im1")) THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_INV THEN USE_THEN "a" ACCEPT_TAC;
        MATCH_MP_TAC FIELD_MUL_LINV THEN REPEAT CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `SND(Vq:mgz_vq) (ring_inv qp a) (SND Vq a y)` THEN
    CONJ_TAC THENL
     [USE_THEN "mvp" (fun th -> MG_LSIMP_TAC ["a"; "ia"; "y"; "im1"]
       [GSYM(MATCH_MP MODULE_MUL_SMUL th); MATCH_MP MODULE_1_SMUL th]);
      USE_THEN "ay" SUBST1_TAC THEN
      USE_THEN "mvp" (MATCH_MP_TAC o MATCH_MP MODULE_SMUL_ID) THEN
      USE_THEN "ia" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "jh" (LABEL_TAC "tsub" o BETA_RULE o REWRITE_RULE[FST] o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  USE_THEN "jh" (LABEL_TAC "tl" o BETA_RULE o
    MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
  SUBGOAL_THEN
   `!c (q:mgz_tt->mgz_qp) (ef:mgz_tt->mgz_tv).
        c IN ring_carrier qp /\
        (!s. s IN bT
             ==> q s IN ring_carrier qp /\
                 ef s IN group_carrier(FST(Vq:mgz_vq)))
        ==> SND Vq c (group_sum (FST Vq) bT (\s. SND Vq (q s) (ef s))) =
            group_sum (FST Vq) bT (\s. SND Vq (ring_mul qp (q s) c) (ef s))`
  (LABEL_TAC "vsum") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c") (LABEL_TAC "qe")) THEN
    MP_TAC(ISPECL
     [`FST(Vq:mgz_vq)`; `FST(Vq:mgz_vq)`; `SND(Vq:mgz_vq) (c:mgz_qp)`;
      `bT:mgz_tt->bool`;
      `\s:mgz_tt. SND(Vq:mgz_vq) ((q:mgz_tt->mgz_qp) s)
                                 ((ef:mgz_tt->mgz_tv) s)`]
     GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "mvp" (ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP);
        USE_THEN "mvp" (ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP);
        MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
        EXISTS_TAC `qp:mgz_qp ring` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC FINITE_RESTRICT THEN USE_THEN "fin" ACCEPT_TAC;
        X_GEN_TAC `s:mgz_tt` THEN DISCH_THEN(LABEL_TAC "s") THEN
        REWRITE_TAC[] THEN
        USE_THEN "mvp" (MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
        USE_THEN "qe" MATCH_MP_TAC THEN USE_THEN "s" ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `s:mgz_tt` THEN
    DISCH_THEN(LABEL_TAC "s") THEN REWRITE_TAC[o_THM] THEN
    USE_THEN "qe" (MP_TAC o SPEC `s:mgz_tt`) THEN
    ANTS_TAC THENL [USE_THEN "s" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "qs") (LABEL_TAC "es")) THEN
    USE_THEN "mvp" (fun th -> MG_LSIMP_TAC ["c"; "qs"; "es"]
     [GSYM(MATCH_MP MODULE_MUL_SMUL th)]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* a power of p carries every element of V into km X *)
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(Vq:mgz_vq))
        ==> ?m z. z IN group_carrier(FST(Xm:mgz_xm)) /\
                  (km:mgz_xt->mgz_tv) z = SND Vq (ring_of_num qp (p EXP m)) y`
  (LABEL_TAC "d1a") THENL
   [X_GEN_TAC `y:mgz_tv` THEN DISCH_THEN(LABEL_TAC "y") THEN
    USE_THEN "span" (MP_TAC o SPEC `y:mgz_tv`) THEN
    ANTS_TAC THENL [USE_THEN "y" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q0:mgz_tt->mgz_qp`
     (X_CHOOSE_THEN `q1:mgz_tt->mgz_qp`
       (CONJUNCTS_THEN2 (LABEL_TAC "qq") (LABEL_TAC "ye")))) THEN
    MP_TAC(ISPECL
     [`p:num`; `(bT:mgz_tt->bool) CROSS (:bool)`;
      `\x:mgz_tt#bool. if SND x then (q0:mgz_tt->mgz_qp) (FST x)
                       else (q1:mgz_tt->mgz_qp) (FST x)`]
     PADIC_NUMBER_FIELD_COMMON_DENOMINATOR) THEN
    ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_UNIV; FST; SND] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_CROSS THEN REWRITE_TAC[FINITE_BOOL] THEN
        USE_THEN "fin" ACCEPT_TAC;
        MAP_EVERY X_GEN_TAC [`s:mgz_tt`; `b:bool`] THEN
        DISCH_THEN(LABEL_TAC "s") THEN COND_CASES_TAC THEN
        MG_LSIMP_TAC ["s"; "qq"] []];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num`
     (X_CHOOSE_THEN `a:mgz_tt#bool->mgz_zp` (LABEL_TAC "aj"))) THEN
    SUBGOAL_THEN
     `(!s. s IN bT
           ==> (a:mgz_tt#bool->mgz_zp) (s,T) IN ring_carrier zp /\
               ring_mul qp ((q0:mgz_tt->mgz_qp) s)
                           (ring_of_num qp (p EXP m)) =
               (inc:mgz_zp->mgz_qp) (a (s,T))) /\
      (!s. s IN bT
           ==> (a:mgz_tt#bool->mgz_zp) (s,F) IN ring_carrier zp /\
               ring_mul qp ((q1:mgz_tt->mgz_qp) s)
                           (ring_of_num qp (p EXP m)) =
               (inc:mgz_zp->mgz_qp) (a (s,F)))`
    (CONJUNCTS_THEN2 (LABEL_TAC "ajt") (LABEL_TAC "ajf")) THENL
     [CONJ_TAC THEN X_GEN_TAC `s:mgz_tt` THEN DISCH_TAC THENL
       [USE_THEN "aj" (MP_TAC o SPECL [`s:mgz_tt`; `T`]);
        USE_THEN "aj" (MP_TAC o SPECL [`s:mgz_tt`; `F`])] THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]]);
      ALL_TAC] THEN
    ABBREV_TAC
     `z0 = group_sum (FST(Xm:mgz_xm)) bT
            (\s. SND Xm ((a:mgz_tt#bool->mgz_zp) (s,T))
                  ((un:mgz_la->mgz_xt)
                    ((he:mgz_tt->mgz_la->mgz_la) s v)))` THEN
    FIRST_X_ASSUM(LABEL_TAC "dz0") THEN
    ABBREV_TAC
     `z1 = group_sum (FST(Xm:mgz_xm)) bT
            (\s. SND Xm ((a:mgz_tt#bool->mgz_zp) (s,F))
                  ((un:mgz_la->mgz_xt)
                    ((he:mgz_tt->mgz_la->mgz_la) s w)))` THEN
    FIRST_X_ASSUM(LABEL_TAC "dz1") THEN
    SUBGOAL_THEN
     `(z0:mgz_xt) IN group_carrier(FST(Xm:mgz_xm)) /\
      (z1:mgz_xt) IN group_carrier(FST Xm)`
    (CONJUNCTS_THEN2 (LABEL_TAC "z0x") (LABEL_TAC "z1x")) THENL
     [USE_THEN "dz0" (SUBST1_TAC o SYM) THEN
      USE_THEN "dz1" (SUBST1_TAC o SYM) THEN REWRITE_TAC[GROUP_SUM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(km:mgz_xt->mgz_tv) z0 =
      group_sum (FST(Vq:mgz_vq)) bT
       (\s. SND Vq ((inc:mgz_zp->mgz_qp) ((a:mgz_tt#bool->mgz_zp) (s,T)))
             ((rr:mgz_ha->mgz_tv->mgz_tv) ((lf:mgz_tt->mgz_ha) s) b0)) /\
      (km:mgz_xt->mgz_tv) z1 =
      group_sum (FST(Vq:mgz_vq)) bT
       (\s. SND Vq ((inc:mgz_zp->mgz_qp) ((a:mgz_tt#bool->mgz_zp) (s,F)))
             ((rr:mgz_ha->mgz_tv->mgz_tv) ((lf:mgz_tt->mgz_ha) s) b1))`
    (CONJUNCTS_THEN2 (LABEL_TAC "kz0") (LABEL_TAC "kz1")) THENL
     [CONJ_TAC THENL
       [USE_THEN "dz0" (SUBST1_TAC o SYM) THEN
        USE_THEN "ksv" (MP_TAC o SPEC
         `\s:mgz_tt. (a:mgz_tt#bool->mgz_zp) (s,T)`);
        USE_THEN "dz1" (SUBST1_TAC o SYM) THEN
        USE_THEN "ksw" (MP_TAC o SPEC
         `\s:mgz_tt. (a:mgz_tt#bool->mgz_zp) (s,F)`)] THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `s:mgz_tt` THEN DISCH_THEN(LABEL_TAC "s") THEN
      MG_LSIMP_TAC ["s"; "ajt"; "ajf"] [];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `group_mul (FST(Xm:mgz_xm)) z0 z1`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. s IN bT
          ==> (rr:mgz_ha->mgz_tv->mgz_tv) ((lf:mgz_tt->mgz_ha) s) b0 IN
              group_carrier(FST(Vq:mgz_vq)) /\
              rr (lf s) b1 IN group_carrier(FST Vq)`
    (LABEL_TAC "ev") THENL
     [X_GEN_TAC `s:mgz_tt` THEN DISCH_THEN(LABEL_TAC "s") THEN
      USE_THEN "mhv" (fun th ->
        MG_LSIMP_TAC ["s"; "lfb"; "b0"; "b1"] [MATCH_MP MODULE_SMUL th]);
      ALL_TAC] THEN
    USE_THEN "kmul" (fun th -> USE_THEN "z0x" (fun t0 -> USE_THEN "z1x"
     (fun t1 -> REWRITE_TAC[MATCH_MP th (CONJ t0 t1)]))) THEN
    USE_THEN "kz0" SUBST1_TAC THEN USE_THEN "kz1" SUBST1_TAC THEN
    USE_THEN "ye" SUBST1_TAC THEN
    USE_THEN "mvp" (fun th -> MG_LSIMP_TAC ["vsum"; "qq"; "ev"]
     [MATCH_MP MODULE_SMUL_MUL th; GROUP_SUM; RING_OF_NUM]) THEN
    BINOP_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `s:mgz_tt` THEN
    DISCH_THEN(LABEL_TAC "s") THEN REWRITE_TAC[] THEN
    MG_LSIMP_TAC ["s"; "ajt"; "ajf"] [];
    ALL_TAC] THEN
  (* a power of p carries the Tate module into km X *)
  LABEL_TAC "icn"
   (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
     (ASSUME `ring_homomorphism (zp:mgz_zp ring,qp:mgz_qp ring)
                (inc:mgz_zp->mgz_qp)`)) THEN
  MP_TAC(ISPECL [`jzero (k:B ring) (h:real->B) N`; `p:num`]
    TATE_MODULE_FINITE_FREE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC JZERO_TORSION_FINITE THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "pp" (ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:mgz_tv->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "fins") (LABEL_TAC "bass")) o CONJUNCT2) THEN
  USE_THEN "bass" (LABEL_TAC "bst" o REWRITE_RULE[SUBSET] o
    MATCH_MP MODULE_BASIS_SUBSET) THEN
  SUBGOAL_THEN
   `?m. !x. x IN bs
            ==> x IN bs /\
                ?z. z IN group_carrier(FST(Xm:mgz_xm)) /\
                    (km:mgz_xt->mgz_tv) z =
                    SND(Vq:mgz_vq)
                     ((inc:mgz_zp->mgz_qp) (ring_of_num zp (p EXP m))) x`
  (X_CHOOSE_THEN `m:num` (LABEL_TAC "um1")) THENL
   [MATCH_MP_TAC FINITE_UNIFORM_EXPONENT THEN REPEAT CONJ_TAC THENL
     [USE_THEN "fins" ACCEPT_TAC;
      X_GEN_TAC `x:mgz_tv` THEN DISCH_THEN(LABEL_TAC "x") THEN
      USE_THEN "x" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "icn" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "d1a" MATCH_MP_TAC THEN USE_THEN "tsub" MATCH_MP_TAC THEN
      USE_THEN "bst" MATCH_MP_TAC THEN USE_THEN "x" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`x:mgz_tv`; `n:num`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "x") (X_CHOOSE_THEN `z:mgz_xt`
       (CONJUNCTS_THEN2 (LABEL_TAC "z") (LABEL_TAC "kz")))) THEN
      CONJ_TAC THENL [USE_THEN "x" ACCEPT_TAC; ALL_TAC] THEN
      EXISTS_TAC `SND(Xm:mgz_xm) (ring_of_num zp p) z` THEN CONJ_TAC THENL
       [USE_THEN "mxp" (MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
        REWRITE_TAC[RING_OF_NUM] THEN USE_THEN "z" ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "mvp" (fun mv -> USE_THEN "ih" (fun ih ->
        MG_LSIMP_TAC ["z"; "kz"; "kl"; "x"; "bst"; "tsub"; "ic"]
         [EXP; RING_OF_NUM_MUL; RING_OF_NUM;
          MATCH_MP RING_HOMOMORPHISM_MUL ih; MATCH_MP MODULE_MUL_SMUL mv]))];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`zp:mgz_zp ring`; `Tm:mgz_tv group`; `ts:mgz_zp->mgz_tv->mgz_tv`;
    `FST(Xm:mgz_xm)`; `SND(Xm:mgz_xm)`; `FST(Vq:mgz_vq)`;
    `\a:mgz_zp. SND(Vq:mgz_vq) ((inc:mgz_zp->mgz_qp) a)`;
    `\x:mgz_tv. x`; `km:mgz_xt->mgz_tv`;
    `ring_of_num (zp:mgz_zp ring) (p EXP m)`; `bs:mgz_tv->bool`]
   MODULE_SPAN_SCALED_IMAGE) THEN
  REWRITE_TAC[RING_OF_NUM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "mt" ACCEPT_TAC;
      USE_THEN "mx" ACCEPT_TAC;
      USE_THEN "mvz" ACCEPT_TAC;
      USE_THEN "jh" ACCEPT_TAC;
      USE_THEN "kh" ACCEPT_TAC;
      USE_THEN "bass" (ACCEPT_TAC o CONJUNCT2 o REWRITE_RULE[module_basis]);
      X_GEN_TAC `x:mgz_tv` THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      DISCH_THEN(fun th -> USE_THEN "um1" (MP_TAC o C MATCH_MP th)) THEN
      SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "cof")] THEN
  (* a power of p carries km X into the Tate module *)
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(Vq:mgz_vq))
        ==> ?n. SND Vq (ring_of_num qp (p EXP n)) y IN group_carrier Tm`
  (LABEL_TAC "d2a") THENL
   [X_GEN_TAC `y:mgz_tv` THEN DISCH_THEN(LABEL_TAC "y") THEN
    MP_TAC(ISPECL [`jzero (k:B ring) (h:real->B) N`; `p:num`; `y:mgz_tv`]
      IN_RATIONAL_TATE_MODULE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (LABEL_TAC "yk") o CONJUNCT2) THEN
    EXISTS_TAC `n:num` THEN
    MP_TAC(ISPECL
     [`jzero (k:B ring) (h:real->B) N`; `p:num`; `y:mgz_tv`; `n:num`]
     RATIONAL_TATE_MODULE_PRIME_POWER_MULTIPLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th; CONJUNCT1 th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN IMAGE (un:mgz_la->mgz_xt) bL
        ==> z IN group_carrier(FST(Xm:mgz_xm))`
  (LABEL_TAC "bxc") THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `x:mgz_la` THEN DISCH_TAC THEN
    USE_THEN "uc" MATCH_MP_TAC THEN
    USE_THEN "basl" (MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?n. !z. z IN IMAGE (un:mgz_la->mgz_xt) bL
            ==> z IN IMAGE un bL /\
                SND(Vq:mgz_vq)
                 ((inc:mgz_zp->mgz_qp) (ring_of_num zp (p EXP n)))
                 ((km:mgz_xt->mgz_tv) z) IN group_carrier Tm`
  (X_CHOOSE_THEN `n:num` (LABEL_TAC "um2")) THENL
   [MATCH_MP_TAC FINITE_UNIFORM_EXPONENT THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN USE_THEN "finl" ACCEPT_TAC;
      X_GEN_TAC `z:mgz_xt` THEN DISCH_THEN(LABEL_TAC "z") THEN
      USE_THEN "z" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "icn" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "d2a" MATCH_MP_TAC THEN USE_THEN "kc" MATCH_MP_TAC THEN
      USE_THEN "bxc" MATCH_MP_TAC THEN USE_THEN "z" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`z:mgz_xt`; `n:num`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "z") (LABEL_TAC "yt")) THEN
      CONJ_TAC THENL [USE_THEN "z" ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `SND(Vq:mgz_vq) ((inc:mgz_zp->mgz_qp) (ring_of_num zp (p EXP SUC n)))
         ((km:mgz_xt->mgz_tv) z) =
        (ts:mgz_zp->mgz_tv->mgz_tv) (ring_of_num zp p)
         (SND Vq (inc (ring_of_num zp (p EXP n))) (km z))`
      SUBST1_TAC THENL
       [USE_THEN "mvp" (fun mv -> USE_THEN "ih" (fun ih ->
          MG_LSIMP_TAC ["z"; "yt"; "tl"; "bxc"; "kc"; "ic"]
           [EXP; RING_OF_NUM_MUL; RING_OF_NUM;
            MATCH_MP RING_HOMOMORPHISM_MUL ih; MATCH_MP MODULE_MUL_SMUL mv]));
        USE_THEN "mt" (MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
        REWRITE_TAC[RING_OF_NUM] THEN USE_THEN "yt" ACCEPT_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`zp:mgz_zp ring`; `FST(Xm:mgz_xm)`; `SND(Xm:mgz_xm)`;
    `Tm:mgz_tv group`; `ts:mgz_zp->mgz_tv->mgz_tv`; `FST(Vq:mgz_vq)`;
    `\a:mgz_zp. SND(Vq:mgz_vq) ((inc:mgz_zp->mgz_qp) a)`;
    `km:mgz_xt->mgz_tv`; `\x:mgz_tv. x`;
    `ring_of_num (zp:mgz_zp ring) (p EXP n)`;
    `IMAGE (un:mgz_la->mgz_xt) bL`] MODULE_SPAN_SCALED_IMAGE) THEN
  REWRITE_TAC[RING_OF_NUM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "mx" ACCEPT_TAC;
      USE_THEN "mt" ACCEPT_TAC;
      USE_THEN "mvz" ACCEPT_TAC;
      USE_THEN "kh" ACCEPT_TAC;
      USE_THEN "jh" ACCEPT_TAC;
      USE_THEN "basx" (MP_TAC o
        GEN_REWRITE_RULE (RATOR_CONV o RAND_CONV) [GSYM PAIR]) THEN
      REWRITE_TAC[module_basis] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      REWRITE_TAC[];
      X_GEN_TAC `z:mgz_xt` THEN DISCH_THEN(LABEL_TAC "z" o CONJUNCT1) THEN
      EXISTS_TAC
       `SND(Vq:mgz_vq) ((inc:mgz_zp->mgz_qp) (ring_of_num zp (p EXP n)))
         ((km:mgz_xt->mgz_tv) z)` THEN
      REWRITE_TAC[] THEN USE_THEN "um2" (MP_TAC o SPEC `z:mgz_xt`) THEN
      ANTS_TAC THENL
       [USE_THEN "z" ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]];
    DISCH_THEN(LABEL_TAC "cof'")] THEN
  (* the quasi-inverse of km on the Tate module *)
  USE_THEN "jh" (LABEL_TAC "idt" o BETA_RULE o CONJUNCT1 o CONJUNCT2 o
    REWRITE_RULE[group_homomorphism] o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`zp:mgz_zp ring`; `Tm:mgz_tv group`; `ts:mgz_zp->mgz_tv->mgz_tv`;
    `FST(Xm:mgz_xm)`; `SND(Xm:mgz_xm)`; `FST(Vq:mgz_vq)`;
    `\a:mgz_zp. SND(Vq:mgz_vq) ((inc:mgz_zp->mgz_qp) a)`;
    `\x:mgz_tv. x`; `km:mgz_xt->mgz_tv`;
    `ring_of_num (zp:mgz_zp ring) (p EXP m)`;
    `ring_of_num (zp:mgz_zp ring) (p EXP n)`]
   MODULE_QUASI_INVERSE_COMMON_TARGET) THEN
  REWRITE_TAC[RING_OF_NUM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "mt" ACCEPT_TAC;
      USE_THEN "mx" ACCEPT_TAC;
      USE_THEN "mvz" ACCEPT_TAC;
      USE_THEN "jh" ACCEPT_TAC;
      USE_THEN "kh" ACCEPT_TAC;
      X_GEN_TAC `x:mgz_tv` THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN CONV_TAC SYM_CONV THEN
      USE_THEN "idt" ACCEPT_TAC;
      USE_THEN "kinj" ACCEPT_TAC;
      X_GEN_TAC `y:mgz_tv` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "y") (LABEL_TAC "e0")) THEN
      USE_THEN "vtf" MATCH_MP_TAC THEN
      EXISTS_TAC `(inc:mgz_zp->mgz_qp) (ring_of_num zp (p EXP m))` THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "ic" MATCH_MP_TAC THEN REWRITE_TAC[RING_OF_NUM];
        USE_THEN "icn" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "chq" (fun th ->
          REWRITE_TAC[REWRITE_RULE[RING_CHAR_EQ_0] th]) THEN
        REWRITE_TAC[EXP_EQ_0] THEN
        USE_THEN "pp" (fun th -> REWRITE_TAC[MATCH_MP PRIME_IMP_NZ th]);
        USE_THEN "y" ACCEPT_TAC;
        USE_THEN "e0" ACCEPT_TAC];
      USE_THEN "cof" ACCEPT_TAC;
      USE_THEN "cof'" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:mgz_tv->mgz_xt`
   (CONJUNCTS_THEN2 (LABEL_TAC "eh") (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "einj") (CONJUNCTS_THEN2 (LABEL_TAC "ecof")
       (LABEL_TAC "eeq")))))) THEN
  MAP_EVERY EXISTS_TAC [`e:mgz_tv->mgz_xt`; `m + n:num`] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "eh" ACCEPT_TAC;
    USE_THEN "einj" ACCEPT_TAC;
    REWRITE_TAC[EXP_ADD; RING_OF_NUM_MUL] THEN USE_THEN "ecof" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`t:mgz_ha`; `x:mgz_tv`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "t") (LABEL_TAC "x")) THEN
    USE_THEN "eeq" (MP_TAC o SPECL
     [`(rr:mgz_ha->mgz_tv->mgz_tv) t`;
      `base_change_map (integer_ring,(zp:mgz_zp ring)) (ring_of_int zp)
        (((Lg:mgz_la group),(\a x. group_zpow Lg x a)),
         (Lg,(\a x. group_zpow Lg x a)))
        ((he:mgz_tt->mgz_la->mgz_la) (gamma0_hecke_proj N t))`;
      `(rr:mgz_ha->mgz_tv->mgz_tv) t`]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [X_GEN_TAC `y:mgz_tv` THEN DISCH_TAC THEN
        USE_THEN "rt" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `z:mgz_xt` THEN DISCH_TAC THEN
        USE_THEN "keq" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `y:mgz_tv` THEN DISCH_TAC THEN
        USE_THEN "rzh" (MP_TAC o SPEC `t:mgz_ha`) THEN
        ANTS_TAC THENL [USE_THEN "t" ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPECL
         [`ring_of_num (zp:mgz_zp ring) (p EXP m)`; `y:mgz_tv`] o
         MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
        REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN MATCH_MP_TAC THEN USE_THEN "x" ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The type abbreviations go; the interface and the flag are restored.       *)
(* ------------------------------------------------------------------------- *)

do_list remove_type_abbrev
 ["mgz_cl"; "mgz_zp"; "mgz_qp"; "mgz_la"; "mgz_tt"; "mgz_ha"; "mgz_xt";
  "mgz_tv"; "mgz_vq"; "mgz_xm"];;
the_interface := mg_jzero_period_isogeny_saved_interface;;
type_invention_error := mg_jzero_period_isogeny_saved_tie;;
