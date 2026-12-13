(* ========================================================================= *)
(* The Tate module of J_0(N) inside the period lattice up to a power of p:   *)
(* the two lemmas by which the statements that used an isomorphism of the    *)
(* Tate module with Z_p (x) (the period lattice of Gamma_0(N)) read an       *)
(* injective homomorphism e of Z_p-modules whose image holds p^m times the   *)
(* target and that carries the Hecke operators to those of the lattice       *)
(* (JZERO_TATE_MODULE_PERIOD_LATTICE_ISOGENY).                               *)
(*                                                                           *)
(* 1. An injective homomorphism f : M -> N of modules whose image holds a N  *)
(* has a quasi-inverse g with f o g = a and g o f = a                        *)
(* (MODULE_HOMOMORPHISM_QUASI_INVERSE); two homomorphisms whose composites   *)
(* are the multiplication by a unit are isomorphisms                         *)
(* (MODULE_ISOMORPHISM_UNIT_QUASI_INVERSE); so the base change of f along a  *)
(* ring homomorphism h with h a a unit is an isomorphism                     *)
(* (MODULE_ISOMORPHISM_BASE_CHANGE_MAP_UNIT_MULTIPLE). Operators u on M and  *)
(* u' on N with f o u = u' o f: u is                                         *)
(* an endomorphism (MODULE_ENDOMORPHISM_INJECTIVE_PULLBACK) and the base     *)
(* changes commute (BASE_CHANGE_MAP_COMMUTE). An isomorphism that carries    *)
(* one family of operators to another maps common eigenspace onto common     *)
(* eigenspace, with bases of the same sizes (MODULE_COMMON_EIGENSPACE_       *)
(* ISOMORPHIC_IMAGE, _ISOMORPHIC_BASIS); hence the same for the base         *)
(* changes of M and N (MODULE_COMMON_EIGENSPACE_BASE_CHANGE_UNIT_MULTIPLE,   *)
(* BASE_CHANGE_MAP_UNIT_MULTIPLE_EIGEN). If q^m N lies in f(M), N has no     *)
(* torsion and u maps M into q M, then the (m+1)-th iterate of u' maps N     *)
(* into q N (MODULE_ENDOMORPHISM_ITER_MULTIPLE).                             *)
(*                                                                           *)
(* 2. PERIOD_ISOGENY_EIGENPLANE_TRANSPORT: for a module (tg,sm) over the     *)
(* p-adic integers with such a map ev into a module xm and operators opt t,  *)
(* opx t (t in hecke_alg) that ev intertwines, and a field fK of             *)
(* characteristic 0 over the p-adic integers: if in fK (x) xm the common     *)
(* eigenspace of the opx (hecke_gen l), l in gl, at the eigenvalues          *)
(* ph (a_l) has a basis of size 2 that the operators of the eigen-ideal      *)
(* kill, then the same holds in fK (x) tg for the opt t.                     *)
(*                                                                           *)
(* 3. JZERO_TORSION_KILLER_LATTICE_POW_MULTIPLE: for the exponent m of that  *)
(* theorem, an element a of hecke_alg that kills the classes of order p of   *)
(* J_0(M) has an image s in the Hecke algebra of the cusp forms whose power  *)
(* s^(m+1) maps the period lattice into p times itself.                      *)
(* JZERO_TORSION_KILLER_LATTICE_DECOMPOSITION: if moreover a + i = 1, every  *)
(* element of the lattice is p v + i w with v and w in the lattice.          *)
(*                                                                           *)
(* The two theorems of 3 use JZERO_TATE_MODULE_PERIOD_LATTICE_ISOGENY        *)
(* (FLT/mg_jzero_period_isogeny.ml). No new definitions. Numeral             *)
(* priority: num, pinned after the needs lines (the calls between the needs  *)
(* lines fix the order under which a needed file is read); the interface is  *)
(* restored at the end.                                                      *)
(* ========================================================================= *)

let mg_jzero_period_exchange_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_jzero_period_isogeny.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_rb_finmod.ml";;
type_invention_error := false;;
needs "FLT/mg_period_lattice_hecke.ml";;
type_invention_error := false;;
needs "FLT/mg_eigenplane_lin.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eigenideal.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/tatemodulefree.ml";;

let mg_jzero_period_exchange_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The instance at the terms tms of the assumption with the label l (a       *)
(* universally quantified implication): its antecedent is proved by          *)
(* rewriting with the assumptions that have the labels ls, and the           *)
(* consequent goes to ttac.                                                  *)
(* ------------------------------------------------------------------------- *)

let MG_PX_INST_THEN (l:string) (tms:term list) (ls:string list)
                    (ttac:thm_tactic) : tactic =
  fun (asl,w) ->
    let named s =
      try assoc s asl
      with Failure _ -> failwith("MG_PX_INST_THEN: no assumption " ^ s) in
    let ith = ISPECL tms (named l) in
    if is_imp(concl ith) then
      let ant = lhand(concl ith) in
      let ath =
        try TAC_PROOF((asl,ant),REWRITE_TAC(map named ls))
        with Failure _ ->
          failwith("MG_PX_INST_THEN: antecedent of " ^ l ^ " not proved") in
      ttac (MP ith ath) (asl,w)
    else ttac ith (asl,w);;

(* ------------------------------------------------------------------------- *)
(* 1. A QUASI-INVERSE: an injective homomorphism f : M -> N of modules whose *)
(* image holds a N has a homomorphism g : N -> M with f o g = a and g o f =  *)
(* a.                                                                        *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_QUASI_INVERSE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f a.
        module r M /\ module r N /\ a IN ring_carrier r /\
        module_homomorphism r (M,N) f /\
        (!x. x IN group_carrier(FST M) /\ f x = group_id(FST N)
             ==> x = group_id(FST M)) /\
        (!y. y IN group_carrier(FST N)
             ==> ?x. x IN group_carrier(FST M) /\ f x = SND N a y)
        ==> ?g. module_homomorphism r (N,M) g /\
                (!y. y IN group_carrier(FST N) ==> f(g y) = SND N a y) /\
                (!x. x IN group_carrier(FST M) ==> g(f x) = SND M a x)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `f:B->C`; `a:A`] THEN
  INTRO_TAC "mg mh ain fh inj cof" THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (f:B->C) x IN group_carrier H) /\
    (!x y. x IN group_carrier G /\ y IN group_carrier G
           ==> f (group_mul G x y) = group_mul H (f x) (f y)) /\
    (!c x. c IN ring_carrier r /\ x IN group_carrier G
           ==> f ((e:A->B->B) c x) = (e':A->C->C) c (f x))`
  (DESTRUCT_TAC "fin fmul fsm") THENL
   [USE_THEN "fh" MP_TAC THEN
    REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x x'. x IN group_carrier G /\ x' IN group_carrier G /\
           (f:B->C) x = f x' ==> x = x'`
  (LABEL_TAC "uq") THENL
   [MP_TAC(ISPECL [`G:B group`; `H:C group`; `f:B->C`]
      GROUP_MONOMORPHISM_ALT) THEN
    USE_THEN "fh" (fun th -> REWRITE_TAC[group_monomorphism;
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM th]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "inj" ACCEPT_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "inj" (K ALL_TAC) THEN
  ABBREV_TAC
   `g = \y:C. @x:B. x IN group_carrier G /\ (f:B->C) x = e' (a:A) y` THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier H
        ==> (g:C->B) y IN group_carrier G /\ (f:B->C) (g y) = e' (a:A) y`
  (LABEL_TAC "gs") THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN EXPAND_TAC "g" THEN
    REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
    USE_THEN "cof" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "mg" (LABEL_TAC "sg" o MATCH_MP MODULE_SMUL) THEN
  USE_THEN "mh" (LABEL_TAC "sh" o MATCH_MP MODULE_SMUL) THEN
  EXISTS_TAC `g:C->B` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `y:C` THEN DISCH_THEN(LABEL_TAC "yin") THEN
      MG_PX_INST_THEN "gs" [`y:C`] ["yin"] (ACCEPT_TAC o CONJUNCT1);
      MAP_EVERY X_GEN_TAC [`y:C`; `y':C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yin") (LABEL_TAC "yin'")) THEN
      SUBGOAL_THEN `group_mul H (y:C) y' IN group_carrier H`
      (LABEL_TAC "pin") THENL
       [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MG_PX_INST_THEN "gs" [`y:C`] ["yin"]
       (CONJUNCTS_THEN2 (LABEL_TAC "g1") (LABEL_TAC "f1")) THEN
      MG_PX_INST_THEN "gs" [`y':C`] ["yin'"]
       (CONJUNCTS_THEN2 (LABEL_TAC "g2") (LABEL_TAC "f2")) THEN
      MG_PX_INST_THEN "gs" [`group_mul H (y:C) y'`] ["pin"]
       (CONJUNCTS_THEN2 (LABEL_TAC "g3") (LABEL_TAC "f3")) THEN
      REMOVE_THEN "uq" MATCH_MP_TAC THEN
      USE_THEN "g3" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "f3" SUBST1_TAC THEN
      MG_PX_INST_THEN "fmul" [`(g:C->B) y`; `(g:C->B) y'`] ["g1"; "g2"]
       SUBST1_TAC THEN
      USE_THEN "f1" SUBST1_TAC THEN USE_THEN "f2" SUBST1_TAC THEN
      USE_THEN "mh" (MATCH_MP_TAC o MATCH_MP MODULE_SMUL_MUL) THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`c:A`; `y:C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cin") (LABEL_TAC "yin")) THEN
      MG_PX_INST_THEN "sh" [`c:A`; `y:C`] ["cin"; "yin"]
       (LABEL_TAC "cy") THEN
      MG_PX_INST_THEN "gs" [`y:C`] ["yin"]
       (CONJUNCTS_THEN2 (LABEL_TAC "g1") (LABEL_TAC "f1")) THEN
      MG_PX_INST_THEN "gs" [`(e':A->C->C) c y`] ["cy"]
       (CONJUNCTS_THEN2 (LABEL_TAC "g3") (LABEL_TAC "f3")) THEN
      MG_PX_INST_THEN "sg" [`c:A`; `(g:C->B) y`] ["cin"; "g1"]
       (LABEL_TAC "cg") THEN
      REMOVE_THEN "uq" MATCH_MP_TAC THEN
      USE_THEN "g3" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "cg" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "f3" SUBST1_TAC THEN
      MG_PX_INST_THEN "fsm" [`c:A`; `(g:C->B) y`] ["cin"; "g1"]
       SUBST1_TAC THEN
      USE_THEN "f1" SUBST1_TAC THEN
      USE_THEN "mh" (fun th -> MP_TAC(MATCH_MP MODULE_MUL_SMUL th)) THEN
      DISCH_THEN(fun th ->
        MP_TAC(SPECL [`a:A`; `c:A`; `y:C`] th) THEN
        MP_TAC(SPECL [`c:A`; `a:A`; `y:C`] th)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `y:C` THEN DISCH_THEN(LABEL_TAC "yin") THEN
    MG_PX_INST_THEN "gs" [`y:C`] ["yin"] (ACCEPT_TAC o CONJUNCT2);
    X_GEN_TAC `x:B` THEN DISCH_THEN(LABEL_TAC "xin") THEN
    MG_PX_INST_THEN "fin" [`x:B`] ["xin"] (LABEL_TAC "fx") THEN
    MG_PX_INST_THEN "gs" [`(f:B->C) x`] ["fx"]
     (CONJUNCTS_THEN2 (LABEL_TAC "g1") (LABEL_TAC "f1")) THEN
    MG_PX_INST_THEN "sg" [`a:A`; `x:B`] ["ain"; "xin"] (LABEL_TAC "ax") THEN
    REMOVE_THEN "uq" MATCH_MP_TAC THEN
    USE_THEN "g1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ax" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "f1" SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
    MG_PX_INST_THEN "fsm" [`a:A`; `x:B`] ["ain"; "xin"] ACCEPT_TAC]);;

(* Two homomorphisms whose composites are the multiplication by a unit c:    *)
(* the first one is an isomorphism.                                          *)

let MODULE_ISOMORPHISM_UNIT_QUASI_INVERSE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g c.
        module r M /\ module r N /\ ring_unit r c /\
        module_homomorphism r (M,N) f /\ module_homomorphism r (N,M) g /\
        (!x. x IN group_carrier(FST M) ==> g(f x) = SND M c x) /\
        (!y. y IN group_carrier(FST N) ==> f(g y) = SND N c y)
        ==> module_isomorphism r (M,N) f`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `f:B->C`; `g:C->B`; `c:A`] THEN
  INTRO_TAC "mg mh cu fh gh gf fg" THEN
  USE_THEN "cu" (MP_TAC o GEN_REWRITE_RULE I [ring_unit]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cin") (X_CHOOSE_THEN `d:A`
   (CONJUNCTS_THEN2 (LABEL_TAC "din") (LABEL_TAC "cd")))) THEN
  SUBGOAL_THEN `ring_mul r (d:A) c = ring_1 r` (LABEL_TAC "dc") THENL
   [USE_THEN "cd" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (f:B->C) x IN group_carrier H) /\
    (!y. y IN group_carrier H ==> (g:C->B) y IN group_carrier G) /\
    (!b x. b IN ring_carrier r /\ x IN group_carrier G
           ==> f ((e:A->B->B) b x) = (e':A->C->C) b (f x))`
  (DESTRUCT_TAC "fin gin fsm") THENL
   [USE_THEN "fh" MP_TAC THEN USE_THEN "gh" MP_TAC THEN
    REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  USE_THEN "mg" (LABEL_TAC "sg" o MATCH_MP MODULE_SMUL) THEN
  USE_THEN "mh" (LABEL_TAC "sh" o MATCH_MP MODULE_SMUL) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:B group,e:A->B->B)`; `(H:C group,e':A->C->C)`;
    `f:B->C`; `\y:C. (e:A->B->B) d ((g:C->B) y)`]
   MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  REWRITE_TAC[FST; SND] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)] THEN
  USE_THEN "fh" (fun th -> REWRITE_TAC[th]) THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `(H:C group,e':A->C->C)`; `(G:B group,e:A->B->B)`;
      `(G:B group,e:A->B->B)`; `g:C->B`; `(e:A->B->B) d`]
     MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
    USE_THEN "gh" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_THEN(LABEL_TAC "xin") THEN
    MG_PX_INST_THEN "gf" [`x:B`] ["xin"] SUBST1_TAC THEN
    USE_THEN "mg" (fun th ->
      MP_TAC(SPECL [`d:A`; `c:A`; `x:B`] (MATCH_MP MODULE_MUL_SMUL th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN USE_THEN "dc" SUBST1_TAC THEN
    USE_THEN "mg" (MATCH_MP_TAC o MATCH_MP MODULE_1_SMUL) THEN
    USE_THEN "xin" ACCEPT_TAC;
    X_GEN_TAC `y:C` THEN DISCH_THEN(LABEL_TAC "yin") THEN
    MG_PX_INST_THEN "gin" [`y:C`] ["yin"] (LABEL_TAC "gy") THEN
    MG_PX_INST_THEN "fsm" [`d:A`; `(g:C->B) y`] ["din"; "gy"]
     SUBST1_TAC THEN
    MG_PX_INST_THEN "fg" [`y:C`] ["yin"] SUBST1_TAC THEN
    USE_THEN "mh" (fun th ->
      MP_TAC(SPECL [`d:A`; `c:A`; `y:C`] (MATCH_MP MODULE_MUL_SMUL th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN USE_THEN "dc" SUBST1_TAC THEN
    USE_THEN "mh" (MATCH_MP_TAC o MATCH_MP MODULE_1_SMUL) THEN
    USE_THEN "yin" ACCEPT_TAC]);;

(* The base change of the multiplication by a scalar c is the                *)
(* multiplication by h c.                                                    *)

let BASE_CHANGE_MAP_SMUL = prove
 (`!r s (h:A->C) (G:B group) (e:A->B->B) c.
        ring_homomorphism(r,s) h /\ module r (G,e) /\ c IN ring_carrier r
        ==> !w. w IN group_carrier(FST(base_change_module (r,s) h (G,e)))
                ==> base_change_map (r,s) h ((G,e),(G,e)) (e c) w =
                    SND(base_change_module (r,s) h (G,e)) (h c) w`,
  REPEAT GEN_TAC THEN INTRO_TAC "hh mg cin" THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
   MODULE_BASE_CHANGE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mb") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
   MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "un" o CONJUNCT2 o
    GEN_REWRITE_RULE I [module_homomorphism]) THEN
  SUBGOAL_THEN
   `module_homomorphism r ((G,e),(G,e)) ((e:A->B->B) c) /\
    (h:A->C) c IN ring_carrier s`
  (DESTRUCT_TAC "eh hc") THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_REWRITE_TAC[];
      USE_THEN "hh" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `G:B group`; `e:A->B->B`; `(e:A->B->B) c`] BASE_CHANGE_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bu") (LABEL_TAC "tu")) THEN
  ABBREV_TAC
   `bc = base_change_module (r:A ring,s:C ring) (h:A->C)
          (G:B group,e:A->B->B)` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `FST(bc:((C#B->A)->bool)group#(C->((C#B->A)->bool)->(C#B->A)->bool))`;
    `SND(bc:((C#B->A)->bool)group#(C->((C#B->A)->bool)->(C#B->A)->bool))`;
    `base_change_map (r:A ring,s:C ring) (h:A->C)
      ((G:B group,e:A->B->B),(G,e)) (e c)`;
    `SND(bc:((C#B->A)->bool)group#(C->((C#B->A)->bool)->(C#B->A)->bool))
      ((h:A->C) c)`]
   BASE_CHANGE_MODULE_HOMOMORPHISM_EQ) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`s:C ring`;
      `FST(bc:((C#B->A)->bool)group#(C->((C#B->A)->bool)->(C#B->A)->bool))`;
      `SND(bc:((C#B->A)->bool)group#(C->((C#B->A)->bool)->(C#B->A)->bool))`;
      `(h:A->C) c`] MODULE_HOMOMORPHISM_SCALAR) THEN
    ASM_REWRITE_TAC[PAIR];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_1] THEN
    REMOVE_THEN "un" (MP_TAC o SPECL [`c:A`; `x:B`]) THEN
    ASM_REWRITE_TAC[]]);;

(* The base change of a homomorphism is a homomorphism: BASE_CHANGE_MAP for  *)
(* modules given as variables. (The theorem MODULE_HOMOMORPHISM_BASE_CHANGE_ *)
(* MAP of FLT/kerbcfield.ml, a file that this one does not load.)            *)

let MG_PX_MODULE_HOMOMORPHISM_BASE_CHANGE_MAP = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) (N:D group#(A->D->D)) u.
        ring_homomorphism(r,s) h /\ module r M /\ module r N /\
        module_homomorphism r (M,N) u
        ==> module_homomorphism s
             (base_change_module (r,s) h M,base_change_module (r,s) h N)
             (base_change_map (r,s) h (M,N) u)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `H:D group`; `e':A->D->D`; `u:B->D`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `H:D group`; `e':A->D->D`; `u:B->D`] BASE_CHANGE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;

(* If g o f is the multiplication by a on M, then the composite of the base  *)
(* changes is the multiplication by h a.                                     *)

let BASE_CHANGE_MAP_COMPOSE_SMUL = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) (N:D group#(A->D->D)) f g a.
        ring_homomorphism(r,s) h /\ module r M /\ module r N /\
        module_homomorphism r (M,N) f /\ module_homomorphism r (N,M) g /\
        a IN ring_carrier r /\
        (!x. x IN group_carrier(FST M) ==> g(f x) = SND M a x)
        ==> !w. w IN group_carrier(FST(base_change_module (r,s) h M))
                ==> base_change_map (r,s) h (N,M) g
                     (base_change_map (r,s) h (M,N) f w) =
                    SND(base_change_module (r,s) h M) (h a) w`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `H:D group`; `e':A->D->D`; `f:B->D`; `g:D->B`; `a:A`] THEN
  INTRO_TAC "hh mg mh fh gh ain gf" THEN
  X_GEN_TAC `w:(C#B->A)->bool` THEN DISCH_THEN(LABEL_TAC "win") THEN
  SUBGOAL_THEN
   `module_homomorphism r ((G,e),(G,e)) ((g:D->B) o (f:B->D)) /\
    module_homomorphism r ((G,e),(G,e)) ((e:A->B->B) a)`
  (DESTRUCT_TAC "gfh eah") THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(H:D group,e':A->D->D)` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`;
    `(H:D group,e':A->D->D)`; `(G:B group,e:A->B->B)`; `f:B->D`; `g:D->B`]
   BASE_CHANGE_MAP_COMPOSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `w:(C#B->A)->bool`) THEN
  ANTS_TAC THENL [USE_THEN "win" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`;
    `(G:B group,e:A->B->B)`; `(g:D->B) o (f:B->D)`; `(e:A->B->B) a`]
   BASE_CHANGE_MAP_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FST; o_THM]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `w:(C#B->A)->bool`) THEN
  ANTS_TAC THENL [USE_THEN "win" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`; `a:A`]
   BASE_CHANGE_MAP_SMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN USE_THEN "win" ACCEPT_TAC);;

(* An injective homomorphism f : M -> N whose image holds a N becomes an     *)
(* isomorphism after a base change along h in which h a is a unit.           *)

let MODULE_ISOMORPHISM_BASE_CHANGE_MAP_UNIT_MULTIPLE = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) (N:D group#(A->D->D)) f a.
        ring_homomorphism(r,s) h /\ module r M /\ module r N /\
        module_homomorphism r (M,N) f /\
        (!x. x IN group_carrier(FST M) /\ f x = group_id(FST N)
             ==> x = group_id(FST M)) /\
        a IN ring_carrier r /\ ring_unit s (h a) /\
        (!y. y IN group_carrier(FST N)
             ==> ?x. x IN group_carrier(FST M) /\ f x = SND N a y)
        ==> module_isomorphism s
             (base_change_module (r,s) h M,base_change_module (r,s) h N)
             (base_change_map (r,s) h (M,N) f)`,
  REPEAT GEN_TAC THEN INTRO_TAC "hh mm mn fh inj ain un cof" THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `N:D group#(A->D->D)`; `f:B->D`;
    `a:A`] MODULE_HOMOMORPHISM_QUASI_INVERSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:D->B` (DESTRUCT_TAC "gh fg gf")) THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_UNIT_QUASI_INVERSE THEN
  MAP_EVERY EXISTS_TAC
   [`base_change_map (r,s) (h:A->C)
      (N:D group#(A->D->D),M:B group#(A->B->B)) g`;
    `(h:A->C) a`] THEN
  USE_THEN "un" (fun th -> REWRITE_TAC[th]) THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_BASE_CHANGE_MODULE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_BASE_CHANGE_MODULE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MG_PX_MODULE_HOMOMORPHISM_BASE_CHANGE_MAP THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MG_PX_MODULE_HOMOMORPHISM_BASE_CHANGE_MAP THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC BASE_CHANGE_MAP_COMPOSE_SMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC BASE_CHANGE_MAP_COMPOSE_SMUL THEN ASM_REWRITE_TAC[]]);;

(* An operator u on M that an injective homomorphism f : M -> N carries to   *)
(* an endomorphism u' of N is an endomorphism of M.                          *)

let MODULE_ENDOMORPHISM_INJECTIVE_PULLBACK = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f u u'.
        module r M /\ module r N /\
        module_homomorphism r (M,N) f /\
        (!x. x IN group_carrier(FST M) /\ f x = group_id(FST N)
             ==> x = group_id(FST M)) /\
        module_homomorphism r (N,N) u' /\
        (!x. x IN group_carrier(FST M)
             ==> u x IN group_carrier(FST M) /\ f(u x) = u'(f x))
        ==> module_homomorphism r (M,M) u`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `f:B->C`; `u:B->B`; `u':C->C`] THEN
  INTRO_TAC "mg mh fh inj uh tw" THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (f:B->C) x IN group_carrier H) /\
    (!x y. x IN group_carrier G /\ y IN group_carrier G
           ==> f (group_mul G x y) = group_mul H (f x) (f y)) /\
    (!c x. c IN ring_carrier r /\ x IN group_carrier G
           ==> f ((e:A->B->B) c x) = (e':A->C->C) c (f x)) /\
    (!x y. x IN group_carrier H /\ y IN group_carrier H
           ==> (u':C->C) (group_mul H x y) = group_mul H (u' x) (u' y)) /\
    (!c x. c IN ring_carrier r /\ x IN group_carrier H
           ==> u' (e' c x) = e' c (u' x))`
  (DESTRUCT_TAC "fin fmul fsm umul usm") THENL
   [USE_THEN "fh" MP_TAC THEN USE_THEN "uh" MP_TAC THEN
    REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x x'. x IN group_carrier G /\ x' IN group_carrier G /\
           (f:B->C) x = f x' ==> x = x'`
  (LABEL_TAC "uq") THENL
   [MP_TAC(ISPECL [`G:B group`; `H:C group`; `f:B->C`]
      GROUP_MONOMORPHISM_ALT) THEN
    USE_THEN "fh" (fun th -> REWRITE_TAC[group_monomorphism;
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM th]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "inj" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "mg" (LABEL_TAC "sg" o MATCH_MP MODULE_SMUL) THEN
  REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_THEN(LABEL_TAC "xin") THEN
    MG_PX_INST_THEN "tw" [`x:B`] ["xin"] (ACCEPT_TAC o CONJUNCT1);
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xin") (LABEL_TAC "yin")) THEN
    SUBGOAL_THEN `group_mul G (x:B) y IN group_carrier G`
    (LABEL_TAC "pin") THENL
     [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MG_PX_INST_THEN "tw" [`x:B`] ["xin"]
     (CONJUNCTS_THEN2 (LABEL_TAC "u1") (LABEL_TAC "t1")) THEN
    MG_PX_INST_THEN "tw" [`y:B`] ["yin"]
     (CONJUNCTS_THEN2 (LABEL_TAC "u2") (LABEL_TAC "t2")) THEN
    MG_PX_INST_THEN "tw" [`group_mul G (x:B) y`] ["pin"]
     (CONJUNCTS_THEN2 (LABEL_TAC "u3") (LABEL_TAC "t3")) THEN
    MG_PX_INST_THEN "fin" [`x:B`] ["xin"] (LABEL_TAC "fx") THEN
    MG_PX_INST_THEN "fin" [`y:B`] ["yin"] (LABEL_TAC "fy") THEN
    REMOVE_THEN "uq" MATCH_MP_TAC THEN
    USE_THEN "u3" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "t3" SUBST1_TAC THEN
    MG_PX_INST_THEN "fmul" [`x:B`; `y:B`] ["xin"; "yin"] SUBST1_TAC THEN
    MG_PX_INST_THEN "fmul" [`(u:B->B) x`; `(u:B->B) y`] ["u1"; "u2"]
     SUBST1_TAC THEN
    USE_THEN "t1" SUBST1_TAC THEN USE_THEN "t2" SUBST1_TAC THEN
    MG_PX_INST_THEN "umul" [`(f:B->C) x`; `(f:B->C) y`] ["fx"; "fy"]
     ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`c:A`; `x:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cin") (LABEL_TAC "xin")) THEN
    MG_PX_INST_THEN "sg" [`c:A`; `x:B`] ["cin"; "xin"] (LABEL_TAC "cx") THEN
    MG_PX_INST_THEN "tw" [`x:B`] ["xin"]
     (CONJUNCTS_THEN2 (LABEL_TAC "u1") (LABEL_TAC "t1")) THEN
    MG_PX_INST_THEN "tw" [`(e:A->B->B) c x`] ["cx"]
     (CONJUNCTS_THEN2 (LABEL_TAC "u3") (LABEL_TAC "t3")) THEN
    MG_PX_INST_THEN "sg" [`c:A`; `(u:B->B) x`] ["cin"; "u1"]
     (LABEL_TAC "cu") THEN
    MG_PX_INST_THEN "fin" [`x:B`] ["xin"] (LABEL_TAC "fx") THEN
    REMOVE_THEN "uq" MATCH_MP_TAC THEN
    USE_THEN "u3" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "cu" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "t3" SUBST1_TAC THEN
    MG_PX_INST_THEN "fsm" [`c:A`; `x:B`] ["cin"; "xin"] SUBST1_TAC THEN
    MG_PX_INST_THEN "fsm" [`c:A`; `(u:B->B) x`] ["cin"; "u1"]
     SUBST1_TAC THEN
    USE_THEN "t1" SUBST1_TAC THEN
    MG_PX_INST_THEN "usm" [`c:A`; `(f:B->C) x`] ["cin"; "fx"] ACCEPT_TAC]);;

(* The base change of f carries the base change of u to that of u' when f    *)
(* carries u to u'.                                                          *)

let BASE_CHANGE_MAP_COMMUTE = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) (N:D group#(A->D->D)) f u u'.
        ring_homomorphism(r,s) h /\ module r M /\ module r N /\
        module_homomorphism r (M,N) f /\
        module_homomorphism r (M,M) u /\ module_homomorphism r (N,N) u' /\
        (!x. x IN group_carrier(FST M) ==> f(u x) = u'(f x))
        ==> !w. w IN group_carrier(FST(base_change_module (r,s) h M))
                ==> base_change_map (r,s) h (M,N) f
                     (base_change_map (r,s) h (M,M) u w) =
                    base_change_map (r,s) h (N,N) u'
                     (base_change_map (r,s) h (M,N) f w)`,
  REPEAT GEN_TAC THEN INTRO_TAC "hh mm mn fh uh vh com" THEN
  X_GEN_TAC `w:(C#B->A)->bool` THEN DISCH_THEN(LABEL_TAC "win") THEN
  SUBGOAL_THEN
   `module_homomorphism r (M:B group#(A->B->B),N:D group#(A->D->D))
     ((f:B->D) o (u:B->B)) /\
    module_homomorphism r (M,N) ((u':D->D) o f)`
  (DESTRUCT_TAC "fuh ufh") THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THENL
     [EXISTS_TAC `M:B group#(A->B->B)`; EXISTS_TAC `N:D group#(A->D->D)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `M:B group#(A->B->B)`;
    `M:B group#(A->B->B)`; `N:D group#(A->D->D)`; `u:B->B`; `f:B->D`]
   BASE_CHANGE_MAP_COMPOSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `w:(C#B->A)->bool`) THEN
  ANTS_TAC THENL [USE_THEN "win" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `M:B group#(A->B->B)`;
    `N:D group#(A->D->D)`; `N:D group#(A->D->D)`; `f:B->D`; `u':D->D`]
   BASE_CHANGE_MAP_COMPOSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `w:(C#B->A)->bool`) THEN
  ANTS_TAC THENL [USE_THEN "win" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `M:B group#(A->B->B)`;
    `N:D group#(A->D->D)`; `(f:B->D) o (u:B->B)`; `(u':D->D) o (f:B->D)`]
   BASE_CHANGE_MAP_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[o_THM]; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN USE_THEN "win" ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* An isomorphism f : M -> N that carries the operators opm i on M to the    *)
(* operators opn i on N maps the common eigenspace of the opm i at the       *)
(* eigenvalues c i onto that of the opn i; and the two common eigenspaces    *)
(* have bases of the same sizes.                                             *)
(* ------------------------------------------------------------------------- *)

let MODULE_COMMON_EIGENSPACE_ISOMORPHIC_IMAGE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f (idx:K->bool)
    opm opn c.
        module r M /\ module r N /\ module_isomorphism r (M,N) f /\
        (!i. i IN idx ==> c i IN ring_carrier r) /\
        (!i x. i IN idx /\ x IN group_carrier(FST M)
               ==> opm i x IN group_carrier(FST M) /\
                   f(opm i x) = opn i (f x))
        ==> IMAGE f {x | x IN group_carrier(FST M) /\
                         !i. i IN idx ==> opm i x = SND M (c i) x} =
            {y | y IN group_carrier(FST N) /\
                 !i. i IN idx ==> opn i y = SND N (c i) y}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `f:B->C`; `idx:K->bool`; `opm:K->B->B`; `opn:K->C->C`; `c:K->A`] THEN
  INTRO_TAC "mg mh iso cin tw" THEN
  USE_THEN "iso" (MP_TAC o
    REWRITE_RULE[module_isomorphism; GROUP_ISOMORPHISM]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fh") (CONJUNCTS_THEN2
   (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "sur") (LABEL_TAC "uq")))) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (f:B->C) x IN group_carrier H) /\
    (!a x. a IN ring_carrier r /\ x IN group_carrier G
           ==> f ((e:A->B->B) a x) = (e':A->C->C) a (f x))`
  (DESTRUCT_TAC "fin fsm") THENL
   [USE_THEN "fh" MP_TAC THEN
    REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "mg" (LABEL_TAC "sg" o MATCH_MP MODULE_SMUL) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xin") (LABEL_TAC "xe")) THEN
    CONJ_TAC THENL
     [MG_PX_INST_THEN "fin" [`x:B`] ["xin"] ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `i:K` THEN DISCH_THEN(LABEL_TAC "iin") THEN
    MG_PX_INST_THEN "tw" [`i:K`; `x:B`] ["iin"; "xin"]
     (SUBST1_TAC o SYM o CONJUNCT2) THEN
    MG_PX_INST_THEN "xe" [`i:K`] ["iin"] SUBST1_TAC THEN
    MG_PX_INST_THEN "cin" [`i:K`] ["iin"] (LABEL_TAC "ci") THEN
    MG_PX_INST_THEN "fsm" [`(c:K->A) i`; `x:B`] ["ci"; "xin"] ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `y:C` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yin") (LABEL_TAC "ye")) THEN
  USE_THEN "yin" MP_TAC THEN USE_THEN "sur" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B`
   (CONJUNCTS_THEN2 (LABEL_TAC "yx") (LABEL_TAC "xin"))) THEN
  EXISTS_TAC `x:B` THEN
  USE_THEN "yx" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "xin" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `i:K` THEN DISCH_THEN(LABEL_TAC "iin") THEN
  MG_PX_INST_THEN "cin" [`i:K`] ["iin"] (LABEL_TAC "ci") THEN
  MG_PX_INST_THEN "tw" [`i:K`; `x:B`] ["iin"; "xin"]
   (CONJUNCTS_THEN2 (LABEL_TAC "oin") (LABEL_TAC "fo")) THEN
  MG_PX_INST_THEN "sg" [`(c:K->A) i`; `x:B`] ["ci"; "xin"]
   (LABEL_TAC "cx") THEN
  REMOVE_THEN "uq" MATCH_MP_TAC THEN
  USE_THEN "oin" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "cx" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "fo" SUBST1_TAC THEN
  MG_PX_INST_THEN "fsm" [`(c:K->A) i`; `x:B`] ["ci"; "xin"] SUBST1_TAC THEN
  USE_THEN "yx" (SUBST1_TAC o SYM) THEN
  MG_PX_INST_THEN "ye" [`i:K`] ["iin"] ACCEPT_TAC);;

let MODULE_COMMON_EIGENSPACE_ISOMORPHIC_BASIS_IMP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f (idx:K->bool)
    opm opn c n.
        module r M /\ module r N /\ module_isomorphism r (M,N) f /\
        (!i. i IN idx
             ==> c i IN ring_carrier r /\
                 module_homomorphism r (M,M) (opm i) /\
                 module_homomorphism r (N,N) (opn i)) /\
        (!i x. i IN idx /\ x IN group_carrier(FST M)
               ==> f(opm i x) = opn i (f x)) /\
        (?b. b HAS_SIZE n /\
             module_basis r
              (subgroup_generated (FST M)
                {x | x IN group_carrier(FST M) /\
                     !i. i IN idx ==> opm i x = SND M (c i) x},
               SND M) b)
        ==> ?b. b HAS_SIZE n /\
                module_basis r
                 (subgroup_generated (FST N)
                   {y | y IN group_carrier(FST N) /\
                        !i. i IN idx ==> opn i y = SND N (c i) y},
                  SND N) b`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `f:B->C`; `idx:K->bool`; `opm:K->B->B`; `opn:K->C->C`; `c:K->A`;
    `n:num`] THEN
  INTRO_TAC "mg mh iso ops tw bas" THEN
  REMOVE_THEN "bas" (X_CHOOSE_THEN `b:B->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "bs") (LABEL_TAC "bb"))) THEN
  ABBREV_TAC
   `wm = {x | x IN group_carrier G /\
              !i. i IN idx ==> (opm:K->B->B) i x = (e:A->B->B) (c i) x}` THEN
  ABBREV_TAC
   `wn = {y | y IN group_carrier H /\
              !i. i IN idx ==> (opn:K->C->C) i y = (e':A->C->C) (c i) y}` THEN
  SUBGOAL_THEN
   `submodule (r:A ring) (G,e) (wm:B->bool) /\
    submodule r (H,e') (wn:C->bool)`
  (DESTRUCT_TAC "sm sn") THENL
   [MAP_EVERY EXPAND_TAC ["wm"; "wn"] THEN CONJ_TAC THEN
    MATCH_MP_TAC SUBMODULE_COMMON_EIGENSPACE THEN
    USE_THEN "mg" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "mh" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `i:K` THEN DISCH_THEN(LABEL_TAC "iin") THEN
    MG_PX_INST_THEN "ops" [`i:K`] ["iin"] (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (f:B->C) wm = wn` (LABEL_TAC "im") THENL
   [MAP_EVERY EXPAND_TAC ["wm"; "wn"] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `(G:B group,e:A->B->B)`; `(H:C group,e':A->C->C)`;
      `f:B->C`; `idx:K->bool`; `opm:K->B->B`; `opn:K->C->C`; `c:K->A`]
     MODULE_COMMON_EIGENSPACE_ISOMORPHIC_IMAGE) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["mg"; "mh"; "iso"] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:K` THEN DISCH_THEN(LABEL_TAC "iin") THEN
      MG_PX_INST_THEN "ops" [`i:K`] ["iin"] (ACCEPT_TAC o CONJUNCT1);
      MAP_EVERY X_GEN_TAC [`i:K`; `x:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iin") (LABEL_TAC "xin")) THEN
      MG_PX_INST_THEN "tw" [`i:K`; `x:B`] ["iin"; "xin"]
       (fun th -> REWRITE_TAC[th]) THEN
      MG_PX_INST_THEN "ops" [`i:K`] ["iin"]
       (MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "xin" ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `f:B->C`; `wm:B->bool`; `wn:C->bool`]
   MODULE_ISOMORPHISM_BETWEEN_SUBMODULES) THEN
  ANTS_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["iso"; "sm"; "sn"; "im"];
    DISCH_THEN(LABEL_TAC "siso")] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `wm:B->bool`]
    MODULE_SUBMODULE) THEN
  ANTS_TAC THENL
   [USE_THEN "mg" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sm" ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "msm")] THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `e':A->C->C`; `wn:C->bool`]
    MODULE_SUBMODULE) THEN
  ANTS_TAC THENL
   [USE_THEN "mh" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sn" ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "msn")] THEN
  EXISTS_TAC `IMAGE (f:B->C) b` THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
    USE_THEN "bs" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "bb" (MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    USE_THEN "sm" (fun th -> REWRITE_TAC[MATCH_MP
      CARRIER_SUBGROUP_GENERATED_SUBGROUP
      (MATCH_MP SUBMODULE_IMP_SUBGROUP th)]) THEN
    EXPAND_TAC "wm" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(LABEL_TAC "bsub") THEN
    USE_THEN "iso" (MP_TAC o
      REWRITE_RULE[module_isomorphism; GROUP_ISOMORPHISM]) THEN
    DISCH_THEN(LABEL_TAC "uq" o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xb") (CONJUNCTS_THEN2
     (LABEL_TAC "yb") (LABEL_TAC "fxy"))) THEN
    REMOVE_THEN "uq" MATCH_MP_TAC THEN
    USE_THEN "fxy" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [MG_PX_INST_THEN "bsub" [`x:B`] ["xb"] (ACCEPT_TAC o CONJUNCT1);
      MG_PX_INST_THEN "bsub" [`y:B`] ["yb"] (ACCEPT_TAC o CONJUNCT1)];
    MATCH_MP_TAC MODULE_BASIS_ISOMORPHIC_IMAGE THEN
    MAP_EVERY EXISTS_TAC
     [`subgroup_generated G (wm:B->bool)`; `e:A->B->B`] THEN
    MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["msm"; "msn"; "siso"; "bb"]]);;

let MODULE_COMMON_EIGENSPACE_ISOMORPHIC_BASIS = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f (idx:K->bool)
    opm opn c n.
        module r M /\ module r N /\ module_isomorphism r (M,N) f /\
        (!i. i IN idx
             ==> c i IN ring_carrier r /\
                 module_homomorphism r (M,M) (opm i) /\
                 module_homomorphism r (N,N) (opn i)) /\
        (!i x. i IN idx /\ x IN group_carrier(FST M)
               ==> f(opm i x) = opn i (f x))
        ==> ((?b. b HAS_SIZE n /\
                  module_basis r
                   (subgroup_generated (FST M)
                     {x | x IN group_carrier(FST M) /\
                          !i. i IN idx ==> opm i x = SND M (c i) x},
                    SND M) b) <=>
             (?b. b HAS_SIZE n /\
                  module_basis r
                   (subgroup_generated (FST N)
                     {y | y IN group_carrier(FST N) /\
                          !i. i IN idx ==> opn i y = SND N (c i) y},
                    SND N) b))`,
  REPEAT GEN_TAC THEN INTRO_TAC "mm mn iso ops tw" THEN EQ_TAC THENL
   [DISCH_THEN(LABEL_TAC "mb") THEN
    MATCH_MP_TAC MODULE_COMMON_EIGENSPACE_ISOMORPHIC_BASIS_IMP THEN
    MAP_EVERY EXISTS_TAC
     [`M:B group#(A->B->B)`; `f:B->C`; `opm:K->B->B`] THEN
    MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["mm"; "mn"; "iso"; "ops"; "tw"; "mb"];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "nb") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`; `f:B->C`]
   MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ANTS_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["mm"; "mn"; "iso"];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C->B` (DESTRUCT_TAC "gi gf fg")) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`; `g:C->B`;
    `idx:K->bool`; `opn:K->C->C`; `opm:K->B->B`; `c:K->A`; `n:num`]
   MODULE_COMMON_EIGENSPACE_ISOMORPHIC_BASIS_IMP) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
   ["mm"; "mn"; "gi"; "nb"] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_THEN(LABEL_TAC "iin") THEN
    MG_PX_INST_THEN "ops" [`i:K`] ["iin"] (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `y:C`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iin") (LABEL_TAC "yin")) THEN
  USE_THEN "gi" (LABEL_TAC "gin" o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1 o
    GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN]) THEN
  MG_PX_INST_THEN "gin" [`y:C`] ["yin"] (LABEL_TAC "gy") THEN
  MG_PX_INST_THEN "tw" [`i:K`; `(g:C->B) y`] ["iin"; "gy"]
   (LABEL_TAC "t1") THEN
  MG_PX_INST_THEN "fg" [`y:C`] ["yin"] (LABEL_TAC "t2") THEN
  MG_PX_INST_THEN "ops" [`i:K`] ["iin"]
   (LABEL_TAC "omi" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    CONJUNCT1 o CONJUNCT2) THEN
  MG_PX_INST_THEN "omi" [`(g:C->B) y`] ["gy"] (LABEL_TAC "ogy") THEN
  MG_PX_INST_THEN "gf" [`(opm:K->B->B) i ((g:C->B) y)`] ["ogy"]
   (SUBST1_TAC o SYM) THEN
  USE_THEN "t1" SUBST1_TAC THEN USE_THEN "t2" SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* f : M -> N injective with a N inside f(M), h a a unit of s; operators     *)
(* opm i on M and opn i on N that f intertwines. The common eigenspaces of   *)
(* the base changes of the opm i and of the opn i at eigenvalues c i in s    *)
(* have bases of the same sizes.                                             *)
(* ------------------------------------------------------------------------- *)

let MODULE_COMMON_EIGENSPACE_BASE_CHANGE_UNIT_MULTIPLE = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) (N:D group#(A->D->D)) f a
    (idx:K->bool) opm opn c n.
        ring_homomorphism(r,s) h /\ module r M /\ module r N /\
        module_homomorphism r (M,N) f /\
        (!x. x IN group_carrier(FST M) /\ f x = group_id(FST N)
             ==> x = group_id(FST M)) /\
        a IN ring_carrier r /\ ring_unit s (h a) /\
        (!y. y IN group_carrier(FST N)
             ==> ?x. x IN group_carrier(FST M) /\ f x = SND N a y) /\
        (!i. i IN idx
             ==> c i IN ring_carrier s /\
                 module_homomorphism r (N,N) (opn i)) /\
        (!i x. i IN idx /\ x IN group_carrier(FST M)
               ==> opm i x IN group_carrier(FST M) /\
                   f(opm i x) = opn i (f x))
        ==> ((?b. b HAS_SIZE n /\
                  module_basis s
                   (subgroup_generated
                     (FST(base_change_module (r,s) h M))
                     {w | w IN group_carrier
                                (FST(base_change_module (r,s) h M)) /\
                          !i. i IN idx
                              ==> base_change_map (r,s) h (M,M) (opm i) w =
                                  SND(base_change_module (r,s) h M)
                                     (c i) w},
                    SND(base_change_module (r,s) h M)) b) <=>
             (?b. b HAS_SIZE n /\
                  module_basis s
                   (subgroup_generated
                     (FST(base_change_module (r,s) h N))
                     {w | w IN group_carrier
                                (FST(base_change_module (r,s) h N)) /\
                          !i. i IN idx
                              ==> base_change_map (r,s) h (N,N) (opn i) w =
                                  SND(base_change_module (r,s) h N)
                                     (c i) w},
                    SND(base_change_module (r,s) h N)) b))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "hh mm mn fh inj ain un cof ops tw" THEN
  SUBGOAL_THEN
   `!i. i IN idx
        ==> module_homomorphism r (M:B group#(A->B->B),M)
             ((opm:K->B->B) i)`
  (LABEL_TAC "omh") THENL
   [X_GEN_TAC `i:K` THEN DISCH_THEN(LABEL_TAC "iin") THEN
    MP_TAC(ISPECL
     [`r:A ring`; `M:B group#(A->B->B)`; `N:D group#(A->D->D)`; `f:B->D`;
      `(opm:K->B->B) i`; `(opn:K->D->D) i`]
     MODULE_ENDOMORPHISM_INJECTIVE_PULLBACK) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["mm"; "mn"; "fh"; "inj"] THEN
    CONJ_TAC THENL
     [MG_PX_INST_THEN "ops" [`i:K`] ["iin"] (ACCEPT_TAC o CONJUNCT2);
      X_GEN_TAC `x:B` THEN DISCH_THEN(LABEL_TAC "xin") THEN
      MG_PX_INST_THEN "tw" [`i:K`; `x:B`] ["iin"; "xin"] ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:C ring`;
    `base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))`;
    `base_change_module (r,s) (h:A->C) (N:D group#(A->D->D))`;
    `base_change_map (r,s) (h:A->C)
      (M:B group#(A->B->B),N:D group#(A->D->D)) f`;
    `idx:K->bool`;
    `\i:K. base_change_map (r,s) (h:A->C)
            (M:B group#(A->B->B),M) (opm i)`;
    `\i:K. base_change_map (r,s) (h:A->C)
            (N:D group#(A->D->D),N) (opn i)`;
    `c:K->C`; `n:num`]
   MODULE_COMMON_EIGENSPACE_ISOMORPHIC_BASIS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_BASE_CHANGE_MODULE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_BASE_CHANGE_MODULE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_ISOMORPHISM_BASE_CHANGE_MAP_UNIT_MULTIPLE THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:K` THEN DISCH_THEN(LABEL_TAC "iin") THEN
    MG_PX_INST_THEN "ops" [`i:K`] ["iin"]
     (CONJUNCTS_THEN2 (LABEL_TAC "ci") (LABEL_TAC "on")) THEN
    MG_PX_INST_THEN "omh" [`i:K`] ["iin"] (LABEL_TAC "om") THEN
    USE_THEN "ci" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THEN
    MATCH_MP_TAC MG_PX_MODULE_HOMOMORPHISM_BASE_CHANGE_MAP THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`i:K`; `w:(C#B->A)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iin") (LABEL_TAC "win")) THEN
    MG_PX_INST_THEN "ops" [`i:K`] ["iin"] (LABEL_TAC "on" o CONJUNCT2) THEN
    MG_PX_INST_THEN "omh" [`i:K`] ["iin"] (LABEL_TAC "om") THEN
    MP_TAC(ISPECL
     [`r:A ring`; `s:C ring`; `h:A->C`; `M:B group#(A->B->B)`;
      `N:D group#(A->D->D)`; `f:B->D`; `(opm:K->B->B) i`;
      `(opn:K->D->D) i`]
     BASE_CHANGE_MAP_COMMUTE) THEN
    ANTS_TAC THENL
     [MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
       ["hh"; "mm"; "mn"; "fh"; "om"; "on"] THEN
      X_GEN_TAC `x:B` THEN DISCH_THEN(LABEL_TAC "xin") THEN
      MG_PX_INST_THEN "tw" [`i:K`; `x:B`] ["iin"; "xin"]
       (ACCEPT_TAC o CONJUNCT2);
      DISCH_THEN MATCH_MP_TAC THEN USE_THEN "win" ACCEPT_TAC]]);;

(* In the same setting, for one pair of operators u on M and u' on N that f  *)
(* intertwines and w in the base change of M: the base change of u kills w,  *)
(* or multiplies it by c, exactly when the base change of u' does so with    *)
(* the image of w.                                                           *)

let BASE_CHANGE_MAP_UNIT_MULTIPLE_EIGEN = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) (N:D group#(A->D->D)) f a u u'.
        ring_homomorphism(r,s) h /\ module r M /\ module r N /\
        module_homomorphism r (M,N) f /\
        (!x. x IN group_carrier(FST M) /\ f x = group_id(FST N)
             ==> x = group_id(FST M)) /\
        a IN ring_carrier r /\ ring_unit s (h a) /\
        (!y. y IN group_carrier(FST N)
             ==> ?x. x IN group_carrier(FST M) /\ f x = SND N a y) /\
        module_homomorphism r (N,N) u' /\
        (!x. x IN group_carrier(FST M)
             ==> u x IN group_carrier(FST M) /\ f(u x) = u'(f x))
        ==> !w. w IN group_carrier(FST(base_change_module (r,s) h M))
                ==> (base_change_map (r,s) h (M,M) u w =
                     group_id(FST(base_change_module (r,s) h M)) <=>
                     base_change_map (r,s) h (N,N) u'
                      (base_change_map (r,s) h (M,N) f w) =
                     group_id(FST(base_change_module (r,s) h N))) /\
                    (!c. c IN ring_carrier s
                         ==> (base_change_map (r,s) h (M,M) u w =
                              SND(base_change_module (r,s) h M) c w <=>
                              base_change_map (r,s) h (N,N) u'
                               (base_change_map (r,s) h (M,N) f w) =
                              SND(base_change_module (r,s) h N) c
                               (base_change_map (r,s) h (M,N) f w)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "hh mm mn fh inj ain un cof uh' tw" THEN
  X_GEN_TAC `w:(C#B->A)->bool` THEN DISCH_THEN(LABEL_TAC "win") THEN
  SUBGOAL_THEN `module_homomorphism r (M:B group#(A->B->B),M) (u:B->B)`
  (LABEL_TAC "uh") THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `M:B group#(A->B->B)`; `N:D group#(A->D->D)`; `f:B->D`;
      `u:B->B`; `u':D->D`] MODULE_ENDOMORPHISM_INJECTIVE_PULLBACK) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["mm"; "mn"; "fh"; "inj"; "uh'"; "tw"];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `M:B group#(A->B->B)`;
    `N:D group#(A->D->D)`; `f:B->D`; `a:A`]
   MODULE_ISOMORPHISM_BASE_CHANGE_MAP_UNIT_MULTIPLE) THEN
  ANTS_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["hh"; "mm"; "mn"; "fh"; "inj"; "ain"; "un"; "cof"];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ph") (CONJUNCTS_THEN2
   (LABEL_TAC "pg") (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "uq")))) THEN
  USE_THEN "pg" (LABEL_TAC "pid" o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  USE_THEN "ph" (LABEL_TAC "psm" o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
  MP_TAC(ISPECL
   [`s:C ring`; `base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))`]
   MODULE_SMUL_GEN) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MODULE_BASE_CHANGE_MODULE THEN
    USE_THEN "hh" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "mm" ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "sm")] THEN
  SUBGOAL_THEN
   `base_change_map (r,s) (h:A->C) (M:B group#(A->B->B),M) u w IN
    group_carrier(FST(base_change_module (r,s) h M))`
  (LABEL_TAC "bu") THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `s:C ring`; `h:A->C`; `M:B group#(A->B->B)`;
      `M:B group#(A->B->B)`; `u:B->B`]
     MG_PX_MODULE_HOMOMORPHISM_BASE_CHANGE_MAP) THEN
    ANTS_TAC THENL
     [MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
       ["hh"; "mm"; "uh"];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "win" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `M:B group#(A->B->B)`;
    `N:D group#(A->D->D)`; `f:B->D`; `u:B->B`; `u':D->D`]
   BASE_CHANGE_MAP_COMMUTE) THEN
  ANTS_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["hh"; "mm"; "mn"; "fh"; "uh"; "uh'"] THEN
    X_GEN_TAC `x:B` THEN DISCH_THEN(LABEL_TAC "xin") THEN
    MG_PX_INST_THEN "tw" [`x:B`] ["xin"] (ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `w:(C#B->A)->bool`) THEN
  ANTS_TAC THENL [USE_THEN "win" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONJ_TAC THENL
   [USE_THEN "pid" (SUBST1_TAC o SYM) THEN EQ_TAC THENL
     [DISCH_THEN SUBST1_TAC THEN REFL_TAC;
      DISCH_THEN(LABEL_TAC "eq") THEN REMOVE_THEN "uq" MATCH_MP_TAC THEN
      USE_THEN "bu" (fun th -> REWRITE_TAC[th; GROUP_ID]) THEN
      USE_THEN "eq" ACCEPT_TAC];
    X_GEN_TAC `c:C` THEN DISCH_THEN(LABEL_TAC "cin") THEN
    MG_PX_INST_THEN "psm" [`c:C`; `w:(C#B->A)->bool`] ["cin"; "win"]
     (SUBST1_TAC o SYM) THEN
    EQ_TAC THENL
     [DISCH_THEN SUBST1_TAC THEN REFL_TAC;
      DISCH_THEN(LABEL_TAC "eq") THEN REMOVE_THEN "uq" MATCH_MP_TAC THEN
      USE_THEN "bu" (fun th -> REWRITE_TAC[th]) THEN
      MG_PX_INST_THEN "sm" [`c:C`; `w:(C#B->A)->bool`] ["cin"; "win"]
       (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "eq" ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* If q^m N lies in the image of f : M -> N, N has no torsion, and an        *)
(* operator u on M with values in q M is carried by f to an endomorphism u'  *)
(* of N, then the (m+1)-th iterate of u' maps N into q N.                    *)
(* ------------------------------------------------------------------------- *)

let MODULE_ENDOMORPHISM_ITER_MULTIPLE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f u u' q m.
        module r M /\ module r N /\
        module_torsion r N = {group_id(FST N)} /\
        q IN ring_carrier r /\ ~(ring_pow r q m = ring_0 r) /\
        module_homomorphism r (M,N) f /\
        (!y. y IN group_carrier(FST N)
             ==> ?x. x IN group_carrier(FST M) /\
                     f x = SND N (ring_pow r q m) y) /\
        module_homomorphism r (N,N) u' /\
        (!x. x IN group_carrier(FST M)
             ==> f(u x) = u'(f x) /\
                 ?z. z IN group_carrier(FST M) /\ u x = SND M q z)
        ==> !y. y IN group_carrier(FST N)
                ==> ?z. z IN group_carrier(FST N) /\
                        ITER (m + 1) u' y = SND N q z`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `f:B->C`; `u:B->B`; `u':C->C`; `q:A`; `m:num`] THEN
  INTRO_TAC "mg mh tf qin qnz fh cof uh ub" THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (f:B->C) x IN group_carrier H) /\
    (!a x. a IN ring_carrier r /\ x IN group_carrier G
           ==> f ((e:A->B->B) a x) = (e':A->C->C) a (f x)) /\
    (!y. y IN group_carrier H ==> (u':C->C) y IN group_carrier H) /\
    (!a y. a IN ring_carrier r /\ y IN group_carrier H
           ==> u' (e' a y) = e' a (u' y))`
  (DESTRUCT_TAC "fin fsm uin usm") THENL
   [USE_THEN "fh" MP_TAC THEN USE_THEN "uh" MP_TAC THEN
    REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (!y. y IN group_carrier H
             ==> ITER n (u':C->C) y IN group_carrier H) /\
        (!a y. a IN ring_carrier r /\ y IN group_carrier H
               ==> ITER n u' ((e':A->C->C) a y) = e' a (ITER n u' y))`
  (LABEL_TAC "it") THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "i1") (LABEL_TAC "i2")) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:C` THEN DISCH_THEN(LABEL_TAC "yin") THEN
      MG_PX_INST_THEN "i1" [`y:C`] ["yin"] (LABEL_TAC "iy") THEN
      MG_PX_INST_THEN "uin" [`ITER n (u':C->C) y`] ["iy"] ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`a:A`; `y:C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ain") (LABEL_TAC "yin")) THEN
      MG_PX_INST_THEN "i1" [`y:C`] ["yin"] (LABEL_TAC "iy") THEN
      MG_PX_INST_THEN "i2" [`a:A`; `y:C`] ["ain"; "yin"] SUBST1_TAC THEN
      MG_PX_INST_THEN "usm" [`a:A`; `ITER n (u':C->C) y`] ["ain"; "iy"]
       ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "mh" (LABEL_TAC "sh" o MATCH_MP MODULE_SMUL) THEN
  USE_THEN "mh" (LABEL_TAC "msh" o MATCH_MP MODULE_MUL_SMUL) THEN
  SUBGOAL_THEN `!n. ring_pow r (q:A) n IN ring_carrier r`
  (LABEL_TAC "qp") THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_POW THEN USE_THEN "qin" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. x IN group_carrier G
          ==> ?z. z IN group_carrier G /\
                  ITER n (u':C->C) ((f:B->C) x) =
                  (e':A->C->C) (ring_pow r q n) (f z)`
  (LABEL_TAC "key") THENL
   [INDUCT_TAC THEN X_GEN_TAC `x:B` THEN DISCH_THEN(LABEL_TAC "xin") THENL
     [EXISTS_TAC `x:B` THEN
      USE_THEN "xin" (fun th -> REWRITE_TAC[th; ITER; ring_pow]) THEN
      CONV_TAC SYM_CONV THEN
      USE_THEN "mh" (MATCH_MP_TAC o MATCH_MP MODULE_1_SMUL) THEN
      MG_PX_INST_THEN "fin" [`x:B`] ["xin"] ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [USE_THEN "xin" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B`
     (CONJUNCTS_THEN2 (LABEL_TAC "zin") (LABEL_TAC "zeq"))) THEN
    MG_PX_INST_THEN "ub" [`z:B`] ["zin"]
     (CONJUNCTS_THEN2 (LABEL_TAC "uz") (X_CHOOSE_THEN `z':B`
       (CONJUNCTS_THEN2 (LABEL_TAC "zin'") (LABEL_TAC "uzq")))) THEN
    EXISTS_TAC `z':B` THEN
    USE_THEN "zin'" (fun th -> REWRITE_TAC[th; ITER]) THEN
    USE_THEN "zeq" SUBST1_TAC THEN
    MG_PX_INST_THEN "fin" [`z:B`] ["zin"] (LABEL_TAC "fz") THEN
    MG_PX_INST_THEN "fin" [`z':B`] ["zin'"] (LABEL_TAC "fz'") THEN
    USE_THEN "qp" (LABEL_TAC "qn" o SPEC `n:num`) THEN
    MG_PX_INST_THEN "usm" [`ring_pow r (q:A) n`; `(f:B->C) z`] ["qn"; "fz"]
     SUBST1_TAC THEN
    USE_THEN "uz" (SUBST1_TAC o SYM) THEN USE_THEN "uzq" SUBST1_TAC THEN
    MG_PX_INST_THEN "fsm" [`q:A`; `z':B`] ["qin"; "zin'"] SUBST1_TAC THEN
    MG_PX_INST_THEN "msh" [`ring_pow r (q:A) n`; `q:A`; `(f:B->C) z'`]
     ["qn"; "qin"; "fz'"] (SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[ring_pow] THEN
    MATCH_MP_TAC RING_MUL_SYM THEN
    USE_THEN "qn" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "qin" ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `y:C` THEN DISCH_THEN(LABEL_TAC "yin") THEN
  MG_PX_INST_THEN "cof" [`y:C`] ["yin"] (X_CHOOSE_THEN `x:B`
   (CONJUNCTS_THEN2 (LABEL_TAC "xin") (LABEL_TAC "xy"))) THEN
  USE_THEN "key" (MP_TAC o SPECL [`m + 1`; `x:B`]) THEN
  ANTS_TAC THENL [USE_THEN "xin" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B`
   (CONJUNCTS_THEN2 (LABEL_TAC "zin") (LABEL_TAC "zeq"))) THEN
  EXISTS_TAC `(f:B->C) z` THEN
  MG_PX_INST_THEN "fin" [`z:B`] ["zin"] (LABEL_TAC "fz") THEN
  USE_THEN "fz" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "qp" (LABEL_TAC "qm" o SPEC `m:num`) THEN
  USE_THEN "it" (MP_TAC o SPEC `m + 1`) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iin") (LABEL_TAC "ism")) THEN
  MG_PX_INST_THEN "iin" [`y:C`] ["yin"] (LABEL_TAC "iy") THEN
  MG_PX_INST_THEN "sh" [`q:A`; `(f:B->C) z`] ["qin"; "fz"]
   (LABEL_TAC "qfz") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(H:C group,e':A->C->C)`; `ring_pow r (q:A) m`;
    `ITER (m + 1) (u':C->C) y`; `(e':A->C->C) q ((f:B->C) z)`]
   MODULE_TORSION_FREE_SMUL_CANCEL) THEN
  REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
   ["mh"; "tf"; "qm"; "qnz"; "iy"; "qfz"] THEN
  MG_PX_INST_THEN "ism" [`ring_pow r (q:A) m`; `y:C`] ["qm"; "yin"]
   (SUBST1_TAC o SYM) THEN
  USE_THEN "xy" (SUBST1_TAC o SYM) THEN USE_THEN "zeq" SUBST1_TAC THEN
  MG_PX_INST_THEN "msh" [`ring_pow r (q:A) m`; `q:A`; `(f:B->C) z`]
   ["qm"; "qin"; "fz"] (SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  USE_THEN "qin" (fun th ->
    REWRITE_TAC[MATCH_MP RING_POW_ADD th; MATCH_MP RING_POW_1 th]));;

(* ------------------------------------------------------------------------- *)
(* 2. THE TRANSPORT OF THE EIGENPLANE. (tg,sm) and xm are modules over the   *)
(* p-adic integers, ev : tg -> xm is an injective homomorphism whose image   *)
(* holds p^m xm, and ev carries the operators opt t on tg to endomorphisms   *)
(* opx t of xm (t in hecke_alg). fK is a field of characteristic 0 with      *)
(* homomorphisms i0 from the p-adic integers and ph from the ring of the     *)
(* coefficients of fm at the primes of gl. If in fK (x) xm the common        *)
(* eigenspace of the opx (hecke_gen l), l in gl, at the eigenvalues          *)
(* ph (a_l) has a basis of size 2 and the operators of the eigen-ideal of fm *)
(* kill it, then the same holds in fK (x) tg for the opt t: the base change  *)
(* of ev is an isomorphism, because p is a unit of fK.                       *)
(* ------------------------------------------------------------------------- *)

let PERIOD_ISOGENY_EIGENPLANE_TRANSPORT = prove
 (`!(fm:complex->complex) (gl:num->bool) p (tg:Q group) sm
    (xm:Y group#((num->int->bool)->Y->Y)) (ev:Q->Y)
    (opt:((num->num)->int)->Q->Q) (opx:((num->num)->int)->Y->Y)
    (fK:C ring) (i0:(num->int->bool)->C) (ph:complex->C) m.
     prime p /\ (!l. l IN gl ==> prime l) /\
     field fK /\ ring_char fK = 0 /\
     ring_homomorphism (padic_integer_ring p,fK) i0 /\
     ring_homomorphism
      (subring_generated complex_ring {qcoefficient (&1) fm l | l IN gl},fK) ph
          /\
     module (padic_integer_ring p) (tg,sm) /\
     module (padic_integer_ring p) xm /\
     module_homomorphism (padic_integer_ring p) ((tg,sm),xm) ev /\
     (!x. x IN group_carrier tg /\ ev x = group_id(FST xm)
          ==> x = group_id tg) /\
     (!y. y IN group_carrier(FST xm)
          ==> ?x. x IN group_carrier tg /\
                  ev x =
                  SND xm (ring_of_num (padic_integer_ring p) (p EXP m)) y) /\
     (!t. t IN ring_carrier hecke_alg
          ==> module_homomorphism (padic_integer_ring p) (xm,xm) (opx t)) /\
     (!t x. t IN ring_carrier hecke_alg /\ x IN group_carrier tg
            ==> opt t x IN group_carrier tg /\
                ev (opt t x) = opx t (ev x)) /\
     (?c. c HAS_SIZE 2 /\
          module_basis fK
           (subgroup_generated
             (FST(base_change_module (padic_integer_ring p,fK) i0
                   xm))
             {w | w IN group_carrier
                        (FST(base_change_module
                              (padic_integer_ring p,fK) i0 xm)) /\
                  !l. l IN gl
                      ==> base_change_map (padic_integer_ring p,fK) i0
                           (xm,xm) (opx (hecke_gen l)) w =
                          SND(base_change_module
                               (padic_integer_ring p,fK) i0 xm)
                             (ph (qcoefficient (&1) fm l)) w},
            SND(base_change_module (padic_integer_ring p,fK) i0
                 xm)) c) /\
     (!t w. t IN ring_carrier hecke_alg /\
            t IN eigen_ideal complex_ring (\l. qcoefficient (&1) fm l) /\
            w IN group_carrier
                  (FST(base_change_module (padic_integer_ring p,fK) i0
                        xm)) /\
            (!l. l IN gl
                 ==> base_change_map (padic_integer_ring p,fK) i0
                      (xm,xm) (opx (hecke_gen l)) w =
                     SND(base_change_module
                          (padic_integer_ring p,fK) i0 xm)
                        (ph (qcoefficient (&1) fm l)) w)
            ==> base_change_map (padic_integer_ring p,fK) i0
                 (xm,xm) (opx t) w =
                group_id
                 (FST(base_change_module (padic_integer_ring p,fK) i0
                       xm)))
     ==> (?c. c HAS_SIZE 2 /\
              module_basis fK
               (subgroup_generated
                 (FST(base_change_module (padic_integer_ring p,fK) i0
                       (tg,sm)))
                 {w | w IN group_carrier
                            (FST(base_change_module
                                  (padic_integer_ring p,fK) i0 (tg,sm))) /\
                      !l. l IN gl
                          ==> base_change_map (padic_integer_ring p,fK) i0
                               ((tg,sm),(tg,sm)) (opt (hecke_gen l)) w =
                              SND(base_change_module
                                   (padic_integer_ring p,fK) i0 (tg,sm))
                                 (ph (qcoefficient (&1) fm l)) w},
                SND(base_change_module (padic_integer_ring p,fK) i0
                     (tg,sm))) c) /\
         (!t w. t IN ring_carrier hecke_alg /\
                t IN eigen_ideal complex_ring (\l. qcoefficient (&1) fm l) /\
                w IN group_carrier
                      (FST(base_change_module (padic_integer_ring p,fK) i0
                            (tg,sm))) /\
                (!l. l IN gl
                     ==> base_change_map (padic_integer_ring p,fK) i0
                          ((tg,sm),(tg,sm)) (opt (hecke_gen l)) w =
                         SND(base_change_module
                              (padic_integer_ring p,fK) i0 (tg,sm))
                            (ph (qcoefficient (&1) fm l)) w)
                ==> base_change_map (padic_integer_ring p,fK) i0
                     ((tg,sm),(tg,sm)) (opt t) w =
                    group_id
                     (FST(base_change_module (padic_integer_ring p,fK) i0
                           (tg,sm))))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "pp glp fk ch hi hph mt mx evh evi evc oxh evo lb kill" THEN
  SUBGOAL_THEN
   `ring_unit fK
     ((i0:(num->int->bool)->C)
      (ring_of_num (padic_integer_ring p) (p EXP m)))`
  (LABEL_TAC "pu") THENL
   [USE_THEN "hi" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    USE_THEN "fk" (fun th ->
      REWRITE_TAC[MATCH_MP FIELD_UNIT th; RING_OF_NUM]) THEN
    USE_THEN "ch" (fun th ->
      REWRITE_TAC[GEN_REWRITE_RULE I [RING_CHAR_EQ_0] th]) THEN
    REWRITE_TAC[EXP_EQ_0] THEN
    USE_THEN "pp" (fun th -> REWRITE_TAC[MATCH_MP PRIME_IMP_NZ th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!l. l IN gl ==> hecke_gen l IN ring_carrier hecke_alg`
  (LABEL_TAC "hg") THENL
   [X_GEN_TAC `l:num` THEN DISCH_THEN(LABEL_TAC "lin") THEN
    REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM] THEN
    DISJ2_TAC THEN MG_PX_INST_THEN "glp" [`l:num`] ["lin"] ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. l IN gl
       ==> (ph:complex->C) (qcoefficient (&1) fm l) IN ring_carrier fK`
  (LABEL_TAC "cl") THENL
   [X_GEN_TAC `l:num` THEN DISCH_THEN(LABEL_TAC "lin") THEN
    USE_THEN "hph" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET_UNIV; IN_ELIM_THM] THEN
    EXISTS_TAC `l:num` THEN USE_THEN "lin" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`padic_integer_ring p`; `fK:C ring`; `i0:(num->int->bool)->C`;
      `(tg:Q group,sm:(num->int->bool)->Q->Q)`;
      `xm:Y group#((num->int->bool)->Y->Y)`; `ev:Q->Y`;
      `ring_of_num (padic_integer_ring p) (p EXP m)`; `gl:num->bool`;
      `\l. (opt:((num->num)->int)->Q->Q) (hecke_gen l)`;
      `\l. (opx:((num->num)->int)->Y->Y) (hecke_gen l)`;
      `\l. (ph:complex->C) (qcoefficient (&1) fm l)`; `2`]
     MODULE_COMMON_EIGENSPACE_BASE_CHANGE_UNIT_MULTIPLE) THEN
    REWRITE_TAC[FST; SND; RING_OF_NUM] THEN ANTS_TAC THENL
     [MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
       ["hi"; "mt"; "mx"; "evh"; "evi"; "pu"; "evc"] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `l:num` THEN DISCH_THEN(LABEL_TAC "lin") THEN
        MG_PX_INST_THEN "hg" [`l:num`] ["lin"] (LABEL_TAC "hl") THEN
        CONJ_TAC THENL
         [MG_PX_INST_THEN "cl" [`l:num`] ["lin"] ACCEPT_TAC;
          MG_PX_INST_THEN "oxh" [`hecke_gen l`] ["hl"] ACCEPT_TAC];
        MAP_EVERY X_GEN_TAC [`l:num`; `x:Q`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lin") (LABEL_TAC "xin")) THEN
        MG_PX_INST_THEN "hg" [`l:num`] ["lin"] (LABEL_TAC "hl") THEN
        MG_PX_INST_THEN "evo" [`hecke_gen l`; `x:Q`] ["hl"; "xin"]
         ACCEPT_TAC];
      DISCH_THEN(fun th -> GEN_REWRITE_TAC I [th]) THEN
      USE_THEN "lb" ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`t:(num->num)->int`; `w:(C#Q->num->int->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tin") (CONJUNCTS_THEN2
   (LABEL_TAC "tei") (CONJUNCTS_THEN2 (LABEL_TAC "win")
     (LABEL_TAC "we")))) THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `fK:C ring`; `i0:(num->int->bool)->C`;
    `(tg:Q group,sm:(num->int->bool)->Q->Q)`;
    `xm:Y group#((num->int->bool)->Y->Y)`; `ev:Q->Y`;
    `ring_of_num (padic_integer_ring p) (p EXP m)`;
    `(opt:((num->num)->int)->Q->Q) t`; `(opx:((num->num)->int)->Y->Y) t`]
   BASE_CHANGE_MAP_UNIT_MULTIPLE_EIGEN) THEN
  REWRITE_TAC[FST; SND; RING_OF_NUM] THEN ANTS_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["hi"; "mt"; "mx"; "evh"; "evi"; "pu"; "evc"] THEN
    CONJ_TAC THENL
     [MG_PX_INST_THEN "oxh" [`t:(num->num)->int`] ["tin"] ACCEPT_TAC;
      X_GEN_TAC `x:Q` THEN DISCH_THEN(LABEL_TAC "xin") THEN
      MG_PX_INST_THEN "evo" [`t:(num->num)->int`; `x:Q`] ["tin"; "xin"]
       ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `w:(C#Q->num->int->bool)->bool`) THEN
  ANTS_TAC THENL [USE_THEN "win" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC I [CONJUNCT1 th]) THEN
  REMOVE_THEN "kill" MATCH_MP_TAC THEN
  USE_THEN "tin" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "tei" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`padic_integer_ring p`; `fK:C ring`; `i0:(num->int->bool)->C`;
      `(tg:Q group,sm:(num->int->bool)->Q->Q)`;
      `xm:Y group#((num->int->bool)->Y->Y)`; `ev:Q->Y`]
     MG_PX_MODULE_HOMOMORPHISM_BASE_CHANGE_MAP) THEN
    ANTS_TAC THENL
     [MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
       ["hi"; "mt"; "mx"; "evh"];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "win" ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `l:num` THEN DISCH_THEN(LABEL_TAC "lin") THEN
  MG_PX_INST_THEN "hg" [`l:num`] ["lin"] (LABEL_TAC "hl") THEN
  MG_PX_INST_THEN "cl" [`l:num`] ["lin"] (LABEL_TAC "cl'") THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `fK:C ring`; `i0:(num->int->bool)->C`;
    `(tg:Q group,sm:(num->int->bool)->Q->Q)`;
    `xm:Y group#((num->int->bool)->Y->Y)`; `ev:Q->Y`;
    `ring_of_num (padic_integer_ring p) (p EXP m)`;
    `(opt:((num->num)->int)->Q->Q) (hecke_gen l)`;
    `(opx:((num->num)->int)->Y->Y) (hecke_gen l)`]
   BASE_CHANGE_MAP_UNIT_MULTIPLE_EIGEN) THEN
  REWRITE_TAC[FST; SND; RING_OF_NUM] THEN ANTS_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["hi"; "mt"; "mx"; "evh"; "evi"; "pu"; "evc"] THEN
    CONJ_TAC THENL
     [MG_PX_INST_THEN "oxh" [`hecke_gen l`] ["hl"] ACCEPT_TAC;
      X_GEN_TAC `x:Q` THEN DISCH_THEN(LABEL_TAC "xin") THEN
      MG_PX_INST_THEN "evo" [`hecke_gen l`; `x:Q`] ["hl"; "xin"]
       ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `w:(C#Q->num->int->bool)->bool`) THEN
  ANTS_TAC THENL [USE_THEN "win" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(ph:complex->C) (qcoefficient (&1) fm l)` o
    CONJUNCT2) THEN
  ANTS_TAC THENL [USE_THEN "cl'" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MG_PX_INST_THEN "we" [`l:num`] ["lin"] ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* 3. THE POWER OF THE LATTICE MAP. An element a of hecke_alg that kills the *)
(* classes of order p of J_0(M) maps the Tate module into p times itself     *)
(* (TATE_HECKE_REP_TORSION_KILLER_MULTIPLE). With the map e of               *)
(* JZERO_TATE_MODULE_PERIOD_LATTICE_ISOGENY and its exponent m, the (m+1)-th *)
(* iterate of the base change of the lattice map of s = gamma0_hecke_proj M  *)
(* a maps Z_p (x) the lattice into p times itself                            *)
(* (MODULE_ENDOMORPHISM_ITER_MULTIPLE: the base change of the lattice is     *)
(* free, so without torsion), and BASE_CHANGE_UNIT_PADIC_MULTIPLE descends   *)
(* this to the lattice: the lattice map of s^(m+1) maps the lattice into p   *)
(* times itself.                                                             *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("mgx_lam",`:(complex->complex)->complex`);;
new_type_abbrev("mgx_zp",`:num->int->bool`);;
new_type_abbrev("mgx_y",
 `:((num->int->bool)#((complex->complex)->complex)->int)->bool`);;

let JZERO_TORSION_KILLER_LATTICE_POW_MULTIPLE = prove
 (`!(k:B ring) (h:real->B) M p.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(M = 0) /\ prime p /\
        hecke_operators_commute_bar k h M
        ==> ?m. !a u.
              a IN ring_carrier hecke_alg /\
              (!y. y IN group_carrier (jzero k h M) /\
                   group_pow (jzero k h M) y p = group_id (jzero k h M)
                   ==> hecke_module_bar k h M a y = group_id (jzero k h M)) /\
              u IN group_carrier (gamma0_period_lattice_group M)
              ==> ?v. v IN group_carrier (gamma0_period_lattice_group M) /\
                      gamma0_period_lattice_hecke_end M
                       (ring_pow (gamma0_hecke_algebra M {})
                         (gamma0_hecke_proj M a) (m + 1)) u =
                      group_zpow (gamma0_period_lattice_group M) v (&p)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac ae mz pp com" THEN
  SUBGOAL_THEN
   `field (k:B ring) /\ ring_homomorphism (rational_field,k) (h:real->B)`
  (DESTRUCT_TAC "fld hom") THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD THEN
      USE_THEN "ac" ACCEPT_TAC;
      USE_THEN "ae" MP_TAC THEN REWRITE_TAC[algebraic_extension] THEN
      MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`]
    JZERO_TATE_MODULE_PERIOD_LATTICE_ISOGENY) THEN
  ANTS_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["ac"; "ae"; "mz"; "pp"; "com"] THEN
    X_GEN_TAC `q:num` THEN DISCH_THEN(LABEL_TAC "qp") THEN
    MATCH_MP_TAC HECKE_INPUTS_ALONG_OF_PRIME THEN
    MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["fld"; "hom"; "mz"; "qp"];
    ALL_TAC] THEN
  DISCH_THEN(CHOOSE_THEN (CHOOSE_THEN (DESTRUCT_TAC "eh ei ec eo"))) THEN
  EXISTS_TAC `m:num` THEN
  MAP_EVERY X_GEN_TAC [`a:(num->num)->int`; `u:mgx_lam`] THEN
  INTRO_TAC "ain kil uin" THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    MODULE_HECKE_MODULE_BAR) THEN
  ANTS_TAC THENL
   [USE_THEN "fld" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "mhb")] THEN
  USE_THEN "mhb" (LABEL_TAC "ab" o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`jzero (k:B ring) h M`; `p:num`]
    MODULE_PADIC_TATE_MODULE) THEN
  ANTS_TAC THENL
   [USE_THEN "ab" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "pp" ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "mt")] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(tate_module (jzero (k:B ring) h M) p)
        ==> ?z. z IN group_carrier(tate_module (jzero k h M) p) /\
                tate_hecke_rep (hecke_module_bar k h M) a x =
                tate_module_smul (jzero k h M) p
                 (ring_of_num (padic_integer_ring p) p) z`
  (LABEL_TAC "km") THENL
   [GEN_TAC THEN DISCH_THEN(LABEL_TAC "xin") THEN
    MATCH_MP_TAC TATE_HECKE_REP_TORSION_KILLER_MULTIPLE THEN
    EXISTS_TAC `hecke_alg` THEN
    MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["pp"; "mhb"; "ain"; "kil"; "xin"];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `gamma0_hecke_proj M a IN ring_carrier (gamma0_hecke_algebra M {})`
  (LABEL_TAC "sin") THENL
   [REWRITE_TAC[GSYM GAMMA0_HECKE_PROJ_IMAGE] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN USE_THEN "ain" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `gamma0_hecke_proj M a`]
    GAMMA0_PERIOD_LATTICE_HECKE_END_INTEGER_LINEAR) THEN
  ANTS_TAC THENL
   [USE_THEN "mz" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sin" ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "sl")] THEN
  LABEL_TAC "ml" (SPEC `M:num` GAMMA0_PERIOD_LATTICE_GROUP_INTEGER_MODULE) THEN
  MP_TAC(SPEC `M:num` GAMMA0_PERIOD_LATTICE_GROUP_MODULE_BASIS) THEN
  ANTS_TAC THENL [USE_THEN "mz" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:mgx_lam->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "fb") (LABEL_TAC "bb"))) THEN
  MP_TAC(SPEC `M:num` GAMMA0_PERIOD_LATTICE_MODULE) THEN
  ANTS_TAC THENL [USE_THEN "mz" ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[gamma0_period_lattice_module] THEN
  DISCH_THEN(LABEL_TAC "tm") THEN
  MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN
  ANTS_TAC THENL [USE_THEN "pp" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "zpd" o MATCH_MP PID_IMP_INTEGRAL_DOMAIN o
    CONJUNCT1 o REWRITE_RULE[DVR] o CONJUNCT1) THEN
  MP_TAC(SPEC `p:num` PADIC_INTEGER_RING_CHAR) THEN
  ANTS_TAC THENL [USE_THEN "pp" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "zpc" o GEN_REWRITE_RULE I [RING_CHAR_EQ_0]) THEN
  SUBGOAL_THEN
   `~(ring_pow (padic_integer_ring p)
        (ring_of_num (padic_integer_ring p) p) m =
      ring_0 (padic_integer_ring p))`
  (LABEL_TAC "qnz") THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_EXP] THEN
    USE_THEN "zpc" (fun th -> REWRITE_TAC[th; EXP_EQ_0]) THEN
    USE_THEN "pp" (fun th -> REWRITE_TAC[MATCH_MP PRIME_IMP_NZ th]);
    ALL_TAC] THEN
  USE_THEN "ec" (LABEL_TAC "ec'" o REWRITE_RULE[RING_OF_NUM_EXP]) THEN
  ABBREV_TAC `lat = gamma0_period_lattice_group M` THEN
  ABBREV_TAC `za = \a (x:mgx_lam). group_zpow lat x a` THEN
  ABBREV_TAC
   `xm = base_change_module (integer_ring,padic_integer_ring p)
          (ring_of_int (padic_integer_ring p))
          (lat:mgx_lam group,za:int->mgx_lam->mgx_lam)` THEN
  POP_ASSUM(LABEL_TAC "xmd") THEN
  SUBGOAL_THEN
   `module (padic_integer_ring p) (xm:mgx_y group#(mgx_zp->mgx_y->mgx_y))`
  (LABEL_TAC "mx") THENL
   [EXPAND_TAC "xm" THEN MATCH_MP_TAC MODULE_BASE_CHANGE_MODULE THEN
    USE_THEN "ml" (fun th ->
      REWRITE_TAC[th; RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_torsion (padic_integer_ring p)
     (xm:mgx_y group#(mgx_zp->mgx_y->mgx_y)) = {group_id(FST xm)}`
  (LABEL_TAC "tfx") THENL
   [MP_TAC(ISPECL
     [`padic_integer_ring p`; `FST(xm:mgx_y group#(mgx_zp->mgx_y->mgx_y))`;
      `SND(xm:mgx_y group#(mgx_zp->mgx_y->mgx_y))`;
      `IMAGE (module_tensor integer_ring
               (algebra_module (integer_ring,padic_integer_ring p)
                 (ring_of_int (padic_integer_ring p)),
                (lat:mgx_lam group,za:int->mgx_lam->mgx_lam))
               (ring_1 (padic_integer_ring p))) b`]
     MODULE_BASIS_TORSION_FREE) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "zpd" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "mx" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN USE_THEN "fb" ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`integer_ring`; `padic_integer_ring p`;
      `ring_of_int (padic_integer_ring p)`;
      `(lat:mgx_lam group,za:int->mgx_lam->mgx_lam)`; `b:mgx_lam->bool`]
     MODULE_BASIS_BASE_CHANGE_MODULE) THEN
    USE_THEN "xmd" (fun th -> REWRITE_TAC[th]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
      MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
       ["ml"; "bb"; "fb"];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism (padic_integer_ring p)
     (xm:mgx_y group#(mgx_zp->mgx_y->mgx_y),xm)
     (base_change_map (integer_ring,padic_integer_ring p)
       (ring_of_int (padic_integer_ring p))
       ((lat:mgx_lam group,za:int->mgx_lam->mgx_lam),(lat,za))
       (gamma0_period_lattice_hecke_end M (gamma0_hecke_proj M a)))`
  (LABEL_TAC "ah") THENL
   [EXPAND_TAC "xm" THEN
    MATCH_MP_TAC MG_PX_MODULE_HOMOMORPHISM_BASE_CHANGE_MAP THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    USE_THEN "ml" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sl" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(xm:mgx_y group#(mgx_zp->mgx_y->mgx_y)))
        ==> ?z. z IN group_carrier(FST xm) /\
                ITER (m + 1)
                 (base_change_map (integer_ring,padic_integer_ring p)
                   (ring_of_int (padic_integer_ring p))
                   ((lat:mgx_lam group,za:int->mgx_lam->mgx_lam),(lat,za))
                   (gamma0_period_lattice_hecke_end M
                     (gamma0_hecke_proj M a))) y =
                SND xm (ring_of_num (padic_integer_ring p) p) z`
  (LABEL_TAC "itx") THENL
   [USE_THEN "eh" (fun th -> MP_TAC(ISPECL
     [`padic_integer_ring p`;
      `(tate_module (jzero (k:B ring) h M) p,
        tate_module_smul (jzero (k:B ring) h M) p)`;
      `xm:mgx_y group#(mgx_zp->mgx_y->mgx_y)`; rand(concl th);
      `tate_hecke_rep (hecke_module_bar (k:B ring) h M) a`;
      `base_change_map (integer_ring,padic_integer_ring p)
        (ring_of_int (padic_integer_ring p))
        ((lat:mgx_lam group,za:int->mgx_lam->mgx_lam),(lat,za))
        (gamma0_period_lattice_hecke_end M (gamma0_hecke_proj M a))`;
      `ring_of_num (padic_integer_ring p) p`; `m:num`]
     MODULE_ENDOMORPHISM_ITER_MULTIPLE)) THEN
    REWRITE_TAC[FST; SND; RING_OF_NUM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["mt"; "mx"; "tfx"; "qnz"; "eh"; "ec'"; "ah"] THEN
    GEN_TAC THEN DISCH_THEN(LABEL_TAC "xin") THEN CONJ_TAC THENL
     [USE_THEN "eo" MATCH_MP_TAC THEN
      USE_THEN "ain" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "xin" ACCEPT_TAC;
      USE_THEN "km" MATCH_MP_TAC THEN USE_THEN "xin" ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `padic_integer_ring p`;
    `ring_of_int (padic_integer_ring p)`;
    `(lat:mgx_lam group,za:int->mgx_lam->mgx_lam)`]
   MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  ANTS_TAC THENL
   [USE_THEN "ml" (fun th ->
      REWRITE_TAC[th; RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  USE_THEN "xmd" (fun th -> REWRITE_TAC[FST; th]) THEN
  DISCH_THEN(LABEL_TAC "tin") THEN
  MP_TAC(ISPECL
   [`integer_ring`; `padic_integer_ring p`;
    `ring_of_int (padic_integer_ring p)`;
    `lat:mgx_lam group`; `za:int->mgx_lam->mgx_lam`;
    `lat:mgx_lam group`; `za:int->mgx_lam->mgx_lam`;
    `gamma0_period_lattice_hecke_end M (gamma0_hecke_proj M a)`]
   BASE_CHANGE_MAP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    USE_THEN "ml" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sl" ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_1 (padic_integer_ring p)` o CONJUNCT2) THEN
  REWRITE_TAC[RING_1] THEN DISCH_THEN(LABEL_TAC "bt") THEN
  USE_THEN "sl" (LABEL_TAC "sc" o REWRITE_RULE[FST] o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MP_TAC(ISPECL
   [`group_carrier (lat:mgx_lam group)`;
    `module_tensor integer_ring
      (algebra_module (integer_ring,padic_integer_ring p)
        (ring_of_int (padic_integer_ring p)),
       (lat:mgx_lam group,za:int->mgx_lam->mgx_lam))
      (ring_1 (padic_integer_ring p))`;
    `gamma0_period_lattice_hecke_end M (gamma0_hecke_proj M a)`;
    `base_change_map (integer_ring,padic_integer_ring p)
      (ring_of_int (padic_integer_ring p))
      ((lat:mgx_lam group,za:int->mgx_lam->mgx_lam),(lat,za))
      (gamma0_period_lattice_hecke_end M (gamma0_hecke_proj M a))`]
   ITER_INTERTWINE_INVARIANT) THEN
  ANTS_TAC THENL
   [USE_THEN "sc" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `x:mgx_lam` THEN DISCH_THEN(LABEL_TAC "xin") THEN
    CONV_TAC SYM_CONV THEN
    MG_PX_INST_THEN "bt" [`x:mgx_lam`] ["xin"] ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`m + 1`; `u:mgx_lam`]) THEN
  ANTS_TAC THENL [USE_THEN "uin" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iu") (LABEL_TAC "tiu")) THEN
  MP_TAC(ISPECL
   [`gamma0_hecke_algebra M {}`; `lat:mgx_lam group`;
    `gamma0_period_lattice_hecke_end M`; `gamma0_hecke_proj M a`;
    `u:mgx_lam`] MODULE_ITER_SMUL) THEN
  ANTS_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["tm"; "sin"; "uin"];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "isp" o SPEC `m + 1`) THEN
  MG_PX_INST_THEN "tin" [`u:mgx_lam`] ["uin"] (LABEL_TAC "tu") THEN
  USE_THEN "itx" (MP_TAC o SPEC
   `module_tensor integer_ring
     (algebra_module (integer_ring,padic_integer_ring p)
       (ring_of_int (padic_integer_ring p)),
      (lat:mgx_lam group,za:int->mgx_lam->mgx_lam))
     (ring_1 (padic_integer_ring p)) (u:mgx_lam)`) THEN
  ANTS_TAC THENL [USE_THEN "tu" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:mgx_y`
   (CONJUNCTS_THEN2 (LABEL_TAC "zin") (LABEL_TAC "zeq"))) THEN
  MP_TAC(ISPECL
   [`p:num`; `lat:mgx_lam group`; `za:int->mgx_lam->mgx_lam`;
    `b:mgx_lam->bool`;
    `ITER (m + 1)
      (gamma0_period_lattice_hecke_end M (gamma0_hecke_proj M a))
      (u:mgx_lam)`;
    `z:mgx_y`] BASE_CHANGE_UNIT_PADIC_MULTIPLE) THEN
  USE_THEN "xmd" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["pp"; "ml"; "fb"; "bb"; "iu"; "zin"] THEN
    USE_THEN "tiu" SUBST1_TAC THEN USE_THEN "zeq" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "isp" SUBST1_TAC THEN EXPAND_TAC "za" THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The form in which the support of a maximal ideal uses it: if a + i = 1 in *)
(* hecke_alg and a kills the classes of order p of J_0(M), then every        *)
(* element u of the period lattice is p v + i w with v and w in the lattice  *)
(* (p and i acting through the Hecke algebra of the cusp forms): for the     *)
(* image s of a and the exponent m, 1 - s^(m+1) is a multiple of the image 1 *)
(* - s of i.                                                                 *)
(* ------------------------------------------------------------------------- *)

let JZERO_TORSION_KILLER_LATTICE_DECOMPOSITION = prove
 (`!(k:B ring) (h:real->B) M p a i u.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(M = 0) /\ prime p /\
        hecke_operators_commute_bar k h M /\
        a IN ring_carrier hecke_alg /\ i IN ring_carrier hecke_alg /\
        ring_add hecke_alg a i = ring_1 hecke_alg /\
        (!y. y IN group_carrier (jzero k h M) /\
             group_pow (jzero k h M) y p = group_id (jzero k h M)
             ==> hecke_module_bar k h M a y = group_id (jzero k h M)) /\
        u IN group_carrier (gamma0_period_lattice_group M)
        ==> ?v w. v IN group_carrier (gamma0_period_lattice_group M) /\
                  w IN group_carrier (gamma0_period_lattice_group M) /\
                  u = group_mul (gamma0_period_lattice_group M)
                       (gamma0_period_lattice_hecke_end M
                         (ring_of_num (gamma0_hecke_algebra M {}) p) v)
                       (gamma0_period_lattice_hecke_end M
                         (gamma0_hecke_proj M i) w)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac ae mz pp com ain iin ai kil uin" THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`]
    JZERO_TORSION_KILLER_LATTICE_POW_MULTIPLE) THEN
  ANTS_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["ac"; "ae"; "mz"; "pp"; "com"];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (MP_TAC o SPECL
   [`a:(num->num)->int`; `u:mgx_lam`])) THEN
  ANTS_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["ain"; "kil"; "uin"];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:mgx_lam`
   (CONJUNCTS_THEN2 (LABEL_TAC "vin") (LABEL_TAC "kq"))) THEN
  LABEL_TAC "ph" (SPEC `M:num` GAMMA0_HECKE_PROJ_HOMOMORPHISM) THEN
  MP_TAC(SPEC `M:num` GAMMA0_PERIOD_LATTICE_MODULE) THEN
  ANTS_TAC THENL [USE_THEN "mz" ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[gamma0_period_lattice_module] THEN
  DISCH_THEN(LABEL_TAC "lm") THEN
  USE_THEN "ph" (fun th -> USE_THEN "ain" (fun th' -> LABEL_TAC "sin"
    (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ th th')))) THEN
  USE_THEN "ph" (fun th -> USE_THEN "iin" (fun th' -> LABEL_TAC "tin"
    (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ th th')))) THEN
  SUBGOAL_THEN
   `ring_add (gamma0_hecke_algebra M {}) (gamma0_hecke_proj M a)
      (gamma0_hecke_proj M i) = ring_1 (gamma0_hecke_algebra M {})`
  (LABEL_TAC "st") THENL
   [USE_THEN "ph" (fun th -> MP_TAC(SPECL
     [`a:(num->num)->int`; `i:(num->num)->int`]
     (MATCH_MP RING_HOMOMORPHISM_ADD th))) THEN
    ANTS_TAC THENL
     [USE_THEN "ain" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "iin" ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN USE_THEN "ai" SUBST1_TAC THEN
    USE_THEN "ph" (ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_1);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?g. g IN ring_carrier (gamma0_hecke_algebra M {}) /\
        ring_sub (gamma0_hecke_algebra M {})
         (ring_1 (gamma0_hecke_algebra M {}))
         (ring_pow (gamma0_hecke_algebra M {})
           (gamma0_hecke_proj M a) (m + 1)) =
        ring_mul (gamma0_hecke_algebra M {}) (gamma0_hecke_proj M i) g`
  (X_CHOOSE_THEN `g:(complex->complex)->complex->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "gin") (LABEL_TAC "geq"))) THENL
   [MP_TAC(ISPECL
     [`gamma0_hecke_algebra M {}`;
      `ideal_generated (gamma0_hecke_algebra M {}) {gamma0_hecke_proj M i}`;
      `ring_1 (gamma0_hecke_algebra M {})`; `gamma0_hecke_proj M a`; `m + 1`]
     RING_POW_SUB_IN_IDEAL) THEN
    REWRITE_TAC[RING_POW_ONE; RING_IDEAL_IDEAL_GENERATED; RING_1] THEN
    ANTS_TAC THENL
     [USE_THEN "sin" (fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL
       [`gamma0_hecke_algebra M {}`; `gamma0_hecke_proj M a`;
        `gamma0_hecke_proj M i`]
       (RING_RULE
         `!r (s:A) t. ring_add r s t = ring_1 r
                      ==> ring_sub r (ring_1 r) s = t`)) THEN
      MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
       ["sin"; "tin"; "st"] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
      USE_THEN "tin" (fun th -> REWRITE_TAC[th; IN_SING]);
      USE_THEN "tin" (fun th ->
        REWRITE_TAC[MATCH_MP IDEAL_GENERATED_SING_ALT th; IN_ELIM_THM]) THEN
      TRY(DISCH_THEN ACCEPT_TAC)];
    ALL_TAC] THEN
  USE_THEN "sin" (LABEL_TAC "spin" o SPEC `m + 1` o MATCH_MP RING_POW) THEN
  ABBREV_TAC
   `sp = ring_pow (gamma0_hecke_algebra M {}) (gamma0_hecke_proj M a)
          (m + 1)` THEN
  SUBGOAL_THEN
   `ring_sub (gamma0_hecke_algebra M {}) (ring_1 (gamma0_hecke_algebra M {}))
      sp IN ring_carrier (gamma0_hecke_algebra M {})`
  (LABEL_TAC "jin") THENL
   [MATCH_MP_TAC RING_SUB THEN
    USE_THEN "spin" (fun th -> REWRITE_TAC[th; RING_1]);
    ALL_TAC] THEN
  USE_THEN "lm" (LABEL_TAC "sl" o MATCH_MP MODULE_SMUL) THEN
  MG_PX_INST_THEN "sl"
   [`g:(complex->complex)->complex->complex`; `u:mgx_lam`] ["gin"; "uin"]
   (LABEL_TAC "win") THEN
  MAP_EVERY EXISTS_TAC
   [`v:mgx_lam`; `gamma0_period_lattice_hecke_end M g (u:mgx_lam)`] THEN
  USE_THEN "vin" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "win" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "lm" (fun th -> MP_TAC(SPECL [`p:num`; `v:mgx_lam`]
    (MATCH_MP MODULE_OF_NUM_SMUL th))) THEN
  ANTS_TAC THENL [USE_THEN "vin" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM GROUP_NPOW] THEN
  USE_THEN "kq" (SUBST1_TAC o SYM) THEN
  USE_THEN "lm" (fun th -> MP_TAC(SPECL
   [`gamma0_hecke_proj M i`; `g:(complex->complex)->complex->complex`;
    `u:mgx_lam`] (MATCH_MP MODULE_MUL_SMUL th))) THEN
  ANTS_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["tin"; "gin"; "uin"];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN USE_THEN "geq" (SUBST1_TAC o SYM) THEN
  USE_THEN "lm" (fun th -> MP_TAC(SPECL
   [`sp:(complex->complex)->complex->complex`;
    `ring_sub (gamma0_hecke_algebra M {})
      (ring_1 (gamma0_hecke_algebra M {}))
      (sp:(complex->complex)->complex->complex)`;
    `u:mgx_lam`] (MATCH_MP MODULE_ADD_SMUL th))) THEN
  ANTS_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["spin"; "jin"; "uin"];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`gamma0_hecke_algebra M {}`;
    `sp:(complex->complex)->complex->complex`]
   (RING_RULE
     `!r (x:A). ring_add r x (ring_sub r (ring_1 r) x) = ring_1 r`)) THEN
  USE_THEN "spin" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
  USE_THEN "lm" (MATCH_MP_TAC o MATCH_MP MODULE_1_SMUL) THEN
  USE_THEN "uin" ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The type abbreviations of this file are removed; the interface and the    *)
(* type invention flag are restored.                                         *)
(* ------------------------------------------------------------------------- *)

do_list remove_type_abbrev ["mgx_lam"; "mgx_zp"; "mgx_y"];;
the_interface := mg_jzero_period_exchange_saved_interface;;
type_invention_error := mg_jzero_period_exchange_saved_tie;;
