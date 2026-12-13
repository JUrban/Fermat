(* ========================================================================= *)
(* THE PRIME p THAT DIVIDES THE LEVEL ONCE: T_l - (l + 1) MAPS THE EXTENDING *)
(* PART INTO THE FINITE PART, FROM THE STABILITY OF THE FINITE PART UNDER    *)
(* THE HECKE ALGEBRA AND THE STATEMENT ON THE CLASSES FIXED BY INERTIA.      *)
(*                                                                           *)
(* k is a field with a homomorphism h from the rationals, (v,m) a place of   *)
(* k over p; J = jzero k h (N * p). The finite part mg_ip_fin k h N p (v,m)  *)
(* n and the extending part mg_ip_finpart k h N p (v,m) n are those of       *)
(* FLT/mg_ip_defs.ml. No theorem of this file asks that an instance          *)
(* exists.                                                                   *)
(*  - IN_MG_IP_FIN: a class lies in the finite part of the classes killed by *)
(*    n iff it lies in J, is killed by n and lies in the finite part at 0    *)
(*    (the good classes).                                                    *)
(*  - IN_MG_IP_FINPART: a class x lies in the extending part iff it lies in  *)
(*    J, is killed by n and x / y is good for a class y of J that the        *)
(*    inertia group at (v,m) fixes.                                          *)
(*  - MG_IP_P5_OF_P2: if the finite parts are subgroups that the Hecke       *)
(*    algebra maps into themselves, and T_l - (l + 1) maps every class fixed *)
(*    by the inertia group into the good classes (l a prime not dividing     *)
(*    N p), then T_l - (l + 1) maps the extending part of the classes killed *)
(*    by n into the finite part: for x / y good with y fixed,                *)
(*    t x = t (x / y) * t y for t = T_l - (l + 1) in the Hecke algebra.      *)
(* General lemma: HECKE_MODULE_BAR_HECKE_GEN_OF_NOT_COMMUTE (where the       *)
(* Hecke operators do not commute, a generator hecke_gen q of the Hecke      *)
(* algebra acts on jzero k h n as the trivial map: the twin of               *)
(* HECKE_MODULE_BAR_HECKE_GEN).                                              *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_ip_join_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ip_fin.ml";;
(* the files that the next line still reads are read with num on top,    *)
(* then complex, real, int: as in a first load of that file              *)
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/eiskernelkills.ml";;
type_invention_error := true;;

let mg_ip_join_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Where the Hecke operators do not commute, hecke_module_bar is the action  *)
(* through the family of the trivial maps: a generator acts trivially.       *)
(* ------------------------------------------------------------------------- *)

let HECKE_MODULE_BAR_HECKE_GEN_OF_NOT_COMMUTE = prove
 (`!(k:B ring) (h:real->B) n q x.
      field k /\ ~hecke_operators_commute_bar k h n /\ prime q /\
      x IN group_carrier(jzero k h n)
      ==> hecke_module_bar k h n (hecke_gen q) x = group_id(jzero k h n)`,
  let op0 = rand(rand(rhs(concl(SPEC_ALL hecke_module_bar)))) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(modular_function_field_bar (k:B ring) (h:real->B) n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module integer_ring
     (jzero (k:B ring) (h:real->B) n,
      \a c. group_zpow (jzero k h n) c a)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN
    ASM_SIMP_TAC[jzero; ABELIAN_CURVE_PIC0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `jzero (k:B ring) (h:real->B) n`;
    `\a c. group_zpow (jzero (k:B ring) (h:real->B) n) c a`;
    `{l:num | prime l}`; op0]
   COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_TRIVIAL];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `q:num` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[hecke_module_bar; hecke_gen; RESTRICTION]);;

(* ========================================================================= *)
(* MEMBERSHIP IN THE FINITE PART AND IN THE EXTENDING PART.                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The chosen covering is a tuple of its components (so that MG_IP_PARTS     *)
(* applies without an instance). The two lemmas after it are rewritten       *)
(* without the basic rewrites: PAIR would fold the components again.         *)
(* ------------------------------------------------------------------------- *)

let MG_IP_COVER_COMPONENTS = prove
 (`!(k:A ring) (h:real->A) N p v m.
        mg_ip_cover k h N p (v,m) =
        (((FST(FST(FST(mg_ip_cover k h N p (v,m)))),
           SND(FST(FST(mg_ip_cover k h N p (v,m))))),
          (FST(SND(FST(mg_ip_cover k h N p (v,m)))),
           SND(SND(FST(mg_ip_cover k h N p (v,m)))))),
         SND(mg_ip_cover k h N p (v,m)))`,
  REWRITE_TAC[PAIR]);;

let IN_MG_IP_FIN = prove
 (`!(k:A ring) (h:real->A) N p v m n x.
        x IN mg_ip_fin k h N p (v,m) n <=>
        x IN group_carrier(jzero k h (N * p)) /\
        group_pow (jzero k h (N * p)) x n = group_id(jzero k h (N * p)) /\
        x IN mg_ip_fin k h N p (v,m) 0`,
  let pp = MATCH_MP MG_IP_PARTS (SPEC_ALL MG_IP_COVER_COMPONENTS) in
  REPEAT GEN_TAC THEN
  PURE_REWRITE_TAC[CONJUNCT1 pp; IN_CURVE_COVER_FIN; GSYM jzero;
                   CONJUNCT1 group_pow; REFL_CLAUSE] THEN
  CONV_TAC TAUT);;

let IN_MG_IP_FINPART = prove
 (`!(k:A ring) (h:real->A) N p v m n x.
        x IN mg_ip_finpart k h N p (v,m) n <=>
        x IN group_carrier(jzero k h (N * p)) /\
        group_pow (jzero k h (N * p)) x n = group_id(jzero k h (N * p)) /\
        ?y. y IN group_carrier(jzero k h (N * p)) /\
            (!sg. sg IN group_carrier
                         (inertia_group (rational_field,k) h
                            (subring_generated k v) m)
                  ==> IMAGE (frag_extend (frag_of o
                               IMAGE (laurent_coeffmap (k,k) sg))) y = y) /\
            group_div (jzero k h (N * p)) x y IN mg_ip_fin k h N p (v,m) 0`,
  let pp = MATCH_MP MG_IP_PARTS (SPEC_ALL MG_IP_COVER_COMPONENTS) in
  REPEAT GEN_TAC THEN
  PURE_REWRITE_TAC[el 2 (CONJUNCTS pp); CONJUNCT1 pp; IN_CURVE_COVER_FINPART;
                   IN_CURVE_COVER_FIN; GSYM jzero; CONJUNCT1 group_pow;
                   REFL_CLAUSE; FORALL_IN_IMAGE] THEN
  EQ_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  EXISTS_TAC `y:((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_SIMP_TAC[GROUP_DIV]);;

(* ========================================================================= *)
(* THE JOIN.                                                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The three antecedents after the field: the finite parts are subgroups;    *)
(* the Hecke algebra maps them into themselves; T_l - (l + 1) maps a class   *)
(* fixed by the inertia group to a good class.                               *)
(* ------------------------------------------------------------------------- *)

let MG_IP_P5_OF_P2 = prove
 (`!(k:A ring) (h:real->A) N p v m.
        field k /\
        (!n. mg_ip_fin k h N p (v,m) n subgroup_of jzero k h (N * p)) /\
        (!n t x. t IN ring_carrier hecke_alg /\
                 x IN mg_ip_fin k h N p (v,m) n
                 ==> hecke_module_bar k h (N * p) t x IN
                     mg_ip_fin k h N p (v,m) n) /\
        (!l y. prime l /\ ~(l divides N * p) /\
               y IN group_carrier(jzero k h (N * p)) /\
               (!sg. sg IN group_carrier
                            (inertia_group (rational_field,k) h
                               (subring_generated k v) m)
                     ==> IMAGE (frag_extend (frag_of o
                                  IMAGE (laurent_coeffmap (k,k) sg))) y = y)
               ==> hecke_module_bar k h (N * p)
                    (ring_sub hecke_alg (hecke_gen l)
                       (poly_const integer_ring (&l + &1:int))) y IN
                   mg_ip_fin k h N p (v,m) 0)
        ==> !n l x. prime l /\ ~(l divides N * p) /\
                    x IN mg_ip_finpart k h N p (v,m) n
                    ==> hecke_module_bar k h (N * p)
                         (ring_sub hecke_alg (hecke_gen l)
                            (poly_const integer_ring (&l + &1:int))) x IN
                        mg_ip_fin k h N p (v,m) n`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk sub hk eis" THEN
  MAP_EVERY X_GEN_TAC
   [`n:num`; `l:num`;
    `x:((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool`] THEN
  INTRO_TAC "pl nd xf" THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N * p`]
    MODULE_HECKE_MODULE_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "md") THEN
  SUBGOAL_THEN
   `ring_sub hecke_alg (hecke_gen l)
      (poly_const integer_ring (&l + &1:int)) IN ring_carrier hecke_alg`
  (LABEL_TAC "tt") THENL
   [MATCH_MP_TAC RING_SUB THEN
    REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; POLY_CONST; IN_ELIM_THM;
                INTEGER_RING; IN_UNIV] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "xf" MP_TAC THEN REWRITE_TAC[IN_MG_IP_FINPART] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xc") (CONJUNCTS_THEN2
   (LABEL_TAC "xn") (X_CHOOSE_THEN
     `y:((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "yc") (CONJUNCTS_THEN2 (LABEL_TAC "yi")
       (LABEL_TAC "dg")))))) THEN
  (* t (x / y) and t y lie in the finite part at 0 *)
  USE_THEN "hk" (fun th -> USE_THEN "tt" (fun a -> USE_THEN "dg" (fun b ->
    LABEL_TAC "ta" (MATCH_MP th (CONJ a b))))) THEN
  USE_THEN "eis" (MP_TAC o SPECL
   [`l:num`; `y:((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "tb")] THEN
  (* t x is their product *)
  SUBGOAL_THEN
   `hecke_module_bar (k:A ring) h (N * p)
      (ring_sub hecke_alg (hecke_gen l)
         (poly_const integer_ring (&l + &1:int))) x =
    group_mul (jzero k h (N * p))
     (hecke_module_bar k h (N * p)
        (ring_sub hecke_alg (hecke_gen l)
           (poly_const integer_ring (&l + &1:int)))
        (group_div (jzero k h (N * p)) x y))
     (hecke_module_bar k h (N * p)
        (ring_sub hecke_alg (hecke_gen l)
           (poly_const integer_ring (&l + &1:int))) y)`
  (LABEL_TAC "eq") THENL
   [USE_THEN "md" (fun md ->
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_SMUL_MUL md); GROUP_DIV]) THEN
    AP_TERM_TAC THEN
    ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[IN_MG_IP_FIN] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "md" (fun md -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL md)) THEN
    ASM_REWRITE_TAC[];
    USE_THEN "md" (fun md ->
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_SMUL_POW md);
                   MATCH_MP MODULE_SMUL_ID md]);
    USE_THEN "eq" SUBST1_TAC THEN MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ip_join_saved_interface;;
type_invention_error := mg_ip_join_saved_tie;;
