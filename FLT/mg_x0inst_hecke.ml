(* ========================================================================= *)
(* THE HECKE OPERATORS AT THE PRIMES OTHER THAN q ON THE TORIC AND THE       *)
(* FINITE PART OF THE TORSION OF J_0(N q).                                   *)
(*                                                                           *)
(*  - CURVE_PUSHFORWARD_PRINCIPAL_SEPARABLE: principal divisors are pushed   *)
(*    forward to principal divisors along a finite separable extension.      *)
(*  - JZERO_HECKE_PRIME_IDENTITIES: the two degeneracy maps of a prime l     *)
(*    between the function fields of the levels n and n l are finite, with   *)
(*    the fundamental identity along the substitution q -> q^l and the push  *)
(*    forward of principal divisors along the inclusion.                     *)
(*  - JZERO_HECKE_GEN_CLASS: hecke_gen l acts on a class x of J_0(n) as the  *)
(*    correspondence does: x goes to the class of the push forward along the *)
(*    inclusion of the pull back along the substitution of a divisor of x.   *)
(* In the setting x0nq_join_setting (FLT/mg_x0inst_setting.ml), for a        *)
(* prime l other than q (l may divide N), with x0nq_res_hecke .. l the       *)
(* correspondence of l on the classes of the residue curve of X_0(N):        *)
(*  - X0NQ_TOWER_CORRESPONDENCE_TAC: the inclusion and the substitution are  *)
(*    morphisms of the coverings of the levels N q and N q l                 *)
(*    (X0NQ_TOWER_MORPHISMS), the identities hold over the base and on the   *)
(*    residue curves (the residue maps are finite and separable:             *)
(*    X0NQ_TOWER_RESIDUE_MAPS): a correspondence of coverings.               *)
(*  - X0NQ_TORIC_HECKE_PRIME: hecke_gen l maps toric n into itself           *)
(*    (CURVE_COVER_CORRESPONDENCE_TORIC).                                    *)
(*  - X0NQ_PAIR_HECKE_PRIME: the pair of classes of hecke_gen l x is the     *)
(*    image of the pair of x (CURVE_COVER_CORRESPONDENCE_SP_PAIR).           *)
(*  - X0NQ_CHART_SP_HECKE_PRIME: the specialization of the covering of       *)
(*    X_0(N) by one chart commutes with hecke_gen l                          *)
(*    (CURVE_CHART_CORRESPONDENCE_SP).                                       *)
(*  - X0NQ_ABQ_HECKE_PRIME: for n prime to q, l not dividing N q and x in    *)
(*    fin n, abq n (hecke_gen l x) is the pair of the images under           *)
(*    hecke_gen l of the two classes of abq n x.                             *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0inst_hecke_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0inst_tfjoin.ml";;
type_invention_error := false;;
needs "FLT/mg_bridge_hecke.ml";;
type_invention_error := false;;
needs "FLT/mg_x0tower_residue.ml";;
type_invention_error := false;;
needs "FLT/mg_x0tower_one.ml";;
type_invention_error := false;;
needs "FLT/mg_x0tower_morphisms.ml";;
type_invention_error := true;;

let mg_x0inst_hecke_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Principal divisors push forward along a finite separable extension (the   *)
(* twin of CURVE_FUNDAMENTAL_IDENTITY_SEPARABLE for the second input of a    *)
(* correspondence).                                                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_PUSHFORWARD_PRINCIPAL_SEPARABLE = prove
 (`!k l l' (h:A->B) (j:B->C).
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j
        ==> curve_pushforward_principal (k,l,l') h j`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_pushforward_principal] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PRINCIPAL_DIVISORS_PUSHFORWARD THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The two degeneracy maps of a prime l between the function fields of the   *)
(* levels n and n l over k: both are finite, the substitution q -> q^l has   *)
(* the fundamental identity and principal divisors push forward along the    *)
(* inclusion (the inputs of the Hecke correspondence in the notions of the   *)
(* correspondences of coverings).                                            *)
(* ------------------------------------------------------------------------- *)

let JZERO_HECKE_PRIME_IDENTITIES = prove
 (`!(k:B ring) (h:real->B) n l.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(n = 0) /\
        prime l
        ==> finite_extension
             (modular_function_field_bar k h n,
              modular_function_field_bar k h (n * l)) (laurent_qexpand k l) /\
            finite_extension
             (modular_function_field_bar k h n,
              modular_function_field_bar k h (n * l)) I /\
            curve_fundamental_identity
             (k,modular_function_field_bar k h n,
              modular_function_field_bar k h (n * l))
             (laurent_const k) (laurent_qexpand k l) /\
            curve_pushforward_principal
             (k,modular_function_field_bar k h n,
              modular_function_field_bar k h (n * l))
             (laurent_const k) I`,
  let he = prove
   (`!(k:B ring) n l.
        hecke_alpha_bar k n l = I /\
        hecke_beta_bar k n l = laurent_qexpand k l`,
    REWRITE_TAC[FUN_EQ_THM; hecke_alpha_bar; hecke_beta_bar; I_THM]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `l:num`; `n:num`]
    FINITE_ALONG_HECKE_BETA_BAR_OF_PRIME) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `l:num`; `n:num`]
    FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `n:num`; `l:num`]
    HECKE_INPUTS_ALONG_OF_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[hecke_inputs_along; curve_fundamental_identity;
              curve_pushforward_principal; he] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* hecke_gen l acts on a class x of J_0(n) as the class map of the           *)
(* correspondence: the push forward along the inclusion of the pull back     *)
(* along the substitution q -> q^l of a divisor of x.                        *)
(* ------------------------------------------------------------------------- *)

let JZERO_HECKE_GEN_CLASS = prove
 (`!(k:B ring) (h:real->B) n l x.
        field k /\ ring_homomorphism(rational_field,k) h /\
        hecke_operators_commute_bar k h n /\ ~(n = 0) /\ prime l /\
        x IN group_carrier(jzero k h n)
        ==> hecke_module_bar k h n (hecke_gen l) x =
            right_coset
             (free_abelian_group
               {P | curve_place (k,modular_function_field_bar k h n)
                                (laurent_const k) P})
             (curve_principal_divisors
               (k,modular_function_field_bar k h n) (laurent_const k) INTER
              {c | curve_divisor_degree
                    (k,modular_function_field_bar k h n)
                    (laurent_const k) c = &0})
             (curve_divisor_pushforward
               (modular_function_field_bar k h n,
                modular_function_field_bar k h (n * l)) I
               (curve_divisor_pullback
                 (k,modular_function_field_bar k h n,
                  modular_function_field_bar k h (n * l))
                 (laurent_const k) (laurent_qexpand k l)
                 (@d. d IN x)))`,
  let he = prove
   (`!(k:B ring) n l.
        hecke_alpha_bar k n l = I /\
        hecke_beta_bar k n l = laurent_qexpand k l`,
    REWRITE_TAC[FUN_EQ_THM; hecke_alpha_bar; hecke_beta_bar; I_THM]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `n:num`; `l:num`;
    `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   HECKE_MODULE_BAR_HECKE_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `hecke_inputs_along (k:B ring) h n l` ASSUME_TAC THENL
   [MATCH_MP_TAC HECKE_INPUTS_ALONG_OF_PRIME THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[hecke_operator_along] THEN
  REWRITE_TAC[hecke_pic0_bar; hecke_div_bar;
              GSYM modular_function_field_bar; he] THEN
  REFL_TAC);;

(* ========================================================================= *)
(* THE CORRESPONDENCE OF A PRIME l OTHER THAN q BETWEEN THE COVERINGS OF THE *)
(* LEVELS N q AND N q l.                                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The Hecke correspondence of l on Pic0 of the residue curve of X_0(N): the *)
(* class of the push forward along the inclusion into the function field of  *)
(* X_0(N l) of the pull back along the substitution q -> q^l of a divisor of *)
(* the class.                                                                *)
(* ------------------------------------------------------------------------- *)

let x0nq_res_hecke = new_definition
 `x0nq_res_hecke (k:A ring) N (v:B->bool) (red:B->A) l a =
   right_coset
    (free_abelian_group
      {y | curve_place
            (subfield_generated (x0_function_field k N)
               (IMAGE (laurent_const k o red) v),x0_function_field k N) I y})
    (curve_principal_divisors
      (subfield_generated (x0_function_field k N)
         (IMAGE (laurent_const k o red) v),x0_function_field k N) I INTER
     {c | curve_divisor_degree
           (subfield_generated (x0_function_field k N)
              (IMAGE (laurent_const k o red) v),x0_function_field k N) I c =
          &0})
    (curve_divisor_pushforward
      (x0_function_field k N,x0_function_field k (N * l)) I
      (curve_divisor_pullback
        (subfield_generated (x0_function_field k N)
           (IMAGE (laurent_const k o red) v),x0_function_field k N,
         x0_function_field k (N * l)) I (laurent_qexpand k l)
        (@d. d IN a)))`;;

(* ------------------------------------------------------------------------- *)
(* In a goal whose assumptions are the clauses of the setting (labelled as   *)
(* by X0NQ_JOIN_SETTING_TAC), "pl": prime l and "lq": ~(l = q): the covering *)
(* of the level N l for the field of the level (N q) l with its witnesses,   *)
(* the two morphisms of the tower, the identities over the base and on the   *)
(* residue curves; the theorem "covering /\ covering /\ the eight clauses of *)
(* a correspondence of coverings" (for the pull back along the substitution  *)
(* q -> q^l and the push forward along the inclusion) is passed on.          *)
(* ------------------------------------------------------------------------- *)

let (X0NQ_TOWER_CORRESPONDENCE_TAC:(thm->tactic)->tactic) = fun ttac ->
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "l"; Xv "v"; Xv "m";
    Xv "red"; Xv "abv"] X0NQ_COVERING_PARAMETERS_LEVEL_MUL THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN
   (CONJUNCTS_THEN2 (LABEL_TAC "ps'") (CONJUNCTS_THEN2 (LABEL_TAC "pt'")
    (CONJUNCTS_THEN2 (LABEL_TAC "cov'") (CONJUNCTS_THEN2 (LABEL_TAC "adm'")
     (K ALL_TAC)))))) THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "l"; Xv "v"; Xv "m";
    Xv "red"; Xv "abv"; Xv "sp"; Xv "sppic"; Xv "redbar"; Xv "iota";
    Xv "w1"; Xv "r1"; Xv "w2"; Xv "r2"; Xv "mm"; Xv "adom"; Xv "t1";
    Xv "t2"; Xv "qe"; Xv "wd"; Xv "xs"; Xv "sp'"; Xv "sppic'";
    Xv "redbar'"; Xv "iota'"; Xv "w1'"; Xv "r1'"; Xv "w2'"; Xv "r2'";
    Xv "mm'"; Xv "adom'"; Xv "t1'"; Xv "t2'"; Xv "qe'"; Xv "wd'";
    Xv "xs'"] X0NQ_TOWER_MORPHISMS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pe:num->num` (X_CHOOSE_THEN `pf:num->num`
   (CONJUNCTS_THEN2 (LABEL_TAC "mi") (LABEL_TAC "mb")))) THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red"]
   X0N_BASE_FACTS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MG_X8_SPECL_TAC [Xv "k"; Xv "q"; Xv "N"; Xv "l"] X0NQ_TOWER_RESIDUE_MAPS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fI") (CONJUNCTS_THEN2
   (LABEL_TAC "sI") (CONJUNCTS_THEN2 (LABEL_TAC "fq") (LABEL_TAC "sq")))) THEN
  MG_X8_SPECL_TAC [Xv "k0"; Xv "hq"; Xt `(N:num) * q`; Xv "l"]
    JZERO_HECKE_PRIME_IDENTITIES THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN
    USE_THEN "pq" (fun th -> MESON_TAC[th; PRIME_0]);
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "hin" o CONJUNCT2 o CONJUNCT2) THEN
  USE_THEN "cov" (fun cov -> USE_THEN "cov'" (fun cov' ->
   USE_THEN "mi" (fun mi -> USE_THEN "mb" (fun mb ->
    USE_THEN "fI" (fun fI -> USE_THEN "sI" (fun sI ->
     USE_THEN "fq" (fun fq -> USE_THEN "sq" (fun sq ->
      USE_THEN "hin" (fun hin ->
       let fe = el 8 (CONJUNCTS
                 (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS cov)) in
       let f1 = MATCH_MP CURVE_FUNDAMENTAL_IDENTITY_SEPARABLE
                  (CONJ fe (CONJ fq sq))
       and p1 = MATCH_MP CURVE_PUSHFORWARD_PRINCIPAL_SEPARABLE
                  (CONJ fe (CONJ fI sI)) in
       ttac (CONJ cov (CONJ cov' (CONJ mb (CONJ mi
              (CONJ (CONJUNCT1 hin) (CONJ (CONJUNCT2 hin)
                (CONJ f1 (CONJ f1 (CONJ p1 p1))))))))))))))))));;

(* ------------------------------------------------------------------------- *)
(* For a prime l other than q the operator hecke_gen l maps toric n into     *)
(* itself.                                                                   *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TORIC_HECKE_PRIME = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> !n l x. prime l /\ ~(l = q) /\
                    x IN x0nq_toric k k0 hq N q v red sp mm xs n
                    ==> hecke_module_bar k0 hq (N * q) (hecke_gen l) x IN
                        x0nq_toric k k0 hq N q v red sp mm xs n`,
  let e9 = REWRITE_RULE[curve_cover_correspondence]
             CURVE_COVER_CORRESPONDENCE_TORIC in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  X0NQ_HECKE_FACTS_TAC THEN
  USE_THEN "set" (LABEL_TAC "c7" o MATCH_MP X0NQ_FIN_HECKE) THEN
  USE_THEN "set" (LABEL_TAC "fg" o MATCH_MP X0NQ_FIN_GOOD) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pl")
   (CONJUNCTS_THEN2 (LABEL_TAC "lq") MP_TAC)) THEN
  SUBGOAL_THEN `hecke_gen l IN ring_carrier hecke_alg` (LABEL_TAC "gl") THENL
   [REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[x0nq_toric] THEN COND_CASES_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; IN_SING] THENL
   [ALL_TAC;
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "md" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_ID th)) THEN
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xf") (LABEL_TAC "xp")) THEN
  CONJ_TAC THENL
   [USE_THEN "c7" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "fg" (MP_TAC o SPEC_ALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xj")
   (CONJUNCTS_THEN2 (LABEL_TAC "gx") (K ALL_TAC))) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N * q`; `l:num`;
    `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   JZERO_HECKE_GEN_CLASS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "set" MP_TAC THEN
    X0NQ_JOIN_SETTING_TAC THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
    USE_THEN "pq" (fun th -> MESON_TAC[th; PRIME_0]);
    DISCH_THEN SUBST1_TAC] THEN
  (* the pair of maps is a correspondence: it keeps the trivial pair *)
  USE_THEN "set" MP_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  X0NQ_TOWER_CORRESPONDENCE_TAC (fun corr ->
    MP_TAC(REWRITE_RULE[GSYM x0nq_cover_good; GSYM x0nq_cover_pair]
            (MATCH_MP e9 corr))) THEN
  DISCH_THEN(MP_TAC o SPEC
   `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);;

(* ========================================================================= *)
(* THE OPERATORS AT THE PRIMES OTHER THAN q AND THE MAP abq.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The pair of classes of the residue curve of hecke_gen l x, for a good     *)
(* class x: the correspondence of l on the residue curve applied to the two  *)
(* classes of the pair of x (CURVE_COVER_CORRESPONDENCE_SP_PAIR).            *)
(* ------------------------------------------------------------------------- *)

let X0NQ_PAIR_HECKE_PRIME = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> !l x. prime l /\ ~(l = q) /\
                  x IN group_carrier(jzero k0 hq (N * q)) /\
                  x0nq_cover_good k k0 hq N q v red sp x
                  ==> x0nq_cover_pair k k0 hq N q v red sp mm xs
                        (hecke_module_bar k0 hq (N * q) (hecke_gen l) x) =
                      (x0nq_res_hecke k N v red l
                         (FST(x0nq_cover_pair k k0 hq N q v red sp mm xs x)),
                       x0nq_res_hecke k N v red l
                         (SND(x0nq_cover_pair k k0 hq N q v red sp mm xs x)))`,
  let e8 = REWRITE_RULE[curve_cover_correspondence]
             CURVE_COVER_CORRESPONDENCE_SP_PAIR in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  X0NQ_HECKE_FACTS_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pl") (CONJUNCTS_THEN2
   (LABEL_TAC "lq") (CONJUNCTS_THEN2 (LABEL_TAC "xj") (LABEL_TAC "gx")))) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N * q`; `l:num`;
    `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   JZERO_HECKE_GEN_CLASS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "set" MP_TAC THEN
    X0NQ_JOIN_SETTING_TAC THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
    USE_THEN "pq" (fun th -> MESON_TAC[th; PRIME_0]);
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "set" MP_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  X0NQ_TOWER_CORRESPONDENCE_TAC (fun corr ->
    MP_TAC(REWRITE_RULE
     [GSYM x0nq_cover_good; GSYM x0nq_cover_pair; GSYM x0nq_res_hecke]
     (MATCH_MP e8 corr))) THEN
  DISCH_THEN(MP_TAC o SPEC
   `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The specialization of the covering of X_0(N) by one chart commutes with   *)
(* the operator of a prime l other than q: the classes of J_0(N) go to the   *)
(* correspondence of l on the residue curve (CURVE_CHART_CORRESPONDENCE_SP   *)
(* for the coverings by one chart of the levels N and N l, whose named       *)
(* charts the two degeneracy maps respect).                                  *)
(* ------------------------------------------------------------------------- *)

let X0NQ_CHART_SP_HECKE_PRIME = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> !l y. prime l /\ ~(l = q) /\
                  y IN group_carrier(jzero k0 hq N)
                  ==> x0nq_chart_sp k0 hq N sp
                        (hecke_module_bar k0 hq N (hecke_gen l) y) =
                      x0nq_res_hecke k N v red l
                        (x0nq_chart_sp k0 hq N sp y)`,
  REPEAT GEN_TAC THEN X0NQ_JOIN_SETTING_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pl") (CONJUNCTS_THEN2
   (LABEL_TAC "lq") (LABEL_TAC "yj"))) THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red"]
   X0N_BASE_FACTS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `~(l = 0)` (LABEL_TAC "l0") THENL
   [USE_THEN "pl" (fun th -> MESON_TAC[th; PRIME_0]); ALL_TAC] THEN
  (* the operator of the level N as the class map of the correspondence *)
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `l:num`;
    `y:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   JZERO_HECKE_GEN_CLASS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CB1_J0_COMM THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  (* the covering by one chart of the level N l and the chart morphisms *)
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xt `(N:num) * l`; Xv "q"; Xv "v"; Xv "m";
    Xv "red"; Xv "abv"] X0N_COVERING_ONE THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN
    USE_THEN "pl" (fun pl -> USE_THEN "pq" (fun pq -> USE_THEN "nd" (fun nd ->
      USE_THEN "lq" (fun lq -> MESON_TAC
       [pl; pq; nd; lq; PRIME_DIVPROD; DIVIDES_PRIME_PRIME]))));
    ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "one'"))) THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "l"; Xv "v"; Xv "m";
    Xv "red"; Xv "abv"; Xv "sp"; Xv "sp'"] X0N_TOWER_ONE THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cmI") (LABEL_TAC "cmq")) THEN
  (* the identities over the base and on the residue curves *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `l:num`]
    JZERO_HECKE_PRIME_IDENTITIES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bq") (CONJUNCTS_THEN2
   (LABEL_TAC "bI") (CONJUNCTS_THEN2 (LABEL_TAC "bf") (LABEL_TAC "bp")))) THEN
  MG_X8_SPECL_TAC [Xv "k"; Xv "q"; Xv "N"; Xv "l"] X0NQ_TOWER_RESIDUE_MAPS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fI") (CONJUNCTS_THEN2
   (LABEL_TAC "sI") (CONJUNCTS_THEN2 (LABEL_TAC "fq") (LABEL_TAC "sq")))) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k0
        ==> laurent_qexpand k0 l (laurent_const k0 c) =
            laurent_const (k0:B ring) c`
  (LABEL_TAC "cq") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_QEXPAND_CONST THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k0
        ==> I (laurent_const k0 c) = laurent_const (k0:B ring) c`
  (LABEL_TAC "cI") THENL [REWRITE_TAC[I_THM]; ALL_TAC] THEN
  (* the specialization commutes with the correspondence *)
  USE_THEN "cov" (fun cov -> USE_THEN "one" (fun one ->
   USE_THEN "one'" (fun one' -> USE_THEN "cmI" (fun cmI ->
    USE_THEN "cmq" (fun cmq -> USE_THEN "bq" (fun bq ->
     USE_THEN "bI" (fun bI -> USE_THEN "bf" (fun bf ->
      USE_THEN "bp" (fun bp -> USE_THEN "fI" (fun fI ->
       USE_THEN "sI" (fun sI -> USE_THEN "fq" (fun fq ->
        USE_THEN "sq" (fun sq -> USE_THEN "cq" (fun cq ->
         USE_THEN "cI" (fun cI ->
          let fe = el 8 (CONJUNCTS
                    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS cov)) in
          let f1 = MATCH_MP CURVE_FUNDAMENTAL_IDENTITY_SEPARABLE
                     (CONJ fe (CONJ fq sq))
          and p1 = MATCH_MP CURVE_PUSHFORWARD_PRINCIPAL_SEPARABLE
                     (CONJ fe (CONJ fI sI)) in
          MP_TAC(REWRITE_RULE
           [GSYM x0nq_chart_sp; GSYM x0nq_res_hecke; GSYM jzero]
           (MATCH_MP CURVE_CHART_CORRESPONDENCE_SP
             (CONJ one (CONJ one' (CONJ bq (CONJ bI (CONJ cq (CONJ cI
               (CONJ fq (CONJ fI (CONJ cmq (CONJ cmI (CONJ bf (CONJ bp
                 (CONJ f1 p1)))))))))))))))))))))))))))))) THEN
  DISCH_THEN(MP_TAC o SPEC
   `y:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* For n prime to q, a prime l not dividing N q and x in fin n: abq n of     *)
(* hecke_gen l x is the pair of the images under hecke_gen l (of the level   *)
(* N) of the two classes of abq n x. Both sides are killed by n and have the *)
(* same specialization, the correspondence of l on the residue curve applied *)
(* to the pair of x.                                                         *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ABQ_HECKE_PRIME = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> !n l x. coprime(n,q) /\ prime l /\ ~(l divides N * q) /\
                    x IN x0nq_fin k k0 hq N q v red sp n
                    ==> x0nq_abq k k0 hq N q v red sp mm xs n
                          (hecke_module_bar k0 hq (N * q) (hecke_gen l) x) =
                        (hecke_module_bar k0 hq N (hecke_gen l)
                          (FST(x0nq_abq k k0 hq N q v red sp mm xs n x)),
                         hecke_module_bar k0 hq N (hecke_gen l)
                          (SND(x0nq_abq k k0 hq N q v red sp mm xs n x)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  X0NQ_HECKE_FACTS_TAC THEN
  USE_THEN "set" (LABEL_TAC "fg" o MATCH_MP X0NQ_FIN_GOOD) THEN
  USE_THEN "set" (LABEL_TAC "lf" o MATCH_MP X0NQ_LIFT_FACTS) THEN
  USE_THEN "set" (LABEL_TAC "lb" o
    MATCH_MP X0NQ_LIFT_COMPONENT_HOMOMORPHISM) THEN
  USE_THEN "set" (MP_TAC o MATCH_MP X0NQ_PAIR_COMPONENTS) THEN
  INTRO_TAC "p1 p2" THEN
  USE_THEN "set" (LABEL_TAC "ph" o MATCH_MP X0NQ_PAIR_HECKE_PRIME) THEN
  USE_THEN "set" (LABEL_TAC "sh" o MATCH_MP X0NQ_CHART_SP_HECKE_PRIME) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cn") (CONJUNCTS_THEN2
   (LABEL_TAC "pl") (CONJUNCTS_THEN2 (LABEL_TAC "ld") (LABEL_TAC "xf")))) THEN
  SUBGOAL_THEN `~(l:num = q)` (LABEL_TAC "lq") THENL
   [USE_THEN "ld" (fun th -> MESON_TAC[th; DIVIDES_LMUL; DIVIDES_REFL]);
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_gen l IN ring_carrier hecke_alg` (LABEL_TAC "gl") THENL
   [REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULE_HECKE_MODULE_BAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "mn")] THEN
  USE_THEN "fg" (MP_TAC o SPEC_ALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xj")
   (CONJUNCTS_THEN2 (LABEL_TAC "gx") (K ALL_TAC))) THEN
  (* the two classes of the pair of x are killed by n *)
  USE_THEN "lb" (MP_TAC o ISPECL
   [`n:num`;
    `\x. FST(x0nq_cover_pair (k:A ring) (k0:B ring) hq N q v red sp
               mm xs x)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "c1" o REWRITE_RULE[] o CONJUNCT1) THEN
  USE_THEN "lb" (MP_TAC o ISPECL
   [`n:num`;
    `\x. SND(x0nq_cover_pair (k:A ring) (k0:B ring) hq N q v red sp
               mm xs x)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "c2" o REWRITE_RULE[] o CONJUNCT1) THEN
  USE_THEN "lf" (MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "l1" (CONJUNCT1 th) THEN
                       LABEL_TAC "l2" (CONJUNCT1(CONJUNCT2 th))) THEN
  MAP_EVERY (fun l -> REMOVE_THEN l (K ALL_TAC)) ["lf"; "lb"; "fg"] THEN
  (* the lift of the correspondence of a class is the operator of its lift *)
  SUBGOAL_THEN
   `!a. a IN group_carrier(x0nq_res_pic0 (k:A ring) N (v:B->bool) red) /\
        group_pow (x0nq_res_pic0 k N v red) a n =
        group_id (x0nq_res_pic0 k N v red)
        ==> x0nq_lift (k0:B ring) hq N sp n (x0nq_res_hecke k N v red l a) =
            hecke_module_bar k0 hq N (hecke_gen l)
              (x0nq_lift k0 hq N sp n a)`
  (LABEL_TAC "tl") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "l1" (MG_X8_SPECL_TAC [Xv "a"]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "sh" (MG_X8_SPECL_TAC
     [Xv "l";
      Xf("x0nq_lift",
         [Xv "k0"; Xv "hq"; Xv "N"; Xv "sp"; Xv "n"; Xv "a"])]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "sh" (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN USE_THEN "l2" MATCH_MP_TAC THEN
    USE_THEN "mn" (fun th -> ASM_SIMP_TAC
     [MATCH_MP MODULE_SMUL th; GSYM(MATCH_MP MODULE_SMUL_POW th);
      MATCH_MP MODULE_SMUL_ID th]);
    ALL_TAC] THEN
  (* the pair of the image of x *)
  USE_THEN "ph" (MP_TAC o SPEC_ALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "pu")] THEN
  REWRITE_TAC[x0nq_abq] THEN USE_THEN "pu" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FST; SND; PAIR_EQ] THEN CONJ_TAC THEN
  USE_THEN "tl" MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

the_interface := mg_x0inst_hecke_saved_interface;;
type_invention_error := mg_x0inst_hecke_saved_tie;;
