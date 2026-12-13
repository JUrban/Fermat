(* ========================================================================= *)
(* THE CLASSES OF J_0(N q) FIXED BY THE INERTIA GROUP AT q: A POWER IS GOOD. *)
(*                                                                           *)
(* In the setting x0nq_join_setting (FLT/mg_x0inst_setting.ml) there is      *)
(* a number c, not 0, such that for every n and every class x of J_0(N q)    *)
(* killed by n and fixed by the inertia group at (v,m) the class x^c is good *)
(* (it has an admissible divisor) and killed by n:                           *)
(*  - X0NQ_FIXED_TORSION_POW_GOOD: CURVE_COVER_FIXED_TORSION_POW_GOOD at the *)
(*    pairs (coefficient map of sg, sg), sg in the inertia group: they are   *)
(*    inertial maps of the covering (X0NQ_INERTIA_AUTOMORPHISM), a nonzero   *)
(*    element of v fixed by them is a unit times a power of q                *)
(*    (X0NQ_INERTIA_BASE), they fix the first parameter of every annulus     *)
(*    (a clause of the setting), and a class fixed by them has a divisor     *)
(*    fixed by them (X0NQ_INERTIA_DESCENT).                                  *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0inst_fixed_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0inst_setting.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_descent.ml";;
type_invention_error := true;;

let mg_x0inst_fixed_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* There is c, not 0, such that x^c is good and killed by n for every class  *)
(* x of J_0(N q) killed by n and fixed by the inertia group at (v,m).        *)
(* ------------------------------------------------------------------------- *)

let X0NQ_FIXED_TORSION_POW_GOOD = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> ?c. ~(c = 0) /\
                !n x. x IN group_carrier(jzero k0 hq (N * q)) /\
                      group_pow (jzero k0 hq (N * q)) x n =
                      group_id(jzero k0 hq (N * q)) /\
                      (!sg. sg IN group_carrier
                                   (inertia_group (rational_field,k0) hq
                                      (subring_generated k0 v) m)
                            ==> IMAGE (frag_extend (frag_of o
                                  IMAGE (laurent_coeffmap (k0,k0) sg))) x = x)
                      ==> x0nq_cover_good k k0 hq N q v red sp
                            (group_pow (jzero k0 hq (N * q)) x c) /\
                          group_pow (jzero k0 hq (N * q))
                            (group_pow (jzero k0 hq (N * q)) x c) n =
                          group_id(jzero k0 hq (N * q))`,
  let pg = GEN_ALL(MATCH_MP
    (TAUT `(a /\ b /\ c ==> d) ==> a ==> b /\ c ==> d`)
    (SPEC_ALL CURVE_COVER_FIXED_TORSION_POW_GOOD))
  and op = GEN_ALL(MATCH_MP
    (TAUT `(a /\ b ==> d) ==> a ==> b ==> d`)
    (SPEC_ALL CURVE_COVER_ORBITS_OF_PARAMETERS))
  and igt =
   `{(laurent_coeffmap (k0:B ring,k0) sg,sg) | sg |
     sg IN group_carrier(inertia_group (rational_field,k0) (hq:real->B)
                           (subring_generated k0 v) m)}` in
  REPEAT GEN_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  REWRITE_TAC[x0nq_cover_good; jzero] THEN
  USE_THEN "cov" (fun cov -> MP_TAC(ISPEC igt (MATCH_MP pg cov))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [(* a class fixed by the pairs has a divisor fixed by them *)
      GEN_TAC THEN STRIP_TAC THEN
      MG_X8_SPECL_TAC
       [Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "x"]
       X0NQ_INERTIA_DESCENT THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      (* the logarithmic sums of the divisors fixed by the pairs *)
      USE_THEN "cov" (fun cov -> MP_TAC(ISPEC igt (MATCH_MP op cov))) THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[X0NQ_INERTIA_PAIRS_FORALL] THEN GEN_TAC THEN
        DISCH_TAC THEN
        USE_THEN "cov" (fun cov -> MG_X8_SPECL_TAC
         [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m";
          Xv "red"; Xv "abv"; Xv "sp"; Xv "sppic"; Xv "k"; Xv "red";
          Xv "redbar"; Xv "iota"; Xv "w1"; Xv "r1"; Xv "w2"; Xv "r2";
          Xv "mm"; Xv "adom"; Xv "xs"; Xt(rand(rand(concl cov))); Xv "sg"]
         X0NQ_INERTIA_AUTOMORPHISM) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
        MG_X8_SPECL_TAC
         [Xv "k"; Xv "k0"; Xv "hq"; Xv "q"; Xv "v"; Xv "m"; Xv "red"]
         X0NQ_INERTIA_BASE THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)];
        REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN REPEAT STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "inf" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[X0NQ_INERTIA_PAIRS_FORALL] THEN DISCH_THEN ACCEPT_TAC);;

the_interface := mg_x0inst_fixed_saved_interface;;
type_invention_error := mg_x0inst_fixed_saved_tie;;
