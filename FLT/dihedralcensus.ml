(* ========================================================================= *)
(* Orbit census of a dihedral action of order six.                           *)
(* Two maps a, b of a finite set s into itself with                          *)
(* a^2 = 1, b^3 = 1 and a b = b^2 a generate an action of the dihedral       *)
(* group of order six; if c separates the orbits, every orbit has 1, 2,      *)
(* 3 or 6 elements, the orbits of size 1 or 3 are as many as the fixed       *)
(* points of a, and the orbits of size 1 plus twice those of size 2 are      *)
(* as many as the fixed points of b. The proof counts fixed points           *)
(* fibre by fibre (NSUM_IMAGE_GEN) after a case analysis of one orbit        *)
(* {x, a x, b x, b(b x), a(b x), a(b(b x))}. Core HOL Light only; no new     *)
(* definitions, overloads or infixes.                                        *)
(* ========================================================================= *)

let dihedralcensus_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Forms: a FINITE set s:A->bool with a, b mapping s into s and the          *)
(* relations on s; c : A->B separating the orbits; S = IMAGE c s; the size   *)
(* of a fibre is CARD {y | y IN s /\ c y = p}. The fibre count and the       *)
(* one-orbit census are local lets.                                          *)
(* ------------------------------------------------------------------------- *)

let ORBIT_CENSUS_OF_DIHEDRAL_THREE_RELATIONS =
  let CARD_RESTRICT_EQ_NSUM_FIBRES = prove
   (`!(f:A->B) (P:A->bool) s.
          FINITE s
          ==> CARD {x | x IN s /\ P x} =
              nsum (IMAGE f s) (\y. CARD {x | x IN s /\ f x = y /\ P x})`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[CARD_EQ_NSUM; FINITE_RESTRICT; NSUM_RESTRICT_SET] THEN
    MP_TAC(ISPECL [`f:A->B`; `\x:A. if P x then 1 else 0`; `s:A->bool`]
      NSUM_IMAGE_GEN) THEN
    ASM_REWRITE_TAC[NSUM_RESTRICT_SET] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    ASM_CASES_TAC `(f:A->B) x = y` THEN ASM_REWRITE_TAC[]) in
  let DIH3_RESTRICT_INSERT_T = prove
   (`!P (t:A) u. P t ==> {y | y IN t INSERT u /\ P y} =
                         t INSERT {y | y IN u /\ P y}`,
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN MESON_TAC[]) in
  let DIH3_RESTRICT_INSERT_F = prove
   (`!P (t:A) u. ~P t ==> {y | y IN t INSERT u /\ P y} = {y | y IN u /\ P y}`,
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN MESON_TAC[]) in
  let DIH3_RESTRICT_EMPTY = prove
   (`!P. {y:A | y IN {} /\ P y} = {}`,
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY]) in
  let DIH3_RESTRICT_SING_T = prove
   (`!P (t:A). P t ==> {y | y = t /\ P y} = {t}`,
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN MESON_TAC[]) in
  let DIH3_RESTRICT_SING_F = prove
   (`!P (t:A). ~P t ==> {y | y = t /\ P y} = {}`,
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN MESON_TAC[]) in
  let DIH3_CARD_INSERT_IN = prove
   (`!(x:A) s. FINITE s /\ x IN s ==> CARD(x INSERT s) = CARD s`,
    SIMP_TAC[CARD_CLAUSES]) in
  let DIH3_CARD_INSERT_OUT = prove
   (`!(x:A) s. FINITE s /\ ~(x IN s) ==> CARD(x INSERT s) = SUC(CARD s)`,
    SIMP_TAC[CARD_CLAUSES]) in
  let DIH3_DIST_TAC f = DISCH_THEN(MP_TAC o AP_TERM f) THEN ASM_SIMP_TAC[] in
  let DIH3_GSYM_TAC = FIRST_ASSUM(ASSUME_TAC o GSYM) in
  let DIH3_FIN_TAC =
    ASM_SIMP_TAC[DIH3_RESTRICT_INSERT_T; DIH3_RESTRICT_INSERT_F;
                 DIH3_RESTRICT_EMPTY; DIH3_RESTRICT_SING_T;
                     DIH3_RESTRICT_SING_F;
                 DIH3_CARD_INSERT_IN; DIH3_CARD_INSERT_OUT;
                 CONJUNCT1 CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY; ARITH] in
  let DIH3_CENSUS = prove
   (`!(s:A->bool) (a:A->A) (b:A->A) (x:A) t.
       (!y. y IN s ==> a y IN s) /\ (!y. y IN s ==> b y IN s) /\
       (!y. y IN s ==> a(a y) = y) /\ (!y. y IN s ==> b(b(b y)) = y) /\
       (!y. y IN s ==> b(a y) = a(b(b y))) /\
       x IN s /\ t = {x, a x, b x, b(b x), a(b x), a(b(b x))}
       ==> CARD t = 1 /\ CARD {y | y IN t /\ a y = y} = 1 /\
           CARD {y | y IN t /\ b y = y} = 1 \/
           CARD t = 2 /\ CARD {y | y IN t /\ a y = y} = 0 /\
           CARD {y | y IN t /\ b y = y} = 2 \/
           CARD t = 3 /\ CARD {y | y IN t /\ a y = y} = 1 /\
           CARD {y | y IN t /\ b y = y} = 0 \/
           CARD t = 6 /\ CARD {y | y IN t /\ a y = y} = 0 /\
           CARD {y | y IN t /\ b y = y} = 0`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
    SUBGOAL_THEN `(a:A->A) x IN s /\ (b:A->A) x IN s /\ b(b x) IN s /\
                  a(b x) IN s /\ a(b(b x)) IN s` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(b:A->A) x = x` THENL
     [ASM_CASES_TAC `(a:A->A) x = x` THENL
       [DIH3_FIN_TAC; DIH3_GSYM_TAC THEN DIH3_FIN_TAC];
      ALL_TAC] THEN
    DIH3_GSYM_TAC THEN
    SUBGOAL_THEN `~((b:A->A)(b x) = x)` ASSUME_TAC THENL
     [DIH3_DIST_TAC `b:A->A`; DIH3_GSYM_TAC] THEN
    SUBGOAL_THEN `~((b:A->A)(b x) = b x)` ASSUME_TAC THENL
     [DIH3_DIST_TAC `b:A->A`; DIH3_GSYM_TAC] THEN
    ASM_CASES_TAC `(a:A->A) x = x` THENL
     [SUBGOAL_THEN `(a:A->A)(b(b x)) = b x` ASSUME_TAC THENL
       [MP_TAC(AP_TERM `b:A->A` (ASSUME `(a:A->A) x = x`)) THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(a:A->A)(b x) = b(b x)` ASSUME_TAC THENL
       [MP_TAC(AP_TERM `a:A->A` (SYM(ASSUME `(a:A->A)(b(b x)) = b x`))) THEN
        ASM_SIMP_TAC[];
        DIH3_FIN_TAC];
      ALL_TAC] THEN
    ASM_CASES_TAC `(a:A->A) x = b x` THENL
     [SUBGOAL_THEN `(a:A->A)(b x) = x` ASSUME_TAC THENL
       [MP_TAC(AP_TERM `a:A->A` (SYM(ASSUME `(a:A->A) x = b x`))) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(a:A->A)(b(b x)) = b(b x)` ASSUME_TAC THENL
       [MP_TAC(AP_TERM `b:A->A` (ASSUME `(a:A->A) x = b x`)) THEN
        ASM_SIMP_TAC[];
        DIH3_FIN_TAC];
      ALL_TAC] THEN
    ASM_CASES_TAC `(a:A->A) x = b(b x)` THENL
     [SUBGOAL_THEN `(a:A->A)(b(b x)) = x` ASSUME_TAC THENL
       [MP_TAC(AP_TERM `a:A->A` (SYM(ASSUME `(a:A->A) x = b(b x)`))) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(a:A->A)(b x) = b(x:A)` ASSUME_TAC THENL
       [MP_TAC(AP_TERM `b:A->A` (ASSUME `(a:A->A)(b(b x)) = x`)) THEN
        ASM_SIMP_TAC[];
        DIH3_FIN_TAC];
      ALL_TAC] THEN
    MAP_EVERY (fun t -> ASSUME_TAC(GSYM(ASSUME t)))
     [`~((a:A->A) x = x)`; `~((a:A->A) x = b x)`; `~((a:A->A) x = b(b x))`] THEN
    SUBGOAL_THEN `~((a:A->A)(b x) = x)` ASSUME_TAC THENL
     [DIH3_DIST_TAC `a:A->A`; DIH3_GSYM_TAC] THEN
    SUBGOAL_THEN `~((a:A->A)(b(b x)) = x)` ASSUME_TAC THENL
     [DIH3_DIST_TAC `a:A->A`; DIH3_GSYM_TAC] THEN
    MAP_EVERY (fun (u,v,f) ->
       SUBGOAL_THEN (mk_neg(mk_eq(u,v))) ASSUME_TAC THENL
        [DIH3_DIST_TAC f; DIH3_GSYM_TAC])
     [`(a:A->A) x`,`(a:A->A)(b(x:A))`,`\y:A. (a:A->A)(b y)`;
      `(a:A->A) x`,`(a:A->A)(b(b x))`,`\y:A. (a:A->A)(b(b y))`;
      `(b:A->A) x`,`(a:A->A)(b(x:A))`,`\y:A. (a:A->A)(b y)`;
      `(b:A->A) x`,`(a:A->A)(b(b x))`,`\y:A. (a:A->A)(b(b y))`;
      `(b:A->A)(b x)`,`(a:A->A)(b(x:A))`,`\y:A. (a:A->A)(b y)`;
      `(b:A->A)(b x)`,`(a:A->A)(b(b x))`,`\y:A. (a:A->A)(b(b y))`;
      `(a:A->A)(b(x:A))`,`(a:A->A)(b(b x))`,`\y:A. (a:A->A)(b(b y))`] THEN
    DIH3_FIN_TAC) in
  prove
   (`!(s:A->bool) (a:A->A) (b:A->A) (c:A->B) (S:B->bool).
          FINITE s /\
          (!x. x IN s ==> a x IN s) /\ (!x. x IN s ==> b x IN s) /\
          (!x. x IN s ==> a(a x) = x) /\
          (!x. x IN s ==> b(b(b x)) = x) /\
          (!x. x IN s ==> a(b x) = b(b(a x))) /\
          (!x y. x IN s /\ y IN s
                 ==> (c x = c y <=>
                      y = x \/ y = a x \/ y = b x \/ y = b(b x) \/
                      y = a(b x) \/ y = a(b(b x)))) /\
          IMAGE c s = S
          ==> (!x. x IN s
                   ==> CARD {y | y IN s /\ c y = c x} = 1 \/
                       CARD {y | y IN s /\ c y = c x} = 2 \/
                       CARD {y | y IN s /\ c y = c x} = 3 \/
                       CARD {y | y IN s /\ c y = c x} = 6) /\
              CARD {p | p IN S /\
                        (CARD {y | y IN s /\ c y = p} = 1 \/
                         CARD {y | y IN s /\ c y = p} = 3)} =
              CARD {x | x IN s /\ a x = x} /\
              CARD {p | p IN S /\ CARD {y | y IN s /\ c y = p} = 1} +
              2 * CARD {p | p IN S /\ CARD {y | y IN s /\ c y = p} = 2} =
              CARD {x | x IN s /\ b x = x}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `!y. y IN s ==> (b:A->A)(a y) = a(b(b y))` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_THEN `!x. x IN s ==> (a:A->A)(b x) = b(b(a x))` (K ALL_TAC) THEN
    SUBGOAL_THEN
     `!x. x IN s
          ==> {y | y IN s /\ (c:A->B) y = c x} =
              {x, a x, b x, b(b x), a(b x), a(b(b x))}`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM]
         THEN
      X_GEN_TAC `y:A` THEN ASM_CASES_TAC `(y:A) IN s` THEN ASM_REWRITE_TAC[]
          THENL
       [GEN_REWRITE_TAC LAND_CONV [EQ_SYM_EQ] THEN
        ASM_SIMP_TAC[IN_INSERT; NOT_IN_EMPTY];
        REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
        UNDISCH_TAC `~((y:A) IN s)` THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN s
          ==> CARD {y | y IN s /\ (c:A->B) y = c x} = 1 /\
              CARD {y | y IN s /\ c y = c x /\ (a:A->A) y = y} = 1 /\
              CARD {y | y IN s /\ c y = c x /\ (b:A->A) y = y} = 1 \/
              CARD {y | y IN s /\ c y = c x} = 2 /\
              CARD {y | y IN s /\ c y = c x /\ a y = y} = 0 /\
              CARD {y | y IN s /\ c y = c x /\ b y = y} = 2 \/
              CARD {y | y IN s /\ c y = c x} = 3 /\
              CARD {y | y IN s /\ c y = c x /\ a y = y} = 1 /\
              CARD {y | y IN s /\ c y = c x /\ b y = y} = 0 \/
              CARD {y | y IN s /\ c y = c x} = 6 /\
              CARD {y | y IN s /\ c y = c x /\ a y = y} = 0 /\
              CARD {y | y IN s /\ c y = c x /\ b y = y} = 0`
    (LABEL_TAC "cen") THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`s:A->bool`; `a:A->A`; `b:A->A`; `x:A`;
                     `{y | y IN s /\ (c:A->B) y = c x}`] DIH3_CENSUS) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!Q. CARD {p | p IN IMAGE (c:A->B) s /\ Q p} =
          nsum (IMAGE c s) (\p. if Q p then 1 else 0)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      ASM_SIMP_TAC[CARD_EQ_NSUM; FINITE_RESTRICT; FINITE_IMAGE;
                   NSUM_RESTRICT_SET];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      USE_THEN "cen" (fun th -> MP_TAC(MP (SPEC `x:A` th) (ASSUME `(x:A) IN
          s`))) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:A->B`; `\x:A. (a:A->A) x = x`; `s:A->bool`]
        CARD_RESTRICT_EQ_NSUM_FIBRES);
      ASM_SIMP_TAC[GSYM NSUM_LMUL; GSYM NSUM_ADD; FINITE_IMAGE] THEN
      MP_TAC(ISPECL [`c:A->B`; `\x:A. (b:A->A) x = x`; `s:A->bool`]
        CARD_RESTRICT_EQ_NSUM_FIBRES)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `p:B` THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    USE_THEN "cen" (fun th -> MP_TAC(MP (SPEC `z:A` th) (ASSUME `(z:A) IN s`)))
        THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

the_interface := dihedralcensus_saved_interface;;
