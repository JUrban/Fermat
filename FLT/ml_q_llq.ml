(* ========================================================================= *)
(* Modularity lifting, at a prime q other than p: THE STEP OF THE DESCENT OF *)
(* THE LEVEL AT A PRIME THAT DIVIDES A SQUAREFREE LEVEL ONCE, for a          *)
(* semistable elliptic curve.                                                *)
(*                                                                           *)
(* Setting: k an algebraically closed field of characteristic 0 that is      *)
(* Galois over its prime subfield (qbar_setting k), h a homomorphism of the  *)
(* rational field into k; (a1,a2,a3,a4,a6) an integral model with nonzero    *)
(* discriminant that is semistable, p an odd prime such that the p-torsion   *)
(* of the curve is irreducible (the standing hypotheses). RM(M) = "the       *)
(* curve is residually modular of level M at p"                              *)
(* (ec_residually_modular_of_level, FLT/mfnotions.ml); a prime r is a        *)
(* SCALAR PLACE if r is 1 modulo p and some Frobenius element at r acts on   *)
(* the p-torsion as an integer power.                                        *)
(*                                                                           *)
(* The main theorems, for a squarefree M and a prime q other than p that     *)
(* divides M and at which the p-torsion is unramified:                       *)
(*   ML_IA_CURVE    if every prime r other than p that divides M and at      *)
(*                  which the p-torsion is unramified is a scalar place,     *)
(*                  then RM(M) implies RM(M DIV q);                          *)
(*   ML_LL_Q        RM(M) implies RM(M DIV q). Its conclusion, for all M     *)
(*                  and q, is the sixth antecedent of                        *)
(*                  EC_EXISTS_MINIMAL_LEVEL_OF_STEPS                         *)
(*                  (FLT/ecminlevel.ml): the step of the descent of          *)
(*                  the level at a prime that divides the level once;        *)
(*   ML_LL_Q_CARD   the same with the hypothesis that q is 1 modulo p.       *)
(*                                                                           *)
(* How the proofs go.                                                        *)
(*  1. ML_IA_CURVE by the split at p (MLC0_P_SPLIT) from its two cases       *)
(*     ML_IA_CURVE_FLAT (p does not divide M) and ML_IA_CURVE_STRICT (p      *)
(*     divides M and RM(M DIV p) fails): if p divides M and RM(M DIV p)      *)
(*     holds, the first case applies to M DIV p, and RM passes from          *)
(*     (M DIV p) DIV q to its multiple M DIV q                               *)
(*     (EC_RESIDUALLY_MODULAR_OF_LEVEL_DIVIDES, FLT/ecmodlevel.ml).          *)
(*  2. ML_LL_Q by the descent that strips the places that are not scalar     *)
(*     (MLC0_STRIP_DESCENT), by induction on the level: if every unramified  *)
(*     prime of M other than p is a scalar place, ML_IA_CURVE removes q;     *)
(*     otherwise Mazur's principle removes an unramified prime r that is     *)
(*     not a scalar place, q is removed from M DIV r, and RM passes from     *)
(*     (M DIV r) DIV q to M DIV q.                                           *)
(*  3. ML_LL_Q_CARD is an instance of ML_LL_Q.                               *)
(* The arithmetic of M DIV r is MLC0_DIV_LEMMA.                              *)
(*                                                                           *)
(* Mazur's principle is the theorem MG_G8 of FLT/mg_g8_close.ml. The         *)
(* three theorems are made by mlcj_curve_prove, which gives a statement the  *)
(* antecedents of the theorems that its proof cites: those in front of their *)
(* binders, and those between the binders k h p a1 a2 a3 a4 a6 and the       *)
(* standing hypotheses. ML_IA_CURVE_FLAT and ML_IA_CURVE_STRICT              *)
(* (FLT/ml_q_iacurve.ml) have none, so the three theorems hold under         *)
(* the standing hypotheses alone.                                            *)
(*                                                                           *)
(* No new constant; the file assumes nothing. It pins the numeral priorities *)
(* after its needs lines and restores the interface and the type invention   *)
(* flag at its end.                                                          *)
(*                                                                           *)
(* THE NEEDS LINES, with a name that needs each:                             *)
(*   mg_g8_close.ml    MG_G8                                                 *)
(*   ml_q_iacurve.ml   ML_IA_CURVE_FLAT, ML_IA_CURVE_STRICT                  *)
(*   ml_inputs.ml      (no name of it is cited)                              *)
(*   ecmodlevel.ml     EC_RESIDUALLY_MODULAR_OF_LEVEL_DIVIDES                *)
(* The constants of the statements are defined in the closure of the second  *)
(* line. THE ORDER. FLT/mg_g8_close.ml comes first, with its closure in      *)
(* the order of its own load; the second line brings the rest of the closure *)
(* but FLT/ecmodlevel.ml; the third line adds no file; the fourth            *)
(* brings FLT/ecmodlevel.ml alone, which is read under the                   *)
(* numeral priorities of its own fresh load (complex, real, num, int), set   *)
(* by the four calls before the line. type_invention_error is switched off   *)
(* before every needs line.                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

let ml_q_llq_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g8_close.ml";;
type_invention_error := false;;
needs "FLT/ml_q_iacurve.ml";;
type_invention_error := false;;
needs "FLT/ml_inputs.ml";;
(* priorities for the next line: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/ecmodlevel.ml";;
type_invention_error := ml_q_llq_saved_tie;;

let ml_q_llq_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Arithmetic of M DIV r for a squarefree M and two primes r, q that divide  *)
(* it (general).                                                             *)
(* ------------------------------------------------------------------------- *)

let MLC0_DIV_LEMMA = prove
 (`!M r q. squarefree M /\ prime r /\ prime q /\ ~(q = r) /\
           r divides M /\ q divides M
           ==> squarefree (M DIV r) /\ q divides (M DIV r) /\
               ~(r divides (M DIV r)) /\ M DIV r < M /\ ~(M DIV q = 0) /\
               ((M DIV r) DIV q) divides (M DIV q) /\
               (!l. l divides (M DIV r) ==> l divides M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(r:num) divides M` THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~((r:num) = 0) /\ ~((q:num) = 0) /\ 2 <= r`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; PRIME_GE_2]; ALL_TAC] THEN
  ASM_SIMP_TAC[DIV_MULT] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [SQUAREFREE_MUL]) THEN
  SUBGOAL_THEN `(q:num) divides d` MP_TAC THENL
   [ASM_MESON_TAC[PRIME_DIVPROD; DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~((e:num) = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `squarefree((q:num) * 0)` THEN
    REWRITE_TAC[MULT_CLAUSES; SQUAREFREE_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:num) * q * e = q * r * e` SUBST1_TAC THENL
   [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
  ASM_SIMP_TAC[DIV_MULT] THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL];
    ASM_MESON_TAC[PRIME_COPRIME_EQ];
    REWRITE_TAC[LT_MULT_LCANCEL] THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `(x:num) = 1 * x`] THEN
    REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    MESON_TAC[DIVIDES_LMUL; DIVIDES_REFL];
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(q:num) * r * e = r * (q * e)` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_AC]; ASM_MESON_TAC[DIVIDES_LMUL]]]);;

(* ------------------------------------------------------------------------- *)
(* Two descents on the squarefree level, for predicates Rm ("residually      *)
(* modular of level"), Un ("unramified at") and Sc ("a scalar place") on     *)
(* the natural numbers and a prime p.                                        *)
(*                                                                           *)
(* MLC0_STRIP_DESCENT: if a prime of the level can be removed when every     *)
(* unramified prime of the level other than p is a scalar place, and an      *)
(* unramified prime r other than p of a level can be removed or is a scalar  *)
(* place, and Rm passes to nonzero multiples, then every unramified prime q  *)
(* other than p can be removed: by induction on the level; a prime r that    *)
(* is not a scalar place is removed first, q is removed from M DIV r, and    *)
(* (M DIV r) DIV q divides M DIV q.                                          *)
(* ------------------------------------------------------------------------- *)

let MLC0_STRIP_DESCENT = prove
 (`!p (Rm:num->bool) (Un:num->bool) (Sc:num->bool).
     (!M q. squarefree M /\ prime q /\ ~(q = p) /\ q divides M /\ Un q /\
            Rm M /\
            (!r. prime r /\ r divides M /\ ~(r = p) /\ Un r ==> Sc r)
            ==> Rm(M DIV q)) /\
     (!M r. squarefree M /\ prime r /\ ~(r = p) /\ r divides M /\ Un r /\
            Rm M
            ==> Rm(M DIV r) \/ Sc r) /\
     (!M N. ~(N = 0) /\ M divides N /\ Rm M ==> Rm N)
     ==> !M q. squarefree M /\ prime q /\ ~(q = p) /\ q divides M /\
               ~(q EXP 2 divides M) /\ Un q /\ Rm M
               ==> Rm(M DIV q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ia")
    (CONJUNCTS_THEN2 (LABEL_TAC "g8") (LABEL_TAC "b3"))) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `M:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `!r. prime r /\ r divides M /\ ~(r = p) /\ (Un:num->bool) r
        ==> (Sc:num->bool) r`
  THENL
   [REMOVE_THEN "ia" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "g8" (MP_TAC o SPECL [`M:num`; `r:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `q:num = r` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `r:num`; `q:num`] MLC0_DIV_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "b3" MATCH_MP_TAC THEN
  EXISTS_TAC `((M:num) DIV r) DIV q` THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `(M:num) DIV r`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[squarefree; PRIME_1]);;

(* ------------------------------------------------------------------------- *)
(* MLC0_P_SPLIT: the split at p. If a prime q other than p can be removed    *)
(* from a level M whose unramified primes other than p are scalar places     *)
(* (a) when p does not divide M and (b) when p divides M and Rm(M DIV p)     *)
(* fails, and Rm passes to nonzero multiples, then it can be removed in all  *)
(* cases: when p divides M and Rm(M DIV p) holds, (a) applies to M DIV p,    *)
(* and (M DIV p) DIV q divides M DIV q.                                      *)
(* ------------------------------------------------------------------------- *)

let MLC0_P_SPLIT = prove
 (`!p (Rm:num->bool) (Un:num->bool) (Sc:num->bool).
     prime p /\
     (!M q. squarefree M /\ prime q /\ ~(q = p) /\ q divides M /\ Un q /\
            Rm M /\
            (!r. prime r /\ r divides M /\ ~(r = p) /\ Un r ==> Sc r) /\
            ~(p divides M)
            ==> Rm(M DIV q)) /\
     (!M q. squarefree M /\ prime q /\ ~(q = p) /\ q divides M /\ Un q /\
            Rm M /\
            (!r. prime r /\ r divides M /\ ~(r = p) /\ Un r ==> Sc r) /\
            p divides M /\ ~Rm(M DIV p)
            ==> Rm(M DIV q)) /\
     (!M N. ~(N = 0) /\ M divides N /\ Rm M ==> Rm N)
     ==> !M q. squarefree M /\ prime q /\ ~(q = p) /\ q divides M /\ Un q /\
               Rm M /\
               (!r. prime r /\ r divides M /\ ~(r = p) /\ Un r ==> Sc r)
               ==> Rm(M DIV q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fl")
    (CONJUNCTS_THEN2 (LABEL_TAC "st") (LABEL_TAC "b3")))) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(p:num) divides M` THENL
   [ALL_TAC; REMOVE_THEN "fl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `(Rm:num->bool) (M DIV p)` THENL
   [ALL_TAC; REMOVE_THEN "st" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`M:num`; `p:num`; `q:num`] MLC0_DIV_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "b3" MATCH_MP_TAC THEN
  EXISTS_TAC `((M:num) DIV p) DIV q` THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "fl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The statements on the curve. Each of them has the form                    *)
(*                                                                           *)
(*   F1 ==> .. ==> Fm ==> !k h p a1 a2 a3 a4 a6.                             *)
(*                           D1 ==> .. ==> Dn ==> STANDING ==> t             *)
(*                                                                           *)
(* where STANDING is the conjunction of the standing hypotheses, the Fi are  *)
(* closed (hypotheses on Galois representations that are proved elsewhere,   *)
(* as antecedents in front) and the Di are such hypotheses for the field k   *)
(* and the prime p (after the binders); m and n may be 0.                    *)
(*   mlcj_curve_open th   the lists of the Fi and of the Di (at the          *)
(*                        variables k h p a1 a2 a3 a4 a6) and the theorem    *)
(*                        F1,..,Fm,D1,..,Dn,STANDING |- t;                   *)
(*   mlcj_curve_merge ds  the one antecedent that stands for the Di of       *)
(*                        several statements: the conjunction of their       *)
(*                        conjuncts, each once (none if there is no Di);     *)
(*   mlcj_curve_close     the way back, for given lists: the Fi in front,    *)
(*                        the merged antecedent after the binders;           *)
(*   mlcj_curve_prove ths fs tm tac                                          *)
(*                        tm = !k h p a1 a2 a3 a4 a6. STANDING ==> t is      *)
(*                        proved from the statements ths on the curve: tac   *)
(*                        gets their opened forms and proves t with          *)
(*                        STANDING assumed; the result has in front the Fi   *)
(*                        of ths and then the terms fs (the closed           *)
(*                        hypotheses that tac itself uses, as hypotheses of  *)
(*                        the theorems that it cites), and after the         *)
(*                        binders the merged Di of ths. It fails unless the  *)
(*                        result is exactly that term.                       *)
(* So a statement proved here carries the antecedents of the statements it   *)
(* is derived from: the closed ones in front, in their order, each once;     *)
(* the others as one antecedent after the binders.                           *)
(* ------------------------------------------------------------------------- *)

let mlcj_curve_vars =
  [`k:A ring`; `h:real->A`; `p:num`; `a1:int`; `a2:int`; `a3:int`;
   `a4:int`; `a6:int`];;

let mlcj_standing_tm =
 `qbar_setting (k:A ring) /\
  ring_homomorphism (rational_field,k) (h:real->A) /\
  prime (p:num) /\ ~(p = 2) /\
  ~(ec_disc(integer_ring,(a1:int),(a2:int),(a3:int),(a4:int),(a6:int)) =
    &0) /\
  ec_semistable_model (a1,a2,a3,a4,a6) /\
  ec_mod_rep_irreducible k (a1,a2,a3,a4,a6) p`;;

let mlcj_join_terms (l1:term list) (l2:term list) =
  rev_itlist (fun t a -> if exists (aconv t) a then a else a @ [t]) l2 l1;;

let mlcj_curve_open (th:thm) =
  let rec front th fs =
    if is_imp(concl th) then front (UNDISCH th) (lhand(concl th)::fs)
    else (th,rev fs) in
  let th1,fs = front th [] in
  let rec inner th ds =
    let a = lhand(concl th) in
    if aconv a mlcj_standing_tm then (UNDISCH th,rev ds)
    else inner (UNDISCH th) (a::ds) in
  let th2,ds = inner (SPECL mlcj_curve_vars th1) [] in
  fs,ds,th2;;

let mlcj_curve_merge (ds:term list) =
  if ds = [] then [] else
  [list_mk_conj
    (rev_itlist (fun d a -> mlcj_join_terms a (conjuncts d)) ds [])];;

let mlcj_curve_close (fs:term list) (ds:term list) (th:thm) =
  let th1 = DISCH mlcj_standing_tm th in
  let th2 =
    (match mlcj_curve_merge ds with
       [] -> th1
     | c::_ ->
         let cths = CONJUNCTS(ASSUME c) in
         let rec build t =
           (try find (fun cth -> aconv (concl cth) t) cths
            with Failure _ ->
              let a,b = dest_conj t in CONJ (build a) (build b)) in
         DISCH c (itlist (fun d th -> PROVE_HYP (build d) th) ds th1)) in
  itlist DISCH fs (GENL mlcj_curve_vars th2);;

let mlcj_curve_prove (ths:thm list) (fs0:term list) (tm:term)
                     (tac:thm list -> tactic) =
  let opened = map mlcj_curve_open ths in
  let fs = mlcj_join_terms
            (rev_itlist (fun (f,_,_) a -> mlcj_join_terms a f) opened [])
            fs0
  and ds = rev_itlist (fun (_,d,_) a -> mlcj_join_terms a d) opened [] in
  let vs,bod = strip_forall tm in
  let st,w = dest_imp bod in
  if not (vs = mlcj_curve_vars && aconv st mlcj_standing_tm)
  then failwith "mlcj_curve_prove: not a statement on the curve" else
  let th = TAC_PROOF((["",ASSUME mlcj_standing_tm],w),
                     tac (map (fun (_,_,th) -> th) opened)) in
  let th' = mlcj_curve_close fs ds th in
  let tm' = itlist (curry mk_imp) fs
             (list_mk_forall(vs,itlist (curry mk_imp)
                                  (mlcj_curve_merge ds) bod)) in
  EQ_MP (ALPHA (concl th') tm') th';;

(* ------------------------------------------------------------------------- *)
(* The two descents at the curve: Rm = "residually modular of level", Un =   *)
(* "the p-torsion is unramified at", Sc = "a scalar place": the prime is 1   *)
(* modulo p and some Frobenius element at it acts on the p-torsion as an     *)
(* integer power. After beta-reduction the abstract statements are the       *)
(* statements on the curve. Rm passes to nonzero multiples by                *)
(* EC_RESIDUALLY_MODULAR_OF_LEVEL_DIVIDES.                                   *)
(* ------------------------------------------------------------------------- *)

let mlcj_curve_inst (th:thm) =
  CONV_RULE(DEPTH_CONV BETA_CONV)
   (ISPECL
     [`p:num`;
      `\x:num. ec_residually_modular_of_level
                 ((a1:int),(a2:int),(a3:int),(a4:int),(a6:int)) (p:num) x`;
      `\x:num. ec_galois_unramified_at (subfield_generated (k:A ring) {},k) I
                 (k,(h:real->A)(real_of_int a1),h(real_of_int a2),
                  h(real_of_int a3),h(real_of_int a4),h(real_of_int a6))
                 (p:num) x`;
      `\x:num. (x == 1) (mod p) /\
               ?v m sg z.
                  valuation_lies_over (k:A ring) (v,m) x /\
                  is_frobenius_at (subfield_generated k {},k) I (v,m) x sg /\
                  !Pt. Pt IN ec_tors
                         (k,(h:real->A)(real_of_int a1),h(real_of_int a2),
                          h(real_of_int a3),h(real_of_int a4),
                          h(real_of_int a6)) p
                       ==> ec_map sg Pt =
                           group_zpow
                            (ec_group
                              (k,h(real_of_int a1),h(real_of_int a2),
                               h(real_of_int a3),h(real_of_int a4),
                               h(real_of_int a6))) Pt z`] th);;

let mlcj_b3_tac = MESON_TAC[EC_RESIDUALLY_MODULAR_OF_LEVEL_DIVIDES];;

(* ------------------------------------------------------------------------- *)
(* ML_IA_CURVE: under the standing hypotheses, for a squarefree level M and  *)
(* a prime q other than p that divides M, at which the p-torsion is          *)
(* unramified: if every prime r other than p that divides M and at which     *)
(* the p-torsion is unramified is a scalar place, then residually modular    *)
(* of level M implies residually modular of level M DIV q. From the two      *)
(* cases ML_IA_CURVE_FLAT (p does not divide M) and ML_IA_CURVE_STRICT (p    *)
(* divides M and the curve is not residually modular of level M DIV p) by    *)
(* the split at p.                                                           *)
(* ------------------------------------------------------------------------- *)

let ML_IA_CURVE = mlcj_curve_prove [ML_IA_CURVE_FLAT; ML_IA_CURVE_STRICT] []
 `!(k:A ring) (h:real->A) (p:num) (a1:int) (a2:int) (a3:int) (a4:int)
   (a6:int).
     qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
     prime p /\ ~(p = 2) /\
     ~(ec_disc(integer_ring,a1,a2,a3,a4,a6) = &0) /\
     ec_semistable_model (a1,a2,a3,a4,a6) /\
     ec_mod_rep_irreducible k (a1,a2,a3,a4,a6) p
     ==> !M q. squarefree M /\ prime q /\ ~(q = p) /\ q divides M /\
               ec_galois_unramified_at (subfield_generated k {},k) I
                 (k,h(real_of_int a1),h(real_of_int a2),h(real_of_int a3),
                  h(real_of_int a4),h(real_of_int a6)) p q /\
               ec_residually_modular_of_level (a1,a2,a3,a4,a6) p M /\
               (!r. prime r /\ r divides M /\ ~(r = p) /\
                    ec_galois_unramified_at (subfield_generated k {},k) I
                      (k,h(real_of_int a1),h(real_of_int a2),
                       h(real_of_int a3),h(real_of_int a4),
                       h(real_of_int a6)) p r
                    ==> (r == 1) (mod p) /\
                        ?v m sg z.
                           valuation_lies_over k (v,m) r /\
                           is_frobenius_at (subfield_generated k {},k) I
                             (v,m) r sg /\
                           !Pt. Pt IN ec_tors
                                  (k,h(real_of_int a1),h(real_of_int a2),
                                   h(real_of_int a3),h(real_of_int a4),
                                   h(real_of_int a6)) p
                                ==> ec_map sg Pt =
                                    group_zpow
                                     (ec_group
                                       (k,h(real_of_int a1),
                                        h(real_of_int a2),
                                        h(real_of_int a3),
                                        h(real_of_int a4),
                                        h(real_of_int a6))) Pt z)
               ==> ec_residually_modular_of_level (a1,a2,a3,a4,a6) p
                     (M DIV q)`
 (fun ths ->
    MATCH_MP_TAC(mlcj_curve_inst MLC0_P_SPLIT) THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ACCEPT_TAC(el 0 ths);
      ACCEPT_TAC(el 1 ths);
      mlcj_b3_tac]);;

(* ------------------------------------------------------------------------- *)
(* ML_LL_Q: the step of the descent of the level at a prime q other than p   *)
(* that divides a squarefree level M and at which the p-torsion is           *)
(* unramified. By the descent that strips the places that are not scalar:    *)
(* ML_IA_CURVE removes q when every unramified prime of the level other than *)
(* p is a scalar place, and Mazur's principle (MG_G8) removes                *)
(* an unramified prime that is not a scalar place.                           *)
(* ------------------------------------------------------------------------- *)

let ML_LL_Q = mlcj_curve_prove [ML_IA_CURVE] []
 `!(k:A ring) (h:real->A) (p:num) (a1:int) (a2:int) (a3:int) (a4:int)
   (a6:int).
     qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
     prime p /\ ~(p = 2) /\
     ~(ec_disc(integer_ring,a1,a2,a3,a4,a6) = &0) /\
     ec_semistable_model (a1,a2,a3,a4,a6) /\
     ec_mod_rep_irreducible k (a1,a2,a3,a4,a6) p
     ==> !M q. squarefree M /\ prime q /\ ~(q = p) /\ q divides M /\
               ~(q EXP 2 divides M) /\
               ec_galois_unramified_at (subfield_generated k {},k) I
                 (k,h(real_of_int a1),h(real_of_int a2),h(real_of_int a3),
                  h(real_of_int a4),h(real_of_int a6)) p q /\
               ec_residually_modular_of_level (a1,a2,a3,a4,a6) p M
               ==> ec_residually_modular_of_level (a1,a2,a3,a4,a6) p
                     (M DIV q)`
 (fun ths ->
    MATCH_MP_TAC(mlcj_curve_inst MLC0_STRIP_DESCENT) THEN
    REPEAT CONJ_TAC THENL
     [ACCEPT_TAC(el 0 ths);
      MAP_EVERY X_GEN_TAC [`M:num`; `r:num`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a1:int`; `a2:int`; `a3:int`;
                     `a4:int`; `a6:int`; `p:num`; `r:num`; `M:num`]
                    MG_G8) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[squarefree; PRIME_1];
        DISCH_THEN ACCEPT_TAC];
      mlcj_b3_tac]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_q_llq_saved_interface;;
type_invention_error := ml_q_llq_saved_tie;;
