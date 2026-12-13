(* ========================================================================= *)
(* The unramified formula for the Whittaker functions of the members of      *)
(* class spaces (Langlands-Tunnell).                                         *)
(*                                                                           *)
(* Notation: A = adele_ring k, GA = GL2(A), O = ring_of_integers k; for a    *)
(* nonzero prime P of O: KPR(P) = adic_completion_ring O P (a discrete       *)
(* valuation ring), FPR(P) = its fraction_ring, FRAC = ring_fractionate      *)
(* KPR(P) {regular elements} (the inclusion of KPR(P) in FPR(P)), emb_P(m) = *)
(* finite_gl_embedding k (local_gl_embedding O P m) (the matrix m at P, 1 at *)
(* the other primes and at infinity), ATP(P,y) = the adele that is y at P    *)
(* and 0 elsewhere, psi = standard_adelic_character k, DIFF = the different  *)
(* of k over the rationals, N(P) = ideal_norm O P, W(f,gx) = cbd_whittaker k *)
(* f gx, d(t) = [t 0; 0 1], VAL(P,t) = finite_adele_valuation O P (SND t).   *)
(*                                                                           *)
(*   RS_STANDARD_CHARACTER_UNRAMIFIED  for a nonzero prime P that does not   *)
(*        contain DIFF, psi(ATP(P,FRAC y)) = 1 for y in KPR(P), and for      *)
(*        every irreducible pu of KPR(P) some y in KPR(P) has                *)
(*        psi(ATP(P,FRAC y / FRAC pu)) <> 1.                                 *)
(*   RS_WHITTAKER_UNRAMIFIED  f a member of the class space of the table     *)
(*        ((N,a,b),chi,ac) at a level (U,s), P a nonzero prime outside s     *)
(*        that does not contain DIFF, pu irreducible and eu a unit of        *)
(*        KPR(P), gx in GA with component 1 at P, hs 0 = 1, hs 1 = a P,      *)
(*        hs(n + 2) = a P * hs(n + 1) - b P * hs n. Then                     *)
(*        W(f, gx * emb_P(d(FRAC(pu^m * eu)))) = hs m / N(P)^m * W(f,gx)     *)
(*        and, for m <> 0, W(f, gx * emb_P(d(FRAC eu / FRAC(pu^m)))) = 0.    *)
(*   RS_WHITTAKER_IDELE_FACTORIZATION  if moreover s contains the primes     *)
(*        that contain DIFF, gx has component 1 at every prime outside s     *)
(*        and t is an idele, then W(f, gx * d(t)) = W(f, gx * d(t_s)) times  *)
(*        the product over the primes P outside s with VAL(P,t) <> 0 of      *)
(*        hs P (VAL(P,t)) / N(P)^VAL(P,t) (0 if VAL(P,t) < 0), where t_s =   *)
(*        idele_part_at k s t.                                               *)
(*                                                                           *)
(* Route. (1) The first statement: psi is 1 on the integral finite adeles    *)
(* (STANDARD_LOCAL_CHARACTER_EQ_ONE_OF_INTEGRAL, FLT/adelicfourier.ml);      *)
(* if psi were 1 on FRAC(KPR(P)) / FRAC pu, it would be 1 on q times the     *)
(* integral finite adeles for an element q of k of valuation -1 at P and     *)
(* integral at the other primes (NUMBER_FIELD_VALUATION_APPROXIMATION), so   *)
(* that q would lie in the codifferent (ADELIC_CHARACTER_FINITE_PART_        *)
(* CODIFFERENT, FLT/adelicdual.ml) and q * d would be integral for an        *)
(* element d of DIFF outside P. (2) The second statement is                  *)
(* LOCAL_WHITTAKER_UNRAMIFIED                                                *)
(* for the function m |-> W(f, gx * emb_P m) on GL2(FPR(P)): its law under   *)
(* [1 x; 0 1] is RS_WHITTAKER_UNIPOTENT (gx commutes with emb_P), its right  *)
(* invariance under GL2(KPR(P)) is RS_WHITTAKER_INVARIANT (the level         *)
(* contains the embedded integral units at P), the Hecke relation is         *)
(* RS_MEMBER_HECKE_EXPLICIT under the integral of W, and the law of the      *)
(* scalar matrix of pu is the last clause of a member (the determinant of    *)
(* hecke_generator k P) and the right invariance. (3) The third statement:   *)
(* induction on the finite set of the primes outside s at which t is not a   *)
(* unit, peeling one prime by (2); when no such prime is left, d(t) is       *)
(* d(t_s) times an element of the level.                                     *)
(*                                                                           *)
(* The file needs FLT/cbd_rs_orthtranslates.ml and                           *)
(* FLT/cbd_rs_whittaker.ml. The file uses LOCAL_WHITTAKER_UNRAMIFIED         *)
(* (FLT/cbd_rs_localwhittaker.ml). Numeral priorities are pinned for the     *)
(* text and the interface is restored at the end; type_invention_error is on *)
(* for the text.                                                             *)
(* ========================================================================= *)

let cbd_rs_unramified_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := false;;
needs "FLT/spectralcarrier.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_defs.ml";;
type_invention_error := false;;
needs "FLT/cuspspectral.ml";;
type_invention_error := false;;
needs "FLT/adelic_height_compact.ml";;
type_invention_error := false;;
needs "FLT/siegelvolume.ml";;
type_invention_error := false;;
needs "FLT/cuspunfold.ml";;
type_invention_error := false;;
needs "FLT/adele_glhaar.ml";;
type_invention_error := false;;
needs "FLT/measurelp2.ml";;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
type_invention_error := false;;
needs "FLT/idelespart3.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "FLT/archgl2.ml";;
type_invention_error := false;;
needs "Modular/hecke_mean_square.ml";;
type_invention_error := false;;
needs "ANT/frobenius_density.ml";;
type_invention_error := false;;
needs "FLT/cfunspectral.ml";;
type_invention_error := false;;
needs "FLT/thetawhittaker.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_level.ml";;
type_invention_error := false;;
needs "FLT/archcomplex.ml";;
type_invention_error := false;;
needs "FLT/archcasimir.ml";;
type_invention_error := false;;
needs "FLT/adeliclevelhecke.ml";;
type_invention_error := false;;
needs "FLT/heckecharartin.ml";;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_orthtranslates.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_whittaker.ml";;
(* LOCAL_WHITTAKER_UNRAMIFIED.                                               *)
type_invention_error := false;;
needs "FLT/cbd_rs_localwhittaker.ml";;
type_invention_error := true;;

let cbd_rs_unramified_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Abbreviations of three types, for this file only (removed at its end):    *)
(* the adeles of k, the finite adeles, and the elements of the fraction      *)
(* field of the completion of the integers of k at a prime.                  *)

new_type_abbrev("rswb_ad",
 `:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("rswb_fa",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;
new_type_abbrev("rswb_lf",`:(num->A->bool)#(num->A->bool)->bool`);;

(* A theorem specialized to free variables of the goal, given by their       *)
(* names, passed to a theorem tactic.                                        *)

let RSWB_INST_TAC (names:string list) (th:thm) (ttac:thm_tactic) : tactic =
  fun (asl,w as gl) ->
    let fvs = freesl (w :: map (concl o snd) asl) in
    let v n = find (fun x -> fst(dest_var x) = n) fvs in
    ttac (ISPECL (map v names) th) gl;;

(* A theorem specialized to free variables of the goal, given by their       *)
(* names, and then to the table of the member (the assumption labelled       *)
(* "mem"), passed to a theorem tactic.                                       *)

let RSWB_MEMBER_INST_TAC (names:string list) (th:thm) (ttac:thm_tactic)
    : tactic =
  USE_THEN "mem" (fun mth ->
    RSWB_INST_TAC names th
     (fun th' -> ttac (ISPEC (rand(rand(concl mth))) th')));;

(* Identities of rings, with the conditions on the carrier discharged from   *)
(* the assumptions.                                                          *)

let RSWB_RING_TAC (tm:term) : tactic =
  let th = RING_RULE tm in
  MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]);;

(* The labelled assumption lab (a statement !x. hyp ==> concl) at the term   *)
(* tm: its hypothesis is proved by rewriting with the assumptions, and the   *)
(* conclusion is put in front of the goal. (ASM_REWRITE_TAC after MP_TAC of  *)
(* an instance of an assumption would rewrite the instance to T.)            *)

let RSWB_USE_TAC (lab:string) (tm:term) : tactic =
  USE_THEN lab (fun th ->
    let th' = SPEC tm th in
    SUBGOAL_THEN (lhand(concl th')) (fun hth -> MP_TAC(MP th' hth)) THENL
     [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC]);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* In a discrete valuation ring an irreducible element generates the         *)
(* maximal ideal.                                                            *)

let DVR_IDEAL_GENERATED_IRREDUCIBLE = prove
 (`!(r:A ring) p m.
        DVR r /\ ring_irreducible r p /\ maximal_ideal r m
        ==> ideal_generated r {p} = m`,
  REWRITE_TAC[DVR] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `maximal_ideal r (ideal_generated r {p:A})` MP_TAC THENL
   [ASM_MESON_TAC[RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL]; ALL_TAC] THEN
  UNDISCH_TAC `maximal_ideal r (m:A->bool)` THEN
  ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS] THEN MESON_TAC[]);;

(* A nonzero element x of the fraction field of a discrete valuation ring    *)
(* with an irreducible element p: x = p^n * e if its valuation is n >= 0,    *)
(* and x = e / p^n if its valuation is -n < 0, with e a unit of the ring.    *)

let DVR_FRACTION_UNIT_POW_CASES = prove
 (`!(r:A ring) (k:B ring) (h:A->B) p x.
        DVR r /\ field_of_fractions (r,k) h /\ ring_irreducible r p /\
        x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> ?e (n:num).
              ring_unit r e /\
              (dedekind_valuation (r,k) h (ideal_generated r {p}) x = &n /\
               x = h(ring_mul r (ring_pow r p n) e) \/
               dedekind_valuation (r,k) h (ideal_generated r {p}) x = -- &n /\
               ~(n = 0) /\
               x = ring_div k (h e) (h(ring_pow r p n)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["dd"; "mx"; "pr"; "nz"; "v1"; "int"; "unit"] (CONJUNCTS th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  SUBGOAL_THEN
   `(h:A->B) p IN ring_carrier k /\ ~(h p = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; ring_irreducible]];
    ALL_TAC] THEN
  ABBREV_TAC
   `v:int = dedekind_valuation (r,k) (h:A->B) (ideal_generated r {p}) x` THEN
  ASM_CASES_TAC `&0 <= (v:int)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EXISTS]) THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `x:B`; `n:num`]
      DVR_VALUATION_UNIT_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xeq"))) THEN
    MAP_EVERY EXISTS_TAC [`u:A`; `n:num`] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN DISJ1_TAC THEN
    CONJ_TAC THENL [REFL_TAC; ALL_TAC] THEN
    USE_THEN "xeq" SUBST1_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW; RING_POW] THEN
    MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_SIMP_TAC[RING_POW] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `?n:num. --(v:int) = &n` (X_CHOOSE_TAC `n:num`) THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN
    UNDISCH_TAC `~(&0 <= (v:int))` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0) /\ (v:int) = -- &n` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`--(v:int) = &n`; `~(&0 <= (v:int))`] THEN
    ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `c = (h:A->B) (ring_pow r p n)` THEN
  SUBGOAL_THEN
   `(c:B) IN ring_carrier k /\ ~(c = ring_0 k) /\
    dedekind_valuation (r,k) (h:A->B) (ideal_generated r {p}) c = &n`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `c = ring_pow k ((h:A->B) p) n` SUBST1_TAC THENL
     [EXPAND_TAC "c" THEN
      FIRST_ASSUM(fun th ->
        MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW th)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:B ring`; `h:A->B`; `ideal_generated r {p:A}`;
      `(h:A->B) p`; `n:num`] DEDEKIND_VALUATION_POW) THEN
    ASM_REWRITE_TAC[INT_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k x (c:B) IN IMAGE (h:A->B) {u | ring_unit r u}`
  MP_TAC THENL
   [USE_THEN "unit" (fun th ->
      ASM_SIMP_TAC[th; RING_MUL; FIELD_MUL_EQ_0]) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:B ring`; `h:A->B`; `ideal_generated r {p:A}`;
      `x:B`; `c:B`] DEDEKIND_VALUATION_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`e:A`; `n:num`] THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
               RING_MUL_RID]);;

(* ========================================================================= *)
(* GL2 of the adeles: an element with component 1 at a prime P commutes with *)
(* the embedded local matrices at P.                                         *)
(* ========================================================================= *)

let RSWB_LOCAL_TRIVIAL_COMMUTES = prove
 (`!(k:A ring) P (gx:rswb_ad^2^2) (m:rswb_lf^2^2).
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        local_at k P gx =
        ring_matrix_1
         (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        m IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        ==> ring_matrix_mul (adele_ring k) gx
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P m)) =
            ring_matrix_mul (adele_ring k)
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P m)) gx`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) P (m:rswb_lf^2^2)) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSO_EMBED_HOM) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `m:rswb_lf^2^2` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `gx:rswb_ad^2^2`] ADELICGL2_SND_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_map FST (gx:rswb_ad^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `adele_ring (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [RING_MATRIX_MAP_FST_SND_EQ] THEN
  ASM_SIMP_TAC[ADELICGL2_FST_SND_MATRIX; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX;
               FINITE_GL_EMBEDDING_COMPONENTS; RING_MATRIX_MUL_LID;
               RING_MATRIX_MUL_RID] THEN
  MATCH_MP_TAC FINITE_ADELE_MATRIX_LOCAL_COMM THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RSO_LOCAL_AT_MAP]) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]);;

(* ========================================================================= *)
(* The completion at a prime: what the tree gives, in one place.             *)
(* ========================================================================= *)

(* The completion of the integers of k at a nonzero prime P is a discrete    *)
(* valuation ring with the maximal ideal generated by the image of P; its    *)
(* fraction ring is its field of fractions.                                  *)

let RSWB_LOCAL_FACTS = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> DVR(adic_completion_ring (ring_of_integers k) P) /\
            maximal_ideal (adic_completion_ring (ring_of_integers k) P)
             (ideal_generated (adic_completion_ring (ring_of_integers k) P)
               (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P)) /\
            field_of_fractions
             (adic_completion_ring (ring_of_integers k) P,
              fraction_ring(adic_completion_ring (ring_of_integers k) P))
             (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) P) a}) /\
            field(fraction_ring
                   (adic_completion_ring (ring_of_integers k) P)) /\
            ring_homomorphism
             (adic_completion_ring (ring_of_integers k) P,
              fraction_ring(adic_completion_ring (ring_of_integers k) P))
             (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) P) a})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[]);;

(* An element of the fraction field of the completion lies in the image of   *)
(* the completion ring iff it is 0 or has a nonnegative valuation.           *)

let RSWB_LOCAL_INTEGRAL = prove
 (`!(k:A ring) P (x:rswb_lf).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))
        ==> (x IN IMAGE
                   (ring_fractionate
                     (adic_completion_ring (ring_of_integers k) P)
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers k) P) a})
                   (ring_carrier
                     (adic_completion_ring (ring_of_integers k) P)) <=>
             x = ring_0 (fraction_ring
                          (adic_completion_ring (ring_of_integers k) P)) \/
             &0 <= dedekind_valuation
                    (adic_completion_ring (ring_of_integers k) P,
                     fraction_ring
                      (adic_completion_ring (ring_of_integers k) P))
                    (ring_fractionate
                      (adic_completion_ring (ring_of_integers k) P)
                      {a | ring_regular
                            (adic_completion_ring (ring_of_integers k) P) a})
                    (ideal_generated
                      (adic_completion_ring (ring_of_integers k) P)
                      (IMAGE (adic_completion_ring_map (ring_of_integers k) P)
                             P))
                    x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSWB_LOCAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `p:num->A->bool` o
    MATCH_MP DVR_EXISTS_IRREDUCIBLE) THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers (k:A ring)) P`;
    `p:num->A->bool`;
    `ideal_generated (adic_completion_ring (ring_of_integers (k:A ring)) P)
      (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P)`]
   DVR_IDEAL_GENERATED_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC DVR_IN_IMAGE_VALUATION THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Finite adeles: equality by components; the standard character at an       *)
(* adele with one component; the standard character and the codifferent.     *)
(* ========================================================================= *)

(* Two finite adeles with the same components are equal. (The tree has this  *)
(* statement as FINITE_ADELE_EQ_COMPONENTS in FLT/cuspheckedescent.ml,       *)
(* a file outside the closure of this one.)                                  *)

let RSWB_FINITE_ADELE_EQ = prove
 (`!(r:A ring) (x:rswb_fa) y.
        x IN ring_carrier(finite_adele_ring r) /\
        y IN ring_carrier(finite_adele_ring r) /\
        (!q. prime_ideal r q /\ ~(q = {ring_0 r}) ==> x q = y q)
        ==> x = y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
  MAP_EVERY EXISTS_TAC
   [`{q | prime_ideal (r:A ring) q /\ ~(q = {ring_0 r})}`;
    `\q. ring_carrier(fraction_ring(adic_completion_ring (r:A ring) q))`] THEN
  ASM_SIMP_TAC[ADELICGL2_FINITE_ADELE_CARTESIAN; IN_ELIM_THM]);;

(* The standard character at the adele that is y at P and 0 elsewhere.       *)

let RSWB_CHARACTER_SPLICE = prove
 (`!(k:A ring) P (y:rswb_lf).
        standard_adelic_character k
         (ring_0(infinite_adele_ring k),
          finite_adele_splice (ring_of_integers k) P
           (ring_0(finite_adele_ring(ring_of_integers k))) y) =
        standard_local_character k P y`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[standard_local_character; finite_adele_splice;
              FINITE_ADELE_RING] THEN
  AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ; RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION]);;

(* The integers of a number field and its finite adeles: what the tree       *)
(* gives, in one place.                                                      *)

let RSWB_GLOBAL_FACTS = prove
 (`!k:A ring.
        number_field k
        ==> field k /\
            dedekind_domain(ring_of_integers k) /\
            field_of_fractions(ring_of_integers k,k) I /\
            ring_homomorphism
             (k,finite_adele_ring(ring_of_integers k))
             (finite_adele_map (ring_of_integers k,k) I) /\
            integral_finite_adeles(ring_of_integers k) SUBSET
            ring_carrier(finite_adele_ring(ring_of_integers k))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; RING_HOMOMORPHISM_FINITE_ADELE_MAP] THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBRING) THEN
  SIMP_TAC[subring_of]);;

(* The finite part of the standard character and the codifferent: ADELIC_    *)
(* CHARACTER_FINITE_PART_CODIFFERENT (FLT/adelicdual.ml) at the              *)
(* standard character.                                                       *)

let RSWB_STANDARD_CODIFFERENT = prove
 (`!(k:A ring) q.
        number_field k /\ q IN ring_carrier k
        ==> ((!z. z IN integral_finite_adeles(ring_of_integers k)
                  ==> standard_adelic_character k
                       (ring_0(infinite_adele_ring k),
                        ring_mul (finite_adele_ring(ring_of_integers k))
                          (finite_adele_map (ring_of_integers k,k) I q) z) =
                      Cx(&1)) <=>
             q IN number_field_codifferent (subfield_generated k {},k) I)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `standard_adelic_character (k:A ring)`; `q:A`]
   ADELIC_CHARACTER_FINITE_PART_CODIFFERENT) THEN
  ASM_SIMP_TAC[ADELIC_ADDITIVE_CHARACTER_STANDARD;
               STANDARD_ADELIC_CHARACTER_INFINITE;
               MIXED_SPACE_TRACE_EMBEDDING_SUM]);;

(* The standard character is 1 on the integral finite adeles.                *)

let RSWB_STANDARD_INTEGRAL = prove
 (`!(k:A ring) (w:rswb_fa).
        number_field k /\ w IN integral_finite_adeles(ring_of_integers k)
        ==> standard_adelic_character k (ring_0(infinite_adele_ring k),w) =
            Cx(&1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSWB_GLOBAL_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_1 (k:A ring)`]
    RSWB_STANDARD_CODIFFERENT) THEN
  ASM_REWRITE_TAC[RING_1] THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> ((p <=> q) ==> r)`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`]
      RING_OF_INTEGERS_SUBSET_CODIFFERENT) THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                 RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPEC `ring_of_integers (k:A ring)` RING_1) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `w:rswb_fa`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul (finite_adele_ring(ring_of_integers k))
      (finite_adele_map (ring_of_integers k,k) I (ring_1 (k:A ring)))
      (w:rswb_fa) = w`
   (fun th -> REWRITE_TAC[th]) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  MATCH_MP_TAC RING_MUL_LID THEN ASM SET_TAC[]);;

(* The component at P of the principal finite adele of a nonzero element q   *)
(* of k: a nonzero element of the fraction field of the completion, with the *)
(* valuation of q at P.                                                      *)

let RSWB_FAM_COMPONENT = prove
 (`!(k:A ring) P q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ q IN ring_carrier k /\ ~(q = ring_0 k)
        ==> finite_adele_map (ring_of_integers k,k) I q P IN
            ring_carrier
             (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
            ~(finite_adele_map (ring_of_integers k,k) I q P =
              ring_0 (fraction_ring
                       (adic_completion_ring (ring_of_integers k) P))) /\
            dedekind_valuation
             (adic_completion_ring (ring_of_integers k) P,
              fraction_ring(adic_completion_ring (ring_of_integers k) P))
             (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) P) a})
             (ideal_generated (adic_completion_ring (ring_of_integers k) P)
               (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))
             (finite_adele_map (ring_of_integers k,k) I q P) =
            dedekind_valuation (ring_of_integers k,k) I P q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSWB_GLOBAL_FACTS) THEN
  SUBGOAL_THEN
   `finite_adele_map (ring_of_integers k,k) I (q:A) P =
    fraction_field_map (ring_of_integers k,k) I
     (fraction_ring(adic_completion_ring (ring_of_integers k) P))
     (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a} o
      adic_completion_ring_map (ring_of_integers k) P) q`
  SUBST1_TAC THENL
   [REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`; `P:A->bool`]
   DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC
      (MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th)) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_MONOMORPHISM_EQ_0)
                    th]);
    MATCH_MP_TAC DEDEKIND_ADIC_COMPLETION_FIELD_VALUATION THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS]]);;

(* A finite adele is the sum of its part at P and its part away from P.      *)

let RSWB_SPLICE_SPLIT = prove
 (`!(r:A ring) P (a:rswb_fa).
        prime_ideal r P /\ ~(P = {ring_0 r}) /\
        a IN ring_carrier(finite_adele_ring r)
        ==> finite_adele_splice r P (ring_0(finite_adele_ring r)) (a P) IN
            ring_carrier(finite_adele_ring r) /\
            finite_adele_splice r P a
             (ring_0(fraction_ring(adic_completion_ring r P))) IN
            ring_carrier(finite_adele_ring r) /\
            ring_add (finite_adele_ring r)
             (finite_adele_splice r P (ring_0(finite_adele_ring r)) (a P))
             (finite_adele_splice r P a
               (ring_0(fraction_ring(adic_completion_ring r P)))) = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:rswb_fa) P IN ring_carrier(fraction_ring(adic_completion_ring r P))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ADELICGL2_FINITE_ADELE_EVAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_ADELE_SPLICE_IN_CARRIER THEN
    ASM_REWRITE_TAC[RING_0];
    STRIP_TAC] THEN
  MATCH_MP_TAC RSWB_FINITE_ADELE_EQ THEN EXISTS_TAC `r:A ring` THEN
  ASM_SIMP_TAC[RING_ADD] THEN X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `q:A->bool`]
    ADELICGL2_RING_HOMOMORPHISM_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[FINITE_ADELE_SPLICE_COMPONENT] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_ADD_RZERO; RING_ADD_LZERO;
               ADELICGL2_FINITE_ADELE_EVAL]);;

(* The standard character at a finite adele: the local character at P of    *)
(* its component at P times the character of its part away from P.           *)

let RSWB_CHARACTER_SPLIT = prove
 (`!(k:A ring) P (a:rswb_fa).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a IN ring_carrier(finite_adele_ring(ring_of_integers k))
        ==> standard_adelic_character k (ring_0(infinite_adele_ring k),a) =
            standard_local_character k P (a P) *
            standard_adelic_character k
             (ring_0(infinite_adele_ring k),
              finite_adele_splice (ring_of_integers k) P a
               (ring_0(fraction_ring
                        (adic_completion_ring (ring_of_integers k) P))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`; `a:rswb_fa`]
    RSWB_SPLICE_SPLIT) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM RSWB_CHARACTER_SPLICE] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [adelic_additive_character] o CONJUNCT1 o
    MATCH_MP ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(ring_0(infinite_adele_ring (k:A ring)),
      finite_adele_splice (ring_of_integers k) P
       (ring_0(finite_adele_ring(ring_of_integers k))) ((a:rswb_fa) P))`;
    `(ring_0(infinite_adele_ring (k:A ring)),
      finite_adele_splice (ring_of_integers k) P (a:rswb_fa)
       (ring_0(fraction_ring
                (adic_completion_ring (ring_of_integers k) P))))`]) THEN
  ASM_SIMP_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0; RING_ADD_LZERO]);;

(* A finite adele whose components away from P are integral, with the        *)
(* component at P replaced by 0, is integral.                                *)

let RSWB_SPLICE_ZERO_INTEGRAL = prove
 (`!(k:A ring) P (a:rswb_fa).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
        (!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k}) /\
             ~(Q = P)
             ==> a Q IN
                 IMAGE (ring_fractionate
                         (adic_completion_ring (ring_of_integers k) Q)
                         {b | ring_regular
                               (adic_completion_ring (ring_of_integers k) Q)
                               b})
                       (ring_carrier
                         (adic_completion_ring (ring_of_integers k) Q)))
        ==> finite_adele_splice (ring_of_integers k) P a
             (ring_0(fraction_ring
                      (adic_completion_ring (ring_of_integers k) P))) IN
            integral_finite_adeles(ring_of_integers k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`; `a:rswb_fa`]
    RSWB_SPLICE_SPLIT) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ADELICGL2_FINITE_ADELE_CARTESIAN o
    CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `Q:A->bool` THEN REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FINITE_ADELE_SPLICE_COMPONENT; RING_OF_INTEGERS] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[RSWB_LOCAL_INTEGRAL; RING_0]);;

(* The image of the completion ring in its fraction field is closed under    *)
(* multiplication.                                                           *)

let RSWB_LOCAL_INTEGRAL_MUL = prove
 (`!(k:A ring) P (x:rswb_lf) y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN IMAGE (ring_fractionate
                     (adic_completion_ring (ring_of_integers k) P)
                     {b | ring_regular
                           (adic_completion_ring (ring_of_integers k) P) b})
                   (ring_carrier
                     (adic_completion_ring (ring_of_integers k) P)) /\
        y IN IMAGE (ring_fractionate
                     (adic_completion_ring (ring_of_integers k) P)
                     {b | ring_regular
                           (adic_completion_ring (ring_of_integers k) P) b})
                   (ring_carrier
                     (adic_completion_ring (ring_of_integers k) P))
        ==> ring_mul (fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)) x y IN
            IMAGE (ring_fractionate
                    (adic_completion_ring (ring_of_integers k) P)
                    {b | ring_regular
                          (adic_completion_ring (ring_of_integers k) P) b})
                  (ring_carrier
                    (adic_completion_ring (ring_of_integers k) P))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `x0:num->A->bool` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `y0:num->A->bool` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSWB_LOCAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `ring_mul (adic_completion_ring (ring_of_integers (k:A ring)) P)
             x0 y0` THEN
  ASM_SIMP_TAC[RING_MUL; RING_HOMOMORPHISM_MUL]);;

(* ========================================================================= *)
(* RS_STANDARD_CHARACTER_UNRAMIFIED.                                         *)
(* ========================================================================= *)

let RSWB_INT_NEG1 = prove
 (`!n. ~(-- &1:int = &n)`,
  GEN_TAC THEN MP_TAC(SPEC `n:num` INT_POS) THEN INT_ARITH_TAC);;

(* If the local character at P is 1 on the fractions y / pu, y in the        *)
(* completion ring, then an element q of k of valuation -1 at P that is      *)
(* integral at the other primes lies in the codifferent.                     *)

let RSWB_CHARACTER_TRIVIAL_CODIFFERENT = prove
 (`!(k:A ring) P pu q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ring_irreducible (adic_completion_ring (ring_of_integers k) P) pu /\
        (!y. y IN ring_carrier(adic_completion_ring (ring_of_integers k) P)
             ==> standard_local_character k P
                  (ring_div
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) P))
                    (ring_fractionate
                      (adic_completion_ring (ring_of_integers k) P)
                      {a | ring_regular
                            (adic_completion_ring (ring_of_integers k) P) a}
                      y)
                    (ring_fractionate
                      (adic_completion_ring (ring_of_integers k) P)
                      {a | ring_regular
                            (adic_completion_ring (ring_of_integers k) P) a}
                      pu)) = Cx(&1)) /\
        q IN ring_carrier k /\ ~(q = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P q = -- &1 /\
        (!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k}) /\
             ~(Q = P)
             ==> &0 <= dedekind_valuation (ring_of_integers k,k) I Q q)
        ==> q IN number_field_codifferent (subfield_generated k {},k) I`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["nf"; "pr"; "pn"; "irr"; "triv"; "qc"; "qn"; "vp"; "vq"]
         (CONJUNCTS th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSWB_GLOBAL_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSWB_LOCAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RSWB_STANDARD_CODIFFERENT] THEN
  X_GEN_TAC `z:rswb_fa` THEN DISCH_TAC THEN
  ABBREV_TAC
   `fq:rswb_fa = finite_adele_map (ring_of_integers k,k) I (q:A)` THEN
  SUBGOAL_THEN
   `(fq:rswb_fa) IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
    (z:rswb_fa) IN ring_carrier(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "fq" THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `P:A->bool`;
    `ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
       (fq:rswb_fa) z`] RSWB_CHARACTER_SPLIT) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(COMPLEX_RING
   `x = Cx(&1) /\ y = Cx(&1) ==> x * y = Cx(&1)`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RSWB_STANDARD_INTEGRAL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RSWB_SPLICE_ZERO_INTEGRAL THEN
    ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `Q:A->bool`]
      ADELICGL2_RING_HOMOMORPHISM_EVAL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC RSWB_LOCAL_INTEGRAL_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `Q:A->bool`; `q:A`] RSWB_FAM_COMPONENT) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RSWB_LOCAL_INTEGRAL];
      MATCH_MP_TAC RSO_INTEGRAL_FINITE_ADELES_COMPONENT THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS]]] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
    ADELICGL2_RING_HOMOMORPHISM_EVAL) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`; `z:rswb_fa`]
    RSO_INTEGRAL_FINITE_ADELES_COMPONENT) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:num->A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `q:A`] RSWB_FAM_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers (k:A ring)) P`;
    `pu:num->A->bool`;
    `ideal_generated (adic_completion_ring (ring_of_integers (k:A ring)) P)
      (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P)`]
   DVR_IDEAL_GENERATED_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers (k:A ring)) P`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
    `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) P)
      {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}`;
    `pu:num->A->bool`; `(fq:rswb_fa) P`] DVR_FRACTION_UNIT_POW_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->A->bool` (X_CHOOSE_THEN `n:num`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[RSWB_INT_NEG1; INT_EQ_NEG2; INT_OF_NUM_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
  UNDISCH_THEN `1 = n` (SUBST_ALL_TAC o SYM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_SIMP_TAC[RING_POW_1] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) P)
      {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}
      e IN
    ring_carrier
     (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
    ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) P)
      {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}
      z0 IN
    ring_carrier
     (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
    ring_inv (fraction_ring(adic_completion_ring (ring_of_integers k) P))
     (ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) P)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}
       pu) IN
    ring_carrier
     (fraction_ring(adic_completion_ring (ring_of_integers k) P))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (fraction_ring(adic_completion_ring (ring_of_integers k) P))
     (ring_div (fraction_ring(adic_completion_ring (ring_of_integers k) P))
       (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
         {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}
         e)
       (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
         {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}
         pu))
     (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}
       z0) =
    ring_div (fraction_ring(adic_completion_ring (ring_of_integers k) P))
     (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}
       (ring_mul (adic_completion_ring (ring_of_integers (k:A ring)) P)
                 e z0))
     (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}
       pu)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    REWRITE_TAC[ring_div] THEN
    RSWB_RING_TAC
     `ring_mul r (ring_mul r a i) b = ring_mul r (ring_mul r a b) (i:B)`;
    USE_THEN "triv" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL]]);;

(* At a prime P that does not contain the different, the local character is  *)
(* not 1 on the fractions y / pu, y in the completion ring.                  *)

let RSWB_CHARACTER_NONTRIVIAL = prove
 (`!(k:A ring) P pu.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ~(number_field_different (subfield_generated k {},k) I SUBSET P) /\
        ring_irreducible (adic_completion_ring (ring_of_integers k) P) pu
        ==> ?y. y IN ring_carrier
                      (adic_completion_ring (ring_of_integers k) P) /\
                ~(standard_local_character k P
                   (ring_div
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) P))
                     (ring_fractionate
                       (adic_completion_ring (ring_of_integers k) P)
                       {a | ring_regular
                             (adic_completion_ring (ring_of_integers k) P) a}
                       y)
                     (ring_fractionate
                       (adic_completion_ring (ring_of_integers k) P)
                       {a | ring_regular
                             (adic_completion_ring (ring_of_integers k) P) a}
                       pu)) = Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
  MP_TAC(ISPECL [`k:A ring`; `{P:A->bool}`; `\Q:A->bool. -- &1:int`]
    NUMBER_FIELD_VALUATION_APPROXIMATION) THEN
  ASM_REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `pu:num->A->bool`; `q:A`]
    RSWB_CHARACTER_TRIVIAL_CODIFFERENT) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSWB_GLOBAL_FACTS) THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`]
    NUMBER_FIELD_CODIFFERENT_DIFFERENT) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
               RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  UNDISCH_TAC
   `~(number_field_different (subfield_generated (k:A ring) {},k) I SUBSET
      P)` THEN
  REWRITE_TAC[SUBSET; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(d:A) IN number_field_different (subfield_generated k {},k) I` THEN
    SIMP_TAC[number_field_different; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k /\ ~(d = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_0 (k:A ring) IN P)` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
      IN_RING_IDEAL_0) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `q:A`; `d:A`]
    NUMBER_FIELD_VALUATION_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_mul k q (d:A)`]
    NUMBER_FIELD_VALUATION_INTEGRAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `d:A`]
    NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MP_TAC(SPEC `P:A->bool` th2) THEN MP_TAC th1)) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* The main statement.                                                       *)

let RS_STANDARD_CHARACTER_UNRAMIFIED = prove
 (`!(k:A ring) P.
        number_field k /\
        (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        ~(number_field_different (subfield_generated k {},k) I SUBSET P)
        ==> (!y. y IN ring_carrier
                       (adic_completion_ring (ring_of_integers k) P)
                 ==> standard_adelic_character k
                      (ring_0(infinite_adele_ring k),
                       finite_adele_splice (ring_of_integers k) P
                        (ring_0(finite_adele_ring(ring_of_integers k)))
                        (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) P)
                          {a | ring_regular
                                (adic_completion_ring (ring_of_integers k) P)
                                a}
                          y)) = Cx(&1)) /\
            (!pu. ring_irreducible
                   (adic_completion_ring (ring_of_integers k) P) pu
                  ==> ?y. y IN ring_carrier
                                (adic_completion_ring (ring_of_integers k)
                                                      P) /\
                          ~(standard_adelic_character k
                             (ring_0(infinite_adele_ring k),
                              finite_adele_splice (ring_of_integers k) P
                               (ring_0(finite_adele_ring
                                        (ring_of_integers k)))
                               (ring_div
                                 (fraction_ring
                                   (adic_completion_ring
                                     (ring_of_integers k) P))
                                 (ring_fractionate
                                   (adic_completion_ring
                                     (ring_of_integers k) P)
                                   {a | ring_regular
                                         (adic_completion_ring
                                           (ring_of_integers k) P) a}
                                   y)
                                 (ring_fractionate
                                   (adic_completion_ring
                                     (ring_of_integers k) P)
                                   {a | ring_regular
                                         (adic_completion_ring
                                           (ring_of_integers k) P) a}
                                   pu))) = Cx(&1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[RSWB_CHARACTER_SPLICE] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:num->A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC STANDARD_LOCAL_CHARACTER_EQ_ONE_OF_INTEGRAL THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `pu:num->A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC RSWB_CHARACTER_NONTRIVIAL THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The Whittaker function of a member under the Hecke operator and under the *)
(* scalar matrix at a prime outside the level.                               *)
(* ========================================================================= *)

(* The embedded local matrices lie in GL2 of the adeles.                     *)

let RSWB_EMBED_IN_GL = prove
 (`!(k:A ring) P (m:rswb_lf^2^2).
        m IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        ==> finite_gl_embedding k
             (local_gl_embedding (ring_of_integers k) P m) IN
            group_carrier(general_linear_group(adele_ring k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSO_EMBED_HOM) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `m:rswb_lf^2^2` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[]);;

(* The image of an irreducible element pu of the completion ring in the      *)
(* fraction field is a unit, and the matrices [1 0; 0 pu], [pu 0; 0 pu] and  *)
(* [pu e; 0 1] are invertible.                                               *)

let RSWB_LOCAL_MATRICES = prove
 (`!(k:A ring) P pu.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ring_irreducible (adic_completion_ring (ring_of_integers k) P) pu
        ==> ring_unit
             (fraction_ring(adic_completion_ring (ring_of_integers k) P))
             (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) P) a} pu) /\
            ring_mat2
             (ring_1(fraction_ring
               (adic_completion_ring (ring_of_integers k) P)))
             (ring_0(fraction_ring
               (adic_completion_ring (ring_of_integers k) P)))
             (ring_0(fraction_ring
               (adic_completion_ring (ring_of_integers k) P)))
             (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) P) a} pu) IN
            group_carrier(general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
            ring_mat2
             (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) P) a} pu)
             (ring_0(fraction_ring
               (adic_completion_ring (ring_of_integers k) P)))
             (ring_0(fraction_ring
               (adic_completion_ring (ring_of_integers k) P)))
             (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) P) a} pu) IN
            group_carrier(general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
            (!e. e IN ring_carrier
                       (adic_completion_ring (ring_of_integers k) P)
                 ==> ring_mat2
                      (ring_fractionate
                        (adic_completion_ring (ring_of_integers k) P)
                        {a | ring_regular
                              (adic_completion_ring (ring_of_integers k) P) a}
                        pu)
                      (ring_fractionate
                        (adic_completion_ring (ring_of_integers k) P)
                        {a | ring_regular
                              (adic_completion_ring (ring_of_integers k) P) a}
                        e)
                      (ring_0(fraction_ring
                        (adic_completion_ring (ring_of_integers k) P)))
                      (ring_1(fraction_ring
                        (adic_completion_ring (ring_of_integers k) P))) IN
                     group_carrier(general_linear_group
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) P))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSWB_LOCAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o el 2 o CONJUNCTS o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
     (ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) P)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}
       pu)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; ring_irreducible]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1; RING_0] THEN
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* The Hecke relation with explicit representatives for the Whittaker        *)
(* function: RS_MEMBER_HECKE_EXPLICIT under the integral.                    *)

let RSWB_WHITTAKER_HECKE = prove
 (`!(k:A ring) s0 xc U s chis N a b chi ac f P pu c (gx:rswb_ad^2^2).
        number_field k /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis ((N,a,b),chi,ac) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s) /\
        ring_irreducible (adic_completion_ring (ring_of_integers k) P) pu /\
        c SUBSET ring_carrier(adic_completion_ring (ring_of_integers k) P) /\
        (!y. y IN ring_carrier(adic_completion_ring (ring_of_integers k) P)
             ==> ?!e. e IN c /\
                      ring_divides
                       (adic_completion_ring (ring_of_integers k) P) pu
                       (ring_sub (adic_completion_ring (ring_of_integers k) P)
                                 y e)) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> vsum c
             (\e. cbd_whittaker k f
                   (ring_matrix_mul (adele_ring k) gx
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) P
                         (ring_mat2
                           (ring_fractionate
                             (adic_completion_ring (ring_of_integers k) P)
                             {t | ring_regular
                                   (adic_completion_ring
                                     (ring_of_integers k) P) t}
                             pu)
                           (ring_fractionate
                             (adic_completion_ring (ring_of_integers k) P)
                             {t | ring_regular
                                   (adic_completion_ring
                                     (ring_of_integers k) P) t}
                             e)
                           (ring_0(fraction_ring
                             (adic_completion_ring (ring_of_integers k) P)))
                           (ring_1(fraction_ring
                             (adic_completion_ring
                               (ring_of_integers k) P)))))))) +
            cbd_whittaker k f
             (ring_matrix_mul (adele_ring k) gx
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) P
                   (ring_mat2
                     (ring_1(fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)))
                     (ring_0(fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)))
                     (ring_0(fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)))
                     (ring_fractionate
                       (adic_completion_ring (ring_of_integers k) P)
                       {t | ring_regular
                             (adic_completion_ring (ring_of_integers k) P) t}
                       pu))))) =
            a P * cbd_whittaker k f gx`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["nf"; "lev"; "mem"; "pr"; "pn"; "ps"; "irr"; "cs"; "rep"; "gx"]
         (CONJUNCTS th))) THEN
  USE_THEN "mem" (STRIP_ASSUME_TAC o MATCH_MP RSO_MEMBER_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `pu:num->A->bool`]
    RSWB_LOCAL_MATRICES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
    (ASSUME_TAC o MATCH_MP RSWB_EMBED_IN_GL)
    (LABEL_TAC "de" o CONJUNCT2))) THEN
  SUBGOAL_THEN
   `!e. e IN c
        ==> finite_gl_embedding (k:A ring)
             (local_gl_embedding (ring_of_integers k) P
               (ring_mat2
                 (ring_fractionate
                   (adic_completion_ring (ring_of_integers k) P)
                   {t | ring_regular
                         (adic_completion_ring (ring_of_integers k) P) t}
                   pu)
                 (ring_fractionate
                   (adic_completion_ring (ring_of_integers k) P)
                   {t | ring_regular
                         (adic_completion_ring (ring_of_integers k) P) t}
                   e)
                 (ring_0(fraction_ring
                   (adic_completion_ring (ring_of_integers k) P)))
                 (ring_1(fraction_ring
                   (adic_completion_ring (ring_of_integers k) P))))) IN
            group_carrier(general_linear_group(adele_ring k))`
  (LABEL_TAC "ee") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RSWB_EMBED_IN_GL THEN
    USE_THEN "de" MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:(num->A->bool)->bool) HAS_SIZE
    ideal_norm (ring_of_integers (k:A ring)) P /\
    !gy:rswb_ad^2^2.
        gy IN group_carrier(general_linear_group(adele_ring k))
        ==> vsum c
             (\e. f(ring_matrix_mul (adele_ring k) gy
                    (finite_gl_embedding k
                      (local_gl_embedding (ring_of_integers k) P
                        (ring_mat2
                          (ring_fractionate
                            (adic_completion_ring (ring_of_integers k) P)
                            {t | ring_regular
                                  (adic_completion_ring
                                    (ring_of_integers k) P) t}
                            pu)
                          (ring_fractionate
                            (adic_completion_ring (ring_of_integers k) P)
                            {t | ring_regular
                                  (adic_completion_ring
                                    (ring_of_integers k) P) t}
                            e)
                          (ring_0(fraction_ring
                            (adic_completion_ring (ring_of_integers k) P)))
                          (ring_1(fraction_ring
                            (adic_completion_ring
                              (ring_of_integers k) P)))))))) +
            f(ring_matrix_mul (adele_ring k) gy
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) P
                   (ring_mat2
                     (ring_1(fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)))
                     (ring_0(fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)))
                     (ring_0(fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)))
                     (ring_fractionate
                       (adic_completion_ring (ring_of_integers k) P)
                       {t | ring_regular
                             (adic_completion_ring (ring_of_integers k) P) t}
                       pu))))) =
            a P * f gy`
  (CONJUNCTS_THEN2 (LABEL_TAC "sz") (LABEL_TAC "hk")) THENL
   [CONJ_TAC THENL
     [RSWB_INST_TAC
       ["k"; "s0"; "xc"; "U"; "s"; "chis"; "N"; "a"; "b"; "chi"; "ac"; "f";
        "P"; "pu"; "c"; "gx"] RS_MEMBER_HECKE_EXPLICIT MP_TAC THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      X_GEN_TAC `gy:rswb_ad^2^2` THEN DISCH_TAC THEN
      RSWB_INST_TAC
       ["k"; "s0"; "xc"; "U"; "s"; "chis"; "N"; "a"; "b"; "chi"; "ac"; "f";
        "P"; "pu"; "c"; "gy"] RS_MEMBER_HECKE_EXPLICIT MP_TAC THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "sz" (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[HAS_SIZE]) THEN
  REWRITE_TAC[cbd_whittaker; whittaker_coefficient] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_VSUM_ADD_EQ_LMUL THEN REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(a /\ b /\ c) /\ d ==> a /\ b /\ c /\ d`) THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RSWA_BOX_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RSWA_INTEGRAND_CONTINUOUS THEN
    ASM_SIMP_TAC[RING_1; THWH_GL2_FACTS];
    ALL_TAC] THEN
  X_GEN_TAC `x:rswb_ad` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:rswb_ad) IN ring_carrier(adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RSWA_BOX_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!em:rswb_ad^2^2.
        em IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_mul (adele_ring (k:A ring))
              (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                         (ring_1(adele_ring k)))
              (ring_matrix_mul (adele_ring k) gx em) =
            ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k)
                (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                           (ring_1(adele_ring k))) gx) em`
  (LABEL_TAC "assoc") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
    ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1;
                 GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
  USE_THEN "hk" (MP_TAC o SPEC
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                 (ring_1(adele_ring k))) (gx:rswb_ad^2^2)`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[THWH_UNIPOTENT_FACTS]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[COMPLEX_ADD_RDISTRIB] THEN BINOP_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP VSUM_COMPLEX_RMUL th)]) THEN
    MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `e:num->A->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "assoc" MATCH_MP_TAC THEN USE_THEN "ee" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "assoc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The Whittaker function under the scalar matrix of the determinant of the  *)
(* Hecke generator at a prime outside the level: the last clause of a        *)
(* member (RSO_MEMBER_HECKE) under the integral.                             *)

let RSWB_WHITTAKER_SCALAR = prove
 (`!(k:A ring) s0 xc U s chis N a b chi ac f P (gx:rswb_ad^2^2).
        number_field k /\
        f IN cbd_class_space k s0 xc U s chis ((N,a,b),chi,ac) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_whittaker k f
             (ring_matrix_mul (adele_ring k)
               (ring_matrix_scalar (adele_ring k)
                 (ring_matrix_det (adele_ring k) (hecke_generator k P)))
               gx) =
            inv(Cx(&(ideal_norm (ring_of_integers k) P))) * b P *
            cbd_whittaker k f gx`,
  REPEAT STRIP_TAC THEN
  RSWB_INST_TAC
   ["k"; "s0"; "xc"; "U"; "s"; "chis"; "N"; "a"; "b"; "chi"; "ac"; "f"; "P"]
   RSO_MEMBER_HECKE MP_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sc" o CONJUNCT2) THEN
  ABBREV_TAC
   `v:rswb_ad = ring_matrix_det (adele_ring (k:A ring))
                  (hecke_generator k P)` THEN
  SUBGOAL_THEN `(v:rswb_ad) IN ring_carrier(adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[RING_MATRIX_DET]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GENERAL_LINEAR_GROUP_IMP_RING_MATRIX) THEN
  REWRITE_TAC[cbd_whittaker; whittaker_coefficient] THEN
  REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  MATCH_MP_TAC RSO_INTEGRAL_EQ_ON THEN X_GEN_TAC `x:rswb_ad` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:rswb_ad) IN ring_carrier(adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RSWA_BOX_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                 (ring_1(adele_ring k)))
      (ring_matrix_mul (adele_ring k)
        (ring_matrix_scalar (adele_ring k) v) (gx:rswb_ad^2^2)) =
    ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) v)
      (ring_matrix_mul (adele_ring k)
        (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                   (ring_1(adele_ring k))) gx)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MAT2; RING_0; RING_1;
                 RING_MATRIX_SCALAR] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
    ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_0; RING_1];
    ALL_TAC] THEN
  USE_THEN "sc" (fun th ->
    ASM_SIMP_TAC[th; THWH_UNIPOTENT_FACTS; COMPLEX_MUL_ASSOC]));;

(* ========================================================================= *)
(* The embedded local matrices written out; the local character at P is      *)
(* additive.                                                                 *)
(* ========================================================================= *)

(* The embedding at P of a 2 x 2 matrix, entry by entry.                     *)

let RSWB_EMBED_MAT2 = prove
 (`!(k:A ring) P (a:rswb_lf) b c d.
        finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) P (ring_mat2 a b c d)) =
        ring_mat2
         (ring_1(infinite_adele_ring k),
          finite_adele_splice (ring_of_integers k) P
           (ring_1(finite_adele_ring(ring_of_integers k))) a)
         (ring_0(infinite_adele_ring k),
          finite_adele_splice (ring_of_integers k) P
           (ring_0(finite_adele_ring(ring_of_integers k))) b)
         (ring_0(infinite_adele_ring k),
          finite_adele_splice (ring_of_integers k) P
           (ring_0(finite_adele_ring(ring_of_integers k))) c)
         (ring_1(infinite_adele_ring k),
          finite_adele_splice (ring_of_integers k) P
           (ring_1(finite_adele_ring(ring_of_integers k))) d)`,
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; finite_gl_embedding;
           local_gl_embedding; ring_mat2; ARITH]);;

(* Replacing the component at P of 0 by 0 and of 1 by 1 changes nothing.     *)

let RSWB_SPLICE_ID = prove
 (`(!(r:A ring) P.
        finite_adele_splice r P (ring_0(finite_adele_ring r))
         (ring_0(fraction_ring(adic_completion_ring r P))) =
        ring_0(finite_adele_ring r)) /\
   (!(r:A ring) P.
        finite_adele_splice r P (ring_1(finite_adele_ring r))
         (ring_1(fraction_ring(adic_completion_ring r P))) =
        ring_1(finite_adele_ring r))`,
  REWRITE_TAC[finite_adele_splice; FINITE_ADELE_RING;
              RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[]);;

(* The sum of two adeles with one component.                                 *)

let RSWB_SPLICE_ADD = prove
 (`!(r:A ring) P (x:rswb_lf) y.
        prime_ideal r P /\ ~(P = {ring_0 r}) /\
        x IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
        y IN ring_carrier(fraction_ring(adic_completion_ring r P))
        ==> ring_add (finite_adele_ring r)
             (finite_adele_splice r P (ring_0(finite_adele_ring r)) x)
             (finite_adele_splice r P (ring_0(finite_adele_ring r)) y) =
            finite_adele_splice r P (ring_0(finite_adele_ring r))
             (ring_add (fraction_ring(adic_completion_ring r P)) x y)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RSWB_FINITE_ADELE_EQ THEN
  EXISTS_TAC `r:A ring` THEN
  ASM_SIMP_TAC[RING_ADD; FINITE_ADELE_SPLICE_IN_CARRIER; RING_0] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `q:A->bool`]
    ADELICGL2_RING_HOMOMORPHISM_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASM_SIMP_TAC[th; FINITE_ADELE_SPLICE_IN_CARRIER; RING_0]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[FINITE_ADELE_SPLICE_COMPONENT] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO; RING_0]);;

(* The adele that is x at P and 0 elsewhere is an adele.                     *)

let RSWB_SPLICE_ADELE = prove
 (`!(k:A ring) P (x:rswb_lf).
        x IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))
        ==> (ring_0(infinite_adele_ring k),
             finite_adele_splice (ring_of_integers k) P
              (ring_0(finite_adele_ring(ring_of_integers k))) x) IN
            ring_carrier(adele_ring k)`,
  SIMP_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0;
           FINITE_ADELE_SPLICE_IN_CARRIER]);;

(* The local character at P is additive.                                     *)

let RSWB_LOCAL_CHARACTER_ADD = prove
 (`!(k:A ring) P (x:rswb_lf) y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        y IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))
        ==> standard_local_character k P
             (ring_add
               (fraction_ring(adic_completion_ring (ring_of_integers k) P))
               x y) =
            standard_local_character k P x * standard_local_character k P y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RSWB_CHARACTER_SPLICE] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `P:A->bool`; `x:rswb_lf`; `y:rswb_lf`]
   RSWB_SPLICE_ADD) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [adelic_additive_character] o CONJUNCT1 o
    MATCH_MP ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(ring_0(infinite_adele_ring (k:A ring)),
      finite_adele_splice (ring_of_integers k) P
       (ring_0(finite_adele_ring(ring_of_integers k))) (x:rswb_lf))`;
    `(ring_0(infinite_adele_ring (k:A ring)),
      finite_adele_splice (ring_of_integers k) P
       (ring_0(finite_adele_ring(ring_of_integers k))) (y:rswb_lf))`]) THEN
  ASM_SIMP_TAC[RSWB_SPLICE_ADELE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN
  SIMP_TAC[adele_ring; PROD_RING; RING_0; RING_ADD_LZERO]);;

(* ========================================================================= *)
(* The function m |-> W(f, gx * emb_P m) on GL2 of the fraction field of the *)
(* completion at P, for gx with component 1 at P: the hypotheses of LOCAL_   *)
(* WHITTAKER_UNRAMIFIED.                                                     *)
(* ========================================================================= *)

(* The law under [1 x; 0 1] on the left.                                     *)

let RSWB_LOCAL_UNIPOTENT = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb f P (gx:rswb_ad^2^2)
    (x:rswb_lf) m.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis tb /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        local_at k P gx =
        ring_matrix_1
         (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        x IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        m IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        ==> cbd_whittaker k f
             (ring_matrix_mul (adele_ring k) gx
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) P
                   (ring_matrix_mul
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) P))
                     (ring_mat2
                       (ring_1(fraction_ring
                         (adic_completion_ring (ring_of_integers k) P)))
                       x
                       (ring_0(fraction_ring
                         (adic_completion_ring (ring_of_integers k) P)))
                       (ring_1(fraction_ring
                         (adic_completion_ring (ring_of_integers k) P))))
                     m)))) =
            standard_local_character k P x *
            cbd_whittaker k f
             (ring_matrix_mul (adele_ring k) gx
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) P m)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `nx:rswb_lf^2^2 =
    ring_mat2
     (ring_1(fraction_ring
       (adic_completion_ring (ring_of_integers (k:A ring)) P)))
     x
     (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
     (ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) P)))` THEN
  SUBGOAL_THEN
   `(nx:rswb_lf^2^2) IN
    group_carrier(general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "nx" THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RSO_EMBED_MUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `nx:rswb_lf^2^2`]
    RSWB_EMBED_IN_GL) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `m:rswb_lf^2^2`]
    RSWB_EMBED_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (gx:rswb_ad^2^2)
     (ring_matrix_mul (adele_ring k)
       (finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) P (nx:rswb_lf^2^2)))
       (finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) P (m:rswb_lf^2^2)))) =
    ring_matrix_mul (adele_ring k)
     (finite_gl_embedding k (local_gl_embedding (ring_of_integers k) P nx))
     (ring_matrix_mul (adele_ring k) gx
       (finite_gl_embedding k (local_gl_embedding (ring_of_integers k) P m)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC;
                 GENERAL_LINEAR_GROUP_IMP_RING_MATRIX] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RSWB_LOCAL_TRIVIAL_COMMUTES THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_gl_embedding (k:A ring)
     (local_gl_embedding (ring_of_integers k) P (nx:rswb_lf^2^2)) =
    ring_mat2 (ring_1(adele_ring k))
     (ring_0(infinite_adele_ring k),
      finite_adele_splice (ring_of_integers k) P
       (ring_0(finite_adele_ring(ring_of_integers k))) (x:rswb_lf))
     (ring_0(adele_ring k)) (ring_1(adele_ring k))`
  SUBST1_TAC THENL
   [EXPAND_TAC "nx" THEN
    REWRITE_TAC[RSWB_EMBED_MAT2; RSWB_SPLICE_ID; adele_ring; PROD_RING];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM RSWB_CHARACTER_SPLICE] THEN
  RSWB_INST_TAC
   ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"; "f"]
   RS_WHITTAKER_UNIPOTENT MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RSWB_SPLICE_ADELE; THWH_GL2_FACTS]);;

(* The right invariance under GL2 of the completion ring, at a prime         *)
(* outside the level.                                                        *)

let RSWB_LOCAL_INVARIANT = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb f P (gx:rswb_ad^2^2)
    (m:rswb_lf^2^2) y.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis tb /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s) /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        m IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
        y IN group_carrier(general_linear_group
              (adic_completion_ring (ring_of_integers k) P))
        ==> cbd_whittaker k f
             (ring_matrix_mul (adele_ring k) gx
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) P
                   (ring_matrix_mul
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) P))
                     m
                     (ring_matrix_map
                       (ring_fractionate
                         (adic_completion_ring (ring_of_integers k) P)
                         {a | ring_regular
                               (adic_completion_ring (ring_of_integers k) P)
                               a})
                       y))))) =
            cbd_whittaker k f
             (ring_matrix_mul (adele_ring k) gx
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) P m)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSWB_LOCAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `my:rswb_lf^2^2 =
    ring_matrix_map
     (ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) P)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a})
     (y:(num->A->bool)^2^2)` THEN
  SUBGOAL_THEN
   `(my:rswb_lf^2^2) IN
    group_carrier(general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P))) /\
    my IN local_integral_set k P`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "my" THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
      EXISTS_TAC `adic_completion_ring (ring_of_integers (k:A ring)) P` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_gl_embedding (k:A ring)
     (local_gl_embedding (ring_of_integers k) P (my:rswb_lf^2^2)) IN U`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RSO_LEVEL_EMBED THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RSO_EMBED_MUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `my:rswb_lf^2^2`]
    RSWB_EMBED_IN_GL) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `m:rswb_lf^2^2`]
    RSWB_EMBED_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC;
               GENERAL_LINEAR_GROUP_IMP_RING_MATRIX] THEN
  RSWB_INST_TAC
   ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"; "f"]
   RS_WHITTAKER_INVARIANT MATCH_MP_TAC THEN
  ASM_SIMP_TAC[THWH_GL2_FACTS]);;

(* The Hecke relation, in the form of LOCAL_WHITTAKER_UNRAMIFIED.            *)

let RSWB_LOCAL_HECKE = prove
 (`!(k:A ring) s0 xc U s chis N a b chi ac f P pu c (gx:rswb_ad^2^2)
    (m:rswb_lf^2^2).
        number_field k /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis ((N,a,b),chi,ac) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s) /\
        ring_irreducible (adic_completion_ring (ring_of_integers k) P) pu /\
        c SUBSET ring_carrier(adic_completion_ring (ring_of_integers k) P) /\
        (!y. y IN ring_carrier(adic_completion_ring (ring_of_integers k) P)
             ==> ?!e. e IN c /\
                      ring_divides
                       (adic_completion_ring (ring_of_integers k) P) pu
                       (ring_sub (adic_completion_ring (ring_of_integers k) P)
                                 y e)) /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        m IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        ==> cbd_whittaker k f
             (ring_matrix_mul (adele_ring k) gx
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) P
                   (ring_matrix_mul
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) P))
                     m
                     (ring_mat2
                       (ring_1(fraction_ring
                         (adic_completion_ring (ring_of_integers k) P)))
                       (ring_0(fraction_ring
                         (adic_completion_ring (ring_of_integers k) P)))
                       (ring_0(fraction_ring
                         (adic_completion_ring (ring_of_integers k) P)))
                       (ring_fractionate
                         (adic_completion_ring (ring_of_integers k) P)
                         {t | ring_regular
                               (adic_completion_ring (ring_of_integers k) P)
                               t}
                         pu)))))) +
            vsum c
             (\y. cbd_whittaker k f
                   (ring_matrix_mul (adele_ring k) gx
                     (finite_gl_embedding k
                       (local_gl_embedding (ring_of_integers k) P
                         (ring_matrix_mul
                           (fraction_ring
                             (adic_completion_ring (ring_of_integers k) P))
                           m
                           (ring_mat2
                             (ring_fractionate
                               (adic_completion_ring (ring_of_integers k) P)
                               {t | ring_regular
                                     (adic_completion_ring
                                       (ring_of_integers k) P) t}
                               pu)
                             (ring_fractionate
                               (adic_completion_ring (ring_of_integers k) P)
                               {t | ring_regular
                                     (adic_completion_ring
                                       (ring_of_integers k) P) t}
                               y)
                             (ring_0(fraction_ring
                               (adic_completion_ring
                                 (ring_of_integers k) P)))
                             (ring_1(fraction_ring
                               (adic_completion_ring
                                 (ring_of_integers k) P))))))))) =
            a P *
            cbd_whittaker k f
             (ring_matrix_mul (adele_ring k) gx
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) P m)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["nf"; "lev"; "mem"; "pr"; "pn"; "ps"; "irr"; "cs"; "rep"; "gx";
          "m"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `pu:num->A->bool`]
    RSWB_LOCAL_MATRICES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "de" o CONJUNCT2))) THEN
  USE_THEN "m" (ASSUME_TAC o MATCH_MP RSWB_EMBED_IN_GL) THEN
  SUBGOAL_THEN
   `!d:rswb_lf^2^2.
        d IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        ==> ring_matrix_mul (adele_ring (k:A ring)) (gx:rswb_ad^2^2)
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P
                 (ring_matrix_mul
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) P)) m d))) =
            ring_matrix_mul (adele_ring k)
             (ring_matrix_mul (adele_ring k) gx
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) P m)))
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P d))`
  (LABEL_TAC "split") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RSO_EMBED_MUL] THEN
    MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX; RSWB_EMBED_IN_GL];
    ALL_TAC] THEN
  RSWB_INST_TAC
   ["k"; "s0"; "xc"; "U"; "s"; "chis"; "N"; "a"; "b"; "chi"; "ac"; "f"; "P";
    "pu"; "c"] RSWB_WHITTAKER_HECKE
   (MP_TAC o SPEC
     `ring_matrix_mul (adele_ring (k:A ring)) (gx:rswb_ad^2^2)
       (finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) P (m:rswb_lf^2^2)))`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[THWH_GL2_FACTS]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  GEN_REWRITE_TAC LAND_CONV [COMPLEX_ADD_SYM] THEN BINOP_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:num->A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN USE_THEN "split" MATCH_MP_TAC THEN
    USE_THEN "de" MATCH_MP_TAC THEN ASM SET_TAC[];
    AP_TERM_TAC THEN USE_THEN "split" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The law of the scalar matrix of an irreducible element pu: pu is the      *)
(* image of a global uniformizer times a unit e of the completion ring; the  *)
(* scalar matrix of e is absorbed by the right invariance, and the scalar    *)
(* matrix of the uniformizer is the scalar matrix of the determinant of      *)
(* hecke_generator k P.                                                      *)

let RSWB_LOCAL_SCALAR = prove
 (`!(k:A ring) alpha beta s0 xc U s chis N a b chi ac f P pu
    (gx:rswb_ad^2^2) (m:rswb_lf^2^2).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis ((N,a,b),chi,ac) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s) /\
        ring_irreducible (adic_completion_ring (ring_of_integers k) P) pu /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        local_at k P gx =
        ring_matrix_1
         (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        m IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        ==> cbd_whittaker k f
             (ring_matrix_mul (adele_ring k) gx
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) P
                   (ring_matrix_mul
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) P))
                     (ring_matrix_scalar
                       (fraction_ring
                         (adic_completion_ring (ring_of_integers k) P))
                       (ring_fractionate
                         (adic_completion_ring (ring_of_integers k) P)
                         {t | ring_regular
                               (adic_completion_ring (ring_of_integers k) P)
                               t}
                         pu))
                     m)))) =
            inv(Cx(&(ideal_norm (ring_of_integers k) P))) * b P *
            cbd_whittaker k f
             (ring_matrix_mul (adele_ring k) gx
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) P m)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["nf"; "sl"; "hc"; "lev"; "mem"; "pr"; "pn"; "ps"; "irr"; "gx";
          "loc"; "m"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSWB_LOCAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  USE_THEN "nf" (ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`; `u:A`]
    DEDEKIND_ADIC_COMPLETION_UNIFORMIZER_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers (k:A ring)) P`;
    `adic_completion_ring_map (ring_of_integers (k:A ring)) P u`;
    `pu:num->A->bool`] DVR_IRREDUCIBLE_ASSOCIATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->A->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `P:A->bool`;
    `adic_completion_ring_map (ring_of_integers (k:A ring)) P u`]
   RSWB_LOCAL_MATRICES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
     (ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) P)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}
       e)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `adic_completion_ring (ring_of_integers (k:A ring)) P` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  ABBREV_TAC
   `hu:rswb_lf =
    ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) P)
     {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}
     (adic_completion_ring_map (ring_of_integers k) P u)` THEN
  ABBREV_TAC
   `he:rswb_lf =
    ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) P)
     {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}
     e` THEN
  SUBGOAL_THEN
   `(hu:rswb_lf) IN ring_carrier
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)) /\
    (he:rswb_lf) IN ring_carrier
      (fraction_ring(adic_completion_ring (ring_of_integers k) P))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  USE_THEN "m"
   (ASSUME_TAC o MATCH_MP GENERAL_LINEAR_GROUP_IMP_RING_MATRIX) THEN
  SUBGOAL_THEN
   `ring_matrix_mul
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P))
     (ring_matrix_scalar
       (fraction_ring(adic_completion_ring (ring_of_integers k) P))
       (ring_mul (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                 hu he))
     (m:rswb_lf^2^2) =
    ring_matrix_mul
     (fraction_ring(adic_completion_ring (ring_of_integers k) P))
     (ring_matrix_mul
       (fraction_ring(adic_completion_ring (ring_of_integers k) P))
       (ring_matrix_scalar
         (fraction_ring(adic_completion_ring (ring_of_integers k) P)) hu)
       m)
     (ring_matrix_map
       (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
         {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a})
       (ring_matrix_scalar
         (adic_completion_ring (ring_of_integers k) P) e:(num->A->bool)^2^2))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR th]) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GSYM RING_MATRIX_SCALAR_MUL] THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_scalar
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P))
      hu:rswb_lf^2^2) IN
    group_carrier(general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
    (ring_matrix_scalar
      (adic_completion_ring (ring_of_integers (k:A ring)) P)
      e:(num->A->bool)^2^2) IN
    group_carrier(general_linear_group
     (adic_completion_ring (ring_of_integers k) P))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  USE_THEN "mem" (fun mth -> RSWB_INST_TAC
   ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"]
   RSWB_LOCAL_INVARIANT (fun th -> MP_TAC(ISPECL
     [rand(rand(concl mth));
      `f:rswb_ad^2^2->complex`; `P:A->bool`; `gx:rswb_ad^2^2`;
      `ring_matrix_mul
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P))
        (ring_matrix_scalar
          (fraction_ring(adic_completion_ring (ring_of_integers k) P)) hu)
        (m:rswb_lf^2^2)`;
      `ring_matrix_scalar
        (adic_completion_ring (ring_of_integers (k:A ring)) P)
        e:(num->A->bool)^2^2`] th))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[THWH_GL2_FACTS]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RSO_EMBED_MUL] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `P:A->bool`;
    `ring_matrix_scalar
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P))
      (hu:rswb_lf):rswb_lf^2^2`] RSWB_EMBED_IN_GL) THEN
  USE_THEN "m" (MP_TAC o MATCH_MP RSWB_EMBED_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (gx:rswb_ad^2^2)
     (ring_matrix_mul (adele_ring k)
       (finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) P
           (ring_matrix_scalar
             (fraction_ring(adic_completion_ring (ring_of_integers k) P))
             (hu:rswb_lf))))
       (finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) P (m:rswb_lf^2^2)))) =
    ring_matrix_mul (adele_ring k)
     (ring_matrix_scalar (adele_ring k)
       (ring_matrix_det (adele_ring k) (hecke_generator k P)))
     (ring_matrix_mul (adele_ring k) gx
       (finite_gl_embedding k (local_gl_embedding (ring_of_integers k) P m)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `P:A->bool`;
      `ring_mat2 (hu:rswb_lf)
        (ring_0(fraction_ring
          (adic_completion_ring (ring_of_integers (k:A ring)) P)))
        (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        (ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) P)))`]
     RSO_EMBED_SCALAR_DET) THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAG] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC;
                 GENERAL_LINEAR_GROUP_IMP_RING_MATRIX] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RSWB_LOCAL_TRIVIAL_COMMUTES THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RSWB_INST_TAC
   ["k"; "s0"; "xc"; "U"; "s"; "chis"; "N"; "a"; "b"; "chi"; "ac"; "f"; "P"]
   RSWB_WHITTAKER_SCALAR MATCH_MP_TAC THEN
  ASM_SIMP_TAC[THWH_GL2_FACTS]);;

(* ========================================================================= *)
(* RS_WHITTAKER_UNRAMIFIED.                                                  *)
(* ========================================================================= *)

let RS_WHITTAKER_UNRAMIFIED = prove
 (`!(k:A ring) alpha beta s0 xc U s chis N a b chi ac f P pu eu
    (gx:rswb_ad^2^2) (hs:num->complex) (m:num).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis ((N,a,b),chi,ac) /\
        (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        ~(P IN s) /\
        ~(number_field_different (subfield_generated k {},k) I SUBSET P) /\
        ring_irreducible (adic_completion_ring (ring_of_integers k) P) pu /\
        ring_unit (adic_completion_ring (ring_of_integers k) P) eu /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        local_at k P gx =
        group_id(general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
        hs 0 = Cx(&1) /\ hs 1 = a P /\
        (!n. hs(n + 2) = a P * hs(n + 1) - b P * hs n)
        ==> cbd_whittaker k f
             (ring_matrix_mul (adele_ring k) gx
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) P
                   (ring_mat2
                     (ring_fractionate
                       (adic_completion_ring (ring_of_integers k) P)
                       {a | ring_regular
                             (adic_completion_ring (ring_of_integers k) P) a}
                       (ring_mul (adic_completion_ring (ring_of_integers k) P)
                         (ring_pow
                           (adic_completion_ring (ring_of_integers k) P)
                           pu m)
                         eu))
                     (ring_0(fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)))
                     (ring_0(fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)))
                     (ring_1(fraction_ring
                       (adic_completion_ring (ring_of_integers k) P))))))) =
            hs m / Cx(&(ideal_norm (ring_of_integers k) P) pow m) *
            cbd_whittaker k f gx /\
            (~(m = 0)
             ==> cbd_whittaker k f
                  (ring_matrix_mul (adele_ring k) gx
                    (finite_gl_embedding k
                      (local_gl_embedding (ring_of_integers k) P
                        (ring_mat2
                          (ring_div
                            (fraction_ring
                              (adic_completion_ring (ring_of_integers k) P))
                            (ring_fractionate
                              (adic_completion_ring (ring_of_integers k) P)
                              {a | ring_regular
                                    (adic_completion_ring
                                      (ring_of_integers k) P) a}
                              eu)
                            (ring_fractionate
                              (adic_completion_ring (ring_of_integers k) P)
                              {a | ring_regular
                                    (adic_completion_ring
                                      (ring_of_integers k) P) a}
                              (ring_pow
                                (adic_completion_ring (ring_of_integers k) P)
                                pu m)))
                          (ring_0(fraction_ring
                            (adic_completion_ring (ring_of_integers k) P)))
                          (ring_0(fraction_ring
                            (adic_completion_ring (ring_of_integers k) P)))
                          (ring_1(fraction_ring
                            (adic_completion_ring
                              (ring_of_integers k) P))))))) =
                 Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RSO_GL_ID] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["nf"; "sl"; "hc"; "lev"; "mem"; "pr"; "pn"; "ps"; "nd"; "irr";
          "eu"; "gx"; "loc"; "h0"; "h1"; "hr"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSWB_LOCAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "irr" (ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  USE_THEN "gx"
   (ASSUME_TAC o MATCH_MP GENERAL_LINEAR_GROUP_IMP_RING_MATRIX) THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers (k:A ring)) P`;
    `ideal_generated (adic_completion_ring (ring_of_integers (k:A ring)) P)
                     {pu}`] RING_IDEAL_COSET_REPS) THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_SING;
               IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->A->bool)->bool`
    (CONJUNCTS_THEN2 (LABEL_TAC "cs") (LABEL_TAC "rep"))) THEN
  RSWB_INST_TAC
   ["k"; "s0"; "xc"; "U"; "s"; "chis"; "N"; "a"; "b"; "chi"; "ac"; "f"; "P";
    "pu"; "c"; "gx"] RS_MEMBER_HECKE_EXPLICIT MP_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers (k:A ring)) P`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
    `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) P)
      {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}`;
    `pu:num->A->bool`; `c:(num->A->bool)->bool`;
    `standard_local_character (k:A ring) P`;
    `\m:rswb_lf^2^2.
        cbd_whittaker (k:A ring) f
         (ring_matrix_mul (adele_ring k) (gx:rswb_ad^2^2)
           (finite_gl_embedding k
             (local_gl_embedding (ring_of_integers k) P m)))`;
    `(a:(A->bool)->complex) P`; `(b:(A->bool)->complex) P`;
    `hs:num->complex`] LOCAL_WHITTAKER_UNRAMIFIED) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RSWB_LOCAL_CHARACTER_ADD THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC STANDARD_LOCAL_CHARACTER_EQ_ONE_OF_INTEGRAL THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RSWB_CHARACTER_NONTRIVIAL THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      RSWB_MEMBER_INST_TAC
       ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"]
       RSWB_LOCAL_UNIPOTENT MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      RSWB_MEMBER_INST_TAC
       ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"]
       RSWB_LOCAL_INVARIANT MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      RSWB_INST_TAC
       ["k"; "s0"; "xc"; "U"; "s"; "chis"; "N"; "a"; "b"; "chi"; "ac"; "f";
        "P"; "pu"; "c"; "gx"] RSWB_LOCAL_HECKE MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `m1:rswb_lf^2^2` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM RING_MATRIX_SCALAR_EQ_MAT2] THEN
      RSWB_INST_TAC
       ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "N"; "a"; "b";
        "chi"; "ac"; "f"; "P"; "pu"; "gx"; "m1"] RSWB_LOCAL_SCALAR MP_TAC THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[complex_div; COMPLEX_MUL_AC]];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`m:num`; `eu:num->A->bool`] (CONJUNCT2 th)) THEN
    MP_TAC(SPECL [`m:num`; `eu:num->A->bool`] (CONJUNCT1 th))) THEN
  ASM_SIMP_TAC[RSO_EMBED_ID; RING_MATRIX_MUL_RID; CX_POW] THEN
  SIMP_TAC[]);;

(* ========================================================================= *)
(* Ideles: components, quotients, the idele with one component, diagonal     *)
(* matrices.                                                                 *)
(* ========================================================================= *)

(* The component at P of the finite part, and the infinite part, as ring     *)
(* homomorphisms on the adeles.                                              *)

let RSWB_ADELE_COMPONENT_HOM = prove
 (`!(k:A ring) P.
        ring_homomorphism (adele_ring k,infinite_adele_ring k) FST /\
        (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
         ==> ring_homomorphism
              (adele_ring k,
               fraction_ring(adic_completion_ring (ring_of_integers k) P))
              (\x. SND x P))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:rswb_ad. SND x (P:A->bool)) = (\y:rswb_fa. y P) o SND`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `finite_adele_ring(ring_of_integers (k:A ring))` THEN
  REWRITE_TAC[RING_HOMOMORPHISM_SND] THEN
  MATCH_MP_TAC ADELICGL2_RING_HOMOMORPHISM_EVAL THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

(* The parts of an idele are units.                                          *)

let RSWB_IDELE_PARTS_UNIT = prove
 (`(!(k:A ring) (t:rswb_ad).
        ring_unit (adele_ring k) t
        ==> ring_unit (infinite_adele_ring k) (FST t)) /\
   (!(k:A ring) P (t:rswb_ad).
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ring_unit (adele_ring k) t
        ==> ring_unit
             (fraction_ring(adic_completion_ring (ring_of_integers k) P))
             (SND t P))`,
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `infinite_adele_ring (k:A ring)`;
      `FST:rswb_ad->(A->complex)->complex`; `t:rswb_ad`]
     RING_UNIT_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[RSWB_ADELE_COMPONENT_HOM];
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`;
      `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
      `\x:rswb_ad. SND x (P:A->bool)`; `t:rswb_ad`]
     RING_UNIT_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RSWB_ADELE_COMPONENT_HOM]]);;

(* The valuation at P of a finite adele depends on its component at P only;  *)
(* it is 0 when the component is 1.                                          *)

let RSWB_VALUATION_COMPONENT = prove
 (`(!(r:A ring) P (x:rswb_fa) y.
        x P = y P
        ==> finite_adele_valuation r P x = finite_adele_valuation r P y) /\
   (!(k:A ring) P (x:rswb_fa).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x P = ring_1(fraction_ring
                (adic_completion_ring (ring_of_integers k) P))
        ==> finite_adele_valuation (ring_of_integers k) P x = &0)`,
  CONJ_TAC THENL [SIMP_TAC[finite_adele_valuation]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[finite_adele_valuation] THEN
  MATCH_MP_TAC DEDEKIND_VALUATION_1 THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSWB_LOCAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM]);;

(* The s-part of an idele that is 1 at infinity and at the primes of s.      *)

let RSWB_IDELE_PART_ONE = prove
 (`!(k:A ring) (s:(A->bool)->bool) (t:rswb_ad).
        FST t = ring_1(infinite_adele_ring k) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             P IN s
             ==> SND t P =
                 ring_1(fraction_ring
                         (adic_completion_ring (ring_of_integers k) P)))
        ==> idele_part_at k s t = ring_1(adele_ring k)`,
  REWRITE_TAC[FORALL_PAIR_THM; idele_part_at; adele_ring; PROD_RING;
              FINITE_ADELE_RING; RING_OF_INTEGERS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[PAIR_EQ; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[]);;

(* The diagonal matrix of an adele at a prime.                               *)

let RSWB_LOCAL_AT_DIAG = prove
 (`!(k:A ring) P (t:rswb_ad).
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> local_at k P
             (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                        (ring_1(adele_ring k))) =
            ring_mat2 (SND t P)
             (ring_0(fraction_ring
               (adic_completion_ring (ring_of_integers k) P)))
             (ring_0(fraction_ring
               (adic_completion_ring (ring_of_integers k) P)))
             (ring_1(fraction_ring
               (adic_completion_ring (ring_of_integers k) P)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!gy:rswb_ad^2^2. local_at (k:A ring) P gy =
                     ring_matrix_map (\x. SND x P) gy`
   (fun th -> REWRITE_TAC[th; RING_MATRIX_MAP_MAT2])
  THENL
   [SIMP_TAC[local_at; ring_matrix_map; CART_EQ; LAMBDA_BETA]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSWB_ADELE_COMPONENT_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[REWRITE_RULE[] (MATCH_MP RING_HOMOMORPHISM_0 th);
                REWRITE_RULE[] (MATCH_MP RING_HOMOMORPHISM_1 th)]));;

(* The idele that is y at P and 1 elsewhere (y a unit of the fraction field  *)
(* of the completion at P): its diagonal matrix is the embedded local        *)
(* diagonal matrix.                                                          *)

let RSWB_LOCAL_IDELE = prove
 (`!(k:A ring) P (y:rswb_lf).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ring_unit (fraction_ring
                    (adic_completion_ring (ring_of_integers k) P)) y
        ==> finite_gl_embedding k
             (local_gl_embedding (ring_of_integers k) P
               (ring_mat2 y
                 (ring_0(fraction_ring
                   (adic_completion_ring (ring_of_integers k) P)))
                 (ring_0(fraction_ring
                   (adic_completion_ring (ring_of_integers k) P)))
                 (ring_1(fraction_ring
                   (adic_completion_ring (ring_of_integers k) P))))) =
            ring_mat2
             (ring_1(infinite_adele_ring k),
              finite_adele_splice (ring_of_integers k) P
               (ring_1(finite_adele_ring(ring_of_integers k))) y)
             (ring_0(adele_ring k)) (ring_0(adele_ring k))
             (ring_1(adele_ring k)) /\
            ring_unit (adele_ring k)
             (ring_1(infinite_adele_ring k),
              finite_adele_splice (ring_of_integers k) P
               (ring_1(finite_adele_ring(ring_of_integers k))) y) /\
            (!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
                 ==> finite_adele_splice (ring_of_integers k) P
                      (ring_1(finite_adele_ring(ring_of_integers k))) y Q =
                     if Q = P then y
                     else ring_1(fraction_ring
                           (adic_completion_ring (ring_of_integers k) Q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RSWB_EMBED_MAT2; RSWB_SPLICE_ID; adele_ring; PROD_RING];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `P:A->bool`;
      `ring_mat2 (y:rswb_lf)
        (ring_0(fraction_ring
          (adic_completion_ring (ring_of_integers (k:A ring)) P)))
        (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        (ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) P)))`]
     RSWB_EMBED_IN_GL) THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAG] THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER];
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FINITE_ADELE_SPLICE_COMPONENT; RING_OF_INTEGERS] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `Q:A->bool`]
      ADELICGL2_RING_HOMOMORPHISM_EVAL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN REWRITE_TAC[]]);;

(* The quotient t / j of two ideles: an idele, with t / j * j = t, the       *)
(* quotients of the components and the differences of the valuations, and    *)
(* the product of the diagonal matrices of t / j and of j is that of t.      *)

let RSWB_IDELE_DIVIDE = prove
 (`!(k:A ring) (t:rswb_ad) j.
        number_field k /\ ring_unit (adele_ring k) t /\
        ring_unit (adele_ring k) j
        ==> ring_unit (adele_ring k)
             (ring_mul (adele_ring k) t (ring_inv (adele_ring k) j)) /\
            FST(ring_mul (adele_ring k) t (ring_inv (adele_ring k) j)) =
            ring_mul (infinite_adele_ring k) (FST t)
             (ring_inv (infinite_adele_ring k) (FST j)) /\
            ring_matrix_mul (adele_ring k)
             (ring_mat2 (ring_mul (adele_ring k) t (ring_inv (adele_ring k) j))
               (ring_0(adele_ring k)) (ring_0(adele_ring k))
               (ring_1(adele_ring k)))
             (ring_mat2 j (ring_0(adele_ring k)) (ring_0(adele_ring k))
               (ring_1(adele_ring k))) =
            ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
             (ring_1(adele_ring k)) /\
            (!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
                 ==> SND(ring_mul (adele_ring k) t
                          (ring_inv (adele_ring k) j)) Q =
                     ring_mul
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) Q))
                      (SND t Q)
                      (ring_inv
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) Q))
                        (SND j Q)) /\
                     finite_adele_valuation (ring_of_integers k) Q
                      (SND(ring_mul (adele_ring k) t
                            (ring_inv (adele_ring k) j))) =
                     finite_adele_valuation (ring_of_integers k) Q (SND t) -
                     finite_adele_valuation (ring_of_integers k) Q (SND j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(t:rswb_ad) IN ring_carrier(adele_ring (k:A ring)) /\
    (j:rswb_ad) IN ring_carrier(adele_ring k) /\
    ring_unit (adele_ring k) (ring_inv (adele_ring k) (j:rswb_ad)) /\
    ring_inv (adele_ring k) (j:rswb_ad) IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_UNIT_INV; RING_INV]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL];
    MP_TAC(CONJUNCT1(ISPECL [`k:A ring`; `P:A->bool`]
      RSWB_ADELE_COMPONENT_HOM)) THEN
    DISCH_THEN(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_INV th]);
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_DIAG; RING_MUL] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_LINV; RING_MUL_RID];
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `Q:A->bool`] RSWB_ADELE_COMPONENT_HOM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      DISCH_THEN(fun th ->
        ASM_SIMP_TAC[REWRITE_RULE[] (MATCH_MP RING_HOMOMORPHISM_MUL th);
                     REWRITE_RULE[] (MATCH_MP RING_HOMOMORPHISM_INV th)]);
      MP_TAC(ISPECL
       [`k:A ring`; `t:rswb_ad`; `ring_inv (adele_ring (k:A ring)) j`;
        `Q:A->bool`] IDELE_FINITE_VALUATION_MUL_INV) THEN
      MP_TAC(ISPECL [`k:A ring`; `t:rswb_ad`; `j:rswb_ad`; `Q:A->bool`]
        IDELE_FINITE_VALUATION_MUL_INV) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN INT_ARITH_TAC]]);;

(* ========================================================================= *)
(* RS_WHITTAKER_IDELE_FACTORIZATION: peeling one prime off an idele.         *)
(* ========================================================================= *)

(* An idele t is t1 times the idele of its component at a prime P outside s: *)
(* t1 has component 1 at P, the valuations of t at the other primes, the     *)
(* s-part of t, and d(t) = d(t1) * emb_P(d(component of t at P)).            *)

let RSWB_PEEL_IDELE = prove
 (`!(k:A ring) (s:(A->bool)->bool) P (t:rswb_ad).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ ~(P IN s) /\ ring_unit (adele_ring k) t
        ==> ?t1. ring_unit (adele_ring k) t1 /\
                 idele_part_at k s t1 = idele_part_at k s t /\
                 SND t1 P =
                 ring_1(fraction_ring
                         (adic_completion_ring (ring_of_integers k) P)) /\
                 (!Q. prime_ideal (ring_of_integers k) Q /\
                      ~(Q = {ring_0 k})
                      ==> finite_adele_valuation (ring_of_integers k) Q
                           (SND t1) =
                          if Q = P then &0
                          else finite_adele_valuation (ring_of_integers k) Q
                                (SND t)) /\
                 ring_matrix_mul (adele_ring k)
                  (ring_mat2 t1 (ring_0(adele_ring k)) (ring_0(adele_ring k))
                             (ring_1(adele_ring k)))
                  (finite_gl_embedding k
                    (local_gl_embedding (ring_of_integers k) P
                      (ring_mat2 (SND t P)
                        (ring_0(fraction_ring
                          (adic_completion_ring (ring_of_integers k) P)))
                        (ring_0(fraction_ring
                          (adic_completion_ring (ring_of_integers k) P)))
                        (ring_1(fraction_ring
                          (adic_completion_ring (ring_of_integers k) P)))))) =
                 ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                           (ring_1(adele_ring k))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["nf"; "pr"; "pn"; "ps"; "tu"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSWB_LOCAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `t:rswb_ad`; `P:A->bool`]
    IDELE_COMPONENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
              (SND (t:rswb_ad) (P:A->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `SND (t:rswb_ad) (P:A->bool)`]
    RSWB_LOCAL_IDELE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "je")
    (CONJUNCTS_THEN2 (LABEL_TAC "ju") (LABEL_TAC "jc"))) THEN
  ABBREV_TAC
   `j:rswb_ad =
    (ring_1(infinite_adele_ring (k:A ring)),
     finite_adele_splice (ring_of_integers k) P
      (ring_1(finite_adele_ring(ring_of_integers k)))
      (SND (t:rswb_ad) P))` THEN
  SUBGOAL_THEN
   `FST(j:rswb_ad) = ring_1(infinite_adele_ring (k:A ring)) /\
    (!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
         ==> SND j Q =
             if Q = P then SND (t:rswb_ad) P
             else ring_1(fraction_ring
                   (adic_completion_ring (ring_of_integers k) Q)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "jf") (LABEL_TAC "js")) THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[FST; SND] THEN
    USE_THEN "jc" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `t:rswb_ad`; `j:rswb_ad`]
    RSWB_IDELE_DIVIDE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "t1u") (CONJUNCTS_THEN2
    (LABEL_TAC "t1f") (CONJUNCTS_THEN2 (LABEL_TAC "t1d")
      (LABEL_TAC "t1c")))) THEN
  EXISTS_TAC
   `ring_mul (adele_ring (k:A ring)) (t:rswb_ad)
             (ring_inv (adele_ring k) j)` THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "t1u" ACCEPT_TAC;
    REWRITE_TAC[IDELE_PART_AT_MUL] THEN
    SUBGOAL_THEN
     `idele_part_at (k:A ring) s (ring_inv (adele_ring k) (j:rswb_ad)) =
      ring_1(adele_ring k)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RSWB_IDELE_PART_ONE THEN CONJ_TAC THENL
       [MP_TAC(CONJUNCT1(ISPECL [`k:A ring`; `P:A->bool`]
          RSWB_ADELE_COMPONENT_HOM)) THEN
        DISCH_THEN(fun th ->
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_INV th; RING_INV_1]);
        X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `Q:A->bool`]
          RSWB_ADELE_COMPONENT_HOM) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
        DISCH_THEN(fun th -> ASM_SIMP_TAC
         [REWRITE_RULE[] (MATCH_MP RING_HOMOMORPHISM_INV th)]) THEN
        COND_CASES_TAC THENL [ASM_SMT_TAC[]; REWRITE_TAC[RING_INV_1]]];
      MATCH_MP_TAC RING_MUL_RID THEN
      MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
      MATCH_MP_TAC IDELE_PART_AT_UNIT THEN ASM_REWRITE_TAC[]];
    RSWB_USE_TAC "t1c" `P:A->bool` THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    RSWB_USE_TAC "js" `P:A->bool` THEN REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_MUL_RINV THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    RSWB_USE_TAC "t1c" `Q:A->bool` THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    RSWB_USE_TAC "js" `Q:A->bool` THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`ring_of_integers (k:A ring)`; `P:A->bool`;
        `SND (j:rswb_ad)`; `SND (t:rswb_ad)`]
       (CONJUNCT1 RSWB_VALUATION_COMPONENT)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `Q:A->bool`; `SND (j:rswb_ad)`]
       (CONJUNCT2 RSWB_VALUATION_COMPONENT)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC];
    USE_THEN "je" SUBST1_TAC THEN USE_THEN "t1d" ACCEPT_TAC]);;

(* The Whittaker function under the embedded local diagonal matrix d(y) at a *)
(* prime P outside s that does not contain the different, for gy with        *)
(* component 1 at P: the factor of the statement at the valuation of y.      *)

let RSWB_WHITTAKER_DIAG = prove
 (`!(k:A ring) alpha beta s0 xc U s chis N a b chi ac f P (gy:rswb_ad^2^2)
    (y:rswb_lf) (hs:num->complex).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis ((N,a,b),chi,ac) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s) /\
        ~(number_field_different (subfield_generated k {},k) I SUBSET P) /\
        gy IN group_carrier(general_linear_group(adele_ring k)) /\
        local_at k P gy =
        ring_matrix_1
         (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        y IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        ~(y = ring_0(fraction_ring
                      (adic_completion_ring (ring_of_integers k) P))) /\
        hs 0 = Cx(&1) /\ hs 1 = a P /\
        (!n. hs(n + 2) = a P * hs(n + 1) - b P * hs n)
        ==> cbd_whittaker k f
             (ring_matrix_mul (adele_ring k) gy
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) P
                   (ring_mat2 y
                     (ring_0(fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)))
                     (ring_0(fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)))
                     (ring_1(fraction_ring
                       (adic_completion_ring (ring_of_integers k) P))))))) =
            (if &0 <= dedekind_valuation
                       (adic_completion_ring (ring_of_integers k) P,
                        fraction_ring
                         (adic_completion_ring (ring_of_integers k) P))
                       (ring_fractionate
                         (adic_completion_ring (ring_of_integers k) P)
                         {a | ring_regular
                               (adic_completion_ring (ring_of_integers k) P)
                               a})
                       (ideal_generated
                         (adic_completion_ring (ring_of_integers k) P)
                         (IMAGE (adic_completion_ring_map
                                  (ring_of_integers k) P) P))
                       y
             then hs (num_of_int
                       (dedekind_valuation
                         (adic_completion_ring (ring_of_integers k) P,
                          fraction_ring
                           (adic_completion_ring (ring_of_integers k) P))
                         (ring_fractionate
                           (adic_completion_ring (ring_of_integers k) P)
                           {a | ring_regular
                                 (adic_completion_ring (ring_of_integers k) P)
                                 a})
                         (ideal_generated
                           (adic_completion_ring (ring_of_integers k) P)
                           (IMAGE (adic_completion_ring_map
                                    (ring_of_integers k) P) P))
                         y)) /
                  Cx(&(ideal_norm (ring_of_integers k) P) pow
                     num_of_int
                      (dedekind_valuation
                        (adic_completion_ring (ring_of_integers k) P,
                         fraction_ring
                          (adic_completion_ring (ring_of_integers k) P))
                        (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) P)
                          {a | ring_regular
                                (adic_completion_ring (ring_of_integers k) P)
                                a})
                        (ideal_generated
                          (adic_completion_ring (ring_of_integers k) P)
                          (IMAGE (adic_completion_ring_map
                                   (ring_of_integers k) P) P))
                        y))
             else Cx(&0)) *
            cbd_whittaker k f gy`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["nf"; "sl"; "hc"; "lev"; "mem"; "pr"; "pn"; "ps"; "nd"; "gy";
          "loc"; "yc"; "yn"; "h0"; "h1"; "hr"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSWB_LOCAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `pu:num->A->bool` o
    MATCH_MP DVR_EXISTS_IRREDUCIBLE) THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers (k:A ring)) P`;
    `pu:num->A->bool`;
    `ideal_generated (adic_completion_ring (ring_of_integers (k:A ring)) P)
      (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P)`]
   DVR_IDEAL_GENERATED_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers (k:A ring)) P`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
    `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) P)
      {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}`;
    `pu:num->A->bool`; `y:rswb_lf`] DVR_FRACTION_UNIT_POW_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->A->bool` (X_CHOOSE_THEN `n:num`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  RSWB_INST_TAC
   ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "N"; "a"; "b"; "chi";
    "ac"; "f"; "P"; "pu"; "e"; "gy"; "hs"; "n"]
   RS_WHITTAKER_UNRAMIFIED MP_TAC THEN
  ASM_REWRITE_TAC[RSO_GL_ID] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "w1") (LABEL_TAC "w2")) THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THENL
   [ASM_REWRITE_TAC[INT_POS; NUM_OF_INT_OF_NUM];
    ASM_REWRITE_TAC[INT_ARITH `&0 <= --x <=> x <= &0:int`; INT_OF_NUM_LE;
                    LE; COMPLEX_MUL_LZERO] THEN
    USE_THEN "w2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* Peeling the prime P off the idele t under W(f, gx * d(t)), for gx with    *)
(* component 1 at P.                                                         *)

let RSWB_PEEL = prove
 (`!(k:A ring) alpha beta s0 xc U s chis N a b chi ac f P (gx:rswb_ad^2^2)
    (t:rswb_ad) (hs:num->complex).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis ((N,a,b),chi,ac) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s) /\
        ~(number_field_different (subfield_generated k {},k) I SUBSET P) /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        local_at k P gx =
        ring_matrix_1
         (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        ring_unit (adele_ring k) t /\
        hs 0 = Cx(&1) /\ hs 1 = a P /\
        (!n. hs(n + 2) = a P * hs(n + 1) - b P * hs n)
        ==> ?t1. ring_unit (adele_ring k) t1 /\
                 idele_part_at k s t1 = idele_part_at k s t /\
                 (!Q. prime_ideal (ring_of_integers k) Q /\
                      ~(Q = {ring_0 k})
                      ==> finite_adele_valuation (ring_of_integers k) Q
                           (SND t1) =
                          if Q = P then &0
                          else finite_adele_valuation (ring_of_integers k) Q
                                (SND t)) /\
                 cbd_whittaker k f
                  (ring_matrix_mul (adele_ring k) gx
                    (ring_mat2 t (ring_0(adele_ring k))
                       (ring_0(adele_ring k)) (ring_1(adele_ring k)))) =
                 (if &0 <= finite_adele_valuation (ring_of_integers k) P
                            (SND t)
                  then hs (num_of_int
                            (finite_adele_valuation (ring_of_integers k) P
                              (SND t))) /
                       Cx(&(ideal_norm (ring_of_integers k) P) pow
                          num_of_int
                           (finite_adele_valuation (ring_of_integers k) P
                             (SND t)))
                  else Cx(&0)) *
                 cbd_whittaker k f
                  (ring_matrix_mul (adele_ring k) gx
                    (ring_mat2 t1 (ring_0(adele_ring k))
                       (ring_0(adele_ring k)) (ring_1(adele_ring k))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["nf"; "sl"; "hc"; "lev"; "mem"; "pr"; "pn"; "ps"; "nd"; "gx";
          "loc"; "tu"; "h0"; "h1"; "hr"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `P:A->bool`; `t:rswb_ad`]
    RSWB_PEEL_IDELE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:rswb_ad`
   (CONJUNCTS_THEN2 (LABEL_TAC "t1u") (CONJUNCTS_THEN2 (LABEL_TAC "t1p")
     (CONJUNCTS_THEN2 (LABEL_TAC "t1c") (CONJUNCTS_THEN2 (LABEL_TAC "t1v")
       (LABEL_TAC "t1d")))))) THEN
  EXISTS_TAC `t1:rswb_ad` THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "t1u" ACCEPT_TAC; USE_THEN "t1p" ACCEPT_TAC;
    USE_THEN "t1v" ACCEPT_TAC; ALL_TAC] THEN
  REMOVE_THEN "t1d" (SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSWB_LOCAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `t:rswb_ad`; `P:A->bool`]
    IDELE_COMPONENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mat2 (t1:rswb_ad) (ring_0(adele_ring (k:A ring)))
      (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    finite_gl_embedding k
     (local_gl_embedding (ring_of_integers k) P
       (ring_mat2 (SND (t:rswb_ad) (P:A->bool))
         (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
         (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
         (ring_1(fraction_ring
           (adic_completion_ring (ring_of_integers k) P))))) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAG];
      MATCH_MP_TAC RSWB_EMBED_IN_GL THEN
      ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAG; FIELD_UNIT]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC;
               GENERAL_LINEAR_GROUP_IMP_RING_MATRIX] THEN
  REWRITE_TAC[finite_adele_valuation] THEN
  RSWB_INST_TAC
   ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "N"; "a"; "b"; "chi";
    "ac"; "f"; "P"] RSWB_WHITTAKER_DIAG MATCH_MP_TAC THEN
  ASM_SIMP_TAC[THWH_GL2_FACTS] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSO_LOCAL_AT_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  REWRITE_TAC[RSO_GL_MUL] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_SIMP_TAC[RSWB_LOCAL_AT_DIAG; GSYM RING_MATRIX_1_MAT2;
               RING_MATRIX_MUL_LID; RING_MATRIX_1]);;

(* ========================================================================= *)
(* RS_WHITTAKER_IDELE_FACTORIZATION: the ideles that are units outside s.    *)
(* ========================================================================= *)

(* The embedding of a 2 x 2 matrix of finite adeles, entry by entry.         *)

let RSWB_FGE_MAT2 = prove
 (`!(k:A ring) (a:rswb_fa) b c d.
        finite_gl_embedding k (ring_mat2 a b c d) =
        ring_mat2 (ring_1(infinite_adele_ring k),a)
                  (ring_0(infinite_adele_ring k),b)
                  (ring_0(infinite_adele_ring k),c)
                  (ring_1(infinite_adele_ring k),d)`,
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; finite_gl_embedding;
           ring_mat2; ARITH]);;

(* A finite idele with valuation 0 at every prime is integral, and so is     *)
(* its inverse.                                                              *)

let RSWB_INTEGRAL_OF_VALUATION = prove
 (`!(k:A ring) (w:rswb_fa).
        number_field k /\
        ring_unit (finite_adele_ring(ring_of_integers k)) w /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> finite_adele_valuation (ring_of_integers k) P w = &0)
        ==> w IN integral_finite_adeles(ring_of_integers k) /\
            ring_inv (finite_adele_ring(ring_of_integers k)) w IN
            integral_finite_adeles(ring_of_integers k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSWB_GLOBAL_FACTS) THEN
  SUBGOAL_THEN
   `(w:rswb_fa) IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
    ring_inv (finite_adele_ring(ring_of_integers (k:A ring))) w IN
    ring_carrier(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV]; ALL_TAC] THEN
  REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`;
    `ring_inv (finite_adele_ring(ring_of_integers (k:A ring))) (w:rswb_fa)`]
   ADELICGL2_FINITE_ADELE_CARTESIAN) THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `w:rswb_fa`]
   ADELICGL2_FINITE_ADELE_CARTESIAN) THEN
  ASM_REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[AND_FORALL_THM; RING_OF_INTEGERS] THEN
  X_GEN_TAC `P:A->bool` THEN
  ASM_CASES_TAC
   `prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})` THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `w:rswb_fa`; `P:A->bool`]
    ADELICGL2_FINITE_ADELE_EVAL) THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `w:rswb_fa`; `P:A->bool`]
    FINITE_IDELE_COMPONENT_NONZERO) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN
  ASM_REWRITE_TAC[finite_adele_valuation] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
    ADELICGL2_RING_HOMOMORPHISM_EVAL) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_INV) THEN
  REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `P:A->bool`;
    `ring_inv (fraction_ring(adic_completion_ring (ring_of_integers k) P))
              ((w:rswb_fa) (P:A->bool))`] RSWB_LOCAL_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `(w:rswb_fa) (P:A->bool)`]
    RSWB_LOCAL_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  CONJ_TAC THEN DISJ2_TAC THENL
   [ASM_REWRITE_TAC[INT_LE_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers (k:A ring)) P`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
    `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) P)
      {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}`;
    `ideal_generated (adic_completion_ring (ring_of_integers (k:A ring)) P)
      (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P)`;
    `(w:rswb_fa) P`] DEDEKIND_VALUATION_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

(* The diagonal matrix d(t) of an idele t that is 1 at infinity and at the   *)
(* primes of s and has valuation 0 at every prime lies in the level.         *)

let RSWB_UNIT_DIAG_IN_LEVEL = prove
 (`!(k:A ring) s (U:rswb_ad^2^2->bool) (t:rswb_ad).
        number_field k /\ cbd_level k s U /\ ring_unit (adele_ring k) t /\
        FST t = ring_1(infinite_adele_ring k) /\
        (!P. P IN s
             ==> SND t P =
                 ring_1(fraction_ring
                         (adic_completion_ring (ring_of_integers k) P))) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> finite_adele_valuation (ring_of_integers k) P (SND t) = &0)
        ==> ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                      (ring_1(adele_ring k)) IN U`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["nf"; "lev"; "tu"; "tf"; "ts"; "tv"] (CONJUNCTS th))) THEN
  MP_TAC(ISPEC `t:rswb_ad` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `ti:(A->complex)->complex`
    (X_CHOOSE_THEN `u:rswb_fa` SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
  REMOVE_THEN "tf" SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring(ring_of_integers (k:A ring))) (u:rswb_fa)`
  ASSUME_TAC THENL
   [USE_THEN "tu" MP_TAC THEN
    SIMP_TAC[adele_ring; RING_UNIT_PROD_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:rswb_fa`] RSWB_INTEGRAL_OF_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBRING) THEN
  REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mat2 (u:rswb_fa)
     (ring_0(finite_adele_ring(ring_of_integers (k:A ring))))
     (ring_0(finite_adele_ring(ring_of_integers k)))
     (ring_1(finite_adele_ring(ring_of_integers k))) IN
    group_carrier(general_linear_group
      (finite_adele_ring(ring_of_integers k))) /\
    ring_mat2 (u:rswb_fa)
     (ring_0(finite_adele_ring(ring_of_integers (k:A ring))))
     (ring_0(finite_adele_ring(ring_of_integers k)))
     (ring_1(finite_adele_ring(ring_of_integers k))) IN
    finite_level_zero (ring_of_integers k)
                      (ring_carrier(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[finite_level_zero; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAG;
                 RING_MATRIX_INV_MAT2_DIAG; ADELICGL2_LEVEL_MAT2] THEN
    REWRITE_TAC[finite_adele_ideal_ball; IN_ELIM_THM; RING_0] THEN
    SIMP_TAC[ADELICGL2_FINITE_ADELE_0_BALL];
    ALL_TAC] THEN
  ABBREV_TAC
   `c:rswb_fa^2^2 =
    ring_mat2 (u:rswb_fa)
     (ring_0(finite_adele_ring(ring_of_integers (k:A ring))))
     (ring_0(finite_adele_ring(ring_of_integers k)))
     (ring_1(finite_adele_ring(ring_of_integers k)))` THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1(infinite_adele_ring (k:A ring)),(u:rswb_fa))
     (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring k)) =
    finite_gl_embedding k (c:rswb_fa^2^2)`
  SUBST1_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[RSWB_FGE_MAT2; adele_ring; PROD_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_gl_embedding (k:A ring) (c:rswb_fa^2^2) IN
    finite_adelic_gl_subgroup k`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_FINITE_GL_EMBEDDING] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "lev" MP_TAC THEN REWRITE_TAC[cbd_level] THEN
  DISCH_THEN(fun th -> MP_TAC(el 5 (CONJUNCTS th)) THEN
                       ASSUME_TAC(el 4 (CONJUNCTS th))) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[FINITE_GL_EMBEDDING_ADELIC_LEVEL] THEN
  X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  REWRITE_TAC[RSO_LOCAL_AT_MAP; FINITE_GL_EMBEDDING_COMPONENTS;
              RSO_GL_ID] THEN
  EXPAND_TAC "c" THEN REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
    ADELICGL2_RING_HOMOMORPHISM_EVAL) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[REWRITE_RULE[] (MATCH_MP RING_HOMOMORPHISM_0 th);
                REWRITE_RULE[] (MATCH_MP RING_HOMOMORPHISM_1 th)]) THEN
  USE_THEN "ts" (fun th -> ASM_SIMP_TAC[th; RING_MATRIX_1_MAT2]));;

(* The components of the s-part of an adele.                                 *)

let RSWB_IDELE_PART_COMPONENT = prove
 (`!(k:A ring) (s:(A->bool)->bool) (t:rswb_ad).
        FST(idele_part_at k s t) = FST t /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> SND(idele_part_at k s t) P =
                 if P IN s then SND t P
                 else ring_1(fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)))`,
  REWRITE_TAC[idele_part_at; FST; SND; RESTRICTION; IN_ELIM_THM] THEN
  SIMP_TAC[RING_OF_INTEGERS]);;

(* When t is a unit at every prime outside s, d(t) is d(t_s) times an        *)
(* element of the level.                                                     *)

let RSWB_FACTORIZATION_BASE = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb f (gx:rswb_ad^2^2) (t:rswb_ad).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis tb /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_unit (adele_ring k) t /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN s)
             ==> finite_adele_valuation (ring_of_integers k) P (SND t) = &0)
        ==> cbd_whittaker k f
             (ring_matrix_mul (adele_ring k) gx
               (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                          (ring_1(adele_ring k)))) =
            cbd_whittaker k f
             (ring_matrix_mul (adele_ring k) gx
               (ring_mat2 (idele_part_at k s t) (ring_0(adele_ring k))
                          (ring_0(adele_ring k)) (ring_1(adele_ring k))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["nf"; "sl"; "hc"; "lev"; "mem"; "gx"; "tu"; "tv"]
         (CONJUNCTS th))) THEN
  ABBREV_TAC `pt:rswb_ad = idele_part_at (k:A ring) s t` THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (pt:rswb_ad)`
  (LABEL_TAC "pu") THENL
   [EXPAND_TAC "pt" THEN MATCH_MP_TAC IDELE_PART_AT_UNIT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `t:rswb_ad`]
    RSWB_IDELE_PART_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pf") (LABEL_TAC "pc")) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:rswb_ad`; `pt:rswb_ad`]
    RSWB_IDELE_DIVIDE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `t0:rswb_ad = ring_mul (adele_ring (k:A ring)) t
                          (ring_inv (adele_ring k) pt)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "t0u") (CONJUNCTS_THEN2
    (LABEL_TAC "t0f") (CONJUNCTS_THEN2 (LABEL_TAC "t0d")
      (LABEL_TAC "t0c")))) THEN
  SUBGOAL_THEN
   `(t0:rswb_ad) IN ring_carrier(adele_ring (k:A ring)) /\
    (pt:rswb_ad) IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (t:rswb_ad) (ring_0(adele_ring (k:A ring)))
      (ring_0(adele_ring k)) (ring_1(adele_ring k)) =
    ring_matrix_mul (adele_ring k)
     (ring_mat2 (pt:rswb_ad) (ring_0(adele_ring k)) (ring_0(adele_ring k))
        (ring_1(adele_ring k)))
     (ring_mat2 (t0:rswb_ad) (ring_0(adele_ring k)) (ring_0(adele_ring k))
        (ring_1(adele_ring k)))`
  SUBST1_TAC THENL
   [REMOVE_THEN "t0d" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_DIAG] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (t0:rswb_ad) (ring_0(adele_ring (k:A ring)))
      (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN U`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RSWB_UNIT_DIAG_IN_LEVEL THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "lev" (LABEL_TAC "sp" o el 4 o CONJUNCTS o
      GEN_REWRITE_RULE I [cbd_level]) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL_RINV THEN
      MATCH_MP_TAC(CONJUNCT1 RSWB_IDELE_PARTS_UNIT) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      RSWB_USE_TAC "sp" `P:A->bool` THEN STRIP_TAC THEN
      RSWB_USE_TAC "t0c" `P:A->bool` THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      RSWB_USE_TAC "pc" `P:A->bool` THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_MUL_RINV THEN
      MATCH_MP_TAC(CONJUNCT2 RSWB_IDELE_PARTS_UNIT) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      RSWB_USE_TAC "t0c" `P:A->bool` THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      RSWB_USE_TAC "pc" `P:A->bool` THEN
      ASM_CASES_TAC `(P:A->bool) IN s` THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THENL
       [MP_TAC(ISPECL
         [`ring_of_integers (k:A ring)`; `P:A->bool`;
          `SND (pt:rswb_ad)`; `SND (t:rswb_ad)`]
         (CONJUNCT1 RSWB_VALUATION_COMPONENT)) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
        MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `SND (pt:rswb_ad)`]
         (CONJUNCT2 RSWB_VALUATION_COMPONENT)) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        RSWB_USE_TAC "tv" `P:A->bool` THEN
        DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (pt:rswb_ad) (ring_0(adele_ring (k:A ring)))
      (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_mat2 (t0:rswb_ad) (ring_0(adele_ring (k:A ring)))
      (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAG]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC;
               GENERAL_LINEAR_GROUP_IMP_RING_MATRIX] THEN
  RSWB_MEMBER_INST_TAC
   ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"]
   RS_WHITTAKER_INVARIANT MATCH_MP_TAC THEN
  ASM_SIMP_TAC[THWH_GL2_FACTS]);;

(* ========================================================================= *)
(* RS_WHITTAKER_IDELE_FACTORIZATION: the induction on the primes outside s   *)
(* at which the idele is not a unit.                                         *)
(* ========================================================================= *)

(* Setting one value of an integer function to 0 removes one point of its    *)
(* support.                                                                  *)

let RSWB_SUPPORT_DELETE = prove
 (`!(pr:(A->bool)->bool) ps (v:(A->bool)->int) v1 P0 bs.
        {P | pr P /\ ps P /\ ~(v P = &0)} = P0 INSERT bs /\ ~(P0 IN bs) /\
        (!Q. pr Q ==> v1 Q = if Q = P0 then &0 else v Q)
        ==> {P | pr P /\ ps P /\ ~(v1 P = &0)} = bs`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o GEN_REWRITE_RULE I [EXTENSION])
    STRIP_ASSUME_TAC) THEN
  GEN_REWRITE_TAC RAND_CONV [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_INSERT] THEN DISCH_TAC THEN
  X_GEN_TAC `Q:A->bool` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Q:A->bool`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Q:A->bool`) THEN
  ASM_CASES_TAC `(Q:A->bool) = P0` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `(pr:(A->bool)->bool) P0` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    ASM_CASES_TAC `(pr:(A->bool)->bool) Q` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[]]);;

(* The induction.                                                            *)

let RSWB_FACTORIZATION_INDUCT = prove
 (`!(k:A ring) alpha beta s0 xc U s chis N a b chi ac f (gx:rswb_ad^2^2)
    (hs:(A->bool)->num->complex).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis ((N,a,b),chi,ac) /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
             number_field_different (subfield_generated k {},k) I SUBSET P
             ==> P IN s) /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
             ~(P IN s)
             ==> local_at k P gx =
                 ring_matrix_1
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) P))) /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
             ~(P IN s)
             ==> hs P 0 = Cx(&1) /\ hs P 1 = a P /\
                 (!n. hs P (n + 2) = a P * hs P (n + 1) - b P * hs P n))
        ==> !bs. FINITE bs
                ==> !t. ring_unit (adele_ring k) t /\
                        {P | (prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k})) /\
                             ~(P IN s) /\
                             ~(finite_adele_valuation (ring_of_integers k) P
                                (SND t) = &0)} = bs
                        ==> cbd_whittaker k f
                             (ring_matrix_mul (adele_ring k) gx
                               (ring_mat2 t (ring_0(adele_ring k))
                                  (ring_0(adele_ring k))
                                  (ring_1(adele_ring k)))) =
                            cbd_whittaker k f
                             (ring_matrix_mul (adele_ring k) gx
                               (ring_mat2 (idele_part_at k s t)
                                  (ring_0(adele_ring k))
                                  (ring_0(adele_ring k))
                                  (ring_1(adele_ring k)))) *
                            cproduct bs
                             (\P. if &0 <= finite_adele_valuation
                                             (ring_of_integers k) P (SND t)
                                  then hs P (num_of_int
                                         (finite_adele_valuation
                                           (ring_of_integers k) P (SND t))) /
                                       Cx(&(ideal_norm (ring_of_integers k) P)
                                          pow num_of_int
                                           (finite_adele_valuation
                                             (ring_of_integers k) P (SND t)))
                                  else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["nf"; "sl"; "hc"; "lev"; "mem"; "df"; "gx"; "tr"; "rec"]
         (CONJUNCTS th))) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [X_GEN_TAC `t:rswb_ad` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM; NOT_IN_EMPTY] o
      GEN_REWRITE_RULE I [EXTENSION])) THEN
    REWRITE_TAC[CPRODUCT_CLAUSES; COMPLEX_MUL_RID] THEN
    RSWB_MEMBER_INST_TAC
     ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"]
     RSWB_FACTORIZATION_BASE MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`P0:A->bool`; `bs:(A->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih")
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  X_GEN_TAC `t:rswb_ad` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tu") (LABEL_TAC "sup")) THEN
  SUBGOAL_THEN
   `(prime_ideal (ring_of_integers (k:A ring)) P0 /\ ~(P0 = {ring_0 k})) /\
    ~(P0 IN s) /\
    ~(finite_adele_valuation (ring_of_integers k) P0 (SND (t:rswb_ad)) = &0)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "sup" (MP_TAC o SPEC `P0:A->bool` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_INSERT];
    ALL_TAC] THEN
  RSWB_INST_TAC
   ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "N"; "a"; "b"; "chi";
    "ac"; "f"; "P0"; "gx"; "t"] RSWB_PEEL
   (MP_TAC o SPEC `(hs:(A->bool)->num->complex) P0`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_TAC THEN RSWB_USE_TAC "df" `P0:A->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [RSWB_USE_TAC "tr" `P0:A->bool` THEN REWRITE_TAC[]; ALL_TAC] THEN
    RSWB_USE_TAC "rec" `P0:A->bool` THEN REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:rswb_ad`
   (CONJUNCTS_THEN2 (LABEL_TAC "t1u") (CONJUNCTS_THEN2 (LABEL_TAC "t1p")
     (CONJUNCTS_THEN2 (LABEL_TAC "t1v") SUBST1_TAC)))) THEN
  USE_THEN "ih" (MP_TAC o SPEC `t1:rswb_ad`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RSWB_SUPPORT_DELETE THEN
    MAP_EVERY EXISTS_TAC
     [`\P. finite_adele_valuation (ring_of_integers (k:A ring)) P
            (SND (t:rswb_ad))`;
      `P0:A->bool`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
  SUBGOAL_THEN
   `cproduct bs
     (\P. if &0 <= finite_adele_valuation (ring_of_integers (k:A ring)) P
                    (SND (t1:rswb_ad))
          then hs P (num_of_int
                 (finite_adele_valuation (ring_of_integers k) P (SND t1))) /
               Cx(&(ideal_norm (ring_of_integers k) P) pow
                  num_of_int
                   (finite_adele_valuation (ring_of_integers k) P (SND t1)))
          else Cx(&0)) =
    cproduct bs
     (\P. if &0 <= finite_adele_valuation (ring_of_integers (k:A ring)) P
                    (SND (t:rswb_ad))
          then hs P (num_of_int
                 (finite_adele_valuation (ring_of_integers k) P (SND t))) /
               Cx(&(ideal_norm (ring_of_integers k) P) pow
                  num_of_int
                   (finite_adele_valuation (ring_of_integers k) P (SND t)))
          else Cx(&0))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `finite_adele_valuation (ring_of_integers (k:A ring)) Q
        (SND (t1:rswb_ad)) =
      finite_adele_valuation (ring_of_integers k) Q (SND (t:rswb_ad))`
     (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sup" (MP_TAC o SPEC `Q:A->bool` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_INSERT] THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN RSWB_USE_TAC "t1v" `Q:A->bool` THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `~((Q:A->bool) = P0)` (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((P0:A->bool) IN bs)` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[COMPLEX_MUL_AC]]);;

(* The main statement.                                                       *)

let RS_WHITTAKER_IDELE_FACTORIZATION = prove
 (`!(k:A ring) alpha beta s0 xc U s chis N a b chi ac f (gx:rswb_ad^2^2) t
    (hs:(A->bool)->num->complex).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis ((N,a,b),chi,ac) /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
             number_field_different (subfield_generated k {},k) I SUBSET P
             ==> P IN s) /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
             ~(P IN s)
             ==> local_at k P gx =
                 group_id(general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) P)))) /\
        ring_unit (adele_ring k) t /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
             ~(P IN s)
             ==> hs P 0 = Cx(&1) /\ hs P 1 = a P /\
                 (!n. hs P (n + 2) = a P * hs P (n + 1) - b P * hs P n))
        ==> cbd_whittaker k f
             (ring_matrix_mul (adele_ring k) gx
               (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                          (ring_1(adele_ring k)))) =
            cbd_whittaker k f
             (ring_matrix_mul (adele_ring k) gx
               (ring_mat2 (idele_part_at k s t) (ring_0(adele_ring k))
                          (ring_0(adele_ring k)) (ring_1(adele_ring k)))) *
            cproduct
             {P | (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
                  ~(P IN s) /\
                  ~(finite_adele_valuation (ring_of_integers k) P (SND t) =
                    &0)}
             (\P. if &0 <= finite_adele_valuation (ring_of_integers k) P
                            (SND t)
                  then hs P (num_of_int
                         (finite_adele_valuation (ring_of_integers k) P
                           (SND t))) /
                       Cx(&(ideal_norm (ring_of_integers k) P) pow
                          num_of_int
                           (finite_adele_valuation (ring_of_integers k) P
                             (SND t)))
                  else Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RSO_GL_ID] THEN STRIP_TAC THEN
  RSWB_INST_TAC
   ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "N"; "a"; "b"; "chi";
    "ac"; "f"; "gx"; "hs"] RSWB_FACTORIZATION_INDUCT MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{P | (prime_ideal (ring_of_integers (k:A ring)) P /\
          ~(P = {ring_0 k})) /\
         ~(P IN s) /\
         ~(finite_adele_valuation (ring_of_integers k) P
            (SND (t:rswb_ad)) = &0)}`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers (k:A ring)) P /\
           ~(P = {ring_0 (ring_of_integers k)}) /\
           ~(finite_adele_valuation (ring_of_integers k) P
              (SND (t:rswb_ad)) = &0)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_ADELE_VALUATION_FINITE THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
      MP_TAC(ISPECL
       [`adele_ring (k:A ring)`;
        `finite_adele_ring(ring_of_integers (k:A ring))`;
        `SND:rswb_ad->rswb_fa`; `t:rswb_ad`]
       RING_UNIT_HOMOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND];
        SIMP_TAC[]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; RING_OF_INTEGERS] THEN SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `t:rswb_ad`) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The type abbreviations of this file are removed; the interface and the    *)
(* flag for invented type variables are restored.                            *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "rswb_ad";;
remove_type_abbrev "rswb_fa";;
remove_type_abbrev "rswb_lf";;

the_interface := cbd_rs_unramified_saved_interface;;
type_invention_error := cbd_rs_unramified_saved_tie;;
