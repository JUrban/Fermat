(* ========================================================================= *)
(* Finiteness of Pic0 of a function field over a finite field.               *)
(*                                                                           *)
(* Main statement: CURVE_PIC0_FINITE. Built on the files                     *)
(* FLT/curvefinitefield.ml, curvegenus.ml, curvelspace.ml, curvedivisor.ml,  *)
(* curvecurve.ml.                                                            *)
(*                                                                           *)
(* Route: k is finite, so perfect, and CURVE_GENUS_EXISTS gives a place p    *)
(* and Riemann's bound b. Take t = n p with n = |b| + 1, of degree m >= b.   *)
(* For d of degree 0, L(d + t) has dimension at least 1, so a nonzero f in   *)
(* it gives an effective divisor r of degree m (r is d + t plus the divisor  *)
(* of f), and the class of r - t is that of d                                *)
(* (CURVE_PIC0_EXISTS_EFFECTIVE_SUB). So Pic0 is the image of the finite set *)
(* of effective divisors of degree m (CURVE_EFFECTIVE_DIVISORS_FINITE) under *)
(* r |-> class of r - t. The curve_lspace antecedent is kept; this proof     *)
(* does not use it.                                                          *)
(*                                                                           *)
(* No new constants. The file needs FLT/curvefinitefield.ml.                 *)
(*                                                                           *)
(* CURVE_EFFECTIVE_DIVISORS_CARD: with q = #k, g the genus and h = #Pic0,    *)
(* there is N >= g such that for every n >= N with a divisor of degree n, (q *)
(* - 1) * #{D | D >= 0 /\ deg D = n} = h * (q^((n + 1) - g) - 1). The        *)
(* theorems: CURVE_EFFECTIVE_CLASS_CARD_REACHED (one class),                 *)
(* CURVE_EFFECTIVE_DIVISORS_CARD_CLASSES (grouping by class) and the main    *)
(* statement. The second needs line is FLT/curveconstlspace.ml               *)
(* (CURVE_EFFECTIVE_CLASS_CARD); still no new constants.                     *)
(*                                                                           *)
(* CURVE_PIC0_FROBENIUS_FIXED_CARD: for a curve l over a finite field k, its *)
(* base change l' over an algebraically closed k' and a Frobenius fr of l',  *)
(* the classes of Pic0 of l' fixed by the push-forward T of fr are finite    *)
(* and as many as the classes of Pic0 of l. It needs                         *)
(* FLT/curveconstdescent.ml, FLT/curvefrobendo.ml,                           *)
(* FLT/curvefrobdivisor.ml (the descent of divisors, the relative Frobenius  *)
(* and the semilinear group of l' over k'); still no new constants.          *)
(* ========================================================================= *)

needs "FLT/curvefinitefield.ml";;
needs "FLT/curveconstlspace.ml";;
needs "FLT/curveconstdescent.ml";;
needs "FLT/curvefrobendo.ml";;
needs "FLT/curvefrobdivisor.ml";;
needs "Library/finite_fields_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* Pic0 over a finite field                                                  *)
(* ------------------------------------------------------------------------- *)

(* The core of the proof: given Riemann's bound b and a divisor t with b <=  *)
(* deg t, every degree-0 class is the class of r - t for an effective r with *)
(* deg r = deg t.                                                            *)
let CURVE_PIC0_EXISTS_EFFECTIVE_SUB = prove
 (`!k l (h:A->B) b d t.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        (!w. curve_place (k,l) h w ==> ~(curve_place_degree (k,l) h w = 0)) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        (!c. c IN group_carrier
                   (free_abelian_group {w | curve_place (k,l) h w}) /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h c))
             ==> curve_divisor_degree (k,l) h c -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h c))) <= b - &1) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0 /\
        t IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        b <= curve_divisor_degree (k,l) h t
        ==> ?r. r IN group_carrier
                   (free_abelian_group {w | curve_place (k,l) h w}) /\
                (!w. &0 <= dest_frag r w) /\
                curve_divisor_degree (k,l) h r =
                curve_divisor_degree (k,l) h t /\
                right_coset (free_abelian_group {w | curve_place (k,l) h w})
                 (curve_principal_divisors (k,l) h INTER
                  {e | curve_divisor_degree (k,l) h e = &0})
                 (frag_sub r t) =
                right_coset (free_abelian_group {w | curve_place (k,l) h w})
                 (curve_principal_divisors (k,l) h INTER
                  {e | curve_divisor_degree (k,l) h e = &0}) d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_add d t IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h (frag_add d t)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_LSPACE_FINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(module_dimension k
       (submodule_generated k (algebra_module (k,l) (h:A->B))
         (curve_lspace (k,l) h (frag_add d t))) = 0)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `frag_add d t:(B->bool)frag`) THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD; INT_ADD_LID] THEN
    UNDISCH_TAC `(b:int) <= curve_divisor_degree (k,l) (h:A->B) t` THEN
    SPEC_TAC
     (`module_dimension k
        (submodule_generated k (algebra_module (k,l) (h:A->B))
          (curve_lspace (k,l) h (frag_add d t)))`, `n:num`) THEN
    SPEC_TAC(`curve_divisor_degree (k,l) (h:A->B) t`, `x:int`) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_add d t:(B->bool)frag`]
    CURVE_LSPACE_DIMENSION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `(z:B) IN curve_lspace (k,l) (h:A->B) (frag_add d t)` THEN
  ASM_REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:B` o
    GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `frag_add (frag_add d t) p IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
  EXISTS_TAC `frag_add (frag_add d t) p:(B->bool)frag` THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD; INT_ADD_LID; INT_ADD_RID] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN
    ASM_CASES_TAC `curve_place (k,l) (h:A->B) w` THENL
     [REWRITE_TAC[DEST_FRAG_ADD] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN
      ASM_REWRITE_TAC[DEST_FRAG_ADD] THEN INT_ARITH_TAC;
      UNDISCH_TAC
       `frag_add (frag_add d t) p IN
        group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
      THEN REWRITE_TAC[FREE_ABELIAN_GROUP; frag_support; SUBSET;
                       IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `w:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
    `curve_principal_divisors (k,l) (h:A->B) INTER
     {e | curve_divisor_degree (k,l) h e = &0}`;
    `frag_sub (frag_add (frag_add d t) p) t:(B->bool)frag`;
    `d:(B->bool)frag`] RIGHT_COSET_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP; FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[group_div; FREE_ABELIAN_GROUP] THEN
  SUBGOAL_THEN
   `frag_add (frag_sub (frag_add (frag_add d t) p) t) (frag_neg d) =
    p:(B->bool)frag`
  SUBST1_TAC THENL [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_CURVE_PRINCIPAL_DIVISORS] THEN
  ASM_SMT_TAC[]);;

let CURVE_PIC0_FINITE = prove
 (`!k l (h:A->B).
        field_extension (k,l) h /\ FINITE (ring_carrier k) /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k)
        ==> FINITE (group_carrier (curve_pic0 (k,l) h))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_FIELD_IMP_PERFECT THEN
    ASM_MESON_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_GENUS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `p:B->bool`)
   (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `b:int` (X_CHOOSE_THEN `d0:(B->bool)frag`
      (ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2))))) THEN
  ABBREV_TAC `(n:num) = num_of_int(abs(b:int)) + 1` THEN
  ABBREV_TAC
   `(t:(B->bool)frag) = frag_cmul (&(n:num)) (frag_of (p:B->bool))` THEN
  ABBREV_TAC `(m:num) = (n:num) * curve_place_degree (k,l) (h:A->B) p` THEN
  SUBGOAL_THEN
   `t IN group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; FRAG_OF_IN_FREE_ABELIAN_GROUP;
                 IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_divisor_degree (k,l) (h:A->B) t = &(m:num)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t"; "m"] THEN
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_SINGLE; INT_OF_NUM_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:int) <= &(m:num)` ASSUME_TAC THENL
   [SUBGOAL_THEN `1 <= curve_place_degree (k,l) (h:A->B) p` MP_TAC THENL
     [ASM_SIMP_TAC[LE_1]; ALL_TAC] THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_MUL;
                GSYM INT_OF_NUM_ADD] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    SPEC_TAC(`&(curve_place_degree (k,l) (h:A->B) p):int`, `y:int`) THEN
    GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC INT_LE_TRANS THEN EXISTS_TAC `abs(b:int) + &1:int` THEN
    CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM INT_MUL_RID] THEN
    MATCH_MP_TAC INT_LE_LMUL THEN
    CONJ_TAC THENL [INT_ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\r. right_coset
                (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
                (curve_principal_divisors (k,l) h INTER
                 {e | curve_divisor_degree (k,l) h e = &0})
                (frag_sub r t))
          {r | r IN group_carrier
                     (free_abelian_group {w | curve_place (k,l) h w}) /\
               (!w. &0 <= dest_frag r w) /\
               curve_divisor_degree (k,l) h r = &(m:num)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN
    MATCH_MP_TAC CURVE_EFFECTIVE_DIVISORS_FINITE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_PIC0] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `b:int`;
                 `d:(B->bool)frag`; `t:(B->bool)frag`]
    CURVE_PIC0_EXISTS_EFFECTIVE_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `r:(B->bool)frag` THEN ASM_REWRITE_TAC[]);;

(* Frobenius-fixed classes of Pic0. With q = #k, the semilinear twist g of   *)
(* fr by the q-power map has finite orbits (C10_TWIST_FINITE_ORBITS); a      *)
(* fixed class holds a g-invariant divisor                                   *)
(* (C10_FIXED_CLASS_INVARIANT_DIVISOR), which descends to l                  *)
(* (C10_FIXED_DIVISOR_DESCENT, by C10_LINEARLY_DISJOINT). So the fixed       *)
(* classes are the image of Pic0 of l under the pullback                     *)
(* (C10_PIC0_FIXED_IMAGE), which is injective on classes                     *)
(* (C10_PULLBACK_COSET_IFF), and CURVE_PIC0_FINITE gives the finiteness.     *)

let CURVE_PIC0_FROBENIUS_FIXED_CARD =
  let C10_BASE_CHANGE_ALGEBRAIC = prove
   (`!k l k' l' (h:A->B) (h':C->D) (j:B->D).
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (l,l') j /\ FINITE (ring_carrier k) /\
          (!a. a IN ring_carrier k'
               ==> ?n. 0 < n /\ ring_pow k' a (CARD (ring_carrier k) EXP n) = a)
                 /\
          subfield_generated l'
           (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l'
          ==> algebraic_extension (l,l') j`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[algebraic_extension] THEN
    SUBGOAL_THEN
     `ring_carrier(l':D ring) SUBSET {x | algebraic_over (l,l') (j:B->D) x}`
     (fun th -> REWRITE_TAC[REWRITE_RULE[SUBSET; IN_ELIM_THM] th]) THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_OF_ALGEBRAIC_OVER; UNION_SUBSET;
                 ALGEBRAIC_OVER_IMAGE_SUBSET] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `a:C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:C`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_homomorphism(k',l') (h':C->D)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; ring_monomorphism]; ALL_TAC] THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_POW_FIXED THEN
    EXISTS_TAC `CARD(ring_carrier(k:A ring)) EXP (n:num)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      FIRST_ASSUM(fun th ->
       W(MP_TAC o PART_MATCH (rand o rand) (MATCH_MP RING_HOMOMORPHISM_POW th) o
         lhand o snd)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `2 <= CARD(ring_carrier(k:A ring))` ASSUME_TAC THENL
     [SUBGOAL_THEN `~(ring_0 k = ring_1 (k:A ring))` ASSUME_TAC THENL
       [ASM_SMT_TAC[field_extension; FIELD_NONTRIVIAL]; ALL_TAC] THEN
      MATCH_MP_TAC(ARITH_RULE
       `CARD {ring_0 k, ring_1 (k:A ring)} = 2 /\
        CARD {ring_0 k, ring_1 k} <= CARD(ring_carrier k)
        ==> 2 <= CARD(ring_carrier k)`) THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                     NOT_IN_EMPTY] THEN
        CONV_TAC NUM_REDUCE_CONV;
        MATCH_MP_TAC CARD_SUBSET THEN
        ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1]];
      ALL_TAC] THEN
    SUBGOAL_THEN `?m. (n:num) = SUC m` (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)
      THENL
     [ASM_MESON_TAC[num_CASES; LT_REFL]; ALL_TAC] THEN
    REWRITE_TAC[EXP] THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `CARD(ring_carrier(k:A ring)) * 1` THEN CONJ_TAC THENL
     [ASM_ARITH_TAC;
      REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
      REWRITE_TAC[ARITH_RULE `1 <= (x:num) <=> ~(x = 0)`; EXP_EQ_0] THEN
      ASM_ARITH_TAC]) in
  let C10_BASE_CHANGE_CONSTANTS_ALGCLOSED = prove
   (`!k l k' l' (h:A->B) (h':C->D) (j:B->D).
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (l,l') j /\
          FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
          curve_over (k,l) h /\ curve_over (k',l') h' /\
          finitely_generated_extension (k,l) h /\
          subfield_generated l'
           (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l'
          ==> curve_lspace (k',l') h' frag_0 = IMAGE h' (ring_carrier k')`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `j:B->D`]
      CURVE_BASE_CHANGE_FINITE_CONSTANT_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:A->C` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_FIELD_IMP_PERFECT THEN
      ASM_SMT_TAC[field_extension];
      ALL_TAC] THEN
    MP_TAC(ISPEC `l':D ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `L:(D#num)ring` (X_CHOOSE_THEN `J:D->D#num`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `(?j1:D#num->D. !y. y IN ring_carrier l' ==> j1((J:D->D#num) y) = y) /\
      (?i1:D#num->C. !c. c IN ring_carrier k'
                         ==> i1((J:D->D#num)((h':C->D) c)) = c)`
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `j1:D#num->D`) (X_CHOOSE_TAC `i1:D#num->C`))
    THENL
     [SUBGOAL_THEN
       `ring_monomorphism (l',L) (J:D->D#num) /\
        ring_monomorphism (k',l') (h':C->D)`
      MP_TAC THENL
       [ASM_SMT_TAC[field_extension; ALGEBRAIC_IMP_FIELD_EXTENSION];
        REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM INJECTIVE_ON_LEFT_INVERSE] THEN ASM_MESON_TAC[];
        MP_TAC(ISPECL [`(J:D->D#num) o (h':C->D)`; `ring_carrier (k':C ring)`]
          INJECTIVE_ON_LEFT_INVERSE) THEN
        REWRITE_TAC[o_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
      ALL_TAC] THEN
    ABBREV_TAC
     `k1 = subfield_generated (L:(D#num)ring)
            {z | algebraic_over (k,L) (((J:D->D#num) o (j:B->D)) o (h:A->B)) z}`
    THEN
    ABBREV_TAC
     `l1 = subfield_generated (L:(D#num)ring)
            (IMAGE ((J:D->D#num) o (j:B->D)) (ring_carrier l) UNION
             {z | algebraic_over (k,L) (((J:D->D#num) o (j:B->D)) o (h:A->B))
                   z})` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `L:(D#num)ring`;
                   `J:D->D#num`; `(J:D->D#num) o (j:B->D)`; `k1:(D#num)ring`;
                   `l1:(D#num)ring`; `i1:D#num->C`; `j1:D#num->D`]
      CURVE_BASE_CHANGE_ALGEBRAIC_CLOSURE_SETTING) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[o_THM]; ALL_TAC] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_SMT_TAC[CURVE_CONSTANTS_BASE_ALGCLOSED_TRANSCENDENTAL]) in
  let C10_BASE_CHANGE_SUBRING_GENERATED = prove
   (`!k l k' l' (h:A->B) (h':C->D) (j:B->D).
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (l,l') j /\ FINITE (ring_carrier k) /\
          (!a. a IN ring_carrier k'
               ==> ?n. 0 < n /\ ring_pow k' a (CARD (ring_carrier k) EXP n) = a)
                 /\
          subfield_generated l'
           (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l'
          ==> subring_generated l'
               (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) =
                 l'`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                  `h':C->D`; `j:B->D`] C10_BASE_CHANGE_ALGEBRAIC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[algebraic_extension] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`j:B->D`; `l:B ring`; `l':D ring`;
                   `IMAGE (h':C->D) (ring_carrier k')`]
           FIELD_ALGEBRAIC_EXTENSION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `a:C` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; field_extension;
                    ring_monomorphism];
      DISCH_THEN(SUBST1_TAC o MATCH_MP SUBRING_EQ_SUBFIELD_GENERATED)] THEN
    ONCE_REWRITE_TAC[UNION_COMM] THEN ASM_REWRITE_TAC[]) in
  let C10_CONSTANTS_ALGEBRAIC = prove
   (`!k k' (i:A->C).
          field_extension (k,k') i /\ FINITE (ring_carrier k) /\
          (!a. a IN ring_carrier k'
               ==> ?n. 0 < n /\ ring_pow k' a (CARD (ring_carrier k) EXP n) = a)
          ==> algebraic_extension (k,k') i`,
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[algebraic_extension] THEN
    X_GEN_TAC `a:C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:C`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_POW_FIXED THEN
    EXISTS_TAC `CARD(ring_carrier(k:A ring)) EXP n` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `2 <= CARD(ring_carrier(k:A ring))` ASSUME_TAC THENL
     [SUBGOAL_THEN `~(ring_0 k = ring_1 (k:A ring))` ASSUME_TAC THENL
       [ASM_MESON_TAC[field_extension; FIELD_NONTRIVIAL]; ALL_TAC] THEN
      MATCH_MP_TAC(ARITH_RULE
       `CARD {ring_0 k, ring_1 (k:A ring)} = 2 /\
        CARD {ring_0 k, ring_1 k} <= CARD(ring_carrier k)
        ==> 2 <= CARD(ring_carrier k)`) THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                     NOT_IN_EMPTY] THEN
        CONV_TAC NUM_REDUCE_CONV;
        MATCH_MP_TAC CARD_SUBSET THEN
        ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1]];
      ALL_TAC] THEN
    SUBGOAL_THEN `?m. n = SUC m` (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THENL
     [ASM_MESON_TAC[num_CASES; LT_REFL]; ALL_TAC] THEN
    REWRITE_TAC[EXP] THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `CARD(ring_carrier(k:A ring)) * 1` THEN CONJ_TAC THENL
     [ASM_ARITH_TAC;
      REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
      REWRITE_TAC[ARITH_RULE `1 <= x <=> ~(x = 0)`; EXP_EQ_0] THEN
      ASM_ARITH_TAC]) in
  let C10_IMAGE_CARD_EQ = prove
   (`!(f:A->B) (g:A->C) s.
          (!x y. x IN s /\ y IN s ==> (f x = f y <=> g x = g y)) /\
          FINITE (IMAGE f s)
          ==> FINITE (IMAGE g s) /\ CARD (IMAGE g s) = CARD (IMAGE f s)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!z:A. z IN s ==> (g:A->C)(@x. x IN s /\ (f:A->B) x = f z) = g z`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `?x:A. x IN s /\ (f:A->B) x = f z` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SELECT_RULE) THEN
      SPEC_TAC(`@x:A. x IN s /\ (f:A->B) x = f z`,`x0:A`) THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (g:A->C) s =
      IMAGE (\y. g(@x. x IN s /\ (f:A->B) x = y)) (IMAGE f s)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
      MATCH_MP_TAC(SET_RULE
       `(!x:A. x IN s ==> (f:A->C) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]) in
  let C10_FROBENIUS_PUSHFORWARD_TWIST = prove
   (`!k' l' (h':C->D) fr g n d.
          field_extension (k',l') h' /\ algebraically_closed_field k' /\
          curve_over (k',l') h' /\
          ring_homomorphism (l',l') fr /\
          (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
          integral_extension (l',l') fr /\
          g IN group_carrier(curve_semilinear_group (k',l') h') /\ ~(n = 0) /\
          (!y. y IN ring_carrier l' ==> FST g (fr y) = ring_pow l' y n) /\
          d IN group_carrier(free_abelian_group {w | curve_place (k',l') h' w})
          ==> curve_divisor_pushforward (l',l') fr d =
              frag_extend (frag_of o IMAGE (FST g)) d`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[field_extension]
      (ASSUME `field_extension (k',l') (h':C->D)`)) THEN
    SUBGOAL_THEN
     `FST (g:(D->D)#(C->C)) permutes ring_carrier l' /\
      ring_homomorphism (l',l') (FST g)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_CURVE_SEMILINEAR_GROUP; ring_automorphism;
                    RING_ISOMORPHISM_IMP_MONOMORPHISM;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN ring_carrier l'
          ==> (fr:D->D) (FST (g:(D->D)#(C->C)) z) = ring_pow l' z n`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:D` THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th ->
        ONCE_REWRITE_TAC[GSYM(MATCH_MP PERMUTES_INJECTIVE th)]) THEN
      ASM_SIMP_TAC[PERMUTES_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_monomorphism (l',l') (fr:D->D)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l':D ring`; `l':D ring`; `fr:D->D`]
        FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1 l':D`) THEN
      ASM_SMT_TAC[RING_1; RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `field_extension (l',l') (fr:D->D)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `algebraic_extension (l',l') (fr:D->D)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[algebraic_extension] THEN
      ASM_SMT_TAC[INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC; integral_extension];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `(fr:D->D) o (h':C->D)`;
                   `h':C->D`] CURVE_PLACE_CONG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[o_THM]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `!w. w IN frag_support d
          ==> curve_divisor_pushforward (l',l') (fr:D->D) (frag_of w) =
              frag_of (IMAGE (FST (g:(D->D)#(C->C))) w)`
    MP_TAC THENL
     [X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `curve_place (k',l') (h':C->D) w` ASSUME_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET])
         THEN
        ASM_MESON_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l':D ring`; `h':C->D`;
                     `fr:D->D`; `w:D->bool`] CURVE_DIVISOR_PUSHFORWARD_RATIONAL)
                       THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
        ASM_SMT_TAC[CURVE_OVER_IMP];
        DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP)
        THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `x:D` THEN
      EQ_TAC THENL
       [STRIP_TAC THEN
        SUBGOAL_THEN `?z. z IN ring_carrier l' /\ FST (g:(D->D)#(C->C)) z = x`
        STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[PERMUTES_SURJECTIVE; PERMUTES_IN_IMAGE]; ALL_TAC] THEN
        EXISTS_TAC `z:D` THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[CURVE_PLACE_POW_IN];
        DISCH_THEN(X_CHOOSE_THEN `z:D` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `(z:D) IN ring_carrier l'` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[PERMUTES_IN_IMAGE] THEN
        ASM_SMT_TAC[CURVE_PLACE_POW_IN]];
      SIMP_TAC[curve_divisor_pushforward; FRAG_EXTEND_OF] THEN DISCH_TAC THEN
      MATCH_MP_TAC FRAG_EXTEND_EQ THEN ASM_SIMP_TAC[o_THM]]) in
  let C10_FIXED_CLASS_INVARIANT_DIVISOR = prove
   (`!k' l' (h':C->D) fr g q tr c.
          field_extension (k',l') h' /\ algebraically_closed_field k' /\
          curve_over (k',l') h' /\
          curve_lspace (k',l') h' frag_0 = IMAGE h' (ring_carrier k') /\
          ring_homomorphism (l',l') fr /\
          (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
          integral_extension (l',l') fr /\
          g IN group_carrier(curve_semilinear_group (k',l') h') /\ ~(q = 0) /\
          (!a. a IN ring_carrier k' ==> SND g a = ring_pow k' a q) /\
          (!y. y IN ring_carrier l' ==> FST g (fr y) = ring_pow l' y q) /\
          (!x. x IN ring_carrier l'
               ==> ?n. 0 < n /\
                       FST(group_pow (curve_semilinear_group (k',l') h') g n)
                        x = x) /\
          (!d. d IN group_carrier
                  (free_abelian_group {w | curve_place (k',l') h' w}) /\
               curve_divisor_degree (k',l') h' d = &0
               ==> tr (right_coset
                       (free_abelian_group {w | curve_place (k',l') h' w})
                       (curve_principal_divisors (k',l') h' INTER
                        {e | curve_divisor_degree (k',l') h' e = &0}) d) =
                   right_coset
                    (free_abelian_group {w | curve_place (k',l') h' w})
                    (curve_principal_divisors (k',l') h' INTER
                     {e | curve_divisor_degree (k',l') h' e = &0})
                    (curve_divisor_pushforward (l',l') fr d)) /\
          c IN group_carrier (curve_pic0 (k',l') h') /\ tr c = c
          ==> ?d. d IN group_carrier
                     (free_abelian_group {w | curve_place (k',l') h' w}) /\
                  curve_divisor_degree (k',l') h' d = &0 /\
                  frag_extend (frag_of o IMAGE (FST g)) d = d /\
                  c = right_coset
                       (free_abelian_group {w | curve_place (k',l') h' w})
                       (curve_principal_divisors (k',l') h' INTER
                        {e | curve_divisor_degree (k',l') h' e = &0}) d`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[field_extension]
      (ASSUME `field_extension (k',l') (h':C->D)`)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`] CURVE_PIC0_SUBGROUP)
      THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `c IN group_carrier (curve_pic0 (k',l') (h':C->D))` THEN
    ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `d0:(D->bool)frag` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_monomorphism (l',l') (fr:D->D)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l':D ring`; `l':D ring`; `fr:D->D`]
        FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1 l':D`) THEN
      ASM_SMT_TAC[RING_1; RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `field_extension (l',l') (fr:D->D)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `algebraic_extension (l',l') (fr:D->D)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[algebraic_extension] THEN
      ASM_SMT_TAC[INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC; integral_extension];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_divisor_pushforward (l',l') fr d0 =
      frag_extend (frag_of o IMAGE (FST (g:(D->D)#(C->C))))
                  (d0:(D->bool)frag)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC C10_FROBENIUS_PUSHFORWARD_TWIST THEN
      MAP_EVERY EXISTS_TAC [`k':C ring`; `h':C->D`; `q:num`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `frag_extend (frag_of o IMAGE (FST (g:(D->D)#(C->C))))
                  (d0:(D->bool)frag) IN
      group_carrier(free_abelian_group {w | curve_place (k',l') (h':C->D) w})`
    ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `(fr:D->D) o (h':C->D)`;
                     `h':C->D`] CURVE_PLACE_CONG) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[o_THM]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l':D ring`; `h':C->D`;
                     `fr:D->D`; `d0:(D->bool)frag`]
        CURVE_DIVISOR_PUSHFORWARD_DIVISOR) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `frag_sub (frag_extend (frag_of o IMAGE (FST (g:(D->D)#(C->C)))) d0)
               (d0:(D->bool)frag) IN curve_principal_divisors (k',l') (h':C->D)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`free_abelian_group {w | curve_place (k',l') (h':C->D) w}`;
        `curve_principal_divisors (k',l') (h':C->D) INTER
         {e | curve_divisor_degree (k',l') (h':C->D) e = &0}`;
        `frag_extend (frag_of o IMAGE (FST (g:(D->D)#(C->C)))) d0`;
        `d0:(D->bool)frag`] RIGHT_COSET_EQ) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC
        THENL
       [UNDISCH_TAC
         `(tr:((D->bool)frag->bool)->((D->bool)frag->bool)) c = c` THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; IN_INTER] THEN
        REWRITE_TAC[FRAG_MODULE
         `frag_add (x:(D->bool)frag) (frag_neg y) = frag_sub x y`] THEN
        SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `q:num`;
                   `g:(D->D)#(C->C)`; `d0:(D->bool)frag`]
      CURVE_DIVISOR_FROBENIUS_SEMILINEAR_FIXED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:(D->bool)frag` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `d:(D->bool)frag` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `curve_divisor_degree (k',l') (h':C->D) d = &0`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
                     `frag_sub d0 (d:(D->bool)frag)`]
        CURVE_PRINCIPAL_DIVISOR_DEGREE) THEN
      ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB] THEN INT_ARITH_TAC;
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL
       [`free_abelian_group {w | curve_place (k',l') (h':C->D) w}`;
        `curve_principal_divisors (k',l') (h':C->D) INTER
         {e | curve_divisor_degree (k',l') (h':C->D) e = &0}`;
        `d0:(D->bool)frag`; `d:(D->bool)frag`] RIGHT_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; IN_INTER; IN_ELIM_THM] THEN
    REWRITE_TAC[FRAG_MODULE
     `frag_add (x:(D->bool)frag) (frag_neg y) = frag_sub x y`] THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; INT_SUB_REFL]) in
  let C10_POW_FIXED_CONSTANTS = prove
   (`!k k' (i:A->C) a.
          field_extension (k,k') i /\ FINITE (ring_carrier k) /\
          algebraically_closed_field k' /\ a IN ring_carrier k' /\
          ring_pow k' a (CARD (ring_carrier k)) = a
          ==> a IN IMAGE i (ring_carrier k)`,
    REPEAT GEN_TAC THEN ABBREV_TAC `q = CARD(ring_carrier(k:A ring))` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `field (k:A ring) /\ field (k':C ring) /\
      ring_monomorphism (k,k') (i:A->C) /\ ring_homomorphism (k,k') i`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_0 k:A = ring_1 k)` ASSUME_TAC THENL
     [ASM_MESON_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
    SUBGOAL_THEN `1 < q` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`{ring_0 k:A, ring_1 k}`; `ring_carrier(k:A ring)`]
        CARD_SUBSET) THEN
      ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1; CARD_CLAUSES;
                   FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_num k' q = ring_0 (k':C ring)` ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_of_num k q = ring_0 (k:A ring)` ASSUME_TAC THENL
       [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN EXPAND_TAC "q" THEN
        ASM_SIMP_TAC[RING_CHAR_DIVIDES_ORDER];
        ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM; RING_HOMOMORPHISM_0]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `q:num`] FIELD_POW_FIXED_ROOTS_HAS_SIZE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `IMAGE (i:A->C) (ring_carrier k) =
      {a | a IN ring_carrier k' /\ ring_pow k' a q = a}`
    MP_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET_EQ THEN REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[HAS_SIZE];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `c:A` THEN DISCH_TAC THEN CONJ_TAC THENL
         [ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `i:A->C`]
          RING_HOMOMORPHISM_POW) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
        AP_TERM_TAC THEN EXPAND_TAC "q" THEN
        ASM_SIMP_TAC[FINITE_INTEGRAL_DOMAIN_POW_CARD;
          FIELD_IMP_INTEGRAL_DOMAIN];
        SUBGOAL_THEN `IMAGE (i:A->C) (ring_carrier k) HAS_SIZE q` MP_TAC THENL
         [MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
          CONJ_TAC THENL [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
          ASM_REWRITE_TAC[HAS_SIZE];
          ASM_MESON_TAC[HAS_SIZE]]];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM]]) in
  let C10_LINEARLY_DISJOINT =
    let USIMP_TAC ths =
      W(fun (asl,_) ->
        SIMP_TAC(ths @ map snd (filter (fun (s,_) -> s = "") asl))) in
    prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) (g:(D->D)#(C->C)).
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (k,k') i /\ field_extension (l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
          FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
          g IN group_carrier (curve_semilinear_group (k',l') h') /\
          (!x. x IN ring_carrier l ==> FST g (j x) = j x) /\
          (!a. a IN ring_carrier k'
               ==> SND g a = ring_pow k' a (CARD (ring_carrier k)))
          ==> !n (b:num->B) (c:num->C).
                (!m. m < n ==> b m IN ring_carrier l /\
                               c m IN ring_carrier k') /\
                (!c0. (!m. m < n ==> c0 m IN ring_carrier k) /\
                      ring_sum l {m | m < n} (\m. ring_mul l (h(c0 m)) (b m)) =
                      ring_0 l
                      ==> !m. m < n ==> c0 m = ring_0 k) /\
                ring_sum l' {m | m < n} (\m. ring_mul l' (h'(c m)) (j(b m))) =
                ring_0 l'
                ==> !m. m < n ==> c m = ring_0 k'`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_CURVE_SEMILINEAR_GROUP] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `field (k:A ring) /\ field (l:B ring) /\ field (k':C ring) /\
      field (l':D ring) /\
      ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (k',l') (h':C->D) /\
      ring_homomorphism (k,k') (i:A->C) /\ ring_homomorphism (l,l') (j:B->D) /\
      ring_monomorphism (l,l') j /\
      ring_homomorphism (l',l') (FST(g:(D->D)#(C->C)))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                    ring_automorphism; RING_ISOMORPHISM_IMP_MONOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l) /\
      (!x. x IN ring_carrier k' ==> (h':C->D) x IN ring_carrier l') /\
      (!x. x IN ring_carrier k ==> (i:A->C) x IN ring_carrier k') /\
      (!x. x IN ring_carrier l ==> (j:B->D) x IN ring_carrier l') /\
      (!x. x IN ring_carrier l'
           ==> FST(g:(D->D)#(C->C)) x IN ring_carrier l')`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
    INDUCT_TAC THENL [REWRITE_TAC[LT]; FIRST_X_ASSUM(LABEL_TAC "ih")] THEN
    MAP_EVERY X_GEN_TAC [`b:num->B`; `c:num->C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "ind") (LABEL_TAC "rel"))) THEN
    SUBGOAL_THEN
     `(!f:num->D. f n = ring_0 l'
           ==> ring_sum l' {m | m < SUC n} f = ring_sum l' {m | m < n} f) /\
      (!f:num->B. f n = ring_0 l
           ==> ring_sum l {m | m < SUC n} f = ring_sum l {m | m < n} f)`
    (CONJUNCTS_THEN2 (LABEL_TAC "zl'") (LABEL_TAC "zl")) THENL
     [CONJ_TAC THEN
      (GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
       REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
       CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
       X_GEN_TAC `x:num` THEN STRIP_TAC THEN
       SUBGOAL_THEN `x:num = n` SUBST1_TAC THENL
        [UNDISCH_TAC `x < SUC n` THEN UNDISCH_TAC `~((x:num) < n)` THEN
         REWRITE_TAC[LT] THEN MESON_TAC[];
         ASM_REWRITE_TAC[]]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c0. (!m. m < n ==> c0 m IN ring_carrier k) /\
           ring_sum l {m | m < n}
             (\m. ring_mul l ((h:A->B)(c0 m)) ((b:num->B) m)) = ring_0 l
           ==> !m. m < n ==> c0 m = ring_0 (k:A ring)`
    (LABEL_TAC "indn") THENL
     [X_GEN_TAC `c0:num->A` THEN STRIP_TAC THEN
      USE_THEN "ind" (MP_TAC o SPEC
        `\m. if m < n then (c0:num->A) m else ring_0 k`) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [GEN_TAC THEN COND_CASES_TAC THEN USIMP_TAC[RING_0]; ALL_TAC] THEN
        TRANS_TAC EQ_TRANS
         `ring_sum l {m | m < n}
            (\m. ring_mul l ((h:A->B)(c0 m)) ((b:num->B) m))` THEN
        CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
        TRANS_TAC EQ_TRANS
         `ring_sum l {m | m < n}
            (\m. ring_mul l ((h:A->B)(if m < n then (c0:num->A) m
                                      else ring_0 k))
                   ((b:num->B) m))` THEN
        CONJ_TAC THENL
         [USE_THEN "zl" MATCH_MP_TAC THEN REWRITE_TAC[LT_REFL] THEN
          USIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
            `ring_homomorphism (k,l) (h:A->B)`); RING_MUL_LZERO;
                       ARITH_RULE `n < SUC n`];
          MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM]];
        DISCH_TAC THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
        USIMP_TAC[ARITH_RULE `m < n ==> m < SUC n`]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. m < SUC n ==> (h':C->D)((c:num->C) m) IN ring_carrier l' /\
                        (j:B->D)((b:num->B) m) IN ring_carrier l'`
    ASSUME_TAC THENL [USIMP_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(c:num->C) n = ring_0 k'` THENL
     [USE_THEN "ih" (MP_TAC o SPECL [`b:num->B`; `c:num->C`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [X_GEN_TAC `m:num` THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
          UNDISCH_TAC `(m:num) < n` THEN ARITH_TAC;
          USE_THEN "indn" ACCEPT_TAC;
          USE_THEN "rel" (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
          CONV_TAC SYM_CONV THEN USE_THEN "zl'" MATCH_MP_TAC THEN
          USIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
            `ring_homomorphism (k',l') (h':C->D)`); RING_MUL_LZERO;
                       ARITH_RULE `n < SUC n`]];
        DISCH_TAC THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
        ASM_CASES_TAC `m:num = n` THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `m < SUC n` THEN
        UNDISCH_TAC `~(m:num = n)` THEN REWRITE_TAC[LT] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:num->C) n IN ring_carrier k'` ASSUME_TAC THENL
     [USIMP_TAC[ARITH_RULE `n < SUC n`]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?e. e IN ring_carrier k' /\ ring_mul k' e ((c:num->C) n) = ring_1 k'`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `field (k':C ring)` THEN REWRITE_TAC[field] THEN
      DISCH_THEN(MP_TAC o SPEC `(c:num->C) n` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `y:C` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. m < SUC n ==> ring_mul k' e ((c:num->C) m) IN ring_carrier k' /\
                        (h':C->D)(ring_mul k' e (c m)) IN ring_carrier l'`
    ASSUME_TAC THENL [USIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum l' {m | m < SUC n}
        (\m. ring_mul l' ((h':C->D)(ring_mul k' e ((c:num->C) m)))
                         ((j:B->D)((b:num->B) m))) = ring_0 l'`
    (LABEL_TAC "rel1") THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum l' {m | m < SUC n}
         (\m. ring_mul l' ((h':C->D) e)
               (ring_mul l' (h'((c:num->C) m)) ((j:B->D)((b:num->B) m))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `m:num` THEN DISCH_TAC THEN
        USIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
          `ring_homomorphism (k',l') (h':C->D)`); RING_MUL_ASSOC; RING_MUL];
        MP_TAC(ISPECL [`l':D ring`;
          `\m. ring_mul l' ((h':C->D)((c:num->C) m)) ((j:B->D)((b:num->B) m))`;
          `(h':C->D) e`; `{m:num | m < SUC n}`] RING_SUM_LMUL) THEN
        REWRITE_TAC[] THEN ANTS_TAC THENL
         [USIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
          DISCH_THEN SUBST1_TAC THEN USE_THEN "rel" SUBST1_TAC THEN
          USIMP_TAC[RING_MUL_RZERO]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum l' {m | m < SUC n}
        (\m. ring_mul l'
              ((h':C->D)(ring_pow k' (ring_mul k' e ((c:num->C) m))
                                     (CARD(ring_carrier (k:A ring)))))
              ((j:B->D)((b:num->B) m))) = ring_0 l'`
    (LABEL_TAC "rel2") THENL
     [TRANS_TAC EQ_TRANS
       `FST(g:(D->D)#(C->C)) (ring_sum l' {m | m < SUC n}
          (\m. ring_mul l' ((h':C->D)(ring_mul k' e ((c:num->C) m)))
                           ((j:B->D)((b:num->B) m))))` THEN
      CONJ_TAC THENL
       [W(MP_TAC o PART_MATCH (lhand o rand)
          (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
            `ring_homomorphism (l',l') (FST(g:(D->D)#(C->C)))`)) o
          rand o snd) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
          USIMP_TAC[RING_MUL];
          DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
        X_GEN_TAC `m:num` THEN DISCH_TAC THEN
        USIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
          `ring_homomorphism (l',l') (FST(g:(D->D)#(C->C)))`); RING_MUL];
        USE_THEN "rel1" SUBST1_TAC THEN
        USIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
            `ring_homomorphism (l',l') (FST(g:(D->D)#(C->C)))`)]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. m < SUC n
          ==> ring_pow k' (ring_mul k' e ((c:num->C) m))
                          (CARD(ring_carrier (k:A ring))) IN ring_carrier k' /\
              (h':C->D)(ring_pow k' (ring_mul k' e (c m))
                          (CARD(ring_carrier k))) IN ring_carrier l'`
    ASSUME_TAC THENL
     [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_pow k' (ring_mul k' e ((c:num->C) m))
                    (CARD(ring_carrier (k:A ring))) IN ring_carrier k'`
      ASSUME_TAC THENL [USIMP_TAC[RING_POW]; USIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum l' {m | m < SUC n}
        (\m. ring_mul l'
              ((h':C->D)(ring_sub k'
                 (ring_pow k' (ring_mul k' e ((c:num->C) m))
                              (CARD(ring_carrier (k:A ring))))
                 (ring_mul k' e (c m))))
              ((j:B->D)((b:num->B) m))) = ring_0 l'`
    (LABEL_TAC "rel3") THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum l' {m | m < SUC n}
         (\m. ring_sub l'
               (ring_mul l'
                 ((h':C->D)(ring_pow k' (ring_mul k' e ((c:num->C) m))
                                        (CARD(ring_carrier (k:A ring)))))
                 ((j:B->D)((b:num->B) m)))
               (ring_mul l' (h'(ring_mul k' e (c m))) (j(b m))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `m:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `ring_pow k' (ring_mul k' e ((c:num->C) m))
                      (CARD(ring_carrier (k:A ring))) IN ring_carrier k' /\
          ring_mul k' e (c m) IN ring_carrier k' /\
          (h':C->D)(ring_pow k' (ring_mul k' e (c m))
                      (CARD(ring_carrier k))) IN ring_carrier l' /\
          h'(ring_mul k' e (c m)) IN ring_carrier l' /\
          (j:B->D)((b:num->B) m) IN ring_carrier l'`
        MP_TAC THENL [USIMP_TAC[]; ALL_TAC] THEN
        SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
          `ring_homomorphism (k',l') (h':C->D)`); RING_SUB_RDISTRIB];
        MP_TAC(ISPECL [`l':D ring`; `\m. ring_mul l'
                 ((h':C->D)(ring_pow k' (ring_mul k' e ((c:num->C) m))
                                        (CARD(ring_carrier (k:A ring)))))
                 ((j:B->D)((b:num->B) m))`; `\m. ring_mul l' ((h':C->D)(ring_mul
                   k' e ((c:num->C) m)))
                            ((j:B->D)((b:num->B) m))`; `{m:num | m < SUC n}`]
          RING_SUM_SUB) THEN
        REWRITE_TAC[] THEN ANTS_TAC THENL
         [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
          USIMP_TAC[RING_MUL];
          DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "rel1" (fun th1 -> USE_THEN "rel2" (fun th2 ->
          REWRITE_TAC[th1; th2])) THEN
        SIMP_TAC[RING_SUB_REFL; RING_0]];
      ALL_TAC] THEN
    USE_THEN "ih" (MP_TAC o SPECL
     [`b:num->B`;
      `\m. ring_sub k' (ring_pow k' (ring_mul k' e ((c:num->C) m))
                                 (CARD(ring_carrier (k:A ring))))
                       (ring_mul k' e (c m))`]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `m < SUC n` ASSUME_TAC THENL
         [UNDISCH_TAC `(m:num) < n` THEN ARITH_TAC; ALL_TAC] THEN
        USIMP_TAC[RING_SUB];
        USE_THEN "indn" ACCEPT_TAC;
        USE_THEN "rel3" (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
        CONV_TAC SYM_CONV THEN USE_THEN "zl'" MATCH_MP_TAC THEN
        REWRITE_TAC[] THEN ASM_REWRITE_TAC[RING_POW_ONE] THEN
        SIMP_TAC[RING_SUB_REFL; RING_1; MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
          `ring_homomorphism (k',l') (h':C->D)`)] THEN
        MATCH_MP_TAC RING_MUL_LZERO THEN
        USIMP_TAC[ARITH_RULE `n < SUC n`]];
      DISCH_THEN(LABEL_TAC "ihs")] THEN
    SUBGOAL_THEN
     `!m. m < SUC n ==> ?a. a IN ring_carrier k /\
                            (i:A->C) a = ring_mul k' e ((c:num->C) m)`
    MP_TAC THENL
     [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `m:num = n` THENL
       [EXISTS_TAC `ring_1 (k:A ring)` THEN
        ASM_REWRITE_TAC[RING_1; MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
          `ring_homomorphism (k,k') (i:A->C)`)];
        ALL_TAC] THEN
      SUBGOAL_THEN `(m:num) < n` ASSUME_TAC THENL
       [UNDISCH_TAC `m < SUC n` THEN UNDISCH_TAC `~(m:num = n)` THEN
        REWRITE_TAC[LT] THEN MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul k' e ((c:num->C) m) IN ring_carrier k' /\
        ring_pow k' (ring_mul k' e (c m)) (CARD(ring_carrier (k:A ring)))
        IN ring_carrier k'`
      STRIP_ASSUME_TAC THENL [USIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `i:A->C`;
                     `ring_mul k' e ((c:num->C) m)`] C10_POW_FIXED_CONSTANTS)
                       THEN
      ASM_REWRITE_TAC[IN_IMAGE] THEN ANTS_TAC THENL
       [MP_TAC(ISPECL [`k':C ring`;
          `ring_pow k' (ring_mul k' e ((c:num->C) m))
                       (CARD(ring_carrier (k:A ring)))`;
          `ring_mul k' e ((c:num->C) m)`] RING_SUB_EQ_0) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        USE_THEN "ihs" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MESON_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `c0:num->A`) THEN
    USE_THEN "ind" (MP_TAC o SPEC `c0:num->A`) THEN ANTS_TAC THENL
     [CONJ_TAC THENL [USIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!x y. x IN ring_carrier l /\ y IN ring_carrier l /\
              (j:B->D) x = j y ==> x = y`
      MATCH_MP_TAC THENL
       [MP_TAC(ASSUME `ring_monomorphism (l,l') (j:B->D)`) THEN
        REWRITE_TAC[ring_monomorphism] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
        ALL_TAC] THEN
      REWRITE_TAC[RING_SUM; RING_0; MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
            `ring_homomorphism (l,l') (j:B->D)`)] THEN
      W(MP_TAC o PART_MATCH (lhand o rand)
        (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
          `ring_homomorphism (l,l') (j:B->D)`)) o lhand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        USIMP_TAC[RING_MUL];
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "rel1" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS
       `ring_mul l' ((j:B->D)((h:A->B)((c0:num->A) m))) (j((b:num->B) m))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
          `ring_homomorphism (l,l') (j:B->D)`)) THEN USIMP_TAC[];
        AP_THM_TAC THEN AP_TERM_TAC THEN USIMP_TAC[]];
      DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
      REWRITE_TAC[ARITH_RULE `n < SUC n`] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
      REWRITE_TAC[ARITH_RULE `n < SUC n`] THEN
      ASM_REWRITE_TAC[RING_0; MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
            `ring_homomorphism (k,k') (i:A->C)`)] THEN
      MESON_TAC[field; ASSUME `field (k':C ring)`]]) in
  let C10_TWIST_SUBGROUP_FIXES_BASE = prove
   (`!k' l' (h':C->D) l (j:B->D) g.
          g IN group_carrier(curve_semilinear_group (k',l') h') /\
          (!x. x IN ring_carrier l ==> FST g (j x) = j x)
          ==> group_carrier
               (subgroup_generated (curve_semilinear_group (k',l') h') {g})
              subgroup_of curve_semilinear_group (k',l') h' /\
              (!g' x. g' IN group_carrier
                       (subgroup_generated (curve_semilinear_group (k',l') h')
                         {g}) /\
                      x IN ring_carrier l
                      ==> FST g' (j x) = j x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!g'. g' IN group_carrier
              (subgroup_generated (curve_semilinear_group (k',l') (h':C->D))
                {g})
           ==> g' IN group_carrier(curve_semilinear_group (k',l') h') /\
               !x. x IN ring_carrier l ==> FST g' ((j:B->D) x) = j x`
    (fun th -> MESON_TAC[th]) THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INDUCT THEN
    CONJ_TAC THENL [REWRITE_TAC[IN_SING] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GROUP_ID; CURVE_SEMILINEAR_GROUP_ID_COMPONENTS; I_THM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [    X_GEN_TAC `x:(D->D)#(C->C)` THEN STRIP_TAC THEN
       ASM_SIMP_TAC[GROUP_INV] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `x:(D->D)#(C->C)`]
        CURVE_SEMILINEAR_GROUP_INV_COMPONENTS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o C AP_THM `(j:B->D) y` o CONJUNCT1) THEN
      ASM_SIMP_TAC[o_THM; I_THM];
      MAP_EVERY X_GEN_TAC [`x:(D->D)#(C->C)`; `y:(D->D)#(C->C)`] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; CURVE_SEMILINEAR_GROUP_MUL_COMPONENTS; o_THM]]) in
  let C10_FIXED_DIVISOR_DESCENT = prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) (g:(D->D)#(C->C)) d.
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (k,k') i /\ field_extension (l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
          FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
          algebraic_extension (k,k') i /\ algebraic_extension (l,l') j /\
          curve_over (k,l) h /\ curve_over (k',l') h' /\
          finitely_generated_extension (k,l) h /\
          subfield_generated l'
           (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
          g IN group_carrier (curve_semilinear_group (k',l') h') /\
          (!x. x IN ring_carrier l ==> FST g (j x) = j x) /\
          (!a. a IN ring_carrier k'
               ==> SND g a = ring_pow k' a (CARD (ring_carrier k))) /\
          d IN group_carrier
                (free_abelian_group {w | curve_place (k',l') h' w}) /\
          frag_extend (frag_of o IMAGE (FST g)) d = d
          ==> ?d0. d0 IN group_carrier
                          (free_abelian_group {v | curve_place (k,l) h v}) /\
                   curve_divisor_pullback (k,l,l') h j d0 = d`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `l:B ring`; `j:B->D`;
                   `g:(D->D)#(C->C)`] C10_TWIST_SUBGROUP_FIXES_BASE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(g:(D->D)#(C->C)) IN group_carrier
        (subgroup_generated (curve_semilinear_group (k',l') (h':C->D)) {g})`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
      ALL_TAC] THEN
    SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_FIELD_IMP_PERFECT THEN
      MESON_TAC[field_extension;
                ASSUME `field_extension (k:A ring,l:B ring) (h:A->B)`;
                ASSUME `FINITE(ring_carrier(k:A ring))`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
      `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `g:(D->D)#(C->C)`]
      C10_LINEARLY_DISJOINT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!a. a IN ring_carrier k' /\
          (!g'. g' IN group_carrier
                  (subgroup_generated
                    (curve_semilinear_group (k',l') (h':C->D)) {g})
                ==> SND g' a = a)
          ==> a IN IMAGE (i:A->C) (ring_carrier k)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC C10_POW_FIXED_CONSTANTS THEN
      EXISTS_TAC `k':C ring` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:(D->D)#(C->C)`) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(MESON[] `!x y z:C. x = y ==> x = z ==> y = z`) THEN
      MATCH_MP_TAC(ASSUME `!a. a IN ring_carrier k'
        ==> SND (g:(D->D)#(C->C)) a =
            ring_pow k' a (CARD (ring_carrier (k:A ring)))`) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g'. g' IN group_carrier
             (subgroup_generated
               (curve_semilinear_group (k',l') (h':C->D)) {g})
           ==> frag_extend (frag_of o IMAGE (FST g')) d = d`
    ASSUME_TAC THENL
     [X_GEN_TAC `g':(D->D)#(C->C)` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`curve_semilinear_group (k',l') (h':C->D)`;
        `group_stabilizer (curve_semilinear_group (k',l') (h':C->D))
          (\g:(D->D)#(C->C). frag_extend (frag_of o IMAGE (FST g)))
          (d:(D->bool)frag)`;
        `{g:(D->D)#(C->C)}`] SUBGROUP_GENERATED_MINIMAL) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [ASM_REWRITE_TAC[SING_SUBSET; group_stabilizer; IN_ELIM_THM];
          MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
          EXISTS_TAC `group_carrier(free_abelian_group
                       {w | curve_place (k',l') (h':C->D) w})` THEN
          ASM_REWRITE_TAC[CURVE_DIVISOR_SEMILINEAR_ACTION]];
        REWRITE_TAC[SUBSET; group_stabilizer; IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `g':(D->D)#(C->C)`) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
      `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
      `group_carrier(subgroup_generated
         (curve_semilinear_group (k',l') (h':C->D)) {g:(D->D)#(C->C)})`;
      `d:(D->bool)frag`] CURVE_BASE_CHANGE_DIVISOR_GALOIS_DESCENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[EXISTS_UNIQUE_THM])) in
  let C10_FRAG_IMAGE_FIXED = prove
   (`!k l (h:A->B) (g:(B->B)#(A->A)) e.
          g IN group_carrier(curve_semilinear_group (k,l) h) /\
          e IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
          (!w. curve_place (k,l) h w
               ==> dest_frag e (IMAGE (FST g) w) = dest_frag e w)
          ==> frag_extend (frag_of o IMAGE (FST g)) e = e`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_CURVE_SEMILINEAR_GROUP] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fix"))) THEN
    SUBGOAL_THEN `?s'. ring_isomorphisms (l,l) (FST(g:(B->B)#(A->A)),s')`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; ring_isomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. curve_place (k,l) (h:A->B) w
          ==> curve_place (k,l) h (IMAGE (FST(g:(B->B)#(A->A))) w)`
    (LABEL_TAC "pg") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_IMAGE THEN
      EXISTS_TAC `SND(g:(B->B)#(A->A))` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. curve_place (k,l) (h:A->B) w ==> curve_place (k,l) h (IMAGE s' w)`
    (LABEL_TAC "ps") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_IMAGE_INVERSE THEN
      MAP_EVERY EXISTS_TAC
       [`FST(g:(B->B)#(A->A))`; `SND(g:(B->B)#(A->A))`] THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `FST(g:(B->B)#(A->A))`; `e:(B->bool)frag`]
           CURVE_DIVISOR_IMAGE_GEN) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ASSUME
     `e IN group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B)
       w})`) THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
    DISCH_THEN(LABEL_TAC "se") THEN DISCH_THEN(LABEL_TAC "sa") THEN
    REWRITE_TAC[FRAG_EQ; FUN_EQ_THM] THEN
    X_GEN_TAC `w:B->bool` THEN
    ASM_CASES_TAC `curve_place (k,l) (h:A->B) w` THENL
     [ALL_TAC;
      MAP_EVERY (fun s -> USE_THEN s (MP_TAC o SPEC `w:B->bool`)) ["se"; "sa"]
        THEN
      REWRITE_TAC[ASSUME `~curve_place (k,l) (h:A->B) w`] THEN MESON_TAC[]] THEN
    SUBGOAL_THEN `w = IMAGE (FST(g:(B->B)#(A->A))) (IMAGE (s':B->B) w)`
    SUBST1_TAC THENL
     [MP_TAC(SPEC `w:B->bool`
       (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_PLACE_IMP)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      UNDISCH_TAC `ring_isomorphisms (l,l) (FST(g:(B->B)#(A->A)),s')` THEN
      REWRITE_TAC[ring_isomorphisms] THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM IMAGE_o] THEN
      MATCH_MP_TAC(SET_RULE `(!y:B. y IN w ==> f y = y) ==> w = IMAGE f w`) THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `(w:B->bool) SUBSET ring_carrier l` THEN
      UNDISCH_TAC `(y:B) IN w` THEN SET_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CURVE_DIVISOR_IMAGE_APPLY o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "ps" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "fix" MATCH_MP_TAC THEN
    USE_THEN "ps" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) in
  let C10_PULLBACK_TWIST_FIXED = prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) (g:(D->D)#(C->C)) d0.
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (k,k') i /\ field_extension (l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
          algebraic_extension (k,k') i /\ separable_extension (k,k') i /\
          algebraic_extension (l,l') j /\
          curve_has_principal_divisors (k',l') h' /\
          subring_generated l'
           (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l' /\
          g IN group_carrier (curve_semilinear_group (k',l') h') /\
          (!x. x IN ring_carrier l ==> FST g (j x) = j x) /\
          curve_divisor_pullback (k,l,l') h j d0 IN
          group_carrier(free_abelian_group {w | curve_place (k',l') h' w})
          ==> frag_extend (frag_of o IMAGE (FST g))
               (curve_divisor_pullback (k,l,l') h j d0) =
              curve_divisor_pullback (k,l,l') h j d0`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC C10_FRAG_IMAGE_FIXED THEN
    MAP_EVERY EXISTS_TAC [`k':C ring`; `l':D ring`; `h':C->D`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [IN_CURVE_SEMILINEAR_GROUP]) THEN
    X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_place (k',l') (h':C->D) (IMAGE (FST(g:(D->D)#(C->C))) w)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN
      EXISTS_TAC `SND(g:(D->D)#(C->C))` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN ring_carrier l /\
           (j:B->D) x IN IMAGE (FST(g:(D->D)#(C->C))) w} =
      {x | x IN ring_carrier l /\ j x IN w}`
    ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `x:B` THEN
      ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `FST(g:(D->D)#(C->C)) (j(x:B)) = j x` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`FST(g:(D->D)#(C->C))`; `ring_carrier(l':D ring)`]
             PERMUTES_INJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `i:A->C`; `j:B->D`; `d0:(B->bool)frag`;
                   `w:D->bool`; `{x | x IN ring_carrier l /\ (j:B->D) x IN w}`]
           CURVE_CONSTANT_EXTENSION_PULLBACK_AT) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `i:A->C`; `j:B->D`; `d0:(B->bool)frag`;
                   `IMAGE (FST(g:(D->D)#(C->C))) w`;
                   `{x | x IN ring_carrier l /\ (j:B->D) x IN w}`]
           CURVE_CONSTANT_EXTENSION_PULLBACK_AT) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC) in
  let C10_PIC0_FIXED_IMAGE = prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) fr tr (g:(D->D)#(C->C)).
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (k,k') i /\ field_extension (l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
          FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
          curve_over (k,l) h /\ curve_over (k',l') h' /\
          finitely_generated_extension (k,l) h /\
          perfect_field k /\ algebraic_extension (k,k') i /\
          separable_extension (k,k') i /\ algebraic_extension (l,l') j /\
          curve_has_principal_divisors (k',l') h' /\
          subring_generated l'
           (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l' /\
          subfield_generated l'
           (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
          (!y. algebraic_over (k,l) h y ==> y IN IMAGE h (ring_carrier k)) /\
          curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
          curve_lspace (k',l') h' frag_0 = IMAGE h' (ring_carrier k') /\
          ring_homomorphism (l',l') fr /\
          (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
          integral_extension (l',l') fr /\
          g IN group_carrier(curve_semilinear_group (k',l') h') /\
          (!x. x IN ring_carrier l ==> FST g (j x) = j x) /\
          (!a. a IN ring_carrier k'
               ==> SND g a = ring_pow k' a (CARD (ring_carrier k))) /\
          (!y. y IN ring_carrier l'
               ==> FST g (fr y) = ring_pow l' y (CARD (ring_carrier k))) /\
          (!x. x IN ring_carrier l'
               ==> ?n. 0 < n /\
                       FST(group_pow (curve_semilinear_group (k',l') h') g n)
                        x = x) /\
          (!d. d IN group_carrier
                  (free_abelian_group {w | curve_place (k',l') h' w}) /\
               curve_divisor_degree (k',l') h' d = &0
               ==> tr (right_coset
                       (free_abelian_group {w | curve_place (k',l') h' w})
                       (curve_principal_divisors (k',l') h' INTER
                        {e | curve_divisor_degree (k',l') h' e = &0}) d) =
                   right_coset
                    (free_abelian_group {w | curve_place (k',l') h' w})
                    (curve_principal_divisors (k',l') h' INTER
                     {e | curve_divisor_degree (k',l') h' e = &0})
                    (curve_divisor_pushforward (l',l') fr d))
          ==> {c | c IN group_carrier (curve_pic0 (k',l') h') /\ tr c = c} =
              IMAGE (\d. right_coset
                          (free_abelian_group {w | curve_place (k',l') h' w})
                          (curve_principal_divisors (k',l') h' INTER
                           {e | curve_divisor_degree (k',l') h' e = &0})
                          (curve_divisor_pullback (k,l,l') h j d))
                    {d | d IN group_carrier
                            (free_abelian_group {w | curve_place (k,l) h w}) /\
                         curve_divisor_degree (k,l) h d = &0}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!w. curve_place (k,l') ((j:B->D) o (h:A->B)) w <=>
          curve_place (k',l') (h':C->D) w`
    (LABEL_TAC "same") THENL
     [GEN_TAC THEN MATCH_MP_TAC CURVE_CONSTANT_EXTENSION_PLACES_SAME THEN
      EXISTS_TAC `i:A->C` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!d. curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d IN
          group_carrier(free_abelian_group {w | curve_place (k',l') (h':C->D)
            w})`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                     `h':C->D`; `i:A->C`; `j:B->D`; `d:(B->bool)frag`]
             CURVE_CONSTANT_EXTENSION_PULLBACK) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      USE_THEN "same" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `i:A->C`; `j:B->D`]
           CURVE_CONSTANT_EXTENSION_DEGREE_FORMULA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "deg")] THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[field_extension]
      (ASSUME `field_extension (k',l') (h':C->D)`)) THEN
    SUBGOAL_THEN `~(CARD (ring_carrier k:A->bool) = 0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `ring_0 k:A` THEN REWRITE_TAC[RING_0]; ALL_TAC] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    BETA_TAC THEN
    X_GEN_TAC `c:(D->bool)frag->bool` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`;
                     `g:(D->D)#(C->C)`; `CARD(ring_carrier k:A->bool)`;
                     `tr:((D->bool)frag->bool)->((D->bool)frag->bool)`;
                     `c:(D->bool)frag->bool`]
             C10_FIXED_CLASS_INVARIANT_DIVISOR) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:(D->bool)frag` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                     `h':C->D`; `i:A->C`; `j:B->D`; `g:(D->D)#(C->C)`;
                     `d:(D->bool)frag`] C10_FIXED_DIVISOR_DESCENT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `d0:(B->bool)frag` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `d0:(B->bool)frag` THEN ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "deg" (MP_TAC o SPEC `d0:(B->bool)frag`) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `d0:(B->bool)frag` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `curve_divisor_pushforward (l',l') fr
         (curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d0) =
        frag_extend (frag_of o IMAGE (FST (g:(D->D)#(C->C))))
         (curve_divisor_pullback (k,l,l') h j d0)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC C10_FROBENIUS_PUSHFORWARD_TWIST THEN
        MAP_EVERY EXISTS_TAC
         [`k':C ring`; `h':C->D`; `CARD(ring_carrier k:A->bool)`] THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `frag_extend (frag_of o IMAGE (FST (g:(D->D)#(C->C))))
         (curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d0) =
        curve_divisor_pullback (k,l,l') h j d0`
      ASSUME_TAC THENL
       [MATCH_MP_TAC C10_PULLBACK_TWIST_FIXED THEN
        MAP_EVERY EXISTS_TAC [`k':C ring`; `h':C->D`; `i:A->C`] THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN
        EXISTS_TAC `curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d0` THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]]]) in
  let C10_PULLBACK_PRINCIPAL = prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) d.
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (k,k') i /\ field_extension (l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
          algebraic_extension (k,k') i /\ separable_extension (k,k') i /\
          algebraic_extension (l,l') j /\
          curve_has_principal_divisors (k',l') h' /\
          subring_generated l'
           (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l' /\
          d IN curve_principal_divisors (k,l) h
          ==> curve_divisor_pullback (k,l,l') h j d IN
              curve_principal_divisors (k',l') h'`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!w. curve_place (k,l') ((j:B->D) o (h:A->B)) w <=>
          curve_place (k',l') (h':C->D) w`
    (LABEL_TAC "same") THENL
     [GEN_TAC THEN MATCH_MP_TAC CURVE_CONSTANT_EXTENSION_PLACES_SAME THEN
      EXISTS_TAC `i:A->C` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `i:A->C`; `j:B->D`; `d:(B->bool)frag`]
           CURVE_CONSTANT_EXTENSION_PULLBACK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    USE_THEN "same" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
    UNDISCH_TAC `d IN curve_principal_divisors (k,l) (h:A->B)` THEN
    REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `f:B`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `(j:B->D) f` THEN
    SUBGOAL_THEN `ring_monomorphism(l,l') (j:B->D)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `(j:B->D) f IN ring_carrier l' /\ ~(j f = ring_0 l')`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_monomorphism(l,l') (j:B->D)` THEN
      UNDISCH_TAC `~(f = ring_0 (l:B ring))` THEN
      UNDISCH_TAC `(f:B) IN ring_carrier l` THEN
      SMT_TAC[ring_monomorphism; RING_HOMOMORPHISM_0; RING_0;
                RING_HOMOMORPHISM_IN_CARRIER];
      ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
    ABBREV_TAC `v = {x | x IN ring_carrier l /\ (j:B->D) x IN w}` THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) v` ASSUME_TAC THENL
     [EXPAND_TAC "v" THEN MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN
      EXISTS_TAC `l':D ring` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "same" (fun th -> ASM_REWRITE_TAC[th]); ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `i:A->C`; `j:B->D`; `d:(B->bool)frag`;
                   `w:D->bool`; `v:B->bool`]
           CURVE_CONSTANT_EXTENSION_PULLBACK_AT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `i:A->C`; `j:B->D`; `v:B->bool`; `w:D->bool`]
           CURVE_CONSTANT_EXTENSION_ORD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> ASM_SIMP_TAC[th])])
      in
  let C10_PULLBACK_CLASS_IFF = prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) d.
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (k,k') i /\ field_extension (l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
          perfect_field k /\ algebraic_extension (k,k') i /\
          separable_extension (k,k') i /\ algebraic_extension (l,l') j /\
          finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
          curve_over (k',l') h' /\ curve_has_principal_divisors (k',l') h' /\
          subring_generated l'
           (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l' /\
          (!y. algebraic_over (k,l) h y ==> y IN IMAGE h (ring_carrier k)) /\
          curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
          d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
          ==> (curve_divisor_pullback (k,l,l') h j d IN
               curve_principal_divisors (k',l') h' INTER
               {e | curve_divisor_degree (k',l') h' e = &0} <=>
               d IN curve_principal_divisors (k,l) h INTER
               {e | curve_divisor_degree (k,l) h e = &0})`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `i:A->C`; `j:B->D`]
           CURVE_CONSTANT_EXTENSION_DEGREE_FORMULA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> ASM_SIMP_TAC[th])]
      THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [MATCH_MP_TAC CURVE_CONSTANT_EXTENSION_PRINCIPAL_DESCENT THEN
      MAP_EVERY EXISTS_TAC
       [`k':C ring`; `l':D ring`; `h':C->D`; `i:A->C`; `j:B->D`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC C10_PULLBACK_PRINCIPAL THEN EXISTS_TAC `i:A->C` THEN
      ASM_REWRITE_TAC[]]) in
  let C10_PULLBACK_SUB = prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) x y.
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (k,k') i /\ field_extension (l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
          algebraic_extension (k,k') i /\ separable_extension (k,k') i /\
          algebraic_extension (l,l') j /\
          curve_has_principal_divisors (k',l') h' /\
          subring_generated l'
           (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l'
          ==> curve_divisor_pullback (k,l,l') h j (frag_sub x y) =
              frag_sub (curve_divisor_pullback (k,l,l') h j x)
                       (curve_divisor_pullback (k,l,l') h j y)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[FRAG_EQ; FUN_EQ_THM; DEST_FRAG_SUB] THEN
    BETA_TAC THEN X_GEN_TAC `w:D->bool` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `i:A->C`; `j:B->D`]
           CURVE_CONSTANT_EXTENSION_PULLBACK) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[DEST_FRAG_SUB] THEN BETA_TAC THEN
    COND_CASES_TAC THEN INT_ARITH_TAC) in
  let C10_PULLBACK_COSET_IFF = prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) x y.
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (k,k') i /\ field_extension (l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
          perfect_field k /\ algebraic_extension (k,k') i /\
          separable_extension (k,k') i /\ algebraic_extension (l,l') j /\
          finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
          curve_over (k',l') h' /\ curve_has_principal_divisors (k',l') h' /\
          subring_generated l'
           (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l' /\
          (!y. algebraic_over (k,l) h y ==> y IN IMAGE h (ring_carrier k)) /\
          curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
          x IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
          y IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
          ==> (right_coset (free_abelian_group {w | curve_place (k,l) h w})
                (curve_principal_divisors (k,l) h INTER
                 {e | curve_divisor_degree (k,l) h e = &0}) x =
               right_coset (free_abelian_group {w | curve_place (k,l) h w})
                (curve_principal_divisors (k,l) h INTER
                 {e | curve_divisor_degree (k,l) h e = &0}) y <=>
               right_coset (free_abelian_group {w | curve_place (k',l') h' w})
                (curve_principal_divisors (k',l') h' INTER
                 {e | curve_divisor_degree (k',l') h' e = &0})
                (curve_divisor_pullback (k,l,l') h j x) =
               right_coset (free_abelian_group {w | curve_place (k',l') h' w})
                (curve_principal_divisors (k',l') h' INTER
                 {e | curve_divisor_degree (k',l') h' e = &0})
                (curve_divisor_pullback (k,l,l') h j y))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!w. curve_place (k,l') ((j:B->D) o (h:A->B)) w <=>
          curve_place (k',l') (h':C->D) w`
    (LABEL_TAC "same") THENL
     [GEN_TAC THEN MATCH_MP_TAC CURVE_CONSTANT_EXTENSION_PLACES_SAME THEN
      EXISTS_TAC `i:A->C` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!d. curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d IN
          group_carrier(free_abelian_group {w | curve_place (k',l') (h':C->D)
            w})`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                     `h':C->D`; `i:A->C`; `j:B->D`; `d:(B->bool)frag`]
             CURVE_CONSTANT_EXTENSION_PULLBACK) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      USE_THEN "same" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[field_extension]
      (ASSUME `field_extension (k,l) (h:A->B)`)) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[field_extension]
      (ASSUME `field_extension (k',l') (h':C->D)`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_PIC0_SUBGROUP) THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`] CURVE_PIC0_SUBGROUP)
      THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `frag_sub x (y:(B->bool)frag) IN
      group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `frag_sub x (y:(B->bool)frag) =
        group_div (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) x y`
      SUBST1_TAC THENL
       [REWRITE_TAC[group_div; FREE_ABELIAN_GROUP] THEN
        REWRITE_TAC[FRAG_MODULE
         `frag_add (x:(B->bool)frag) (frag_neg y) = frag_sub x y`];
        ASM_SIMP_TAC[GROUP_DIV]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN
    REWRITE_TAC[group_div; FREE_ABELIAN_GROUP] THEN
    REWRITE_TAC[FRAG_MODULE
     `frag_add (x:(D->bool)frag) (frag_neg y) = frag_sub x y`;
     FRAG_MODULE `frag_add (x:(B->bool)frag) (frag_neg y) = frag_sub x y`] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `i:A->C`; `j:B->D`; `x:(B->bool)frag`;
                   `y:(B->bool)frag`] C10_PULLBACK_SUB) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC(TAUT `(a <=> b) ==> (b <=> a)`) THEN
    MATCH_MP_TAC C10_PULLBACK_CLASS_IFF THEN EXISTS_TAC `i:A->C` THEN
    ASM_REWRITE_TAC[]) in
  let C10_TWIST_FINITE_ORBITS = prove
   (`!k' l l' (h':C->D) (j:B->D) g q.
          field_extension (k',l') h' /\ field_extension (l,l') j /\
          subfield_generated l'
           (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
          (!a. a IN ring_carrier k'
               ==> ?n. 0 < n /\ ring_pow k' a (q EXP n) = a) /\
          g IN group_carrier(curve_semilinear_group (k',l') h') /\
          (!x. x IN ring_carrier l ==> FST g (j x) = j x) /\
          (!a. a IN ring_carrier k' ==> SND g a = ring_pow k' a q)
          ==> !x. x IN ring_carrier l'
                  ==> ?n. 0 < n /\
                          FST(group_pow (curve_semilinear_group (k',l') h') g n)
                           x = x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[field_extension]
      (ASSUME `field_extension (k',l') (h':C->D)`)) THEN
    SUBGOAL_THEN
     `!n. ring_homomorphism (l',l')
            (FST(group_pow (curve_semilinear_group (k',l') h') g n)) /\
          (!c. c IN ring_carrier k'
               ==> FST(group_pow (curve_semilinear_group (k',l') h') g n)
                    (h' c) =
                   (h':C->D) (ring_pow k' c (q EXP n)))`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`curve_semilinear_group (k',l') (h':C->D)`;
                     `g:(D->D)#(C->C)`; `n:num`] GROUP_POW) THEN
      ASM_REWRITE_TAC[IN_CURVE_SEMILINEAR_GROUP] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_MONOMORPHISM;
                      RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
                       `g:(D->D)#(C->C)`; `q:num`]
          CURVE_SEMILINEAR_GROUP_POW_SND) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m n x.
        FST(group_pow (curve_semilinear_group (k',l') h') g m) x = x
        ==> FST(group_pow (curve_semilinear_group (k',l') (h':C->D)) g (m * n))
             x = x`
    ASSUME_TAC THENL
     [GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `g:(D->D)#(C->C)`]
        CURVE_SEMILINEAR_GROUP_POW_ACTION) THEN
      ASM_SIMP_TAC[MULT_CLAUSES];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l':D ring`;
      `\x. ?n. 0 < n /\
               FST(group_pow (curve_semilinear_group (k',l') (h':C->D)) g n)
                x = x`;
      `IMAGE (h':C->D) (ring_carrier k') UNION IMAGE (j:B->D) (ring_carrier l)`]
     SUBFIELD_GENERATED_INDUCT) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_UNION; IN_IMAGE] THEN X_GEN_TAC `x:D` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `a:C` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `?n. 0 < n /\ ring_pow k' (a:C) (q EXP n) = a`
        (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THENL
         [ASM_MESON_TAC[]; ALL_TAC] THEN
        EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[];
        FIRST_X_ASSUM(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `1` THEN ASM_SIMP_TAC[GROUP_POW_1; ARITH_RULE `0 < 1`]];
      EXISTS_TAC `1` THEN REWRITE_TAC[ARITH_RULE `0 < 1`] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0];
      EXISTS_TAC `1` THEN REWRITE_TAC[ARITH_RULE `0 < 1`] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_1];
      X_GEN_TAC `x:D` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `n:num`
        STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `n:num` THEN ASM_SMT_TAC[RING_HOMOMORPHISM_NEG];
      X_GEN_TAC `x:D` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC))) THEN
      EXISTS_TAC `n:num` THEN ASM_SMT_TAC[RING_HOMOMORPHISM_INV; FIELD_UNIT];
      MAP_EVERY X_GEN_TAC [`x:D`; `y:D`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)
                        (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)))) THEN
      EXISTS_TAC `m * n:num` THEN ASM_REWRITE_TAC[LT_MULT] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; MULT_SYM];
      MAP_EVERY X_GEN_TAC [`x:D`; `y:D`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)
                        (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)))) THEN
      EXISTS_TAC `m * n:num` THEN ASM_REWRITE_TAC[LT_MULT] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; MULT_SYM]]) in
  let C10_RING_ENDOMORPHISM_POW_CARD = prove
   (`!k l (h:A->B).
          field_extension (k,l) h /\ FINITE (ring_carrier k)
          ==> ring_endomorphism l (\x. ring_pow l x (CARD (ring_carrier k)))`,
    (* Library/finite_fields.ml *)
    ACCEPT_TAC FIELD_EXTENSION_POW_CARD_RING_ENDOMORPHISM) in
  let C10_TWIST_CONSTANTS = prove
   (`!k k' (i:A->C).
          field_extension (k,k') i /\ FINITE (ring_carrier k) /\
          algebraically_closed_field k'
          ==> (\a. if a IN ring_carrier k'
                   then ring_pow k' a (CARD (ring_carrier k)) else a)
              permutes ring_carrier k' /\
              ring_automorphism k'
               (\a. if a IN ring_carrier k'
                    then ring_pow k' a (CARD (ring_carrier k)) else a)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `i:A->C`]
      C10_RING_ENDOMORPHISM_POW_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(CARD(ring_carrier(k:A ring)) = 0)` MP_TAC THENL
     [ASM_SIMP_TAC[CARD_EQ_0; RING_CARRIER_NONEMPTY]; ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN
    SPEC_TAC(`CARD(ring_carrier(k:A ring))`,`q:num`) THEN
    X_GEN_TAC `q:num` THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `field (k':C ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. x IN ring_carrier k' /\ y IN ring_carrier k' /\
            ring_pow k' x q = ring_pow k' y q ==> (x:C) = y`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k':C ring`; `k':C ring`; `\x:C. ring_pow k' x q`]
        FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[GSYM ring_endomorphism] THEN
      DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
       [DISCH_THEN(MP_TAC o SPEC `ring_1 k':C`) THEN
        ASM_SIMP_TAC[RING_1; RING_POW_ONE; FIELD_NONTRIVIAL];
        REWRITE_TAC[ring_monomorphism] THEN MESON_TAC[]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[permutes] THEN BETA_TAC THEN
      CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `y:C` THEN REWRITE_TAC[EXISTS_UNIQUE] THEN
      ASM_CASES_TAC `(y:C) IN ring_carrier k'` THENL
       [MP_TAC(ISPECL [`k':C ring`; `y:C`; `q:num`]
          ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `d:C` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `d:C` THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `x:C` THEN COND_CASES_TAC THEN ASM_SMT_TAC[];
        EXISTS_TAC `y:C` THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `x:C` THEN COND_CASES_TAC THEN ASM_MESON_TAC[RING_POW]];
      MATCH_MP_TAC RING_AUTOMORPHISM_EQ THEN
      EXISTS_TAC `\x:C. ring_pow k' x q` THEN SIMP_TAC[] THEN
      REWRITE_TAC[ring_automorphism; RING_ISOMORPHISM] THEN BETA_TAC THEN
      ASM_REWRITE_TAC[GSYM ring_endomorphism] THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      ASM_SMT_TAC[RING_POW; ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT]]) in
  let C10_TWIST_FUNCTION_FIELD = prove
   (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) fr.
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (l,l') j /\
          FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
          curve_over (k',l') h' /\
          subfield_generated l'
           (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
          ring_homomorphism (l',l') fr /\
          (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
          integral_extension (l',l') fr /\
          (!x. x IN ring_carrier l
               ==> fr (j x) = j (ring_pow l x (CARD (ring_carrier k))))
          ==> ?s. s permutes ring_carrier l' /\ ring_automorphism l' s /\
                  (!x. x IN ring_carrier l ==> s (j x) = j x) /\
                  (!c. c IN ring_carrier k'
                       ==> s (h' c) =
                           h' (ring_pow k' c (CARD (ring_carrier k)))) /\
                  (!y. y IN ring_carrier l'
                       ==> s (fr y) = ring_pow l' y (CARD (ring_carrier k)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `field (k':C ring) /\ field (l':D ring) /\ field (k:A ring) /\
      ring_monomorphism (k,l) (h:A->B) /\
      ring_homomorphism (k',l') (h':C->D) /\
      ring_homomorphism (l,l') (j:B->D) /\ ring_monomorphism (l,l') j`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x. x IN ring_carrier l ==> (j:B->D) x IN ring_carrier l') /\
      (!c. c IN ring_carrier k' ==> (h':C->D) c IN ring_carrier l') /\
      (!y. y IN ring_carrier l' ==> (fr:D->D) y IN ring_carrier l')`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN
      MATCH_MP_TAC(SET_RULE
       `IMAGE (f:X->Y) s SUBSET t ==> !x. x IN s ==> f x IN t`) THEN
      ASM_SMT_TAC[ring_homomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_monomorphism (l',l') (fr:D->D)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l':D ring`; `l':D ring`; `fr:D->D`]
        FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1 l':D`) THEN
      ASM_SMT_TAC[RING_1; RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `field_extension (l',l') (fr:D->D)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `algebraic_extension (l',l') (fr:D->D)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[algebraic_extension] THEN
      ASM_SMT_TAC[INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC; integral_extension];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `j:B->D`; `fr:D->D`]
      CURVE_RELATIVE_FROBENIUS_ENDO_BIJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(j:B->D) o (h:A->B)`]
      C10_RING_ENDOMORPHISM_POW_CARD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[field_extension] THEN
      ASM_SMT_TAC[RING_MONOMORPHISM_COMPOSE];
      DISCH_TAC] THEN
    ABBREV_TAC `q = CARD(ring_carrier(k:A ring))` THEN
    SUBGOAL_THEN
     `ring_pow l' (ring_0 l') q = ring_0 l' /\
      ring_pow l' (ring_1 l') q = ring_1 l' /\
      (!x:D. x IN ring_carrier l'
             ==> ring_pow l' (ring_neg l' x) q = ring_neg l' (ring_pow l' x q))
               /\
      (!x y:D. x IN ring_carrier l' /\ y IN ring_carrier l'
               ==> ring_pow l' (ring_add l' x y) q =
                   ring_add l' (ring_pow l' x q) (ring_pow l' y q)) /\
      (!x y:D. x IN ring_carrier l' /\ y IN ring_carrier l'
               ==> ring_pow l' (ring_mul l' x y) q =
                   ring_mul l' (ring_pow l' x q) (ring_pow l' y q))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_endomorphism l' (\x:D. ring_pow l' x q)` THEN
      REWRITE_TAC[ring_endomorphism; ring_homomorphism] THEN BETA_TAC THEN
      SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y:D. x IN ring_carrier l' /\ y IN ring_carrier l'
              ==> (ring_pow l' x q = ring_pow l' y q <=> x = y)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l':D ring`; `l':D ring`; `\x:D. ring_pow l' x q`]
        FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[GSYM ring_endomorphism] THEN
      DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
       [DISCH_THEN(MP_TAC o SPEC `ring_1 l':D`) THEN
        ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL];
        REWRITE_TAC[ring_monomorphism] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y:D. x IN ring_carrier l' /\ y IN ring_carrier l'
              ==> ((fr:D->D) x = fr y <=> x = y)`
    ASSUME_TAC THENL [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(fr:D->D) (ring_0 l') = ring_0 l' /\ fr (ring_1 l') = ring_1 l' /\
      (!x. x IN ring_carrier l' ==> fr (ring_neg l' x) = ring_neg l' (fr x)) /\
      (!x y. x IN ring_carrier l' /\ y IN ring_carrier l'
             ==> fr (ring_add l' x y) = ring_add l' (fr x) (fr y)) /\
      (!x y. x IN ring_carrier l' /\ y IN ring_carrier l'
             ==> fr (ring_mul l' x y) = ring_mul l' (fr x) (fr y))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism (l',l') (fr:D->D)` THEN
      REWRITE_TAC[ring_homomorphism] THEN SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?s:D->D. (!x. ~(x IN ring_carrier l') ==> s x = x) /\
               (!x. x IN ring_carrier l'
                    ==> s x IN ring_carrier l' /\ fr(s x) = ring_pow l' x q)`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `\x. if x IN ring_carrier l'
                      then @y. y IN ring_carrier l' /\
                               (fr:D->D) y = ring_pow l' x q
                      else x` THEN
      SIMP_TAC[] THEN X_GEN_TAC `x:D` THEN DISCH_TAC THEN
      CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x z. x IN ring_carrier l' /\ z IN ring_carrier l'
            ==> ((s:D->D) x = z <=> fr z = ring_pow l' x q)`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `s:D->D` THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[permutes] THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `y:D` THEN REWRITE_TAC[EXISTS_UNIQUE] THEN
      ASM_CASES_TAC `(y:D) IN ring_carrier l'` THENL
       [SUBGOAL_THEN `?x:D. x IN ring_carrier l' /\ (fr:D->D) y = ring_pow l' x
         q`
        STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        EXISTS_TAC `x:D` THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        X_GEN_TAC `z:D` THEN ASM_CASES_TAC `(z:D) IN ring_carrier l'` THEN
        ASM_SMT_TAC[];
        EXISTS_TAC `y:D` THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        X_GEN_TAC `z:D` THEN ASM_CASES_TAC `(z:D) IN ring_carrier l'` THEN
        ASM_SMT_TAC[]];
      REWRITE_TAC[ring_automorphism; RING_ISOMORPHISM] THEN REPEAT CONJ_TAC
        THENL
       [REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL];
        REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `z:D` THEN
        EQ_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
        SUBGOAL_THEN `?x:D. x IN ring_carrier l' /\ (fr:D->D) z = ring_pow l' x
          q`
        STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        EXISTS_TAC `x:D` THEN ASM_SMT_TAC[];
        ASM_MESON_TAC[]];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_POW];
      X_GEN_TAC `c:C` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_POW] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_POW];
      X_GEN_TAC `y:D` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_POW] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_POW]]) in
  let C10_TWIST_SEMILINEAR = prove
   (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) fr.
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (l,l') j /\
          FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
          curve_over (k',l') h' /\
          subfield_generated l'
           (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
          ring_homomorphism (l',l') fr /\
          (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
          integral_extension (l',l') fr /\
          (!x. x IN ring_carrier l
               ==> fr (j x) = j (ring_pow l x (CARD (ring_carrier k))))
          ==> ?g. g IN group_carrier(curve_semilinear_group (k',l') h') /\
                  (!x. x IN ring_carrier l ==> FST g (j x) = j x) /\
                  (!a. a IN ring_carrier k'
                       ==> SND g a = ring_pow k' a (CARD (ring_carrier k))) /\
                  (!y. y IN ring_carrier l'
                       ==> FST g (fr y) = ring_pow l' y (CARD (ring_carrier
                         k)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `j:B->D`]
           CURVE_BASE_CHANGE_FINITE_CONSTANT_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:A->C` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `i:A->C`] C10_TWIST_CONSTANTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `j:B->D`; `fr:D->D`]
           C10_TWIST_FUNCTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:D->D` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `(s:D->D,
       (\a. if a IN ring_carrier (k':C ring)
            then ring_pow k' a (CARD (ring_carrier (k:A ring))) else a))` THEN
    ASM_REWRITE_TAC[IN_CURVE_SEMILINEAR_GROUP] THEN ASM_SIMP_TAC[]) in
  prove
   (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) fr T.
       field_extension (k,l) h /\ field_extension (k',l') h' /\
       field_extension (l,l') j /\
       FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
       curve_over (k,l) h /\ curve_over (k',l') h' /\
       finitely_generated_extension (k,l) h /\
       curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
       subfield_generated l'
        (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
       (!a. a IN ring_carrier k'
            ==> ?n. 0 < n /\ ring_pow k' a (CARD (ring_carrier k) EXP n) = a) /\
       ring_homomorphism (l',l') fr /\
       (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
       integral_extension (l',l') fr /\
       (!x. x IN ring_carrier l
            ==> fr (j x) = j (ring_pow l x (CARD (ring_carrier k)))) /\
       group_homomorphism (curve_pic0 (k',l') h',curve_pic0 (k',l') h') T /\
       (!d. d IN group_carrier
                  (free_abelian_group {w | curve_place (k',l') h' w}) /\
            curve_divisor_degree (k',l') h' d = &0
            ==> T (right_coset
                    (free_abelian_group {w | curve_place (k',l') h' w})
                    (curve_principal_divisors (k',l') h' INTER
                     {e | curve_divisor_degree (k',l') h' e = &0}) d) =
                right_coset
                 (free_abelian_group {w | curve_place (k',l') h' w})
                 (curve_principal_divisors (k',l') h' INTER
                  {e | curve_divisor_degree (k',l') h' e = &0})
                 (curve_divisor_pushforward (l',l') fr d))
       ==> FINITE {c | c IN group_carrier (curve_pic0 (k',l') h') /\ T c = c} /\
           CARD {c | c IN group_carrier (curve_pic0 (k',l') h') /\ T c = c} =
           CARD (group_carrier (curve_pic0 (k,l) h))`,
    MAP_EVERY X_GEN_TAC
     [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`; `h':C->D`;
      `j:B->D`; `fr:D->D`;
      `tr:((D->bool)frag->bool)->((D->bool)frag->bool)`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `j:B->D`] CURVE_BASE_CHANGE_FINITE_CONSTANT_MAP)
                     THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:A->C` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `j:B->D`; `fr:D->D`] C10_TWIST_SEMILINEAR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `g:(D->D)#(C->C)` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`k':C ring`; `l:B ring`; `l':D ring`; `h':C->D`; `j:B->D`;
                   `g:(D->D)#(C->C)`; `CARD(ring_carrier k:A->bool)`]
           C10_TWIST_FINITE_ORBITS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[field_extension]
      (ASSUME `field_extension (k,l) (h:A->B)`)) THEN
    SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FINITE_FIELD_IMP_PERFECT]; ALL_TAC] THEN
    SUBGOAL_THEN `algebraic_extension (k,k') (i:A->C)` ASSUME_TAC THENL
     [MATCH_MP_TAC C10_CONSTANTS_ALGEBRAIC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `separable_extension (k,k') (i:A->C)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PERFECT_FIELD_IMP_SEPARABLE_EXTENSION]; ALL_TAC] THEN
    SUBGOAL_THEN `algebraic_extension (l,l') (j:B->D)` ASSUME_TAC THENL
     [MATCH_MP_TAC C10_BASE_CHANGE_ALGEBRAIC THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `k':C ring`; `h:A->B`; `h':C->D`] THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `subring_generated l'
       (IMAGE (j:B->D) (ring_carrier l) UNION
        IMAGE (h':C->D) (ring_carrier k')) = l'`
    ASSUME_TAC THENL
     [MATCH_MP_TAC C10_BASE_CHANGE_SUBRING_GENERATED THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_lspace (k',l') (h':C->D) frag_0 = IMAGE h' (ring_carrier k')`
    ASSUME_TAC THENL
     [MATCH_MP_TAC C10_BASE_CHANGE_CONSTANTS_ALGCLOSED THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `j:B->D`] THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. algebraic_over (k,l) (h:A->B) y ==> y IN IMAGE h (ring_carrier k)`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC CURVE_CONSTANTS_BASE_ALGEBRAIC THEN EXISTS_TAC `l:B ring`
        THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_has_principal_divisors (k',l') (h':C->D)` ASSUME_TAC
    THENL
     [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`] CURVE_OVER_IMP) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `i:A->C`; `j:B->D`; `fr:D->D`;
                   `tr:((D->bool)frag->bool)->((D->bool)frag->bool)`;
                   `g:(D->D)#(C->C)`] C10_PIC0_FIXED_IMAGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_PIC0_FINITE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `group_carrier (curve_pic0 (k,l) (h:A->B)) =
      IMAGE (right_coset (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {e | curve_divisor_degree (k,l) h e = &0}))
            {d | d IN group_carrier
                    (free_abelian_group {w | curve_place (k,l) h w}) /\
                 curve_divisor_degree (k,l) h d = &0}`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
     [REWRITE_TAC[MATCH_MP CURVE_PIC0 (ASSUME `field (l:B ring)`)] THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC C10_IMAGE_CARD_EQ THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC C10_PULLBACK_COSET_IFF THEN EXISTS_TAC `i:A->C` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]);;

(* Counting the effective divisors of large degree n, with q = #k. Once      *)
(* the class of a divisor c of degree n reaches the genus, it holds          *)
(* (q^((n + 1) - g) - 1) / (q - 1) effective divisors                        *)
(* (CURVE_EFFECTIVE_CLASS_CARD of FLT/curveconstlspace.ml); the N of         *)
(* CURVE_EFFECTIVE_CLASS_CARD_REACHED is |deg d0| + g for the divisor d0     *)
(* of CURVE_GENUS_CURVE. Grouping the effective divisors of degree n by      *)
(* class gives #Pic0 classes (CURVE_EFFECTIVE_DIVISORS_CARD_CLASSES).        *)

let CURVE_EFFECTIVE_CLASS_CARD_REACHED = prove
 (`!k l (h:A->B).
        field_extension (k,l) h /\ FINITE (ring_carrier k) /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k)
        ==> ?N:num.
              curve_genus (k,l) h <= N /\
              !n:num c:(B->bool)frag.
                N <= n /\
                c IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) h w}) /\
                curve_divisor_degree (k,l) h c = &n
                ==> (CARD (ring_carrier k) - 1) *
                    CARD {d | d IN group_carrier
                                (free_abelian_group
                                  {w | curve_place (k,l) h w}) /\
                              (!w. &0 <= dest_frag d w) /\
                              frag_sub d c IN
                              curve_principal_divisors (k,l) h} =
                    CARD (ring_carrier k) EXP
                    ((n + 1) - curve_genus (k,l) h) - 1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_FIELD_IMP_PERFECT THEN
    ASM_MESON_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_GENUS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_GENUS_CURVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `d0:(B->bool)frag` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  EXISTS_TAC
   `num_of_int(abs(curve_divisor_degree (k,l) (h:A->B) d0)) +
    curve_genus (k,l) h` THEN
  REWRITE_TAC[LE_ADDR] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `c:(B->bool)frag`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `frag_sub c d0 IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(module_dimension k
       (submodule_generated k (algebra_module (k,l) (h:A->B))
         (curve_lspace (k,l) h (frag_sub c d0))) = 0)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `frag_sub c d0:(B->bool)frag`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB] THEN
    UNDISCH_TAC
     `num_of_int(abs(curve_divisor_degree (k,l) (h:A->B) d0)) +
      curve_genus (k,l) h <= (n:num)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    MP_TAC(SPEC `curve_speciality_index (k,l) (h:A->B) (frag_sub c d0)`
      INT_POS) THEN
    SPEC_TAC
     (`module_dimension k
        (submodule_generated k (algebra_module (k,l) (h:A->B))
          (curve_lspace (k,l) h (frag_sub c d0)))`, `m:num`) THEN
    SPEC_TAC(`curve_speciality_index (k,l) (h:A->B) (frag_sub c d0)`,
             `s:num`) THEN
    SPEC_TAC(`curve_divisor_degree (k,l) (h:A->B) d0`, `x:int`) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_sub c d0:(B->bool)frag`]
    CURVE_LSPACE_DIMENSION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `(z:B) IN curve_lspace (k,l) (h:A->B) (frag_sub c d0)` THEN
  ASM_REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:B` o
    GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(p:(B->bool)frag) IN curve_principal_divisors (k,l) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN
    EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_add c p IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{d | d IN group_carrier
             (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
         (!w. &0 <= dest_frag d w) /\
         frag_sub d c IN curve_principal_divisors (k,l) h} =
    {d | d IN group_carrier
             (free_abelian_group {w | curve_place (k,l) h w}) /\
         (!w. &0 <= dest_frag d w) /\
         frag_sub d (frag_add c p) IN curve_principal_divisors (k,l) h}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `d:(B->bool)frag` THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_PRINCIPAL_DIVISORS_SUBGROUP) THEN
    ASM_REWRITE_TAC[subgroup_of; FREE_ABELIAN_GROUP] THEN STRIP_TAC THEN
    EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `frag_sub d (frag_add c p) =
        frag_add (frag_sub d c) (frag_neg p):(B->bool)frag`
      SUBST1_TAC THENL [CONV_TAC FRAG_MODULE; ASM_SIMP_TAC[]];
      SUBGOAL_THEN
       `frag_sub d c = frag_add (frag_sub d (frag_add c p)) p:(B->bool)frag`
      SUBST1_TAC THENL [CONV_TAC FRAG_MODULE; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_add c p:(B->bool)frag`] CURVE_EFFECTIVE_CLASS_CARD) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `&(curve_genus (k,l) (h:A->B)):int`; `d0:(B->bool)frag`;
                 `frag_add c p:(B->bool)frag`] CURVE_GENUS_REACHED_GE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[DEST_FRAG_ADD] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN
    ASM_REWRITE_TAC[DEST_FRAG_SUB] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD] THEN ASM_REWRITE_TAC[INT_ADD_RID] THEN
  SUBGOAL_THEN `curve_genus (k,l) (h:A->B) <= (n:num)` MP_TAC THENL
   [UNDISCH_TAC
     `num_of_int(abs(curve_divisor_degree (k,l) (h:A->B) d0)) +
      curve_genus (k,l) h <= (n:num)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC
   (`module_dimension k
      (submodule_generated k (algebra_module (k,l) (h:A->B))
        (curve_lspace (k,l) h (frag_add c p)))`, `m:num`) THEN
  SPEC_TAC(`curve_genus (k,l) (h:A->B)`, `g:num`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(m:num) = ((n:num) + 1) - (g:num)` SUBST1_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE
     `(m:num) + (g:num) = (n:num) + 1 ==> m = (n + 1) - g`) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD] THEN
    UNDISCH_TAC `&(n:num) - &(m:num):int = &(g:num) - &1` THEN
    INT_ARITH_TAC;
    MATCH_ACCEPT_TAC(ARITH_RULE `!a b:num. a + 1 = b ==> a = b - 1`)]);;

let CURVE_EFFECTIVE_DIVISORS_CARD_CLASSES = prove
 (`!k l (h:A->B) (n:num) (d1:(B->bool)frag) (M:num).
        field_extension (k,l) h /\ FINITE (ring_carrier k) /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        d1 IN group_carrier
               (free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d1 = &n /\
        (!c. c IN group_carrier
                   (free_abelian_group {w | curve_place (k,l) h w}) /\
             curve_divisor_degree (k,l) h c = &n
             ==> (CARD (ring_carrier k) - 1) *
                 CARD {d | d IN group_carrier
                             (free_abelian_group
                               {w | curve_place (k,l) h w}) /\
                           (!w. &0 <= dest_frag d w) /\
                           frag_sub d c IN
                           curve_principal_divisors (k,l) h} = M)
        ==> (CARD (ring_carrier k) - 1) *
            CARD {d | d IN group_carrier
                        (free_abelian_group {w | curve_place (k,l) h w}) /\
                      (!w. &0 <= dest_frag d w) /\
                      curve_divisor_degree (k,l) h d = &n} =
            CARD (group_carrier (curve_pic0 (k,l) h)) * M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  ABBREV_TAC
   `ef = {d | d IN group_carrier
                 (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
             (!w. &0 <= dest_frag d w) /\
             curve_divisor_degree (k,l) h d = &(n:num)}` THEN
  ABBREV_TAC `pz = group_carrier (curve_pic0 (k,l) (h:A->B))` THEN
  ABBREV_TAC
   `cl = \d:(B->bool)frag.
          right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
           (curve_principal_divisors (k,l) h INTER
            {e | curve_divisor_degree (k,l) h e = &0})
           (frag_sub d d1)` THEN
  SUBGOAL_THEN `FINITE (ef:(B->bool)frag->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "ef" THEN MATCH_MP_TAC CURVE_EFFECTIVE_DIVISORS_FINITE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (pz:((B->bool)frag->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "pz" THEN MATCH_MP_TAC CURVE_PIC0_FINITE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (cl:(B->bool)frag->(B->bool)frag->bool) ef SUBSET pz`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["cl"; "ef"; "pz"] THEN
    SIMP_TAC[CURVE_PIC0; ASSUME `field (l:B ring)`] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:(B->bool)frag` THEN STRIP_TAC THEN
    EXISTS_TAC `frag_sub x d1:(B->bool)frag` THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_SUB;
                 INT_SUB_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPEC `ef:(B->bool)frag->bool` CARD_EQ_NSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`cl:(B->bool)frag->(B->bool)frag->bool`;
                 `(\x:(B->bool)frag. (1:num))`;
                 `ef:(B->bool)frag->bool`;
                 `pz:((B->bool)frag->bool)->bool`] NSUM_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM NSUM_LMUL] THEN
  MP_TAC(ISPECL [`M:num`; `pz:((B->bool)frag->bool)->bool`] NSUM_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC NSUM_EQ THEN
  X_GEN_TAC `y:(B->bool)frag->bool` THEN DISCH_TAC THEN BETA_TAC THEN
  UNDISCH_TAC `(y:(B->bool)frag->bool) IN pz` THEN EXPAND_TAC "pz" THEN
  SIMP_TAC[CURVE_PIC0; ASSUME `field (l:B ring)`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:(B->bool)frag`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
  SIMP_TAC[GSYM CARD_EQ_NSUM; FINITE_RESTRICT;
           ASSUME `FINITE (ef:(B->bool)frag->bool)`] THEN
  SUBGOAL_THEN
   `{x | x IN ef /\
         (cl:(B->bool)frag->(B->bool)frag->bool) x =
         right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
          (curve_principal_divisors (k,l) h INTER
           {e | curve_divisor_degree (k,l) h e = &0}) c0} =
    {d | d IN group_carrier
              (free_abelian_group {w | curve_place (k,l) h w}) /\
         (!w. &0 <= dest_frag d w) /\
         frag_sub d (frag_add d1 c0) IN curve_principal_divisors (k,l) h}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:(B->bool)frag` THEN
    MAP_EVERY EXPAND_TAC ["ef"; "cl"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC
     `(x:(B->bool)frag) IN
      group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
    THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
      `curve_principal_divisors (k,l) (h:A->B) INTER
       {e | curve_divisor_degree (k,l) h e = &0}`;
      `frag_sub x d1:(B->bool)frag`; `c0:(B->bool)frag`] RIGHT_COSET_EQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP; FREE_ABELIAN_GROUP_CLOSURE];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; IN_INTER; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `frag_add (frag_sub x d1) (frag_neg c0) =
      frag_sub x (frag_add d1 c0):(B->bool)frag`
    SUBST1_TAC THENL [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_ADD] THEN
    ASM_REWRITE_TAC[INT_ADD_RID; INT_SUB_0] THEN
    ASM_CASES_TAC
     `frag_sub x (frag_add d1 c0) IN
      curve_principal_divisors (k,l) (h:A->B)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `frag_sub x (frag_add d1 c0):(B->bool)frag`]
      CURVE_PRINCIPAL_DIVISOR_DEGREE) THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_ADD;
                    INT_ADD_RID; INT_SUB_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_ADD;
               INT_ADD_RID]);;

let CURVE_EFFECTIVE_DIVISORS_CARD = prove
 (`!k l (h:A->B).
        field_extension (k,l) h /\ FINITE (ring_carrier k) /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k)
        ==> ?N:num.
              curve_genus (k,l) h <= N /\
              !n:num.
                N <= n
                ==> (?d:(B->bool)frag.
                       d IN group_carrier
                             (free_abelian_group {w | curve_place (k,l) h w}) /\
                       curve_divisor_degree (k,l) h d = &n)
                ==> (CARD (ring_carrier k) - 1) *
                    CARD {d | d IN group_carrier
                                (free_abelian_group
                                  {w | curve_place (k,l) h w}) /\
                              (!w. &0 <= dest_frag d w) /\
                              curve_divisor_degree (k,l) h d = &n} =
                    CARD (group_carrier (curve_pic0 (k,l) h)) *
                    (CARD (ring_carrier k) EXP
                     ((n + 1) - curve_genus (k,l) h) - 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_EFFECTIVE_CLASS_CARD_REACHED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC CURVE_EFFECTIVE_DIVISORS_CARD_CLASSES THEN
  EXISTS_TAC `d1:(B->bool)frag` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
