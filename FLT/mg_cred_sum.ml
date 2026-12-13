(* ========================================================================= *)
(* The sum on the kernel of reduction of a curve with good constant          *)
(* reduction, in coordinates: its power series expansion, with coefficients  *)
(* fixed by the automorphisms that keep the frame (a step of the proof that  *)
(* the torsion of J_0(N) is flat at a good prime, from coordinates on the    *)
(* kernel of the reduction map, without the relative Jacobian).              *)
(*                                                                           *)
(* THE SETTING (the antecedents of CURVE_CRED_FRAME_CLASSES of FLT/          *)
(* mg_cred_frame.ml, of CRED_THREE_RELATION of FLT/mg_cred_three.ml          *)
(* and of CRED_SUM): k algebraically closed with a valuation subring v,      *)
(* l the function field of a curve over k, (w,r) a regular prolongation of   *)
(* v to l whose residue field fb is the function field of a curve of the     *)
(* same genus over the residue field of v, pm a map of the places of l to    *)
(* those of fb with the divisor law, and A FRAME: a set u of genus many      *)
(* places of fb in general position, for y in u the set {P | pm P = y} a     *)
(* residue disc with coordinate z y, and P0 y its point with coordinate 0.   *)
(* A FAMILY is a map Q with Q y a place in the disc of y (y in u); D0 is     *)
(* the divisor of the family P0. The divisor classes of degree 0 with        *)
(* principal push forward are the classes of Q - D0, Q a family, uniquely    *)
(* (CURVE_CRED_FRAME_CLASSES): the sum of such classes is a law on           *)
(* families, and the coordinates z y (Q y) carry it to the tuples from the   *)
(* maximal ideal of v.                                                       *)
(*                                                                           *)
(* THE END, CRED_SUM: if v is not k there are power series La y (y in u)     *)
(* over v in the variables (0,y'), (1,y') (y' in u), without constant term,  *)
(* such that                                                                 *)
(*  (1) for families Q, Q', Q'' with Q'' + D0 - Q - Q' principal the         *)
(*      coordinate of Q'' at y has the expansion La y (powser_expansion,     *)
(*      FLT/mg_powser_expansion.ml) at the tuple of the coordinates of       *)
(*      Q (the variables (0,y')) and of Q' (the variables (1,y'));           *)
(*  (2) sg (La y e) = La y e for every automorphism sg of k that keeps v     *)
(*      and comes with a map ta of the places that keeps the fibres of the   *)
(*      places of u, has z y (ta P) = sg (z y P) there, and maps principal   *)
(*      divisors to principal divisors.                                      *)
(*                                                                           *)
(* THE PROOF. CRED_SUM_FAMILIES: for families Q, Q' the divisor Q + Q' -     *)
(* 2 D0 has degree 0 and push forward 0, so by CURVE_CRED_FRAME_CLASSES      *)
(* there is exactly one family Q'' with Q'' + D0 - Q - Q' principal (the     *)
(* sum family) and a family Q* with Q + Q' + Q* - 3 D0 principal (a third    *)
(* family). CRED_SUM_EXPANSION: with Ng the series of the three-term         *)
(* relation (CRED_THREE_RELATION), La y = Ng y (Ng (X,Y), 0): the sum        *)
(* family of (Q,Q') is the third family of (Q*,P0), and expansions compose   *)
(* (POWSER_EXPANSION_COMPOSE). CRED_SUM_TUPLE_FAMILIES and                   *)
(* CRED_SUM_COORD_FUNCTION: every tuple with values in the maximal ideal at  *)
(* the variables is the tuple of coordinates of two families, and the        *)
(* coordinate of their sum family is a function sf y of the tuple.           *)
(* CRED_SUM_FIXED: for EVERY La with (1), sf y has the expansion La y on     *)
(* the set of all such tuples (POWSER_EXPANSION_AGREE), and sf y (sg o x) =  *)
(* sg (sf y x) because ta maps the families of x and their sum family to     *)
(* those of sg o x; the series of an expansion on such a set is unique when  *)
(* the maximal ideal is not 0, hence fixed by sg (POWSER_EXPANSION_FIXED).   *)
(*                                                                           *)
(* TAKEN FROM OTHER FILES: CURVE_CRED_FRAME_CLASSES and CRED_THREE_RELATION. *)
(* CRED_SUM_FAMILIES, _TUPLE_FAMILIES, _COORD_FUNCTION and _FIXED rest on    *)
(* the first, CRED_SUM_EXPANSION and CRED_SUM on both; the other theorems    *)
(* of the file on none.                                                      *)
(*                                                                           *)
(* General lemmas: POWSER_EXPANSION_AGREE, FRAG_EXTEND_ITERATE_FRAG_OF,      *)
(* VALUATION_SUBRING_AUTOMORPHISM_MAXIMAL_IDEAL,                             *)
(* RESIDUE_DISC_COORD_BIJECTION, FINITE_TWO_COPIES.                          *)
(* ========================================================================= *)

let mg_cred_sum_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cred_frame.ml";;
type_invention_error := false;;
needs "FLT/mg_cred_three.ml";;
type_invention_error := false;;
needs "FLT/curveresiduedisc.ml";;
type_invention_error := false;;
needs "FLT/curveweil.ml";;
type_invention_error := false;;
needs "FLT/mg_powser_expansion.ml";;
type_invention_error := mg_cred_sum_saved_tie;;

let mg_cred_sum_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An expansion is a statement on the entries at the variables only: if      *)
(* every tuple x of u agrees on s with a tuple x' at which some function f'  *)
(* has the expansion p, and f x = f' x', then f has the expansion p on u.    *)
(* ------------------------------------------------------------------------- *)

let POWSER_EXPANSION_AGREE = prove
 (`!(r:A ring) (s:V->bool) u f p.
        FINITE s /\ p IN ring_carrier(powser_ring r s) /\
        (!x. x IN u
             ==> ?x' f'. powser_expansion r s {x'} f' p /\
                         (!i. i IN s ==> x i = x' i) /\
                         f x = f' x')
        ==> powser_expansion r s u f p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[powser_expansion; AND_FORALL_THM] THEN
  X_GEN_TAC `x:V->A` THEN ASM_CASES_TAC `(x:V->A) IN u` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:V->A`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[powser_expansion; IN_SING; RIGHT_FORALL_IMP_THM;
              FORALL_UNWIND_THM2; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x':V->A`; `f':(V->A)->A`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `d:num` THEN
  SUBGOAL_THEN `IMAGE (x:V->A) s = IMAGE x' s` SUBST1_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(!i. i IN s ==> (x:V->A) i = x' i) ==> IMAGE x s = IMAGE x' s`) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_evaluate r (powser_trunc r d p) (x:V->A) =
    poly_evaluate r (powser_trunc r d p) x'`
  SUBST1_TAC THENL
   [MATCH_MP_TAC POLY_EVALUATE_EQ THEN EXISTS_TAC `s:V->bool` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `d:num`; `p:(V->num)->A`; `s:V->bool`]
      POWSER_TRUNC_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The push forward of a sum of points along a map of points.                *)
(* ------------------------------------------------------------------------- *)

let FRAG_EXTEND_ITERATE_FRAG_OF = prove
 (`!(f:A->B) (q:K->A) t.
        FINITE t
        ==> frag_extend (frag_of o f)
                        (iterate frag_add t (\i. frag_of (q i))) =
            iterate frag_add t (\i. frag_of (f (q i)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FRAG_EXTEND_SUM] THEN
  REWRITE_TAC[o_DEF; FRAG_EXTEND_OF]);;

(* ------------------------------------------------------------------------- *)
(* An automorphism of a field that keeps a subring v, in both directions,    *)
(* keeps the nonunits of v (the maximal ideal of a valuation subring).       *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_AUTOMORPHISM_MAXIMAL_IDEAL = prove
 (`!(k:A ring) v sg a.
        field k /\ ring_automorphism k sg /\
        (!x. x IN ring_carrier k ==> (sg x IN v <=> x IN v)) /\
        a IN ring_carrier k
        ==> (sg a IN v /\
             (sg a = ring_0 k \/ ~(ring_inv k (sg a) IN v)) <=>
             a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_automorphism; RING_ISOMORPHISM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(sg:A->A) (ring_inv k a) = ring_inv k (sg a)`
   (SUBST1_TAC o SYM) THENL
   [ASM_MESON_TAC[FIELD_HOMOMORPHISM_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `(sg:A->A) a = ring_0 k <=> a = ring_0 k` SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV]);;

(* ------------------------------------------------------------------------- *)
(* The coordinate of a residue disc is a bijection of the disc onto the      *)
(* maximal ideal of v; the points of the disc have degree 1.                 *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_DISC_COORD_BIJECTION = prove
 (`!k l (h:A->B) v (fb:C ring) s w r q d z.
        residue_disc (k,l) h v (fb,s) (w,r) q d z
        ==> (!P. P IN d
                 ==> curve_place (k,l) h P /\
                     curve_place_degree (k,l) h P = 1 /\
                     curve_eval (k,l) h P z IN v /\
                     (curve_eval (k,l) h P z = ring_0 k \/
                      ~(ring_inv k (curve_eval (k,l) h P z) IN v))) /\
            (!c. c IN v /\ (c = ring_0 k \/ ~(ring_inv k c IN v))
                 ==> ?P. P IN d /\ curve_eval (k,l) h P z = c) /\
            (!P P'. P IN d /\ P' IN d /\
                    curve_eval (k,l) h P z = curve_eval (k,l) h P' z
                    ==> P = P')`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[residue_disc; residue_disc_coord; EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)) THEN
  DISCH_TAC THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two copies of a finite set of variables (the pairs (0,y), (1,y)) are      *)
(* finite.                                                                   *)
(* ------------------------------------------------------------------------- *)

let FINITE_TWO_COPIES = prove
 (`!u:K->bool. FINITE u ==> FINITE {c:num#K | FST c < 2 /\ SND c IN u}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{n:num | n < 2} CROSS (u:K->bool)` THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The divisor of a family Q of points in the residue discs of the places    *)
(* of u (Q y in the disc of y): it lies in the group of divisors, has        *)
(* degree CARD u, and its push forward is the sum of the places of u.        *)
(* ------------------------------------------------------------------------- *)

let CRED_FAMILY_DIVISOR = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm u z Q.
        FINITE u /\
        (!y. y IN u
             ==> residue_disc (k,l) h v (fb,s) (w,r) y
                  {P | curve_place (k,l) h P /\ pm P = y} (z y)) /\
        (!y. y IN u ==> curve_place (k,l) h (Q y) /\ pm (Q y) = y)
        ==> iterate frag_add u (\y. frag_of (Q y)) IN
            group_carrier
             (free_abelian_group {P | curve_place (k,l) h P}) /\
            curve_divisor_degree (k,l) h
              (iterate frag_add u (\y. frag_of (Q y))) = &(CARD u) /\
            frag_extend (frag_of o pm)
              (iterate frag_add u (\y. frag_of (Q y))) =
            iterate frag_add u frag_of`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC ITERATE_FRAG_OF_IN_FREE_ABELIAN_GROUP THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    MATCH_MP_TAC CURVE_DIVISOR_DEGREE_ITERATE_POINTS THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `residue_disc (k,l) (h:A->B) v (fb:C ring,s) (w,r) y
        {P | curve_place (k,l) h P /\ pm P = y} (z y)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o
      MATCH_MP RESIDUE_DISC_COORD_BIJECTION) THEN
    DISCH_THEN(MP_TAC o SPEC `(Q:(C->bool)->B->bool) y`) THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ASM_SIMP_TAC[FRAG_EXTEND_ITERATE_FRAG_OF] THEN
    MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* THE SETTING of the theorems below (the antecedents of                     *)
(* CURVE_CRED_FRAME_CLASSES, CRED_THREE_RELATION and CRED_SUM): a regular    *)
(* prolongation (w,r) of the valuation ring v of the algebraically closed    *)
(* field k to the function field l of a curve, with residue curve fb of the  *)
(* same genus, a place map pm with the divisor law, and A FRAME: a set u of  *)
(* genus many places of fb in general position, each with a residue disc     *)
(* {P | pm P = y} with coordinate z y and the point P0 y with coordinate 0.  *)
(* A FAMILY is a map Q with Q y a place in the disc of y, for y in u; its    *)
(* divisor is the sum of the Q y.                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* THE SUM FAMILY AND THE THIRD FAMILY. For families Q, Q' there is exactly  *)
(* one family Q'' with Q'' + D0 - Q - Q' principal (the class of Q'' - D0 is *)
(* the sum of the classes of Q - D0 and Q' - D0), and a family Q'' with      *)
(* Q + Q' + Q'' - 3 D0 principal: the classes with principal reduction at    *)
(* the divisor Q + Q' - 2 D0 and at its negative, which have degree 0 and    *)
(* push forward 0.                                                           *)
(* ------------------------------------------------------------------------- *)

let CRED_SUM_FAMILIES = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm u z P0.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
     valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_over (subfield_generated fb (IMAGE s v),fb) I /\
     finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I /\
     (!P. curve_place (k,l) h P
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (pm P)) /\
     (!f d. f IN w /\ ~(r f = ring_0 fb) /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!P. curve_place (k,l) h P ==> dest_frag d P = curve_ord l P f)
            ==> !q. curve_place (subfield_generated fb (IMAGE s v),fb) I q
                    ==> dest_frag (frag_extend (frag_of o pm) d) q =
                        curve_ord fb q (r f)) /\
     curve_genus (k,l) h =
     curve_genus (subfield_generated fb (IMAGE s v),fb) I /\
     FINITE u /\ CARD u = curve_genus (k,l) h /\
     (!y. y IN u
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I y) /\
     (!x. x IN ring_carrier fb /\
          (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
               ~(y IN u)
               ==> &0 <= curve_ord fb y x) /\
          (!y. y IN u ==> -- &1 <= curve_ord fb y x)
          ==> x IN IMAGE s v) /\
     (!y. y IN u
          ==> residue_disc (k,l) h v (fb,s) (w,r) y
               {P | curve_place (k,l) h P /\ pm P = y} (z y)) /\
     (!y. y IN u
          ==> curve_place (k,l) h (P0 y) /\ pm (P0 y) = y /\
              curve_eval (k,l) h (P0 y) (z y) = ring_0 k)
     ==> !Q Q'.
            (!y. y IN u ==> curve_place (k,l) h (Q y) /\ pm (Q y) = y) /\
            (!y. y IN u ==> curve_place (k,l) h (Q' y) /\ pm (Q' y) = y)
            ==> (?Q''. (!y. y IN u
                            ==> curve_place (k,l) h (Q'' y) /\
                                pm (Q'' y) = y) /\
                       frag_sub
                        (frag_add (iterate frag_add u (\y. frag_of (Q'' y)))
                                  (iterate frag_add u (\y. frag_of (P0 y))))
                        (frag_add (iterate frag_add u (\y. frag_of (Q y)))
                                  (iterate frag_add u (\y. frag_of (Q' y))))
                       IN curve_principal_divisors (k,l) h /\
                       !Q3. (!y. y IN u
                                 ==> curve_place (k,l) h (Q3 y) /\
                                     pm (Q3 y) = y) /\
                            frag_sub
                             (frag_add
                               (iterate frag_add u (\y. frag_of (Q3 y)))
                               (iterate frag_add u (\y. frag_of (P0 y))))
                             (frag_add
                               (iterate frag_add u (\y. frag_of (Q y)))
                               (iterate frag_add u (\y. frag_of (Q' y))))
                            IN curve_principal_divisors (k,l) h
                            ==> !y. y IN u ==> Q3 y = Q'' y) /\
                (?Q''. (!y. y IN u
                            ==> curve_place (k,l) h (Q'' y) /\
                                pm (Q'' y) = y) /\
                       frag_sub
                        (frag_add
                          (frag_add (iterate frag_add u (\y. frag_of (Q y)))
                                    (iterate frag_add u (\y. frag_of (Q' y))))
                          (iterate frag_add u (\y. frag_of (Q'' y))))
                        (frag_cmul (&3)
                          (iterate frag_add u (\y. frag_of (P0 y))))
                       IN curve_principal_divisors (k,l) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`;
    `z:(C->bool)->B`; `P0:(C->bool)->B->bool`] CURVE_CRED_FRAME_CLASSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "T3") THEN
  MAP_EVERY X_GEN_TAC [`Q:(C->bool)->B->bool`; `Q':(C->bool)->B->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring) /\ field (fb:C ring)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`finitely_generated_extension
        (subfield_generated fb (IMAGE (s:A->C) v),fb) I`;
      `field_extension (k,l) (h:A->B)`] THEN
    SIMP_TAC[finitely_generated_extension; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_0 IN curve_principal_divisors
               (subfield_generated fb (IMAGE (s:A->C) v),fb) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (fb:C ring) (IMAGE (s:A->C) v)`;
                   `fb:C ring`; `I:C->C`]
      CURVE_PRINCIPAL_DIVISORS_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN u
        ==> curve_place (k,l) (h:A->B) (P0 y) /\
            (pm:(B->bool)->(C->bool)) (P0 y) = y`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q:(C->bool)->B->bool.
        (!y. y IN u ==> curve_place (k,l) (h:A->B) (Q y) /\ pm (Q y) = y)
        ==> iterate frag_add u (\y. frag_of (Q y)) IN
            group_carrier
             (free_abelian_group {P | curve_place (k,l) h P}) /\
            curve_divisor_degree (k,l) h
              (iterate frag_add u (\y. frag_of (Q y))) = &(CARD u) /\
            frag_extend (frag_of o pm)
              (iterate frag_add u (\y. frag_of (Q y))) =
            iterate frag_add u (frag_of:(C->bool)->(C->bool)frag)`
  (fun th ->
    MP_TAC(SPEC `P0:(C->bool)->B->bool` th) THEN
    MP_TAC(SPEC `Q':(C->bool)->B->bool` th) THEN
    MP_TAC(SPEC `Q:(C->bool)->B->bool` th))
  THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CRED_FAMILY_DIVISOR THEN
    MAP_EVERY EXISTS_TAC
     [`v:A->bool`; `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`;
      `z:(C->bool)->B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `dq = iterate frag_add u
          (\y:C->bool. frag_of ((Q:(C->bool)->B->bool) y))` THEN
  ABBREV_TAC
   `dq' = iterate frag_add u
           (\y:C->bool. frag_of ((Q':(C->bool)->B->bool) y))` THEN
  ABBREV_TAC
   `d0 = iterate frag_add u
          (\y:C->bool. frag_of ((P0:(C->bool)->B->bool) y))` THEN
  SUBGOAL_THEN
   `frag_sub (frag_add dq dq') (frag_cmul (&2) d0) IN
    group_carrier (free_abelian_group {P | curve_place (k,l) (h:A->B) P}) /\
    curve_divisor_degree (k,l) h
     (frag_sub (frag_add dq dq') (frag_cmul (&2) d0)) = &0 /\
    frag_extend (frag_of o (pm:(B->bool)->(C->bool)))
     (frag_sub (frag_add dq dq') (frag_cmul (&2) d0)) = frag_0`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE];
      REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_ADD;
                  CURVE_DIVISOR_DEGREE_CMUL] THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      REWRITE_TAC[FRAG_EXTEND_SUB; FRAG_EXTEND_ADD; FRAG_EXTEND_CMUL] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_neg (frag_sub (frag_add dq dq') (frag_cmul (&2) d0)) IN
    group_carrier (free_abelian_group {P | curve_place (k,l) (h:A->B) P}) /\
    curve_divisor_degree (k,l) h
     (frag_neg (frag_sub (frag_add dq dq') (frag_cmul (&2) d0))) = &0 /\
    frag_extend (frag_of o (pm:(B->bool)->(C->bool)))
     (frag_neg (frag_sub (frag_add dq dq') (frag_cmul (&2) d0))) = frag_0`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE];
      ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_NEG; INT_NEG_0];
      ASM_REWRITE_TAC[FRAG_EXTEND_NEG] THEN CONV_TAC FRAG_MODULE];
    ALL_TAC] THEN
  REMOVE_THEN "T3" (fun th ->
    MP_TAC(SPEC
     `frag_neg (frag_sub (frag_add dq dq')
                         (frag_cmul (&2) (d0:(B->bool)frag)))` th) THEN
    MP_TAC(SPEC
     `frag_sub (frag_add dq dq') (frag_cmul (&2) (d0:(B->bool)frag))`
     th)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FRAG_MODULE
   `!a d0 dq dq':A frag.
        frag_sub (frag_sub a d0)
                 (frag_sub (frag_add dq dq') (frag_cmul (&2) d0)) =
        frag_sub (frag_add a d0) (frag_add dq dq')`;
   FRAG_MODULE
   `!a d0 dq dq':A frag.
        frag_sub (frag_sub a d0)
                 (frag_neg (frag_sub (frag_add dq dq')
                                     (frag_cmul (&2) d0))) =
        frag_sub (frag_add (frag_add dq dq') a) (frag_cmul (&3) d0)`] THEN
  DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `Q'':(C->bool)->B->bool` STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `Q'':(C->bool)->B->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE EXPANSION OF THE SUM (the clauses (0) and (1) of CRED_SUM).           *)
(* With Ng the series of the three-term relation: La y = Ng y (Ng (X,Y), 0), *)
(* the composition of Ng y with the family that puts Ng y' for the variable  *)
(* (0,y') and the zero series for (1,y'). For families Q, Q', Q'' with       *)
(* Q'' + D0 - Q - Q' principal let Q* be a third family of (Q,Q'): then      *)
(* Q* + P0 + Q'' - 3 D0 = (Q + Q' + Q* - 3 D0) + (Q'' + D0 - Q - Q') is      *)
(* principal, so Q'' is the third family of (Q*,P0); the coordinates of Q*   *)
(* expand by Ng at (Q,Q'), those of P0 are 0.                                *)
(* ------------------------------------------------------------------------- *)

let CRED_SUM_EXPANSION = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm u z P0.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
     valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_over (subfield_generated fb (IMAGE s v),fb) I /\
     finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I /\
     (!P. curve_place (k,l) h P
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (pm P)) /\
     (!f d. f IN w /\ ~(r f = ring_0 fb) /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!P. curve_place (k,l) h P ==> dest_frag d P = curve_ord l P f)
            ==> !q. curve_place (subfield_generated fb (IMAGE s v),fb) I q
                    ==> dest_frag (frag_extend (frag_of o pm) d) q =
                        curve_ord fb q (r f)) /\
     curve_genus (k,l) h =
     curve_genus (subfield_generated fb (IMAGE s v),fb) I /\
     FINITE u /\ CARD u = curve_genus (k,l) h /\
     (!y. y IN u
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I y) /\
     (!x. x IN ring_carrier fb /\
          (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
               ~(y IN u)
               ==> &0 <= curve_ord fb y x) /\
          (!y. y IN u ==> -- &1 <= curve_ord fb y x)
          ==> x IN IMAGE s v) /\
     (!y. y IN u
          ==> residue_disc (k,l) h v (fb,s) (w,r) y
               {P | curve_place (k,l) h P /\ pm P = y} (z y)) /\
     (!y. y IN u
          ==> curve_place (k,l) h (P0 y) /\ pm (P0 y) = y /\
              curve_eval (k,l) h (P0 y) (z y) = ring_0 k)
     ==> ?La. (!y. y IN u
                   ==> La y IN
                       ring_carrier
                        (powser_ring (subring_generated k v)
                          {c:num#(C->bool) | FST c < 2 /\ SND c IN u}) /\
                       La y monomial_1 = ring_0 k) /\
              (!Q Q' Q''.
                 (!y. y IN u
                      ==> curve_place (k,l) h (Q y) /\ pm (Q y) = y) /\
                 (!y. y IN u
                      ==> curve_place (k,l) h (Q' y) /\ pm (Q' y) = y) /\
                 (!y. y IN u
                      ==> curve_place (k,l) h (Q'' y) /\ pm (Q'' y) = y) /\
                 frag_sub
                  (frag_add (iterate frag_add u (\y. frag_of (Q'' y)))
                            (iterate frag_add u (\y. frag_of (P0 y))))
                  (frag_add (iterate frag_add u (\y. frag_of (Q y)))
                            (iterate frag_add u (\y. frag_of (Q' y))))
                 IN curve_principal_divisors (k,l) h
                 ==> !y. y IN u
                         ==> powser_expansion (subring_generated k v)
                              {c:num#(C->bool) | FST c < 2 /\ SND c IN u}
                              {(\c. curve_eval (k,l) h
                                     (if FST c = 0 then Q (SND c)
                                      else Q' (SND c))
                                     (z (SND c)))}
                              (\t. curve_eval (k,l) h (Q'' y) (z y))
                              (La y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`;
    `z:(C->bool)->B`; `P0:(C->bool)->B->bool`] CRED_THREE_RELATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ng:(C->bool)->(num#(C->bool)->num)->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "N0") (LABEL_TAC "N1"))) THEN
  MP_TAC(SPEC_ALL CRED_SUM_FAMILIES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "SF") THEN
  EXISTS_TAC
   `\y:C->bool.
        powser_subst (subring_generated (k:A ring) v)
         (\c:num#(C->bool).
              if FST c = 0
              then (Ng:(C->bool)->(num#(C->bool)->num)->A) (SND c)
              else poly_0 (subring_generated k v))
         (Ng y)` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC POWSER_SUBST_IN_CARRIER THEN
      EXISTS_TAC `{c:num#(C->bool) | FST c < 2 /\ SND c IN u}` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `y':C->bool`] THEN STRIP_TAC THEN
      COND_CASES_TAC THENL
       [ASM_SIMP_TAC[]; REWRITE_TAC[poly_0; POWSER_CONST; RING_0]];
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `(Ng:(C->bool)->(num#(C->bool)->num)->A) y monomial_1` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      MATCH_MP_TAC POWSER_SUBST_CONSTANT_TERM THEN
      MATCH_MP_TAC POWSER_RING_CARRIER_POWERSERIES THEN
      EXISTS_TAC `{c:num#(C->bool) | FST c < 2 /\ SND c IN u}` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`Q:(C->bool)->B->bool`; `Q':(C->bool)->B->bool`;
    `Q'':(C->bool)->B->bool`] THEN
  STRIP_TAC THEN X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension (k,l) (h:A->B)` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN u
        ==> curve_place (k,l) (h:A->B) (P0 y) /\
            (pm:(B->bool)->(C->bool)) (P0 y) = y`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "SF" (MP_TAC o SPECL
   [`Q:(C->bool)->B->bool`; `Q':(C->bool)->B->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Qs:(C->bool)->B->bool` STRIP_ASSUME_TAC o
    CONJUNCT2) THEN
  ABBREV_TAC
   `dq = iterate frag_add u
          (\y:C->bool. frag_of ((Q:(C->bool)->B->bool) y))` THEN
  ABBREV_TAC
   `dq' = iterate frag_add u
           (\y:C->bool. frag_of ((Q':(C->bool)->B->bool) y))` THEN
  ABBREV_TAC
   `dq'' = iterate frag_add u
            (\y:C->bool. frag_of ((Q'':(C->bool)->B->bool) y))` THEN
  ABBREV_TAC
   `dqs = iterate frag_add u
           (\y:C->bool. frag_of ((Qs:(C->bool)->B->bool) y))` THEN
  ABBREV_TAC
   `d0 = iterate frag_add u
          (\y:C->bool. frag_of ((P0:(C->bool)->B->bool) y))` THEN
  SUBGOAL_THEN
   `frag_sub (frag_add (frag_add dqs d0) dq'') (frag_cmul (&3) d0) IN
    curve_principal_divisors (k,l) (h:A->B)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `frag_sub (frag_add (frag_add dqs d0) dq'')
               (frag_cmul (&3) d0):(B->bool)frag =
      frag_add
       (frag_sub (frag_add (frag_add dq dq') dqs) (frag_cmul (&3) d0))
       (frag_sub (frag_add dq'' d0) (frag_add dq dq'))`
    SUBST1_TAC THENL [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`free_abelian_group {P | curve_place (k,l) (h:A->B) P}`;
      `curve_principal_divisors (k,l) (h:A->B)`;
      `frag_sub (frag_add (frag_add dq dq') dqs)
                (frag_cmul (&3) (d0:(B->bool)frag))`;
      `frag_sub (frag_add dq'' d0) (frag_add dq dq'):(B->bool)frag`]
     IN_SUBGROUP_MUL) THEN
    ASM_SIMP_TAC[CURVE_PRINCIPAL_DIVISORS_SUBGROUP; FREE_ABELIAN_GROUP];
    ALL_TAC] THEN
  USE_THEN "N1" (MP_TAC o SPECL
   [`Q:(C->bool)->B->bool`; `Q':(C->bool)->B->bool`;
    `Qs:(C->bool)->B->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "E1")] THEN
  USE_THEN "N1" (MP_TAC o SPECL
   [`Qs:(C->bool)->B->bool`; `P0:(C->bool)->B->bool`;
    `Q'':(C->bool)->B->bool`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o SPEC `y:C->bool`)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "E2") THEN
  SUBGOAL_THEN
   `!(x:num#(C->bool)->A) i.
        x IN {(\c:num#(C->bool).
                 curve_eval (k,l) (h:A->B)
                  (if FST c = 0 then Q (SND c) else Q' (SND c))
                  (z (SND c)))} /\
        i IN {c:num#(C->bool) | FST c < 2 /\ SND c IN u}
        ==> x i IN ring_carrier (subring_generated k v)`
  ASSUME_TAC THENL
   [USE_THEN "E1" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(y:C->bool) IN u`))) THEN
    REWRITE_TAC[powser_expansion] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {c:num#(C->bool) | FST c < 2 /\ SND c IN u}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_TWO_COPIES THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated (k:A ring) v`;
    `{c:num#(C->bool) | FST c < 2 /\ SND c IN u}`;
    `{c:num#(C->bool) | FST c < 2 /\ SND c IN u}`;
    `{(\c:num#(C->bool).
         curve_eval (k,l) (h:A->B)
          (if FST c = 0 then Q (SND c) else Q' (SND c))
          (z (SND c)))}`;
    `{(\c:num#(C->bool).
         curve_eval (k,l) (h:A->B)
          (if FST c = 0 then Qs (SND c) else P0 (SND c))
          (z (SND c)))}`;
    `\t:num#(C->bool)->A.
         curve_eval (k,l) (h:A->B) ((Q'':(C->bool)->B->bool) y) (z y)`;
    `(Ng:(C->bool)->(num#(C->bool)->num)->A) y`;
    `\(c:num#(C->bool)) (x:num#(C->bool)->A).
         curve_eval (k,l) (h:A->B)
          (if FST c = 0 then Qs (SND c) else P0 (SND c))
          (z (SND c))`;
    `\c:num#(C->bool).
         if FST c = 0
         then (Ng:(C->bool)->(num#(C->bool)->num)->A) (SND c)
         else poly_0 (subring_generated (k:A ring) v)`]
   POWSER_EXPANSION_COMPOSE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[IN_SING] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `y':C->bool`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[] THENL
   [CONJ_TAC THENL
     [USE_THEN "E1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_eval (k,l) (h:A->B) (P0 (y':C->bool)) (z y') = ring_0 k`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[poly_0; CONJUNCT2 SUBRING_GENERATED] THEN CONJ_TAC THENL
   [MATCH_MP_TAC POWSER_EXPANSION_CONST THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[RING_0; CONJUNCT2 SUBRING_GENERATED];
    REWRITE_TAC[poly_const]]);;

(* ------------------------------------------------------------------------- *)
(* The tuple of coordinates of two families Q, Q' (the variable (0,y) for    *)
(* the point Q y, (1,y) for Q' y) equals x on the variables if and only if   *)
(* it does so point by point.                                                *)
(* ------------------------------------------------------------------------- *)

let CRED_TUPLE_COORDS = prove
 (`!k l (h:A->B) (z:K->B) (Q:K->B->bool) Q' (x:num#K->A) u.
        (!c. c IN {c:num#K | FST c < 2 /\ SND c IN u}
             ==> curve_eval (k,l) h
                  (if FST c = 0 then Q (SND c) else Q' (SND c))
                  (z (SND c)) = x c) <=>
        (!y. y IN u
             ==> curve_eval (k,l) h (Q y) (z y) = x (0,y) /\
                 curve_eval (k,l) h (Q' y) (z y) = x (1,y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`0`; `y:K`] th) THEN MP_TAC(SPECL [`1`; `y:K`] th)) THEN
    ASM_REWRITE_TAC[ARITH] THEN SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`i:num`; `y:K`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `i = 0` THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `i = 1` SUBST_ALL_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* FROM TUPLES TO FAMILIES. Every tuple x with values in the maximal ideal   *)
(* of v at the variables is the tuple of coordinates of two families Q, Q'   *)
(* (the coordinate of a disc is onto the maximal ideal), and these have a    *)
(* sum family Q''.                                                           *)
(* ------------------------------------------------------------------------- *)

let CRED_SUM_TUPLE_FAMILIES = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm u z P0.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
     valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_over (subfield_generated fb (IMAGE s v),fb) I /\
     finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I /\
     (!P. curve_place (k,l) h P
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (pm P)) /\
     (!f d. f IN w /\ ~(r f = ring_0 fb) /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!P. curve_place (k,l) h P ==> dest_frag d P = curve_ord l P f)
            ==> !q. curve_place (subfield_generated fb (IMAGE s v),fb) I q
                    ==> dest_frag (frag_extend (frag_of o pm) d) q =
                        curve_ord fb q (r f)) /\
     curve_genus (k,l) h =
     curve_genus (subfield_generated fb (IMAGE s v),fb) I /\
     FINITE u /\ CARD u = curve_genus (k,l) h /\
     (!y. y IN u
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I y) /\
     (!x. x IN ring_carrier fb /\
          (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
               ~(y IN u)
               ==> &0 <= curve_ord fb y x) /\
          (!y. y IN u ==> -- &1 <= curve_ord fb y x)
          ==> x IN IMAGE s v) /\
     (!y. y IN u
          ==> residue_disc (k,l) h v (fb,s) (w,r) y
               {P | curve_place (k,l) h P /\ pm P = y} (z y)) /\
     (!y. y IN u
          ==> curve_place (k,l) h (P0 y) /\ pm (P0 y) = y /\
              curve_eval (k,l) h (P0 y) (z y) = ring_0 k)
     ==> !x. (!c. c IN {c:num#(C->bool) | FST c < 2 /\ SND c IN u}
                  ==> x c IN v /\
                      (x c = ring_0 k \/ ~(ring_inv k (x c) IN v)))
             ==> ?Q Q' Q''.
                    (!y. y IN u
                         ==> curve_place (k,l) h (Q y) /\ pm (Q y) = y) /\
                    (!y. y IN u
                         ==> curve_place (k,l) h (Q' y) /\ pm (Q' y) = y) /\
                    (!y. y IN u
                         ==> curve_place (k,l) h (Q'' y) /\
                             pm (Q'' y) = y) /\
                    (!c. c IN {c:num#(C->bool) | FST c < 2 /\ SND c IN u}
                         ==> curve_eval (k,l) h
                              (if FST c = 0 then Q (SND c) else Q' (SND c))
                              (z (SND c)) = x c) /\
                    frag_sub
                     (frag_add (iterate frag_add u (\y. frag_of (Q'' y)))
                               (iterate frag_add u (\y. frag_of (P0 y))))
                     (frag_add (iterate frag_add u (\y. frag_of (Q y)))
                               (iterate frag_add u (\y. frag_of (Q' y))))
                    IN curve_principal_divisors (k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CRED_SUM_FAMILIES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "SF") THEN
  X_GEN_TAC `x:num#(C->bool)->A` THEN REWRITE_TAC[CRED_TUPLE_COORDS] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. i < 2
        ==> ?Q:(C->bool)->B->bool.
              !y. y IN u
                  ==> curve_place (k,l) (h:A->B) (Q y) /\ pm (Q y) = y /\
                      curve_eval (k,l) h (Q y) (z y) = x (i,y)`
  (fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `0` th)) THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `residue_disc (k,l) (h:A->B) v (fb:C ring,s) (w,r) y
        {P | curve_place (k,l) h P /\ pm P = y} (z y)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      MATCH_MP RESIDUE_DISC_COORD_BIJECTION) THEN
    DISCH_THEN(MP_TAC o SPEC `(x:num#(C->bool)->A) (i,y)`) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_TAC `Q:(C->bool)->B->bool`) THEN
  DISCH_THEN(X_CHOOSE_TAC `Q':(C->bool)->B->bool`) THEN
  REMOVE_THEN "SF" (MP_TAC o SPECL
   [`Q:(C->bool)->B->bool`; `Q':(C->bool)->B->bool`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q'':(C->bool)->B->bool` STRIP_ASSUME_TAC o
    CONJUNCT1) THEN
  MAP_EVERY EXISTS_TAC
   [`Q:(C->bool)->B->bool`; `Q':(C->bool)->B->bool`;
    `Q'':(C->bool)->B->bool`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE SUM AS A FUNCTION OF TUPLES. There is a function sf with sf y x =     *)
(* the coordinate at y of the sum family, for ALL families Q, Q' whose       *)
(* coordinates are x on the variables and every sum family Q'' of them: the  *)
(* families are determined on u by x (the coordinate of a disc is one to     *)
(* one) and the sum family by them. sf y x reads x at the variables only.    *)
(* ------------------------------------------------------------------------- *)

let CRED_SUM_COORD_FUNCTION = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm u z P0.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
     valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_over (subfield_generated fb (IMAGE s v),fb) I /\
     finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I /\
     (!P. curve_place (k,l) h P
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (pm P)) /\
     (!f d. f IN w /\ ~(r f = ring_0 fb) /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!P. curve_place (k,l) h P ==> dest_frag d P = curve_ord l P f)
            ==> !q. curve_place (subfield_generated fb (IMAGE s v),fb) I q
                    ==> dest_frag (frag_extend (frag_of o pm) d) q =
                        curve_ord fb q (r f)) /\
     curve_genus (k,l) h =
     curve_genus (subfield_generated fb (IMAGE s v),fb) I /\
     FINITE u /\ CARD u = curve_genus (k,l) h /\
     (!y. y IN u
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I y) /\
     (!x. x IN ring_carrier fb /\
          (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
               ~(y IN u)
               ==> &0 <= curve_ord fb y x) /\
          (!y. y IN u ==> -- &1 <= curve_ord fb y x)
          ==> x IN IMAGE s v) /\
     (!y. y IN u
          ==> residue_disc (k,l) h v (fb,s) (w,r) y
               {P | curve_place (k,l) h P /\ pm P = y} (z y)) /\
     (!y. y IN u
          ==> curve_place (k,l) h (P0 y) /\ pm (P0 y) = y /\
              curve_eval (k,l) h (P0 y) (z y) = ring_0 k)
     ==> ?sf. !y x Q Q' Q''.
                y IN u /\
                (!y. y IN u
                     ==> curve_place (k,l) h (Q y) /\ pm (Q y) = y) /\
                (!y. y IN u
                     ==> curve_place (k,l) h (Q' y) /\ pm (Q' y) = y) /\
                (!y. y IN u
                     ==> curve_place (k,l) h (Q'' y) /\ pm (Q'' y) = y) /\
                (!c. c IN {c:num#(C->bool) | FST c < 2 /\ SND c IN u}
                     ==> curve_eval (k,l) h
                          (if FST c = 0 then Q (SND c) else Q' (SND c))
                          (z (SND c)) = x c) /\
                frag_sub
                 (frag_add (iterate frag_add u (\y. frag_of (Q'' y)))
                           (iterate frag_add u (\y. frag_of (P0 y))))
                 (frag_add (iterate frag_add u (\y. frag_of (Q y)))
                           (iterate frag_add u (\y. frag_of (Q' y))))
                IN curve_principal_divisors (k,l) h
                ==> sf y x = curve_eval (k,l) h (Q'' y) (z y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CRED_SUM_FAMILIES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "SF") THEN
  EXISTS_TAC
   `\(y:C->bool) (x:num#(C->bool)->A).
      @b:A. ?Q Q' Q''.
        (!y. y IN u
             ==> curve_place (k,l) (h:A->B) (Q y) /\
                 (pm:(B->bool)->(C->bool)) (Q y) = y) /\
        (!y. y IN u ==> curve_place (k,l) h (Q' y) /\ pm (Q' y) = y) /\
        (!y. y IN u ==> curve_place (k,l) h (Q'' y) /\ pm (Q'' y) = y) /\
        (!c. c IN {c:num#(C->bool) | FST c < 2 /\ SND c IN u}
             ==> curve_eval (k,l) h
                  (if FST c = 0 then Q (SND c) else Q' (SND c))
                  ((z:(C->bool)->B) (SND c)) = x c) /\
        frag_sub
         (frag_add (iterate frag_add u (\y. frag_of (Q'' y)))
                   (iterate frag_add u
                     (\y. frag_of ((P0:(C->bool)->B->bool) y))))
         (frag_add (iterate frag_add u (\y. frag_of (Q y)))
                   (iterate frag_add u (\y. frag_of (Q' y))))
        IN curve_principal_divisors (k,l) h /\
        b = curve_eval (k,l) h (Q'' y) (z y)` THEN
  REWRITE_TAC[CRED_TUPLE_COORDS] THEN
  MAP_EVERY X_GEN_TAC
   [`y:C->bool`; `x:num#(C->bool)->A`; `Q:(C->bool)->B->bool`;
    `Q':(C->bool)->B->bool`; `Q'':(C->bool)->B->bool`] THEN
  STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  X_GEN_TAC `b:A` THEN BETA_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`Q:(C->bool)->B->bool`; `Q':(C->bool)->B->bool`;
      `Q'':(C->bool)->B->bool`] THEN
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q1:(C->bool)->B->bool`
   (X_CHOOSE_THEN `Q1':(C->bool)->B->bool`
     (X_CHOOSE_THEN `Q1'':(C->bool)->B->bool` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `!y. y IN u
        ==> (Q1:(C->bool)->B->bool) y = Q y /\
            (Q1':(C->bool)->B->bool) y = Q' y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y':C->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `residue_disc (k,l) (h:A->B) v (fb:C ring,s) (w,r) y'
        {P | curve_place (k,l) h P /\ pm P = y'} (z y')`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o
      MATCH_MP RESIDUE_DISC_COORD_BIJECTION) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `iterate frag_add u
      (\y:C->bool. frag_of ((Q1:(C->bool)->B->bool) y)) =
    iterate frag_add u (\y. frag_of (Q y)) /\
    iterate frag_add u
      (\y:C->bool. frag_of ((Q1':(C->bool)->B->bool) y)) =
    iterate frag_add u (\y. frag_of (Q' y))`
  (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "SF" (MP_TAC o SPECL
   [`Q:(C->bool)->B->bool`; `Q':(C->bool)->B->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Qw:(C->bool)->B->bool`
    (MP_TAC o CONJUNCT2 o CONJUNCT2) o CONJUNCT1) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `Q1'':(C->bool)->B->bool` th) THEN
    MP_TAC(SPEC `Q'':(C->bool)->B->bool` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MP_TAC(SPEC `y:C->bool` th1) THEN MP_TAC(SPEC `y:C->bool` th2))) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE COEFFICIENTS ARE FIXED (the clause (2) of CRED_SUM), for              *)
(* EVERY family La of series with the expansions of the clause (1), when v   *)
(* is not the whole field. Let sg be an automorphism of k that keeps v and   *)
(* ta a map of the places that keeps the fibres of the places of u, is       *)
(* sg-semilinear on the coordinates and keeps principal divisors. On the     *)
(* set of all tuples x with values in the maximal ideal of v AT THE          *)
(* VARIABLES the function sf y has the expansion La y (the expansions of     *)
(* (1) at the families of x; POWSER_EXPANSION_AGREE), and sf y (sg o x) =    *)
(* sg (sf y x): ta maps the families of x and their sum family to those of   *)
(* sg o x (ta fixes the points P0 y, whose coordinate is 0). The series of   *)
(* an expansion on such a set is unique, so it is fixed by sg                *)
(* (POWSER_EXPANSION_FIXED).                                                 *)
(* ------------------------------------------------------------------------- *)

let CRED_SUM_FIXED = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm u z P0.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
     valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_over (subfield_generated fb (IMAGE s v),fb) I /\
     finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I /\
     (!P. curve_place (k,l) h P
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (pm P)) /\
     (!f d. f IN w /\ ~(r f = ring_0 fb) /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!P. curve_place (k,l) h P ==> dest_frag d P = curve_ord l P f)
            ==> !q. curve_place (subfield_generated fb (IMAGE s v),fb) I q
                    ==> dest_frag (frag_extend (frag_of o pm) d) q =
                        curve_ord fb q (r f)) /\
     curve_genus (k,l) h =
     curve_genus (subfield_generated fb (IMAGE s v),fb) I /\
     FINITE u /\ CARD u = curve_genus (k,l) h /\
     (!y. y IN u
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I y) /\
     (!x. x IN ring_carrier fb /\
          (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
               ~(y IN u)
               ==> &0 <= curve_ord fb y x) /\
          (!y. y IN u ==> -- &1 <= curve_ord fb y x)
          ==> x IN IMAGE s v) /\
     (!y. y IN u
          ==> residue_disc (k,l) h v (fb,s) (w,r) y
               {P | curve_place (k,l) h P /\ pm P = y} (z y)) /\
     (!y. y IN u
          ==> curve_place (k,l) h (P0 y) /\ pm (P0 y) = y /\
              curve_eval (k,l) h (P0 y) (z y) = ring_0 k)
     /\ (?a. a IN v /\ ~(a = ring_0 k) /\ ~(ring_inv k a IN v))
     ==> !La. (!y. y IN u
                   ==> La y IN
                       ring_carrier
                        (powser_ring (subring_generated k v)
                          {c:num#(C->bool) | FST c < 2 /\ SND c IN u})) /\
              (!Q Q' Q''.
                 (!y. y IN u
                      ==> curve_place (k,l) h (Q y) /\ pm (Q y) = y) /\
                 (!y. y IN u
                      ==> curve_place (k,l) h (Q' y) /\ pm (Q' y) = y) /\
                 (!y. y IN u
                      ==> curve_place (k,l) h (Q'' y) /\ pm (Q'' y) = y) /\
                 frag_sub
                  (frag_add (iterate frag_add u (\y. frag_of (Q'' y)))
                            (iterate frag_add u (\y. frag_of (P0 y))))
                  (frag_add (iterate frag_add u (\y. frag_of (Q y)))
                            (iterate frag_add u (\y. frag_of (Q' y))))
                 IN curve_principal_divisors (k,l) h
                 ==> !y. y IN u
                         ==> powser_expansion (subring_generated k v)
                              {c:num#(C->bool) | FST c < 2 /\ SND c IN u}
                              {(\c. curve_eval (k,l) h
                                     (if FST c = 0 then Q (SND c)
                                      else Q' (SND c))
                                     (z (SND c)))}
                              (\t. curve_eval (k,l) h (Q'' y) (z y))
                              (La y))
              ==> !sg ta.
                 ring_automorphism k sg /\
                 (!a. a IN ring_carrier k ==> (sg a IN v <=> a IN v)) /\
                 (!P. curve_place (k,l) h P ==> curve_place (k,l) h (ta P)) /\
                 (!y P. y IN u /\ curve_place (k,l) h P /\ pm P = y
                        ==> pm (ta P) = y /\
                            curve_eval (k,l) h (ta P) (z y) =
                            sg (curve_eval (k,l) h P (z y))) /\
                 (!d. d IN curve_principal_divisors (k,l) h
                      ==> frag_extend (frag_of o ta) d IN
                          curve_principal_divisors (k,l) h)
                 ==> !y e. y IN u ==> sg (La y e) = La y e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL CRED_SUM_TUPLE_FAMILIES) THEN
  ASM_REWRITE_TAC[CRED_TUPLE_COORDS] THEN DISCH_THEN(LABEL_TAC "TF") THEN
  MP_TAC(SPEC_ALL CRED_SUM_COORD_FUNCTION) THEN
  ASM_REWRITE_TAC[CRED_TUPLE_COORDS] THEN
  DISCH_THEN(X_CHOOSE_THEN `sf:(C->bool)->(num#(C->bool)->A)->A`
   (LABEL_TAC "SU")) THEN
  X_GEN_TAC `La:(C->bool)->(num#(C->bool)->num)->A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "LC") (LABEL_TAC "EXP")) THEN
  MAP_EVERY X_GEN_TAC [`sg:A->A`; `ta:(B->bool)->(B->bool)`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "TAP")
     (CONJUNCTS_THEN2 (LABEL_TAC "TAF") (LABEL_TAC "TAD"))))) THEN
  MAP_EVERY X_GEN_TAC [`y:C->bool`; `e:num#(C->bool)->num`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension (k,l) (h:A->B)` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_subring (k:A ring) v` THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a:A. a IN v ==> a IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:A->bool) subring_of k` THEN
    REWRITE_TAC[subring_of; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,k) (sg:A->A) /\ sg (ring_0 k) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_automorphism (k:A ring) sg` THEN
    REWRITE_TAC[ring_automorphism; RING_ISOMORPHISM] THEN
    MESON_TAC[RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier k
          ==> (sg a IN v /\
               (sg a = ring_0 k \/ ~(ring_inv k (sg a) IN v)) <=>
               a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v)))`
  (LABEL_TAC "MI") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC VALUATION_SUBRING_AUTOMORPHISM_MAXIMAL_IDEAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Qx:(C->bool)->B->bool.
        (!y. y IN u ==> curve_place (k,l) (h:A->B) (Qx y) /\ pm (Qx y) = y)
        ==> !y. y IN u
                ==> curve_place (k,l) h (ta (Qx y)) /\
                    pm (ta (Qx y)) = y /\
                    curve_eval (k,l) h (ta (Qx y)) (z y) =
                    sg (curve_eval (k,l) h (Qx y) (z y))`
  (LABEL_TAC "TQ") THENL
   [X_GEN_TAC `Qx:(C->bool)->B->bool` THEN DISCH_TAC THEN
    X_GEN_TAC `y':C->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "TAF" (MP_TAC o SPECL
     [`y':C->bool`; `(Qx:(C->bool)->B->bool) y'`]) THEN
    REMOVE_THEN "TAP" (MP_TAC o SPEC `(Qx:(C->bool)->B->bool) y'`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:C->bool. y IN u ==> (ta:(B->bool)->(B->bool)) (P0 y) = P0 y`
  (LABEL_TAC "TP0") THENL
   [X_GEN_TAC `y':C->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `residue_disc (k,l) (h:A->B) v (fb:C ring,s) (w,r) y'
        {P | curve_place (k,l) h P /\ pm P = y'} (z y')`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o
      MATCH_MP RESIDUE_DISC_COORD_BIJECTION) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "TQ" (MP_TAC o SPEC `P0:(C->bool)->B->bool`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y':C->bool`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sg:A->A) o (La:(C->bool)->(num#(C->bool)->num)->A) y = La y`
   (fun th -> GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV) [GSYM th] THEN
              REWRITE_TAC[o_THM]) THEN
  MATCH_MP_TAC POWSER_EXPANSION_FIXED THEN
  MAP_EVERY EXISTS_TAC
   [`subring_generated (k:A ring) v`;
    `{a:A | a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v))}`;
    `{c:num#(C->bool) | FST c < 2 /\ SND c IN u}`;
    `{x:num#(C->bool)->A |
        !c. c IN {c:num#(C->bool) | FST c < 2 /\ SND c IN u}
            ==> x c IN v /\ (x c = ring_0 k \/ ~(ring_inv k (x c) IN v))}`;
    `(sf:(C->bool)->(num#(C->bool)->A)->A) y`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->bool`;
      `{a:A | a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v))}`]
     VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[maximal_ideal];
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(MP_TAC o SPEC `a:A` o GEN_REWRITE_RULE I [EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_SING];
    MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]];
    ALL_TAC;
    ALL_TAC;
    ALL_TAC] THENL
   [ALL_TAC;
    X_GEN_TAC `t:num#(C->bool)->A` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_TAC THEN UNDISCH_TAC `ring_automorphism (k:A ring) sg` THEN
    REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
    DISCH_THEN(X_CHOOSE_THEN `sgi:A->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(sgi:A->A) o (t:num#(C->bool)->A)` THEN
    REWRITE_TAC[o_THM; AND_FORALL_THM] THEN X_GEN_TAC `c:num#(C->bool)` THEN
    ASM_CASES_TAC
     `FST (c:num#(C->bool)) < 2 /\ SND c IN (u:(C->bool)->bool)` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:num#(C->bool)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:num#(C->bool)->A) c IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(sgi:A->A) (t (c:num#(C->bool))) IN ring_carrier k /\
      (sg:A->A) (sgi (t c)) = t c`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "MI" (MP_TAC o SPEC `(sgi:A->A) (t (c:num#(C->bool)))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THENL
   [ALL_TAC;
    MATCH_MP_TAC POWSER_EXPANSION_AGREE THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_TWO_COPIES THEN ASM_REWRITE_TAC[];
      USE_THEN "LC" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:num#(C->bool)->A` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_TAC THEN
    USE_THEN "TF" (MP_TAC o SPEC `x:num#(C->bool)->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:(C->bool)->B->bool`
     (X_CHOOSE_THEN `Q':(C->bool)->B->bool`
       (X_CHOOSE_THEN `Q'':(C->bool)->B->bool` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`\c:num#(C->bool).
          curve_eval (k,l) (h:A->B)
           (if FST c = 0 then Q (SND c) else Q' (SND c)) (z (SND c))`;
      `\t:num#(C->bool)->A.
           curve_eval (k,l) (h:A->B) ((Q'':(C->bool)->B->bool) y) (z y)`]
    THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "EXP" (MP_TAC o SPECL
       [`Q:(C->bool)->B->bool`; `Q':(C->bool)->B->bool`;
        `Q'':(C->bool)->B->bool`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `z:(C->bool)->B`;
        `Q:(C->bool)->B->bool`; `Q':(C->bool)->B->bool`;
        `x:num#(C->bool)->A`; `u:(C->bool)->bool`] CRED_TUPLE_COORDS) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      USE_THEN "SU" (MP_TAC o SPECL
       [`y:C->bool`; `x:num#(C->bool)->A`; `Q:(C->bool)->B->bool`;
        `Q':(C->bool)->B->bool`; `Q'':(C->bool)->B->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]] THEN
  X_GEN_TAC `x:num#(C->bool)->A` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `c:num#(C->bool)` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:num#(C->bool)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "MI" (MP_TAC o SPEC `(x:num#(C->bool)->A) c`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "TF" (MP_TAC o SPEC `x:num#(C->bool)->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(C->bool)->B->bool`
   (X_CHOOSE_THEN `Q':(C->bool)->B->bool`
     (X_CHOOSE_THEN `Q'':(C->bool)->B->bool` STRIP_ASSUME_TAC))) THEN
  REMOVE_THEN "TQ" (fun th ->
    MP_TAC(SPEC `Q'':(C->bool)->B->bool` th) THEN
    MP_TAC(SPEC `Q':(C->bool)->B->bool` th) THEN
    MP_TAC(SPEC `Q:(C->bool)->B->bool` th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  USE_THEN "SU" (MP_TAC o SPECL
   [`y:C->bool`; `x:num#(C->bool)->A`; `Q:(C->bool)->B->bool`;
    `Q':(C->bool)->B->bool`; `Q'':(C->bool)->B->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "SU" (MP_TAC o SPECL
   [`y:C->bool`; `(sg:A->A) o (x:num#(C->bool)->A)`;
    `\y:C->bool. (ta:(B->bool)->(B->bool)) (Q y)`;
    `\y:C->bool. (ta:(B->bool)->(B->bool)) (Q' y)`;
    `\y:C->bool. (ta:(B->bool)->(B->bool)) (Q'' y)`]) THEN
  REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]] THEN
  ASM_SIMP_TAC[] THEN
  USE_THEN "TAD" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  REWRITE_TAC[FRAG_EXTEND_SUB; FRAG_EXTEND_ADD] THEN
  ASM_SIMP_TAC[FRAG_EXTEND_ITERATE_FRAG_OF] THEN
  SUBGOAL_THEN
   `iterate frag_add u
      (\i:C->bool. frag_of ((ta:(B->bool)->(B->bool)) (P0 i))) =
    iterate frag_add u (\y. frag_of (P0 y))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE END: the sum on a frame, with fixed coefficients.                     *)
(* ------------------------------------------------------------------------- *)

let CRED_SUM = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm u z P0.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
     valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_over (subfield_generated fb (IMAGE s v),fb) I /\
     finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I /\
     (!P. curve_place (k,l) h P
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (pm P)) /\
     (!f d. f IN w /\ ~(r f = ring_0 fb) /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!P. curve_place (k,l) h P ==> dest_frag d P = curve_ord l P f)
            ==> !q. curve_place (subfield_generated fb (IMAGE s v),fb) I q
                    ==> dest_frag (frag_extend (frag_of o pm) d) q =
                        curve_ord fb q (r f)) /\
     curve_genus (k,l) h =
     curve_genus (subfield_generated fb (IMAGE s v),fb) I /\
     FINITE u /\ CARD u = curve_genus (k,l) h /\
     (!y. y IN u
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I y) /\
     (!x. x IN ring_carrier fb /\
          (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
               ~(y IN u)
               ==> &0 <= curve_ord fb y x) /\
          (!y. y IN u ==> -- &1 <= curve_ord fb y x)
          ==> x IN IMAGE s v) /\
     (!y. y IN u
          ==> residue_disc (k,l) h v (fb,s) (w,r) y
               {P | curve_place (k,l) h P /\ pm P = y} (z y)) /\
     (!y. y IN u
          ==> curve_place (k,l) h (P0 y) /\ pm (P0 y) = y /\
              curve_eval (k,l) h (P0 y) (z y) = ring_0 k)
     /\ (?a. a IN v /\ ~(a = ring_0 k) /\ ~(ring_inv k a IN v))
     ==> ?La. (!y. y IN u
                   ==> La y IN
                       ring_carrier
                        (powser_ring (subring_generated k v)
                          {c:num#(C->bool) | FST c < 2 /\ SND c IN u}) /\
                       La y monomial_1 = ring_0 k) /\
              (!Q Q' Q''.
                 (!y. y IN u
                      ==> curve_place (k,l) h (Q y) /\ pm (Q y) = y) /\
                 (!y. y IN u
                      ==> curve_place (k,l) h (Q' y) /\ pm (Q' y) = y) /\
                 (!y. y IN u
                      ==> curve_place (k,l) h (Q'' y) /\ pm (Q'' y) = y) /\
                 frag_sub
                  (frag_add (iterate frag_add u (\y. frag_of (Q'' y)))
                            (iterate frag_add u (\y. frag_of (P0 y))))
                  (frag_add (iterate frag_add u (\y. frag_of (Q y)))
                            (iterate frag_add u (\y. frag_of (Q' y))))
                 IN curve_principal_divisors (k,l) h
                 ==> !y. y IN u
                         ==> powser_expansion (subring_generated k v)
                              {c:num#(C->bool) | FST c < 2 /\ SND c IN u}
                              {(\c. curve_eval (k,l) h
                                     (if FST c = 0 then Q (SND c)
                                      else Q' (SND c))
                                     (z (SND c)))}
                              (\t. curve_eval (k,l) h (Q'' y) (z y))
                              (La y)) /\
              (!sg ta.
                 ring_automorphism k sg /\
                 (!a. a IN ring_carrier k ==> (sg a IN v <=> a IN v)) /\
                 (!P. curve_place (k,l) h P ==> curve_place (k,l) h (ta P)) /\
                 (!y P. y IN u /\ curve_place (k,l) h P /\ pm P = y
                        ==> pm (ta P) = y /\
                            curve_eval (k,l) h (ta P) (z y) =
                            sg (curve_eval (k,l) h P (z y))) /\
                 (!d. d IN curve_principal_divisors (k,l) h
                      ==> frag_extend (frag_of o ta) d IN
                          curve_principal_divisors (k,l) h)
                 ==> !y e. y IN u ==> sg (La y e) = La y e)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL CRED_SUM_EXPANSION) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `La:(C->bool)->(num#(C->bool)->num)->A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL CRED_SUM_FIXED) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `La:(C->bool)->(num#(C->bool)->num)->A`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[]; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC]);;

the_interface := mg_cred_sum_saved_interface;;
type_invention_error := mg_cred_sum_saved_tie;;
