(* ========================================================================= *)
(* One frame on the kernel of reduction of a curve with good constant        *)
(* reduction: the coordinates of the divisor classes with principal          *)
(* reduction and the power series of their sum.                              *)
(*                                                                           *)
(* THE SETTING: k algebraically closed with a valuation subring v that is    *)
(* not k, l the function field of a curve over k, (w,r) a regular            *)
(* prolongation of v to l whose residue field fb is the function field of a  *)
(* curve of the same genus over the residue field of v, pm a map of the      *)
(* places of l to those of fb with the divisor law, a set u of genus many    *)
(* places of fb in general position, and for every y of u a function z y of  *)
(* w, regular on the fibre {P | pm P = y}, whose residue has order 1 at y.   *)
(* Then the fibre of y is a residue disc with coordinate z y                 *)
(* (CURVE_CRED_FRAME_DISC of FLT/mg_cred_frame.ml); P0 y is its place        *)
(* with z y = 0. A FAMILY is a map Q with Q y a place in the fibre of y (y   *)
(* in u), D(Q) the sum of the Q y. A KERNEL CLASS is a class of curve_pic0   *)
(* (k,l) h that holds a divisor whose push forward frag_extend (frag_of o    *)
(* pm) is principal on the residue curve (where pm induces a reduction map   *)
(* of the divisor classes of degree 0: a class in its kernel).               *)
(*                                                                           *)
(* CRED_KERNEL_CLASS_FAMILY: a class is a kernel class if and only if it     *)
(* holds D(Q) - D(P0) for a family Q; that family is unique on u; and for    *)
(* families Q, Q' of two classes the product class holds D(Q'') - D(P0) for  *)
(* a family Q'' with Q'' + D(P0) - Q - Q' principal (from                    *)
(* CURVE_CRED_FRAME_CLASSES of FLT/mg_cred_frame.ml at a member of the       *)
(* class, at D(Q) - D(P0) and at the sum of two such divisors).              *)
(*                                                                           *)
(* THE MAIN THEOREM, CRED_ONE_FRAME: there are xf and La such that on the    *)
(* kernel classes: xf y c lies in the maximal ideal of v (xf y c is the      *)
(* value of z y at the place Q y of the family of c); the xf y (y in u)      *)
(* separate the kernel classes; La y is a power series over v in the         *)
(* variables (0,y'), (1,y') (y' in u) without constant term; xf y of the     *)
(* product of c and c' has the expansion La y at the tuple of the xf y' c    *)
(* and the xf y' c'; and for every automorphism sg of k that keeps v and     *)
(* comes with a map ta of the places that keeps the fibres of the places of  *)
(* u, has z y (ta P) = sg (z y P) there and maps principal divisors to       *)
(* principal divisors: sg fixes the coefficients of La y, and xf y of the    *)
(* image class of c under ta is sg (xf y c). (u may be empty: then any two   *)
(* kernel classes are equal.)                                                *)
(*                                                                           *)
(* THE SUM: CRED_ONE_FRAME rests on the theorem CRED_SUM of FLT/             *)
(* mg_cred_sum.ml (the sum on a frame, with coefficients fixed by the        *)
(* semilinear automorphisms that keep the frame); the other theorems of      *)
(* the file do not use it. It is used by ISPECL with all its variables and   *)
(* through the three clauses of its conclusion.                              *)
(*                                                                           *)
(* NEEDS: FLT/mg_cred_frame.ml (the discs and the classes of a frame)        *)
(* and FLT/mg_cred_sum.ml (CRED_SUM, and three lemmas that are taken         *)
(* from it by name: RESIDUE_DISC_COORD_BIJECTION, CRED_FAMILY_DIVISOR,       *)
(* FRAG_EXTEND_ITERATE_FRAG_OF).                                             *)
(*                                                                           *)
(* General lemmas:                                                           *)
(* CURVE_PIC0_CLASS_DIVISORS (the members of a class of                      *)
(* Pic0), CURVE_PIC0_CLASS_MUL_DIVISOR (the sum of members lies in the       *)
(* product class).                                                           *)
(* ========================================================================= *)

let mg_cred_one_frame_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cred_frame.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_cred_sum.ml";;
type_invention_error := false;;
needs "FLT/curveresiduedisc.ml";;
type_invention_error := false;;
needs "FLT/curveweil.ml";;
type_invention_error := false;;
needs "FLT/mg_powser_expansion.ml";;
type_invention_error := mg_cred_one_frame_saved_tie;;

let mg_cred_one_frame_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The members of a class of Pic0: a class c is the coset of each of its     *)
(* divisors d, which has degree 0, and its members are the divisors e of     *)
(* degree 0 with e - d principal.                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_CLASS_DIVISORS = prove
 (`!k l (h:A->B) c d.
        field l /\ c IN group_carrier(curve_pic0 (k,l) h) /\ d IN c
        ==> d IN group_carrier
                  (free_abelian_group {w | curve_place (k,l) h w}) /\
            curve_divisor_degree (k,l) h d = &0 /\
            c = right_coset (free_abelian_group {w | curve_place (k,l) h w})
                  (curve_principal_divisors (k,l) h INTER
                   {e | curve_divisor_degree (k,l) h e = &0}) d /\
            (!e. e IN c <=>
                 e IN group_carrier
                       (free_abelian_group {w | curve_place (k,l) h w}) /\
                 curve_divisor_degree (k,l) h e = &0 /\
                 frag_sub e d IN curve_principal_divisors (k,l) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?d0. d0 IN group_carrier
                (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
         curve_divisor_degree (k,l) h d0 = &0 /\
         c = right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {e | curve_divisor_degree (k,l) h e = &0}) d0`
  MP_TAC THENL
   [UNDISCH_TAC `c IN group_carrier(curve_pic0 (k,l) (h:A->B))` THEN
    ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:(B->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d0:(B->bool)frag`;
                 `d:(B->bool)frag`] CURVE_PIC0_COSET_MEMBER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:(B->bool)frag` THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d0:(B->bool)frag`;
                   `e:(B->bool)frag`] CURVE_PIC0_COSET_MEMBER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
      `curve_principal_divisors (k,l) (h:A->B) INTER
       {e | curve_divisor_degree (k,l) h e = &0}`;
      `e:(B->bool)frag`; `d:(B->bool)frag`] RIGHT_COSET_EQ) THEN
    ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP] THEN
    REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; IN_INTER] THEN
    REWRITE_TAC[FRAG_MODULE
     `!a b:A frag. frag_add a (frag_neg b) = frag_sub a b`] THEN
    SIMP_TAC[];
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
      `curve_principal_divisors (k,l) (h:A->B) INTER
       {e | curve_divisor_degree (k,l) h e = &0}`;
      `e:(B->bool)frag`; `d:(B->bool)frag`] RIGHT_COSET_EQ) THEN
    ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP] THEN
    REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; IN_INTER; IN_ELIM_THM] THEN
    REWRITE_TAC[FRAG_MODULE
     `!a b:A frag. frag_add a (frag_neg b) = frag_sub a b`] THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; INT_SUB_REFL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
    ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP]]);;

(* ------------------------------------------------------------------------- *)
(* The product of two classes of Pic0 holds the sum of a member of the one   *)
(* and a member of the other.                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_CLASS_MUL_DIVISOR = prove
 (`!k l (h:A->B) c c' d d'.
        field l /\
        c IN group_carrier(curve_pic0 (k,l) h) /\
        c' IN group_carrier(curve_pic0 (k,l) h) /\
        d IN c /\ d' IN c'
        ==> frag_add d d' IN group_mul (curve_pic0 (k,l) h) c c'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `c:(B->bool)frag->bool`; `d:(B->bool)frag`]
    CURVE_PIC0_CLASS_DIVISORS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths] THEN SUBST1_TAC(el 2 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `c':(B->bool)frag->bool`; `d':(B->bool)frag`]
    CURVE_PIC0_CLASS_DIVISORS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths] THEN SUBST1_TAC(el 2 ths)) THEN
  ASM_SIMP_TAC[CURVE_PIC0_MUL] THEN
  MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
  ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP; FREE_ABELIAN_GROUP_CLOSURE]);;

(* ========================================================================= *)
(* THE FRAME: a finite set u of places of the residue curve, each with a     *)
(* residue disc {P | pm P = y} with coordinate z y. A FAMILY is a map Q      *)
(* with Q y a place in the disc of y, for y in u; its divisor is the sum of  *)
(* the Q y.                                                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The difference of the divisors of two families is a divisor of degree 0   *)
(* with push forward 0.                                                      *)
(* ------------------------------------------------------------------------- *)

let CRED_FAMILY_DIFFERENCE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm u z Q Q'.
        FINITE u /\
        (!y. y IN u
             ==> residue_disc (k,l) h v (fb,s) (w,r) y
                  {P | curve_place (k,l) h P /\ pm P = y} (z y)) /\
        (!y. y IN u ==> curve_place (k,l) h (Q y) /\ pm (Q y) = y) /\
        (!y. y IN u ==> curve_place (k,l) h (Q' y) /\ pm (Q' y) = y)
        ==> frag_sub (iterate frag_add u (\y. frag_of (Q y)))
                     (iterate frag_add u (\y. frag_of (Q' y))) IN
            group_carrier
             (free_abelian_group {P | curve_place (k,l) h P}) /\
            curve_divisor_degree (k,l) h
             (frag_sub (iterate frag_add u (\y. frag_of (Q y)))
                       (iterate frag_add u (\y. frag_of (Q' y)))) = &0 /\
            frag_extend (frag_of o pm)
             (frag_sub (iterate frag_add u (\y. frag_of (Q y)))
                       (iterate frag_add u (\y. frag_of (Q' y)))) = frag_0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`;
    `z:(C->bool)->B`; `Q':(C->bool)->B->bool`] CRED_FAMILY_DIVISOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`;
    `z:(C->bool)->B`; `Q:(C->bool)->B->bool`] CRED_FAMILY_DIVISOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE];
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; INT_SUB_REFL];
    ASM_REWRITE_TAC[FRAG_EXTEND_SUB] THEN CONV_TAC FRAG_MODULE]);;

(* ========================================================================= *)
(* THE SETTING of the theorems below: a regular prolongation (w,r) of the    *)
(* valuation ring v of the algebraically closed field k to the function      *)
(* field l of a curve, with residue curve fb of the same genus, a place map  *)
(* pm with the divisor law, and A FRAME: a set u of genus many places of fb  *)
(* in general position, each with a residue disc {P | pm P = y} with         *)
(* coordinate z y and the point P0 y with coordinate 0.                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* THE KERNEL CLASSES AND THEIR FAMILIES. (1) A class of Pic0 holds a        *)
(* divisor with principal push forward if and only if it holds D(Q) - D(P0)  *)
(* for a family Q. (2) Two families Q, Q' with D(Q) - D(P0) and D(Q') -      *)
(* D(P0) in one class agree on u. (3) If c holds D(Q) - D(P0) and c' holds   *)
(* D(Q') - D(P0), then the product class holds D(Q'') - D(P0) for a family   *)
(* Q'' with Q'' + D(P0) - Q - Q' principal.                                  *)
(* ------------------------------------------------------------------------- *)

let CRED_KERNEL_CLASS_FAMILY = prove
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
     ==> (!c. c IN group_carrier(curve_pic0 (k,l) h)
              ==> ((?d. d IN c /\
                        frag_extend (frag_of o pm) d IN
                        curve_principal_divisors
                         (subfield_generated fb (IMAGE s v),fb) I) <=>
                   (?Q. (!y. y IN u
                             ==> curve_place (k,l) h (Q y) /\
                                 pm (Q y) = y) /\
                        frag_sub (iterate frag_add u (\y. frag_of (Q y)))
                                 (iterate frag_add u (\y. frag_of (P0 y)))
                        IN c))) /\
         (!c Q Q'.
              c IN group_carrier(curve_pic0 (k,l) h) /\
              (!y. y IN u ==> curve_place (k,l) h (Q y) /\ pm (Q y) = y) /\
              frag_sub (iterate frag_add u (\y. frag_of (Q y)))
                       (iterate frag_add u (\y. frag_of (P0 y))) IN c /\
              (!y. y IN u ==> curve_place (k,l) h (Q' y) /\ pm (Q' y) = y) /\
              frag_sub (iterate frag_add u (\y. frag_of (Q' y)))
                       (iterate frag_add u (\y. frag_of (P0 y))) IN c
              ==> !y. y IN u ==> Q' y = Q y) /\
         (!c c' Q Q'.
              c IN group_carrier(curve_pic0 (k,l) h) /\
              c' IN group_carrier(curve_pic0 (k,l) h) /\
              (!y. y IN u ==> curve_place (k,l) h (Q y) /\ pm (Q y) = y) /\
              frag_sub (iterate frag_add u (\y. frag_of (Q y)))
                       (iterate frag_add u (\y. frag_of (P0 y))) IN c /\
              (!y. y IN u ==> curve_place (k,l) h (Q' y) /\ pm (Q' y) = y) /\
              frag_sub (iterate frag_add u (\y. frag_of (Q' y)))
                       (iterate frag_add u (\y. frag_of (P0 y))) IN c'
              ==> ?Q''. (!y. y IN u
                             ==> curve_place (k,l) h (Q'' y) /\
                                 pm (Q'' y) = y) /\
                        frag_sub
                         (iterate frag_add u (\y. frag_of (Q'' y)))
                         (iterate frag_add u (\y. frag_of (P0 y)))
                        IN group_mul (curve_pic0 (k,l) h) c c' /\
                        frag_sub
                         (frag_add (iterate frag_add u (\y. frag_of (Q'' y)))
                                   (iterate frag_add u (\y. frag_of (P0 y))))
                         (frag_add (iterate frag_add u (\y. frag_of (Q y)))
                                   (iterate frag_add u (\y. frag_of (Q' y))))
                        IN curve_principal_divisors (k,l) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`;
    `z:(C->bool)->B`; `P0:(C->bool)->B->bool`] CURVE_CRED_FRAME_CLASSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cls")] THEN
  SUBGOAL_THEN `field (l:B ring) /\ field (fb:C ring)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`finitely_generated_extension
        (subfield_generated fb (IMAGE (s:A->C) v),fb) I`;
      `field_extension (k,l) (h:A->B)`] THEN
    SIMP_TAC[finitely_generated_extension; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_0 IN curve_principal_divisors
               (subfield_generated fb (IMAGE (s:A->C) v),fb) I /\
    frag_0 IN curve_principal_divisors (k,l) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated (fb:C ring) (IMAGE (s:A->C) v)`;
                     `fb:C ring`; `I:C->C`]
        CURVE_PRINCIPAL_DIVISORS_SUBGROUP);
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        CURVE_PRINCIPAL_DIVISORS_SUBGROUP)] THEN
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
        ==> frag_sub (iterate frag_add u (\y. frag_of (Q y)))
                     (iterate frag_add u (\y. frag_of (P0 y))) IN
            group_carrier
             (free_abelian_group {P | curve_place (k,l) h P}) /\
            curve_divisor_degree (k,l) h
             (frag_sub (iterate frag_add u (\y. frag_of (Q y)))
                       (iterate frag_add u (\y. frag_of (P0 y)))) = &0 /\
            frag_extend (frag_of o pm)
             (frag_sub (iterate frag_add u (\y. frag_of (Q y)))
                       (iterate frag_add u (\y. frag_of (P0 y)))) = frag_0`
  (LABEL_TAC "fam") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`;
      `u:(C->bool)->bool`; `z:(C->bool)->B`; `Q:(C->bool)->B->bool`;
      `P0:(C->bool)->B->bool`] CRED_FAMILY_DIFFERENCE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:(B->bool)frag->bool` THEN DISCH_TAC THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `c:(B->bool)frag->bool`; `d:(B->bool)frag`]
        CURVE_PIC0_CLASS_DIVISORS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th ->
        let ths = CONJUNCTS th in
        MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths] THEN
        LABEL_TAC "mem" (el 3 ths)) THEN
      REMOVE_THEN "cls" (MP_TAC o SPEC `d:(B->bool)frag`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `Q:(C->bool)->B->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))) THEN
      EXISTS_TAC `Q:(C->bool)->B->bool` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "fam" (MP_TAC o SPEC `Q:(C->bool)->B->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `Q:(C->bool)->B->bool` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `frag_sub (iterate frag_add u
                   (\y. frag_of ((Q:(C->bool)->B->bool) y)))
                 (iterate frag_add u
                   (\y. frag_of ((P0:(C->bool)->B->bool) y)))` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "fam" (MP_TAC o SPEC `Q:(C->bool)->B->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
      FIRST_ASSUM ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC
     [`c:(B->bool)frag->bool`; `Q:(C->bool)->B->bool`;
      `Q':(C->bool)->B->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "fam" (MP_TAC o SPEC `Q:(C->bool)->B->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `c:(B->bool)frag->bool`;
      `frag_sub (iterate frag_add u
                  (\y. frag_of ((Q:(C->bool)->B->bool) y)))
                (iterate frag_add u
                  (\y. frag_of ((P0:(C->bool)->B->bool) y)))`]
      CURVE_PIC0_CLASS_DIVISORS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `frag_sub (iterate frag_add u
                 (\y. frag_of ((Q':(C->bool)->B->bool) y)))
               (iterate frag_add u
                 (\y. frag_of ((P0:(C->bool)->B->bool) y)))` o
     el 3 o CONJUNCTS) THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
    REMOVE_THEN "cls" (MP_TAC o SPEC
     `frag_sub (iterate frag_add u
                 (\y. frag_of ((Q:(C->bool)->B->bool) y)))
               (iterate frag_add u
                 (\y. frag_of ((P0:(C->bool)->B->bool) y)))`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q0:(C->bool)->B->bool`
     (MP_TAC o last o CONJUNCTS)) THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `Q':(C->bool)->B->bool` th) THEN
      MP_TAC(SPEC `Q:(C->bool)->B->bool` th)) THEN
    ASM_REWRITE_TAC[FRAG_MODULE `frag_sub (x:A frag) x = frag_0`] THEN
    MESON_TAC[];
    MAP_EVERY X_GEN_TAC
     [`c:(B->bool)frag->bool`; `c':(B->bool)frag->bool`;
      `Q:(C->bool)->B->bool`; `Q':(C->bool)->B->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "fam" (MP_TAC o SPEC `Q:(C->bool)->B->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "fam" (MP_TAC o SPEC `Q':(C->bool)->B->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ABBREV_TAC
     `dq = iterate frag_add u
            (\y:C->bool. frag_of ((Q:(C->bool)->B->bool) y))` THEN
    ABBREV_TAC
     `dq' = iterate frag_add u
             (\y:C->bool. frag_of ((Q':(C->bool)->B->bool) y))` THEN
    ABBREV_TAC
     `d0 = iterate frag_add u
            (\y:C->bool. frag_of ((P0:(C->bool)->B->bool) y))` THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `c:(B->bool)frag->bool`;
      `c':(B->bool)frag->bool`; `frag_sub dq (d0:(B->bool)frag)`;
      `frag_sub dq' (d0:(B->bool)frag)`] CURVE_PIC0_CLASS_MUL_DIVISOR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `group_mul (curve_pic0 (k,l) (h:A->B)) c c' IN
      group_carrier(curve_pic0 (k,l) h)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`;
      `group_mul (curve_pic0 (k,l) (h:A->B)) c c'`;
      `frag_add (frag_sub dq (d0:(B->bool)frag)) (frag_sub dq' d0)`]
      CURVE_PIC0_CLASS_DIVISORS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      let ths = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths] THEN
      LABEL_TAC "mem" (el 3 ths)) THEN
    REMOVE_THEN "cls" (MP_TAC o SPEC
     `frag_add (frag_sub dq (d0:(B->bool)frag)) (frag_sub dq' d0)`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FRAG_EXTEND_ADD;
                      FRAG_MODULE `frag_add frag_0 (x:A frag) = x`];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q2:(C->bool)->B->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))) THEN
    EXISTS_TAC `Q2:(C->bool)->B->bool` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "fam" (MP_TAC o SPEC `Q2:(C->bool)->B->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `frag_sub
         (frag_add (iterate frag_add u
                     (\y. frag_of ((Q2:(C->bool)->B->bool) y)))
                   (d0:(B->bool)frag))
         (frag_add dq dq') =
        frag_sub
         (frag_sub (iterate frag_add u
                     (\y. frag_of ((Q2:(C->bool)->B->bool) y)))
                   d0)
         (frag_add (frag_sub dq d0) (frag_sub dq' d0))`
      SUBST1_TAC THENL [CONV_TAC FRAG_MODULE; FIRST_ASSUM ACCEPT_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* THE MAIN THEOREM: the coordinates xf of the kernel classes and the        *)
(* series La of their sum. In the proof Qf c is the family of the kernel     *)
(* class c (CRED_KERNEL_CLASS_FAMILY (1), by choice), xf y c the value of    *)
(* z y at Qf c y, and La the series of CRED_SUM.                             *)
(* ------------------------------------------------------------------------- *)

let CRED_ONE_FRAME = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm u z.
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
          ==> z y IN w /\
              (!P. curve_place (k,l) h P /\ pm P = y ==> z y IN P) /\
              curve_ord fb y (r (z y)) = &1)
     /\ (?a. a IN v /\ ~(a = ring_0 k) /\ ~(ring_inv k a IN v))
     ==> ?xf La.
          (!y c. y IN u /\
                 c IN group_carrier(curve_pic0 (k,l) h) /\
                 (?d. d IN c /\
                      frag_extend (frag_of o pm) d IN
                      curve_principal_divisors
                       (subfield_generated fb (IMAGE s v),fb) I)
                 ==> xf y c IN v /\
                     (xf y c = ring_0 k \/ ~(ring_inv k (xf y c) IN v))) /\
          (!c c'. c IN group_carrier(curve_pic0 (k,l) h) /\
                  (?d. d IN c /\
                       frag_extend (frag_of o pm) d IN
                       curve_principal_divisors
                        (subfield_generated fb (IMAGE s v),fb) I) /\
                  c' IN group_carrier(curve_pic0 (k,l) h) /\
                  (?d. d IN c' /\
                       frag_extend (frag_of o pm) d IN
                       curve_principal_divisors
                        (subfield_generated fb (IMAGE s v),fb) I) /\
                  (!y. y IN u ==> (xf y c:A) = xf y c')
                  ==> c = c') /\
          (!y. y IN u
               ==> La y IN
                   ring_carrier
                    (powser_ring (subring_generated k v)
                      {e:num#(C->bool) | FST e < 2 /\ SND e IN u}) /\
                   La y monomial_1 = ring_0 k) /\
          (!y c c'.
              y IN u /\
              c IN group_carrier(curve_pic0 (k,l) h) /\
              (?d. d IN c /\
                   frag_extend (frag_of o pm) d IN
                   curve_principal_divisors
                    (subfield_generated fb (IMAGE s v),fb) I) /\
              c' IN group_carrier(curve_pic0 (k,l) h) /\
              (?d. d IN c' /\
                   frag_extend (frag_of o pm) d IN
                   curve_principal_divisors
                    (subfield_generated fb (IMAGE s v),fb) I)
              ==> powser_expansion (subring_generated k v)
                   {e:num#(C->bool) | FST e < 2 /\ SND e IN u}
                   {(\e. if FST e = 0 then xf (SND e) c else xf (SND e) c')}
                   (\t. xf y (group_mul (curve_pic0 (k,l) h) c c'))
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
              ==> (!y e. y IN u ==> sg (La y e) = La y e) /\
                  (!y c. y IN u /\
                         c IN group_carrier(curve_pic0 (k,l) h) /\
                         (?d. d IN c /\
                              frag_extend (frag_of o pm) d IN
                              curve_principal_divisors
                               (subfield_generated fb (IMAGE s v),fb) I) /\
                         IMAGE (frag_extend (frag_of o ta)) c IN
                         group_carrier(curve_pic0 (k,l) h) /\
                         (?d. d IN IMAGE (frag_extend (frag_of o ta)) c /\
                              frag_extend (frag_of o pm) d IN
                              curve_principal_divisors
                               (subfield_generated fb (IMAGE s v),fb) I)
                         ==> xf y (IMAGE (frag_extend (frag_of o ta)) c) =
                             sg (xf y c)))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe ac co fg vs rp cob fgb pmp law gen fin card up gp zf nt" THEN
  SUBGOAL_THEN `field (l:B ring) /\ ring_0 k IN (v:A->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "fe" MP_TAC THEN SIMP_TAC[field_extension];
      USE_THEN "vs" MP_TAC THEN REWRITE_TAC[valuation_subring] THEN
      MESON_TAC[IN_SUBRING_0]];
    ALL_TAC] THEN
  (* The discs and their points with coordinate 0.                           *)
  SUBGOAL_THEN
   `!y. y IN u
        ==> residue_disc (k,l) (h:A->B) v (fb:C ring,s) (w,r) y
             {P | curve_place (k,l) h P /\ pm P = y} (z y)`
  (LABEL_TAC "disc") THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "zf" (MP_TAC o SPEC `y:C->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "up" (MP_TAC o SPEC `y:C->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MATCH_MP_TAC CURVE_CRED_FRAME_DISC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN u
        ==> ?P. curve_place (k,l) (h:A->B) P /\
                (pm:(B->bool)->(C->bool)) P = y /\
                curve_eval (k,l) h P (z y) = ring_0 k`
  (X_CHOOSE_THEN `P0:(C->bool)->B->bool` (LABEL_TAC "p0") o
   REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "disc" (MP_TAC o SPEC `y:C->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_0 k:A` o CONJUNCT1 o CONJUNCT2 o
      MATCH_MP RESIDUE_DISC_COORD_BIJECTION) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  (* The kernel classes and their families; the family Qf c by choice.       *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`;
    `z:(C->bool)->B`; `P0:(C->bool)->B->bool`] CRED_KERNEL_CLASS_FAMILY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ka")
   (CONJUNCTS_THEN2 (LABEL_TAC "kb") (LABEL_TAC "kc"))) THEN
  SUBGOAL_THEN
   `!c. c IN group_carrier(curve_pic0 (k,l) (h:A->B)) /\
        (?d. d IN c /\
             frag_extend (frag_of o (pm:(B->bool)->(C->bool))) d IN
             curve_principal_divisors
              (subfield_generated fb (IMAGE (s:A->C) v),fb) I)
        ==> ?Q. (!y. y IN u
                     ==> curve_place (k,l) h (Q y) /\ pm (Q y) = y) /\
                frag_sub (iterate frag_add u (\y. frag_of (Q y)))
                         (iterate frag_add u
                           (\y. frag_of ((P0:(C->bool)->B->bool) y)))
                IN c`
  (X_CHOOSE_THEN `Qf:((B->bool)frag->bool)->(C->bool)->B->bool`
    (LABEL_TAC "qf") o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
  THENL
   [X_GEN_TAC `c:(B->bool)frag->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    USE_THEN "ka" (MP_TAC o SPEC `c:(B->bool)frag->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> DISCH_THEN(ACCEPT_TAC o EQ_MP th));
    ALL_TAC] THEN
  (* The series of the sum (CRED_SUM).                                       *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`;
    `z:(C->bool)->B`; `P0:(C->bool)->B->bool`] CRED_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `La:(C->bool)->(num#(C->bool)->num)->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "la0")
     (CONJUNCTS_THEN2 (LABEL_TAC "la1") (LABEL_TAC "la2")))) THEN
  EXISTS_TAC
   `\(y:C->bool) (c:(B->bool)frag->bool).
        curve_eval (k,l) (h:A->B)
         ((Qf:((B->bool)frag->bool)->(C->bool)->B->bool) c y) (z y)` THEN
  EXISTS_TAC `La:(C->bool)->(num#(C->bool)->num)->A` THEN BETA_TAC THEN
  REPEAT CONJ_TAC THENL
   [(* The values lie in the maximal ideal.                                  *)
    MAP_EVERY X_GEN_TAC [`y:C->bool`; `c:(B->bool)frag->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    DISCH_THEN(fun th -> USE_THEN "qf" (fun q -> MP_TAC(MATCH_MP q th))) THEN
    DISCH_THEN(MP_TAC o SPEC `y:C->bool` o CONJUNCT1) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "disc" (MP_TAC o SPEC `y:C->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o
      SPEC `(Qf:((B->bool)frag->bool)->(C->bool)->B->bool) c y` o
      CONJUNCT1 o MATCH_MP RESIDUE_DISC_COORD_BIJECTION) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    (* The coordinates separate the kernel classes.                          *)
    MAP_EVERY X_GEN_TAC
     [`c:(B->bool)frag->bool`; `c':(B->bool)frag->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1")
     (CONJUNCTS_THEN2 (LABEL_TAC "k1")
       (CONJUNCTS_THEN2 (LABEL_TAC "c2")
         (CONJUNCTS_THEN2 (LABEL_TAC "k2") (LABEL_TAC "eq"))))) THEN
    USE_THEN "qf" (MP_TAC o SPEC `c:(B->bool)frag->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f1") (LABEL_TAC "m1")) THEN
    USE_THEN "qf" (MP_TAC o SPEC `c':(B->bool)frag->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f2") (LABEL_TAC "m2")) THEN
    SUBGOAL_THEN
     `!y. y IN u
          ==> (Qf:((B->bool)frag->bool)->(C->bool)->B->bool) c y =
              Qf c' y`
    (LABEL_TAC "qq") THENL
     [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
      USE_THEN "disc" (MP_TAC o SPEC `y:C->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
        MATCH_MP RESIDUE_DISC_COORD_BIJECTION) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      USE_THEN "f1" (MP_TAC o SPEC `y:C->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "f2" (MP_TAC o SPEC `y:C->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "eq" (MP_TAC o SPEC `y:C->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `iterate frag_add u
       (\y. frag_of
             ((Qf:((B->bool)frag->bool)->(C->bool)->B->bool) c y)) =
      iterate frag_add u (\y. frag_of (Qf c' y))`
    (fun th -> REMOVE_THEN "m1" (ASSUME_TAC o SUBS[th])) THENL
     [MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
      X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN BETA_TAC THEN
      AP_TERM_TAC THEN USE_THEN "qq" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `c:(B->bool)frag->bool`;
      `frag_sub
        (iterate frag_add u
          (\y. frag_of
                ((Qf:((B->bool)frag->bool)->(C->bool)->B->bool) c' y)))
        (iterate frag_add u (\y. frag_of ((P0:(C->bool)->B->bool) y)))`]
      CURVE_PIC0_CLASS_DIVISORS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "e1" o el 2 o CONJUNCTS) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `c':(B->bool)frag->bool`;
      `frag_sub
        (iterate frag_add u
          (\y. frag_of
                ((Qf:((B->bool)frag->bool)->(C->bool)->B->bool) c' y)))
        (iterate frag_add u (\y. frag_of ((P0:(C->bool)->B->bool) y)))`]
      CURVE_PIC0_CLASS_DIVISORS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th2 -> USE_THEN "e1" (fun th1 ->
      ACCEPT_TAC(TRANS th1 (SYM(el 2 (CONJUNCTS th2))))));
    (* The series: the first clause of CRED_SUM.                             *)
    USE_THEN "la0" ACCEPT_TAC;
    (* The sum: the family of the product class is the sum family.           *)
    MAP_EVERY X_GEN_TAC
     [`y:C->bool`; `c:(B->bool)frag->bool`; `c':(B->bool)frag->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yu")
     (CONJUNCTS_THEN2 (LABEL_TAC "c1")
       (CONJUNCTS_THEN2 (LABEL_TAC "k1")
         (CONJUNCTS_THEN2 (LABEL_TAC "c2") (LABEL_TAC "k2"))))) THEN
    USE_THEN "qf" (MP_TAC o SPEC `c:(B->bool)frag->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f1") (LABEL_TAC "m1")) THEN
    USE_THEN "qf" (MP_TAC o SPEC `c':(B->bool)frag->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f2") (LABEL_TAC "m2")) THEN
    USE_THEN "kc" (MP_TAC o SPECL
     [`c:(B->bool)frag->bool`; `c':(B->bool)frag->bool`;
      `(Qf:((B->bool)frag->bool)->(C->bool)->B->bool) c`;
      `(Qf:((B->bool)frag->bool)->(C->bool)->B->bool) c'`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q2:(C->bool)->B->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "f3")
       (CONJUNCTS_THEN2 (LABEL_TAC "m3") (LABEL_TAC "pr")))) THEN
    SUBGOAL_THEN
     `group_mul (curve_pic0 (k,l) (h:A->B)) c c' IN
      group_carrier(curve_pic0 (k,l) h)`
    (LABEL_TAC "c3") THENL
     [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "ka" (MP_TAC o SPEC
     `group_mul (curve_pic0 (k,l) (h:A->B)) c c'`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN
    ANTS_TAC THENL
     [EXISTS_TAC `Q2:(C->bool)->B->bool` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(LABEL_TAC "k3")] THEN
    USE_THEN "qf" (MP_TAC o SPEC
     `group_mul (curve_pic0 (k,l) (h:A->B)) c c'`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f4") (LABEL_TAC "m4")) THEN
    USE_THEN "kb" (MP_TAC o SPECL
     [`group_mul (curve_pic0 (k,l) (h:A->B)) c c'`;
      `Q2:(C->bool)->B->bool`;
      `(Qf:((B->bool)frag->bool)->(C->bool)->B->bool)
        (group_mul (curve_pic0 (k,l) (h:A->B)) c c')`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:C->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "la1" (MP_TAC o SPECL
     [`(Qf:((B->bool)frag->bool)->(C->bool)->B->bool) c`;
      `(Qf:((B->bool)frag->bool)->(C->bool)->B->bool) c'`;
      `Q2:(C->bool)->B->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:C->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o REWRITE_RULE[COND_RAND; COND_RATOR]);
    (* The semilinear pairs: the series by CRED_SUM; ta fixes the P0 y       *)
    (* and maps the family of c to the family of the image class.            *)
    MAP_EVERY X_GEN_TAC [`sg:A->A`; `ta:(B->bool)->(B->bool)`] THEN
    DISCH_THEN(fun th ->
      CONJ_TAC THENL
       [USE_THEN "la2" (fun la -> ACCEPT_TAC(MATCH_MP la th)); ALL_TAC] THEN
      MP_TAC th) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sa")
     (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "tp")
         (CONJUNCTS_THEN2 (LABEL_TAC "te") (K ALL_TAC))))) THEN
    SUBGOAL_THEN `(sg:A->A) (ring_0 k) = ring_0 k` (LABEL_TAC "sg0") THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
      USE_THEN "sa" MP_TAC THEN
      SIMP_TAC[ring_automorphism; RING_ISOMORPHISM];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`y:C->bool`; `c:(B->bool)frag->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yu")
     (CONJUNCTS_THEN2 (LABEL_TAC "c1")
       (CONJUNCTS_THEN2 (LABEL_TAC "k1")
         (CONJUNCTS_THEN2 (LABEL_TAC "c2") (LABEL_TAC "k2"))))) THEN
    USE_THEN "qf" (MP_TAC o SPEC `c:(B->bool)frag->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f1") (LABEL_TAC "m1")) THEN
    USE_THEN "qf" (MP_TAC o SPEC
     `IMAGE (frag_extend (frag_of o (ta:(B->bool)->(B->bool))))
            (c:(B->bool)frag->bool)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f2") (LABEL_TAC "m2")) THEN
    SUBGOAL_THEN
     `!x. x IN u
          ==> (ta:(B->bool)->(B->bool)) ((P0:(C->bool)->B->bool) x) = P0 x`
    (LABEL_TAC "tp0") THENL
     [X_GEN_TAC `x:C->bool` THEN DISCH_TAC THEN
      USE_THEN "disc" (MP_TAC o SPEC `x:C->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
        MATCH_MP RESIDUE_DISC_COORD_BIJECTION) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      USE_THEN "p0" (MP_TAC o SPEC `x:C->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      USE_THEN "tp" (MP_TAC o SPEC `(P0:(C->bool)->B->bool) x`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      USE_THEN "te" (MP_TAC o SPECL
       [`x:C->bool`; `(P0:(C->bool)->B->bool) x`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN u
          ==> curve_place (k,l) (h:A->B)
               ((ta:(B->bool)->(B->bool))
                 ((Qf:((B->bool)frag->bool)->(C->bool)->B->bool) c x)) /\
              (pm:(B->bool)->(C->bool)) (ta (Qf c x)) = x`
    (LABEL_TAC "f3") THENL
     [X_GEN_TAC `x:C->bool` THEN DISCH_TAC THEN
      USE_THEN "f1" (MP_TAC o SPEC `x:C->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      USE_THEN "tp" (MP_TAC o SPEC
       `(Qf:((B->bool)frag->bool)->(C->bool)->B->bool) c x`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      USE_THEN "te" (MP_TAC o SPECL
       [`x:C->bool`;
        `(Qf:((B->bool)frag->bool)->(C->bool)->B->bool) c x`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `frag_sub
       (iterate frag_add u
         (\y. frag_of
               ((ta:(B->bool)->(B->bool))
                 ((Qf:((B->bool)frag->bool)->(C->bool)->B->bool) c y))))
       (iterate frag_add u (\y. frag_of ((P0:(C->bool)->B->bool) y))) IN
      IMAGE (frag_extend (frag_of o ta)) c`
    (LABEL_TAC "m3") THENL
     [REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC
       `frag_sub
         (iterate frag_add u
           (\y. frag_of
                 ((Qf:((B->bool)frag->bool)->(C->bool)->B->bool) c y)))
         (iterate frag_add u (\y. frag_of ((P0:(C->bool)->B->bool) y)))` THEN
      CONJ_TAC THENL [ALL_TAC; USE_THEN "m1" ACCEPT_TAC] THEN
      ASM_SIMP_TAC[FRAG_EXTEND_SUB; FRAG_EXTEND_ITERATE_FRAG_OF] THEN
      AP_TERM_TAC THEN
      MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
      X_GEN_TAC `x:C->bool` THEN DISCH_TAC THEN BETA_TAC THEN
      AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "tp0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "kb" (MP_TAC o BETA_RULE o SPECL
     [`IMAGE (frag_extend (frag_of o (ta:(B->bool)->(B->bool))))
             (c:(B->bool)frag->bool)`;
      `\y:C->bool.
          (ta:(B->bool)->(B->bool))
           ((Qf:((B->bool)frag->bool)->(C->bool)->B->bool) c y)`;
      `(Qf:((B->bool)frag->bool)->(C->bool)->B->bool)
        (IMAGE (frag_extend (frag_of o (ta:(B->bool)->(B->bool)))) c)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:C->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "f1" (MP_TAC o SPEC `y:C->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "te" (MP_TAC o SPECL
     [`y:C->bool`;
      `(Qf:((B->bool)frag->bool)->(C->bool)->B->bool) c y`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]);;

the_interface := mg_cred_one_frame_saved_interface;;
type_invention_error := mg_cred_one_frame_saved_tie;;
