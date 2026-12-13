(* ========================================================================= *)
(* Classes {x^u | u in hp} of the elements of order M of a group, and the    *)
(* bookkeeping that turns "embeddings modulo a decomposition group" into     *)
(* "classes of torsion points modulo automorphisms".                         *)
(*                                                                           *)
(* The set hp of exponents is closed under products and under inverses and   *)
(* negatives modulo M; the example is the set of the residues +-h, h in a    *)
(* subgroup H of the units modulo M, and the classes are then the classes    *)
(* of the points of exact order M of an elliptic curve modulo +-H.           *)
(*                                                                           *)
(*   ZMOD_UNIT_SUBGROUP_PM_CLOSED   the residues +-h, h in H, are closed    *)
(*       under products, inverses and negatives modulo M.                    *)
(*   GROUP_POW_ORBIT_EQ, GROUP_POW_ORBIT_INV   the class of an element of    *)
(*       order M is the class of each of its members, its members have       *)
(*       order M, and it is closed under inverses.                           *)
(*   GROUP_ELEMENT_ORDER_TORSION_INJECTIVE_IMAGE   a homomorphism that is    *)
(*       injective on the M-torsion keeps the order M.                       *)
(*   TORSION_ORBIT_PLACES_ASSEMBLE   the bookkeeping, for abstract data: a   *)
(*       reduction map bijective on the M-torsion, a decomposition group     *)
(*       mapping onto the automorphisms up to sign, embeddings given by the  *)
(*       points of order M and places given by the embeddings.               *)
(* ========================================================================= *)

let mg_ram_classes_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mf_gammah.ml";;
type_invention_error := true;;

let mg_ram_classes_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* The instance of a labelled assumption at the given terms, with its        *)
(* antecedent discharged from the assumptions (a plain ASM_REWRITE_TAC after *)
(* MP_TAC would rewrite the instance itself to T).                           *)

let MGRO_USE_TAC lab tms =
  USE_THEN lab (MP_TAC o SPECL tms) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The set of the residues +-h, h in a subgroup H of the units modulo M.     *)
(* ------------------------------------------------------------------------- *)

let ZMOD_UNIT_SUBGROUP_PM_CLOSED = prove
 (`!M (H:num->bool) hp.
     ~(M = 0) /\ zmod_unit_subgroup M H /\
     (!u. u IN hp <=>
          ?t. t IN H /\
              ((&u:int == &t) (mod &M) \/ (&u:int == -- &t) (mod &M)))
     ==> 1 IN hp /\
         (!u v. u IN hp /\ v IN hp ==> u * v IN hp) /\
         (!u. u IN hp ==> ?v. v IN hp /\ (&u * &v:int == &1) (mod &M)) /\
         (!u. u IN hp ==> ?v. v IN hp /\ (&u + &v:int == &0) (mod &M))`,
  let lemPP = INTEGER_RULE
   `!m x y a b c:int.
        (x == a) (mod m) /\ (y == b) (mod m) /\ (c == a * b) (mod m)
        ==> (x * y == c) (mod m)`
  and lemPN = INTEGER_RULE
   `!m x y a b c:int.
        (x == a) (mod m) /\ (y == --b) (mod m) /\ (c == a * b) (mod m)
        ==> (x * y == --c) (mod m)`
  and lemNP = INTEGER_RULE
   `!m x y a b c:int.
        (x == --a) (mod m) /\ (y == b) (mod m) /\ (c == a * b) (mod m)
        ==> (x * y == --c) (mod m)`
  and lemNN = INTEGER_RULE
   `!m x y a b c:int.
        (x == --a) (mod m) /\ (y == --b) (mod m) /\ (c == a * b) (mod m)
        ==> (x * y == c) (mod m)`
  and lemI1 = INTEGER_RULE
   `!m x a b:int.
        (x == a) (mod m) /\ (a * b == &1) (mod m) ==> (x * b == &1) (mod m)`
  and lemI2 = INTEGER_RULE
   `!m x y a b:int.
        (x == --a) (mod m) /\ (a * b == &1) (mod m) /\ (--b == y) (mod m)
        ==> (y == --b) (mod m) /\ (x * y == &1) (mod m)`
  and lemN1 = INTEGER_RULE
   `!m x y a:int.
        (x == a) (mod m) /\ (--x == y) (mod m)
        ==> (y == --a) (mod m) /\ (x + y == &0) (mod m)`
  and lemN2 = INTEGER_RULE
   `!m x y a:int.
        (x == --a) (mod m) /\ (--x == y) (mod m)
        ==> (y == a) (mod m) /\ (x + y == &0) (mod m)`
  and rnum = prove
   (`!M (e:int). ~(M = 0) ==> ?h:num. (e == &h) (mod &M)`,
    REPEAT STRIP_TAC THEN EXISTS_TAC `num_of_int(e rem &M)` THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_REM_POS; INT_OF_NUM_EQ] THEN
    REWRITE_TAC[INT_CONG_RREM] THEN CONV_TAC INTEGER_RULE) in
  REPEAT GEN_TAC THEN REWRITE_TAC[zmod_unit_subgroup] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "mul") (LABEL_TAC "inv")))
   (fun th -> REWRITE_TAC[th]))) THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `1` THEN ASM_REWRITE_TAC[INT_CONG_REFL];
    REMOVE_THEN "inv" (K ALL_TAC) THEN
    MAP_EVERY X_GEN_TAC [`u:num`; `v:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)) THEN
    REMOVE_THEN "mul" (MP_TAC o SPECL [`a:num`; `b:num`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:num` THEN ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    ASM_MESON_TAC[lemPP; lemPN; lemNP; lemNN];
    REMOVE_THEN "mul" (K ALL_TAC) THEN X_GEN_TAC `u:num` THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    REMOVE_THEN "inv" (MP_TAC o SPEC `a:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) THEN
    DISCH_THEN DISJ_CASES_TAC THENL
     [EXISTS_TAC `b:num` THEN CONJ_TAC THENL
       [EXISTS_TAC `b:num` THEN ASM_REWRITE_TAC[INT_CONG_REFL];
        MATCH_MP_TAC lemI1 THEN EXISTS_TAC `&a:int` THEN ASM_REWRITE_TAC[]];
      MP_TAC(SPECL [`M:num`; `-- &b:int`] rnum) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `v:num`) THEN
      EXISTS_TAC `v:num` THEN
      MP_TAC(SPECL [`&M:int`; `&u:int`; `&v:int`; `&a:int`; `&b:int`]
        lemI2) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `b:num` THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `u:num` THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    MP_TAC(SPECL [`M:num`; `-- &u:int`] rnum) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `v:num`) THEN
    DISCH_THEN DISJ_CASES_TAC THEN EXISTS_TAC `v:num` THENL
     [MP_TAC(SPECL [`&M:int`; `&u:int`; `&v:int`; `&a:int`] lemN1);
      MP_TAC(SPECL [`&M:int`; `&u:int`; `&v:int`; `&a:int`] lemN2)] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Classes {x^u | u in hp} of an element x of order M, for a set hp of       *)
(* exponents closed under products and under inverses (or negatives)         *)
(* modulo M.                                                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_POW_ORBIT_EQ = prove
 (`!(G:A group) M hp P Q.
     (!u v. u IN hp /\ v IN hp ==> u * v IN hp) /\
     (!u. u IN hp ==> ?v. v IN hp /\ (&u * &v:int == &1) (mod &M)) /\
     P IN group_carrier G /\ group_element_order G P = M /\
     Q IN {group_pow G P u | u IN hp}
     ==> Q IN group_carrier G /\ group_element_order G Q = M /\
         {group_pow G Q u | u IN hp} = {group_pow G P u | u IN hp}`,
  let lemD1 = INTEGER_RULE
   `!m u v n:int. (u * v == &1) (mod m) /\ m divides u * n ==> m divides n`
  and lemD2 = INTEGER_RULE
   `!m u n:int. m divides n ==> m divides u * n`
  and lemW = INTEGER_RULE
   `!m u v w:int. (u * v == &1) (mod m) ==> (w == u * v * w) (mod m)` in
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2
   (LABEL_TAC "inv") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `u:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))))) THEN
  MGRO_USE_TAC "inv" [`u:num`] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[GROUP_POW] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE; GROUP_POW; GROUP_POW_POW] THEN
    ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[num_divides; GSYM INT_OF_NUM_MUL] THEN
    EQ_TAC THEN DISCH_TAC THENL
     [MATCH_MP_TAC lemD1 THEN
      MAP_EVERY EXISTS_TAC [`&u:int`; `&v:int`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC lemD2 THEN ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[GROUP_POW_POW] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN EQ_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `w:num`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THENL
     [EXISTS_TAC `u * w:num` THEN ASM_SIMP_TAC[];
      EXISTS_TAC `v * w:num` THEN ASM_SIMP_TAC[GROUP_POW_EQ] THEN
      REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL] THEN
      MATCH_MP_TAC lemW THEN ASM_REWRITE_TAC[]]]);;

let GROUP_POW_ORBIT_INV = prove
 (`!(G:A group) M hp P Q.
     (!u. u IN hp ==> ?v. v IN hp /\ (&u + &v:int == &0) (mod &M)) /\
     P IN group_carrier G /\ group_element_order G P = M /\
     Q IN {group_pow G P u | u IN hp}
     ==> group_inv G Q IN {group_pow G P u | u IN hp}`,
  let lemma = INTEGER_RULE
   `!m u v:int. (u + v == &0) (mod m) ==> (--u == v) (mod m)` in
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "neg") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `u:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
  MGRO_USE_TAC "neg" [`u:num`] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `v:num` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM(CONJUNCT2 GROUP_ZPOW_POW); GSYM GROUP_NPOW] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_EQ] THEN
  MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[]);;

let GROUP_ELEMENT_ORDER_TORSION_INJECTIVE_IMAGE = prove
 (`!(G:A group) (G':B group) (f:A->B) M Q.
     group_homomorphism (G,G') f /\
     (!x y. x IN group_carrier G /\ y IN group_carrier G /\
            group_pow G x M = group_id G /\ group_pow G y M = group_id G /\
            f x = f y
            ==> x = y) /\
     Q IN group_carrier G /\ group_element_order G Q = M
     ==> group_element_order G' (f Q) = M`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inj")
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(f:A->B) Q IN group_carrier G' /\ f (group_id G) = group_id G'`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE] THEN X_GEN_TAC `n:num` THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `Q:A`; `n:num`] GROUP_POW_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REMOVE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_ID; GROUP_POW_ID; GROUP_POW_POW] THEN
    ASM_SIMP_TAC[GROUP_POW_EQ_ID; DIVIDES_LMUL; DIVIDES_REFL];
    SUBGOAL_THEN `group_pow G (Q:A) n = group_id G` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_EQ_ID]; ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The bookkeeping. GM and G0 are groups (the points of the generic curve    *)
(* over the big field and of E0), rd a homomorphism that is bijective on     *)
(* the M-torsion (the reduction), Dg a set acting on GM by act (the          *)
(* decomposition group) with rho g in aut (the automorphisms of E0, acting   *)
(* on G0 by cv) compatible with rd, every element of aut being +-(some       *)
(* rho g); Pn x in ES is the embedding given by a point x of order M, equal  *)
(* for x and x' exactly when x' = x^u, u in hp; plw psi in sp is the place   *)
(* of the embedding psi, equal for psi and psi' exactly when psi' =          *)
(* gact g psi, and ev (plw psi) the number of embeddings with that place.    *)
(* Then the classes {y^u | u in hp} of the elements y of order M of G0 map   *)
(* onto sp, two classes having the same place exactly when an element of     *)
(* aut carries one into the other, and ev counts the classes over a place.   *)
(* ------------------------------------------------------------------------- *)

let TORSION_ORBIT_PLACES_ASSEMBLE = prove
 (`!(GM:B group) (G0:A group) (rd:B->A) M hp
    (Dg:C->bool) (act:C->B->B) (aut:D->bool) (cv:D->A->A) (rho:C->D)
    (ES:E->bool) (Pn:B->E) (gact:C->E->E) (plw:E->N) (sp:N->bool)
    (ev:N->int).
     1 IN hp /\
     (!u v. u IN hp /\ v IN hp ==> u * v IN hp) /\
     (!u. u IN hp ==> ?v. v IN hp /\ (&u * &v:int == &1) (mod &M)) /\
     (!u. u IN hp ==> ?v. v IN hp /\ (&u + &v:int == &0) (mod &M)) /\
     group_homomorphism (GM,G0) rd /\
     (!x y. x IN group_carrier GM /\ y IN group_carrier GM /\
            group_pow GM x M = group_id GM /\
            group_pow GM y M = group_id GM /\ rd x = rd y
            ==> x = y) /\
     (!y. y IN group_carrier G0 /\ group_pow G0 y M = group_id G0
          ==> ?x. x IN group_carrier GM /\
                  group_pow GM x M = group_id GM /\ rd x = y) /\
     FINITE {y | y IN group_carrier G0 /\ group_pow G0 y M = group_id G0} /\
     (!g' x. g' IN Dg /\
             x IN group_carrier GM /\ group_element_order GM x = M
             ==> act g' x IN group_carrier GM /\
                 group_element_order GM (act g' x) = M /\
                 rd (act g' x) = cv (rho g') (rd x)) /\
     (!g'. g' IN Dg ==> rho g' IN aut) /\
     (!c. c IN aut ==> group_homomorphism (G0,G0) (cv c)) /\
     (!c. c IN aut
          ==> ?g'. g' IN Dg /\
                   ((!x. x IN group_carrier GM /\
                         group_element_order GM x = M
                         ==> cv c (rd x) = rd (act g' x)) \/
                    (!x. x IN group_carrier GM /\
                         group_element_order GM x = M
                         ==> cv c (rd x) =
                             group_inv G0 (rd (act g' x))))) /\
     (!x. x IN group_carrier GM /\ group_element_order GM x = M
          ==> Pn x IN ES) /\
     (!g' x. g' IN Dg /\
             x IN group_carrier GM /\ group_element_order GM x = M
             ==> Pn (act g' x) = gact g' (Pn x)) /\
     (!u x. u IN hp /\ x IN group_carrier GM /\ group_element_order GM x = M
            ==> Pn (group_pow GM x u) = Pn x) /\
     (!x x'. x IN group_carrier GM /\ group_element_order GM x = M /\
             x' IN group_carrier GM /\ group_element_order GM x' = M /\
             Pn x' = Pn x
             ==> ?u. u IN hp /\ x' = group_pow GM x u) /\
     (!psi. psi IN ES
            ==> ?x. x IN group_carrier GM /\
                    group_element_order GM x = M /\ Pn x = psi) /\
     (!psi. psi IN ES ==> plw psi IN sp) /\
     (!w. w IN sp ==> ?psi. psi IN ES /\ plw psi = w) /\
     (!psi psi'. psi IN ES /\ psi' IN ES
                 ==> (plw psi = plw psi' <=>
                      ?g'. g' IN Dg /\ psi' = gact g' psi)) /\
     (!psi. psi IN ES
            ==> ev (plw psi) =
                &(CARD {psi' | psi' IN ES /\ plw psi' = plw psi}))
     ==> ?plc.
          (!s. (?y. y IN group_carrier G0 /\ group_element_order G0 y = M /\
                    s = {group_pow G0 y u | u IN hp})
               ==> plc s IN sp) /\
          (!w. w IN sp
               ==> ?s. (?y. y IN group_carrier G0 /\
                            group_element_order G0 y = M /\
                            s = {group_pow G0 y u | u IN hp}) /\
                       plc s = w) /\
          (!s s'. (?y. y IN group_carrier G0 /\
                       group_element_order G0 y = M /\
                       s = {group_pow G0 y u | u IN hp}) /\
                  (?y. y IN group_carrier G0 /\
                       group_element_order G0 y = M /\
                       s' = {group_pow G0 y u | u IN hp})
                  ==> (plc s = plc s' <=>
                       ?c. c IN aut /\ !y. y IN s ==> cv c y IN s')) /\
          (!s. (?y. y IN group_carrier G0 /\ group_element_order G0 y = M /\
                    s = {group_pow G0 y u | u IN hp})
               ==> ev (plc s) =
                   &(CARD {s' | (?y. y IN group_carrier G0 /\
                                     group_element_order G0 y = M /\
                                     s' = {group_pow G0 y u | u IN hp}) /\
                                plc s' = plc s}))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "h1 hmul hinv hneg hom inj surj fin act rho cvh pm emb eqv pw \
             inj2 sur2 c1 c2 c3 c4" THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier GM ==> (rd:B->A) x IN group_carrier G0) /\
    rd (group_id GM) = group_id G0`
  (CONJUNCTS_THEN2 (LABEL_TAC "rdin") (LABEL_TAC "rdid")) THENL
   [USE_THEN "hom" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* The image of a point of order M has order M. *)
  SUBGOAL_THEN
   `!x. x IN group_carrier GM /\ group_element_order GM x = M
        ==> (rd:B->A) x IN group_carrier G0 /\
            group_element_order G0 (rd x) = M`
  (LABEL_TAC "img") THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC GROUP_ELEMENT_ORDER_TORSION_INJECTIVE_IMAGE THEN
    EXISTS_TAC `GM:B group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* A point of order M of G0 lifts to a point of order M. *)
  SUBGOAL_THEN
   `!y. y IN group_carrier G0 /\ group_element_order G0 y = M
        ==> ?x. x IN group_carrier GM /\ group_element_order GM x = M /\
                (rd:B->A) x = y`
  (LABEL_TAC "lift") THENL
   [X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    USE_THEN "surj" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_EQ_ID; DIVIDES_REFL]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))) THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE] THEN X_GEN_TAC `n:num` THEN
    EQ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`G0:A group`; `(rd:B->A) x`; `n:num`]
        GROUP_POW_EQ_ID) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "hom" (fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]);
      ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
      TRANS_TAC DIVIDES_TRANS `M:num` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GSYM GROUP_POW_EQ_ID]];
    ALL_TAC] THEN
  (* Points of order M whose images differ by an exponent differ by it. *)
  SUBGOAL_THEN
   `!x x' u. x IN group_carrier GM /\ group_element_order GM x = M /\
             x' IN group_carrier GM /\ group_element_order GM x' = M /\
             (rd:B->A) x' = group_pow G0 (rd x) u
             ==> x' = group_pow GM x u`
  (LABEL_TAC "key") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_POW_POW] THEN
    ASM_SIMP_TAC[GROUP_POW_EQ_ID; DIVIDES_LMUL; DIVIDES_REFL] THEN
    USE_THEN "hom" (fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th]);
    ALL_TAC] THEN
  (* The classes of G0: each is the class of each of its members. *)
  SUBGOAL_THEN
   `!y z. y IN group_carrier G0 /\ group_element_order G0 y = M /\
          z IN {group_pow G0 y u | u IN hp}
          ==> z IN group_carrier G0 /\ group_element_order G0 z = M /\
              {group_pow G0 z u | u IN hp} = {group_pow G0 y u | u IN hp} /\
              group_inv G0 z IN {group_pow G0 (y:A) u | u IN hp}`
  (LABEL_TAC "orb") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G0:A group`; `M:num`; `hp:num->bool`; `y:A`; `z:A`]
      GROUP_POW_ORBIT_EQ) THEN
    MP_TAC(ISPECL [`G0:A group`; `M:num`; `hp:num->bool`; `y:A`; `z:A`]
      GROUP_POW_ORBIT_INV) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* A point of order M over each class. *)
  SUBGOAL_THEN
   `?sel. !s. (?y. y IN group_carrier G0 /\ group_element_order G0 y = M /\
                   s = {group_pow G0 y u | u IN hp})
              ==> sel s IN group_carrier GM /\
                  group_element_order GM (sel s) = M /\
                  (rd:B->A) (sel s) IN s`
  (X_CHOOSE_THEN `sel:(A->bool)->B` (LABEL_TAC "qq")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `s:A->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    MGRO_USE_TAC "lift" [`y:A`] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:B` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `1` THEN ASM_SIMP_TAC[GROUP_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. (?y. y IN group_carrier G0 /\ group_element_order G0 y = M /\
             s = {group_pow G0 y u | u IN hp})
        ==> s = {group_pow G0 ((rd:B->A) ((sel:(A->bool)->B) s)) u |
                 u IN hp}`
  (LABEL_TAC "cls") THENL
   [X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    MGRO_USE_TAC "qq" [`s:A->bool`] THEN
    ABBREV_TAC `q = (sel:(A->bool)->B) s` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
    MGRO_USE_TAC "orb" [`y:A`; `(rd:B->A) q`] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* The embedding of the chosen point over the class of rd x is that of x. *)
  SUBGOAL_THEN
   `!x. x IN group_carrier GM /\ group_element_order GM x = M
        ==> (Pn:B->E) (sel {group_pow G0 ((rd:B->A) x) u | u IN hp}) = Pn x`
  (LABEL_TAC "kc") THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    MGRO_USE_TAC "img" [`x:B`] THEN
    STRIP_TAC THEN
    USE_THEN "qq" (MP_TAC o SPEC
     `{group_pow G0 ((rd:B->A) x) u | u IN hp}`) THEN
    ANTS_TAC THENL
     [EXISTS_TAC `(rd:B->A) x` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `q = (sel:(A->bool)->B) {group_pow G0 ((rd:B->A) x) u | u IN hp}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `u:num` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `q = group_pow GM (x:B) u` SUBST1_TAC THENL
     [USE_THEN "key" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "pw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `\s. (plw:E->N) ((Pn:B->E) ((sel:(A->bool)->B) s))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    MGRO_USE_TAC "qq" [`s:A->bool`] THEN
    STRIP_TAC THEN USE_THEN "c1" MATCH_MP_TAC THEN
    USE_THEN "emb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `w:N` THEN DISCH_TAC THEN
    MGRO_USE_TAC "c2" [`w:N`] THEN
    DISCH_THEN(X_CHOOSE_THEN `psi:E` (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST_ALL_TAC o SYM))) THEN
    MGRO_USE_TAC "sur2" [`psi:E`] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))) THEN
    EXISTS_TAC `{group_pow G0 ((rd:B->A) x) u | u IN hp}` THEN
    CONJ_TAC THENL
     [EXISTS_TAC `(rd:B->A) x` THEN REWRITE_TAC[] THEN
      USE_THEN "img" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      AP_TERM_TAC THEN USE_THEN "kc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    (* Two classes with the same place. *)
    MAP_EVERY X_GEN_TAC [`s:A->bool`; `s':A->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "os") (LABEL_TAC "os'")) THEN
    MGRO_USE_TAC "cls" [`s':A->bool`] THEN
    MGRO_USE_TAC "cls" [`s:A->bool`] THEN
    MGRO_USE_TAC "qq" [`s':A->bool`] THEN
    MGRO_USE_TAC "qq" [`s:A->bool`] THEN
    ABBREV_TAC `x = (sel:(A->bool)->B) s` THEN
    ABBREV_TAC `x' = (sel:(A->bool)->B) s'` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    MGRO_USE_TAC "img" [`x':B`] THEN MGRO_USE_TAC "img" [`x:B`] THEN
    STRIP_TAC THEN STRIP_TAC THEN
    USE_THEN "c3" (MP_TAC o SPECL [`(Pn:B->E) x`; `(Pn:B->E) x'`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN USE_THEN "emb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `g1:C` STRIP_ASSUME_TAC) THEN
      MGRO_USE_TAC "act" [`g1:C`; `x:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(rho:C->D) g1 IN aut` ASSUME_TAC THENL
       [USE_THEN "rho" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MGRO_USE_TAC "cvh" [`(rho:C->D) g1`] THEN DISCH_THEN(LABEL_TAC "ch") THEN
      MGRO_USE_TAC "img" [`(act:C->B->B) g1 x`] THEN STRIP_TAC THEN
      USE_THEN "inj2" (MP_TAC o SPECL [`(act:C->B->B) g1 x`; `x':B`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
        USE_THEN "eqv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:num` (CONJUNCTS_THEN2 ASSUME_TAC
        (MP_TAC o AP_TERM `rd:B->A`))) THEN
      USE_THEN "hom" (fun th ->
        REWRITE_TAC[MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_POW th)
         (ASSUME `(act:C->B->B) g1 x IN group_carrier GM`)]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      USE_THEN "orb" (MP_TAC o SPECL
       [`(cv:D->A->A) ((rho:C->D) g1) ((rd:B->A) x)`; `(rd:B->A) x'`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `u:num` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(fun th ->
        REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 th))]) THEN
      EXISTS_TAC `(rho:C->D) g1` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `v:num` THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "ch" (fun th ->
        MATCH_MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_POW th)) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `c:D` (CONJUNCTS_THEN2 ASSUME_TAC
        (MP_TAC o SPEC `(rd:B->A) x`))) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `1` THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC GROUP_POW_1 THEN ASM_REWRITE_TAC[];
        DISCH_THEN(LABEL_TAC "a1")] THEN
      MGRO_USE_TAC "pm" [`c:D`] THEN
      DISCH_THEN(X_CHOOSE_THEN `g1:C` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      MGRO_USE_TAC "act" [`g1:C`; `x:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
      SUBGOAL_THEN `(rd:B->A) ((act:C->B->B) g1 x) IN group_carrier G0`
      ASSUME_TAC THENL
       [USE_THEN "rdin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(DISJ_CASES_THEN (MP_TAC o SPEC `x:B`)) THEN
      ASM_REWRITE_TAC[] THENL
       [DISCH_THEN(fun th -> USE_THEN "a1" (MP_TAC o REWRITE_RULE[th]));
        DISCH_THEN(fun th ->
          MGRO_USE_TAC "orb"
           [`(rd:B->A) x'`; `(cv:D->A->A) c ((rd:B->A) x)`] THEN
          DISCH_THEN(MP_TAC o REWRITE_RULE[th] o
                     CONJUNCT2 o CONJUNCT2 o CONJUNCT2)) THEN
        REWRITE_TAC[MATCH_MP GROUP_INV_INV (ASSUME
         `(rd:B->A) ((act:C->B->B) g1 x) IN group_carrier G0`)]] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `g1:C` THEN ASM_REWRITE_TAC[] THEN
      MGRO_USE_TAC "eqv" [`g1:C`; `x:B`] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      (SUBGOAL_THEN `(act:C->B->B) g1 x = group_pow GM x' w` SUBST1_TAC THENL
        [USE_THEN "key" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
         CONV_TAC SYM_CONV THEN USE_THEN "pw" MATCH_MP_TAC THEN
         ASM_REWRITE_TAC[]])];
    (* The count: the classes over a place are the embeddings over it. *)
    X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    MGRO_USE_TAC "qq" [`s:A->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "c4" (MP_TAC o SPEC `(Pn:B->E) ((sel:(A->bool)->B) s)`) THEN
    ANTS_TAC THENL
     [USE_THEN "emb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN
     `{psi' | psi' IN ES /\
              (plw:E->N) psi' = plw ((Pn:B->E) ((sel:(A->bool)->B) s))} =
      IMAGE (\s'. Pn (sel s'))
            {s' | (?y. y IN group_carrier G0 /\
                       group_element_order G0 y = M /\
                       s' = {group_pow G0 (y:A) u | u IN hp}) /\
                  plw (Pn (sel s')) = plw (Pn (sel s))}`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `psi:E` THEN STRIP_TAC THEN
        MGRO_USE_TAC "sur2" [`psi:E`] THEN
        DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `{group_pow G0 ((rd:B->A) x) u | u IN hp}` THEN
        MGRO_USE_TAC "kc" [`x:B`] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_REWRITE_TAC[] THEN
        EXISTS_TAC `(rd:B->A) x` THEN REWRITE_TAC[] THEN
        USE_THEN "img" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `s':A->bool` THEN
        DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "o1") ASSUME_TAC) THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "emb" MATCH_MP_TAC THEN
        MGRO_USE_TAC "qq" [`s':A->bool`] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`s1:A->bool`; `s2:A->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 (LABEL_TAC "o1") (K ALL_TAC))
       (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "o2") (K ALL_TAC))
         ASSUME_TAC)) THEN
      MGRO_USE_TAC "cls" [`s2:A->bool`] THEN
      MGRO_USE_TAC "cls" [`s1:A->bool`] THEN
      MGRO_USE_TAC "qq" [`s2:A->bool`] THEN
      MGRO_USE_TAC "qq" [`s1:A->bool`] THEN
      ABBREV_TAC `x1 = (sel:(A->bool)->B) s1` THEN
      ABBREV_TAC `x2 = (sel:(A->bool)->B) s2` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
      MGRO_USE_TAC "inj2" [`x1:B`; `x2:B`] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:num` (CONJUNCTS_THEN2 ASSUME_TAC
        (MP_TAC o AP_TERM `rd:B->A`))) THEN
      USE_THEN "hom" (fun th ->
        REWRITE_TAC[MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_POW th)
         (ASSUME `(x1:B) IN group_carrier GM`)]) THEN
      DISCH_TAC THEN
      MGRO_USE_TAC "img" [`x1:B`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      USE_THEN "orb" (MP_TAC o SPECL
       [`(rd:B->A) x1`; `group_pow G0 ((rd:B->A) x1) u`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `u:num` THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `IMAGE (\y. {group_pow G0 (y:A) u | u IN hp})
              {y | y IN group_carrier G0 /\
                   group_pow G0 y M = group_id G0}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE THEN USE_THEN "fin" ACCEPT_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `s':A->bool` THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_POW_EQ_ID; DIVIDES_REFL]]]);;

the_interface := mg_ram_classes_saved_interface;;
type_invention_error := mg_ram_classes_saved_tie;;
