(* ========================================================================= *)
(* Lifting torsion line bundles on a two-chart model, part 2: the limit      *)
(* arguments and the lifting theorem.                                        *)
(*                                                                           *)
(* Setting and notions: FLT/mg_lift_bundle1.ml (lift_datum,                  *)
(* lift_bundle, lift_triv). For a bundle (n1,n1',n2,n2') with a              *)
(* trivialization modulo p = h pu and n a unit of r:                         *)
(*  - LIFT_FORMAL_ROOT: sequences al(k) in a1, be(k) in a2 with al(k)^n g1   *)
(*    = be(k)^n j^(m n) g2 modulo p^(k+1) on the overlap (the n-th root of   *)
(*    the transition unit, by linearization: no completed ring is formed);   *)
(*  - LIFT_SECTION: a section s of the bundle twisted by m n infinity that   *)
(*    is al(k)^n g1 on the first chart and be(k)^n j^(m n) g2 on the second  *)
(*    modulo every power of p (limit in a finite module over r);             *)
(*  - LIFT_ROOT_IDEAL: the ideal of a2 cut out by the be(k) modulo p^(k+1)   *)
(*    is the n-th root of the ideal of s on the second chart;                *)
(*  - LIFT_BUNDLE_CORE: the bundle is, up to the factor s, the inverse of    *)
(*    the n-th power of a bundle that is trivial modulo p.                   *)
(* ========================================================================= *)

let mg_lift_bundle2_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_lift_bundle1.ml";;

let mg_lift_bundle2_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The span of n1 over the overlap: n12 = {z | j^e z in n1 for some e}.      *)
(* ------------------------------------------------------------------------- *)

let LIFT_OVERLAP_MODULE = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 n1 n1' n2 n2'.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        lift_bundle (r,f) h (j,w) (a1,a2) (n1,n1',n2,n2')
        ==> ring_submodule f a12
             {z | z IN ring_carrier f /\
                  ?e. ring_mul f (ring_pow f j e) z IN n1} /\
            (!z. z IN n1
                 ==> z IN {z | z IN ring_carrier f /\
                               ?e. ring_mul f (ring_pow f j e) z IN n1}) /\
            (!z. z IN n2
                 ==> z IN {z | z IN ring_carrier f /\
                               ?e. ring_mul f (ring_pow f j e) z IN n1}) /\
            (!y z. y IN n1' /\
                   z IN {z | z IN ring_carrier f /\
                             ?e. ring_mul f (ring_pow f j e) z IN n1}
                   ==> ring_mul f y z IN a12)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LFT_SETUP_TAC THEN LFT_BUNDLE_TAC THEN
  REWRITE_TAC[ring_submodule; IN_ELIM_THM; SUBSET] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    LFT_MEM_TAC;
    EXISTS_TAC `0` THEN REWRITE_TAC[ring_pow] THEN LFT_MEM_AS `ring_0 f:B`;
    MAP_EVERY X_GEN_TAC [`z1:B`; `z2:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k1:num`))
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k2:num`))) THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
    EXISTS_TAC `k1 + k2:num` THEN
    LFT_POW_ADD_TAC `j:B` `k1:num` `k2:num` THEN
    LFT_MEM_AS
     `ring_add f
       (ring_mul f (ring_pow f j k2) (ring_mul f (ring_pow f j k1) z1))
       (ring_mul f (ring_pow f j k1) (ring_mul f (ring_pow f j k2) z2)):B`;
    MAP_EVERY X_GEN_TAC [`c:B`; `z1:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k1:num`))) THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `?k2. ring_mul f (ring_pow f j k2) c IN (a1:B->bool)`
    (X_CHOOSE_TAC `k2:num`) THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `k2 + k1:num` THEN
    LFT_POW_ADD_TAC `j:B` `k2:num` `k1:num` THEN
    LFT_MEM_AS
     `ring_mul f (ring_mul f (ring_pow f j k2) c)
                 (ring_mul f (ring_pow f j k1) z1):B`;
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
    EXISTS_TAC `0` THEN REWRITE_TAC[ring_pow] THEN
    LFT_MEM_AS `z:B`;
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`y:B`; `z:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k1:num`))) THEN
    LFT_JW_TAC `k1:num` THEN
    LFT_MEM_AS
     `ring_mul f (ring_pow f w k1)
       (ring_mul f (ring_mul f (ring_pow f j k1) z) y):B`]);;

(* Instances of j^k w^k = 1 and x^(a+b) = x^a x^b as theorems (their         *)
(* hypotheses are assumptions after LFT_SETUP_TAC), and LFT_RING_WITH with   *)
(* labelled assumptions.                                                     *)
let LFT_JW_THM (k:term) : thm =
  SPEC k (ASSUME
   `!k. ring_mul f (ring_pow f (j:B) k) (ring_pow f w k) = ring_1 f`);;

let LFT_POW_ADD_THM (x:term) (a:term) (b:term) : thm =
  UNDISCH(ISPECL [`f:B ring`; x; a; b] RING_POW_ADD);;

let LFT_RING_LABELS (ls:string list) (ths:thm list) : tactic =
  fun (asl,w as gl) -> LFT_RING_WITH (map (fun l -> assoc l asl) ls @ ths) gl;;

(* The image of the inverse of a unit.                                       *)
let RING_HOMOMORPHISM_UNIT_INV = prove
 (`!r f (h:A->B) u.
        ring_homomorphism (r,f) h /\ ring_unit r u
        ==> ring_inv r u IN ring_carrier r /\
            h (ring_inv r u) IN ring_carrier f /\
            ring_mul f (h (ring_inv r u)) (h u) = ring_1 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier r /\ ring_inv r u IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(MP_TAC o AP_TERM `h:A->B` o MATCH_MP RING_MUL_LINV) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* L3, the step: from a root modulo p^(k+1) to a root modulo p^(k+2).        *)
(* ------------------------------------------------------------------------- *)

let LIFT_FORMAL_ROOT_STEP = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 n1 n1' n2 n2' g1 g1' g2 g2' n m a b k.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        lift_bundle (r,f) h (j,w) (a1,a2) (n1,n1',n2,n2') /\
        lift_triv f (h pu) j (a1,a2) (n1,n1',n2,n2') (g1,g1',g2,g2') /\
        ~(n = 0) /\ ring_unit r (ring_of_num r n) /\
        (!x. x IN a12
             ==> ?c d. c IN a1 /\ d IN a2 /\
                       x = ring_add f c (ring_mul f (ring_pow f j m) d)) /\
        a IN a1 /\ b IN a2 /\
        (?c. c IN a1 /\ a = ring_add f (ring_1 f) (ring_mul f (h pu) c)) /\
        (?c. c IN a2 /\
             b = ring_add f (ring_pow f w m) (ring_mul f (h pu) c)) /\
        (?z e. z IN ring_carrier f /\ ring_mul f (ring_pow f j e) z IN n1 /\
               ring_sub f (ring_mul f (ring_pow f a n) g1)
                          (ring_mul f (ring_mul f (ring_pow f b n)
                                                  (ring_pow f j (m * n))) g2) =
               ring_mul f (ring_pow f (h pu) (SUC k)) z)
        ==> ?x y. x IN a1 /\ y IN a2 /\
                  ?z e. z IN ring_carrier f /\
                        ring_mul f (ring_pow f j e) z IN n1 /\
                        ring_sub f
                         (ring_mul f
                           (ring_pow f
                             (ring_add f a
                               (ring_mul f (ring_pow f (h pu) (SUC k)) x)) n)
                           g1)
                         (ring_mul f
                           (ring_mul f
                             (ring_pow f
                               (ring_add f b
                                 (ring_mul f (ring_pow f (h pu) (SUC k)) y)) n)
                             (ring_pow f j (m * n))) g2) =
                        ring_mul f (ring_pow f (h pu) (SUC(SUC k))) z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     (map (fun i -> el i l) [0; 1; 3; 4; 5; 6; 7]) THEN
    X_CHOOSE_THEN `ca0:B` STRIP_ASSUME_TAC (el 8 l) THEN
    X_CHOOSE_THEN `cb0:B` STRIP_ASSUME_TAC (el 9 l) THEN
    X_CHOOSE_THEN `z:B` (X_CHOOSE_THEN `e:num`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h1")))) (el 10 l) THEN
    (let tl = CONJUNCTS(GEN_REWRITE_RULE I [lift_triv] (el 2 l)) in
     MAP_EVERY ASSUME_TAC (map (fun i -> el i tl) [0; 1; 2; 3]) THEN
     X_CHOOSE_THEN `ct1:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t1"))
       (el 4 tl) THEN
     X_CHOOSE_THEN `ct2:B` STRIP_ASSUME_TAC (el 5 tl) THEN
     X_CHOOSE_THEN `zt:B` (X_CHOOSE_THEN `kt:num`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t3")))) (el 6 tl))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `n1:B->bool`; `n1':B->bool`; `n2:B->bool`;
    `n2':B->bool`] LIFT_OVERLAP_MODULE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `n12 = {z:B | z IN ring_carrier f /\
                 ?e. ring_mul f (ring_pow f j e) z IN n1}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!z:B. z IN n12 <=>
          z IN ring_carrier f /\ ?e. ring_mul f (ring_pow f j e) z IN n1`
  (LABEL_TAC "n12") THENL
   [EXPAND_TAC "n12" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN n12 /\ (zt:B) IN n12` STRIP_ASSUME_TAC THENL
   [USE_THEN "n12" (fun th -> REWRITE_TAC[th]) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISJ_CASES_THEN2
   (fun th -> FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
              REWRITE_TAC[th])
   (X_CHOOSE_THEN `n':num` SUBST_ALL_TAC) (SPEC `n:num` num_CASES) THEN
  LFT_SETUP_TAC THEN LFT_BUNDLE_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `ring_of_num (r:A ring) (SUC n')`]
   RING_HOMOMORPHISM_UNIT_INV) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ni"))) THEN
  SUBGOAL_THEN
   `(h:A->B) (ring_inv r (ring_of_num r (SUC n'))) IN a12`
  ASSUME_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
  ABBREV_TAC `ni = (h:A->B) (ring_inv r (ring_of_num r (SUC n')))` THEN
  SUBGOAL_THEN
   `?x0 y0. x0 IN a1 /\ y0 IN a2 /\
            ring_mul f ni (ring_mul f g1' z):B =
            ring_add f x0 (ring_mul f (ring_pow f j m) y0)`
  (X_CHOOSE_THEN `x0:B` (X_CHOOSE_THEN `y0:B`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sp"))))) THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
  ABBREV_TAC `pk = ring_pow f ((h:A->B) pu) (SUC k)` THEN
  SUBGOAL_THEN `(pk:B) IN a1 /\ pk IN a2 /\ pk IN a12` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "pk" THEN REPEAT CONJ_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:B ring`; `a1:B->bool`; `a:B`; `ring_mul f pk (ring_neg f x0):B`;
    `n':num`] RING_BINOMIAL_LINEAR_SUBRING) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE LFT_MEM_TAC);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ca:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bina"))) THEN
  MP_TAC(ISPECL
   [`f:B ring`; `a2:B->bool`; `b:B`; `ring_mul f pk y0:B`;
    `n':num`] RING_BINOMIAL_LINEAR_SUBRING) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE LFT_MEM_TAC);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cb:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "binb"))) THEN
  MP_TAC(ISPECL
   [`f:B ring`; `a1:B->bool`; `(h:A->B) pu`; `a:B`; `ring_1 f:B`; `ca0:B`;
    `n':num`] RING_POW_CONG_SUBRING) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE LFT_MEM_TAC);
    ALL_TAC] THEN
  REWRITE_TAC[RING_POW_ONE] THEN
  DISCH_THEN(X_CHOOSE_THEN `da:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pca"))) THEN
  MP_TAC(ISPECL
   [`f:B ring`; `a2:B->bool`; `(h:A->B) pu`; `b:B`; `ring_pow f w m:B`;
    `cb0:B`; `n':num`] RING_POW_CONG_SUBRING) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE LFT_MEM_TAC);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `db:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pcb"))) THEN
  SUBGOAL_THEN
   `ring_mul f (ring_pow f j (m * SUC n'))
               (ring_pow f (ring_pow f w m) n'):B = ring_pow f j m`
  (LABEL_TAC "jwm") THENL
   [REWRITE_TAC[ARITH_RULE `m * SUC n' = m + m * n'`] THEN
    SUBGOAL_THEN `ring_pow f (ring_pow f w m) n':B = ring_pow f w (m * n')`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_POW_POW THEN LFT_MEM_TAC; ALL_TAC] THEN
    LFT_RING_WITH
     [LFT_POW_ADD_THM `j:B` `m:num` `m * n':num`; LFT_JW_THM `m * n':num`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow f ((h:A->B) pu) (SUC(SUC k)) = ring_mul f (h pu) pk /\
    pk = ring_mul f (h pu) (ring_pow f (h pu) k)`
  (CONJUNCTS_THEN2 (LABEL_TAC "pp1") (LABEL_TAC "pp2")) THENL
   [EXPAND_TAC "pk" THEN REWRITE_TAC[ring_pow]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f
     (ring_pow f (ring_add f a (ring_mul f pk (ring_neg f x0))) (SUC n'))
     g1:B =
    ring_add f (ring_mul f (ring_pow f a (SUC n')) g1)
     (ring_mul f pk
       (ring_add f
         (ring_mul f (ring_of_num f (SUC n'))
                     (ring_mul f (ring_neg f x0) g1))
         (ring_add f
           (ring_mul f ((h:A->B) pu)
             (ring_mul f (ring_of_num f (SUC n'))
               (ring_mul f da (ring_mul f (ring_neg f x0) g1))))
           (ring_mul f pk
             (ring_mul f (ring_mul f (ring_neg f x0) (ring_neg f x0))
                         (ring_mul f ca g1))))))`
  (LABEL_TAC "ea") THENL [LFT_RING_LABELS ["bina"; "pca"] []; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f
     (ring_mul f (ring_pow f (ring_add f b (ring_mul f pk y0)) (SUC n'))
                 (ring_pow f j (m * SUC n'))) g2:B =
    ring_add f
     (ring_mul f (ring_mul f (ring_pow f b (SUC n'))
                             (ring_pow f j (m * SUC n'))) g2)
     (ring_mul f pk
       (ring_add f
         (ring_mul f (ring_of_num f (SUC n'))
                     (ring_mul f y0 (ring_mul f (ring_pow f j m) g2)))
         (ring_add f
           (ring_mul f ((h:A->B) pu)
             (ring_mul f (ring_of_num f (SUC n'))
               (ring_mul f db
                 (ring_mul f y0
                   (ring_mul f (ring_pow f j (m * SUC n')) g2)))))
           (ring_mul f pk
             (ring_mul f (ring_mul f y0 y0)
               (ring_mul f cb
                 (ring_mul f (ring_pow f j (m * SUC n')) g2)))))))`
  (LABEL_TAC "eb") THENL
   [LFT_RING_LABELS ["binb"; "pcb"; "jwm"] []; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add f z
     (ring_sub f
       (ring_mul f (ring_of_num f (SUC n')) (ring_mul f (ring_neg f x0) g1))
       (ring_mul f (ring_of_num f (SUC n'))
                   (ring_mul f y0 (ring_mul f (ring_pow f j m) g2)))):B =
    ring_mul f ((h:A->B) pu)
     (ring_sub f
       (ring_mul f
         (ring_mul f (ring_of_num f (SUC n'))
                     (ring_mul f (ring_pow f j m) y0)) zt)
       (ring_mul f ct1 z))`
  (LABEL_TAC "ed") THENL
   [LFT_RING_LABELS ["t1"; "t3"; "sp"; "ni"] []; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add f
     (ring_sub f
       (ring_mul f
         (ring_mul f (ring_of_num f (SUC n'))
                     (ring_mul f (ring_pow f j m) y0)) zt)
       (ring_mul f ct1 z))
     (ring_add f
       (ring_sub f
         (ring_mul f
           (ring_mul f (ring_of_num f (SUC n'))
                       (ring_mul f da (ring_neg f x0))) g1)
         (ring_mul f
           (ring_mul f (ring_of_num f (SUC n'))
             (ring_mul f db (ring_mul f y0 (ring_pow f j (m * SUC n')))))
           g2))
       (ring_mul f (ring_pow f ((h:A->B) pu) k)
         (ring_sub f
           (ring_mul f
             (ring_mul f (ring_mul f (ring_neg f x0) (ring_neg f x0)) ca) g1)
           (ring_mul f
             (ring_mul f (ring_mul f y0 y0)
                         (ring_mul f cb (ring_pow f j (m * SUC n')))) g2))))
    IN (n12:B->bool)`
  ASSUME_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `wq:B =
    ring_add f
     (ring_sub f
       (ring_mul f
         (ring_mul f (ring_of_num f (SUC n'))
                     (ring_mul f (ring_pow f j m) y0)) zt)
       (ring_mul f ct1 z))
     (ring_add f
       (ring_sub f
         (ring_mul f
           (ring_mul f (ring_of_num f (SUC n'))
                       (ring_mul f da (ring_neg f x0))) g1)
         (ring_mul f
           (ring_mul f (ring_of_num f (SUC n'))
             (ring_mul f db (ring_mul f y0 (ring_pow f j (m * SUC n')))))
           g2))
       (ring_mul f (ring_pow f ((h:A->B) pu) k)
         (ring_sub f
           (ring_mul f
             (ring_mul f (ring_mul f (ring_neg f x0) (ring_neg f x0)) ca) g1)
           (ring_mul f
             (ring_mul f (ring_mul f y0 y0)
                         (ring_mul f cb (ring_pow f j (m * SUC n')))) g2))))`
  THEN
  SUBGOAL_THEN
   `ring_add f z
     (ring_sub f
      (ring_add f
       (ring_mul f (ring_of_num f (SUC n'))
                   (ring_mul f (ring_neg f x0) g1))
       (ring_add f
         (ring_mul f ((h:A->B) pu)
           (ring_mul f (ring_of_num f (SUC n'))
             (ring_mul f da (ring_mul f (ring_neg f x0) g1))))
         (ring_mul f pk
           (ring_mul f (ring_mul f (ring_neg f x0) (ring_neg f x0))
                       (ring_mul f ca g1)))))
      (ring_add f
       (ring_mul f (ring_of_num f (SUC n'))
                   (ring_mul f y0 (ring_mul f (ring_pow f j m) g2)))
       (ring_add f
         (ring_mul f ((h:A->B) pu)
           (ring_mul f (ring_of_num f (SUC n'))
             (ring_mul f db
               (ring_mul f y0
                 (ring_mul f (ring_pow f j (m * SUC n')) g2)))))
         (ring_mul f pk
           (ring_mul f (ring_mul f y0 y0)
             (ring_mul f cb
               (ring_mul f (ring_pow f j (m * SUC n')) g2))))))):B =
    ring_mul f ((h:A->B) pu) wq`
  (LABEL_TAC "f2") THENL
   [EXPAND_TAC "wq" THEN LFT_RING_LABELS ["ed"; "pp2"] []; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_add f
       (ring_mul f (ring_of_num f (SUC n'))
                   (ring_mul f (ring_neg f x0) g1))
       (ring_add f
         (ring_mul f ((h:A->B) pu)
           (ring_mul f (ring_of_num f (SUC n'))
             (ring_mul f da (ring_mul f (ring_neg f x0) g1))))
         (ring_mul f pk
           (ring_mul f (ring_mul f (ring_neg f x0) (ring_neg f x0))
                       (ring_mul f ca g1)))))
    IN ring_carrier f /\
    (ring_add f
       (ring_mul f (ring_of_num f (SUC n'))
                   (ring_mul f y0 (ring_mul f (ring_pow f j m) g2)))
       (ring_add f
         (ring_mul f ((h:A->B) pu)
           (ring_mul f (ring_of_num f (SUC n'))
             (ring_mul f db
               (ring_mul f y0
                 (ring_mul f (ring_pow f j (m * SUC n')) g2)))))
         (ring_mul f pk
           (ring_mul f (ring_mul f y0 y0)
             (ring_mul f cb
               (ring_mul f (ring_pow f j (m * SUC n')) g2))))))
    IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `ua:B =
    ring_add f
       (ring_mul f (ring_of_num f (SUC n'))
                   (ring_mul f (ring_neg f x0) g1))
       (ring_add f
         (ring_mul f ((h:A->B) pu)
           (ring_mul f (ring_of_num f (SUC n'))
             (ring_mul f da (ring_mul f (ring_neg f x0) g1))))
         (ring_mul f pk
           (ring_mul f (ring_mul f (ring_neg f x0) (ring_neg f x0))
                       (ring_mul f ca g1))))` THEN
  ABBREV_TAC
   `ub:B =
    ring_add f
       (ring_mul f (ring_of_num f (SUC n'))
                   (ring_mul f y0 (ring_mul f (ring_pow f j m) g2)))
       (ring_add f
         (ring_mul f ((h:A->B) pu)
           (ring_mul f (ring_of_num f (SUC n'))
             (ring_mul f db
               (ring_mul f y0
                 (ring_mul f (ring_pow f j (m * SUC n')) g2)))))
         (ring_mul f pk
           (ring_mul f (ring_mul f y0 y0)
             (ring_mul f cb
               (ring_mul f (ring_pow f j (m * SUC n')) g2)))))` THEN
  MAP_EVERY EXISTS_TAC [`ring_neg f x0:B`; `y0:B`] THEN
  REPEAT CONJ_TAC THENL
   [LFT_MEM_TAC; FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "n12" (fun th -> MP_TAC(fst(EQ_IMP_RULE(SPEC `wq:B` th)))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `e':num`)) THEN
  MAP_EVERY EXISTS_TAC [`wq:B`; `e':num`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  LFT_RING_LABELS ["ea"; "eb"; "h1"; "f2"; "pp1"] []);;

(* ------------------------------------------------------------------------- *)
(* L3: the sequences al, be (the n-th root of the transition unit modulo     *)
(* every power of p), by dependent choice from the step.                     *)
(* ------------------------------------------------------------------------- *)

let LIFT_FORMAL_ROOT = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 n1 n1' n2 n2' g1 g1' g2 g2' n m.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        lift_bundle (r,f) h (j,w) (a1,a2) (n1,n1',n2,n2') /\
        lift_triv f (h pu) j (a1,a2) (n1,n1',n2,n2') (g1,g1',g2,g2') /\
        ~(n = 0) /\ ring_unit r (ring_of_num r n) /\
        (!x. x IN a12
             ==> ?c d. c IN a1 /\ d IN a2 /\
                       x = ring_add f c (ring_mul f (ring_pow f j m) d))
        ==> ?al be.
              (!k. al k IN a1) /\ (!k. be k IN a2) /\
              al 0 = ring_1 f /\ be 0 = ring_pow f w m /\
              (!k. ?x. x IN a1 /\
                       al (SUC k) =
                       ring_add f (al k)
                        (ring_mul f (ring_pow f (h pu) (SUC k)) x)) /\
              (!k. ?y. y IN a2 /\
                       be (SUC k) =
                       ring_add f (be k)
                        (ring_mul f (ring_pow f (h pu) (SUC k)) y)) /\
              (!k. ?z e. z IN ring_carrier f /\
                         ring_mul f (ring_pow f j e) z IN n1 /\
                         ring_sub f (ring_mul f (ring_pow f (al k) n) g1)
                          (ring_mul f
                            (ring_mul f (ring_pow f (be k) n)
                                        (ring_pow f j (m * n))) g2) =
                         ring_mul f (ring_pow f (h pu) (SUC k)) z)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "hyp") THEN
  MP_TAC(ISPECL
   [`\(k:num) (ab:B#B).
        FST ab IN a1 /\ SND ab IN a2 /\
        (?c. c IN a1 /\
             FST ab = ring_add f (ring_1 f) (ring_mul f ((h:A->B) pu) c)) /\
        (?c. c IN a2 /\
             SND ab = ring_add f (ring_pow f w m) (ring_mul f (h pu) c)) /\
        (?z e. z IN ring_carrier f /\
               ring_mul f (ring_pow f j e) z IN n1 /\
               ring_sub f (ring_mul f (ring_pow f (FST ab) n) g1)
                (ring_mul f
                  (ring_mul f (ring_pow f (SND ab) n)
                              (ring_pow f j (m * n))) g2) =
               ring_mul f (ring_pow f (h pu) (SUC k)) z)`;
    `\(k:num) (ab:B#B) (ab':B#B).
        (?x. x IN a1 /\
             FST ab' =
             ring_add f (FST ab)
              (ring_mul f (ring_pow f ((h:A->B) pu) (SUC k)) x)) /\
        (?y. y IN a2 /\
             SND ab' =
             ring_add f (SND ab)
              (ring_mul f (ring_pow f (h pu) (SUC k)) y))`;
    `(ring_1 f:B,ring_pow f w m:B)`] DEPENDENT_CHOICE_FIXED) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ALL_TAC];
    DISCH_THEN(X_CHOOSE_THEN `ab:num->B#B` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`\k. FST((ab:num->B#B) k)`; `\k. SND((ab:num->B#B) k)`] THEN
    ASM_REWRITE_TAC[FST; SND]] THENL
   [USE_THEN "hyp" STRIP_ASSUME_TAC THEN LFT_SETUP_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lift_triv]) THEN
    LFT_BUNDLE_TAC THEN
    SUBGOAL_THEN
     `ring_mul f (ring_pow f (ring_pow f w m) n) (ring_pow f j (m * n)):B =
      ring_1 f`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_pow f (ring_pow f w m) n:B = ring_pow f w (m * n)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_POW_POW THEN LFT_MEM_TAC; ALL_TAC] THEN
      LFT_RING_WITH [LFT_JW_THM `m * n:num`];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      LFT_MEM_TAC;
      EXISTS_TAC `ring_0 f:B` THEN
      CONJ_TAC THENL [LFT_MEM_TAC; LFT_RING_WITH []];
      EXISTS_TAC `ring_0 f:B` THEN
      CONJ_TAC THENL [LFT_MEM_TAC; LFT_RING_WITH []];
      MAP_EVERY EXISTS_TAC [`zt:B`; `kt:num`] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[RING_POW_ONE; ring_pow] THEN LFT_RING_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `a:B`; `b:B`] THEN
  DISCH_THEN(LABEL_TAC "pk") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `n1:B->bool`; `n1':B->bool`; `n2:B->bool`;
    `n2':B->bool`; `g1:B`; `g1':B`; `g2:B`; `g2':B`; `n:num`; `m:num`;
    `a:B`; `b:B`; `k:num`] LIFT_FORMAL_ROOT_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:B`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "new"))))) THEN
  USE_THEN "hyp" STRIP_ASSUME_TAC THEN LFT_SETUP_TAC THEN
  USE_THEN "pk" (fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l] THEN
    X_CHOOSE_THEN `ca0:B` STRIP_ASSUME_TAC (el 2 l) THEN
    X_CHOOSE_THEN `cb0:B` STRIP_ASSUME_TAC (el 3 l)) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_add f a (ring_mul f (ring_pow f ((h:A->B) pu) (SUC k)) x)`;
    `ring_add f b (ring_mul f (ring_pow f ((h:A->B) pu) (SUC k)) y)`] THEN
  REPEAT CONJ_TAC THENL
   [LFT_MEM_TAC;
    LFT_MEM_TAC;
    EXISTS_TAC
     `ring_add f ca0 (ring_mul f (ring_pow f ((h:A->B) pu) k) x)` THEN
    CONJ_TAC THENL [LFT_MEM_TAC; REWRITE_TAC[ring_pow] THEN LFT_RING_TAC];
    EXISTS_TAC
     `ring_add f cb0 (ring_mul f (ring_pow f ((h:A->B) pu) k) y)` THEN
    CONJ_TAC THENL [LFT_MEM_TAC; REWRITE_TAC[ring_pow] THEN LFT_RING_TAC];
    USE_THEN "new" ACCEPT_TAC;
    EXISTS_TAC `x:B` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REFL_TAC];
    EXISTS_TAC `y:B` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REFL_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* L5: the section. First: the sections of a twist of a bundle are a finite  *)
(* span over r (from the same for the structure sheaf, clause 23 of the      *)
(* datum).                                                                   *)
(* ------------------------------------------------------------------------- *)

let INVERTIBLE_FINITE_GENERATORS_BOTH = prove
 (`!r f (h:A->B) m m'.
        ring_1 f IN ring_span (r,f) h (ring_setmul f m m')
        ==> ?t t'. FINITE t /\ t SUBSET m /\ FINITE t' /\ t' SUBSET m' /\
                   ring_1 f IN ring_span (r,f) h (ring_setmul f t t')`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_SPAN_FINITARY) THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?fx fy. !z:B. z IN t0
                  ==> fx z IN m /\ fy z IN m' /\
                      z = ring_mul f (fx z) (fy z)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(z:B) IN ring_setmul f m m'` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`IMAGE (fx:B->B) t0`; `IMAGE (fy:B->B) t0`] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REPEAT CONJ_TAC THENL [ASM SET_TAC[]; ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:A->B`; `r:A ring`; `f:B ring`; `t0:B->bool`;
    `ring_setmul f (IMAGE (fx:B->B) t0) (IMAGE (fy:B->B) t0)`]
   RING_SPAN_MONO) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; ring_setmul; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_MESON_TAC[];
    ASM_MESON_TAC[SUBSET]]);;

let LIFT_SECTIONS_FINITE = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 n1 n1' n2 n2' d.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        lift_bundle (r,f) h (j,w) (a1,a2) (n1,n1',n2,n2')
        ==> ?t. FINITE t /\
                t SUBSET
                {x | x IN n1 /\ ring_mul f (ring_pow f w d) x IN n2} /\
                ring_span (r,f) h t =
                {x | x IN n1 /\ ring_mul f (ring_pow f w d) x IN n2}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `n1:B->bool`; `n1':B->bool`; `n2:B->bool`;
    `n2':B->bool`] LIFT_BUNDLE_DUAL_GLUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  LFT_SETUP_TAC THEN LFT_BUNDLE_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`; `n1:B->bool`;
                 `n1':B->bool`] INVERTIBLE_FINITE_GENERATORS_BOTH) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `xs:B->bool` (X_CHOOSE_THEN `ys:B->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(!z:B. z IN xs ==> z IN n1) /\ (!z:B. z IN ys ==> z IN n1')`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(y:B) (k:num). y IN ring_carrier f /\
                     ring_mul f (ring_pow f w k) y IN n2'`; `ys:B->bool`]
   FINITE_UNIFORM_EXPONENT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:B) IN ring_carrier f` ASSUME_TAC THENL
       [LFT_MEM_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`y:B`; `k:num`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[ring_pow] THEN
      LFT_MEM_AS `ring_mul f w (ring_mul f (ring_pow f w k) y):B`];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
  SUBGOAL_THEN `!y:B. y IN ys ==> ring_mul f (ring_pow f w e) y IN n2'`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?gd. FINITE gd /\ gd SUBSET ring_carrier f /\
         ring_span (r,f) (h:A->B) gd =
         {x | x IN a1 /\ ring_mul f (ring_pow f w (d + e)) x IN a2}`
  STRIP_ASSUME_TAC THENL [FIRST_ASSUM MATCH_ACCEPT_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  ABBREV_TAC `tt = {ring_mul f z u:B | z IN xs /\ u IN gd}` THEN
  SUBGOAL_THEN `FINITE (tt:B->bool) /\ (!x:B. x IN tt ==> x IN ring_carrier f)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `tt = IMAGE (\p. ring_mul f (FST p) (SND p):B) (xs CROSS gd)`
      SUBST1_TAC THENL
       [EXPAND_TAC "tt" THEN
        REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM;
                    IN_CROSS; FST; SND] THEN
        MESON_TAC[];
        ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS]];
      EXPAND_TAC "tt" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN LFT_MEM_TAC];
    ALL_TAC] THEN
  ASSUME_TAC(REWRITE_RULE[SUBSET]
   (ISPECL [`h:A->B`; `r:A ring`; `f:B ring`; `tt:B->bool`]
           RING_SPAN_SUBSET)) THEN
  ASSUME_TAC(REWRITE_RULE[SUBSET]
   (ISPECL [`h:A->B`; `r:A ring`; `f:B ring`; `gd:B->bool`]
           RING_SPAN_SUBSET)) THEN
  SUBGOAL_THEN
   `!z u:B. z IN xs /\ u IN ring_span (r,f) (h:A->B) gd
            ==> ring_mul f z u IN ring_span (r,f) h tt`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:B` THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`h:A->B`; `r:A ring`; `f:B ring`; `gd:B->bool`;
      `{u:B | u IN ring_carrier f /\
              ring_mul f z u IN ring_span (r,f) (h:A->B) tt}`]
     RING_SPAN_MINIMAL) THEN
    REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC;
        LFT_MEM_AS `ring_0 f:B`;
        MAP_EVERY X_GEN_TAC [`u1:B`; `u2:B`] THEN STRIP_TAC THEN
        CONJ_TAC THENL
         [LFT_MEM_TAC;
          LFT_MEM_AS `ring_add f (ring_mul f z u1) (ring_mul f z u2):B`];
        MAP_EVERY X_GEN_TAC [`c:A`; `u1:B`] THEN STRIP_TAC THEN
        CONJ_TAC THENL
         [LFT_MEM_TAC;
          LFT_MEM_AS `ring_mul f ((h:A->B) c) (ring_mul f z u1)`];
        X_GEN_TAC `u1:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
         [EXPAND_TAC "tt" THEN REWRITE_TAC[IN_ELIM_THM] THEN
          MAP_EVERY EXISTS_TAC [`z:B`; `u1:B`] THEN ASM_REWRITE_TAC[];
          LFT_MEM_TAC]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN n1 /\ ring_mul f (ring_pow f w d) x IN n2
          ==> x IN ring_span (r,f) (h:A->B) tt`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`h:A->B`; `r:A ring`; `f:B ring`; `ring_setmul f (xs:B->bool) ys`;
      `{t:B | t IN ring_carrier f /\
              ring_mul f t x IN ring_span (r,f) (h:A->B) tt}`]
     RING_SPAN_MINIMAL) THEN
    REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC;
        LFT_MEM_AS `ring_0 f:B`;
        MAP_EVERY X_GEN_TAC [`t1:B`; `t2:B`] THEN STRIP_TAC THEN
        CONJ_TAC THENL
         [LFT_MEM_TAC;
          LFT_MEM_AS `ring_add f (ring_mul f t1 x) (ring_mul f t2 x):B`];
        MAP_EVERY X_GEN_TAC [`c:A`; `t1:B`] THEN STRIP_TAC THEN
        CONJ_TAC THENL
         [LFT_MEM_TAC;
          LFT_MEM_AS `ring_mul f ((h:A->B) c) (ring_mul f t1 x)`];
        X_GEN_TAC `t1:B` THEN REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `z:B` (X_CHOOSE_THEN `y:B`
           (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC)))) THEN
        CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_mul f (ring_mul f z y) x:B = ring_mul f z (ring_mul f x y)`
        SUBST1_TAC THENL [LFT_RING_WITH []; ALL_TAC] THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
        LFT_POW_ADD_TAC `w:B` `d:num` `e:num` THEN
        LFT_MEM_AS
         `ring_mul f (ring_mul f (ring_pow f w d) x)
                     (ring_mul f (ring_pow f w e) y):B`];
      DISCH_THEN(MP_TAC o SPEC `ring_1 f:B`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      SUBGOAL_THEN `ring_mul f (ring_1 f) x:B = x` SUBST1_TAC THENL
       [LFT_RING_WITH []; REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `tt:B->bool`;
    `{x:B | x IN n1 /\ ring_mul f (ring_pow f w d) x IN n2}`]
   NOETHERIAN_RING_SPAN_SUBMODULE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [LFT_MEM_AS `ring_0 f:B`;
    MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [LFT_MEM_TAC;
      LFT_MEM_AS
       `ring_add f (ring_mul f (ring_pow f w d) x1)
                   (ring_mul f (ring_pow f w d) x2):B`];
    MAP_EVERY X_GEN_TAC [`c:A`; `x1:B`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [LFT_MEM_TAC;
      LFT_MEM_AS
       `ring_mul f ((h:A->B) c) (ring_mul f (ring_pow f w d) x1)`]]);;

let LIFT_SECTION = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 n1 n1' n2 n2' g1 g2 n mm al be.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        lift_bundle (r,f) h (j,w) (a1,a2) (n1,n1',n2,n2') /\
        g1 IN n1 /\ g2 IN n2 /\
        (!k. al k IN a1) /\ (!k. be k IN a2) /\
        (!k. ?x. x IN a1 /\
                 al (SUC k) =
                 ring_add f (al k)
                  (ring_mul f (ring_pow f (h pu) (SUC k)) x)) /\
        (!k. ?y. y IN a2 /\
                 be (SUC k) =
                 ring_add f (be k)
                  (ring_mul f (ring_pow f (h pu) (SUC k)) y)) /\
        (!k. ?z e. z IN ring_carrier f /\
                   ring_mul f (ring_pow f j e) z IN n1 /\
                   ring_sub f (ring_mul f (ring_pow f (al k) n) g1)
                    (ring_mul f
                      (ring_mul f (ring_pow f (be k) n) (ring_pow f j mm))
                      g2) =
                   ring_mul f (ring_pow f (h pu) (SUC k)) z) /\
        (!x k. x IN ring_carrier f /\ ring_mul f (ring_pow f j k) x IN n1
               ==> ?c d. c IN n1 /\ d IN n2 /\
                         x = ring_add f c (ring_mul f (ring_pow f j mm) d))
        ==> ?s. s IN n1 /\ ring_mul f (ring_pow f w mm) s IN n2 /\
                (!k. ?t. t IN n1 /\
                         s = ring_add f
                              (ring_mul f (ring_pow f (al k) n) g1)
                              (ring_mul f (ring_pow f (h pu) (SUC k)) t)) /\
                (!k. ?t. t IN n2 /\
                         ring_mul f (ring_pow f w mm) s =
                         ring_add f
                          (ring_mul f (ring_pow f (be k) n) g2)
                          (ring_mul f (ring_pow f (h pu) (SUC k)) t))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0; 1; 2; 3; 4; 5]) THEN
    LABEL_TAC "ca" (el 6 l) THEN LABEL_TAC "cb" (el 7 l) THEN
    LABEL_TAC "cong" (el 8 l) THEN LABEL_TAC "sp" (el 9 l)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `n1:B->bool`; `n1':B->bool`; `n2:B->bool`;
    `n2':B->bool`; `mm:num`] LIFT_SECTIONS_FINITE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gg:B->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sg")))) THEN
  LFT_SETUP_TAC THEN LFT_BUNDLE_TAC THEN
  SUBGOAL_THEN
   `?cs ds. (!k. cs k IN n1) /\ (!k. ds k IN n2) /\
            (!k. ring_sub f (ring_mul f (ring_pow f (al k) n) g1)
                  (ring_mul f
                    (ring_mul f (ring_pow f (be k) n) (ring_pow f j mm))
                    g2):B =
                 ring_mul f (ring_pow f ((h:A->B) pu) (SUC k))
                  (ring_add f (cs k)
                    (ring_mul f (ring_pow f j mm) (ds k))))`
  (X_CHOOSE_THEN `cs:num->B` (X_CHOOSE_THEN `ds:num->B`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ek"))))) THENL
   [REWRITE_TAC[GSYM FORALL_AND_THM; GSYM SKOLEM_THM] THEN
    X_GEN_TAC `k:num` THEN
    REMOVE_THEN "cong" (MP_TAC o SPEC `k:num`) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` (X_CHOOSE_THEN `e:num`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    REMOVE_THEN "sp" (MP_TAC o SPECL [`z:B`; `e:num`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `d:B`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`c:B`; `d:B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?sq:num->B.
        !k. sq k =
            ring_sub f (ring_mul f (ring_pow f (al k) n) g1)
             (ring_mul f (ring_pow f ((h:A->B) pu) (SUC k)) (cs k))`
  (X_CHOOSE_THEN `sq:num->B` (LABEL_TAC "x0")) THENL
   [EXISTS_TAC
     `\k:num. ring_sub f (ring_mul f (ring_pow f ((al:num->B) k) n) g1)
               (ring_mul f (ring_pow f ((h:A->B) pu) (SUC k)) (cs k))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ring_mul f (ring_pow f w mm) ((sq:num->B) k) =
        ring_add f (ring_mul f (ring_pow f (be k) n) g2)
         (ring_mul f (ring_pow f ((h:A->B) pu) (SUC k)) (ds k))`
  (LABEL_TAC "x1") THENL
   [X_GEN_TAC `k:num` THEN USE_THEN "x0" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ek" (fun th ->
      LFT_RING_WITH [SPEC `k:num` th; LFT_JW_THM `mm:num`]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. (sq:num->B) k IN ring_span (r,f) (h:A->B) gg`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN
    USE_THEN "sg" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
    USE_THEN "x1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "x0" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THEN LFT_MEM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ?y. y IN ring_span (r,f) (h:A->B) gg /\
            (sq:num->B) (SUC k) =
            ring_add f (sq k) (ring_mul f (ring_pow f (h pu) (SUC k)) y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN
    REMOVE_THEN "ca" (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC o SPEC `k:num`) THEN
    REMOVE_THEN "cb" (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC o SPEC `k:num`) THEN
    SUBGOAL_THEN
     `ring_pow f ((h:A->B) pu) (SUC k) IN a1 /\
      ring_pow f (h pu) (SUC k) IN a2 /\
      ring_pow f (h pu) (SUC k) IN ring_carrier f /\
      ~(ring_pow f (h pu) (SUC k) = ring_0 f)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0] THEN
      REPEAT CONJ_TAC THEN LFT_MEM_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`f:B ring`; `a1:B->bool`; `ring_pow f ((h:A->B) pu) (SUC k)`;
      `(al:num->B) (SUC k)`; `(al:num->B) k`; `x:B`; `n:num`]
     RING_POW_CONG_SUBRING) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE LFT_MEM_TAC);
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:B`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pca"))) THEN
    MP_TAC(ISPECL
     [`f:B ring`; `a2:B->bool`; `ring_pow f ((h:A->B) pu) (SUC k)`;
      `(be:num->B) (SUC k)`; `(be:num->B) k`; `y:B`; `n:num`]
     RING_POW_CONG_SUBRING) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE LFT_MEM_TAC);
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d2:B`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pcb"))) THEN
    SUBGOAL_THEN
     `ring_pow f ((h:A->B) pu) (SUC(SUC k)) =
      ring_mul f (h pu) (ring_pow f (h pu) (SUC k))`
    (LABEL_TAC "pp1") THENL [REWRITE_TAC[ring_pow]; ALL_TAC] THEN
    EXISTS_TAC
     `ring_add f
       (ring_sub f (ring_mul f d1 g1)
                   (ring_mul f ((h:A->B) pu) (cs (SUC k))))
       (cs k):B` THEN
    CONJ_TAC THENL
     [USE_THEN "sg" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul f (ring_pow f w mm)
         (ring_add f
           (ring_sub f (ring_mul f d1 g1)
                       (ring_mul f ((h:A->B) pu) (cs (SUC k))))
           (cs k)):B =
        ring_sub f
         (ring_add f (ring_mul f d2 g2) (ring_mul f (h pu) (ds (SUC k))))
         (ds k)`
      SUBST1_TAC THENL [ALL_TAC; LFT_MEM_TAC] THEN
      MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC
       [`f:B ring`; `ring_pow f ((h:A->B) pu) (SUC k)`] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC; LFT_MEM_TAC; LFT_MEM_TAC; ALL_TAC] THEN
      USE_THEN "ek" (fun th ->
        LFT_RING_LABELS ["pca"; "pcb"; "pp1"]
         [SPEC `k:num` th; SPEC `SUC k` th; LFT_JW_THM `mm:num`]);
      USE_THEN "x0" (fun th -> REWRITE_TAC[th]) THEN
      LFT_RING_LABELS ["pca"; "pp1"] []];
    ALL_TAC] THEN
  ASSUME_TAC(REWRITE_RULE[SUBSET]
   (ISPECL [`h:A->B`; `r:A ring`; `f:B ring`; `gg:B->bool`]
           RING_SPAN_SUBSET)) THEN
  MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `gg:B->bool`]
    RING_SPAN_ADIC_LIMIT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC
       `(gg:B->bool) SUBSET
        {x | x IN n1 /\ ring_mul f (ring_pow f w mm) x IN n2}` THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `x:B` THEN
      MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN STRIP_TAC THEN
      LFT_MEM_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `sq:num->B`) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B`
    (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "lim"))) THEN
  USE_THEN "sg" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN STRIP_TAC THEN
  EXISTS_TAC `s:B` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ALL_TAC; ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN
  REMOVE_THEN "lim" (MP_TAC o SPEC `k:num`) THEN
  USE_THEN "sg" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "se"))) THENL
   [EXISTS_TAC `ring_sub f y ((cs:num->B) k):B` THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
    USE_THEN "x0" (fun x0 -> USE_THEN "se" (fun se ->
      LFT_RING_WITH [se; SPEC `k:num` x0]));
    EXISTS_TAC
     `ring_add f ((ds:num->B) k) (ring_mul f (ring_pow f w mm) y):B` THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
    USE_THEN "x1" (fun x1 -> USE_THEN "se" (fun se ->
      LFT_RING_WITH [se; SPEC `k:num` x1]))]);;

the_interface := mg_lift_bundle2_saved_interface;;
type_invention_error := mg_lift_bundle2_saved_tie;;
