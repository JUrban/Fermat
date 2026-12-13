(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE RANK OF THE CUT.            *)
(*                                                                           *)
(* The setting is that of FLT/ml_aut_cut_ring.ml: the corner                 *)
(* realization of a level N = N0 m^2 with the local Hecke algebra Th acting  *)
(* on Mo, the cut A of Mo, the annihilator J of A in Th and the image ring   *)
(* TA = quotient_ring Th J of Th on A, with sA = ring_coset Th J and         *)
(* eA = coset_action eT.                                                     *)
(*                                                                           *)
(* ML_CUT_RANK: the rank of A over O is at most twice the rank of TA over O, *)
(*   module_dimension O (A,(\c x. eA (sA (hT c)) x)) <=                      *)
(*   2 * module_dimension O (TA,(\c t. ring_mul TA (sA (hT c)) t)),          *)
(* ML_CUT_RANK_POINT: for a point piTi of the image ring of Mo over O the    *)
(* part of A killed by the kernel of the point piA of TA has rank 2, and     *)
(* rank A <= rank (that part) * rank TA: the rank clause of a rung of the    *)
(* R = T theorems for the cut, as an inequality.                             *)
(*                                                                           *)
(* How the proof goes. Th has finitely many points chi i : Th -> pa i into   *)
(* discrete valuation rings finite over O, jointly injective, with a         *)
(* conductor (GAMMA0_HECKE_LOCAL_ALGEBRA_POINTS). The rank over O of a       *)
(* module over Th that is finite free over O is the sum over the points of   *)
(* the ranks of its parts killed by the kernels of the points                *)
(* (MLPR_POINTS_DECOMPOSITION); this is used for A and for TA. At one point  *)
(* i let P_i be the part of A. If P_i is not 0, then (1) the part of Mo at i *)
(* is not 0, so the point kills the annihilator of Mo, the eigenspace of the *)
(* point in the span of the corner has dimension 2 (ML_T1_CORNER_OCC_        *)
(* NONZERO, ML_T1_CORNER_MULT_LN_NZ) and the part of Mo at i has rank        *)
(* 2 * rank (pa i) (MLCK_RANK_H1_POINT, the statement MLPR_POINT_KERNEL_RANK *)
(* for classes); P_i is a submodule of it; (2) the ring pa i embeds into the *)
(* part of TA at i: y |-> sA x_y, x_y the element of Th with the value       *)
(* ha i a * y at i and 0 at the other points (a the conductor); it is        *)
(* injective because an element of Th with a nonzero value at i acts without *)
(* torsion on P_i (MLCK_POINT_TORSION_FREE: it divides a nonzero scalar of O *)
(* modulo the kernel of the point). So rank P_i <= 2 * rank (pa i) <= 2 *    *)
(* rank of the part of TA at i, and the sums give the inequality.            *)
(*                                                                           *)
(* The first section holds the general lemmas. The file pins its numeral     *)
(* priorities after its needs line and restores the interface at its end.    *)
(* ========================================================================= *)

(* The files that this file needs, in the order of a fresh load.             *)
let ml_aut_cut_rank_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_cut_ring.ml";;

let ml_aut_cut_rank_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. GENERAL LEMMAS.                                                        *)
(* ========================================================================= *)

let MLCK_RING_ID = RING_RULE
 `!(r:A ring) ha z u hc.
        ha IN ring_carrier r /\ z IN ring_carrier r /\ u IN ring_carrier r /\
        hc IN ring_carrier r /\ ring_mul r u z = hc
        ==> ring_mul r (ring_mul r ha z) u = ring_mul r ha hc`;;

let MLCK_RING_ID2 = RING_RULE
 `!(r:A ring) c a y.
        c IN ring_carrier r /\ a IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_mul r c (ring_mul r a y) = ring_mul r a (ring_mul r c y)`;;

(* An element x of Tr whose value at the point i is not 0 acts without       *)
(* torsion on the part of a module killed by the kernel of the point, when   *)
(* the module has no torsion over O: the value of x divides a nonzero scalar *)
(* of O, and the component of the conductor at i gives x' in Tr with         *)
(* x' x = hT (a c) modulo the kernel of the point.                           *)

let MLCK_POINT_TORSION_FREE = prove
 (`!(O:B ring) (Tr:X ring) (hT:B->X) n (Ap:num->P ring) hAp chp a i
    (G:M group) (e:B->M->M) (s:X->M->M) x w.
        integral_domain O /\ ring_homomorphism (O,Tr) hT /\
        (!k. k < n
             ==> ring_homomorphism (O,Ap k) (hAp k) /\
                 ring_homomorphism (Tr,Ap k) (chp k) /\
                 (!c. c IN ring_carrier O ==> chp k (hT c) = hAp k c)) /\
        a IN ring_carrier O /\ ~(a = ring_0 O) /\
        (!y. (!k. k < n ==> y k IN ring_carrier (Ap k))
             ==> ?x. x IN ring_carrier Tr /\
                     !k. k < n
                         ==> chp k x = ring_mul (Ap k) (hAp k a) (y k)) /\
        i < n /\
        (!u. u IN ring_carrier (Ap i) /\ ~(u = ring_0 (Ap i))
             ==> ?z c. z IN ring_carrier (Ap i) /\ c IN ring_carrier O /\
                       ~(c = ring_0 O) /\ ring_mul (Ap i) u z = hAp i c) /\
        module O (G,e) /\ module Tr (G,s) /\
        (!c y. c IN ring_carrier O /\ y IN group_carrier G
               ==> s (hT c) y = e c y) /\
        module_torsion O (G,e) = {group_id G} /\
        x IN ring_carrier Tr /\ ~(chp i x = ring_0 (Ap i)) /\
        w IN group_carrier G /\
        (!t. t IN ring_kernel (Tr,Ap i) (chp i) ==> s t w = group_id G) /\
        s x w = group_id G
        ==> w = group_id G`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "odom hom pts ain anz cond ilt dvd mo mt cmp tf xin xnz win wk xw"
  THEN
  MLCM_USE ["pts"; "ilt"] (fun ths ->
    MLCM_LABELS ["ih"; "ich"; "istr"] (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MLCM_USE ["ich"; "xin"] (fun ths -> LABEL_TAC "uin"
    (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (end_itlist CONJ ths))) THEN
  MLCM_USE ["dvd"; "uin"; "xnz"] (fun ths ->
    MP_TAC(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:P` (X_CHOOSE_THEN `c:B`
    (MLCM_LABELS ["zin"; "cin"; "cnz"; "uz"]))) THEN
  MP_TAC(ISPECL
   [`O:B ring`; `Tr:X ring`; `n:num`; `Ap:num->P ring`; `hAp:num->B->P`;
    `chp:num->X->P`; `a:B`; `i:num`; `z:P`] MLDP_POINTS_COMPONENT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl -> USE_THEN "pts" (fun th ->
        ACCEPT_TAC(CONJUNCT1(MATCH_MP th jl))));
      USE_THEN "ain" ACCEPT_TAC; USE_THEN "cond" ACCEPT_TAC;
      USE_THEN "ilt" ACCEPT_TAC; USE_THEN "zin" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x':X` (CONJUNCTS_THEN2 (LABEL_TAC "yin")
    (CONJUNCTS_THEN2 (LABEL_TAC "yv") (K ALL_TAC)))) THEN
  MLCM_USE ["ain"; "cin"] (fun ths -> LABEL_TAC "acin"
    (MATCH_MP RING_MUL (end_itlist CONJ ths))) THEN
  MLCM_USE ["hom"; "acin"] (fun ths -> LABEL_TAC "hacin"
    (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (end_itlist CONJ ths))) THEN
  MLCM_USE ["yin"; "xin"] (fun ths -> LABEL_TAC "pin"
    (MATCH_MP RING_MUL (end_itlist CONJ ths))) THEN
  MLCM_USE ["ih"; "ain"; "cin"] (fun ths ->
    let hin th = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ (el 0 ths) th) in
    LABEL_TAC "hain" (hin (el 1 ths)) THEN
    LABEL_TAC "hcin" (hin (el 2 ths)) THEN
    LABEL_TAC "hmul" (MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL (el 0 ths))
                               (CONJ (el 1 ths) (el 2 ths)))) THEN
  MLCM_USE ["ich"; "yin"; "xin"; "yv"; "hain"; "zin"; "uin"; "hcin"; "uz"]
   (fun ths ->
    let m = MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL (el 0 ths))
                     (CONJ (el 1 ths) (el 2 ths)) in
    let id = MATCH_MP MLCK_RING_ID (end_itlist CONJ
               [el 4 ths; el 5 ths; el 6 ths; el 7 ths; el 8 ths]) in
    LABEL_TAC "e1" (TRANS (SUBS[el 3 ths] m) id)) THEN
  MLCM_USE ["istr"; "acin"; "hmul"] (fun ths -> LABEL_TAC "e2"
    (TRANS (MATCH_MP (el 0 ths) (el 1 ths)) (el 2 ths))) THEN
  MLCM_USE ["ich"; "pin"; "hacin"; "e1"; "e2"; "hain"; "hcin"; "wk"]
   (fun ths ->
    let t0in = MATCH_MP RING_SUB (CONJ (el 1 ths) (el 2 ths)) in
    let sub = MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB (el 0 ths))
                       (CONJ (el 1 ths) (el 2 ths)) in
    let vin = MATCH_MP RING_MUL (CONJ (el 5 ths) (el 6 ths)) in
    let v = TRANS (SUBS[el 3 ths; el 4 ths] sub)
                  (MATCH_MP RING_SUB_REFL vin) in
    let inst = SPEC (rand(rator(concl t0in))) (el 7 ths) in
    let kin = EQ_MP (SYM(REWRITE_CONV[ring_kernel; IN_ELIM_THM]
                (lhand(concl inst)))) (CONJ t0in v) in
    LABEL_TAC "t0w" (MP inst kin)) THEN
  MLCM_USE
   ["mt"; "pin"; "hacin"; "win"; "yin"; "xin"; "xw"; "cmp"; "acin"; "t0w"]
   (fun ths ->
    let sub = MATCH_MP (MATCH_MP MODULE_SUB_SMUL (el 0 ths))
                (CONJ (el 1 ths) (CONJ (el 2 ths) (el 3 ths))) in
    let mul = MATCH_MP (MATCH_MP MODULE_MUL_SMUL (el 0 ths))
                (CONJ (el 4 ths) (CONJ (el 5 ths) (el 3 ths))) in
    let sid = MATCH_MP (MATCH_MP MODULE_SMUL_ID (el 0 ths)) (el 4 ths) in
    let p0 = TRANS (SUBS[el 6 ths] mul) sid in
    let q0 = MATCH_MP (el 7 ths) (CONJ (el 8 ths) (el 3 ths)) in
    LABEL_TAC "dv" (TRANS (SYM(SUBS[p0; q0] sub)) (el 9 ths))) THEN
  MLCM_USE ["mo"; "acin"; "win"; "dv"] (fun ths ->
    let ew = MATCH_MP (MATCH_MP MODULE_SMUL (el 0 ths))
                      (CONJ (el 1 ths) (el 2 ths)) in
    let gid = ISPEC (rand(rand(concl ew))) GROUP_ID in
    LABEL_TAC "ez" (SYM(EQ_MP (MATCH_MP GROUP_DIV_EQ_ID (CONJ gid ew))
                              (el 3 ths)))) THEN
  SUBGOAL_THEN `(w:M) IN module_torsion O (G,e:B->M->M)` MP_TAC THENL
   [REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN
    CONJ_TAC THENL [USE_THEN "win" ACCEPT_TAC; ALL_TAC] THEN
    EXISTS_TAC `ring_mul O (a:B) c` THEN
    CONJ_TAC THENL [USE_THEN "acin" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "ez" ACCEPT_TAC] THEN
    MLCM_USE ["odom"; "ain"; "cin"; "anz"; "cnz"] (fun ths ->
      REWRITE_TAC[MATCH_MP INTEGRAL_DOMAIN_MUL_EQ_0
                   (CONJ (el 0 ths) (CONJ (el 1 ths) (el 2 ths)));
                  el 3 ths; el 4 ths]);
    USE_THEN "tf" SUBST1_TAC THEN REWRITE_TAC[IN_SING]]);;

(* The multiplicity theorem at ONE point: under the hypotheses of            *)
(* MODULE_DIMENSION_POINT_MULTIPLICITY the part of sm killed by the kernel   *)
(* of the point i has rank rank (Ap i) * dm (MLPR_POINT_KERNEL_RANK, with    *)
(* the hypotheses reduced as there).                                         *)

let mlck_point_rank_tm =
  let vs,bod = strip_forall(concl MODULE_DIMENSION_POINT_MULTIPLICITY) in
  let v s = find (fun x -> fst(dest_var x) = s) vs in
  let kr = ISPECL
   (map v ["O"; "Tr"; "hT"; "gm"; "sm"; "ac"; "ls"; "tl"; "dm"; "n"; "Ap";
           "hAp"; "chp"] @
    [`a:B`; `i:num`; mk_comb(v "Fr",`i:num`); mk_comb(v "jf",`i:num`);
     mk_comb(v "thf",`i:num`)]) MLPR_POINT_KERNEL_RANK in
  list_mk_forall(vs,mk_imp(lhand bod,
    mk_forall(`i:num`,mk_imp(`i < n`,lhand(rand(concl kr))))));;

let MLCK_POINT_RANK = prove
 (mlck_point_rank_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i cs))
     ["res",0; "dvr",1; "fin",3; "hom",5; "pts9",8; "jinj",9; "cnd",10;
      "sub",11; "bas",12; "md",13; "cmp",14; "tlc",15; "gen",16; "eig",17])
  THEN
  X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "ilt") THEN
  USE_THEN "cnd" (X_CHOOSE_THEN `a:B` (MLCM_LABELS ["ain"; "anz"; "cond"]))
  THEN
  MLCM_USE ["pts9"; "ilt"] (fun ths ->
    MLCM_LABELS
     ["p_dvr"; "p_max"; "p_ch0"; "p_hom"; "p_fin"; "p_un"; "p_chom";
      "p_cstr"; "p_cun"] (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MLCM_USE ["eig"; "ilt"] (fun ths ->
    MLCM_LABELS ["g_fof"; "g_thf"; "g_hom"; "g_bas"]
     (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  W(fun (asl,w) ->
    let vs = fst(strip_forall mlck_point_rank_tm) in
    let v s = find (fun x -> fst(dest_var x) = s) vs in
    let inst = ISPECL
     (map v ["O"; "Tr"; "hT"; "gm"; "sm"; "ac"; "ls"; "tl"; "dm"; "n"; "Ap";
             "hAp"; "chp"] @
      [`a:B`; `i:num`; mk_comb(v "Fr",`i:num`); mk_comb(v "jf",`i:num`);
       mk_comb(v "thf",`i:num`)]) MLPR_POINT_KERNEL_RANK in
    let cs = conjuncts(lhand(concl inst)) in
    SUBGOAL_THEN (el 2 cs) ASSUME_TAC THENL
     [X_GEN_TAC `k:num` THEN DISCH_THEN(fun kl -> USE_THEN "pts9" (fun th ->
        let ps = CONJUNCTS(MATCH_MP th kl) in
        ACCEPT_TAC(CONJ (el 3 ps) (CONJ (el 6 ps) (el 7 ps)))));
      ALL_TAC] THEN
    SUBGOAL_THEN (el 10 cs) ASSUME_TAC THENL
     [X_GEN_TAC `c:B` THEN STRIP_TAC THEN
      MATCH_MP_TAC MLPR_RESIDUE_CHAR_ZERO_INJECTIVE THEN
      MAP_EVERY EXISTS_TAC
       [v "kf"; v "pl"; mk_comb(v "Ap",`i:num`); mk_comb(v "hAp",`i:num`)]
      THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC inst THEN
    ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]));;

(* The same for the modules of classes (the hypotheses of MLCM_RANK_H1): the *)
(* part of sm killed by the kernel of the point i has rank rank (Ap i) * dm. *)

let mlck_rank_h1_point_tm =
  let vs,bod = strip_forall mlcm_rank_h1_tm in
  list_mk_forall(vs,mk_imp(lhand bod,
   `!i. i < n
        ==> module_dimension (O:B ring)
             (subgroup_generated (FST(cohcarrier_h1 M H (ring_module O)))
               {y | y IN (sm:(int^2^2->B)->bool) /\
                    !t. t IN ring_kernel ((Tr:X ring),(Ap:num->P ring) i)
                                         (chp i)
                        ==> (ac:X->(int^2^2->B)->(int^2^2->B)) t y =
                            group_id (FST(cohcarrier_h1 M H (ring_module O)))},
              SND(cohcarrier_h1 M H (ring_module O))) =
            module_dimension O (algebra_module (O,Ap i) ((hAp:num->B->P) i)) *
            dm`));;

let MLCK_RANK_H1_POINT = MLCM_PROVE
 (mlck_rank_h1_point_tm,
  mlcm_rank_tac_1 THEN
  SUBGOAL_THEN mlcm_rank_ppm (LABEL_TAC "ppm") THENL
   [mlcm_rank_tac_2a THEN mlcm_rank_tac_2b; ALL_TAC] THEN
  MP_TAC(ISPECL mlcm_rank_args MLCK_POINT_RANK) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "c2") THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  USE_THEN "c2" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  USE_THEN "f3" MATCH_MP_TAC THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  USE_THEN "smsub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
  ASM_REWRITE_TAC[]);;

(* The part of a module at a point is large. Tr with points chp k : Tr ->    *)
(* Ap k (k < n), jointly injective, with a conductor a; (G,e) a finite free  *)
(* module over the principal ideal domain O with a compatible action s of    *)
(* Tr. If some element g0 of G is killed only by elements of Tr that the     *)
(* point i kills, then the part of G killed by the kernel of the point i has *)
(* rank at least rank (Ap i): y |-> s x_y g0 is a monomorphism of Ap i into  *)
(* it, x_y the element of Tr with the value hAp i a * y at i and 0 at the    *)
(* other points.                                                             *)

let MLCK_POINT_PART_RANK_GE = prove
 (`!(O:B ring) (Tr:X ring) (hT:B->X) n (Ap:num->P ring) hAp chp a i
    (G:M group) (e:B->M->M) (s:X->M->M) g0.
        PID O /\ ring_homomorphism (O,Tr) hT /\
        (!k. k < n
             ==> ring_homomorphism (O,Ap k) (hAp k) /\
                 ring_homomorphism (Tr,Ap k) (chp k) /\
                 (!c. c IN ring_carrier O ==> chp k (hT c) = hAp k c)) /\
        (!x. x IN ring_carrier Tr /\
             (!k. k < n ==> chp k x = ring_0 (Ap k))
             ==> x = ring_0 Tr) /\
        a IN ring_carrier O /\
        (!y. (!k. k < n ==> y k IN ring_carrier (Ap k))
             ==> ?x. x IN ring_carrier Tr /\
                     !k. k < n
                         ==> chp k x = ring_mul (Ap k) (hAp k a) (y k)) /\
        i < n /\ integral_domain (Ap i) /\ ~(hAp i a = ring_0 (Ap i)) /\
        finite_free_module O (algebra_module (O,Ap i) (hAp i)) /\
        module O (G,e) /\ finite_free_module O (G,e) /\ module Tr (G,s) /\
        (!c y. c IN ring_carrier O /\ y IN group_carrier G
               ==> s (hT c) y = e c y) /\
        g0 IN group_carrier G /\
        (!x. x IN ring_carrier Tr /\ s x g0 = group_id G
             ==> chp i x = ring_0 (Ap i))
        ==> module_dimension O (algebra_module (O,Ap i) (hAp i)) <=
            module_dimension O
             (subgroup_generated G
               {y | y IN group_carrier G /\
                    !t. t IN ring_kernel (Tr,Ap i) (chp i)
                        ==> s t y = group_id G},
              e)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "pid hom pts jinj ain cond ilt idom hanz ffa mo ffg mt cmp gin g0k"
  THEN
  MLCM_USE ["pts"; "ilt"] (fun ths ->
    MLCM_LABELS ["ih"; "ich"; "istr"] (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  ABBREV_TAC
   `xf = \y:P. @x:X. x IN ring_carrier Tr /\
                     (chp:num->X->P) i x =
                     ring_mul (Ap i) ((hAp:num->B->P) i a) y /\
                     !j. j < n /\ ~(j = i) ==> chp j x = ring_0 (Ap j)` THEN
  SUBGOAL_THEN
   `!y:P. y IN ring_carrier (Ap i)
          ==> (xf:P->X) y IN ring_carrier Tr /\
              (chp:num->X->P) i (xf y) =
              ring_mul (Ap i) ((hAp:num->B->P) i a) y /\
              !j. j < n /\ ~(j = i) ==> chp j (xf y) = ring_0 (Ap j)`
  (LABEL_TAC "xfs") THENL
   [X_GEN_TAC `y:P` THEN DISCH_TAC THEN EXPAND_TAC "xf" THEN
    REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
    MP_TAC(ISPECL
     [`O:B ring`; `Tr:X ring`; `n:num`; `Ap:num->P ring`; `hAp:num->B->P`;
      `chp:num->X->P`; `a:B`; `i:num`; `y:P`] MLDP_POINTS_COMPONENT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [X_GEN_TAC `j:num` THEN DISCH_THEN(fun jl -> USE_THEN "pts" (fun th ->
          ACCEPT_TAC(CONJUNCT1(MATCH_MP th jl))));
        USE_THEN "ain" ACCEPT_TAC; USE_THEN "cond" ACCEPT_TAC;
        USE_THEN "ilt" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier Tr /\ y IN ring_carrier (Ap i) /\
          (chp:num->X->P) i x = ring_mul (Ap i) ((hAp:num->B->P) i a) y /\
          (!j. j < n /\ ~(j = i) ==> chp j x = ring_0 (Ap j))
          ==> x = (xf:P->X) y`
  (LABEL_TAC "uniq") THENL
   [MAP_EVERY X_GEN_TAC [`x:X`; `y:P`] THEN
    DISCH_THEN(MLCM_LABELS ["xin"; "yin"; "xv"; "xz"]) THEN
    MLCM_USE ["xfs"; "yin"] (fun ths ->
      MLCM_LABELS ["fin"; "fv"; "fz"] (MATCH_MP (el 0 ths) (el 1 ths))) THEN
    MLCM_USE ["xin"; "fin"] (fun ths ->
      MP_TAC(MATCH_MP RING_SUB_EQ_0 (end_itlist CONJ ths))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "jinj" MATCH_MP_TAC THEN CONJ_TAC THENL
     [MLCM_USE ["xin"; "fin"] (fun ths ->
        ACCEPT_TAC(MATCH_MP RING_SUB (end_itlist CONJ ths)));
      ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN DISCH_THEN(LABEL_TAC "klt") THEN
    MLCM_USE ["pts"; "klt"; "xin"; "fin"] (fun ths ->
      let kch = el 1 (CONJUNCTS(MATCH_MP (el 0 ths) (el 1 ths))) in
      SUBST1_TAC(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB kch)
                          (CONJ (el 2 ths) (el 3 ths))) THEN
      LABEL_TAC "kx" (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                       (CONJ kch (el 2 ths)))) THEN
    ASM_CASES_TAC `k:num = i` THENL
     [POP_ASSUM SUBST_ALL_TAC THEN USE_THEN "fv" SUBST1_TAC THEN
      USE_THEN "xv" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUB_REFL THEN USE_THEN "kx" ACCEPT_TAC;
      POP_ASSUM(LABEL_TAC "kne") THEN
      MLCM_USE ["xz"; "fz"; "klt"; "kne"] (fun ths ->
        let kk = CONJ (el 2 ths) (el 3 ths) in
        SUBST1_TAC(MATCH_MP (el 0 ths) kk) THEN
        SUBST1_TAC(MATCH_MP (el 1 ths) kk)) THEN
      MATCH_MP_TAC RING_SUB_REFL THEN REWRITE_TAC[RING_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:P. y IN ring_carrier (Ap i)
          ==> (s:X->M->M) ((xf:P->X) y) g0 IN
              {y | y IN group_carrier G /\
                   !t. t IN ring_kernel (Tr,Ap i) ((chp:num->X->P) i)
                       ==> s t y = group_id G}`
  (LABEL_TAC "h1") THENL
   [X_GEN_TAC `y:P` THEN DISCH_THEN(LABEL_TAC "yin") THEN
    MLCM_USE ["xfs"; "yin"] (fun ths ->
      MLCM_LABELS ["fin"; "fv"; "fz"] (MATCH_MP (el 0 ths) (el 1 ths))) THEN
    MLCM_USE ["mt"; "fin"; "gin"] (fun ths -> LABEL_TAC "sg"
      (MATCH_MP (MATCH_MP MODULE_SMUL (el 0 ths))
                (CONJ (el 1 ths) (el 2 ths)))) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [USE_THEN "sg" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:X` THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tin") (LABEL_TAC "tz")) THEN
    SUBGOAL_THEN `ring_mul Tr t ((xf:P->X) y) = ring_0 Tr`
    (LABEL_TAC "pz") THENL
     [USE_THEN "jinj" MATCH_MP_TAC THEN CONJ_TAC THENL
       [MLCM_USE ["tin"; "fin"] (fun ths ->
          ACCEPT_TAC(MATCH_MP RING_MUL (end_itlist CONJ ths)));
        ALL_TAC] THEN
      X_GEN_TAC `k:num` THEN DISCH_THEN(LABEL_TAC "klt") THEN
      MLCM_USE ["pts"; "klt"; "tin"; "fin"] (fun ths ->
        let kch = el 1 (CONJUNCTS(MATCH_MP (el 0 ths) (el 1 ths))) in
        let cin th = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ kch th) in
        SUBST1_TAC(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL kch)
                            (CONJ (el 2 ths) (el 3 ths))) THEN
        LABEL_TAC "kt" (cin (el 2 ths)) THEN
        LABEL_TAC "kf" (cin (el 3 ths))) THEN
      ASM_CASES_TAC `k:num = i` THENL
       [POP_ASSUM SUBST_ALL_TAC THEN USE_THEN "tz" SUBST1_TAC THEN
        MATCH_MP_TAC RING_MUL_LZERO THEN USE_THEN "kf" ACCEPT_TAC;
        POP_ASSUM(LABEL_TAC "kne") THEN
        MLCM_USE ["fz"; "klt"; "kne"] (fun ths ->
          SUBST1_TAC(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
        MATCH_MP_TAC RING_MUL_RZERO THEN USE_THEN "kt" ACCEPT_TAC];
      ALL_TAC] THEN
    MLCM_USE ["mt"; "tin"; "fin"; "gin"; "pz"] (fun ths ->
      let mul = MATCH_MP (MATCH_MP MODULE_MUL_SMUL (el 0 ths))
                  (CONJ (el 1 ths) (CONJ (el 2 ths) (el 3 ths))) in
      let z0 = MATCH_MP (MATCH_MP MODULE_0_SMUL (el 0 ths)) (el 3 ths) in
      ACCEPT_TAC(TRANS (SYM(SUBS[el 4 ths] mul)) z0));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y1 y2:P. y1 IN ring_carrier (Ap (i:num)) /\ y2 IN ring_carrier (Ap i)
              ==> (s:X->M->M) ((xf:P->X) (ring_add (Ap i) y1 y2)) g0 =
                  group_mul G (s (xf y1) g0) (s (xf y2) g0)`
  (LABEL_TAC "h2") THENL
   [MAP_EVERY X_GEN_TAC [`y1:P`; `y2:P`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "y1in") (LABEL_TAC "y2in")) THEN
    MLCM_USE ["xfs"; "y1in"; "y2in"] (fun ths ->
      MLCM_LABELS ["f1in"; "f1v"; "f1z"] (MATCH_MP (el 0 ths) (el 1 ths)) THEN
      MLCM_LABELS ["f2in"; "f2v"; "f2z"] (MATCH_MP (el 0 ths) (el 2 ths)))
    THEN
    SUBGOAL_THEN
     `ring_add Tr ((xf:P->X) y1) (xf y2) =
      xf (ring_add (Ap (i:num)) y1 y2)`
    (SUBST1_TAC o SYM) THENL
     [USE_THEN "uniq" MATCH_MP_TAC THEN
      MLCM_USE ["f1in"; "f2in"; "y1in"; "y2in"; "ich"; "ih"; "ain"]
       (fun ths ->
        let hain = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                    (CONJ (el 5 ths) (el 6 ths)) in
        CONJ_TAC THENL
         [ACCEPT_TAC(MATCH_MP RING_ADD (CONJ (el 0 ths) (el 1 ths)));
          ALL_TAC] THEN
        CONJ_TAC THENL
         [ACCEPT_TAC(MATCH_MP RING_ADD (CONJ (el 2 ths) (el 3 ths)));
          ALL_TAC] THEN
        CONJ_TAC THENL
         [SUBST1_TAC(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_ADD (el 4 ths))
                              (CONJ (el 0 ths) (el 1 ths))) THEN
          USE_THEN "f1v" SUBST1_TAC THEN USE_THEN "f2v" SUBST1_TAC THEN
          ACCEPT_TAC(SYM(MATCH_MP RING_ADD_LDISTRIB
            (CONJ hain (CONJ (el 2 ths) (el 3 ths)))));
          ALL_TAC]) THEN
      X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jc") THEN
      MLCM_USE ["pts"; "jc"; "f1in"; "f2in"; "f1z"; "f2z"] (fun ths ->
        let jch = el 1 (CONJUNCTS(MATCH_MP (el 0 ths)
                    (CONJUNCT1 (el 1 ths)))) in
        SUBST1_TAC(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_ADD jch)
                            (CONJ (el 2 ths) (el 3 ths))) THEN
        SUBST1_TAC(MATCH_MP (el 4 ths) (el 1 ths)) THEN
        SUBST1_TAC(MATCH_MP (el 5 ths) (el 1 ths))) THEN
      MATCH_MP_TAC RING_ADD_LZERO THEN REWRITE_TAC[RING_0];
      MLCM_USE ["mt"; "f1in"; "f2in"; "gin"] (fun ths ->
        ACCEPT_TAC(MATCH_MP (MATCH_MP MODULE_ADD_SMUL (el 0 ths))
          (CONJ (el 1 ths) (CONJ (el 2 ths) (el 3 ths)))))];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c y:P. c IN ring_carrier O /\ y IN ring_carrier (Ap i)
            ==> (s:X->M->M)
                 ((xf:P->X) (ring_mul (Ap i) ((hAp:num->B->P) i c) y)) g0 =
                (e:B->M->M) c (s (xf y) g0)`
  (LABEL_TAC "h3") THENL
   [MAP_EVERY X_GEN_TAC [`c:B`; `y:P`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cin") (LABEL_TAC "yin")) THEN
    MLCM_USE ["xfs"; "yin"] (fun ths ->
      MLCM_LABELS ["fin"; "fv"; "fz"] (MATCH_MP (el 0 ths) (el 1 ths))) THEN
    MLCM_USE ["hom"; "cin"; "ih"; "ain"] (fun ths ->
      LABEL_TAC "tc" (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
        (CONJ (el 0 ths) (el 1 ths))) THEN
      LABEL_TAC "hc" (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
        (CONJ (el 2 ths) (el 1 ths))) THEN
      LABEL_TAC "hain" (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
        (CONJ (el 2 ths) (el 3 ths)))) THEN
    SUBGOAL_THEN
     `ring_mul Tr ((hT:B->X) c) ((xf:P->X) y) =
      xf (ring_mul (Ap i) ((hAp:num->B->P) i c) y)`
    (SUBST1_TAC o SYM) THENL
     [ALL_TAC;
      MLCM_USE ["mt"; "tc"; "fin"; "gin"; "cmp"; "cin"] (fun ths ->
        let mul = MATCH_MP (MATCH_MP MODULE_MUL_SMUL (el 0 ths))
                    (CONJ (el 1 ths) (CONJ (el 2 ths) (el 3 ths))) in
        let sg = MATCH_MP (MATCH_MP MODULE_SMUL (el 0 ths))
                          (CONJ (el 2 ths) (el 3 ths)) in
        ACCEPT_TAC(TRANS mul (MATCH_MP (el 4 ths) (CONJ (el 5 ths) sg))))]
    THEN
    USE_THEN "uniq" MATCH_MP_TAC THEN
    MLCM_USE ["tc"; "fin"; "hc"; "yin"; "ich"; "istr"; "cin"; "hain"]
     (fun ths ->
      CONJ_TAC THENL
       [ACCEPT_TAC(MATCH_MP RING_MUL (CONJ (el 0 ths) (el 1 ths)));
        ALL_TAC] THEN
      CONJ_TAC THENL
       [ACCEPT_TAC(MATCH_MP RING_MUL (CONJ (el 2 ths) (el 3 ths)));
        ALL_TAC] THEN
      CONJ_TAC THENL
       [SUBST1_TAC(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL (el 4 ths))
                            (CONJ (el 0 ths) (el 1 ths))) THEN
        SUBST1_TAC(MATCH_MP (el 5 ths) (el 6 ths)) THEN
        USE_THEN "fv" SUBST1_TAC THEN
        ACCEPT_TAC(MATCH_MP MLCK_RING_ID2
          (CONJ (el 2 ths) (CONJ (el 7 ths) (el 3 ths))));
        ALL_TAC]) THEN
    X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jc") THEN
    MLCM_USE ["pts"; "jc"; "tc"; "fin"; "fz"] (fun ths ->
      let jch = el 1 (CONJUNCTS(MATCH_MP (el 0 ths)
                  (CONJUNCT1 (el 1 ths)))) in
      SUBST1_TAC(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL jch)
                          (CONJ (el 2 ths) (el 3 ths))) THEN
      SUBST1_TAC(MATCH_MP (el 4 ths) (el 1 ths)) THEN
      MATCH_MP_TAC RING_MUL_RZERO THEN
      ACCEPT_TAC(MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
        (CONJ jch (el 2 ths))));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:P. y IN ring_carrier (Ap (i:num)) /\
          (s:X->M->M) ((xf:P->X) y) g0 = group_id G
          ==> y = ring_0 (Ap i)`
  (LABEL_TAC "h4") THENL
   [X_GEN_TAC `y:P` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yin") (LABEL_TAC "sz")) THEN
    MLCM_USE ["xfs"; "yin"] (fun ths ->
      MLCM_LABELS ["fin"; "fv"; "fz"] (MATCH_MP (el 0 ths) (el 1 ths))) THEN
    MLCM_USE ["g0k"; "fin"; "sz"; "fv"; "idom"; "ih"; "ain"; "yin"; "hanz"]
     (fun ths ->
      let cz = MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)) in
      let hain = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                  (CONJ (el 5 ths) (el 6 ths)) in
      let iff = MATCH_MP INTEGRAL_DOMAIN_MUL_EQ_0
                 (CONJ (el 4 ths) (CONJ hain (el 7 ths))) in
      MP_TAC(EQ_MP iff (TRANS (SYM (el 3 ths)) cz)) THEN
      REWRITE_TAC[el 8 ths]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:B ring`; `Tr:X ring`; `hT:B->X`; `G:M group`; `e:B->M->M`;
    `s:X->M->M`;
    `ring_kernel (Tr:X ring,(Ap:num->P ring) i) ((chp:num->X->P) i)`]
   MLPR_KERNEL_PART_SUBMODULE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "hom" ACCEPT_TAC; USE_THEN "mo" ACCEPT_TAC;
      USE_THEN "mt" ACCEPT_TAC; USE_THEN "cmp" ACCEPT_TAC;
      REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "psub")] THEN
  USE_THEN "psub" (LABEL_TAC "pcar" o
    MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP o
    MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  USE_THEN "psub" (fun ps ->
    MP_TAC(ISPECL
     [`O:B ring`;
      `algebra_module (O:B ring,(Ap:num->P ring) i) ((hAp:num->B->P) i)`;
      mk_pair(mk_comb(mk_comb(`subgroup_generated:M group->(M->bool)->M group`,
                              `G:M group`),rand(concl ps)),`e:B->M->M`);
      `\y:P. (s:X->M->M) ((xf:P->X) y) g0`]
     MLPR_MODULE_DIMENSION_MONO_LE)) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [USE_THEN "pid" ACCEPT_TAC;
    USE_THEN "ih" (ACCEPT_TAC o MATCH_MP MODULE_ALGEBRA_MODULE);
    MLCM_USE ["mo"; "psub"] (fun ths ->
      ACCEPT_TAC(MATCH_MP MODULE_SUBMODULE (end_itlist CONJ ths)));
    USE_THEN "ffa" ACCEPT_TAC;
    MLCM_USE ["pid"; "mo"; "ffg"; "psub"] (fun ths ->
      ACCEPT_TAC(MATCH_MP MLPR_SUBMODULE_FINITE_FREE (end_itlist CONJ ths)));
    ALL_TAC] THEN
  MATCH_MP_TAC MLPR_MODULE_MONOMORPHISM_KERNEL THEN CONJ_TAC THENL
   [REWRITE_TAC[algebra_module; module_homomorphism; GROUP_HOMOMORPHISM;
                RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE;
                CONJUNCT2 SUBGROUP_GENERATED] THEN
    USE_THEN "pcar" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "h1" ACCEPT_TAC; USE_THEN "h2" ACCEPT_TAC;
      USE_THEN "h3" ACCEPT_TAC];
    REWRITE_TAC[ALGEBRA_MODULE; FST; RING_ADDITIVE_GROUP;
                CONJUNCT2 SUBGROUP_GENERATED] THEN
    USE_THEN "h4" ACCEPT_TAC]);;

(* THE RANK OF A SUBMODULE AGAINST A SECOND MODULE. O a discrete valuation   *)
(* ring with finite residue field, Tr with points chp i : Tr -> Ap i into    *)
(* discrete valuation rings of characteristic 0 finite over O, jointly       *)
(* injective, with a conductor (the three clauses of the points in           *)
(* MLCM_RANK_H1). (G,e) a finite free module over O without torsion, with a  *)
(* compatible action s of Tr, whose part at every point i has rank           *)
(* rank (Ap i) * dm. sa a submodule of G stable under Tr; (H,e2) a second    *)
(* finite free module over O with a compatible action s2 of Tr and an        *)
(* element g0 such that every element of Tr that kills g0 kills sa. Then     *)
(* rank sa <= dm * rank H. (For sa a module over a quotient H of Tr through  *)
(* which Tr acts on it, with g0 = 1: the rank of the module is at most dm    *)
(* times the rank of the ring.)                                              *)

let mlck_rank_le_gen_tm =
 `!(O:B ring) (kf:K ring) (pl:B->K) (Tr:X ring) (hT:B->X) n
   (Ap:num->P ring) hAp chp dm (G:M group) (e:B->M->M) (s:X->M->M) sa
   (H:Y group) (e2:B->Y->Y) (s2:X->Y->Y) g0.
     residue_map (O,kf) pl /\ DVR O /\ FINITE(ring_carrier kf) /\
     ring_homomorphism(O,Tr) hT /\
     (!i. i < n
          ==> DVR(Ap i) /\
              (?mp. maximal_ideal (Ap i) mp /\
                    adically_complete (Ap i) mp /\
                    FINITE(ring_carrier(quotient_ring (Ap i) mp))) /\
              ring_char(Ap i) = 0 /\
              ring_homomorphism(O,Ap i) (hAp i) /\
              finite_algebra (O,Ap i) (hAp i) /\
              (!c. c IN ring_carrier O /\ ring_unit (Ap i) (hAp i c)
                   ==> ring_unit O c) /\
              ring_homomorphism(Tr,Ap i) (chp i) /\
              (!c. c IN ring_carrier O ==> chp i (hT c) = hAp i c) /\
              (!x. x IN ring_carrier Tr /\ ring_unit (Ap i) (chp i x)
                   ==> ring_unit Tr x)) /\
     (!x. x IN ring_carrier Tr /\
          (!i. i < n ==> chp i x = ring_0 (Ap i))
          ==> x = ring_0 Tr) /\
     (?a. a IN ring_carrier O /\ ~(a = ring_0 O) /\
          !y. (!i. i < n ==> y i IN ring_carrier (Ap i))
              ==> ?x. x IN ring_carrier Tr /\
                      !i. i < n
                          ==> chp i x =
                              ring_mul (Ap i) (hAp i a) (y i)) /\
     module O (G,e) /\ finite_free_module O (G,e) /\ module Tr (G,s) /\
     (!c y. c IN ring_carrier O /\ y IN group_carrier G
            ==> s (hT c) y = e c y) /\
     module_torsion O (G,e) = {group_id G} /\
     (!i. i < n
          ==> module_dimension O
               (subgroup_generated G
                 {y | y IN group_carrier G /\
                      !t. t IN ring_kernel (Tr,Ap i) (chp i)
                          ==> s t y = group_id G},
                e) =
              module_dimension O (algebra_module (O,Ap i) (hAp i)) * dm) /\
     submodule O (G,e) sa /\
     (!x y. x IN ring_carrier Tr /\ y IN sa ==> s x y IN sa) /\
     module O (H,e2) /\ finite_free_module O (H,e2) /\ module Tr (H,s2) /\
     (!c y. c IN ring_carrier O /\ y IN group_carrier H
            ==> s2 (hT c) y = e2 c y) /\
     g0 IN group_carrier H /\
     (!x y. x IN ring_carrier Tr /\ s2 x g0 = group_id H /\ y IN sa
            ==> s x y = group_id G)
     ==> module_dimension O (subgroup_generated G sa,e) <=
         dm * module_dimension O (H,e2)`;;

let MLCK_RANK_LE_GEN = prove
 (mlck_rank_le_gen_tm,
  REPEAT GEN_TAC THEN
  INTRO_TAC ("res dvr fin hom pts9 jinj cnd mo ffg mt cmp tf gpt sub stb " ^
             "mo2 ffh mt2 cmp2 gin g0k") THEN
  SUBGOAL_THEN `PID (O:B ring) /\ integral_domain O`
  (CONJUNCTS_THEN2 (LABEL_TAC "pid") (LABEL_TAC "odom")) THENL
   [USE_THEN "dvr" MP_TAC THEN REWRITE_TAC[DVR] THEN
    MESON_TAC[PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 (O:B ring) = ring_0 O)` (LABEL_TAC "o10") THENL
   [USE_THEN "odom" MP_TAC THEN SIMP_TAC[integral_domain]; ALL_TAC] THEN
  USE_THEN "cnd" (X_CHOOSE_THEN `a:B` (MLCM_LABELS ["ain"; "anz"; "cond"]))
  THEN
  SUBGOAL_THEN
   `!k. k < n
        ==> ring_homomorphism ((O:B ring),(Ap:num->P ring) k) (hAp k) /\
            ring_homomorphism ((Tr:X ring),Ap k) (chp k) /\
            (!c. c IN ring_carrier O ==> chp k ((hT:B->X) c) = hAp k c)`
  (LABEL_TAC "pts") THENL
   [X_GEN_TAC `k:num` THEN DISCH_THEN(fun kl -> USE_THEN "pts9" (fun th ->
      let ps = CONJUNCTS(MATCH_MP th kl) in
      ACCEPT_TAC(CONJ (el 3 ps) (CONJ (el 6 ps) (el 7 ps)))));
    ALL_TAC] THEN
  USE_THEN "sub" (LABEL_TAC "sgr" o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  USE_THEN "sgr" (LABEL_TAC "scar" o
    MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  USE_THEN "sub" (LABEL_TAC "ssub" o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  MLCM_USE ["mo"; "sub"] (fun ths -> LABEL_TAC "amo"
    (MATCH_MP MODULE_SUBMODULE (end_itlist CONJ ths))) THEN
  MLCM_USE ["pid"; "mo"; "ffg"; "sub"] (fun ths -> LABEL_TAC "affg"
    (MATCH_MP MLPR_SUBMODULE_FINITE_FREE (end_itlist CONJ ths))) THEN
  SUBGOAL_THEN
   `module (Tr:X ring) (subgroup_generated (G:M group) sa,(s:X->M->M))`
  (LABEL_TAC "amt") THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN
    CONJ_TAC THENL [USE_THEN "mt" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[submodule] THEN
    CONJ_TAC THENL [USE_THEN "sgr" ACCEPT_TAC; USE_THEN "stb" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c y. c IN ring_carrier (O:B ring) /\
          y IN group_carrier (subgroup_generated (G:M group) sa)
          ==> (s:X->M->M) ((hT:B->X) c) y = (e:B->M->M) c y`
  (LABEL_TAC "acmp") THENL
   [USE_THEN "scar" SUBST1_TAC THEN MAP_EVERY X_GEN_TAC [`c:B`; `y:M`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cin") (LABEL_TAC "ys")) THEN
    MLCM_USE ["cmp"; "cin"; "ssub"; "ys"] (fun ths -> ACCEPT_TAC
     (MATCH_MP (el 0 ths)
       (CONJ (el 1 ths) (MATCH_MP (el 2 ths) (el 3 ths)))));
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:B ring`; `Tr:X ring`; `hT:B->X`; `n:num`; `Ap:num->P ring`;
    `hAp:num->B->P`; `chp:num->X->P`; `a:B`;
    `subgroup_generated (G:M group) sa`; `e:B->M->M`; `s:X->M->M`]
   MLPR_POINTS_DECOMPOSITION) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "d1")] THEN
  MP_TAC(ISPECL
   [`O:B ring`; `Tr:X ring`; `hT:B->X`; `n:num`; `Ap:num->P ring`;
    `hAp:num->B->P`; `chp:num->X->P`; `a:B`; `H:Y group`; `e2:B->Y->Y`;
    `s2:X->Y->Y`] MLPR_POINTS_DECOMPOSITION) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "d2")] THEN
  USE_THEN "d1" SUBST1_TAC THEN USE_THEN "d2" SUBST1_TAC THEN
  REWRITE_TAC[GSYM NSUM_LMUL] THEN MATCH_MP_TAC NSUM_LE THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "ilt") THEN
  MLCM_USE ["pts9"; "ilt"] (fun ths ->
    MLCM_LABELS
     ["i_dvr"; "i_max"; "i_ch0"; "i_hom"; "i_fin"; "i_un"; "i_chom";
      "i_cstr"; "i_cun"] (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MP_TAC(ISPECL
   [`O:B ring`; `Tr:X ring`; `hT:B->X`; `subgroup_generated (G:M group) sa`;
    `e:B->M->M`; `s:X->M->M`;
    `ring_kernel (Tr:X ring,(Ap:num->P ring) i) ((chp:num->X->P) i)`]
   MLPR_KERNEL_PART_SUBMODULE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "hom" ACCEPT_TAC; USE_THEN "amo" ACCEPT_TAC;
      USE_THEN "amt" ACCEPT_TAC; USE_THEN "acmp" ACCEPT_TAC;
      REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "pas")] THEN
  MP_TAC(ISPECL
   [`O:B ring`; `Tr:X ring`; `hT:B->X`; `G:M group`; `e:B->M->M`;
    `s:X->M->M`;
    `ring_kernel (Tr:X ring,(Ap:num->P ring) i) ((chp:num->X->P) i)`]
   MLPR_KERNEL_PART_SUBMODULE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "hom" ACCEPT_TAC; USE_THEN "mo" ACCEPT_TAC;
      USE_THEN "mt" ACCEPT_TAC; USE_THEN "cmp" ACCEPT_TAC;
      REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "pgs")] THEN
  USE_THEN "pas" (fun th -> ASM_CASES_TAC (mk_eq(rand(concl th),
    `{group_id (subgroup_generated (G:M group) sa)}`))) THENL
   [POP_ASSUM SUBST1_TAC THEN
    MLCM_USE ["o10"; "amo"] (fun ths -> REWRITE_TAC
     [MATCH_MP MLCRP_TRIVIAL_MODULE_DIMENSION (end_itlist CONJ ths); LE_0]);
    POP_ASSUM(LABEL_TAC "pne")] THEN
  MP_TAC(ISPECL
   [`Tr:X ring`; `subgroup_generated (G:M group) sa`; `s:X->M->M`;
    `ring_kernel (Tr:X ring,(Ap:num->P ring) i) ((chp:num->X->P) i)`]
   MLCI_PART_NONZERO_ELEMENT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "amt" ACCEPT_TAC;
      REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      USE_THEN "pne" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:M` (MLCM_LABELS ["wsa0"; "wk0"; "wnz0"])) THEN
  MLCM_USE ["scar"; "wsa0"; "wk0"; "wnz0"] (fun ths ->
    let nrm = REWRITE_RULE[el 0 ths; CONJUNCT2 SUBGROUP_GENERATED] in
    LABEL_TAC "wsa" (nrm (el 1 ths)) THEN LABEL_TAC "wk" (nrm (el 2 ths)) THEN
    LABEL_TAC "wnz" (nrm (el 3 ths))) THEN
  MLCM_USE ["ssub"; "wsa"] (fun ths ->
    LABEL_TAC "wg" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  SUBGOAL_THEN `integral_domain ((Ap:num->P ring) i)` (LABEL_TAC "idom")
  THENL
   [USE_THEN "i_dvr" MP_TAC THEN REWRITE_TAC[DVR] THEN
    MESON_TAC[PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier (O:B ring) /\
        (hAp:num->B->P) i c = ring_0 (Ap i)
        ==> c = ring_0 O`
  (LABEL_TAC "hinj") THENL
   [X_GEN_TAC `c:B` THEN STRIP_TAC THEN
    MATCH_MP_TAC MLPR_RESIDUE_CHAR_ZERO_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC
     [`kf:K ring`; `pl:B->K`; `(Ap:num->P ring) i`; `(hAp:num->B->P) i`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((hAp:num->B->P) i a = ring_0 (Ap i))` (LABEL_TAC "hanz")
  THENL
   [DISCH_TAC THEN USE_THEN "anz" MP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "hinj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_free_module (O:B ring)
      (algebra_module (O,(Ap:num->P ring) i) (hAp i))`
  (LABEL_TAC "ffa") THENL
   [MATCH_MP_TAC MLPR_FINITE_ALGEBRA_FINITE_FREE THEN
    CONJ_TAC THENL [USE_THEN "pid" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "i_fin" ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c:B`; `x:P`] THEN
    DISCH_THEN(MLCM_LABELS ["cin"; "xin"; "cx"]) THEN
    MLCM_USE ["idom"; "i_hom"; "cin"; "xin"; "cx"; "hinj"] (fun ths ->
      let hc = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                (CONJ (el 1 ths) (el 2 ths)) in
      let dj = EQ_MP (MATCH_MP INTEGRAL_DOMAIN_MUL_EQ_0
                 (CONJ (el 0 ths) (CONJ hc (el 3 ths)))) (el 4 ths) in
      DISJ_CASES_THEN2
       (fun th -> DISJ1_TAC THEN
                  ACCEPT_TAC(MATCH_MP (el 5 ths) (CONJ (el 2 ths) th)))
       (fun th -> DISJ2_TAC THEN ACCEPT_TAC th) dj);
    ALL_TAC] THEN
  MLCM_USE ["dvr"; "i_dvr"; "i_hom"; "hinj"; "i_un"] (fun ths ->
    LABEL_TAC "dvd" (MATCH_MP MLDP_DVR_DIVIDES_SCALAR (end_itlist CONJ ths)))
  THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (Tr:X ring) /\ (s2:X->Y->Y) x g0 = group_id H
        ==> (chp:num->X->P) i x = ring_0 (Ap i)`
  (LABEL_TAC "gk") THENL
   [X_GEN_TAC `x:X` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xin") (LABEL_TAC "xg")) THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_THEN(LABEL_TAC "xnz") THEN
    USE_THEN "wnz" MP_TAC THEN REWRITE_TAC[] THEN
    MLCM_USE ["g0k"; "xin"; "xg"; "wsa"] (fun ths -> LABEL_TAC "xw"
      (MATCH_MP (el 0 ths) (CONJ (el 1 ths) (CONJ (el 2 ths) (el 3 ths)))))
    THEN
    MP_TAC(ISPECL
     [`O:B ring`; `Tr:X ring`; `hT:B->X`; `n:num`; `Ap:num->P ring`;
      `hAp:num->B->P`; `chp:num->X->P`; `a:B`; `i:num`; `G:M group`;
      `e:B->M->M`; `s:X->M->M`; `x:X`; `w:M`] MLCK_POINT_TORSION_FREE) THEN
    ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:B ring`; `Tr:X ring`; `hT:B->X`; `n:num`; `Ap:num->P ring`;
    `hAp:num->B->P`; `chp:num->X->P`; `a:B`; `i:num`; `H:Y group`;
    `e2:B->Y->Y`; `s2:X->Y->Y`; `g0:Y`] MLCK_POINT_PART_RANK_GE) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "le2")] THEN
  USE_THEN "pas" (fun pa -> USE_THEN "pgs" (fun pg ->
    let sgm = `subgroup_generated:M group->(M->bool)->M group` in
    let m1 = mk_pair(mk_comb(mk_comb(sgm,
               `subgroup_generated (G:M group) sa`),rand(concl pa)),
               `e:B->M->M`)
    and m2 = mk_pair(mk_comb(mk_comb(sgm,`G:M group`),rand(concl pg)),
               `e:B->M->M`) in
    MP_TAC(ISPECL [`O:B ring`; m1; m2; `\x:M. x`]
      MLPR_MODULE_DIMENSION_MONO_LE))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "pid" ACCEPT_TAC;
      MLCM_USE ["amo"; "pas"] (fun ths ->
        ACCEPT_TAC(MATCH_MP MODULE_SUBMODULE (end_itlist CONJ ths)));
      MLCM_USE ["mo"; "pgs"] (fun ths ->
        ACCEPT_TAC(MATCH_MP MODULE_SUBMODULE (end_itlist CONJ ths)));
      MLCM_USE ["pid"; "amo"; "affg"; "pas"] (fun ths -> ACCEPT_TAC
       (MATCH_MP MLPR_SUBMODULE_FINITE_FREE (end_itlist CONJ ths)));
      MLCM_USE ["pid"; "mo"; "ffg"; "pgs"] (fun ths -> ACCEPT_TAC
       (MATCH_MP MLPR_SUBMODULE_FINITE_FREE (end_itlist CONJ ths)));
      MATCH_MP_TAC MLPR_MODULE_MONOMORPHISM_KERNEL THEN CONJ_TAC THENL
       [MLCM_USE ["pas"; "pgs"] (fun ths ->
          let car th = MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
                        (MATCH_MP SUBMODULE_IMP_SUBGROUP th) in
          REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; SUBSET;
                      FORALL_IN_IMAGE; car (el 0 ths); car (el 1 ths)]) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
        USE_THEN "scar" (fun th ->
          REWRITE_TAC[th; CONJUNCT2 SUBGROUP_GENERATED]) THEN
        X_GEN_TAC `y:M` THEN
        DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ys") (LABEL_TAC "yk")) THEN
        CONJ_TAC THENL
         [MLCM_USE ["ssub"; "ys"] (fun ths ->
            ACCEPT_TAC(MATCH_MP (el 0 ths) (el 1 ths)));
          USE_THEN "yk" ACCEPT_TAC];
        REWRITE_TAC[FST; CONJUNCT2 SUBGROUP_GENERATED] THEN SIMP_TAC[]]];
    DISCH_THEN(LABEL_TAC "le1")] THEN
  MLCM_USE ["gpt"; "ilt"; "le1"; "le2"] (fun ths ->
    let gi = MATCH_MP (el 0 ths) (el 1 ths) in
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC (rand(concl gi)) THEN
    CONJ_TAC THENL
     [ACCEPT_TAC(SUBS[gi] (el 2 ths));
      GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN
      REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
      ACCEPT_TAC(el 3 ths)]));;

(* A homomorphism f' of r that kills the kernel of an epimorphism f of r     *)
(* onto s factors through s: b |-> f' (an element of r over b).              *)

let MLCK_EPIMORPHISM_FACTOR = prove
 (`!(r:A ring) (s:B ring) (t:C ring) f f'.
        ring_epimorphism (r,s) f /\ ring_homomorphism (r,t) f' /\
        (!a. a IN ring_carrier r /\ f a = ring_0 s ==> f' a = ring_0 t)
        ==> ring_homomorphism (s,t)
              (\b. f' (@a. a IN ring_carrier r /\ f a = b)) /\
            (!a. a IN ring_carrier r
                 ==> f' (@a'. a' IN ring_carrier r /\ f a' = f a) = f' a)`,
  REPEAT GEN_TAC THEN INTRO_TAC "epi fh ker" THEN
  USE_THEN "epi" (LABEL_TAC "eh" o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r
        ==> (f':A->C) (@a'. a' IN ring_carrier r /\ (f:A->B) a' = f a) =
            f' a`
  (LABEL_TAC "fac") THENL
   [X_GEN_TAC `a:A` THEN DISCH_THEN(LABEL_TAC "ain") THEN
    SUBGOAL_THEN
     `(@a'. a' IN ring_carrier r /\ (f:A->B) a' = f a) IN ring_carrier r /\
      f (@a'. a' IN ring_carrier r /\ f a' = f a) = f (a:A)`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `a:A` THEN
      USE_THEN "ain" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    SPEC_TAC(`@a'. a' IN ring_carrier r /\ (f:A->B) a' = f (a:A)`,`b:A`) THEN
    X_GEN_TAC `b:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bin") (LABEL_TAC "beq")) THEN
    MLCM_USE ["fh"; "bin"; "ain"] (fun ths ->
      let hin th = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                    (CONJ (el 0 ths) th) in
      MP_TAC(MATCH_MP RING_SUB_EQ_0 (CONJ (hin (el 1 ths)) (hin (el 2 ths))))
      THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBST1_TAC(SYM(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB (el 0 ths))
                              (CONJ (el 1 ths) (el 2 ths))))) THEN
    USE_THEN "ker" MATCH_MP_TAC THEN
    MLCM_USE ["eh"; "bin"; "ain"; "beq"] (fun ths ->
      let sub = MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB (el 0 ths))
                         (CONJ (el 1 ths) (el 2 ths)) in
      let fa = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                (CONJ (el 0 ths) (el 2 ths)) in
      ACCEPT_TAC(CONJ (MATCH_MP RING_SUB (CONJ (el 1 ths) (el 2 ths)))
                      (TRANS (SUBS[el 3 ths] sub)
                             (MATCH_MP RING_SUB_REFL fa))));
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "fac" ACCEPT_TAC] THEN
  MATCH_MP_TAC MLCL_RING_HOMOMORPHISM_FACTOR THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `f:A->B`; `f':A->C`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "epi" ACCEPT_TAC; USE_THEN "fh" ACCEPT_TAC;
    USE_THEN "fac" ACCEPT_TAC]);;

(* ========================================================================= *)
(* 2. THE PART OF Mo AT A POINT OF ITS IMAGE RING. The points of Ti are      *)
(* those of MLCL_IMAGE_POINTS: chq m : Ti -> pa (f m), m < n1. At every one  *)
(* of them the part of the corner killed by the kernel of the point has rank *)
(* 2 * rank (pa (f m)) (MLCK_RANK_H1_POINT on the hypotheses that the proof  *)
(* of ML_T1_CORNER_RANK_LN establishes), and so has the part of Mo           *)
(* (transport along e).                                                      *)
(* ========================================================================= *)

let mlck_s_ker = "(ring_kernel (Ti,pa ((f:num->num) m)) (chq m))";;
let mlck_s_kill act x gid =
  "(!t. t IN " ^ mlck_s_ker ^ " ==> " ^ act ^ " t " ^ x ^ " = group_id " ^
  gid ^ ")";;
let mlck_s_pm =
  "{x | " ^ mlct_s_in "x" ^ " /\\ " ^ mlck_s_kill "eI" "x" mlcm_s_mo ^ "}";;
let mlck_s_rm =
  "(module_dimension O (algebra_module (O,pa ((f:num->num) m)) (ha (f m))))";;

(* The points of Ti ("q0" to "q3", "qfac"), the hypotheses of the rank       *)
(* statement at Tr = Ti, and its conclusion at every point ("cpt"); e as a   *)
(* homomorphism into H^1 ("ehomH"), H^1 as a module ("h1mOp").               *)
let mlck_corner_tac : tactic =
  mlcl_r_tac_2 THEN mlcl_r_tac_3 THEN
  mlcl_r_inst_tac (fun inst cs ->
    SUBGOAL_THEN (el 18 cs) ASSUME_TAC THENL
     [mlcl_r_point_tac; ALL_TAC]) THEN
  MLCM_CTX_TAC mlcl_r_args (fun ts ->
    MP_TAC(REWRITE_RULE[IN_ELIM_THM]
      (BETA_RULE(ISPECL ts MLCK_RANK_H1_POINT)))) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "cpt")] THEN
  MLCM_CTX_TAC
   ["module_homomorphism O ((" ^ mlcm_s_mo ^ "," ^ mlcl_s_sti ^ "),FST " ^
    mlcm_s_h1 "O" ^ ",SND " ^ mlcm_s_h1 "O" ^ ") e";
    "module O (FST " ^ mlcm_s_h1 "O" ^ ",SND " ^ mlcm_s_h1 "O" ^ ")"]
   (fun ts ->
    SUBGOAL_THEN (el 0 ts) (LABEL_TAC "ehomH") THENL
     [MLCM_USE ["eisoI"] (fun ths ->
        MP_TAC(CONJUNCT1(REWRITE_RULE[module_isomorphism] (hd ths)))) THEN
      REWRITE_TAC[module_homomorphism;
                  GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ_GEN] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 1 ts) (LABEL_TAC "h1mOp") THENL
     [REWRITE_TAC[PAIR] THEN USE_THEN "h1mO" ACCEPT_TAC; ALL_TAC]) THEN
  USE_THEN "ffMI" (ASSUME_TAC o REWRITE_RULE[finite_free_module]);;

(* At every point m of Ti the part of Mo killed by the kernel of the point   *)
(* has rank rank (pa (f m)) * 2 ("mpt"): it is carried by e onto the part of *)
(* the corner (as in the proof of ML_T1_CORNER_RANK_LN at a point over O).   *)
let mlck_part_tac : tactic =
  let yv = `y:int^2^2->R` in
  MLCM_CTX_TAC
   ["!m. m < n1 ==> module_dimension O (subgroup_generated " ^ mlcm_s_mo ^
    " " ^ mlck_s_pm ^ "," ^ mlcl_s_sti ^ ") = " ^ mlck_s_rm ^ " * 2"]
   (fun ts -> SUBGOAL_THEN (hd ts) (LABEL_TAC "mpt")) THENL
   [ALL_TAC; ALL_TAC] THENL
   [X_GEN_TAC `m:num` THEN DISCH_THEN(LABEL_TAC "mlt") THEN
    MLCM_USE ["cpt"; "mlt"] (fun ths ->
      LABEL_TAC "c2p" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
    MLCM_CTX_TAC
     ["O"; "Ti"; mlcl_s_hti; mlcm_s_mo; mlcl_s_sti; "eI"; mlck_s_ker]
     (fun ts -> MP_TAC(ISPECL ts MLPR_KERNEL_PART_SUBMODULE)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "hihom" ACCEPT_TAC; USE_THEN "momodI" ACCEPT_TAC;
        USE_THEN "imod" ACCEPT_TAC; REWRITE_TAC[];
        REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
      DISCH_THEN(LABEL_TAC "esubm")] THEN
    MLCM_CTX_TAC
     ["O"; mlcm_s_mo; mlcl_s_sti; "FST " ^ mlcm_s_h1 "O";
      "SND " ^ mlcm_s_h1 "O"; "e"] (fun ts ->
      USE_THEN "esubm" (fun es ->
        MP_TAC(ISPECL (ts @ [rand(concl es)]) MLCM_DIMENSION_TRANSPORT)))
    THEN
    ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "dimE")] THEN
    MLCM_CTX_TAC ["e"] (fun ts ->
      USE_THEN "esubm" (fun es -> USE_THEN "c2p" (fun c2 ->
        let k_tm = rand(lhand(rand(lhand(concl c2)))) in
        let im = mk_icomb(mk_icomb(`IMAGE:(A->B)->(A->bool)->B->bool`,hd ts),
                          rand(concl es)) in
        SUBGOAL_THEN (mk_eq(im,k_tm)) (LABEL_TAC "imE")))) THENL
     [ALL_TAC;
      USE_THEN "dimE" (SUBST1_TAC o SYM) THEN USE_THEN "imE" SUBST1_TAC THEN
      USE_THEN "c2p" ACCEPT_TAC] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC yv THEN
    GEN_REWRITE_TAC LAND_CONV [IN_IMAGE] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_THEN(fun th ->
        let v = fst(dest_exists(concl th)) in
        X_CHOOSE_THEN (mk_var("xm",type_of v))
         (CONJUNCTS_THEN2 SUBST1_TAC
           (CONJUNCTS_THEN2 (LABEL_TAC "xin") (LABEL_TAC "xk"))) th) THEN
      CONJ_TAC THENL
       [USE_THEN "ein" MATCH_MP_TAC THEN USE_THEN "xin" ACCEPT_TAC;
        ALL_TAC] THEN
      MLCM_USE ["eie"; "xin"] (fun ths ->
        REWRITE_TAC[MATCH_MP (el 0 ths) (el 1 ths)]) THEN
      GEN_TAC THEN DISCH_TAC THEN
      USE_THEN "xk" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
      USE_THEN "eid" ACCEPT_TAC;
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yin") (LABEL_TAC "yk")) THEN
      MLCM_CTX_TAC ["ei (y:int^2^2->R)"] (fun us -> EXISTS_TAC (hd us)) THEN
      REPEAT CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "eei" MATCH_MP_TAC THEN
        USE_THEN "yin" ACCEPT_TAC;
        USE_THEN "eiin" MATCH_MP_TAC THEN USE_THEN "yin" ACCEPT_TAC;
        GEN_TAC THEN DISCH_THEN(LABEL_TAC "tk") THEN
        USE_THEN "einj" MATCH_MP_TAC THEN REWRITE_TAC[GROUP_ID] THEN
        CONJ_TAC THENL
         [USE_THEN "imod" (fun th ->
            MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
          CONJ_TAC THENL
           [USE_THEN "tk" (MP_TAC o
              REWRITE_RULE[ring_kernel; IN_ELIM_THM]) THEN
            SIMP_TAC[];
            USE_THEN "eiin" MATCH_MP_TAC THEN USE_THEN "yin" ACCEPT_TAC];
          USE_THEN "eid" SUBST1_TAC THEN USE_THEN "yk" MATCH_MP_TAC THEN
          USE_THEN "tk" ACCEPT_TAC]]];
    ALL_TAC];;

(* ========================================================================= *)
(* 3. THE RANK OF THE CUT. TA as an algebra over O through c |-> sA (hT c)   *)
(* (finite, without torsion, hence finite free) and as a module over the     *)
(* image ring Ti of Mo through gI : Ti -> TA with gI (sT a) = sA a; then     *)
(* MLCK_RANK_LE_GEN at Tr = Ti with its points, G = Mo, sa = A, H = TA,      *)
(* g0 = 1.                                                                   *)
(* ========================================================================= *)

(* sA as a homomorphism ("sah") onto TA ("sas"); the structure map of TA     *)
(* ("htah"); gI ("gih", "gif"); TA is a finite algebra over O ("tafa").      *)
let mlck_ta_tac_1 : tactic =
  USE_THEN "ri2" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [ring_epimorphism] th) in
    LABEL_TAC "sah" (el 0 cs) THEN LABEL_TAC "sas" (el 1 cs)) THEN
  MLCM_USE ["hthom"; "sah"] (fun ths -> LABEL_TAC "htah"
    (REWRITE_RULE[o_DEF]
      (MATCH_MP RING_HOMOMORPHISM_COMPOSE (end_itlist CONJ ths)))) THEN
  MLCM_USE ["sepi"; "sah"; "kin"] (fun ths ->
    MLCM_LABELS ["gih"; "gif"]
     (MATCH_MP MLCK_EPIMORPHISM_FACTOR (end_itlist CONJ ths))) THEN
  MLCM_USE ["tfa"; "sah"; "ri2"; "htah"] (fun ths ->
    let tfa = el 0 ths in
    let pr = rand(rator(concl tfa)) in
    let inst = ISPECL
     [lhand pr; rand pr; rand(rand(rator(concl(el 1 ths))));
      rand(concl tfa); rand(concl(el 3 ths)); rand(concl(el 1 ths))]
     FINITE_ALGEBRA_EPIMORPHIC_IMAGE in
    let ah = EQT_ELIM(REWRITE_CONV[algebra_homomorphism; el 1 ths]
              (lhand(rand(lhand(concl inst))))) in
    LABEL_TAC "tafa" (MP inst (CONJ tfa (CONJ ah (el 2 ths)))));;

(* TA has no torsion over O ("tatf": A is a faithful module over TA and has  *)
(* no torsion over O), so it is finite free over O ("taff"); TA as a module  *)
(* over O ("tamo") and over Ti through gI ("tamt"), in pair form.            *)
let mlck_ta_tac_2 : tactic =
  MLCM_CTX_TAC ["O"; mlci_s_ta] (fun ts -> MLCM_USE ["htah"] (fun hs ->
    let inst = BETA_RULE(ISPECL (ts @ [rand(concl(hd hs))])
                 MLPR_FINITE_ALGEBRA_FINITE_FREE) in
    let cs = conjuncts(lhand(concl inst)) in
    SUBGOAL_THEN (el 2 cs) (LABEL_TAC "tatf") THENL
     [MLCM_CTX_TAC ["c:R"; "x IN ring_carrier " ^ mlci_s_ta] (fun us ->
        MAP_EVERY X_GEN_TAC [el 0 us; rand(rator(el 1 us))]) THEN
      DISCH_THEN(MLCM_LABELS ["cin"; "xin"; "cx0"]) THEN
      ASM_CASES_TAC `c:R = ring_0 O` THEN ASM_REWRITE_TAC[] THEN
      POP_ASSUM(LABEL_TAC "cnz") THEN
      USE_THEN "xin" MP_TAC THEN USE_THEN "sas" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(fun th ->
        let v = fst(dest_exists(concl th)) in
        X_CHOOSE_THEN (mk_var("a0",type_of v))
         (CONJUNCTS_THEN2 SUBST_ALL_TAC (LABEL_TAC "ain")) th) THEN
      MLCM_USE ["ri3"; "ain"] (fun ths ->
        REWRITE_TAC[MATCH_MP (el 0 ths) (el 1 ths)]) THEN
      REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
      USE_THEN "acar" (fun th -> REWRITE_TAC[th]) THEN
      MLCM_CTX_TAC ["m IN group_carrier " ^ mlcm_s_mo] (fun us ->
        X_GEN_TAC (rand(rator(hd us)))) THEN
      DISCH_THEN(LABEL_TAC "ma") THEN
      MLCM_USE ["odom"; "momod"; "cbas"] (fun ths ->
        let v = fst(dest_exists(concl(el 2 ths))) in
        X_CHOOSE_THEN (mk_var("sb1",type_of v)) (fun bth ->
          LABEL_TAC "tf" (MATCH_MP MODULE_BASIS_TORSION_FREE
           (CONJ (el 0 ths) (CONJ (el 1 ths) bth)))) (el 2 ths)) THEN
      MATCH_MP_TAC(SET_RULE `!s. (x:M) IN s /\ s = {a} ==> x = a`) THEN
      MLCM_USE ["tf"] (fun ths -> EXISTS_TAC (lhand(concl(hd ths)))) THEN
      CONJ_TAC THENL [ALL_TAC; USE_THEN "tf" ACCEPT_TAC] THEN
      REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN
      MLCM_USE
       ["cmod"; "hthom"; "cin"; "ain"; "amo"; "ma"; "sah"; "ri3"; "cx0";
        "acar"] (fun ths ->
        let md = el 0 ths and ain = el 3 ths in
        let mn = MATCH_MP (el 4 ths) (el 5 ths) in
        let hin = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                   (CONJ (el 1 ths) (el 2 ths)) in
        let uin = MATCH_MP (MATCH_MP MODULE_SMUL md) (CONJ ain mn) in
        let pin = MATCH_MP RING_MUL (CONJ hin ain) in
        let s0 = TRANS (MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL (el 6 ths))
                         (CONJ hin ain)) (el 8 ths) in
        let kl = REWRITE_RULE[el 9 ths; CONJUNCT2 SUBGROUP_GENERATED]
                  (EQ_MP (MATCH_MP (el 7 ths) pin) s0) in
        let klm = MATCH_MP kl (el 5 ths) in
        let ms = MATCH_MP (MATCH_MP MODULE_MUL_SMUL md)
                  (CONJ hin (CONJ ain mn)) in
        REWRITE_TAC[uin] THEN EXISTS_TAC (rand(rator(concl(el 2 ths)))) THEN
        REWRITE_TAC[el 2 ths; TRANS (SYM ms) klm]) THEN
      USE_THEN "cnz" ACCEPT_TAC;
      ALL_TAC] THEN
    MLCM_USE ["opid"; "tafa"; "tatf"; "htah"; "gih"] (fun ths ->
      let nm th = REWRITE_RULE[algebra_module] th in
      LABEL_TAC "taff" (nm (MP inst
        (CONJ (el 0 ths) (CONJ (el 1 ths) (el 2 ths))))) THEN
      LABEL_TAC "tamo" (nm (MATCH_MP MODULE_ALGEBRA_MODULE (el 3 ths))) THEN
      LABEL_TAC "tamt" (nm (MATCH_MP MODULE_ALGEBRA_MODULE (el 4 ths))))));;

(* A for the structure of Mo through Ti: a submodule over O ("asubI"),       *)
(* stable under Ti ("astb"); Mo has no torsion for that structure ("tfI").   *)
let mlck_inst_tac_1 : tactic =
  MLCM_CTX_TAC
   ["submodule O (" ^ mlcm_s_mo ^ "," ^ mlcl_s_sti ^ ") " ^ mlct_s_a]
   (fun ts -> SUBGOAL_THEN (hd ts) (LABEL_TAC "asubI")) THENL
   [REWRITE_TAC[submodule] THEN CONJ_TAC THENL
     [USE_THEN "k1" (ACCEPT_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP);
      ALL_TAC] THEN
    MLCM_CTX_TAC ["c:R"; "x IN " ^ mlct_s_a] (fun us ->
      MAP_EVERY X_GEN_TAC [el 0 us; rand(rator(el 1 us))]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cin") (LABEL_TAC "xa")) THEN
    MLCM_USE ["seI"; "hthom"; "cin"; "amo"; "xa"; "hka"] (fun ths ->
      let hin = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                 (CONJ (el 1 ths) (el 2 ths)) in
      let xm = MATCH_MP (el 3 ths) (el 4 ths) in
      SUBST1_TAC(MATCH_MP (el 0 ths) (CONJ hin xm)) THEN
      ACCEPT_TAC(MATCH_MP (el 5 ths) (CONJ hin (el 4 ths))));
    ALL_TAC] THEN
  MLCM_CTX_TAC
   ["!t y. t IN ring_carrier Ti /\\ y IN " ^ mlct_s_a ^ " ==> eI t y IN " ^
    mlct_s_a] (fun ts -> SUBGOAL_THEN (hd ts) (LABEL_TAC "astb")) THENL
   [MLCM_CTX_TAC ["t IN ring_carrier Ti"; "y IN " ^ mlct_s_a] (fun us ->
      MAP_EVERY (fun u -> X_GEN_TAC (rand(rator u))) us) THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "ya")) THEN
    USE_THEN "ssur" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(fun th ->
      let v = fst(dest_exists(concl th)) in
      X_CHOOSE_THEN (mk_var("a0",type_of v))
       (CONJUNCTS_THEN2 SUBST_ALL_TAC (LABEL_TAC "ain")) th) THEN
    MLCM_USE ["seI"; "ain"; "amo"; "ya"; "hka"] (fun ths ->
      SUBST1_TAC(MATCH_MP (el 0 ths)
        (CONJ (el 1 ths) (MATCH_MP (el 2 ths) (el 3 ths)))) THEN
      ACCEPT_TAC(MATCH_MP (el 4 ths) (CONJ (el 1 ths) (el 3 ths))));
    ALL_TAC] THEN
  MLCM_USE ["odom"; "momodI"; "ffMI"] (fun ths ->
    let ex = REWRITE_RULE[finite_free_module] (el 2 ths) in
    let v = fst(dest_exists(concl ex)) in
    X_CHOOSE_THEN (mk_var("sb2",type_of v)) (fun bth ->
      LABEL_TAC "tfI" (MATCH_MP MODULE_BASIS_TORSION_FREE
       (CONJ (el 0 ths) (CONJ (el 1 ths) bth)))) ex);;

(* The general inequality at Tr = Ti, G = Mo, sa = A, H = TA, g0 = 1         *)
(* ("rk0"): its antecedents are assumptions, but for the compatibility of    *)
(* the two actions on TA, 1 in TA, and the clause on the annihilator of 1:   *)
(* an element t = sT a0 of Ti with gI t = 0 has sA a0 = 0, so a0 kills A.    *)
let mlck_inst_tac_2 : tactic =
  MLCM_CTX_TAC
   ["O"; "k"; "pl"; "Ti"; mlcl_s_hti; "n1"; "\\m. pa ((f:num->num) m)";
    "\\m. ha ((f:num->num) m)"; "chq"; "2"; mlcm_s_mo; mlcl_s_sti; "eI";
    mlct_s_a; "ring_additive_group " ^ mlci_s_ta; "ring_1 " ^ mlci_s_ta]
   (fun ts -> MLCM_USE ["tamo"; "tamt"] (fun ms ->
    let e2 = rand(rand(concl(el 0 ms))) and s2 = rand(rand(concl(el 1 ms))) in
    let l1,l2 = chop_list 15 ts in
    let inst = BETA_RULE(ISPECL (l1 @ [e2; s2] @ l2) MLCK_RANK_LE_GEN) in
    let cs = conjuncts(lhand(concl inst)) in
    SUBGOAL_THEN (el 10 cs) ASSUME_TAC THENL [REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN (el 18 cs) ASSUME_TAC THENL
     [X_GEN_TAC `c:R` THEN GEN_TAC THEN
      DISCH_THEN(LABEL_TAC "cin" o CONJUNCT1) THEN
      MLCM_USE ["gif"; "hthom"; "cin"] (fun ths ->
        SUBST1_TAC(MATCH_MP (el 0 ths)
          (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
            (CONJ (el 1 ths) (el 2 ths))))) THEN
      REFL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (el 19 cs) ASSUME_TAC THENL
     [REWRITE_TAC[RING_ADDITIVE_GROUP; RING_1]; ALL_TAC] THEN
    SUBGOAL_THEN (el 20 cs) ASSUME_TAC THENL
     [MLCM_CTX_TAC ["t IN ring_carrier Ti"; "y IN " ^ mlct_s_a] (fun us ->
        MAP_EVERY (fun u -> X_GEN_TAC (rand(rator u))) us) THEN
      REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "tz") (LABEL_TAC "ya"))) THEN
      USE_THEN "ssur" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(fun th ->
        let v = fst(dest_exists(concl th)) in
        X_CHOOSE_THEN (mk_var("a0",type_of v))
         (CONJUNCTS_THEN2 SUBST_ALL_TAC (LABEL_TAC "ain")) th) THEN
      MLCM_USE
       ["gif"; "ain"; "sah"; "tz"; "ri3"; "acar"; "ya"; "seI"; "amo"]
       (fun ths ->
        let sa0 = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                   (CONJ (el 2 ths) (el 1 ths)) in
        let z1 = SUBS[MATCH_MP (el 0 ths) (el 1 ths)] (el 3 ths) in
        let z2 = TRANS (SYM(MATCH_MP RING_MUL_RID sa0)) z1 in
        let kl = REWRITE_RULE[el 5 ths; CONJUNCT2 SUBGROUP_GENERATED]
                  (EQ_MP (MATCH_MP (el 4 ths) (el 1 ths)) z2) in
        ACCEPT_TAC(TRANS
         (MATCH_MP (el 7 ths)
           (CONJ (el 1 ths) (MATCH_MP (el 8 ths) (el 6 ths))))
         (MATCH_MP kl (el 6 ths))));
      ALL_TAC] THEN
    MP_TAC inst THEN
    ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "rk0")]));;

(* Texts: the action of O on A and on TA through the structure map of TA.    *)
let mlck_s_eoa =
  "(\\c x. " ^ mlci_s_ea ^ " (" ^ mlci_s_sa ^ " (" ^ mlcm_s_ht ^ " c)) x)";;
let mlck_s_eot =
  "(\\c t. ring_mul " ^ mlci_s_ta ^ " (" ^ mlci_s_sa ^ " (" ^ mlcm_s_ht ^
  " c)) t)";;

let mlck_rank_tm =
  list_mk_forall(mlct_vars,
    mk_imp(list_mk_conj mlct_hyps,
      mlct_parse
       ("module_dimension O (" ^ mlci_s_ag ^ "," ^ mlck_s_eoa ^
        ") <= 2 * module_dimension O (ring_additive_group " ^ mlci_s_ta ^
        "," ^ mlck_s_eot ^ ")")));;

(* ------------------------------------------------------------------------- *)
(* ML_CUT_RANK: the rank of the cut A over O is at most twice the rank over  *)
(* O of its image ring TA. (No point of the image ring of Mo is asked.)      *)
(* ------------------------------------------------------------------------- *)

let ML_CUT_RANK = mlxp_prove
 (mlck_rank_tm,
  mlxp_corner_tac mlct_labs THEN mlci_cut_facts_tac THEN mlci_ring_tac THEN
  mlci_kin_tac THEN mlck_corner_tac THEN mlck_part_tac THEN
  mlck_ta_tac_1 THEN mlck_ta_tac_2 THEN mlck_inst_tac_1 THEN
  mlck_inst_tac_2 THEN
  MLCM_CTX_TAC ["O"; mlci_s_ag; mlcl_s_sti; mlck_s_eoa] (fun ts ->
    MP_TAC(BETA_RULE(ISPECL ts MLCI_MODULE_DIMENSION_SCALAR_CONG))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MLCM_USE ["momodI"; "asubI"] (fun ths ->
        ACCEPT_TAC(MATCH_MP MODULE_SUBMODULE (end_itlist CONJ ths)));
      ALL_TAC] THEN
    USE_THEN "acar" (fun th -> REWRITE_TAC[th]) THEN
    MLCM_CTX_TAC ["c:R"; "x IN " ^ mlct_s_a] (fun us ->
      MAP_EVERY X_GEN_TAC [el 0 us; rand(rator(el 1 us))]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cin") (LABEL_TAC "xa")) THEN
    MLCM_USE ["seI"; "ri4"; "hthom"; "cin"; "amo"; "xa"; "acar"] (fun ths ->
      let hin = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                 (CONJ (el 2 ths) (el 3 ths)) in
      let xm = MATCH_MP (el 4 ths) (el 5 ths) in
      let xg = EQ_MP (SYM(AP_TERM (rator(concl(el 5 ths))) (el 6 ths)))
                     (el 5 ths) in
      ACCEPT_TAC(TRANS (MATCH_MP (el 0 ths) (CONJ hin xm))
                       (SYM(MATCH_MP (el 1 ths) (CONJ hin xg)))));
    DISCH_THEN SUBST1_TAC THEN USE_THEN "rk0" ACCEPT_TAC]);;

(* ========================================================================= *)
(* 4. WITH A POINT: the part of A killed by the kernel of the point piA of   *)
(* TA has rank 2 (it is the part of Mo of the point piTi, of rank 2 by       *)
(* ML_T1_CORNER_RANK_LN), and so the rank clause of a rung holds for the cut *)
(* as an inequality: rank A <= rank (the part of the point) * rank TA.       *)
(* ========================================================================= *)

let mlck_rank_point_clauses =
  let p = mlct_pparse in
  let at = mlci_at [p mlci_s_ta; p mlci_s_sa; p mlci_s_ea; p mlci_s_pa]
                   (p mlci_s_ag) in
  let eq = at (el 1 mlcl_img_rank) in
  [at (el 2 mlcl_img_rank);
   mk_binop `(<=):num->num->bool` (lhs eq) (rhs eq)];;

let mlck_rank_point_tm =
  list_mk_forall(mlct_pvars,
    mk_imp(list_mk_conj mlct_phyps,list_mk_conj mlck_rank_point_clauses));;

let ML_CUT_RANK_POINT = mlxp_prove
 (mlck_rank_point_tm,
  mlxp_corner_tac mlct_plabs THEN mlci_cut_facts_tac THEN mlci_ring_tac THEN
  MP_TAC(SPECL mlct_pvars ML_CUT_RING_POINT) THEN
  ANTS_TAC THENL
   [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "jp" o el 5 o CONJUNCTS)] THEN
  MP_TAC(SPECL mlct_pvars ML_CUT_OLD_EIGENSPACE) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "old")] THEN
  MLCM_CTX_TAC ["LT"; "Ti"; "sT"; "eI"; "piTi"] (fun ts ->
    MP_TAC(SPECL (mlcm_v17 @ ts) ML_T1_CORNER_RANK_LN)) THEN
  ANTS_TAC THENL
   [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "p2d" o el 2 o CONJUNCTS)] THEN
  MP_TAC(SPECL mlct_vars ML_CUT_RANK) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "rk")] THEN
  MLCM_CTX_TAC
   ["O"; "Ti"; mlcl_s_hti; mlcm_s_mo; mlcl_s_sti; "eI";
    "ring_kernel (Ti,O) piTi"] (fun ts ->
    MP_TAC(ISPECL ts MLPR_KERNEL_PART_SUBMODULE)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "hihom" ACCEPT_TAC; USE_THEN "momodI" ACCEPT_TAC;
      USE_THEN "imod" ACCEPT_TAC; REWRITE_TAC[];
      REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "esub")] THEN
  W(fun (_,w) -> SUBGOAL_THEN (hd(conjuncts w)) (LABEL_TAC "r1")) THENL
   [USE_THEN "jp" SUBST1_TAC THEN
    USE_THEN "esub" (fun es ->
      MLCM_CTX_TAC [mlcm_s_mo; mlct_s_a] (fun ts ->
        MP_TAC(ISPECL [el 0 ts; rand(concl es); el 1 ts]
          SUBGROUP_GENERATED_IDEMPOT))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN USE_THEN "old" ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "esub" (fun es ->
      MLCM_CTX_TAC
       ["O"; mlcm_s_mo; mlcl_s_sti; mlck_s_eoa] (fun ts ->
        let sg = list_mk_icomb "subgroup_generated"
                   [el 1 ts; rand(concl es)] in
        MP_TAC(BETA_RULE(ISPECL [el 0 ts; sg; el 2 ts; el 3 ts]
          MLCI_MODULE_DIMENSION_SCALAR_CONG)))) THEN
    ANTS_TAC THENL
     [ALL_TAC; DISCH_THEN SUBST1_TAC THEN USE_THEN "p2d" ACCEPT_TAC] THEN
    CONJ_TAC THENL
     [MLCM_USE ["momodI"; "esub"] (fun ths ->
        ACCEPT_TAC(MATCH_MP MODULE_SUBMODULE (end_itlist CONJ ths)));
      ALL_TAC] THEN
    USE_THEN "esub" (fun es -> REWRITE_TAC
     [MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
       (MATCH_MP SUBMODULE_IMP_SUBGROUP es); IN_ELIM_THM]) THEN
    MLCM_CTX_TAC ["c:R"; mlct_s_in "x"] (fun us ->
      MAP_EVERY X_GEN_TAC [el 0 us; rand(rator(el 1 us))]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cin")
     (CONJUNCTS_THEN2 (LABEL_TAC "xm") (LABEL_TAC "xk"))) THEN
    MLCM_USE ["seI"; "ri4"; "hthom"; "cin"; "xm"; "xk"; "old"; "acar"]
     (fun ths ->
      let hin = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                 (CONJ (el 2 ths) (el 3 ths)) in
      let xa = MATCH_MP (el 6 ths) (CONJ (el 4 ths) (el 5 ths)) in
      let xg = EQ_MP (SYM(AP_TERM (rator(concl xa)) (el 7 ths))) xa in
      ACCEPT_TAC(TRANS (MATCH_MP (el 0 ths) (CONJ hin (el 4 ths)))
                       (SYM(MATCH_MP (el 1 ths) (CONJ hin xg)))));
    CONJ_TAC THENL [USE_THEN "r1" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "r1" SUBST1_TAC THEN USE_THEN "rk" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_cut_rank_saved_interface;;
type_invention_error := ml_aut_cut_rank_saved_tie;;
