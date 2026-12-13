(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE IMAGE RING OF THE CUT.      *)
(*                                                                           *)
(* The setting is that of FLT/ml_aut_cut.ml: the corner realization of       *)
(* a level N = N0 m^2 with the local Hecke algebra Th acting on Mo by eT, an *)
(* image ring (Ti, sT, eI) of Th on Mo, a family bs with the skew block, the *)
(* operator X of the central element on Mo, its adjoint Xs, S = Xs o X, and  *)
(* THE CUT A = module_stable_image Mo S. The cut is stable under Th          *)
(* (ML_CUT_HECKE), and its image ring is given by terms, with no new         *)
(* constant:                                                                 *)
(*   J  = module_annihilator Th (subgroup_generated Mo A,eT)                 *)
(*                                     the elements of Th that kill A;       *)
(*   TA = quotient_ring Th J           the image of Th in the endomorphisms  *)
(*                                     of A;                                 *)
(*   sA = ring_coset Th J              the map of Th onto TA;                *)
(*   eA = coset_action eT              the action of TA on A;                *)
(*   piA = ring_quotient_lift Th J (\a. piTi (sT a))                         *)
(*                                     the point of TA under a point piTi of *)
(*                                     Ti over O.                            *)
(*                                                                           *)
(* ML_CUT_RING (no point is asked): A is a submodule of Mo over Th, J is an  *)
(* ideal, and (TA, sA, eA) is an image ring of Th on A: sA is a ring         *)
(* epimorphism of Th onto TA whose kernel is the annihilator of A, eA (sA a) *)
(* x = eT a x on A, and A is a module over TA by eA (the three clauses of an *)
(* image ring of FLT/ml_aut_cornermult_ln.ml with the group of A in the      *)
(* place of Mo).                                                             *)
(*                                                                           *)
(* ML_CUT_RING_POINT (for a point piTi of Ti over O with a nonzero           *)
(* annihilator of its kernel and the newform of a level prime to m): the     *)
(* point kills J, so piA is a ring homomorphism of TA to O with piA (sA a) = *)
(* piTi (sT a), a section of the structure map; the annihilator of its       *)
(* kernel has a nonzero image; the part of A killed by the kernel of piA is  *)
(* the part of Mo killed by the kernel of piTi; it is not 0 and has rank 2.  *)
(*                                                                           *)
(* How the proofs go. The first statement is the general fact on the image   *)
(* ring of a module (MLCI_IMAGE_RING: coset_action, RING_EPIMORPHISM_RING_   *)
(* COSET) at the module A over Th. For the second: the part P of Mo killed   *)
(* by the kernel of piTi is not 0 (ML_T1_CORNER_RANK_LN) and lies in A       *)
(* (ML_CUT_OLD_EIGENSPACE); an element a of J kills a nonzero x of P, on     *)
(* which it acts as the scalar piTi (sT a) of O, and Mo has no torsion over  *)
(* O: the point kills J (MLCI_POINT_KILLS_ANNIHILATOR). The rest is general  *)
(* algebra on two epimorphic images of one ring with compatible points       *)
(* (MLCI_ANNIHILATOR_IMAGE, MLCI_PART_OF_POINT).                             *)
(*                                                                           *)
(* The first section holds the general lemmas. The file pins its numeral     *)
(* priorities after its needs line and restores the interface at its end.    *)
(* ========================================================================= *)

(* The files that this file needs, in the order of a fresh load.             *)
let ml_aut_cut_ring_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_cut_old.ml";;

let ml_aut_cut_ring_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. GENERAL LEMMAS.                                                        *)
(* ========================================================================= *)

(* The image ring of a module (G,e) over r: r modulo the annihilator of G,   *)
(* with the map of the cosets and the action of a coset through any of its   *)
(* elements.                                                                 *)

let MLCI_IMAGE_RING = prove
 (`!(r:A ring) (G:B group) (e:A->B->B).
        module r (G,e)
        ==> ring_ideal r (module_annihilator r (G,e)) /\
            ring_epimorphism
             (r,quotient_ring r (module_annihilator r (G,e)))
             (ring_coset r (module_annihilator r (G,e))) /\
            (!a. a IN ring_carrier r
                 ==> (ring_coset r (module_annihilator r (G,e)) a =
                      ring_0 (quotient_ring r (module_annihilator r (G,e))) <=>
                      !x. x IN group_carrier G ==> e a x = group_id G)) /\
            (!a x. a IN ring_carrier r /\ x IN group_carrier G
                   ==> coset_action e
                        (ring_coset r (module_annihilator r (G,e)) a) x =
                       e a x) /\
            module (quotient_ring r (module_annihilator r (G,e)))
                   (G,coset_action e)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "md") THEN
  USE_THEN "md" (LABEL_TAC "idl" o MATCH_MP RING_IDEAL_MODULE_ANNIHILATOR) THEN
  SUBGOAL_THEN
   `!a x. a IN module_annihilator r (G:B group,e:A->B->B) /\
          x IN group_carrier G
          ==> e a x = group_id G`
  (LABEL_TAC "kill") THENL
   [REWRITE_TAC[module_annihilator; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "idl" ACCEPT_TAC;
    USE_THEN "idl" (ACCEPT_TAC o MATCH_MP RING_EPIMORPHISM_RING_COSET);
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    USE_THEN "idl" (fun th -> REWRITE_TAC[MATCH_MP QUOTIENT_RING_0 th]) THEN
    MP_TAC(ISPECL [`r:A ring`; `module_annihilator r (G:B group,e:A->B->B)`;
                   `a:A`] RING_COSET_EQ_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[module_annihilator; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
    MATCH_MP_TAC COSET_ACTION_RING_COSET THEN EXISTS_TAC `G:B group` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    USE_THEN "kill" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_COSET_ACTION THEN ASM_REWRITE_TAC[]]);;

(* A point pt of r over O (a section of h) kills the annihilator of a module *)
(* that has a nonzero element x killed by the kernel of the point at which   *)
(* the scalars of O have no torsion: an element a of the annihilator acts on *)
(* x as the scalar pt a.                                                     *)

let MLCI_POINT_KILLS_ANNIHILATOR = prove
 (`!(r:A ring) (O:B ring) (G:C group) (e:A->C->C) (h:B->A) pt x.
        ring_homomorphism (O,r) h /\ ring_homomorphism (r,O) pt /\
        (!c. c IN ring_carrier O ==> pt (h c) = c) /\
        module r (G,e) /\
        x IN group_carrier G /\
        (!a. a IN ring_kernel (r,O) pt ==> e a x = group_id G) /\
        (!c. c IN ring_carrier O /\ e (h c) x = group_id G
             ==> c = ring_0 O)
        ==> !a. a IN module_annihilator r (G,e) ==> pt a = ring_0 O`,
  REPEAT GEN_TAC THEN INTRO_TAC "hh ph str md xin xk tf" THEN
  X_GEN_TAC `a:A` THEN REWRITE_TAC[module_annihilator; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ain") (LABEL_TAC "akill")) THEN
  SUBGOAL_THEN `(pt:A->B) a IN ring_carrier O` (LABEL_TAC "cin") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:B->A) ((pt:A->B) a) IN ring_carrier r`
  (LABEL_TAC "hcin") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `O:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "tf" MATCH_MP_TAC THEN
  CONJ_TAC THENL [USE_THEN "cin" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->C->C) (ring_sub r a (h ((pt:A->B) a))) x = group_id G`
  MP_TAC THENL
   [USE_THEN "xk" MATCH_MP_TAC THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "ph" (fun th -> MP_TAC(SPECL [`a:A`; `(h:B->A) ((pt:A->B) a)`]
      (MATCH_MP RING_HOMOMORPHISM_SUB th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "str" (fun th -> USE_THEN "cin" (fun ci ->
      SUBST1_TAC(MATCH_MP th ci))) THEN
    MATCH_MP_TAC RING_SUB_REFL THEN USE_THEN "cin" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "md" (fun th -> MP_TAC(SPECL
    [`a:A`; `(h:B->A) ((pt:A->B) a)`; `x:C`]
    (MATCH_MP MODULE_SUB_SMUL th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "akill" (fun th -> USE_THEN "xin" (fun xi ->
    SUBST1_TAC(MATCH_MP th xi))) THEN
  SUBGOAL_THEN `(e:A->C->C) (h ((pt:A->B) a)) x IN group_carrier G`
  ASSUME_TAC THENL
   [USE_THEN "md" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:C group`; `group_id G:C`;
                 `(e:A->C->C) (h ((pt:A->B) a)) x`] GROUP_DIV_EQ_ID) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GROUP_ID] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* Two epimorphic images s (by f) and t (by f') of a ring r, the kernel of   *)
(* f inside the kernel of f', with points pf and pg over O that agree on r:  *)
(* if the annihilator of the kernel of pf has a nonzero image under pf, the  *)
(* annihilator of the kernel of pg has a nonzero image under pg.             *)

let MLCI_ANNIHILATOR_IMAGE = prove
 (`!(r:A ring) (s:B ring) (t:C ring) (O:D ring) f f' pf pg.
        ring_epimorphism (r,s) f /\ ring_epimorphism (r,t) f' /\
        ring_homomorphism (s,O) pf /\
        (!a. a IN ring_carrier r ==> pg (f' a) = pf (f a)) /\
        (!a. a IN ring_carrier r /\ f a = ring_0 s ==> f' a = ring_0 t) /\
        ~(IMAGE pf {a | a IN ring_carrier s /\
                        !b. b IN ring_kernel (s,O) pf
                            ==> ring_mul s a b = ring_0 s} =
          {ring_0 O})
        ==> ~(IMAGE pg {a | a IN ring_carrier t /\
                            !b. b IN ring_kernel (t,O) pg
                                ==> ring_mul t a b = ring_0 t} =
              {ring_0 O})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_epimorphism] THEN
  INTRO_TAC "(fh fs) (gh gs) ph cmp ker ann" THEN
  MLCM_USE ["ph"; "ann"] (fun ths ->
    MP_TAC(MATCH_MP MLCO_ANNIHILATOR_POINT_NONZERO (end_itlist CONJ ths))) THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:B` (CONJUNCTS_THEN2 (LABEL_TAC "a1in")
   (CONJUNCTS_THEN2 (LABEL_TAC "a1nz") (LABEL_TAC "a1k")))) THEN
  SUBGOAL_THEN `?a0:A. a0 IN ring_carrier r /\ (f:A->B) a0 = a1`
  (X_CHOOSE_THEN `a0:A`
    (CONJUNCTS_THEN2 (LABEL_TAC "a0in") (LABEL_TAC "a0eq"))) THENL
   [USE_THEN "a1in" MP_TAC THEN USE_THEN "fs" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE
   `!(q:C->D) u z y. y IN u /\ ~(q y = z) ==> ~(IMAGE q u = {z})`) THEN
  EXISTS_TAC `(f':A->C) a0` THEN CONJ_TAC THENL
   [ALL_TAC;
    MLCM_USE ["cmp"; "a0in"] (fun ths ->
      SUBST1_TAC(MATCH_MP (el 0 ths) (el 1 ths))) THEN
    USE_THEN "a0eq" SUBST1_TAC THEN USE_THEN "a1nz" ACCEPT_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [MLCM_USE ["gh"; "a0in"] (fun ths -> ACCEPT_TAC
     (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (end_itlist CONJ ths)));
    ALL_TAC] THEN
  X_GEN_TAC `b':C` THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bin") (LABEL_TAC "bz")) THEN
  SUBGOAL_THEN `?b0:A. b0 IN ring_carrier r /\ (f':A->C) b0 = b'`
  (X_CHOOSE_THEN `b0:A`
    (CONJUNCTS_THEN2 (LABEL_TAC "b0in") (LABEL_TAC "b0eq"))) THENL
   [USE_THEN "bin" MP_TAC THEN USE_THEN "gs" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul s ((f:A->B) a0) (f b0) = ring_0 s`
  (LABEL_TAC "fz") THENL
   [USE_THEN "a0eq" SUBST1_TAC THEN USE_THEN "a1k" MATCH_MP_TAC THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MLCM_USE ["fh"; "b0in"] (fun ths -> ACCEPT_TAC
       (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (end_itlist CONJ ths)));
      MLCM_USE ["cmp"; "b0in"] (fun ths ->
        SUBST1_TAC(SYM(MATCH_MP (el 0 ths) (el 1 ths)))) THEN
      USE_THEN "b0eq" SUBST1_TAC THEN USE_THEN "bz" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "b0eq" (SUBST1_TAC o SYM) THEN
  MLCM_USE ["gh"; "a0in"; "b0in"] (fun ths -> SUBST1_TAC(SYM
   (MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL (el 0 ths))
             (CONJ (el 1 ths) (el 2 ths))))) THEN
  USE_THEN "ker" MATCH_MP_TAC THEN CONJ_TAC THENL
   [MLCM_USE ["a0in"; "b0in"] (fun ths ->
      ACCEPT_TAC(MATCH_MP RING_MUL (end_itlist CONJ ths)));
    MLCM_USE ["fh"; "a0in"; "b0in"; "fz"] (fun ths -> ACCEPT_TAC(TRANS
     (MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL (el 0 ths))
               (CONJ (el 1 ths) (el 2 ths))) (el 3 ths)))]);;

(* The part of a point in a submodule. Two epimorphic images s (by f) and t  *)
(* (by f') of r with points pf, pg over O that agree on r; s acts on G by    *)
(* es, t on the subgroup H of G by et, both through an action e of r. If H   *)
(* holds the part of G killed by the kernel of pf, then that part is the     *)
(* part of H killed by the kernel of pg.                                     *)

let MLCI_PART_OF_POINT = prove
 (`!(r:A ring) (s:B ring) (t:C ring) (O:D ring) f f' pf pg
    (G:E group) (H:E group) (e:A->E->E) es et.
        ring_epimorphism (r,s) f /\ ring_epimorphism (r,t) f' /\
        (!a. a IN ring_carrier r ==> pg (f' a) = pf (f a)) /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier G
               ==> es (f a) x = e a x) /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier H
               ==> et (f' a) x = e a x) /\
        group_carrier H SUBSET group_carrier G /\
        group_id H = group_id G /\
        (!x. x IN group_carrier G /\
             (!a. a IN ring_kernel (s,O) pf ==> es a x = group_id G)
             ==> x IN group_carrier H)
        ==> {x | x IN group_carrier H /\
                 (!a. a IN ring_kernel (t,O) pg ==> et a x = group_id H)} =
            {x | x IN group_carrier G /\
                 (!a. a IN ring_kernel (s,O) pf ==> es a x = group_id G)}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_epimorphism] THEN
  INTRO_TAC "(fh fs) (gh gs) cmp ies iet sub ids old" THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier s ==> ?a:A. a IN ring_carrier r /\ (f:A->B) a = b`
  (LABEL_TAC "fpre") THENL
   [USE_THEN "fs" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier t ==> ?a:A. a IN ring_carrier r /\ (f':A->C) a = c`
  (LABEL_TAC "gpre") THENL
   [USE_THEN "gs" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:E` THEN
  USE_THEN "ids" (fun th -> REWRITE_TAC[th]) THEN EQ_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "x1") (LABEL_TAC "xk")) THENL
   [SUBGOAL_THEN `(x:E) IN group_carrier G` (LABEL_TAC "xg") THENL
     [MLCM_USE ["sub"; "x1"] (fun ths -> ACCEPT_TAC
       (MATCH_MP (REWRITE_RULE[SUBSET] (el 0 ths)) (el 1 ths)));
      ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "xg" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `b:B` THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bin") (LABEL_TAC "bz")) THEN
    MLCM_USE ["fpre"; "bin"] (fun ths ->
      X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 (LABEL_TAC "ain")
        (LABEL_TAC "aeq")) (MATCH_MP (el 0 ths) (el 1 ths))) THEN
    USE_THEN "aeq" (SUBST_ALL_TAC o SYM) THEN
    MLCM_USE ["ies"; "ain"; "xg"; "iet"; "x1"] (fun ths ->
      SUBST1_TAC(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths))) THEN
      SUBST1_TAC(SYM(MATCH_MP (el 3 ths) (CONJ (el 1 ths) (el 4 ths))))) THEN
    USE_THEN "xk" MATCH_MP_TAC THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    MLCM_USE ["gh"; "ain"; "cmp"; "bz"] (fun ths -> ACCEPT_TAC(CONJ
     (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ (el 0 ths) (el 1 ths)))
     (TRANS (MATCH_MP (el 2 ths) (el 1 ths)) (el 3 ths))));
    SUBGOAL_THEN `(x:E) IN group_carrier H` (LABEL_TAC "xh") THENL
     [USE_THEN "old" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "x1" ACCEPT_TAC; USE_THEN "xk" ACCEPT_TAC];
      ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "xh" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `c:C` THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cin") (LABEL_TAC "cz")) THEN
    MLCM_USE ["gpre"; "cin"] (fun ths ->
      X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 (LABEL_TAC "ain")
        (LABEL_TAC "aeq")) (MATCH_MP (el 0 ths) (el 1 ths))) THEN
    USE_THEN "aeq" (SUBST_ALL_TAC o SYM) THEN
    MLCM_USE ["iet"; "ain"; "xh"; "ies"; "x1"] (fun ths ->
      SUBST1_TAC(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths))) THEN
      SUBST1_TAC(SYM(MATCH_MP (el 3 ths) (CONJ (el 1 ths) (el 4 ths))))) THEN
    USE_THEN "xk" MATCH_MP_TAC THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    MLCM_USE ["fh"; "ain"; "cmp"; "cz"] (fun ths -> ACCEPT_TAC(CONJ
     (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ (el 0 ths) (el 1 ths)))
     (TRANS (SYM(MATCH_MP (el 2 ths) (el 1 ths))) (el 3 ths))))]);;

(* A part of a module killed by a set of scalars that is not {0} has a       *)
(* nonzero element.                                                          *)

let MLCI_PART_NONZERO_ELEMENT = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) ks.
        module r (G,e) /\ ks SUBSET ring_carrier r /\
        ~({x | x IN group_carrier G /\
               (!a. a IN ks ==> e a x = group_id G)} = {group_id G})
        ==> ?x. x IN group_carrier G /\
                (!a. a IN ks ==> e a x = group_id G) /\
                ~(x = group_id G)`,
  REPEAT GEN_TAC THEN INTRO_TAC "md sub ne" THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "no" o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  USE_THEN "ne" MP_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `x:B` THEN EQ_TAC THENL
   [STRIP_TAC THEN REMOVE_THEN "no" (MP_TAC o SPEC `x:B`) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    USE_THEN "md" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_ID th)) THEN
    USE_THEN "sub" (fun th -> MATCH_MP_TAC(REWRITE_RULE[SUBSET] th)) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* The dimension of a module depends on the action only on the carrier.      *)

let MLCI_MODULE_DIMENSION_SCALAR_CONG = prove
 (`!(l:R ring) (G:M group) so so'.
        module l (G,so) /\
        (!a x. a IN ring_carrier l /\ x IN group_carrier G
               ==> so a x = so' a x)
        ==> module_dimension l (G,so') = module_dimension l (G,so)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:R ring`; `G:M group`; `so:R->M->M`; `so':R->M->M`]
    IHARA_MODULE_ISOMORPHISM_ACTION_EQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[module_dimension] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN EQ_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC MODULE_BASIS_SCALAR_CONG THENL
   [EXISTS_TAC `so':R->M->M`; EXISTS_TAC `so:R->M->M`] THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* 2. THE IMAGE RING OF THE CUT. Texts of the terms: the group of A, the     *)
(* annihilator J of A in Th, TA, sA, eA; the three clauses of an image ring  *)
(* (FLT/ml_aut_cornermult_ln.ml) at the cut: with the group of A in the      *)
(* place of Mo and (TA, sA, eA) in the place of (Ti, sT, eI).                *)
(* ========================================================================= *)

let mlci_s_ag = "(subgroup_generated " ^ mlcm_s_mo ^ " " ^ mlct_s_a ^ ")";;
let mlci_s_j =
  "(module_annihilator " ^ mlcm_s_th ^ " (" ^ mlci_s_ag ^ ",eT))";;
let mlci_s_ta = "(quotient_ring " ^ mlcm_s_th ^ " " ^ mlci_s_j ^ ")";;
let mlci_s_sa = "(ring_coset " ^ mlcm_s_th ^ " " ^ mlci_s_j ^ ")";;
let mlci_s_ea = "(coset_action eT)";;
let mlci_s_ina x = "(" ^ x ^ " IN group_carrier " ^ mlci_s_ag ^ ")";;

(* A term in the variables Ti, sT, eI, piTi and the term of Mo (a clause of  *)
(* an image ring or of its point, FLT/ml_aut_cornermult_ln.ml) at other      *)
(* letters: a ring, a map, an action (and a point), and a group for Mo.      *)
let mlci_at (letters:term list) (ag:term) (tm:term) =
  let tyz = hd(snd(dest_type(type_of(hd letters)))) in
  let vs = map (inst [tyz,`:Z`]) mlcl_img_vars in
  vsubst (zip letters (fst(chop_list (length letters) vs)))
         (subst [ag,mlcl_mo] (inst [tyz,`:Z`] tm));;

let mlci_ring_clauses =
  let p = mlct_parse in
  [p ("submodule " ^ mlcm_s_th ^ " (" ^ mlcm_s_mo ^ ",eT) " ^ mlct_s_a);
   p ("module " ^ mlcm_s_th ^ " (" ^ mlci_s_ag ^ ",eT)");
   p ("group_carrier " ^ mlci_s_ag ^ " = " ^ mlct_s_a);
   p ("ring_ideal " ^ mlcm_s_th ^ " " ^ mlci_s_j)] @
  map (mlci_at [p mlci_s_ta; p mlci_s_sa; p mlci_s_ea] (p mlci_s_ag))
      mlcl_img @
  [p ("module " ^ mlci_s_ta ^ " (" ^ mlci_s_ag ^ "," ^ mlci_s_ea ^ ")")];;

let mlci_ring_tm =
  list_mk_forall(mlct_vars,
    mk_imp(list_mk_conj mlct_hyps,list_mk_conj mlci_ring_clauses));;

(* The clauses of ML_CUT_SPLIT and of ML_CUT_HECKE as labelled facts, after  *)
(* the hypotheses of the front without a point are assumptions.              *)
let mlci_cut_facts_tac : tactic =
  MP_TAC(SPECL mlct_vars ML_CUT_SPLIT) THEN
  ANTS_TAC THENL
   [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "k1" o el 8 o CONJUNCTS)] THEN
  MP_TAC(SPECL mlct_vars ML_CUT_HECKE) THEN
  ANTS_TAC THENL
   [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "hka" o el 2 o CONJUNCTS)];;

(* A is a submodule over Th ("asub") and a module over Th ("amod"); its      *)
(* group has the carrier A ("acar"); the image ring ("ri1" to "ri5").        *)
let mlci_ring_tac : tactic =
  MLCM_CTX_TAC
   ["submodule " ^ mlcm_s_th ^ " (" ^ mlcm_s_mo ^ ",eT) " ^ mlct_s_a]
   (fun ts -> SUBGOAL_THEN (hd ts) (LABEL_TAC "asub")) THENL
   [REWRITE_TAC[submodule] THEN CONJ_TAC THENL
     [USE_THEN "k1" (ACCEPT_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP);
      USE_THEN "hka" ACCEPT_TAC];
    ALL_TAC] THEN
  MLCM_USE ["cmod"; "asub"] (fun ths -> LABEL_TAC "amod"
    (MATCH_MP MODULE_SUBMODULE (end_itlist CONJ ths))) THEN
  USE_THEN "k1" (LABEL_TAC "acar" o
    MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP o
    MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  USE_THEN "amod" (MLCM_LABELS ["ri1"; "ri2"; "ri3"; "ri4"; "ri5"] o
    MATCH_MP MLCI_IMAGE_RING);;

(* A lies in Mo ("amo"); an element of Th that sT kills is killed by sA      *)
(* ("kin"): it kills Mo, hence A.                                            *)
let mlci_kin_tac : tactic =
  USE_THEN "k1" (LABEL_TAC "amo" o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  MLCM_CTX_TAC
   ["!a. a IN ring_carrier " ^ mlcm_s_th ^ " /\\ sT a = ring_0 Ti ==> " ^
    mlci_s_sa ^ " a = ring_0 " ^ mlci_s_ta] (fun ts ->
    SUBGOAL_THEN (hd ts) (LABEL_TAC "kin")) THENL
   [MLCM_CTX_TAC ["a IN ring_carrier " ^ mlcm_s_th] (fun us ->
      X_GEN_TAC (rand(rator(hd us)))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ain") (LABEL_TAC "sz")) THEN
    MLCM_USE ["ri3"; "ain"] (fun ths ->
      REWRITE_TAC[MATCH_MP (el 0 ths) (el 1 ths)]) THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    USE_THEN "acar" (fun th -> REWRITE_TAC[th]) THEN
    MLCM_CTX_TAC [mlct_s_in "x"] (fun us ->
      X_GEN_TAC (rand(rator(hd us)))) THEN
    DISCH_THEN(LABEL_TAC "xa") THEN
    MLCM_USE ["sker"; "ain"; "sz"; "amo"; "xa"] (fun ths -> ACCEPT_TAC
     (MATCH_MP (EQ_MP (MATCH_MP (el 0 ths) (el 1 ths)) (el 2 ths))
               (MATCH_MP (el 3 ths) (el 4 ths))));
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* ML_CUT_RING: the cut A is a submodule of Mo over Th; with J the           *)
(* annihilator of A in Th, (quotient_ring Th J, ring_coset Th J,             *)
(* coset_action eT) is an image ring of Th on A, and A is a module over it.  *)
(* ------------------------------------------------------------------------- *)

let ML_CUT_RING = mlxp_prove
 (mlci_ring_tm,
  MLCM_INTRO_TAC mlct_labs THEN mlci_cut_facts_tac THEN mlci_ring_tac THEN
  MLCM_HYPS_TAC);;

(* ========================================================================= *)
(* 3. THE POINT OF THE IMAGE RING OF THE CUT, for a point piTi of the image  *)
(* ring Ti of Mo over O as in FLT/ml_aut_cut_old.ml. The point of TA is      *)
(* piA = ring_quotient_lift Th J (\x. piTi (sT x)).                          *)
(* ========================================================================= *)

let mlci_s_pa =
  "(ring_quotient_lift " ^ mlcm_s_th ^ " " ^ mlci_s_j ^
  " (\\x. piTi (sT x)))";;

(* The seven clauses of ML_CUT_RING_POINT: the point kills J; the two        *)
(* clauses of a point of an image ring at (TA, sA, piA); piA (sA a) = piTi   *)
(* (sT a); the congruence clause at (TA, piA); the part of the point in A is *)
(* the part of the point in Mo; it is not 0.                                 *)
let mlci_point_clauses =
  let p = mlct_pparse in
  let at = mlci_at [p mlci_s_ta; p mlci_s_sa; p mlci_s_ea; p mlci_s_pa]
                   (p mlci_s_ag) in
  [p ("!a. a IN " ^ mlci_s_j ^ " ==> piTi (sT a) = ring_0 O")] @
  map at mlcl_pti @
  [p ("!a. a IN ring_carrier " ^ mlcm_s_th ^ " ==> " ^ mlci_s_pa ^ " (" ^
      mlci_s_sa ^ " a) = piTi (sT a)");
   at mlxp_ann;
   p ("{x | " ^ mlci_s_ina "x" ^ " /\\ (!a. a IN ring_kernel (" ^
      mlci_s_ta ^ ",O) " ^ mlci_s_pa ^ " ==> " ^ mlci_s_ea ^
      " a x = group_id " ^ mlci_s_ag ^ ")} = {x | " ^ mlct_s_in "x" ^
      " /\\ " ^ mlxp_s_kill "x" ^ "}");
   at (el 0 mlcl_img_rank)];;

let mlci_point_tm =
  list_mk_forall(mlct_pvars,
    mk_imp(list_mk_conj mlct_phyps,list_mk_conj mlci_point_clauses));;

(* The part of the point lies in A ("old"); the part is not 0 and has rank 2 *)
(* ("pnz", "prk", "p2d"); Mo has no torsion over O ("tf"); the point of Th   *)
(* ("phom"); a nonzero element x0 of the part ("x0in", "x0k", "x0nz").       *)
let mlci_point_tac_1 : tactic =
  MP_TAC(SPECL mlct_pvars ML_CUT_OLD_EIGENSPACE) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "old")] THEN
  MLCM_CTX_TAC ["LT"; "Ti"; "sT"; "eI"; "piTi"] (fun ts ->
    MP_TAC(SPECL (mlcm_v17 @ ts) ML_T1_CORNER_RANK_LN)) THEN
  ANTS_TAC THENL
   [MLCM_HYPS_TAC; DISCH_THEN(MLCM_LABELS ["pnz"; "prk"; "p2d"])] THEN
  MLCM_USE ["odom"; "momod"; "cbas"] (fun ths ->
    let v = fst(dest_exists(concl(el 2 ths))) in
    X_CHOOSE_THEN (mk_var("sb0",type_of v)) (fun bth ->
      LABEL_TAC "tf" (MATCH_MP MODULE_BASIS_TORSION_FREE
       (CONJ (el 0 ths) (CONJ (el 1 ths) bth)))) (el 2 ths)) THEN
  MLCM_USE ["shom"; "pthom"] (fun ths -> LABEL_TAC "phom"
    (REWRITE_RULE[o_DEF]
      (MATCH_MP RING_HOMOMORPHISM_COMPOSE (end_itlist CONJ ths)))) THEN
  MLCM_CTX_TAC ["Ti"; mlcm_s_mo; "eI"; "ring_kernel (Ti,O) piTi"] (fun ts ->
    MP_TAC(ISPECL ts MLCI_PART_NONZERO_ELEMENT)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "imod" ACCEPT_TAC;
      REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      USE_THEN "pnz" ACCEPT_TAC];
    DISCH_THEN(fun th ->
      let v = fst(dest_exists(concl th)) in
      X_CHOOSE_THEN (mk_var("x0",type_of v))
       (MLCM_LABELS ["x0in"; "x0k"; "x0nz"]) th)];;

(* The point of Th kills the annihilator J of A ("j1"): an element of J      *)
(* kills x0, on which it acts as a scalar of O, and x0 has no torsion.       *)
let mlci_point_tac_2 : tactic =
  MLCM_CTX_TAC [mlcm_s_th; "O"; mlci_s_ag; "eT"; mlcm_s_ht; "x0"] (fun ts ->
    MLCM_USE ["phom"] (fun ths ->
      MP_TAC(BETA_RULE(ISPECL
       [el 0 ts; el 1 ts; el 2 ts; el 3 ts; el 4 ts; rand(concl(hd ths));
        el 5 ts] MLCI_POINT_KILLS_ANNIHILATOR)))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "hthom" ACCEPT_TAC;
      USE_THEN "phom" ACCEPT_TAC;
      USE_THEN "ptstr" ACCEPT_TAC;
      USE_THEN "amod" ACCEPT_TAC;
      USE_THEN "acar" SUBST1_TAC THEN
      MLCM_USE ["old"; "x0in"; "x0k"] (fun ths -> ACCEPT_TAC
       (MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths))));
      REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; ring_kernel; IN_ELIM_THM] THEN
      MLCM_CTX_TAC ["a IN ring_carrier " ^ mlcm_s_th] (fun us ->
        X_GEN_TAC (rand(rator(hd us)))) THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ain") (LABEL_TAC "az")) THEN
      MLCM_USE ["seI"; "ain"; "x0in"; "x0k"; "shom"; "az"] (fun ths ->
        let sa = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                  (CONJ (el 4 ths) (el 1 ths)) in
        let inst = SPEC (rand(rator(concl sa))) (el 3 ths) in
        let kin = EQ_MP (SYM(REWRITE_CONV[ring_kernel; IN_ELIM_THM]
                    (lhand(concl inst)))) (CONJ sa (el 5 ths)) in
        ACCEPT_TAC(TRANS
         (SYM(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths))))
         (MP inst kin)));
      REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN X_GEN_TAC `c:R` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cin") (LABEL_TAC "cz")) THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
      DISCH_THEN(LABEL_TAC "cnz") THEN
      USE_THEN "x0nz" MP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(SET_RULE `!s. (x:M) IN s /\ s = {a} ==> x = a`) THEN
      MLCM_USE ["tf"] (fun ths -> EXISTS_TAC (lhand(concl(hd ths)))) THEN
      CONJ_TAC THENL [ALL_TAC; USE_THEN "tf" ACCEPT_TAC] THEN
      REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN
      CONJ_TAC THENL [USE_THEN "x0in" ACCEPT_TAC; ALL_TAC] THEN
      EXISTS_TAC `c:R` THEN
      MLCM_USE ["cin"; "cnz"; "cz"] (fun ths -> REWRITE_TAC ths)];
    DISCH_THEN(LABEL_TAC "j1")];;

(* The point piA of TA ("jh", "jv", "js"); the congruence clause at TA       *)
(* ("ja"); the part of the point in A ("jp") is not 0 ("jn").                *)
let mlci_point_tac_3 : tactic =
  MLCM_CTX_TAC [mlcm_s_th; "O"; mlci_s_j] (fun ts ->
    MLCM_USE ["phom"] (fun ths -> MP_TAC(BETA_RULE(ISPECL
      (ts @ [rand(concl(hd ths))]) RING_QUOTIENT_LIFT)))) THEN
  ANTS_TAC THENL
   [MLCM_HYPS_TAC; DISCH_THEN(MLCM_LABELS ["jh"; "jv"])] THEN
  MLCM_CTX_TAC
   ["!c. c IN ring_carrier O ==> " ^ mlci_s_pa ^ " (" ^ mlci_s_sa ^ " (" ^
    mlcm_s_ht ^ " c)) = c"] (fun ts ->
    SUBGOAL_THEN (hd ts) (LABEL_TAC "js")) THENL
   [X_GEN_TAC `c:R` THEN DISCH_THEN(LABEL_TAC "cin") THEN
    MLCM_USE ["jv"; "hthom"; "cin"; "ptstr"] (fun ths ->
      let hc = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                (CONJ (el 1 ths) (el 2 ths)) in
      ACCEPT_TAC(TRANS (MATCH_MP (el 0 ths) hc)
                       (MATCH_MP (el 3 ths) (el 2 ths))));
    ALL_TAC] THEN
  MLCM_CTX_TAC
   [mlcm_s_th; "Ti"; mlci_s_ta; "O"; "sT"; mlci_s_sa; "piTi"; mlcm_s_mo;
    mlci_s_ag; "eT"; "eI"; mlci_s_ea] (fun ts ->
    MLCM_USE ["jh"] (fun ths ->
      let l1,l2 = chop_list 7 ts and pa = rand(concl(hd ths)) in
      MP_TAC(ISPECL (l1 @ [pa]) MLCI_ANNIHILATOR_IMAGE) THEN
      ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "ja")] THEN
      MP_TAC(ISPECL (l1 @ [pa] @ l2) MLCI_PART_OF_POINT))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "sepi" ACCEPT_TAC; USE_THEN "ri2" ACCEPT_TAC;
      USE_THEN "jv" ACCEPT_TAC; USE_THEN "seI" ACCEPT_TAC;
      USE_THEN "ri4" ACCEPT_TAC;
      USE_THEN "acar" SUBST1_TAC THEN
      USE_THEN "k1" (ACCEPT_TAC o MATCH_MP SUBMODULE_IMP_SUBSET);
      REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED];
      USE_THEN "acar" SUBST1_TAC THEN USE_THEN "old" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "jp")] THEN
  W(fun (_,w) ->
    SUBGOAL_THEN (last(conjuncts w)) (LABEL_TAC "jn")) THENL
   [USE_THEN "jp" SUBST1_TAC THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    USE_THEN "pnz" ACCEPT_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* ML_CUT_RING_POINT: a point piTi of Ti over O kills the annihilator of the *)
(* cut, so it gives the point piA of TA, with piA (sA a) = piTi (sT a); the  *)
(* annihilator of the kernel of piA has a nonzero image; the part of A       *)
(* killed by the kernel of piA is the part of Mo killed by the kernel of     *)
(* piTi, and it is not 0.                                                    *)
(* ------------------------------------------------------------------------- *)

let ML_CUT_RING_POINT = mlxp_prove
 (mlci_point_tm,
  mlxp_corner_tac mlct_plabs THEN mlci_cut_facts_tac THEN mlci_ring_tac THEN
  mlci_kin_tac THEN mlci_point_tac_1 THEN mlci_point_tac_2 THEN
  mlci_point_tac_3 THEN MLCM_HYPS_TAC);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_cut_ring_saved_interface;;
type_invention_error := ml_aut_cut_ring_saved_tie;;
