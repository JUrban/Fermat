(* ========================================================================= *)
(* Toric dichotomy data from a semistable specialization at q                *)
(*                                                                           *)
(* The definitions of a jzero-semistable specialization of a Hecke module G  *)
(* with a Galois action at a prime q (character component group, glued Pic0  *)
(* of the special fibre and the lower level module G0) and of the toric      *)
(* dichotomy, and the theorem that the toric part Tor of the inertia         *)
(* invariants is a Hecke submodule on which Frobenius squared is q^2,        *)
(* Frobenius is q T_q, and every non-Eisenstein m-torsion element lies in    *)
(* Tor or gives m-torsion of lower level.                                    *)
(* ========================================================================= *)

needs "FLT/modcurve_eisannihil.ml";;
needs "FLT/ribbon.ml";;
needs "FLT/curvegluedpic0.ml";;

(* ------------------------------------------------------------------------- *)
(* prime_to_torsion: x is killed by some n > 0 prime to q.                   *)
(* ------------------------------------------------------------------------- *)

let prime_to_torsion = new_definition
 `prime_to_torsion q (G:B group) x <=>
    ?n. 0 < n /\ ~(q divides n) /\ group_pow G x n = group_id G`;;

(* ------------------------------------------------------------------------- *)
(* smul_invariants: the elements of G fixed by every s in the set Ig under   *)
(* the action act.                                                           *)
(* ------------------------------------------------------------------------- *)

let smul_invariants = new_definition
 `smul_invariants (Ig:K->bool) (G:B group) (act:K->B->B) =
    {x | x IN group_carrier G /\ !s. s IN Ig ==> act s x = x}`;;

(* ------------------------------------------------------------------------- *)
(* is_eventually_eisenstein: the maximal ideal m contains T_l - (l + 1)      *)
(* for all primes l outside some finite set.                                 *)
(* ------------------------------------------------------------------------- *)

let is_eventually_eisenstein = new_definition
 `is_eventually_eisenstein m <=>
    ?S. FINITE S /\
        !l. prime l /\ ~(l IN S)
            ==> ring_sub hecke_alg (hecke_gen l)
                  (poly_const integer_ring (&l + &1)) IN m`;;

(* ------------------------------------------------------------------------- *)
(* has_lower_level_torsion: the m-torsion of the lower-level module          *)
(* (G0,e0) is nonzero, with m away from S.                                   *)
(* ------------------------------------------------------------------------- *)

let has_lower_level_torsion = new_definition
 `has_lower_level_torsion S m (G0:C group,e0:((num->num)->int)->C->C) <=>
    ?y. y IN group_carrier G0 /\ ~(y = group_id G0) /\
        (!n. ring_of_num hecke_alg n IN m
             ==> e0 (ring_of_num hecke_alg n) y = group_id G0) /\
        (!l b. prime l /\ ~(l IN S) /\
               ring_sub hecke_alg (hecke_gen l) (poly_const integer_ring b) IN m
               ==> e0 (ring_sub hecke_alg (hecke_gen l)
                         (poly_const integer_ring b)) y = group_id G0)`;;

(* ------------------------------------------------------------------------- *)
(* toric_frobenius_sq: Frobenius squared acts on Tor as the q^2 power map.   *)
(* ------------------------------------------------------------------------- *)

let toric_frobenius_sq = new_definition
 `toric_frobenius_sq q (G:B group) (act:K->B->B) fb Tor <=>
    !x. x IN Tor ==> act fb (act fb x) = group_pow G x (q EXP 2)`;;

(* ------------------------------------------------------------------------- *)
(* toric_frobenius_hecke: Frobenius acts on Tor as q T_q.                    *)
(* ------------------------------------------------------------------------- *)

let toric_frobenius_hecke = new_definition
 `toric_frobenius_hecke q (e:((num->num)->int)->B->B) (act:K->B->B) fb Tor <=>
    !x. x IN Tor
        ==> act fb x =
            e (ring_mul hecke_alg (ring_of_num hecke_alg q) (hecke_gen q)) x`;;

(* ------------------------------------------------------------------------- *)
(* is_toric_dichotomy_q_guarded: for a non-Eisenstein maximal ideal m with q *)
(* a unit mod m, every inertia-fixed m-torsion element lies in Tor or        *)
(* (G0,e0) has m-torsion of lower level.                                     *)
(* ------------------------------------------------------------------------- *)

let is_toric_dichotomy_q_guarded = new_definition
 `is_toric_dichotomy_q_guarded q S (Ig:K->bool)
    (G:B group,e:((num->num)->int)->B->B) (act:K->B->B) Tor
    (G0:C group,e0:((num->num)->int)->C->C) <=>
    !m x. maximal_ideal hecke_alg m /\ ~is_eventually_eisenstein m /\
          ring_unit (quotient_ring hecke_alg m)
            (ring_of_num (quotient_ring hecke_alg m) q) /\
          x IN hecke_torsion (G,e) m /\ (!s. s IN Ig ==> act s x = x)
          ==> x IN Tor \/ has_lower_level_torsion S m (G0,e0)`;;

(* ------------------------------------------------------------------------- *)
(* jzero_semistable_specialization: the data of a semistable specialization  *)
(* of the level Nq module G at q: the nodes gs with the node permutation np  *)
(* and glue map gm, the character component map comp, the specialization sp  *)
(* to the glued Pic0 and spN from the lower level module, with their         *)
(* equivariance, kernel and surjectivity fields.                             *)
(* ------------------------------------------------------------------------- *)

let jzero_semistable_specialization = new_definition
 `jzero_semistable_specialization
    (Ig:K->bool,Fr:K->bool,act:K->J->J) N q
    (G:J group,e:((num->num)->int)->J->J)
    (G0:C group,e0:((num->num)->int)->C->C)
    (kr:A ring,lf:F ring) (hr:A->F)
    (ep:((num->num)->int)->((F->bool)frag->bool)->((F->bool)frag->bool))
    (gs,np,gm,wd,comp,sp,spN) <=>
    FINITE gs /\
    (!s. s IN gs
         ==> curve_place (kr,lf) hr (FST s) /\
             curve_place (kr,lf) hr (SND s)) /\
    (!s. s IN gs
         ==> curve_place_degree (kr,lf) hr (FST s) = 1 /\
             curve_place_degree (kr,lf) hr (SND s) = 1) /\
    (!s. s IN gs ==> np s IN gs) /\
    (!s. s IN gs ==> np (np s) = s) /\
    group_homomorphism
     (curve_glued_pic0 (kr,lf) hr gs,curve_glued_pic0 (kr,lf) hr gs) gm /\
    (!u. u IN group_carrier (product_group gs (\s. unit_group kr))
         ==> gm (curve_glued_node_unit (kr,lf) hr gs u) =
             curve_glued_node_unit (kr,lf) hr gs
              (RESTRICTION gs (\s. ring_pow kr (u (np s)) q))) /\
    group_homomorphism
     (subgroup_generated G (smul_invariants Ig G act),
      FST (character_component_group gs wd)) comp /\
    (!l x. prime l /\ ~(l divides N * q) /\ x IN smul_invariants Ig G act /\
           e (hecke_gen l) x IN smul_invariants Ig G act
           ==> comp (e (hecke_gen l) x) =
               group_pow (FST (character_component_group gs wd)) (comp x)
                 (l + 1)) /\
    (!t x. t IN ring_carrier hecke_alg /\ x IN smul_invariants Ig G act /\
           e t x IN smul_invariants Ig G act /\
           comp x = group_id (FST (character_component_group gs wd))
           ==> comp (e t x) =
               group_id (FST (character_component_group gs wd))) /\
    (!f x. Fr f /\ x IN smul_invariants Ig G act /\
           act f x IN smul_invariants Ig G act /\
           comp x = group_id (FST (character_component_group gs wd))
           ==> comp (act f x) =
               group_id (FST (character_component_group gs wd))) /\
    group_homomorphism
     (subgroup_generated G (smul_invariants Ig G act),
      curve_glued_pic0 (kr,lf) hr gs) sp /\
    (!l x. prime l /\ ~(l divides N * q) /\ x IN smul_invariants Ig G act /\
           e (hecke_gen l) x IN smul_invariants Ig G act /\
           comp x = group_id (FST (character_component_group gs wd))
           ==> curve_glued_to_pic0_pair (kr,lf) hr gs (sp (e (hecke_gen l) x)) =
               (ep (hecke_gen l)
                  (FST (curve_glued_to_pic0_pair (kr,lf) hr gs (sp x))),
                ep (hecke_gen l)
                  (SND (curve_glued_to_pic0_pair (kr,lf) hr gs (sp x))))) /\
    (!t x. t IN ring_carrier hecke_alg /\ x IN smul_invariants Ig G act /\
           e t x IN smul_invariants Ig G act /\
           comp x = group_id (FST (character_component_group gs wd)) /\
           curve_glued_to_pic0_pair (kr,lf) hr gs (sp x) =
           group_id (prod_group (curve_pic0 (kr,lf) hr) (curve_pic0 (kr,lf) hr))
           ==> curve_glued_to_pic0_pair (kr,lf) hr gs (sp (e t x)) =
               group_id
                (prod_group (curve_pic0 (kr,lf) hr) (curve_pic0 (kr,lf) hr))) /\
    (!f x. Fr f /\ x IN smul_invariants Ig G act /\
           act f x IN smul_invariants Ig G act /\
           comp x = group_id (FST (character_component_group gs wd))
           ==> sp (act f x) = gm (sp x)) /\
    (!x u. x IN smul_invariants Ig G act /\
           e (hecke_gen q) x IN smul_invariants Ig G act /\
           comp x = group_id (FST (character_component_group gs wd)) /\
           u IN group_carrier (product_group gs (\s. unit_group kr)) /\
           sp x = curve_glued_node_unit (kr,lf) hr gs u
           ==> sp (e (hecke_gen q) x) =
               curve_glued_node_unit (kr,lf) hr gs
                (RESTRICTION gs (\s. u (np s)))) /\
    (!x. x IN smul_invariants Ig G act /\ prime_to_torsion q G x /\
         comp x = group_id (FST (character_component_group gs wd)) /\
         sp x = group_id (curve_glued_pic0 (kr,lf) hr gs)
         ==> x = group_id G) /\
    (!m x. maximal_ideal hecke_alg m /\
           ring_unit (quotient_ring hecke_alg m)
             (ring_of_num (quotient_ring hecke_alg m) q) /\
           x IN hecke_torsion (G,e) m
           ==> ?p. prime p /\ ~(p = q) /\ group_pow G x p = group_id G) /\
    group_homomorphism (G0,curve_pic0 (kr,lf) hr) spN /\
    (!t y. t IN ring_carrier hecke_alg /\ y IN group_carrier G0
           ==> spN (e0 t y) = ep t (spN y)) /\
    (!y. y IN group_carrier G0 /\ prime_to_torsion q G0 y /\
         spN y = group_id (curve_pic0 (kr,lf) hr)
         ==> y = group_id G0) /\
    (!c. c IN group_carrier (curve_pic0 (kr,lf) hr) /\
         prime_to_torsion q (curve_pic0 (kr,lf) hr) c
         ==> ?y. y IN group_carrier G0 /\ prime_to_torsion q G0 y /\
                 spN y = c)`;;

(* ------------------------------------------------------------------------- *)
(* EXISTS_TORIC_DICHOTOMY_DATA_OF_JZERO_SEMISTABLE_SPECIALIZATION: under a   *)
(* jzero-semistable specialization at q (with field_extension and            *)
(* curve_has_principal_divisors of the function field) the set Tor of        *)
(* prime-to-q torsion inertia invariants x with comp x = 0 and trivial image *)
(* in the pair of Pic0s is a Hecke submodule with Frobenius squared = q^2    *)
(* and Frobenius = q T_q on it, and the q-guarded toric dichotomy holds. The *)
(* antecedent that the Galois action commutes with the Hecke action is       *)
(* discharged by the bridge to J0(N q). The 13 helpers are local lets;       *)
(* tor_to_pair_hom is a copy of a local let of FLT/curvegluedpic0.ml.        *)
(* ------------------------------------------------------------------------- *)

let EXISTS_TORIC_DICHOTOMY_DATA_OF_JZERO_SEMISTABLE_SPECIALIZATION =
  let tor_node_unit_hom = prove
     (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool).
          field_extension (k,l) h /\
          (!s. s IN gs
               ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s))
          ==> group_homomorphism
               (product_group gs (\s:(B->bool)#(B->bool). unit_group k),
                curve_glued_pic0 (k,l) h gs)
               (curve_glued_node_unit (k,l) h gs)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `curve_glued_node_unit (k,l) (h:A->B) gs =
        right_coset
         (subgroup_generated (curve_gluing_group (k,l) h gs)
                             (curve_glued_admissible (k,l) h gs))
         (curve_glued_principal (k,l) h gs INTER
          curve_glued_admissible (k,l) h gs) o
        (\u. (frag_0:(B->bool)frag,frag_0:(B->bool)frag,u))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; curve_glued_node_unit;
                    RIGHT_COSET_SUBGROUP_GENERATED];
        ALL_TAC] THEN
      REWRITE_TAC[curve_glued_pic0] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `subgroup_generated (curve_gluing_group (k,l) (h:A->B) gs)
                           (curve_glued_admissible (k,l) h gs)` THEN
      CONJ_TAC THENL
       [SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ; cgp_admissible_subgroup]
         THEN
        REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; cgp_gluing_ops;
                    FRAG_MODULE `!x:C frag. frag_add frag_0 x = x`;
                    curve_glued_admissible; IN_ELIM_THM;
                    DEST_FRAG_0; CURVE_DIVISOR_DEGREE_0; FST; SND] THEN
        REWRITE_TAC[curve_gluing_group; PROD_GROUP; IN_CROSS;
            FREE_ABELIAN_GROUP;
                    IN_ELIM_THM; FRAG_SUPPORT_0; EMPTY_SUBSET] THEN
        SIMP_TAC[PRODUCT_GROUP; UNIT_GROUP; IN_ELIM_THM];
        MATCH_MP_TAC GROUP_HOMOMORPHISM_RIGHT_COSET THEN
        MATCH_MP_TAC cgp_principal_admissible_subgroup THEN
        ASM_REWRITE_TAC[]]) in
  let tor_pt_clauses = prove
   (`(!q (G:B group). ~(q = 1) ==> prime_to_torsion q G (group_id G)) /\
     (!q (G:B group) x y.
        prime q /\ abelian_group G /\ x IN group_carrier G /\
        y IN group_carrier G /\
        prime_to_torsion q G x /\ prime_to_torsion q G y
        ==> prime_to_torsion q G (group_mul G x y)) /\
     (!q (G:B group) x.
        x IN group_carrier G /\ prime_to_torsion q G x
        ==> prime_to_torsion q G (group_inv G x)) /\
     (!q (G:B group) (H:C group) f x.
        group_homomorphism (G,H) f /\ x IN group_carrier G /\
        prime_to_torsion q G x
        ==> prime_to_torsion q H (f x))`,
    REWRITE_TAC[prime_to_torsion] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN EXISTS_TAC `1` THEN
      ASM_REWRITE_TAC[DIVIDES_ONE; GROUP_POW_ID; ARITH];
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (X_CHOOSE_TAC `n:num`) (X_CHOOSE_TAC `m:num`)))))) THEN
      EXISTS_TAC `n * m:num` THEN
      ASM_SIMP_TAC[LT_MULT; PRIME_DIVPROD_EQ] THEN
      SUBGOAL_THEN `group_pow G (x:B) (n * m) = group_id G /\
          group_pow G (y:B) (n * m) = group_id G`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [ALL_TAC; ONCE_REWRITE_TAC[MULT_SYM]] THEN
        ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID];
        ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_MUL_LID; GROUP_ID]];
      REPEAT STRIP_TAC THEN EXISTS_TAC `n:num` THEN
      ASM_SIMP_TAC[GSYM GROUP_INV_POW; GROUP_INV_ID];
      REPEAT STRIP_TAC THEN EXISTS_TAC `n:num` THEN
      FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
      SIMP_TAC[]]) in
  let tor_inv_facts = prove
   (`!(Gal:K group) Ig Fr (act:K->J->J) (G:J group) e.
       Ig SUBSET group_carrier Gal /\ (!f. Fr f ==> f IN group_carrier Gal) /\
       (!f t. Fr f /\ t IN Ig
              ==> group_mul Gal (group_inv Gal f) (group_mul Gal t f) IN Ig) /\
       module hecke_alg (G,e) /\
       (!f x. f IN group_carrier Gal /\ x IN group_carrier G
              ==> act f x IN group_carrier G) /\
       (!f x y. f IN group_carrier Gal /\ x IN group_carrier G /\
                y IN group_carrier G
                ==> act f (group_mul G x y) = group_mul G (act f x)
                    (act f y)) /\
       (!f g x. f IN group_carrier Gal /\ g IN group_carrier Gal /\
                x IN group_carrier G
                ==> act (group_mul Gal f g) x = act f (act g x)) /\
       (!f t x. f IN group_carrier Gal /\ t IN ring_carrier hecke_alg /\
                x IN group_carrier G
                ==> act f (e t x) = e t (act f x))
       ==> (!f. f IN group_carrier Gal ==> group_homomorphism (G,G) (act f)) /\
           smul_invariants Ig G act subgroup_of G /\
           (!t x. t IN ring_carrier hecke_alg /\ x IN smul_invariants Ig G act
                  ==> e t x IN smul_invariants Ig G act) /\
           (!f x. Fr f /\ x IN smul_invariants Ig G act
                  ==> act f x IN smul_invariants Ig G act)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!f. f IN group_carrier Gal ==>
        group_homomorphism (G,G) ((act:K->J->J) f)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_MESON_TAC[];
      ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[smul_invariants; IN_ELIM_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `!s. s IN Ig ==> group_homomorphism (G,G) ((act:K->J->J) s)`
      MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[group_homomorphism] THEN DISCH_TAC THEN
      REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
      SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
       [ASM_MESON_TAC[MODULE_SMUL]; ALL_TAC] THEN
      X_GEN_TAC `s:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(s:K) IN group_carrier Gal` ASSUME_TAC THENL
       [FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC);
        ALL_TAC] THEN
      ASM_SIMP_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `(f:K) IN group_carrier Gal` ASSUME_TAC THENL
       [FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC);
        ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `s:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(s:K) IN group_carrier Gal` ASSUME_TAC THENL
       [FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC);
        ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul Gal (group_inv Gal f) (group_mul Gal s f) IN (Ig:K->bool)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul Gal (s:K) f =
        group_mul Gal f (group_mul Gal (group_inv Gal f) (group_mul Gal s f))`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_RINV;
                     GROUP_MUL_LID];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(act:K->J->J) s (act f x) = act (group_mul Gal s f) x`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th]) THEN
      TRANS_TAC EQ_TRANS
       `(act:K->J->J) f
          (act (group_mul Gal (group_inv Gal f) (group_mul Gal s f)) x)` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
          ASM_SIMP_TAC[GROUP_INV; GROUP_MUL] THEN NO_TAC);
        AP_TERM_TAC THEN ASM_SIMP_TAC[]]]) in
  let tor_glue_facts = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) np gm q.
       field_extension (k,l) h /\
       (!s. s IN gs
            ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
       (!s. s IN gs ==> np s IN gs) /\ (!s. s IN gs ==> np (np s) = s) /\
       group_homomorphism
        (curve_glued_pic0 (k,l) h gs,curve_glued_pic0 (k,l) h gs) gm /\
       (!u. u IN group_carrier (product_group gs (\s. unit_group k))
            ==> gm (curve_glued_node_unit (k,l) h gs u) =
                curve_glued_node_unit (k,l) h gs
                 (RESTRICTION gs (\s. ring_pow k (u (np s)) q)))
       ==> !u. u IN group_carrier (product_group gs (\s. unit_group k))
               ==> RESTRICTION gs (\s. u (np s)) IN
                   group_carrier (product_group gs (\s. unit_group k)) /\
                   gm (curve_glued_node_unit (k,l) h gs u) =
                   group_pow (curve_glued_pic0 (k,l) h gs)
                    (curve_glued_node_unit (k,l) h gs
                      (RESTRICTION gs (\s. u (np s)))) q /\
                   gm (gm (curve_glued_node_unit (k,l) h gs u)) =
                   group_pow (curve_glued_pic0 (k,l) h gs)
                    (curve_glued_node_unit (k,l) h gs u) (q EXP 2)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> match CONJUNCTS th with
     [fe;pl;npin;npnp;gmh;gmeq] ->
      let nuh = MP (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                            `gs:(B->bool)#(B->bool)->bool`] tor_node_unit_hom)
                   (CONJ fe pl) in
      let nuc = TAC_PROOF
       (([],`!w. w IN group_carrier
                   (product_group gs
                       (\s:(B->bool)#(B->bool). unit_group (k:A ring)))
             ==> curve_glued_node_unit (k,l) (h:A->B) gs w IN
                 group_carrier (curve_glued_pic0 (k,l) h gs)`),
        MP_TAC nuh THEN
            REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        MESON_TAC[]) in
      let mem = TAC_PROOF
       (([],`!u. u IN group_carrier
                   (product_group gs
                       (\s:(B->bool)#(B->bool). unit_group (k:A ring)))
             ==> RESTRICTION gs
                  (\s. u ((np:(B->bool)#(B->bool)->(B->bool)#(B->bool)) s)) IN
                 group_carrier (product_group gs (\s. unit_group k))`),
        REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT;
            RESTRICTION_IN_EXTENSIONAL] THEN
        BETA_TAC THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[RESTRICTION; npin;
            REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]) in
      let e2 = TAC_PROOF
       (([],`!u. u IN group_carrier
                   (product_group gs
                       (\s:(B->bool)#(B->bool). unit_group (k:A ring)))
             ==> gm (curve_glued_node_unit (k,l) (h:A->B) gs u) =
                 group_pow (curve_glued_pic0 (k,l) h gs)
                  (curve_glued_node_unit (k,l) h gs
                    (RESTRICTION gs
                     (\s. u ((np:(B->bool)#(B->bool)->(B->bool)#(B->bool)) s))))
                         q`),
        X_GEN_TAC `u:(B->bool)#(B->bool)->A` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[gmeq; GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW nuh); mem] THEN
        AP_TERM_TAC THEN
        SIMP_TAC[GROUP_POW_PRODUCT_GROUP; UNIT_GROUP_POW; RESTRICTION_EXTENSION;
                 RESTRICTION]) in
      let r = TAC_PROOF
       (([],`!u. u IN group_carrier
                   (product_group gs
                       (\s:(B->bool)#(B->bool). unit_group (k:A ring)))
             ==> RESTRICTION gs
                  (\s. RESTRICTION gs
                       (\s. u ((np:(B->bool)#(B->bool)->(B->bool)#(B->bool)) s))
                       (np s)) = u`),
        REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT;
            GEN_REWRITE_RULE (BINDER_CONV o BINDER_CONV o LAND_CONV) [IN]
                      IN_EXTENSIONAL;
                    FUN_EQ_THM; RESTRICTION] THEN
        BETA_TAC THEN REPEAT STRIP_TAC THEN
        ASM_CASES_TAC `(x:(B->bool)#(B->bool)) IN gs` THEN
            ASM_SIMP_TAC[npin; npnp]) in
      X_GEN_TAC `u:(B->bool)#(B->bool)->A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[mem; e2] THEN
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW gmh; nuc; mem; e2; r;
                   GROUP_POW_POW; EXP_2]
     | _ -> failwith "tor_glue_facts: conjuncts")) in
  let tor_kernel_route = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool) c.
       field_extension (k,l) h /\ FINITE gs /\
       (!s. s IN gs
            ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
       (!s. s IN gs
            ==> curve_place_degree (k,l) h (FST s) = 1 /\
                curve_place_degree (k,l) h (SND s) = 1) /\
       c IN group_carrier (curve_glued_pic0 (k,l) h gs)
       ==> (curve_glued_to_pic0_pair (k,l) h gs c =
            group_id (prod_group (curve_pic0 (k,l) h) (curve_pic0 (k,l) h)) <=>
            ?u. u IN group_carrier (product_group gs (\s. unit_group k)) /\
                c = curve_glued_node_unit (k,l) h gs u)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`]
      CURVE_GLUED_TO_PIC0_PAIR_KERNEL) THEN
    ASM_REWRITE_TAC[group_kernel; group_image; EXTENSION; IN_ELIM_THM;
                    IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC
     `c:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)->bool`) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]) in
  let tor_ctx = prove
   (`!(Gal:K group) Ig Fr (act:K->J->J) fb N q S (G:J group) e (G0:C group) e0
     (kr:A ring) (lf:F ring) hr ep gs np gm wd comp sp spN.
       ~(N = 0) /\ prime q /\ FINITE S /\
       (!l. prime l /\ l divides N * q ==> l IN S) /\
       Ig SUBSET group_carrier Gal /\ (!f. Fr f ==> f IN group_carrier Gal) /\
       Fr fb /\
       (!f t. Fr f /\ t IN Ig
              ==> group_mul Gal (group_inv Gal f) (group_mul Gal t f) IN Ig) /\
       module hecke_alg (G,e) /\ module hecke_alg (G0,e0) /\
       module hecke_alg (curve_pic0 (kr,lf) hr,ep) /\
       (!f x. f IN group_carrier Gal /\ x IN group_carrier G
              ==> act f x IN group_carrier G) /\
       (!f x y. f IN group_carrier Gal /\ x IN group_carrier G /\
                y IN group_carrier G
                ==> act f (group_mul G x y) = group_mul G (act f x)
                    (act f y)) /\
       (!x. x IN group_carrier G ==> act (group_id Gal) x = x) /\
       (!f g x. f IN group_carrier Gal /\ g IN group_carrier Gal /\
                x IN group_carrier G
                ==> act (group_mul Gal f g) x = act f (act g x)) /\
       (!f t x. f IN group_carrier Gal /\ t IN ring_carrier hecke_alg /\
                x IN group_carrier G
                ==> act f (e t x) = e t (act f x)) /\
       field_extension (kr,lf) hr /\
       jzero_semistable_specialization (Ig,Fr,act) N q (G,e) (G0,e0)
         (kr,lf) hr ep (gs,np,gm,wd,comp,sp,spN)
       ==> abelian_group G /\
           smul_invariants Ig G act subgroup_of G /\
           (!f. f IN group_carrier Gal ==> group_homomorphism (G,G) (act f)) /\
           (!t x. t IN ring_carrier hecke_alg /\ x IN smul_invariants Ig G act
                  ==> e t x IN smul_invariants Ig G act) /\
           (!f x. Fr f /\ x IN smul_invariants Ig G act
                  ==> act f x IN smul_invariants Ig G act) /\
           (!x. x IN smul_invariants Ig G act
                ==> comp x IN group_carrier (FST
                    (character_component_group gs wd)) /\
                    sp x IN group_carrier (curve_glued_pic0 (kr,lf) hr gs)) /\
           (!x y. x IN smul_invariants Ig G act /\ y IN smul_invariants Ig G act
                  ==> comp (group_div G x y) =
                      group_div (FST (character_component_group gs wd))
                        (comp x) (comp y) /\
                      sp (group_div G x y) =
                      group_div (curve_glued_pic0 (kr,lf) hr gs)
                          (sp x) (sp y)) /\
           (!x n. x IN smul_invariants Ig G act
                  ==> comp (group_pow G x n) =
                      group_pow (FST (character_component_group gs wd))
                          (comp x) n /\
                      sp (group_pow G x n) =
                      group_pow (curve_glued_pic0 (kr,lf) hr gs) (sp x) n) /\
           (!x y. x IN group_carrier G /\ y IN group_carrier G /\
                  prime_to_torsion q G x /\ prime_to_torsion q G y
                  ==> prime_to_torsion q G (group_div G x y)) /\
           (!x n. x IN group_carrier G /\ prime_to_torsion q G x
                  ==> prime_to_torsion q G (group_pow G x n)) /\
           (!f x. f IN group_carrier Gal /\ x IN group_carrier G /\
                  prime_to_torsion q G x
                  ==> prime_to_torsion q G (act f x))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[jzero_semistable_specialization] THEN
    STRIP_TAC THEN
    UNDISCH_THEN
     `!x. x IN smul_invariants Ig G (act:K->J->J) /\ prime_to_torsion q G x /\
          comp x = group_id (FST (character_component_group
                                   (gs:(F->bool)#(F->bool)->bool) wd)) /\
          sp x = group_id (curve_glued_pic0 (kr:A ring,lf) hr gs)
          ==> x = group_id G`
     (K ALL_TAC) THEN
    MP_TAC(ISPECL [`Gal:K group`; `Ig:K->bool`; `Fr:K->bool`; `act:K->J->J`;
                   `G:J group`; `e:((num->num)->int)->J->J`] tor_inv_facts) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASSUM_LIST(fun ths ->
      let hs = filter (fun th -> name_of(fst(strip_comb(concl th))) =
                                 "group_homomorphism") ths in
      let sg = find (fun th -> name_of(fst(strip_comb(concl th))) =
                               "subgroup_of") ths in
      MAP_EVERY (ASSUME_TAC o SIMP_RULE[GROUP_DIV_SUBGROUP_GENERATED;
        GROUP_POW_SUBGROUP_GENERATED; CARRIER_SUBGROUP_GENERATED_SUBGROUP; sg])
       (map (MATCH_MP GROUP_HOMOMORPHISM_DIV) hs @
        map (MATCH_MP GROUP_HOMOMORPHISM_POW) hs @
        map (fun th -> CONJUNCT1(REWRITE_RULE[group_homomorphism; SUBSET;
                                              FORALL_IN_IMAGE] th)) hs)) THEN
    REPEAT CONJ_TAC THENL
     [(FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP));
      (ASM_REWRITE_TAC[]);
      (ASM_REWRITE_TAC[]);
      (ASM_REWRITE_TAC[]);
      (ASM_REWRITE_TAC[]);
      (ASM_SIMP_TAC[]);
      (ASM_SIMP_TAC[]);
      (ASM_SIMP_TAC[]);
      (REPEAT STRIP_TAC THEN REWRITE_TAC[group_div] THEN
      MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 tor_pt_clauses)) THEN
      ASM_SIMP_TAC[GROUP_INV;
          CONJUNCT1(CONJUNCT2(CONJUNCT2 tor_pt_clauses))] THEN
      FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP));
      (MAP_EVERY X_GEN_TAC [`x:J`; `n:num`] THEN
          REWRITE_TAC[prime_to_torsion] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `m:num`)) THEN
      EXISTS_TAC `m:num` THEN ASM_SIMP_TAC[GROUP_POW_POW] THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GSYM GROUP_POW_POW; GROUP_POW_ID]);
      (REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 tor_pt_clauses))) THEN
      EXISTS_TAC `G:J group` THEN ASM_SIMP_TAC[])]) in
  let tor_frob_sq = prove
   (`!(Gal:K group) Ig Fr (act:K->J->J) fb N q S (G:J group) e (G0:C group) e0
     (kr:A ring) (lf:F ring) hr ep gs np gm wd comp sp spN.
       ~(N = 0) /\ prime q /\ FINITE S /\
       (!l. prime l /\ l divides N * q ==> l IN S) /\
       Ig SUBSET group_carrier Gal /\ (!f. Fr f ==> f IN group_carrier Gal) /\
       Fr fb /\
       (!f t. Fr f /\ t IN Ig
              ==> group_mul Gal (group_inv Gal f) (group_mul Gal t f) IN Ig) /\
       module hecke_alg (G,e) /\ module hecke_alg (G0,e0) /\
       module hecke_alg (curve_pic0 (kr,lf) hr,ep) /\
       (!f x. f IN group_carrier Gal /\ x IN group_carrier G
              ==> act f x IN group_carrier G) /\
       (!f x y. f IN group_carrier Gal /\ x IN group_carrier G /\
                y IN group_carrier G
                ==> act f (group_mul G x y) = group_mul G (act f x)
                    (act f y)) /\
       (!x. x IN group_carrier G ==> act (group_id Gal) x = x) /\
       (!f g x. f IN group_carrier Gal /\ g IN group_carrier Gal /\
                x IN group_carrier G
                ==> act (group_mul Gal f g) x = act f (act g x)) /\
       (!f t x. f IN group_carrier Gal /\ t IN ring_carrier hecke_alg /\
                x IN group_carrier G
                ==> act f (e t x) = e t (act f x)) /\
       field_extension (kr,lf) hr /\
       jzero_semistable_specialization (Ig,Fr,act) N q (G,e) (G0,e0)
         (kr,lf) hr ep (gs,np,gm,wd,comp,sp,spN)
       ==> !x. x IN group_carrier G /\ prime_to_torsion q G x /\
               x IN smul_invariants Ig G act /\
               comp x = group_id (FST (character_component_group gs wd)) /\
               curve_glued_to_pic0_pair (kr,lf) hr gs (sp x) =
               group_id (prod_group (curve_pic0 (kr,lf) hr)
                                    (curve_pic0 (kr,lf) hr))
               ==> act fb (act fb x) = group_pow G x (q EXP 2)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC(MATCH_MP tor_ctx th) THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[jzero_semistable_specialization] th)) THEN
    UNDISCH_THEN
     `!x. x IN smul_invariants Ig G (act:K->J->J) /\ prime_to_torsion q G x /\
          comp x = group_id (FST (character_component_group
                                   (gs:(F->bool)#(F->bool)->bool) wd)) /\
          sp x = group_id (curve_glued_pic0 (kr:A ring,lf) hr gs)
          ==> x = group_id G`
     (LABEL_TAC "ker" o EQT_INTRO) THEN
    X_GEN_TAC `x:J` THEN STRIP_TAC THEN
    SUBGOAL_THEN `!y:J. y IN smul_invariants Ig G (act:K->J->J)
                        ==> y IN group_carrier G` ASSUME_TAC THENL
     [REWRITE_TAC[smul_invariants; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(act:K->J->J) fb (x:J) IN smul_invariants Ig G
        (act:K->J->J) /\
                  act fb (act fb x) IN smul_invariants Ig G act`
     STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `comp ((act:K->J->J) fb (x:J)) =
       group_id (FST (character_component_group
                       (gs:(F->bool)#(F->bool)->bool) wd))` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC);
      ALL_TAC] THEN
    SUBGOAL_THEN `comp ((act:K->J->J) fb (act fb x)) =
       group_id (FST (character_component_group
                       (gs:(F->bool)#(F->bool)->bool) wd))` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(sp:J->(F->bool)frag#(F->bool)frag#((F->bool)#(F->bool)->A)->bool)
       ((act:K->J->J) fb (x:J)) = gm (sp x)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(sp:J->(F->bool)frag#(F->bool)frag#((F->bool)#(F->bool)->A)->bool)
       ((act:K->J->J) fb (act fb x)) = gm (sp (act fb x))` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`kr:A ring`; `lf:F ring`; `hr:A->F`;
                   `gs:(F->bool)#(F->bool)->bool`;
                   `(sp:J->(F->bool)frag#(F->bool)frag#((F->bool)#(F->bool)->
                       A)->bool)
                    x`] tor_kernel_route) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:(F->bool)#(F->bool)->A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`kr:A ring`; `lf:F ring`; `hr:A->F`;
                   `gs:(F->bool)#(F->bool)->bool`;
                   `np:(F->bool)#(F->bool)->(F->bool)#(F->bool)`;
                   `gm:((F->bool)frag#(F->bool)frag#((F->bool)#(F->bool)->A)->
                       bool)
                       ->((F->bool)frag#(F->bool)frag#((F->bool)#(F->bool)->
                           A)->bool)`;
                   `q:num`] tor_glue_facts) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC
        `u:(F->bool)#(F->bool)->A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
    FIRST_X_ASSUM(K ALL_TAC o check (can (find_term (fun t -> is_const t &&
      name_of t = "ring_pow")) o concl)) THEN
    SUBGOAL_THEN `(fb:K) IN group_carrier Gal` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `prime_to_torsion q G ((act:K->J->J) fb (act fb x)) /\
                  prime_to_torsion q G (group_pow G (x:J) (q EXP 2))`
     STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `curve_glued_node_unit (kr,lf) (hr:A->F) gs u IN
                  group_carrier (curve_glued_pic0 (kr,lf) hr gs)`
                      ASSUME_TAC THENL
     [UNDISCH_TAC
       `(sp:J->(F->bool)frag#(F->bool)frag#((F->bool)#(F->bool)->A)->bool) x =
        curve_glued_node_unit (kr,lf) (hr:A->F) gs u` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_div G ((act:K->J->J) fb (act fb x)) (group_pow G x (q EXP 2)) =
      group_id G` MP_TAC THENL
     [(USE_THEN "ker" (MATCH_MP_TAC o EQT_ELIM) THEN
      ASM_SIMP_TAC[IN_SUBGROUP_DIV; IN_SUBGROUP_POW; GROUP_POW_ID;
                   GROUP_DIV_REFL; GROUP_ID; GROUP_POW]);
      (ASM_SIMP_TAC[GROUP_DIV_EQ_ID; GROUP_POW])]) in
  let tor_frob_hecke = prove
   (`!(Gal:K group) Ig Fr (act:K->J->J) fb N q S (G:J group) e (G0:C group) e0
     (kr:A ring) (lf:F ring) hr ep gs np gm wd comp sp spN.
       ~(N = 0) /\ prime q /\ FINITE S /\
       (!l. prime l /\ l divides N * q ==> l IN S) /\
       Ig SUBSET group_carrier Gal /\ (!f. Fr f ==> f IN group_carrier Gal) /\
       Fr fb /\
       (!f t. Fr f /\ t IN Ig
              ==> group_mul Gal (group_inv Gal f) (group_mul Gal t f) IN Ig) /\
       module hecke_alg (G,e) /\ module hecke_alg (G0,e0) /\
       module hecke_alg (curve_pic0 (kr,lf) hr,ep) /\
       (!f x. f IN group_carrier Gal /\ x IN group_carrier G
              ==> act f x IN group_carrier G) /\
       (!f x y. f IN group_carrier Gal /\ x IN group_carrier G /\
                y IN group_carrier G
                ==> act f (group_mul G x y) = group_mul G (act f x)
                    (act f y)) /\
       (!x. x IN group_carrier G ==> act (group_id Gal) x = x) /\
       (!f g x. f IN group_carrier Gal /\ g IN group_carrier Gal /\
                x IN group_carrier G
                ==> act (group_mul Gal f g) x = act f (act g x)) /\
       (!f t x. f IN group_carrier Gal /\ t IN ring_carrier hecke_alg /\
                x IN group_carrier G
                ==> act f (e t x) = e t (act f x)) /\
       field_extension (kr,lf) hr /\
       jzero_semistable_specialization (Ig,Fr,act) N q (G,e) (G0,e0)
         (kr,lf) hr ep (gs,np,gm,wd,comp,sp,spN)
       ==> !x. x IN group_carrier G /\ prime_to_torsion q G x /\
               x IN smul_invariants Ig G act /\
               comp x = group_id (FST (character_component_group gs wd)) /\
               curve_glued_to_pic0_pair (kr,lf) hr gs (sp x) =
               group_id (prod_group (curve_pic0 (kr,lf) hr)
                                    (curve_pic0 (kr,lf) hr))
               ==> act fb x =
                   e (ring_mul hecke_alg (ring_of_num hecke_alg q)
                       (hecke_gen q))
                     x`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC(MATCH_MP tor_ctx th) THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[jzero_semistable_specialization] th)) THEN
    UNDISCH_THEN
     `!x. x IN smul_invariants Ig G (act:K->J->J) /\ prime_to_torsion q G x /\
          comp x = group_id (FST (character_component_group
                                   (gs:(F->bool)#(F->bool)->bool) wd)) /\
          sp x = group_id (curve_glued_pic0 (kr:A ring,lf) hr gs)
          ==> x = group_id G`
     (LABEL_TAC "ker" o EQT_INTRO) THEN
    X_GEN_TAC `x:J` THEN STRIP_TAC THEN
    SUBGOAL_THEN `!y:J. y IN smul_invariants Ig G (act:K->J->J)
                        ==> y IN group_carrier G` ASSUME_TAC THENL
     [REWRITE_TAC[smul_invariants; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!n. prime n ==> hecke_gen n IN ring_carrier hecke_alg`
     ASSUME_TAC THENL
     [REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `hecke_gen q IN ring_carrier hecke_alg` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(fb:K) IN group_carrier Gal` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(act:K->J->J) fb x IN smul_invariants Ig G act /\
                  (e:((num->num)->int)->J->J) (hecke_gen q) x IN
                  smul_invariants Ig G act`
     STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `comp ((act:K->J->J) fb x) =
       group_id (FST (character_component_group
                       (gs:(F->bool)#(F->bool)->bool) wd))` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC);
      ALL_TAC] THEN
    SUBGOAL_THEN `comp ((e:((num->num)->int)->J->J) (hecke_gen q) x) =
       group_id (FST (character_component_group
                       (gs:(F->bool)#(F->bool)->bool) wd))` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(sp:J->(F->bool)frag#(F->bool)frag#((F->bool)#(F->bool)->A)->bool)
       ((act:K->J->J) fb x) = gm (sp x)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`kr:A ring`; `lf:F ring`; `hr:A->F`;
                   `gs:(F->bool)#(F->bool)->bool`;
                   `(sp:J->(F->bool)frag#(F->bool)frag#((F->bool)#(F->bool)->
                       A)->bool)
                    x`] tor_kernel_route) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:(F->bool)#(F->bool)->A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`kr:A ring`; `lf:F ring`; `hr:A->F`;
                   `gs:(F->bool)#(F->bool)->bool`;
                   `np:(F->bool)#(F->bool)->(F->bool)#(F->bool)`;
                   `gm:((F->bool)frag#(F->bool)frag#((F->bool)#(F->bool)->A)->
                       bool)
                       ->((F->bool)frag#(F->bool)frag#((F->bool)#(F->bool)->
                           A)->bool)`;
                   `q:num`] tor_glue_facts) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC
        `u:(F->bool)#(F->bool)->A`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                         ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
    FIRST_X_ASSUM(K ALL_TAC o check (can (find_term (fun t -> is_const t &&
      name_of t = "ring_pow")) o concl)) THEN
    SUBGOAL_THEN
     `(sp:J->(F->bool)frag#(F->bool)frag#((F->bool)#(F->bool)->A)->bool)
       ((e:((num->num)->int)->J->J) (hecke_gen q) x) =
      curve_glued_node_unit (kr,lf) (hr:A->F) gs
       (RESTRICTION gs (\s. u
           ((np:(F->bool)#(F->bool)->(F->bool)#(F->bool)) s)))`
     ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_glued_node_unit (kr,lf) (hr:A->F) gs
       (RESTRICTION gs (\s. u
           ((np:(F->bool)#(F->bool)->(F->bool)#(F->bool)) s)))
      IN group_carrier (curve_glued_pic0 (kr,lf) hr gs)` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(sp:J->(F->bool)frag#(F->bool)frag#((F->bool)#(F->bool)->A)->bool)
         ((e:((num->num)->int)->J->J) (hecke_gen q) x) =
        curve_glued_node_unit (kr,lf) (hr:A->F) gs
         (RESTRICTION gs
           (\s. u ((np:(F->bool)#(F->bool)->(F->bool)#(F->bool)) s)))` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:((num->num)->int)->J->J)
        (ring_mul hecke_alg (ring_of_num hecke_alg q) (hecke_gen q)) x =
      group_pow G (e (hecke_gen q) x) q` SUBST1_TAC THENL
     [ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL
        (ASSUME `module hecke_alg (G:J group,e:((num->num)->int)->J->J)`);
       MATCH_MP MODULE_OF_NUM_SMUL
        (ASSUME `module hecke_alg (G:J group,e:((num->num)->int)->J->J)`);
       RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `prime_to_torsion q G ((e:((num->num)->int)->J->J) (hecke_gen q) x)`
     ASSUME_TAC THENL
     [MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 tor_pt_clauses))) THEN
      EXISTS_TAC `G:J group` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
      EXISTS_TAC `hecke_alg` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `prime_to_torsion q G ((act:K->J->J) fb x) /\
                  prime_to_torsion q G
                   (group_pow G
                       ((e:((num->num)->int)->J->J) (hecke_gen q) x) q)`
     STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_div G ((act:K->J->J) fb x)
        (group_pow G ((e:((num->num)->int)->J->J) (hecke_gen q) x) q) =
      group_id G` MP_TAC THENL
     [(USE_THEN "ker" (MATCH_MP_TAC o EQT_ELIM) THEN
      ASM_SIMP_TAC[IN_SUBGROUP_DIV; IN_SUBGROUP_POW; GROUP_POW_ID;
                   GROUP_DIV_REFL; GROUP_ID; GROUP_POW]);
      (ASM_SIMP_TAC[GROUP_DIV_EQ_ID; GROUP_POW])]) in
  let tor_comp_zero = prove
   (`!(Gal:K group) Ig Fr (act:K->J->J) fb N q S (G:J group) e (G0:C group) e0
     (kr:A ring) (lf:F ring) hr ep gs np gm wd comp sp spN.
       ~(N = 0) /\ prime q /\ FINITE S /\
       (!l. prime l /\ l divides N * q ==> l IN S) /\
       Ig SUBSET group_carrier Gal /\ (!f. Fr f ==> f IN group_carrier Gal) /\
       Fr fb /\
       (!f t. Fr f /\ t IN Ig
              ==> group_mul Gal (group_inv Gal f) (group_mul Gal t f) IN Ig) /\
       module hecke_alg (G,e) /\ module hecke_alg (G0,e0) /\
       module hecke_alg (curve_pic0 (kr,lf) hr,ep) /\
       (!f x. f IN group_carrier Gal /\ x IN group_carrier G
              ==> act f x IN group_carrier G) /\
       (!f x y. f IN group_carrier Gal /\ x IN group_carrier G /\
                y IN group_carrier G
                ==> act f (group_mul G x y) = group_mul G (act f x)
                    (act f y)) /\
       (!x. x IN group_carrier G ==> act (group_id Gal) x = x) /\
       (!f g x. f IN group_carrier Gal /\ g IN group_carrier Gal /\
                x IN group_carrier G
                ==> act (group_mul Gal f g) x = act f (act g x)) /\
       (!f t x. f IN group_carrier Gal /\ t IN ring_carrier hecke_alg /\
                x IN group_carrier G
                ==> act f (e t x) = e t (act f x)) /\
       field_extension (kr,lf) hr /\
       jzero_semistable_specialization (Ig,Fr,act) N q (G,e) (G0,e0)
         (kr,lf) hr ep (gs,np,gm,wd,comp,sp,spN)
       ==> !m x. maximal_ideal hecke_alg m /\ ~is_eventually_eisenstein m /\
                 x IN hecke_torsion (G,e) m /\ x IN smul_invariants Ig G act
                 ==> comp x = group_id (FST (character_component_group gs wd))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC(MATCH_MP tor_ctx th) THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[jzero_semistable_specialization] th)) THEN
    UNDISCH_THEN
     `!x. x IN smul_invariants Ig G (act:K->J->J) /\ prime_to_torsion q G x /\
          comp x = group_id (FST (character_component_group
                                   (gs:(F->bool)#(F->bool)->bool) wd)) /\
          sp x = group_id (curve_glued_pic0 (kr:A ring,lf) hr gs)
          ==> x = group_id G`
     (K ALL_TAC) THEN
    MAP_EVERY X_GEN_TAC [`m:((num->num)->int)->bool`; `x:J`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!y:J. y IN smul_invariants Ig G (act:K->J->J)
                        ==> y IN group_carrier G` ASSUME_TAC THENL
     [REWRITE_TAC[smul_invariants; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `~is_eventually_eisenstein (m:((num->num)->int)->bool)` THEN
    REWRITE_TAC[is_eventually_eisenstein; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `{l:num | l <= N * q}`) THEN
    REWRITE_TAC[FINITE_NUMSEG_LE; IN_ELIM_THM; NOT_FORALL_THM; NOT_IMP;
        NOT_LE] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~((l:num) divides (N:num) * (q:num))` ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ; GSYM NOT_LT];
      ALL_TAC] THEN
    SUBGOAL_THEN `hecke_gen l IN ring_carrier hecke_alg` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
         ALL_TAC] THEN
    SUBGOAL_THEN `poly_const integer_ring (&l + &1) = ring_of_num
        hecke_alg (l + 1)`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[hecke_alg; RING_OF_NUM_POLY_RING; INTEGER_RING_OF_NUM;
                  INT_OF_NUM_ADD];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub hecke_alg (hecke_gen l)
        (ring_of_num hecke_alg (l + 1))
                  IN ring_carrier hecke_alg` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_OF_NUM]; ALL_TAC] THEN
    SUBGOAL_THEN `(e:((num->num)->int)->J->J) (hecke_gen l) x IN
                  smul_invariants Ig G (act:K->J->J)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:((num->num)->int)->J->J)
        (ring_sub hecke_alg (hecke_gen l) (ring_of_num hecke_alg (l + 1))) x IN
      smul_invariants Ig G (act:K->J->J) /\
      comp (e (ring_sub hecke_alg (hecke_gen l)
          (ring_of_num hecke_alg (l + 1))) x) =
      group_id (FST (character_component_group
                      (gs:(F->bool)#(F->bool)->bool) wd))`
     STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(e:((num->num)->int)->J->J)
          (ring_sub hecke_alg (hecke_gen l) (ring_of_num hecke_alg (l + 1))) x =
        group_div G (e (hecke_gen l) x) (group_pow G x (l + 1))`
       SUBST1_TAC THENL
       [ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL
          (ASSUME `module hecke_alg (G:J group,e:((num->num)->int)->J->J)`);
         MATCH_MP MODULE_OF_NUM_SMUL
          (ASSUME `module hecke_alg (G:J group,e:((num->num)->int)->J->J)`);
         RING_OF_NUM];
        ASM_SIMP_TAC[IN_SUBGROUP_DIV; IN_SUBGROUP_POW; GROUP_DIV_REFL;
            GROUP_POW]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`hecke_alg`; `m:((num->num)->int)->bool`;
      `ring_sub hecke_alg (hecke_gen l) (ring_of_num hecke_alg (l + 1))`]
      MAXIMAL_IDEAL_INVERSE_MOD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:(num->num)->int` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(e:((num->num)->int)->J->J) r
        (e (ring_sub hecke_alg (hecke_gen l)
            (ring_of_num hecke_alg (l + 1))) x) =
      x` (SUBST1_TAC o SYM) THENL
     [(UNDISCH_TAC `x IN hecke_torsion (G:J
         group,e:((num->num)->int)->J->J) m` THEN
      REWRITE_TAC[hecke_torsion; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC
       `ring_sub hecke_alg
          (ring_mul hecke_alg r
            (ring_sub hecke_alg (hecke_gen l) (ring_of_num hecke_alg (l + 1))))
          (ring_1 hecke_alg)` o CONJUNCT2) THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL
          (ASSUME `module hecke_alg (G:J group,e:((num->num)->int)->J->J)`);
        MATCH_MP MODULE_MUL_SMUL
          (ASSUME `module hecke_alg (G:J group,e:((num->num)->int)->J->J)`);
        MATCH_MP MODULE_1_SMUL
          (ASSUME `module hecke_alg (G:J group,e:((num->num)->int)->J->J)`);
        RING_MUL; RING_1; GROUP_DIV_EQ_ID]);
      (FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_SIMP_TAC[] THEN
          NO_TAC))]) in
  let tor_to_pair_hom = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool).
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        FINITE gs /\
        (!s. s IN gs
             ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s))
        ==> group_homomorphism
             (curve_glued_pic0 (k,l) h gs,
              prod_group (curve_pic0 (k,l) h) (curve_pic0 (k,l) h))
             (curve_glued_to_pic0_pair (k,l) h gs)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `gs:(B->bool)#(B->bool)->bool`]
                    CURVE_GLUED_TO_PIC0_PAIR_SURJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[SUBSET_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`] cgp_pic0_carrier) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)` THEN
    DISCH_TAC THEN
    X_GEN_TAC `y:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`]
                  cgp_principal_admissible_subgroup) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `gs:(B->bool)#(B->bool)->bool`]
                  cgp_admissible_subgroup) THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_mul (curve_gluing_group (k,l) (h:A->B) gs) x y IN
      curve_glued_admissible (k,l) h gs`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `curve_glued_admissible (k,l) (h:A->B) gs subgroup_of
        curve_gluing_group (k,l) h gs` THEN
      REWRITE_TAC[subgroup_of] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (curve_glued_pic0 (k,l) (h:A->B) gs)
        (right_coset (curve_gluing_group (k,l) h gs)
          (curve_glued_principal (k,l) h gs INTER
           curve_glued_admissible (k,l) h gs) x)
        (right_coset (curve_gluing_group (k,l) h gs)
          (curve_glued_principal (k,l) h gs INTER
           curve_glued_admissible (k,l) h gs) y) =
      right_coset (curve_gluing_group (k,l) h gs)
          (curve_glued_principal (k,l) h gs INTER
           curve_glued_admissible (k,l) h gs)
          (group_mul (curve_gluing_group (k,l) h gs) x y)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`subgroup_generated (curve_gluing_group (k,l) (h:A->B) gs)
                            (curve_glued_admissible (k,l) h gs)`;
        `curve_glued_principal (k,l) (h:A->B) gs INTER
         curve_glued_admissible (k,l) h gs`;
        `x:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)`;
        `y:(B->bool)frag#(B->bool)frag#((B->bool)#(B->bool)->A)`]
       QUOTIENT_GROUP_MUL) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   RIGHT_COSET_SUBGROUP_GENERATED; curve_glued_pic0] THEN
      REWRITE_TAC[SUBGROUP_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN curve_glued_admissible (k,l) (h:A->B) gs
          ==> FST z IN group_carrier
                        (free_abelian_group {w | curve_place (k,l) h w}) /\
              FST(SND z) IN group_carrier
                        (free_abelian_group {w | curve_place (k,l) h w}) /\
              curve_divisor_degree (k,l) h (FST z) = &0 /\
              curve_divisor_degree (k,l) h (FST(SND z)) = &0`
    ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; curve_glued_admissible; IN_ELIM_THM;
                  curve_gluing_group; PROD_GROUP; IN_CROSS; FST; SND] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[cgp_to_pair_mk] THEN
    REWRITE_TAC[PROD_GROUP] THEN CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[cgp_gluing_ops; FST; SND; PAIR_EQ] THEN
    ASM_SIMP_TAC[CURVE_PIC0_MUL]) in
  let tor_lower_level = prove
   (`!(Gal:K group) Ig Fr (act:K->J->J) fb N q S (G:J group) e (G0:C group) e0
     (kr:A ring) (lf:F ring) hr ep gs np gm wd comp sp spN.
       curve_has_principal_divisors (kr,lf) hr /\
       ~(N = 0) /\ prime q /\ FINITE S /\
       (!l. prime l /\ l divides N * q ==> l IN S) /\
       Ig SUBSET group_carrier Gal /\ (!f. Fr f ==> f IN group_carrier Gal) /\
       Fr fb /\
       (!f t. Fr f /\ t IN Ig
              ==> group_mul Gal (group_inv Gal f) (group_mul Gal t f) IN Ig) /\
       module hecke_alg (G,e) /\ module hecke_alg (G0,e0) /\
       module hecke_alg (curve_pic0 (kr,lf) hr,ep) /\
       (!f x. f IN group_carrier Gal /\ x IN group_carrier G
              ==> act f x IN group_carrier G) /\
       (!f x y. f IN group_carrier Gal /\ x IN group_carrier G /\
                y IN group_carrier G
                ==> act f (group_mul G x y) = group_mul G (act f x)
                    (act f y)) /\
       (!x. x IN group_carrier G ==> act (group_id Gal) x = x) /\
       (!f g x. f IN group_carrier Gal /\ g IN group_carrier Gal /\
                x IN group_carrier G
                ==> act (group_mul Gal f g) x = act f (act g x)) /\
       (!f t x. f IN group_carrier Gal /\ t IN ring_carrier hecke_alg /\
                x IN group_carrier G
                ==> act f (e t x) = e t (act f x)) /\
       field_extension (kr,lf) hr /\
       jzero_semistable_specialization (Ig,Fr,act) N q (G,e) (G0,e0)
         (kr,lf) hr ep (gs,np,gm,wd,comp,sp,spN)
       ==> !m x p pr.
             x IN hecke_torsion (G,e) m /\ x IN smul_invariants Ig G act /\
             comp x = group_id (FST (character_component_group gs wd)) /\
             prime p /\ ~(p = q) /\ group_pow G x p = group_id G /\
             group_homomorphism
              (prod_group (curve_pic0 (kr,lf) hr) (curve_pic0 (kr,lf) hr),
               curve_pic0 (kr,lf) hr) pr /\
             (!t a b. pr (ep t a,ep t b) = ep t (pr (a,b))) /\
             ~(pr (curve_glued_to_pic0_pair (kr,lf) hr gs (sp x)) =
               group_id (curve_pic0 (kr,lf) hr))
             ==> has_lower_level_torsion S m (G0,e0)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
      STRIP_ASSUME_TAC(MATCH_MP tor_ctx (CONJUNCT2 th)) THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[jzero_semistable_specialization]
                         (CONJUNCT2 th))) THEN
    UNDISCH_THEN
     `!x. x IN smul_invariants Ig G (act:K->J->J) /\ prime_to_torsion q G x /\
          comp x = group_id (FST (character_component_group
                                   (gs:(F->bool)#(F->bool)->bool) wd)) /\
          sp x = group_id (curve_glued_pic0 (kr:A ring,lf) hr gs)
          ==> x = group_id G`
     (K ALL_TAC) THEN
    MAP_EVERY X_GEN_TAC [`m:((num->num)->int)->bool`; `x:J`; `p:num`;
      `pr:((F->bool)frag->bool)#((F->bool)frag->bool)->((F->bool)frag->bool)`]
          THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!y:J. y IN smul_invariants Ig G (act:K->J->J)
                        ==> y IN group_carrier G` ASSUME_TAC THENL
     [REWRITE_TAC[smul_invariants; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!b. poly_const integer_ring b = ring_of_int hecke_alg b`
     ASSUME_TAC THENL
     [REWRITE_TAC[hecke_alg] THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
       (ISPECL [`integer_ring`; `{l:num | prime l}`]
         RING_HOMOMORPHISM_POLY_CONST)) THEN
      REWRITE_TAC[INTEGER_RING_OF_INT; I_THM] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!t. t IN ring_carrier hecke_alg
           ==> group_homomorphism (G0:C group,G0)
                ((e0:((num->num)->int)->C->C) t)) /\
      (!t z. t IN ring_carrier hecke_alg /\ z IN group_carrier G0
             ==> e0 t z IN group_carrier G0)`
     STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `(p ==> q) /\ p ==> p /\ q`) THEN CONJ_TAC THENL
       [SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
        EXISTS_TAC `hecke_alg` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_homomorphism
       (subgroup_generated G (smul_invariants Ig G (act:K->J->J)),
        curve_pic0 (kr,lf) (hr:A->F))
       (pr o curve_glued_to_pic0_pair (kr,lf) hr gs o
        (sp:J->(F->bool)frag#(F->bool)frag#((F->bool)#(F->bool)->A)->bool))`
     MP_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `prod_group (curve_pic0 (kr,lf) (hr:A->F))
          (curve_pic0 (kr,lf) hr)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `curve_glued_pic0 (kr,lf) (hr:A->F) gs` THEN
          ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC tor_to_pair_hom THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun hc ->
      let sg = ASSUME
       `smul_invariants Ig G (act:K->J->J) subgroup_of (G:J group)` in
      let rw = SIMP_RULE[o_THM; GROUP_DIV_SUBGROUP_GENERATED;
        GROUP_POW_SUBGROUP_GENERATED; GROUP_ZPOW_SUBGROUP_GENERATED;
        CARRIER_SUBGROUP_GENERATED_SUBGROUP;
            CONJUNCT1(CONJUNCT2 SUBGROUP_GENERATED);
        sg] in
      MAP_EVERY (ASSUME_TAC o rw)
       [MATCH_MP GROUP_HOMOMORPHISM_DIV hc; MATCH_MP GROUP_HOMOMORPHISM_POW hc;
        MATCH_MP GROUP_HOMOMORPHISM_ZPOW hc;
        CONJUNCT1(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] hc);
        CONJUNCT1(CONJUNCT2(REWRITE_RULE[group_homomorphism] hc))]) THEN
    SUBGOAL_THEN `x IN group_carrier (G:J group)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(pr:((F->bool)frag->bool)#((F->bool)frag->bool)->((F->bool)frag->bool))
       (curve_glued_to_pic0_pair (kr,lf) (hr:A->F) gs
         ((sp:J->(F->bool)frag#(F->bool)frag#((F->bool)#(F->bool)->A)->bool) x))
      IN group_carrier (curve_pic0 (kr,lf) hr) /\
      prime_to_torsion q (curve_pic0 (kr,lf) hr)
       (pr (curve_glued_to_pic0_pair (kr,lf) hr gs (sp x)))`
     STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN REWRITE_TAC[prime_to_torsion] THEN
      EXISTS_TAC `p:num` THEN
      ASM_SIMP_TAC[LT_NZ; PRIME_IMP_NZ; DIVIDES_PRIME_PRIME] THEN
      TRANS_TAC EQ_TRANS
       `(pr:((F->bool)frag->bool)#((F->bool)frag->bool)->((F->bool)frag->bool))
         (curve_glued_to_pic0_pair (kr,lf) (hr:A->F) gs
           ((sp:J->(F->bool)frag#(F->bool)frag#((F->bool)#(F->bool)->A)->bool)
            (group_pow G x p)))` THEN
      CONJ_TAC THENL [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC
     `(pr:((F->bool)frag->bool)#((F->bool)frag->bool)->((F->bool)frag->bool))
       (curve_glued_to_pic0_pair (kr,lf) (hr:A->F) gs
         ((sp:J->(F->bool)frag#(F->bool)frag#((F->bool)#(F->bool)->A)->bool)
             x))` o
     check (fun th -> let t = concl th in is_forall t &&
                      is_exists (rand (snd (strip_forall t))))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(spN:C->(F->bool)frag->bool) (group_id G0) =
                  group_id (curve_pic0 (kr,lf) (hr:A->F))` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
                  REWRITE_RULE[group_homomorphism]);
      ALL_TAC] THEN
    REWRITE_TAC[has_lower_level_torsion] THEN EXISTS_TAC `y:C` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [((DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]));
      ((X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        let t = snd(strip_forall(concl th)) in
        is_imp t && rand t = `y:C = group_id G0`) o SPEC `y:C`) THEN
      ASM_SIMP_TAC[RING_OF_NUM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 tor_pt_clauses))) THEN
        EXISTS_TAC `G0:C group` THEN ASM_SIMP_TAC[RING_OF_NUM];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_OF_NUM; MATCH_MP MODULE_OF_NUM_SMUL (ASSUME
       `module hecke_alg (curve_pic0 (kr,lf) (hr:A->F),
          ep:((num->num)->int)->((F->bool)frag->bool)->((F->bool)frag->bool))`)]
              THEN
      TRANS_TAC EQ_TRANS
       `(pr:((F->bool)frag->bool)#((F->bool)frag->bool)->((F->bool)frag->bool))
         (curve_glued_to_pic0_pair (kr,lf) (hr:A->F) gs
           ((sp:J->(F->bool)frag#(F->bool)frag#((F->bool)#(F->bool)->A)->bool)
            (group_pow G x n)))` THEN
      CONJ_TAC THENL [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `group_pow G (x:J) n = group_id G`
          (fun th -> ASM_REWRITE_TAC[th]) THEN
      UNDISCH_TAC `x IN hecke_torsion (G:J
          group,e:((num->num)->int)->J->J) m` THEN
      REWRITE_TAC[hecke_torsion; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `ring_of_num hecke_alg n` o CONJUNCT2) THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_OF_NUM_SMUL
       (ASSUME `module hecke_alg (G:J group,e:((num->num)->int)->J->J)`)]));
      ((MAP_EVERY X_GEN_TAC [`l:num`; `b:int`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `~((l:num) divides (N:num) * (q:num))` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `hecke_gen l IN ring_carrier hecke_alg` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
           ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
       `!b. poly_const integer_ring b = ring_of_int hecke_alg b`]) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(e:((num->num)->int)->J->J) (hecke_gen l) x IN
                    smul_invariants Ig G (act:K->J->J)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        let t = snd(strip_forall(concl th)) in
        is_imp t && rand t = `y:C = group_id G0`) o SPEC `y:C`) THEN
      ASM_SIMP_TAC[RING_SUB; RING_OF_INT] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 tor_pt_clauses))) THEN
        EXISTS_TAC `G0:C group` THEN ASM_SIMP_TAC[RING_SUB; RING_OF_INT];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_OF_INT; MATCH_MP MODULE_SUB_SMUL (ASSUME
       `module hecke_alg (curve_pic0 (kr,lf) (hr:A->F),
          ep:((num->num)->int)->((F->bool)frag->bool)->((F->bool)frag->bool))`);
        MATCH_MP MODULE_OF_INT_SMUL (ASSUME
       `module hecke_alg (curve_pic0 (kr,lf) (hr:A->F),
          ep:((num->num)->int)->((F->bool)frag->bool)->((F->bool)frag->bool))`)]
              THEN
      SUBGOAL_THEN
       `ep (hecke_gen l)
         ((pr:((F->bool)frag->bool)#((F->bool)frag->bool)->((F->bool)frag->
             bool)) (curve_glued_to_pic0_pair (kr,lf) (hr:A->F) gs
                 ((sp:J->(F->bool)frag#(F->bool)frag#((F->bool)#(F->bool)->
                     A)->bool) x))) =
        pr (curve_glued_to_pic0_pair (kr,lf) hr gs
             (sp ((e:((num->num)->int)->J->J) (hecke_gen l) x)))`
       SUBST1_TAC THENL [ASM_SIMP_TAC[PAIR]; ALL_TAC] THEN
      SUBGOAL_THEN `group_zpow G (x:J) b IN smul_invariants Ig G (act:K->J->J)`
       ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBGROUP_ZPOW]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_zpow (curve_pic0 (kr,lf) (hr:A->F))
         ((pr:((F->bool)frag->bool)#((F->bool)frag->bool)->((F->bool)frag->
             bool)) (curve_glued_to_pic0_pair (kr,lf) hr gs
                 ((sp:J->(F->bool)frag#(F->bool)frag#((F->bool)#(F->bool)->
                     A)->bool) (x:J)))) b =
        pr (curve_glued_to_pic0_pair (kr,lf) hr gs (sp (group_zpow G x b)))`
       SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `(pr:((F->bool)frag->bool)#((F->bool)frag->bool)->((F->bool)frag->bool))
           (curve_glued_to_pic0_pair (kr,lf) (hr:A->F) gs
            ((sp:J->(F->bool)frag#(F->bool)frag#((F->bool)#(F->bool)->A)->bool)
                (group_div G ((e:((num->num)->int)->J->J) (hecke_gen l) x)
                            (group_zpow G x b))))` THEN
      CONJ_TAC THENL [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_div G ((e:((num->num)->int)->J->J) (hecke_gen l) x)
          (group_zpow G x b) = group_id G`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      UNDISCH_TAC `x IN hecke_torsion (G:J
          group,e:((num->num)->int)->J->J) m` THEN
      REWRITE_TAC[hecke_torsion; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC
       `ring_sub hecke_alg (hecke_gen l)
           (ring_of_int hecke_alg b)` o CONJUNCT2) THEN
      ASM_SIMP_TAC[RING_OF_INT; MATCH_MP MODULE_SUB_SMUL
          (ASSUME `module hecke_alg (G:J group,e:((num->num)->int)->J->J)`);
                   MATCH_MP MODULE_OF_INT_SMUL
                       (ASSUME `module hecke_alg
                           (G:J group,e:((num->num)->int)->J->J)`)]))]) in
  let tor_dichotomy = prove
   (`!(Gal:K group) Ig Fr (act:K->J->J) fb N q S (G:J group) e (G0:C group) e0
     (kr:A ring) (lf:F ring) hr ep gs np gm wd comp sp spN.
       curve_has_principal_divisors (kr,lf) hr /\
       ~(N = 0) /\ prime q /\ FINITE S /\
       (!l. prime l /\ l divides N * q ==> l IN S) /\
       Ig SUBSET group_carrier Gal /\ (!f. Fr f ==> f IN group_carrier Gal) /\
       Fr fb /\
       (!f t. Fr f /\ t IN Ig
              ==> group_mul Gal (group_inv Gal f) (group_mul Gal t f) IN Ig) /\
       module hecke_alg (G,e) /\ module hecke_alg (G0,e0) /\
       module hecke_alg (curve_pic0 (kr,lf) hr,ep) /\
       (!f x. f IN group_carrier Gal /\ x IN group_carrier G
              ==> act f x IN group_carrier G) /\
       (!f x y. f IN group_carrier Gal /\ x IN group_carrier G /\
                y IN group_carrier G
                ==> act f (group_mul G x y) = group_mul G (act f x)
                    (act f y)) /\
       (!x. x IN group_carrier G ==> act (group_id Gal) x = x) /\
       (!f g x. f IN group_carrier Gal /\ g IN group_carrier Gal /\
                x IN group_carrier G
                ==> act (group_mul Gal f g) x = act f (act g x)) /\
       (!f t x. f IN group_carrier Gal /\ t IN ring_carrier hecke_alg /\
                x IN group_carrier G
                ==> act f (e t x) = e t (act f x)) /\
       field_extension (kr,lf) hr /\
       jzero_semistable_specialization (Ig,Fr,act) N q (G,e) (G0,e0)
         (kr,lf) hr ep (gs,np,gm,wd,comp,sp,spN)
       ==> is_toric_dichotomy_q_guarded q S Ig (G,e) act
            {x | x IN group_carrier G /\ prime_to_torsion q G x /\
                 x IN smul_invariants Ig G act /\
                 comp x = group_id (FST (character_component_group gs wd)) /\
                 curve_glued_to_pic0_pair (kr,lf) hr gs (sp x) =
                 group_id (prod_group (curve_pic0 (kr,lf) hr)
                                      (curve_pic0 (kr,lf) hr))}
            (G0,e0)`,
    let pair_ne = TAC_PROOF(([],
     `!(A:A group) (B:B group) c.
        ~(c = group_id (prod_group A B))
        ==> ~(FST c = group_id A) \/ ~(SND c = group_id B)`),
     REWRITE_TAC[PROD_GROUP; FORALL_PAIR_THM; PAIR_EQ] THEN MESON_TAC[]) in
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> LABEL_TAC "H" th THEN STRIP_ASSUME_TAC th THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[jzero_semistable_specialization]
                         (CONJUNCT2 th))) THEN
    REWRITE_TAC[is_toric_dichotomy_q_guarded; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`m:((num->num)->int)->bool`; `x:J`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:J) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(x:J) IN hecke_torsion (G,e) m` THEN
      SIMP_TAC[hecke_torsion; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:J) IN smul_invariants Ig G (act:K->J->J)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[smul_invariants; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `?p. prime p /\ ~(p = q) /\ group_pow G (x:J) p = group_id G`
     STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `m:((num->num)->int)->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((q:num) divides p)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[DIVIDES_PRIME_PRIME] THEN
      UNDISCH_TAC `~(p:num = q)` THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `prime_to_torsion q G (x:J)` ASSUME_TAC THENL
     [REWRITE_TAC[prime_to_torsion] THEN EXISTS_TAC `p:num` THEN
      ASM_SIMP_TAC[LT_NZ; PRIME_IMP_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `comp (x:J) = group_id (FST (character_component_group
                                  (gs:(F->bool)#(F->bool)->bool) wd))`
     ASSUME_TAC THENL
     [USE_THEN "H" (fun th ->
         MATCH_MP_TAC(MATCH_MP tor_comp_zero (CONJUNCT2 th)))
      THEN EXISTS_TAC `m:((num->num)->int)->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(~p ==> q) ==> p \/ q`) THEN
    DISCH_THEN(DISJ_CASES_TAC o MATCH_MP pair_ne) THEN
    USE_THEN "H" (fun th -> MATCH_MP_TAC(MATCH_MP tor_lower_level th)) THEN
    MAP_EVERY EXISTS_TAC [`x:J`; `p:num`] THENL
     [EXISTS_TAC
       `FST:((F->bool)frag->bool)#((F->bool)frag->bool)->((F->bool)frag->bool)`;
      EXISTS_TAC
       `SND:((F->bool)frag->bool)#((F->bool)frag->bool)->((F->bool)frag->bool)`]
    THEN ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_FST;
        GROUP_HOMOMORPHISM_SND; FST; SND]) in
  let tor_submodule = prove
   (`!(Gal:K group) Ig Fr (act:K->J->J) fb N q S (G:J group) e (G0:C group) e0
     (kr:A ring) (lf:F ring) hr ep gs np gm wd comp sp spN.
       curve_has_principal_divisors (kr,lf) hr /\
       ~(N = 0) /\ prime q /\ FINITE S /\
       (!l. prime l /\ l divides N * q ==> l IN S) /\
       Ig SUBSET group_carrier Gal /\ (!f. Fr f ==> f IN group_carrier Gal) /\
       Fr fb /\
       (!f t. Fr f /\ t IN Ig
              ==> group_mul Gal (group_inv Gal f) (group_mul Gal t f) IN Ig) /\
       module hecke_alg (G,e) /\ module hecke_alg (G0,e0) /\
       module hecke_alg (curve_pic0 (kr,lf) hr,ep) /\
       (!f x. f IN group_carrier Gal /\ x IN group_carrier G
              ==> act f x IN group_carrier G) /\
       (!f x y. f IN group_carrier Gal /\ x IN group_carrier G /\
                y IN group_carrier G
                ==> act f (group_mul G x y) = group_mul G (act f x)
                    (act f y)) /\
       (!x. x IN group_carrier G ==> act (group_id Gal) x = x) /\
       (!f g x. f IN group_carrier Gal /\ g IN group_carrier Gal /\
                x IN group_carrier G
                ==> act (group_mul Gal f g) x = act f (act g x)) /\
       (!f t x. f IN group_carrier Gal /\ t IN ring_carrier hecke_alg /\
                x IN group_carrier G
                ==> act f (e t x) = e t (act f x)) /\
       field_extension (kr,lf) hr /\
       jzero_semistable_specialization (Ig,Fr,act) N q (G,e) (G0,e0)
         (kr,lf) hr ep (gs,np,gm,wd,comp,sp,spN)
       ==> submodule hecke_alg (G,e) {x | x IN group_carrier (G:J group) /\
           prime_to_torsion q G x /\
     x IN smul_invariants (Ig:K->bool) G act /\
     comp x = group_id (FST (character_component_group
                     (gs:(F->bool)#(F->bool)->bool) wd)) /\
     curve_glued_to_pic0_pair (kr:A ring,lf:F ring) (hr:A->F) gs
       (sp x) =
     group_id (prod_group (curve_pic0 (kr,lf) hr)
                          (curve_pic0 (kr,lf) hr))}`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
      STRIP_ASSUME_TAC(MATCH_MP tor_ctx (CONJUNCT2 th)) THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[jzero_semistable_specialization;
        group_homomorphism; SUBGROUP_GENERATED] (CONJUNCT2 th))) THEN
    UNDISCH_THEN
     `!x. x IN smul_invariants Ig G (act:K->J->J) /\ prime_to_torsion q G x /\
          comp x = group_id (FST (character_component_group
                                   (gs:(F->bool)#(F->bool)->bool) wd)) /\
          sp x = group_id (curve_glued_pic0 (kr:A ring,lf) hr gs)
          ==> x = group_id G`
     (K ALL_TAC) THEN
    MP_TAC(ISPECL [`kr:A ring`; `lf:F ring`; `hr:A->F`;
                   `gs:(F->bool)#(F->bool)->bool`] tor_to_pair_hom) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_DIV th) THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[group_homomorphism] th)) THEN
    SUBGOAL_THEN `!y:J. y IN smul_invariants Ig G (act:K->J->J)
                        ==> y IN group_carrier G` ASSUME_TAC THENL
     [REWRITE_TAC[smul_invariants; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!x y. (x IN group_carrier (G:J group) /\
        prime_to_torsion q G x /\
     x IN smul_invariants (Ig:K->bool) G act /\
     comp x = group_id (FST (character_component_group
                     (gs:(F->bool)#(F->bool)->bool) wd)) /\
     curve_glued_to_pic0_pair (kr:A ring,lf:F ring) (hr:A->F) gs
       (sp x) =
     group_id (prod_group (curve_pic0 (kr,lf) hr)
                          (curve_pic0 (kr,lf) hr))) /\
                              (y IN group_carrier (G:J group) /\
                                  prime_to_torsion q G y /\
     y IN smul_invariants (Ig:K->bool) G act /\
     comp y = group_id (FST (character_component_group
                     (gs:(F->bool)#(F->bool)->bool) wd)) /\
     curve_glued_to_pic0_pair (kr:A ring,lf:F ring) (hr:A->F) gs
       (sp y) =
     group_id (prod_group (curve_pic0 (kr,lf) hr)
                          (curve_pic0 (kr,lf) hr))) ==>
                              (group_div G x y) IN group_carrier (G:J group) /\
                                  prime_to_torsion q G (group_div G x y) /\
     (group_div G x y) IN smul_invariants (Ig:K->bool) G act /\
     comp (group_div G x y) = group_id (FST (character_component_group
                     (gs:(F->bool)#(F->bool)->bool) wd)) /\
     curve_glued_to_pic0_pair (kr:A ring,lf:F ring) (hr:A->F) gs
       (sp (group_div G x y)) =
     group_id (prod_group (curve_pic0 (kr,lf) hr)
                          (curve_pic0 (kr,lf) hr))`
     (LABEL_TAC "D") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `group_div G x (y:J) IN smul_invariants Ig G (act:K->J->J)`
       ASSUME_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_DIV; GROUP_DIV_REFL; GROUP_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN `(group_id G) IN group_carrier (G:J group) /\
        prime_to_torsion q G (group_id G) /\
     (group_id G) IN smul_invariants (Ig:K->bool) G act /\
     comp (group_id G) = group_id (FST (character_component_group
                     (gs:(F->bool)#(F->bool)->bool) wd)) /\
     curve_glued_to_pic0_pair (kr:A ring,lf:F ring) (hr:A->F) gs
       (sp (group_id G)) =
     group_id (prod_group (curve_pic0 (kr,lf) hr)
                          (curve_pic0 (kr,lf) hr))` (LABEL_TAC "Z") THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[GROUP_ID];
        REWRITE_TAC[prime_to_torsion] THEN EXISTS_TAC `1` THEN
        SIMP_TAC[GROUP_POW_1; GROUP_ID; DIVIDES_ONE; ARITH] THEN
        UNDISCH_TAC `prime q` THEN MESON_TAC[PRIME_1];
        UNDISCH_TAC `smul_invariants Ig G (act:K->J->J) subgroup_of G` THEN
        SIMP_TAC[subgroup_of];
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. (x IN group_carrier (G:J group) /\
        prime_to_torsion q G x /\
     x IN smul_invariants (Ig:K->bool) G act /\
     comp x = group_id (FST (character_component_group
                     (gs:(F->bool)#(F->bool)->bool) wd)) /\
     curve_glued_to_pic0_pair (kr:A ring,lf:F ring) (hr:A->F) gs
       (sp x) =
     group_id (prod_group (curve_pic0 (kr,lf) hr)
                          (curve_pic0 (kr,lf) hr))) ==>
                              (group_inv G x) IN group_carrier (G:J group) /\
                                  prime_to_torsion q G (group_inv G x) /\
     (group_inv G x) IN smul_invariants (Ig:K->bool) G act /\
     comp (group_inv G x) = group_id (FST (character_component_group
                     (gs:(F->bool)#(F->bool)->bool) wd)) /\
     curve_glued_to_pic0_pair (kr:A ring,lf:F ring) (hr:A->F) gs
       (sp (group_inv G x)) =
     group_id (prod_group (curve_pic0 (kr,lf) hr)
                          (curve_pic0 (kr,lf) hr))` (LABEL_TAC "I") THENL
     [X_GEN_TAC `x:J` THEN STRIP_TAC THEN
      SUBGOAL_THEN `group_inv G (x:J) = group_div G (group_id G) x`
       SUBST1_TAC THENL
       [ASM_SIMP_TAC[group_div; GROUP_MUL_LID; GROUP_INV]; ALL_TAC] THEN
      USE_THEN "D" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[submodule; subgroup_of] THEN REPEAT CONJ_TAC THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THENL
     [SIMP_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`x:J`; `y:J`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `group_mul G x (y:J) = group_div G x (group_inv G y)`
       SUBST1_TAC THENL
       [ASM_SIMP_TAC[group_div; GROUP_INV_INV]; ALL_TAC] THEN
      USE_THEN "D" MATCH_MP_TAC THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; USE_THEN "I" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`a:(num->num)->int`; `x:J`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(e:((num->num)->int)->J->J) a x IN
                    smul_invariants Ig G (act:K->J->J)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        UNDISCH_TAC `prime_to_torsion q G (x:J)` THEN
        REWRITE_TAC[prime_to_torsion] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(SPECL [`a:(num->num)->int`; `x:J`; `n:num`]
          (MATCH_MP MODULE_SMUL_POW (ASSUME
            `module hecke_alg (G:J group,e:((num->num)->int)->J->J)`))) THEN
        MP_TAC(SPEC `a:(num->num)->int`
          (MATCH_MP MODULE_SMUL_ID (ASSUME
            `module hecke_alg (G:J group,e:((num->num)->int)->J->J)`))) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[];
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]]]) in
  prove
 (`!(Gal:K group) Ig Fr (act:K->J->J) fb N q S (G:J group) e (G0:C group) e0
   (kr:A ring) (lf:F ring) hr ep gs np gm wd comp sp spN.
     ~(N = 0) /\ prime q /\ FINITE S /\
     (!l. prime l /\ l divides N * q ==> l IN S) /\
     Ig SUBSET group_carrier Gal /\ (!f. Fr f ==> f IN group_carrier Gal) /\
     Fr fb /\
     (!f t. Fr f /\ t IN Ig
            ==> group_mul Gal (group_inv Gal f) (group_mul Gal t f) IN Ig) /\
     module hecke_alg (G,e) /\ module hecke_alg (G0,e0) /\
     module hecke_alg (curve_pic0 (kr,lf) hr,ep) /\
     (!f x. f IN group_carrier Gal /\ x IN group_carrier G
            ==> act f x IN group_carrier G) /\
     (!f x y. f IN group_carrier Gal /\ x IN group_carrier G /\
              y IN group_carrier G
              ==> act f (group_mul G x y) = group_mul G (act f x) (act f y)) /\
     (!x. x IN group_carrier G ==> act (group_id Gal) x = x) /\
     (!f g x. f IN group_carrier Gal /\ g IN group_carrier Gal /\
              x IN group_carrier G
              ==> act (group_mul Gal f g) x = act f (act g x)) /\
     (!f t x. f IN group_carrier Gal /\ t IN ring_carrier hecke_alg /\
              x IN group_carrier G
              ==> act f (e t x) = e t (act f x)) /\
     field_extension (kr,lf) hr /\
     curve_has_principal_divisors (kr,lf) hr /\
     jzero_semistable_specialization (Ig,Fr,act) N q (G,e) (G0,e0)
       (kr,lf) hr ep (gs,np,gm,wd,comp,sp,spN)
     ==> ?Tor. submodule hecke_alg (G,e) Tor /\
               (!x. x IN Tor <=>
                    x IN group_carrier G /\ prime_to_torsion q G x /\
                    x IN smul_invariants Ig G act /\
                    comp x = group_id (FST (character_component_group gs wd)) /\
                    curve_glued_to_pic0_pair (kr,lf) hr gs (sp x) =
                    group_id (prod_group (curve_pic0 (kr,lf) hr)
                                         (curve_pic0 (kr,lf) hr))) /\
               toric_frobenius_sq q G act fb Tor /\
               is_toric_dichotomy_q_guarded q S Ig (G,e) act Tor (G0,e0) /\
               toric_frobenius_hecke q e act fb Tor`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL tor_dichotomy) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> EXISTS_TAC (rand(rator(concl th))) THEN
        ASSUME_TAC th) THEN
    MP_TAC(SPEC_ALL tor_submodule) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPEC_ALL tor_frob_sq) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPEC_ALL tor_frob_hecke) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; toric_frobenius_sq; toric_frobenius_hecke]);;
