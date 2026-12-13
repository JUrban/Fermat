(* ========================================================================= *)
(* THE SUPERSINGULAR PLACES OF X_0(N) IN CHARACTERISTIC q ARE FIXED BY THE   *)
(* SQUARE OF THE ARITHMETIC FROBENIUS, when the function field of level N    *)
(* has the degree dedekind_psi N over the field of level 1 (an antecedent).  *)
(*                                                                           *)
(* The setting is that of FLT/mg_x0moduli_point_aut.ml: k and l              *)
(* algebraically closed, h : k -> l, t in l transcendental over k, l         *)
(* algebraic over k(t), ps an embedding of the function field of X_0(M)      *)
(* over k with ps j = t, D a cyclic subgroup of order M of ec_ofj l t with   *)
(* ps (j(q^M)) the invariant of the quotient by D. A valuation ring v of l   *)
(* over k with residue isomorphism e onto k and a model of ec_ofj l t with   *)
(* coefficients in v and unit discriminant give the reduced pair: the        *)
(* reduced curve E0 and the reduction H of D.                                *)
(*                                                                           *)
(*  - X0_MODEL_PLACE_OF_PAIR_SEMILINEAR: with the degree dedekind_psi M, let *)
(*    f be an automorphism of k whose action f* on the coefficients is an    *)
(*    automorphism of the function field, and gma a change of variables      *)
(*    over k that carries E0 to its image f E0 under f and H onto f H. Then  *)
(*    f* maps the place cut out by v onto itself. (At gma the identity it is *)
(*    X0_MODEL_PLACE_OF_PAIR_AUTOMORPHISM of that file; the proof is its     *)
(*    proof with gma in the last step.)                                      *)
(*  - X0_MODEL_SS_PLACE_FROBSQ_FIXED: in a model over k of characteristic q, *)
(*    q prime to N, the coefficient map of x -> x^(q^2) maps every place at  *)
(*    which j has a supersingular value onto itself: E0 has no point of      *)
(*    order q, so E0 with the coefficients raised to the power q^2 is a      *)
(*    change of variables gma of E0 under which Frobenius twice is [q] or    *)
(*    -[q] (EC_FROBSQ_RIGIDITY), and both map a subgroup of                  *)
(*    order N onto itself (EC_FROBSQ_SUBGROUP_IMAGE).                        *)
(*    X0_SS_PLACE_FROBSQ_FIXED_IN_MODEL: the same with the model as one      *)
(*    antecedent, as X0_FUNCTION_FIELD_TORSION_MODEL gives it.               *)
(*  - X0_SS_PLACES_FROB_SQ_FIXED_OF_DEGREE: so, for k algebraically closed   *)
(*    of characteristic q, q prime to N, and the degree dedekind_psi N,      *)
(*    IMAGE (FST(arith_frob_c k q N)) (IMAGE (FST(arith_frob_c k q N)) w)    *)
(*    = w for every w in ss_places q N k: the arithmetic Frobenius twice is  *)
(*    the coefficient map of x -> x^(q^2) on the field (ARITH_FROB_C_TWICE). *)
(*    X0_SS_PLACES_FROB_SQ_FIXED_LEVEL_ONE: the case N = 1, where the degree *)
(*    is 1 and no antecedent on it is left.                                  *)
(*                                                                           *)
(* General lemmas: FINITE_SUBGROUP_POW_IMAGE, FINITE_SUBGROUP_INV_POW_IMAGE  *)
(* (the n-th power map and its inverse on a finite subgroup of order prime   *)
(* to n), RING_AUTOMORPHISM_FROBENIUS_ITERATE (the iterates of Frobenius on  *)
(* a perfect field), EC_FROBSQ_SUBGROUP_IMAGE.                               *)
(*                                                                           *)
(* Numeral priorities: int, real, num from the bottom, pinned after the      *)
(* needs lines; the interface is restored at the end.                        *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

let mg_x0ss_frobsq_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0moduli_point_aut.ml";;
type_invention_error := false;;
needs "FLT/mg_x0moduli_model.ml";;
type_invention_error := false;;
needs "FLT/ecfrobsqrigid.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frobssplaces.ml";;

let mg_x0ss_frobsq_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* (Library/grouptheory.ml) The n-th power map of a group maps a finite      *)
(* subgroup whose order is prime to n onto itself.                           *)
(* ------------------------------------------------------------------------- *)

let FINITE_SUBGROUP_POW_IMAGE = prove
 (`!G (H:A->bool) n.
        H subgroup_of G /\ FINITE H /\ coprime(n,CARD H)
        ==> IMAGE (\x. group_pow G x n) H = H`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[IN_SUBGROUP_POW];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `1`; `CARD(H:A->bool)`] CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN
  EXISTS_TAC `group_pow G (x:A) a` THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[IN_SUBGROUP_POW]] THEN
  ASM_SIMP_TAC[GROUP_POW_POW] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `group_pow G (x:A) 1` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[GROUP_POW_1]] THEN
  ASM_SIMP_TAC[GROUP_POW_EQ] THEN
  MP_TAC(ISPECL [`subgroup_generated G (H:A->bool)`; `x:A`]
    GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_ELEMENT_ORDER_SUBGROUP_GENERATED] THEN
  UNDISCH_TAC `(n * a == 1) (mod CARD(H:A->bool))` THEN
  CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* (Library/grouptheory.ml) The same for the inverse of the n-th power.      *)
(* ------------------------------------------------------------------------- *)

let FINITE_SUBGROUP_INV_POW_IMAGE = prove
 (`!G (H:A->bool) n.
        H subgroup_of G /\ FINITE H /\ coprime(n,CARD H)
        ==> IMAGE (\x. group_inv G (group_pow G x n)) H = H`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\x:A. group_inv G (group_pow G x n)) H =
    IMAGE (group_inv G) (IMAGE (\x. group_pow G x n) H)`
  SUBST1_TAC THENL [REWRITE_TAC[GSYM IMAGE_o; o_DEF]; ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_SUBGROUP_POW_IMAGE] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[IN_SUBGROUP_INV]; ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `group_inv G (x:A)` THEN
  ASM_MESON_TAC[IN_SUBGROUP_INV; GROUP_INV_INV; SUBGROUP_OF_IMP_SUBSET;
                SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* (Library/fieldtheory.ml, beside RING_MONOMORPHISM_FROBENIUS_ITERATE of    *)
(* Library/ringtheory.ml) On a perfect field of prime characteristic p every *)
(* iterate x -> x^(p^n) of Frobenius is an automorphism.                     *)
(* ------------------------------------------------------------------------- *)

let RING_AUTOMORPHISM_FROBENIUS_ITERATE = prove
 (`!(k:A ring) n.
        perfect_field k /\ prime(ring_char k)
        ==> ring_automorphism k (\x. ring_pow k x (ring_char k EXP n))`,
  GEN_TAC THEN INDUCT_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC RING_AUTOMORPHISM_EQ THEN EXISTS_TAC `I:A->A` THEN
    SIMP_TAC[RING_AUTOMORPHISM_I; EXP; RING_POW_1; I_THM];
    MP_TAC(ISPEC `k:A ring` PERFECT_FIELD_EQ_FROBENIUS_AUTOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_AUTOMORPHISM_EQ THEN
    EXISTS_TAC
     `(\x:A. ring_pow k x (ring_char k)) o
      (\x:A. ring_pow k x (ring_char k EXP n))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_AUTOMORPHISM_COMPOSE THEN ASM_SIMP_TAC[];
      REWRITE_TAC[o_THM; EXP] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[RING_POW_POW]]]);;

(* ------------------------------------------------------------------------- *)
(* (FLT/ecfrobsqrigid.ml) Frobenius twice on a finite subgroup: for a        *)
(* curve over an algebraically closed field of characteristic q without a    *)
(* point of order q, the change of variables gma to the curve with the       *)
(* coefficients raised to the power q^2 can be taken so that it carries a    *)
(* given finite subgroup H of order prime to q onto the image of H under     *)
(* x -> x^(q^2): on the points that map is [q] or -[q] after gma             *)
(* (EC_FROBSQ_RIGIDITY), and both map H onto itself.                         *)
(* ------------------------------------------------------------------------- *)

let EC_FROBSQ_SUBGROUP_IMAGE = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 q H.
     algebraically_closed_field f /\ prime q /\ ring_char f = q /\
     a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
     a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
     ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
     (!P. P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
          group_pow (ec_group(f,a1,a2,a3,a4,a6)) P q =
          group_id(ec_group(f,a1,a2,a3,a4,a6))
          ==> P = group_id(ec_group(f,a1,a2,a3,a4,a6))) /\
     H subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE H /\
     ~(q divides CARD H)
     ==> ?gma. gma IN ec_covs f /\
               ec_cov(f,a1,a2,a3,a4,a6) gma =
               (f,ring_pow f a1 (q EXP 2),ring_pow f a2 (q EXP 2),
                ring_pow f a3 (q EXP 2),ring_pow f a4 (q EXP 2),
                ring_pow f a6 (q EXP 2)) /\
               IMAGE (ec_cov_point f gma) H =
               IMAGE (ec_map (\x. ring_pow f x (q EXP 2))) H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `coprime(q,CARD(H:(A#A)option->bool))` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P:(A#A)option.
        P IN H ==> P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:num`] EC_FROBSQ_RIGIDITY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sgn"))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_GROUP_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(u:A,r:A,s:A,t:A) IN ec_covs f` THEN
    ASM_REWRITE_TAC[IN_EC_COVS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  EXISTS_TAC `(u:A,r:A,s:A,t:A)` THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "sgn" DISJ_CASES_TAC THENL
   [MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                   `H:(A#A)option->bool`; `q:num`]
      FINITE_SUBGROUP_POW_IMAGE);
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                   `H:(A#A)option->bool`; `q:num`]
      FINITE_SUBGROUP_INV_POW_IMAGE)] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
  X_GEN_TAC `P:(A#A)option` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  (SUBGOAL_THEN
    `group_pow (ec_group(f,a1,a2,a3,a4,a6)) P q IN
     group_carrier (ec_group(f:A ring,a1,a2,a3,a4,a6))`
   ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC]) THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_INV th;
                 MATCH_MP GROUP_HOMOMORPHISM_POW th]));;

(* ========================================================================= *)
(* THE PLACE OF A PAIR UNDER A SEMILINEAR AUTOMORPHISM.                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* In the model, with the degree dedekind_psi M, let f be an automorphism of *)
(* k whose action on the coefficients of the Laurent series is an            *)
(* automorphism of the function field; let v cut out a place with the        *)
(* reduced pair (E0,H), and let gma be a change of variables over k that     *)
(* carries E0 to the curve f E0 with the images of the coefficients, and H   *)
(* onto the image f H of H. Then the action of f on the coefficients maps    *)
(* that place onto itself. The proof is that of the theorem                  *)
(* X0_MODEL_PLACE_OF_PAIR_AUTOMORPHISM of FLT/mg_x0moduli_point_aut.ml       *)
(* (its case of gma the identity), with gma in its last step: the reduced    *)
(* pair of the valuation ring G v is (f E0,f H), and                         *)
(* X0_MODEL_PLACE_OF_REDUCED_PAIR_UNIQUE asks only for a change of variables *)
(* between the two reduced pairs.                                            *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_PLACE_OF_PAIR_SEMILINEAR = prove
 (`!(k:A ring) (l:B ring) h t M ps D f v m e b1 b2 b3 b4 b6 u r s w gma.
        algebraically_closed_field k /\ algebraically_closed_field l /\
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        algebraic_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        ~(M = 0) /\ ~(ring_char k divides M) /\
        ring_homomorphism (x0_function_field k M,l) ps /\
        (!c. c IN ring_carrier k ==> ps (laurent_const k c) = h c) /\
        ps (modular_jq k) = t /\
        D subgroup_of ec_group (ec_ofj l t) /\
        cyclic_group (subgroup_generated (ec_group (ec_ofj l t)) D) /\
        D HAS_SIZE M /\
        ps (laurent_qexpand k M (modular_jq k)) =
        ec_jinv (ec_velu (ec_ofj l t) D) /\
        extension_degree (x0_function_field k 1,x0_function_field k M) I =
        dedekind_psi M /\
        ring_automorphism k f /\
        ring_automorphism (x0_function_field k M)
                          (laurent_coeffmap (k,k) f) /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        IMAGE h (ring_carrier k) SUBSET v /\
        ring_isomorphism (quotient_ring (subring_generated l v) m,k) e /\
        (!c. c IN ring_carrier k
             ==> e (ring_coset (subring_generated l v) m (h c)) = c) /\
        b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
        (u,r,s,w) IN ec_covs l /\
        ec_cov (ec_ofj l t) (u,r,s,w) = (l,b1,b2,b3,b4,b6) /\
        ring_unit (subring_generated l v) (ec_disc (l,b1,b2,b3,b4,b6)) /\
        gma IN ec_covs k /\
        ec_cov
         (k,e (ring_coset (subring_generated l v) m b1),
            e (ring_coset (subring_generated l v) m b2),
            e (ring_coset (subring_generated l v) m b3),
            e (ring_coset (subring_generated l v) m b4),
            e (ring_coset (subring_generated l v) m b6)) gma =
        (k,f (e (ring_coset (subring_generated l v) m b1)),
           f (e (ring_coset (subring_generated l v) m b2)),
           f (e (ring_coset (subring_generated l v) m b3)),
           f (e (ring_coset (subring_generated l v) m b4)),
           f (e (ring_coset (subring_generated l v) m b6))) /\
        IMAGE (ec_cov_point k gma)
         (IMAGE (\P. ec_map e
                      (ec_vreduce l v m (ec_cov_point l (u,r,s,w) P))) D) =
        IMAGE (ec_map f)
         (IMAGE (\P. ec_map e
                      (ec_vreduce l v m (ec_cov_point l (u,r,s,w) P))) D)
        ==> IMAGE (laurent_coeffmap (k,k) f)
              {y | y IN ring_carrier (x0_function_field k M) /\ ps y IN v} =
            {y | y IN ring_carrier (x0_function_field k M) /\ ps y IN v}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (k:A ring) M = ring_0 k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:B) IN ring_carrier l /\ ~(t = ring_0 l) /\
    ~(t = ring_of_num l 1728)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `transcendental_over (k:A ring,l:B ring) h t` THEN
      SIMP_TAC[transcendental_over];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
      TRANSCENDENTAL_OVER_NOT_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1728` th)) THEN
    REWRITE_TAC[ring_of_num] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `I:B->B`; `t:B`]
    EC_OFJ_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_MONOMORPHISM_I]; ALL_TAC] THEN
  REWRITE_TAC[I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:B` (X_CHOOSE_THEN `c2:B` (X_CHOOSE_THEN `c3:B`
   (X_CHOOSE_THEN `c4:B` (X_CHOOSE_THEN `c6:B` STRIP_ASSUME_TAC))))) THEN
  UNDISCH_THEN `ec_ofj (l:B ring) t = (l,c1,c2,c3,c4,c6)`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th) THEN
  SUBGOAL_THEN `~(ec_disc (l:B ring,c1,c2,c3,c4,c6) = ring_0 l)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `t:B`] EC_OFJ_DISC_UNIT) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier
                (galois_group
                  (subfield_generated l
                    (t INSERT IMAGE (h:A->B) (ring_carrier k)),l) I) /\
         IMAGE (ec_map sg) (D:(B#B)option->bool) = D
         ==> !x. x IN ring_carrier (x0_function_field (k:A ring) M)
                 ==> sg ((ps:(((1->num)->A)#((1->num)->A)->bool)->B) x) =
                     ps x`
  ASSUME_TAC THENL
   [X_GEN_TAC `sg:B->B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `M:num`;
      `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `D:(B#B)option->bool`;
      `sg:B->B`] X0_FUNCTION_FIELD_TORSION_MODEL_STABILIZER_OF_DEGREE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k:A ring,k) (f:A->A) /\
    ?f'. ring_isomorphisms (k:A ring,k) (f,f')`
  (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `f':A->A` ASSUME_TAC)) THENL
   [UNDISCH_TAC `ring_automorphism (k:A ring) f` THEN
    REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier k ==> (f:A->A) c IN ring_carrier k) /\
    (!c. c IN ring_carrier k ==> (f':A->A) c IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `fs = laurent_coeffmap (k:A ring,k) (f:A->A)` THEN
  SUBGOAL_THEN
   `?fs'. ring_isomorphisms
           (x0_function_field (k:A ring) M,x0_function_field k M) (fs,fs')`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_automorphism (x0_function_field (k:A ring) M) fs` THEN
    REWRITE_TAC[ring_automorphism; ring_isomorphism];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier k
         ==> fs (laurent_const k c) = laurent_const k ((f:A->A) c)) /\
    fs (modular_jq (k:A ring)) = modular_jq k /\
    fs (laurent_qexpand k M (modular_jq k)) =
    laurent_qexpand k M (modular_jq k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "fs" THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST; MODULAR_JQ_COEFFMAP;
                 MODULAR_JQ_COEFFMAP_QEXPAND];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field (x0_function_field (k:A ring) M)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `field_extension (k:A ring,x0_function_field k M) (laurent_const k)` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (k:A ring) IN ring_carrier (x0_function_field k M) /\
    laurent_qexpand k M (modular_jq k) IN
    ring_carrier (x0_function_field k M) /\
    (!c. c IN ring_carrier k
         ==> laurent_const k c IN ring_carrier (x0_function_field k M))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD;
                 MODULAR_JQN_IN_X0_FUNCTION_FIELD] THEN
    UNDISCH_TAC
     `field_extension (k:A ring,x0_function_field k M) (laurent_const k)` THEN
    REWRITE_TAC[field_extension; ring_monomorphism; ring_homomorphism;
                SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (x0_function_field (k:A ring) M,l:B ring)
     ((ps:(((1->num)->A)#((1->num)->A)->bool)->B) o fs) /\
    ring_monomorphism (x0_function_field k M,l) ps /\
    ring_monomorphism (x0_function_field k M,l)
     ((ps:(((1->num)->A)#((1->num)->A)->bool)->B) o fs)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `x0_function_field (k:A ring) M` THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN CONJ_TAC THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`x0_function_field (k:A ring) M`; `l:B ring`; `l:B ring`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `(ps:(((1->num)->A)#((1->num)->A)->bool)->B) o
     (fs:(((1->num)->A)#((1->num)->A)->bool)->
         ((1->num)->A)#((1->num)->A)->bool)`]
   ALGEBRAIC_CLOSURE_UNIQUE_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[algebraic_extension; field_extension] THEN CONJ_TAC THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_GENERATED_IN_IMAGE THEN
    EXISTS_TAC `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k)` THEN
    ASM_REWRITE_TAC[] THEN
    (CONJ_TAC THENL
      [ALL_TAC;
       UNDISCH_TAC
        `algebraic_extension
          (subfield_generated l
            ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)),l) I` THEN
       REWRITE_TAC[algebraic_extension] THEN
       DISCH_THEN(MP_TAC o CONJUNCT2) THEN DISCH_THEN MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[]]) THEN
    REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    (CONJ_TAC THENL
      [EXISTS_TAC `modular_jq (k:A ring)` THEN ASM_REWRITE_TAC[o_THM];
       X_GEN_TAC `c:A` THEN DISCH_TAC]) THENL
     [EXISTS_TAC `laurent_const (k:A ring) c` THEN ASM_SIMP_TAC[];
      EXISTS_TAC `laurent_const (k:A ring) ((f':A->A) c)` THEN
      REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:B->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Gps" o REWRITE_RULE[o_THM]))) THEN
  SUBGOAL_THEN
   `ring_automorphism (l:B ring) G /\ ring_monomorphism (l,l) G /\
    ring_homomorphism (l,l) G`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ring_automorphism] THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM;
                 RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(G:B->B) t = t /\
    (!c. c IN ring_carrier k ==> G ((h:A->B) c) = h ((f:A->A) c)) /\
    G (ec_jinv (ec_velu (l:B ring,c1,c2,c3,c4,c6) D)) =
    ec_jinv (ec_velu (l,c1,c2,c3,c4,c6) D)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REMOVE_THEN "Gps" (MP_TAC o SPEC `modular_jq (k:A ring)`) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      REMOVE_THEN "Gps" (MP_TAC o SPEC `laurent_const (k:A ring) c`) THEN
      ASM_SIMP_TAC[];
      REMOVE_THEN "Gps" (MP_TAC o
        SPEC `laurent_qexpand (k:A ring) M (modular_jq k)`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `G:B->B`; `t:B`]
    EC_OFJ_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `(G:B->B) c1 = c1 /\ G c2 = c2 /\ G c3 = c3 /\ G c4 = c4 /\ G c6 = c6`
    STRIP_ASSUME_TAC THENL [MP_TAC th THEN SMT_TAC[]; ALL_TAC]) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `l:B ring`; `G:B->B`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`]
   EC_MAP_GROUP_HOMOMORPHISM_ALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p q. p IN group_carrier (ec_group (l:B ring,c1,c2,c3,c4,c6)) /\
          q IN group_carrier (ec_group (l,c1,c2,c3,c4,c6)) /\
          ec_map (G:B->B) p = ec_map G q
          ==> p = q`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:(B#B)option`; `q:(B#B)option`] THEN
    ASM_SIMP_TAC[EC_GROUP] THEN REWRITE_TAC[IN] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `l:B ring`; `G:B->B`; `c1:B`; `c2:B`; `c3:B`; `c4:B`;
      `c6:B`; `p:(B#B)option`; `q:(B#B)option`]
     EC_MAP_MONOMORPHISM_INJECTIVE) THEN
    ASM_SIMP_TAC[EC_POINTS_IMP_CURVE];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (ec_map (G:B->B)) (D:(B#B)option->bool) = D`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `M:num`;
      `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `D:(B#B)option->bool`;
      `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`] X0_MODEL_JINV_INJECTIVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(p /\ q /\ r) /\ s ==> p /\ q /\ r /\ s`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CYCLIC_SUBGROUP_MONOMORPHIC_IMAGE THEN
      EXISTS_TAC `ec_group (l:B ring,c1,c2,c3,c4,c6)` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`l:B ring`; `l:B ring`; `G:B->B`; `c1:B`; `c2:B`; `c3:B`; `c4:B`;
        `c6:B`; `D:(B#B)option->bool`]
       VELU_JINV_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `v:B->bool`; `m:B->bool`;
    `e:(B->bool)->A`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
    `(u:B,r:B,s:B,w:B)`] X0_MODEL_GOOD_MODEL_JINV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `v:B->bool`; `m:B->bool`; `e:(B->bool)->A`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] EC_GOOD_MODEL_RESIDUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY ABBREV_TAC
   [`a1 = (e:(B->bool)->A) (ring_coset (subring_generated l v) m b1)`;
    `a2 = (e:(B->bool)->A) (ring_coset (subring_generated l v) m b2)`;
    `a3 = (e:(B->bool)->A) (ring_coset (subring_generated l v) m b3)`;
    `a4 = (e:(B->bool)->A) (ring_coset (subring_generated l v) m b4)`;
    `a6 = (e:(B->bool)->A) (ring_coset (subring_generated l v) m b6)`] THEN
  ABBREV_TAC `j0 = ec_jinv (k:A ring,a1,a2,a3,a4,a6)` THEN
  SUBGOAL_THEN
   `!P. P IN D
        ==> P IN group_carrier (ec_group (l:B ring,c1,c2,c3,c4,c6)) /\
            ec_map (e:(B->bool)->A)
             (ec_vreduce l v m (ec_cov_point (l:B ring) (u,r,s,w) P)) IN
            ec_points (k:A ring,a1,a2,a3,a4,a6)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `(D:(B#B)option->bool) subgroup_of ec_group (l,c1,c2,c3,c4,c6)` THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`;
                   `u:B`; `r:B`; `s:B`; `w:B`] EC_COV_GROUP_ISOMORPHISM) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(u:B,r:B,s:B,w:B) IN ec_covs l` THEN
      ASM_REWRITE_TAC[IN_EC_COVS] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `P:(B#B)option` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `v:B->bool`; `m:B->bool`; `e:(B->bool)->A`;
      `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`]
     EC_GOOD_MODEL_REDUCTION_HOMOMORPHISM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o
      SPEC `ec_cov_point (l:B ring) (u,r,s,w) (P:(B#B)option)` o
      CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[EC_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `G:B->B`; `f:A->A`;
    `v:B->bool`; `m:B->bool`; `e:(B->bool)->A`; `j0:A`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `u:B`; `r:B`; `s:B`; `w:B`]
   X0_MODEL_GOOD_MODEL_TRANSPORT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN EC_OFJ_NORM_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\P. ec_cov_point k (gma:A#A#A#A)
                (ec_map (e:(B->bool)->A)
                  (ec_vreduce l v m (ec_cov_point (l:B ring) (u,r,s,w) P))))
          (D:(B#B)option->bool) =
    IMAGE (\P. ec_map (e':(B->bool)->A)
                (ec_vreduce l (IMAGE (G:B->B) v) (IMAGE G m)
                  (ec_cov_point l (G u,G r,G s,G w) P))) D`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `IMAGE (ec_map (f:A->A))
       (IMAGE (\P. ec_map (e:(B->bool)->A)
                    (ec_vreduce l v m (ec_cov_point (l:B ring) (u,r,s,w) P)))
              (D:(B#B)option->bool))` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      REWRITE_TAC[GSYM IMAGE_o; o_DEF];
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
       [SYM(ASSUME
         `IMAGE (ec_map (G:B->B)) (D:(B#B)option->bool) = D`)] THEN
      REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
      X_GEN_TAC `P:(B#B)option` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `M:num`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `D:(B#B)option->bool`;
    `v:B->bool`; `m:B->bool`; `IMAGE (G:B->B) v`; `IMAGE (G:B->B) m`;
    `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `(u:B,r:B,s:B,w:B)`;
    `(G:B->B) b1`; `(G:B->B) b2`; `(G:B->B) b3`; `(G:B->B) b4`;
    `(G:B->B) b6`; `((G:B->B) u,G r,G s,G w)`;
    `e:(B->bool)->A`; `e':(B->bool)->A`; `gma:A#A#A#A`]
   X0_MODEL_PLACE_OF_REDUCED_PAIR_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FUN_IN_IMAGE; IN_EC_COVS; RING_0; RING_1; FIELD_NONTRIVIAL;
                 EC_COV_ID];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:((1->num)->A)#((1->num)->A)->bool`
      STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `x0_function_field (k:A ring) M` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC
       `(ps:(((1->num)->A)#((1->num)->A)->bool)->B) z` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      USE_THEN "Gps" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC
     `(fs':(((1->num)->A)#((1->num)->A)->bool)->
           ((1->num)->A)#((1->num)->A)->bool)
      (y:((1->num)->A)#((1->num)->A)->bool)` THEN
    SUBGOAL_THEN
     `(fs':(((1->num)->A)#((1->num)->A)->bool)->
           ((1->num)->A)#((1->num)->A)->bool) y IN
      ring_carrier (x0_function_field (k:A ring) M)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `x0_function_field (k:A ring) M` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(ps:(((1->num)->A)#((1->num)->A)->bool)->B)
       (fs' (y:((1->num)->A)#((1->num)->A)->bool)) = z`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    UNDISCH_TAC `ring_monomorphism (l:B ring,l) (G:B->B)` THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `x0_function_field (k:A ring) M` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `(v:B->bool) SUBSET ring_carrier l` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REMOVE_THEN "Gps" (MP_TAC o
        SPEC `(fs':(((1->num)->A)#((1->num)->A)->bool)->
                   ((1->num)->A)#((1->num)->A)->bool) y`) THEN
      ASM_SIMP_TAC[]]]);;

(* ========================================================================= *)
(* FROBENIUS TWICE ON THE FUNCTION FIELD.                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The arithmetic Frobenius of the function field of X_0(N) applied twice is *)
(* the coefficient map of x -> x^(q^2), an automorphism of the field.        *)
(* ------------------------------------------------------------------------- *)

let ARITH_FROB_C_TWICE = prove
 (`!(k:A ring) q N.
        perfect_field k /\ prime q /\ ring_char k = q /\ ~(N = 0)
        ==> ring_automorphism (x0_function_field k N)
             (laurent_coeffmap (k,k) (\x. ring_pow k x (q EXP 2))) /\
            !y. y IN ring_carrier (x0_function_field k N)
                ==> FST(arith_frob_c k q N) y IN
                    ring_carrier (x0_function_field k N) /\
                    FST(arith_frob_c k q N) (FST(arith_frob_c k q N) y) =
                    laurent_coeffmap (k,k) (\x. ring_pow k x (q EXP 2)) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[perfect_field]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `q:num`; `N:num`] ARITH_FROB_C_SEMILINEAR) THEN
  ASM_REWRITE_TAC[IN_CURVE_SEMILINEAR_GROUP] THEN
  DISCH_THEN(ASSUME_TAC o el 2 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier (x0_function_field (k:A ring) N)
        ==> FST(arith_frob_c k q N) y IN
            ring_carrier (x0_function_field k N)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `x0_function_field (k:A ring) N` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier (x0_function_field (k:A ring) N)
        ==> FST(arith_frob_c k q N) (FST(arith_frob_c k q N) y) =
            laurent_coeffmap (k,k) (\x. ring_pow k x (q EXP 2)) y`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!z. z IN ring_carrier (x0_function_field (k:A ring) N)
          ==> FST(arith_frob_c k q N) z =
              laurent_coeffmap (k,k) (\x. ring_pow k x q) z`
    ASSUME_TAC THENL
     [REWRITE_TAC[arith_frob_c; FST] THEN SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN ring_carrier (x0_function_field (k:A ring) N)
          ==> laurent_coeffmap (k,k) (\x. ring_pow k x q) z IN
              ring_carrier (x0_function_field k N)`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(y:((1->num)->A)#((1->num)->A)->bool) IN
      ring_carrier (laurent_field k)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(y:((1->num)->A)#((1->num)->A)->bool) IN
        ring_carrier (x0_function_field k N)` THEN
      REWRITE_TAC[x0_function_field] THEN
      MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `k:A ring`; `\x:A. ring_pow k x q`;
      `y:((1->num)->A)#((1->num)->A)->bool`] LAURENT_COEFFMAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
      ASM_REWRITE_TAC[ring_endomorphism];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[laurent_coeffmap] THEN AP_TERM_TAC THEN ABS_TAC THEN
    ASM_SIMP_TAC[RING_POW_POW; LAURENT_COEFF_IN_CARRIER; EXP_2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_AUTOMORPHISM_EQ THEN
  EXISTS_TAC `FST(arith_frob_c (k:A ring) q N) o FST(arith_frob_c k q N)` THEN
  ASM_SIMP_TAC[RING_AUTOMORPHISM_COMPOSE; o_THM]);;

(* ========================================================================= *)
(* THE SUPERSINGULAR PLACES.                                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* In a model, with the degree dedekind_psi N: over k of characteristic q, q *)
(* prime to N, a place w of the function field at which j has a              *)
(* supersingular value is mapped onto itself by the coefficient map of       *)
(* x -> x^(q^2). A curve E0 over k with that invariant has no point of order *)
(* q; w is cut out by a valuation ring with reduced pair (E0,H)              *)
(* (X0_MODEL_PLACE_GOOD_MODEL); E0 with the coefficients raised to the power *)
(* q^2 is a change of variables gma of E0 that carries H onto its image      *)
(* under x -> x^(q^2) (EC_FROBSQ_SUBGROUP_IMAGE): the semilinear theorem.    *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_SS_PLACE_FROBSQ_FIXED = prove
 (`!(k:A ring) (l:B ring) h t N ps D q w.
        algebraically_closed_field k /\ algebraically_closed_field l /\
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        algebraic_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        prime q /\ ring_char k = q /\ ~(N = 0) /\ ~(q divides N) /\
        ring_homomorphism (x0_function_field k N,l) ps /\
        (!c. c IN ring_carrier k ==> ps (laurent_const k c) = h c) /\
        ps (modular_jq k) = t /\
        D subgroup_of ec_group (ec_ofj l t) /\
        cyclic_group (subgroup_generated (ec_group (ec_ofj l t)) D) /\
        D HAS_SIZE N /\
        ps (laurent_qexpand k N (modular_jq k)) =
        ec_jinv (ec_velu (ec_ofj l t) D) /\
        extension_degree (x0_function_field k 1,x0_function_field k N) I =
        dedekind_psi N /\
        curve_place (k,x0_function_field k N) (laurent_const k) w /\
        modular_jq k IN w /\
        curve_eval (k,x0_function_field k N) (laurent_const k) w
                   (modular_jq k) IN ec_ssjset q k
        ==> IMAGE (laurent_coeffmap (k,k) (\x. ring_pow k x (q EXP 2))) w =
            w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ perfect_field k` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (k:A ring) N = ring_0 k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC
   `a = curve_eval (k:A ring,x0_function_field k N) (laurent_const k) w
                   (modular_jq k)` THEN
  UNDISCH_TAC `(a:A) IN ec_ssjset q k` THEN
  REWRITE_TAC[ec_ssjset; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] EC_JINV_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier
                (galois_group
                  (subfield_generated l
                    (t INSERT IMAGE (h:A->B) (ring_carrier k)),l) I)
         ==> ((!x. x IN ring_carrier (x0_function_field (k:A ring) N)
                   ==> sg ((ps:(((1->num)->A)#((1->num)->A)->bool)->B) x) =
                       ps x) <=>
              IMAGE (ec_map sg) (D:(B#B)option->bool) = D)`
  ASSUME_TAC THENL
   [X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `N:num`;
      `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `D:(B#B)option->bool`;
      `sg:B->B`] X0_FUNCTION_FIELD_TORSION_MODEL_STABILIZER_OF_DEGREE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `N:num`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `D:(B#B)option->bool`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] X0_MODEL_PLACE_GOOD_MODEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`v:B->bool`; `m:B->bool`; `e:(B->bool)->A`; `b1:B`; `b2:B`; `b3:B`;
    `b4:B`; `b6:B`; `kap:B#B#B#B`; `H:(A#A)option->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?u r s z:B. (kap:B#B#B#B) = (u,r,s,z)`
   (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)
  THENL [MESON_TAC[PAIR_SURJECTIVE]; ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    fst(dest_var(lhs(concl th))) = "H")) THEN
  SUBGOAL_THEN `FINITE (H:(A#A)option->bool) /\ CARD H = N`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM HAS_SIZE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `q:num`;
    `H:(A#A)option->bool`] EC_FROBSQ_SUBGROUP_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gma:A#A#A#A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `2`] RING_AUTOMORPHISM_FROBENIUS_ITERATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `q:num`; `N:num`] ARITH_FROB_C_TWICE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `N:num`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `D:(B#B)option->bool`;
    `\x:A. ring_pow k x (q EXP 2)`; `v:B->bool`; `m:B->bool`;
    `e:(B->bool)->A`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
    `u:B`; `r:B`; `s:B`; `z:B`; `gma:A#A#A#A`]
   X0_MODEL_PLACE_OF_PAIR_SEMILINEAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same with the model as one antecedent, in the form in which           *)
(* X0_FUNCTION_FIELD_TORSION_MODEL gives it (the invariants of the quotients *)
(* by all the subgroups of the cyclic subgroup of the model).                *)
(* ------------------------------------------------------------------------- *)

let X0_SS_PLACE_FROBSQ_FIXED_IN_MODEL = prove
 (`!(k:A ring) q N w.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0) /\ ~(q divides N) /\
        extension_degree (x0_function_field k 1,x0_function_field k N) I =
        dedekind_psi N /\
        curve_place (k,x0_function_field k N) (laurent_const k) w /\
        modular_jq k IN w /\
        curve_eval (k,x0_function_field k N) (laurent_const k) w
                   (modular_jq k) IN ec_ssjset q k /\
        (?(l:B ring) h t ps D.
          algebraically_closed_field l /\ field_extension (k,l) h /\
          transcendental_over (k,l) h t /\
          algebraic_extension
           (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
          ring_homomorphism (x0_function_field k N,l) ps /\
          (!c. c IN ring_carrier k ==> ps (laurent_const k c) = h c) /\
          ps (modular_jq k) = t /\
          D subgroup_of ec_group (ec_ofj l t) /\
          cyclic_group (subgroup_generated (ec_group (ec_ofj l t)) D) /\
          D HAS_SIZE N /\
          (!d H. d divides N /\
                 H subgroup_of ec_group (ec_ofj l t) /\ H SUBSET D /\
                 H HAS_SIZE d /\
                 laurent_qexpand k d (modular_jq k) IN
                 ring_carrier (x0_function_field k N)
                 ==> ps (laurent_qexpand k d (modular_jq k)) =
                     ec_jinv (ec_velu (ec_ofj l t) H)))
        ==> IMAGE (laurent_coeffmap (k,k) (\x. ring_pow k x (q EXP 2))) w =
            w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `N:num`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `D:(B#B)option->bool`;
    `q:num`; `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   X0_MODEL_SS_PLACE_FROBSQ_FIXED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[DIVIDES_REFL; SUBSET_REFL] THEN
  ASM_SIMP_TAC[MODULAR_JQN_IN_X0_FUNCTION_FIELD;
               ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* THE SUPERSINGULAR PLACES ARE FIXED BY THE SQUARE OF THE ARITHMETIC        *)
(* FROBENIUS: for k algebraically closed of characteristic q, q prime to N,  *)
(* and the function field of level N of degree dedekind_psi N over the field *)
(* of level 1. A model exists (X0_FUNCTION_FIELD_TORSION_MODEL), and the     *)
(* arithmetic Frobenius twice is the coefficient map of x -> x^(q^2) on the  *)
(* field (ARITH_FROB_C_TWICE).                                               *)
(* ------------------------------------------------------------------------- *)

let X0_SS_PLACES_FROB_SQ_FIXED_OF_DEGREE = prove
 (`!(k:A ring) q N w.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0) /\ ~(q divides N) /\
        extension_degree (x0_function_field k 1,x0_function_field k N) I =
        dedekind_psi N /\
        w IN ss_places q N k
        ==> IMAGE (FST(arith_frob_c k q N))
                  (IMAGE (FST(arith_frob_c k q N)) w) = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ perfect_field k` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(w:(((1->num)->A)#((1->num)->A)->bool)->bool) IN ss_places q N k` THEN
  REWRITE_TAC[SS_PLACES; IS_SUPERSINGULAR_PLACE; IS_AFFINE_GEOM_PLACE;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`; `N:num`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   (INST_TYPE [`:(((1->num)->A)#((1->num)->A)->bool)#num`,`:B`]
     X0_SS_PLACE_FROBSQ_FIXED_IN_MODEL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC X0_FUNCTION_FIELD_TORSION_MODEL THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
  X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  MP_TAC(SPECL [`k:A ring`; `q:num`; `N:num`] ARITH_FROB_C_TWICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `y:((1->num)->A)#((1->num)->A)->bool` o
    CONJUNCT2) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o el 3 o CONJUNCTS o MATCH_MP CURVE_PLACE_IMP) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The smallest case, with no antecedent on the degree: at the level 1 the   *)
(* function field is the field generated by j and the constants, of degree   *)
(* dedekind_psi 1 = 1 over itself.                                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0ss_frobsq_saved_interface;;
type_invention_error := mg_x0ss_frobsq_saved_tie;;
