(* ========================================================================= *)
(* THE DOOR AT A GOOD PRIME FOR J_0(p), AND THE DISPLACEMENTS OF THE INERTIA *)
(* GROUP AT A GOOD PRIME.                                                    *)
(*                                                                           *)
(* k is an algebraically closed field of characteristic 0 that is Galois     *)
(* over its prime field, h the homomorphism of the rational field into k, p  *)
(* a prime, (v,m) a valuation ring of k with its maximal ideal over a prime  *)
(* r other than p. The residue field is quotient_ring (subring_generated k   *)
(* v) m with the residue map ring_coset (subring_generated k v) m.           *)
(*                                                                           *)
(* X0_DOOR_SETTING  the facts of the setting: k is algebraic over the        *)
(*    rational field, the residue field is algebraically closed of           *)
(*    characteristic r with every element fixed by a power of the r-th power *)
(*    map, v is the unit ball of an absolute value, and the Galois,          *)
(*    decomposition and inertia groups over the rational field are those     *)
(*    over the prime field.                                                  *)
(* X0_DOOR_INSTANCE  good reduction of X_0(p) at r: a place specialization   *)
(*    and a covering with one component with the same place map              *)
(*    (X0N_COVERING_ONE of FLT/mg_x0model_cover_one.ml at this residue       *)
(*    field).                                                                *)
(* X0_DOOR_AT_GOOD_PRIME  THE DOOR: the kernel K of the specialization of    *)
(*    J_0(p) at (v,m) is a subgroup without elements other than 0 of q-power *)
(*    order and q-divisible, q a prime other than r (CURVE_CHART_SP_KERNEL_  *)
(*    OVER_PRIME); a Frobenius element at (v,m) maps K into K and one        *)
(*    multiple other than 0 carries every class fixed by it into K (X0_      *)
(*    COVERING_KERNEL_FROBENIUS); the classes x - (infinity) and x - (0) of  *)
(*    the cusp rule lie in K (X0_COVERING_KERNEL_CUSP_RULE).                 *)
(* X0_DOOR_UNRAMIFIED  for a in the inertia group at (v,m) and any class z   *)
(*    of J_0(p): if a z / z has q-power order, q a prime other than r, then  *)
(*    a z = z (a z / z lies in K: X0_COVERING_KERNEL_INERTIA).               *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0door_end_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_cover_one.ml";;
type_invention_error := false;;
needs "FLT/mg_x0door_kernel.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_one.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_inputs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_base.ml";;
type_invention_error := false;;
needs "FLT/rds_residual.ml";;
type_invention_error := true;;

let mg_x0door_end_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* 1. THE SETTING.                                                           *)
(* ========================================================================= *)

let X0_DOOR_SETTING = prove
 (`!(k:A ring) (h:real->A) p r v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h /\
        prime p /\ prime r /\ ~(r = p) /\ valuation_lies_over k (v,m) r
        ==> field k /\ algebraic_extension (rational_field,k) h /\
            algebraic_extension (subfield_generated k {},k) I /\
            ~(p = 0) /\ ~(r divides p) /\ v subring_of k /\
            field(quotient_ring (subring_generated k v) m) /\
            ring_homomorphism
              (subring_generated k v,quotient_ring (subring_generated k v) m)
              (ring_coset (subring_generated k v) m) /\
            IMAGE (ring_coset (subring_generated k v) m) v =
            ring_carrier(quotient_ring (subring_generated k v) m) /\
            (!a. a IN v
                 ==> (ring_coset (subring_generated k v) m a =
                      ring_0 (quotient_ring (subring_generated k v) m) <=>
                      a = ring_0 k \/ ~(ring_inv k a IN v))) /\
            algebraically_closed_field
             (quotient_ring (subring_generated k v) m) /\
            ring_char (quotient_ring (subring_generated k v) m) = r /\
            (!a. a IN ring_carrier (quotient_ring (subring_generated k v) m)
                 ==> ?n. 0 < n /\
                         ring_pow (quotient_ring (subring_generated k v) m)
                                  a (r EXP n) = a) /\
            galois_group (rational_field,k) h =
            galois_group (subfield_generated k {},k) I /\
            (!b. decomposition_group (rational_field,k) h b =
                 decomposition_group (subfield_generated k {},k) I b) /\
            (!b c. inertia_group (rational_field,k) h b c =
                   inertia_group (subfield_generated k {},k) I b c) /\
            ?abv. absolute_value k abv /\
                  (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_ALGEBRAIC_EXTENSION) THEN
  SUBGOAL_THEN `algebraic_extension (rational_field,k) (h:real->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_EXTENSION_RATIONAL_OF_PRIME_SUBFIELD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(r divides p) /\ (v:A->bool) subring_of k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ; DIVIDES_PRIME_PRIME; valuation_lies_over;
                  valuation_subring];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_RATIONAL_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `r:num`; `v:A->bool`; `m:A->bool`]
   MG_IP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `r:num`; `v:A->bool`; `m:A->bool`]
   MG_IP_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `r:num`; `v:A->bool`; `m:A->bool`]
   QBAR_VALUATION_LIES_OVER_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 2. THE INSTANCE: GOOD REDUCTION OF X_0(p) AT r.                           *)
(* ========================================================================= *)

let X0_DOOR_INSTANCE = prove
 (`!(k:A ring) (h:real->A) p r v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h /\
        prime p /\ prime r /\ ~(r = p) /\ valuation_lies_over k (v,m) r
        ==> ?abv sp sppic w0 r0.
              place_specialization
               (quotient_ring (subring_generated k v) m) k h p r v m
               (ring_coset (subring_generated k v) m) sp sppic /\
              curve_one_component_covering
               (k,modular_function_field_bar k h p) (laurent_const k)
               (v,abv)
               (x0_function_field (quotient_ring (subring_generated k v) m) p,
                laurent_const (quotient_ring (subring_generated k v) m) o
                ring_coset (subring_generated k v) m)
               (w0,r0)
               ({W | curve_place (k,modular_function_field_bar k h p)
                                 (laurent_const k) W},sp)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `r:num`; `v:A->bool`; `m:A->bool`]
   X0_DOOR_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `abv:A->real` THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated (k:A ring) v) m`; `k:A ring`;
    `h:real->A`; `p:num`; `r:num`; `v:A->bool`; `m:A->bool`;
    `ring_coset (subring_generated (k:A ring) v) m`; `abv:A->real`]
   X0N_COVERING_ONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let spv = fst(dest_exists(concl th)) in
    X_CHOOSE_THEN spv (fun th' ->
      let spp = fst(dest_exists(concl th')) in
      X_CHOOSE_THEN spp (fun th'' ->
        MAP_EVERY EXISTS_TAC
         [spv; spp;
          `modular_localized
            (k:A ring,quotient_ring (subring_generated k v) m) v
            (ring_coset (subring_generated k v) m) p`;
          `modular_red_loc_hom
            (k:A ring,quotient_ring (subring_generated k v) m) v
            (ring_coset (subring_generated k v) m) p`] THEN
        REWRITE_TAC[th'']) th') th));;

(* ------------------------------------------------------------------------- *)
(* Instantiation by the names of the variables of the goal.                  *)
(* ------------------------------------------------------------------------- *)

let dr_var ((asl,w):goal) (s:string) =
  let fvs = freesl (w::map (concl o snd) asl) in
  try find (fun x -> fst(dest_var x) = s) fvs
  with Failure _ -> failwith("dr_var: no variable " ^ s);;

let (DR_SPECL_TAC:string list -> thm -> tactic) =
  fun l th gl -> MP_TAC(ISPECL (map (dr_var gl) l) th) gl;;

(* The setting and the instance as assumptions, with kr for the residue      *)
(* field and red for the residue map.                                        *)

let DR_INSTANCE_TAC:tactic =
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `r:num`; `v:A->bool`; `m:A->bool`]
   X0_DOOR_SETTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    (fun th -> end_itlist CONJ (butlast (CONJUNCTS th)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `r:num`; `v:A->bool`; `m:A->bool`]
   X0_DOOR_INSTANCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN
   (CONJUNCTS_THEN2 (LABEL_TAC "ps") (LABEL_TAC "cov"))) THEN
  ABBREV_TAC `kr = quotient_ring (subring_generated (k:A ring) v) m` THEN
  ABBREV_TAC `red = ring_coset (subring_generated (k:A ring) v) m`;;

(* ========================================================================= *)
(* 3. THE DOOR AT A GOOD PRIME.                                              *)
(* ========================================================================= *)

let X0_DOOR_AT_GOOD_PRIME = prove
 (`!(k:A ring) (h:real->A) p r v m.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\
    prime p /\ prime r /\ ~(r = p) /\ valuation_lies_over k (v,m) r
    ==> ?K. K subgroup_of jzero k h p /\
            (!q x n. prime q /\ ~(q = r) /\ x IN K /\
                     group_pow (jzero k h p) x (q EXP n) =
                     group_id (jzero k h p)
                     ==> x = group_id (jzero k h p)) /\
            (!q x. prime q /\ ~(q = r) /\ x IN K
                   ==> ?y. y IN K /\ group_pow (jzero k h p) y q = x) /\
            (!sg. is_frobenius_at (subfield_generated k {},k) I (v,m) r sg
                  ==> (!x. x IN K ==> mg_jzero_act k sg x IN K) /\
                      ?M. ~(M = 0) /\
                          !z. z IN group_carrier (jzero k h p) /\
                              mg_jzero_act k sg z = z
                              ==> group_pow (jzero k h p) z M IN K) /\
            (!x j1 j2.
               curve_place (k,modular_function_field_bar k h p)
                           (laurent_const k) x /\
               curve_place_degree (k,modular_function_field_bar k h p)
                                  (laurent_const k) x = 1 /\
               j1 IN ring_carrier k /\ j2 IN ring_carrier k /\
               (!g. g IN group_carrier
                          (galois_group(subfield_generated k {},k) I)
                    ==> IMAGE (laurent_coeffmap (k,k) g) x = x) /\
               &0 < curve_ord (modular_function_field_bar k h p) x
                     (ring_sub (modular_function_field_bar k h p)
                       (modular_jq k) (laurent_const k j1)) /\
               &0 < curve_ord (modular_function_field_bar k h p) x
                     (ring_sub (modular_function_field_bar k h p)
                       (laurent_qexpand k p (modular_jq k))
                       (laurent_const k j2)) /\
               ~(j1 IN v)
               ==> (~(j2 = ring_0 k) /\
                    ring_div k j2 (ring_pow k j1 p) IN v /\
                    ring_div k (ring_pow k j1 p) j2 IN v
                    ==> right_coset
                         (free_abelian_group
                           {w | curve_place
                                 (k,modular_function_field_bar k h p)
                                 (laurent_const k) w})
                         (curve_principal_divisors
                           (k,modular_function_field_bar k h p)
                           (laurent_const k) INTER
                          {d | curve_divisor_degree
                                (k,modular_function_field_bar k h p)
                                (laurent_const k) d = &0})
                         (place_diff x (cusp_infty_bar k h p)) IN K) /\
                   (~(ring_pow k j2 p = ring_0 k) /\
                    ring_div k (ring_pow k j2 p) j1 IN v /\
                    ring_div k j1 (ring_pow k j2 p) IN v
                    ==> right_coset
                         (free_abelian_group
                           {w | curve_place
                                 (k,modular_function_field_bar k h p)
                                 (laurent_const k) w})
                         (curve_principal_divisors
                           (k,modular_function_field_bar k h p)
                           (laurent_const k) INTER
                          {d | curve_divisor_degree
                                (k,modular_function_field_bar k h p)
                                (laurent_const k) d = &0})
                         (place_diff x (cusp_zero_bar k h p)) IN K))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DR_INSTANCE_TAC THEN
  EXISTS_TAC
   `group_kernel
     (jzero (k:A ring) h p,
      curve_pic0
       (subfield_generated (x0_function_field (kr:(A->bool)ring) p)
         (IMAGE (laurent_const kr o (red:A->A->bool)) v),
        x0_function_field kr p) I)
     (curve_chart_sp
       ({W | curve_place (k,modular_function_field_bar k h p)
                         (laurent_const k) W},
        (sp:((((1->num)->A)#((1->num)->A)->bool)->bool)->
            ((((1->num)->(A->bool))#((1->num)->(A->bool))->bool)->bool))))`
  THEN
  (* a subgroup, without q-power torsion, q-divisible *)
  USE_THEN "cov" (fun cov -> MP_TAC(SPECL [`m:A->bool`; `r:num`]
   (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_CHART_SP_KERNEL_OVER_PRIME)
             cov))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM jzero] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [(* the Frobenius elements *)
    X_GEN_TAC `sg:A->A` THEN REWRITE_TAC[is_frobenius_at; mg_jzero_act] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(sg:A->A) IN
      group_carrier (galois_group (subfield_generated (k:A ring) {},k) I)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV
       [CONJUNCT1 DECOMPOSITION_GROUP]) THEN
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    DR_SPECL_TAC
     ["kr"; "k"; "h"; "p"; "r"; "v"; "m"; "red"; "abv"; "w0"; "r0"; "sp";
      "sppic"; "sg"] X0_COVERING_KERNEL_FROBENIUS THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[is_frobenius_at]; DISCH_THEN ACCEPT_TAC];
    (* the cusp rule *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    DR_SPECL_TAC
     ["kr"; "k"; "h"; "p"; "r"; "v"; "m"; "red"; "abv"; "w0"; "r0"; "sp";
      "sppic"; "x"; "j1"; "j2"] X0_COVERING_KERNEL_CUSP_RULE THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT];
      DISCH_THEN ACCEPT_TAC]]);;

(* ========================================================================= *)
(* 4. THE INERTIA GROUP AT A GOOD PRIME: A DISPLACEMENT OF q-POWER ORDER IS  *)
(* TRIVIAL.                                                                  *)
(* ========================================================================= *)

let X0_DOOR_UNRAMIFIED = prove
 (`!(k:A ring) (h:real->A) p q r v m a z j.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\
    prime p /\ prime q /\ prime r /\ ~(r = p) /\ ~(r = q) /\
    valuation_lies_over k (v,m) r /\
    a IN group_carrier
          (inertia_group (subfield_generated k {},k) I
                         (subring_generated k v) m) /\
    z IN group_carrier (jzero k h p) /\
    group_pow (jzero k h p)
      (group_div (jzero k h p) (mg_jzero_act k a z) z) (q EXP j) =
    group_id (jzero k h p)
    ==> mg_jzero_act k a z = z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mg_jzero_act] THEN STRIP_TAC THEN
  DR_INSTANCE_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP (REWRITE_RULE[SUBSET] GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) o
    REWRITE_RULE[inertia_group]) THEN
  DR_SPECL_TAC
   ["kr"; "k"; "h"; "p"; "r"; "v"; "m"; "red"; "abv"; "w0"; "r0"; "sp";
    "sppic"; "a"; "z"] X0_COVERING_KERNEL_INERTIA THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "az") (LABEL_TAC "ker")) THEN
  USE_THEN "cov" (fun cov -> MP_TAC(SPECL [`m:A->bool`; `r:num`]
   (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_CHART_SP_KERNEL_OVER_PRIME)
             cov))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM jzero] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`q:num`;
    `group_div (jzero (k:A ring) h p)
       (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) (a:A->A))))
              z) z`;
    `j:num`] o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_DIV_EQ_ID]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0door_end_saved_interface;;
type_invention_error := mg_x0door_end_saved_tie;;
