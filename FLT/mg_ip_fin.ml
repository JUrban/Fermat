(* ========================================================================= *)
(* THE PRIME p THAT DIVIDES THE LEVEL ONCE: THE FINITE PART OF THE TORSION   *)
(* OF J_0(N p) UNDER THE GALOIS GROUP.                                       *)
(*                                                                           *)
(* k is a field with a homomorphism h from the rationals, (v,m) a place of   *)
(* k over p. The finite part mg_ip_fin k h N p (v,m) n (FLT/                 *)
(* mg_ip_defs.ml) is the set of the classes of jzero k h (N * p) killed by n *)
(* that are good for the chosen covering of X_0(N p) at (v,m). An            *)
(* automorphism sg of k acts on the classes through the coefficients of the  *)
(* functions:                                                                *)
(*   gal sg = IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k)    *)
(*            sg))).                                                         *)
(* The theorems, each with the antecedent that an instance mg_ip_instance    *)
(* exists (the chosen covering is then an instance):                         *)
(*  - MG_IP_INERTIA_MONODROMY_OF_INSTANCE: for sg in the inertia group at    *)
(*    (v,m) and a class x killed by n, gal sg x / x lies in the finite part  *)
(*    (CURVE_COVER_INERTIAL_DEPTH_FIN of FLT/mg_cover_parts_maps.ml          *)
(*    with the inertial clause of the instance). No condition on n: n may    *)
(*    be a power of p, or 0.                                                 *)
(*  - MG_IP_FIN_SUBGROUP_OF_INSTANCE: the finite part is a subgroup of       *)
(*    jzero k h (N * p).                                                     *)
(*  - MG_IP_FIN_GALOIS_OF_DOMAINS: an element sg of the Galois group of k    *)
(*    over the rationals whose action on the places maps each of the two     *)
(*    chart domains of the chosen covering into itself maps the finite part  *)
(*    into itself (CURVE_COVER_STABLE_DOMAINS_GOOD).                         *)
(* General lemma: MODULAR_FUNCTION_FIELD_BAR_GALOIS_COEFFMAP (an element     *)
(* of the Galois group of k over the rationals acts on the function field    *)
(* of level n through the coefficients by a ring automorphism over itself).  *)
(*                                                                           *)
(* The file needs FLT/mg_cover_parts_maps.ml and FLT/                        *)
(* mg_ip_indep.ml (mg_ip_cover and its lemmas, the rule mg_ip_inst_first);   *)
(* it pins the numeral priorities after its needs lines and restores the     *)
(* interface and the type invention flag at its end.                         *)
(* ========================================================================= *)

let mg_ip_fin_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_parts_maps.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_indep.ml";;
type_invention_error := true;;

let mg_ip_fin_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An element of the Galois group of k over the rationals: its action on the *)
(* coefficients is a ring automorphism of the function field of level n,     *)
(* over the automorphism of k.                                               *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FUNCTION_FIELD_BAR_GALOIS_COEFFMAP = prove
 (`!(k:B ring) (h:real->B) n sg.
        field k /\ ring_homomorphism(rational_field,k) h /\
        sg IN group_carrier(galois_group (rational_field,k) h)
        ==> ring_automorphism (modular_function_field_bar k h n)
              (laurent_coeffmap (k,k) sg) /\
            ring_automorphism k sg /\
            (!c. c IN ring_carrier k
                 ==> laurent_coeffmap (k,k) sg (laurent_const k c) =
                     laurent_const k (sg c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_automorphism (k:B ring) sg` ASSUME_TAC THENL
   [UNDISCH_TAC
     `sg IN group_carrier(galois_group (rational_field,k) (h:real->B))` THEN
    SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k:B ring,k) sg` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[modular_function_field_bar] THEN
    MATCH_MP_TAC LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST]]);;

(* ========================================================================= *)
(* THE FINITE PART OF THE CHOSEN INSTANCE.                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The inertia group moves every class killed by n inside its coset of the   *)
(* finite part.                                                              *)
(* ------------------------------------------------------------------------- *)

let MG_IP_INERTIA_MONODROMY_OF_INSTANCE = prove
 (`!(k:A ring) (h:real->A) N p v m n sg x.
        (?c d. mg_ip_instance k h N p (v,m) c d) /\
        sg IN group_carrier(inertia_group (rational_field,k) h
                              (subring_generated k v) m) /\
        x IN group_carrier(jzero k h (N * p)) /\
        group_pow (jzero k h (N * p)) x n = group_id(jzero k h (N * p))
        ==> group_mul (jzero k h (N * p))
              (IMAGE (frag_extend (frag_of o
                        IMAGE (laurent_coeffmap (k,k) sg))) x)
              (group_inv (jzero k h (N * p)) x) IN
            mg_ip_fin k h N p (v,m) n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[jzero] THEN INTRO_TAC "inst sgi xc xn" THEN
  USE_THEN "inst" (MP_TAC o MATCH_MP MG_IP_COVER_EXPAND) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ceq") MP_TAC) THEN
  REWRITE_TAC[mg_ip_instance; LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let c = CONJUNCTS th in
    LABEL_TAC "cov" (el 6 c) THEN LABEL_TAC "f2" (el 10 c)) THEN
  USE_THEN "f2" (fun th -> USE_THEN "sgi" (LABEL_TAC "ind" o MATCH_MP th)) THEN
  USE_THEN "cov" (fun c -> USE_THEN "ind" (fun i ->
   USE_THEN "xc" (fun a -> USE_THEN "xn" (fun b ->
    MP_TAC(MATCH_MP CURVE_COVER_INERTIAL_DEPTH_FIN
            (CONJ c (CONJ i (CONJ a b)))))))) THEN
  USE_THEN "ceq" (fun th ->
    REWRITE_TAC[MATCH_MP MG_IP_PARTS th; group_div]));;

(* ------------------------------------------------------------------------- *)
(* The finite part is a subgroup.                                            *)
(* ------------------------------------------------------------------------- *)

let MG_IP_FIN_SUBGROUP_OF_INSTANCE = prove
 (`!(k:A ring) (h:real->A) N p v m.
        (?c d. mg_ip_instance k h N p (v,m) c d)
        ==> !n. mg_ip_fin k h N p (v,m) n subgroup_of jzero k h (N * p)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "inst") THEN
  USE_THEN "inst" (MP_TAC o MATCH_MP MG_IP_COVER_EXPAND) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ceq") MP_TAC) THEN
  REWRITE_TAC[mg_ip_instance; LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "cov" o el 6 o CONJUNCTS) THEN
  USE_THEN "ceq" (fun th -> REWRITE_TAC[MATCH_MP MG_IP_PARTS th; jzero]) THEN
  USE_THEN "cov" (fun c ->
    MATCH_ACCEPT_TAC(MATCH_MP CURVE_COVER_FIN_SUBGROUP c)));;

(* ------------------------------------------------------------------------- *)
(* An element of the Galois group of k over the rationals that maps each of  *)
(* the two chart domains of the chosen covering into itself maps the finite  *)
(* part into itself.                                                         *)
(* ------------------------------------------------------------------------- *)

let MG_IP_FIN_GALOIS_OF_DOMAINS = prove
 (`!(k:A ring) (h:real->A) N p v m dom1 pm1 dom2 pm2
    abv w1 r1 w2 r2 mm adom t1 t2 qe wd xs sg.
        mg_ip_cover k h N p (v,m) =
        (((dom1,pm1),(dom2,pm2)),
         (abv,(w1,r1),(w2,r2),mm,(adom,t1,t2,qe,wd),xs)) /\
        sg IN group_carrier(galois_group (rational_field,k) h) /\
        field k /\ ring_homomorphism(rational_field,k) h /\
        (?c d. mg_ip_instance k h N p (v,m) c d) /\
        (!P. P IN dom1 ==> IMAGE (laurent_coeffmap (k,k) sg) P IN dom1) /\
        (!P. P IN dom2 ==> IMAGE (laurent_coeffmap (k,k) sg) P IN dom2)
        ==> !n x. x IN mg_ip_fin k h N p (v,m) n
                  ==> IMAGE (frag_extend (frag_of o
                               IMAGE (laurent_coeffmap (k,k) sg))) x IN
                      mg_ip_fin k h N p (v,m) n`,
  REPEAT GEN_TAC THEN INTRO_TAC "ceq sgg fk hh inst d1 d2" THEN
  USE_THEN "inst" (MP_TAC o MATCH_MP MG_IP_COVER) THEN
  USE_THEN "ceq" (fun th -> REWRITE_TAC[th; FST; SND]) THEN
  REWRITE_TAC[mg_ip_instance; LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "cov" o el 6 o CONJUNCTS) THEN
  USE_THEN "ceq" (fun th -> REWRITE_TAC[MATCH_MP MG_IP_PARTS th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N * p`; `sg:A->A`]
    MODULAR_FUNCTION_FIELD_BAR_GALOIS_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "asg")
   (CONJUNCTS_THEN2 (LABEL_TAC "atg") (LABEL_TAC "sl"))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "asg" (fun a -> USE_THEN "atg" (fun b ->
    MP_TAC(mg_ip_inst_first 3 CURVE_COVER_STABLE_DOMAINS_GOOD
            [c; a; b])))) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2));;

the_interface := mg_ip_fin_saved_interface;;
type_invention_error := mg_ip_fin_saved_tie;;
