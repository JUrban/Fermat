(* ========================================================================= *)
(* THE PRIME p THAT DIVIDES THE LEVEL ONCE: THE FINITE PART OF THE TORSION   *)
(* OF J_0(N p) UNDER THE INERTIA GROUP AND THE DECOMPOSITION GROUP.          *)
(*                                                                           *)
(* k is algebraically closed and algebraic over the rationals through h, N   *)
(* is not 0, p is a prime not dividing N, (v,m) a place of k over p;         *)
(* mg_ip_fin k h N p (v,m) n is the finite part of the classes of            *)
(* jzero k h (N * p) killed by n (FLT/mg_ip_defs.ml), and gal sg =           *)
(* IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) the     *)
(* action of an automorphism sg of k on the classes.                         *)
(*  - MG_IP_FIN_DECOMPOSITION_OF_INSTANCE: if an instance mg_ip_instance     *)
(*    exists, every element of the decomposition group at m maps the finite  *)
(*    part into itself: it maps each of the two chart domains of the chosen  *)
(*    covering into itself (X0NQ_DOM_GALOIS of FLT/                          *)
(*    mg_x0inst_galois.ml, for the named domains of the chosen instance:     *)
(*    MG_IP_COVER_EXPLICIT), and that suffices (MG_IP_FIN_GALOIS_OF_DOMAINS  *)
(*    of FLT/mg_ip_fin.ml). A Frobenius element permutes the crossings       *)
(*    and is not the identity on the residue curve: nothing of that kind is  *)
(*    used. The prime p = 2 is included.                                     *)
(*  - For p odd an instance exists by MG_IP_INSTANCE_EXISTS (FLT/            *)
(*    mg_ip_exists.ml). MG_IP_P1: the inertia group moves every class        *)
(*    killed by n inside its coset of the finite part (n may be a power of   *)
(*    p, or 0).                                                              *)
(*    MG_IP_P2_SUBGROUP, MG_IP_P2_DECOMPOSITION: the finite part is a        *)
(*    subgroup, and the decomposition group maps it into itself.             *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_ip_cover_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ip_exists.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_fin.ml";;
(* the files that the next line still reads are read with real on top,   *)
(* then complex, num, int: as in a first load of that file               *)
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_ip_inputs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_galois.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_defs.ml";;
type_invention_error := true;;

let mg_ip_cover_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The decomposition group maps the finite part into itself.                 *)
(* ------------------------------------------------------------------------- *)

let MG_IP_FIN_DECOMPOSITION_OF_INSTANCE = prove
 (`!(k:A ring) (h:real->A) N p v m.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
        ~(p divides N) /\ valuation_lies_over k (v,m) p /\
        (?c d. mg_ip_instance k h N p (v,m) c d)
        ==> !n sg x.
              sg IN group_carrier
                     (decomposition_group (rational_field,k) h m) /\
              x IN mg_ip_fin k h N p (v,m) n
              ==> IMAGE (frag_extend (frag_of o
                           IMAGE (laurent_coeffmap (k,k) sg))) x IN
                  mg_ip_fin k h N p (v,m) n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let c = CONJUNCTS th in
    LABEL_TAC "inst" (el 6 c) THEN LABEL_TAC "alg" (el 1 c) THEN
    STRIP_ASSUME_TAC(MATCH_MP MG_IP_SETTING
     (end_itlist CONJ [el 0 c; el 1 c; el 2 c; el 3 c; el 4 c; el 5 c]))) THEN
  USE_THEN "inst" (MP_TAC o MATCH_MP MG_IP_COVER_EXPLICIT) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ceq")
   (LABEL_TAC "ps" o el 2 o CONJUNCTS)) THEN
  REPEAT GEN_TAC THEN INTRO_TAC "sgd xf" THEN
  SUBGOAL_THEN
   `sg IN group_carrier(galois_group (rational_field,k) (h:real->A))`
  (LABEL_TAC "sgg") THENL
   [USE_THEN "sgd" MP_TAC THEN REWRITE_TAC[decomposition_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k) (h:real->A)`
  (LABEL_TAC "hh") THENL
   [USE_THEN "alg" (ACCEPT_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
      MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION);
    ALL_TAC] THEN
  (* the decomposition group and the two named domains *)
  USE_THEN "ps" (fun ps -> MP_TAC(ISPECL
    (snd(strip_comb(concl ps)) @ [`sg:A->A`]) X0NQ_DOM_GALOIS)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM]) THEN
  USE_THEN "ceq" (fun c -> USE_THEN "sgg" (fun s ->
    MP_TAC(mg_ip_inst_first 2 MG_IP_FIN_GALOIS_OF_DOMAINS [c; s]))) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN MATCH_MP_TAC THEN USE_THEN "xf" ACCEPT_TAC);;

(* ========================================================================= *)
(* p ODD: THE STATEMENTS AT EVERY PLACE OVER p.                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For sg in the inertia group and every class x killed by n (n = 0: every   *)
(* class), sg x / x lies in the finite part.                                 *)
(* ------------------------------------------------------------------------- *)

let MG_IP_P1 = prove
 (`!(k:A ring) (h:real->A) (N:num) (p:num) v m n sg x.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
    sg IN group_carrier(inertia_group (rational_field,k) h
                          (subring_generated k v) m) /\
    x IN group_carrier(jzero k h (N * p)) /\
    group_pow (jzero k h (N * p)) x n = group_id(jzero k h (N * p))
    ==> group_mul (jzero k h (N * p))
          (IMAGE (frag_extend (frag_of o
                    IMAGE (laurent_coeffmap (k,k) sg))) x)
          (group_inv (jzero k h (N * p)) x) IN
        mg_ip_fin k h N p (v,m) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MG_IP_INERTIA_MONODROMY_OF_INSTANCE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MG_IP_INSTANCE_EXISTS THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The finite part is a subgroup, and the decomposition group maps it into   *)
(* itself.                                                                   *)
(* ------------------------------------------------------------------------- *)

let MG_IP_P2_SUBGROUP = prove
 (`!(k:A ring) (h:real->A) (N:num) (p:num) v m.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p
    ==> !n. mg_ip_fin k h N p (v,m) n subgroup_of jzero k h (N * p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MG_IP_FIN_SUBGROUP_OF_INSTANCE THEN
  MATCH_MP_TAC MG_IP_INSTANCE_EXISTS THEN ASM_REWRITE_TAC[]);;

let MG_IP_P2_DECOMPOSITION = prove
 (`!(k:A ring) (h:real->A) (N:num) (p:num) v m.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p
    ==> !n sg x.
          sg IN group_carrier(decomposition_group (rational_field,k) h m) /\
          x IN mg_ip_fin k h N p (v,m) n
          ==> IMAGE (frag_extend (frag_of o
                       IMAGE (laurent_coeffmap (k,k) sg))) x IN
              mg_ip_fin k h N p (v,m) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MG_IP_FIN_DECOMPOSITION_OF_INSTANCE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MG_IP_INSTANCE_EXISTS THEN ASM_REWRITE_TAC[]);;

the_interface := mg_ip_cover_saved_interface;;
type_invention_error := mg_ip_cover_saved_tie;;
