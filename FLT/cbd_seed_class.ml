(* ========================================================================= *)
(* Langlands-Tunnell at 3, cyclic base change for GL2 by the cuspidal simple *)
(* trace formula: the last step of the theta lift. The theta form of the     *)
(* seed character on the field K6 of the tower is a member of a class space  *)
(* with a table that has the Casimir eigenvalue 1/4 and is spherical         *)
(* (A1_SEED).                                                                *)
(*                                                                           *)
(* The statements:                                                           *)
(*                                                                           *)
(* A1_SEED_CLASS_MEMBER   the function of A1_THETA_FORM (the theta           *)
(*     form with its smooth cuspidal realization at the production pins of   *)
(*     every Siegel union, its K-type and its weak Casimir equation), cut    *)
(*     off outside GL2 of the adeles, is a nonzero member of the class space *)
(*     of the principal level of its conductor on every slab domain, with    *)
(*     the bad set the nonzero primes of its exceptional set; its table has  *)
(*     the Casimir eigenvalue 1/4, and it is invariant under all row         *)
(*     isometries at the infinite places. Proof (A1D_CLASS_MEMBER_GEN, for   *)
(*     any number field without real places): square integrability on a slab *)
(*     domain from the Siegel unions (CENTRE_CUT_SIEGEL_SET_FINITE_COVER and *)
(*     IS_AUTOMORPHIC_FN_AT_OF_FUNDAMENTAL_DOMAIN_COVERS_MOD_CENTRE of the   *)
(*     tree); the Hecke coset clause at the principal level from the coset   *)
(*     system of GPS_COSET_SYSTEM, which serves the principal level and the  *)
(*     full integral group and hence the level one group between them        *)
(*     (HECKE_COSET_SYSTEM_INTERMEDIATE, counting); the character of the     *)
(*     archimedean algebra from ANN_SELBERG; the Casimir value of the table  *)
(*     from ANN_ARCH_CASIMIR_CUTOFF at a point where the member is not 0;    *)
(*     the invariance under U(2) from the K-type (determinant 1) and the     *)
(*     central character (the idele norm), a row isometry being a unit       *)
(*     scalar times one of determinant 1.                                    *)
(* CBD_SPHERICAL_OF_UNITARY_INVARIANT   a nonzero member of a class space    *)
(*     that is invariant under all row isometries at the infinite places has *)
(*     a spherical table: the table is not 0 at a pure tensor of bumps at    *)
(*     U(2) (see the comment before A1D_ROW_ISOMETRY_OF_ROWS).               *)
(* IDELE_NORM_HECKE_CHARACTER_FACTS   a Hecke character that is the idele    *)
(*     norm on the ideles has modulus 1, is positive, and is invariant under *)
(*     the Galois group of the field over any subfield.                      *)
(* A1_SEED_GALOIS_SUBGROUP   the Galois group of K6 over Kf lies in that of  *)
(*     K6 over the rationals.                                                *)
(* A1_SEED                the main statement, joined from the four above     *)
(*     and the statements of other files listed below.                       *)
(*                                                                           *)
(* The archimedean facts IS_ARCH_TEST_FACTOR_VSUM and                        *)
(* STF_ARCH_ALGEBRA_TEST_FACTOR are those of FLT/cbd_stf_testfn.ml.          *)
(*                                                                           *)
(* The file uses GPS_COSET_SYSTEM (FLT/cbd_gps_domain.ml); G1_TOWER          *)
(* (FLT/cbd_tower_join.ml); ANN_ARCH_CASIMIR_CUTOFF                          *)
(* (FLT/cbd_ann_cutoff.ml); ANN_SELBERG, ANN_SPHERICAL                       *)
(* (FLT/cbd_ann_selberg.ml); LS_ARCH_TENSOR (FLT/cbd_split_tensors.ml);      *)
(* GPS_LEVEL_PRINCIPAL (FLT/cbd_gps_levels.ml); ORB_DATA                     *)
(* (FLT/cbd_orb_characters.ml); G1_SEED_INVARIANT (FLT/cbd_seed_frob.ml);    *)
(* FIB_CONJUGATE_CHARACTER (FLT/cbd_fib_conjugate.ml); FIB_CONJUGATE_TABLE   *)
(* (FLT/cbd_fib_table.ml); A1_THETA_FORM (FLT/cbd_a1_theta_form.ml).         *)
(*                                                                           *)
(* The first section holds general lemmas. The names A1D_... are the         *)
(* auxiliary lemmas of this file. Numeral priorities are pinned for the text *)
(* and the interface is restored at the end; type_invention_error is on for  *)
(* the text.                                                                 *)
(* ========================================================================= *)

let cbd_seed_class_saved_tie = !type_invention_error;;
(* The definitions of cyclic base change for GL2.                            *)
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
(* Test functions, unit factorizations, levels and their local groups.       *)
(* The archimedean algebra consists of test factors, the frame of GL2 of     *)
(* the adeles, Haar measures.                                                *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
(* U(2), smooth functions on the whole space, and the class of the smooth    *)
(* functions of compact support on GL2(C) that are invariant under U(2) on   *)
(* both sides (with FLT/cbd_real_iwasawa.ml).                                *)
type_invention_error := false;;
needs "FLT/cbd_real_twisted.ml";;
(* Domains, coset systems, the calculus of local_at.                         *)
(* GPS_COSET_SYSTEM.                                                         *)
type_invention_error := false;;
needs "FLT/cbd_gps_domain.ml";;
(* The tower K6 / K / Q in the vocabulary of FLT/cbd_defs.ml: G1_TOWER. *)
type_invention_error := false;;
needs "FLT/cbd_tower_join.ml";;
(* G1_SEED_INVARIANT.                                                        *)
type_invention_error := false;;
needs "FLT/cbd_seed_frob.ml";;
(* GPS_LEVEL_PRINCIPAL.                                                      *)
type_invention_error := false;;
needs "FLT/cbd_gps_levels.ml";;
(* LS_ARCH_TENSOR.                                                           *)
type_invention_error := false;;
needs "FLT/cbd_split_tensors.ml";;
(* ANN_ARCH_CASIMIR_CUTOFF.                                                  *)
type_invention_error := false;;
needs "FLT/cbd_ann_cutoff.ml";;
(* ANN_SELBERG, ANN_SPHERICAL.                                               *)
type_invention_error := false;;
needs "FLT/cbd_ann_selberg.ml";;
(* FIB_CONJUGATE_CHARACTER.                                                  *)
type_invention_error := false;;
needs "FLT/cbd_fib_conjugate.ml";;
(* FIB_CONJUGATE_TABLE.                                                      *)
type_invention_error := false;;
needs "FLT/cbd_fib_table.ml";;
(* A1_THETA_FORM.                                                            *)
let cbd_seed_class_eta_hidden_cbd_a1_theta_form = is_hidden "eta";;
hide_constant "eta";;
type_invention_error := false;;
needs "FLT/cbd_a1_theta_form.ml";;
if not cbd_seed_class_eta_hidden_cbd_a1_theta_form then unhide_constant "eta";;
(* ORB_DATA.                                                                 *)
type_invention_error := false;;
needs "FLT/cbd_orb_characters.ml";;
type_invention_error := true;;

let cbd_seed_class_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Tools.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* The free variable of the goal with a given name.                          *)

let a1d_fv ((asl,w):goal) (name:string) =
  try find (fun v -> fst(dest_var v) = name)
           (freesl (w :: map (concl o snd) asl))
  with Failure _ -> failwith ("a1d_fv: no free variable "^name);;

(* Strip existential quantifiers, with the given names.                      *)

let rec A1D_CHOOSE (names:string list) (ttac:thm_tactic) (th:thm) : tactic =
  match names with
    [] -> ttac th
  | n::rest -> let v = fst(dest_exists(concl th)) in
               X_CHOOSE_THEN (mk_var(n,type_of v)) (A1D_CHOOSE rest ttac) th;;

let A1D_ASSUME (th:thm) : tactic = MAP_EVERY ASSUME_TAC (CONJUNCTS th);;

(* A statement !L e. HYP ==> body, with HYP the assumption labelled "hyp".   *)

let A1D_LT (th:thm) (ttac:thm_tactic) : tactic =
  USE_THEN "hyp" (fun h gl ->
    ttac (MP (SPECL [a1d_fv gl "L"; a1d_fv gl "e"] th) h) gl);;

let a1d_is_app (c:string) (th:thm) =
  try fst(dest_const(fst(strip_comb(concl th)))) = c
  with Failure _ -> false;;

(* Fold an abbreviation (an assumption t = v made by ABBREV_TAC) into the    *)
(* goal.                                                                     *)

let A1D_FOLD (name:string) : tactic =
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && is_var(rhs c) && fst(dest_var(rhs c)) = name
    then REWRITE_TAC[th] else failwith "A1D_FOLD");;

(* The fields of the tower written out (cbd_lt_fields of cbd_defs.ml).       *)

let a1d_f (t:term) = vsubst cbd_lt_fields t;;

(* ------------------------------------------------------------------------- *)
(* The types of an adele of a field on the type A, of a 2 x 2 matrix of      *)
(* adeles and of a 2 x 2 matrix of infinite adeles (abbreviations for this   *)
(* file only, removed at its end).                                           *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("a1d_adele",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;

new_type_abbrev("a1d_gl",
 `:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`);;

new_type_abbrev("a1d_inf",`:((A->complex)->complex)^2^2`);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* A system of representatives of the left cosets of u in the double coset u *)
(* x u that is also one for a larger group u0 is one for every group u1      *)
(* between them whose double coset has as many left cosets (the              *)
(* representatives stay distinct modulo u1 because they are distinct modulo  *)
(* u0, and they exhaust the left cosets of u1 by counting).                  *)

let HECKE_COSET_SYSTEM_INTERMEDIATE = prove
 (`!(G:A group) u u1 u0 x (s:K->bool) (reps:K->A) (t:L->bool)
    (reps':L->A).
        u1 subgroup_of G /\ u0 subgroup_of G /\
        u SUBSET u1 /\ u1 SUBSET u0 /\ x IN group_carrier G /\
        FINITE s /\ FINITE t /\ CARD s = CARD t /\
        hecke_coset_system G u x s reps /\
        hecke_coset_system G u0 x s reps /\
        hecke_coset_system G u1 x t reps'
        ==> hecke_coset_system G u1 x s reps`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_coset_system] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2;3;4;5;6;7]) THEN
    LABEL_TAC "a1" (el 8 ths) THEN LABEL_TAC "b1" (el 11 ths) THEN
    LABEL_TAC "b3" (el 13 ths) THEN LABEL_TAC "c1" (el 14 ths) THEN
    LABEL_TAC "c2" (el 15 ths) THEN LABEL_TAC "c3" (el 16 ths)) THEN
  SUBGOAL_THEN `!i:K. i IN s ==> (reps i:A) IN group_carrier G`
  (LABEL_TAC "car") THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `right_coset G u0 (x:A)`; `u0:A->bool`]
      GROUP_SETMUL) THEN
    ASM_SIMP_TAC[RIGHT_COSET; SUBGROUP_OF_IMP_SUBSET] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "b1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:K. i IN s
          ==> (reps i:A) IN group_setmul G (right_coset G u1 x) u1`
  (LABEL_TAC "d1") THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `right_coset G u (x:A)`; `u:A->bool`;
                   `right_coset G u1 (x:A)`; `u1:A->bool`]
      GROUP_SETMUL_MONO) THEN
    ASM_SIMP_TAC[RIGHT_COSET_MONO] THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "a1" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j:K. i IN s /\ j IN s /\
            left_coset G ((reps:K->A) i) u1 = left_coset G (reps j) u1
            ==> i = j`
  (LABEL_TAC "d3") THENL
   [MAP_EVERY X_GEN_TAC [`i:K`; `j:K`] THEN STRIP_TAC THEN
    USE_THEN "b3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `left_coset G ((reps:K->A) i) u1 = left_coset G (reps j) u1` THEN
    ASM_SIMP_TAC[LEFT_COSET_EQ] THEN
    UNDISCH_TAC `(u1:A->bool) SUBSET u0` THEN REWRITE_TAC[SUBSET] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\i:K. left_coset G ((reps:K->A) i) u1) s =
    IMAGE (\j:L. left_coset G ((reps':L->A) j) u1) t`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `i:K` THEN
      DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      USE_THEN "c2" (MP_TAC o SPEC `(reps:K->A) i`) THEN ANTS_TAC THENL
       [USE_THEN "d1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; MESON_TAC[]];
      MP_TAC(ISPECL [`\i:K. left_coset G ((reps:K->A) i) u1`; `s:K->bool`]
        CARD_IMAGE_INJ) THEN
      MP_TAC(ISPECL [`\j:L. left_coset G ((reps':L->A) j) u1`; `t:L->bool`]
        CARD_IMAGE_INJ) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "d1" ACCEPT_TAC;
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    USE_THEN "c2" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:L` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `left_coset G ((reps':L->A) j) u1 IN
      IMAGE (\i:K. left_coset G ((reps:K->A) i) u1) s`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `j:L` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `i:K` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `i:K` THEN ASM_REWRITE_TAC[]];
    USE_THEN "d3" ACCEPT_TAC]);;

(* The embeddings of two different infinite places are different and not     *)
(* conjugate; an infinite adele, and a matrix of infinite adeles, is given   *)
(* by its values at the embeddings of the infinite places (the values at the *)
(* conjugate embeddings are the conjugates).                                 *)

let INFINITE_PLACE_EMBEDDING_NE = prove
 (`!(k:A ring) v w.
        v IN infinite_places k /\ w IN infinite_places k /\ ~(v = w)
        ==> ~(infinite_place_embedding k v = infinite_place_embedding k w) /\
            ~(infinite_place_embedding k v =
              RESTRICTION (ring_carrier k)
                (cnj o infinite_place_embedding k w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `infinite_place_embedding (k:A ring) w`;
    `infinite_place_embedding (k:A ring) v`]
   COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let INFINITE_ADELE_EQ_PLACES = prove
 (`!(k:A ring) z1 z2.
        z1 IN ring_carrier(infinite_adele_ring k) /\
        z2 IN ring_carrier(infinite_adele_ring k) /\
        (!w. w IN infinite_places k
             ==> z1 (infinite_place_embedding k w) =
                 z2 (infinite_place_embedding k w))
        ==> z1 = z2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INFINITE_ADELE_EQ THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\x:A. norm((s:A->complex) x)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[infinite_places; IN_IMAGE] THEN
    EXISTS_TAC `s:A->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->complex`]
    INFINITE_PLACE_EMBEDDING_CASES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[INFINITE_ADELE_CNJ; CNJ_INJ]);;

let INFINITE_ADELE_MATRIX_EQ_PLACES = prove
 (`!(k:A ring) (m1:((A->complex)->complex)^N^M) m2.
        ring_matrix (infinite_adele_ring k) m1 /\
        ring_matrix (infinite_adele_ring k) m2 /\
        (!w. w IN infinite_places k
             ==> ring_matrix_map (\z. z (infinite_place_embedding k w)) m1 =
                 ring_matrix_map (\z. z (infinite_place_embedding k w)) m2)
        ==> m1 = m2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix] THEN STRIP_TAC THEN
  REWRITE_TAC[CART_EQ] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC INFINITE_ADELE_EQ_PLACES THEN
  EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:A->real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\m:complex^N^M. m$i$j`) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT]);;

(* A compact set covered by an open set and a sequence of open sets is       *)
(* covered by the open set and finitely many sets of the sequence.           *)

let COMPACT_IN_OPEN_SEQUENCE_COVER = prove
 (`!(top:A topology) c w (u:num->A->bool).
        compact_in top c /\ open_in top w /\ (!n. open_in top (u n)) /\
        c SUBSET w UNION UNIONS (IMAGE u (:num))
        ==> ?N. c SUBSET w UNION UNIONS (IMAGE u {n | n <= N})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[compact_in] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cpt")) STRIP_ASSUME_TAC) THEN
  USE_THEN "cpt" (MP_TAC o SPEC
   `(w:A->bool) INSERT IMAGE (u:num->A->bool) (:num)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[UNIONS_INSERT] THEN
    REWRITE_TAC[IN_INSERT; IN_IMAGE; IN_UNIV] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `vs:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`u:num->A->bool`; `(:num)`; `(vs:(A->bool)->bool) DELETE w`]
   FINITE_SUBSET_IMAGE_IMP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_DELETE] THEN
    UNDISCH_TAC
     `(vs:(A->bool)->bool) SUBSET w INSERT IMAGE (u:num->A->bool) (:num)` THEN
    SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ns:num->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\n:num. n`; `ns:num->bool`] UPPER_BOUND_FINITE_SET) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `N:num` THEN DISCH_THEN(LABEL_TAC "bd") THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  UNDISCH_TAC `(c:A->bool) SUBSET UNIONS vs` THEN
  REWRITE_TAC[SUBSET; IN_UNIONS] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `v:A->bool = w` THENL
   [UNDISCH_TAC `(x:A) IN v` THEN ASM_REWRITE_TAC[IN_UNION] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(vs:(A->bool)->bool) DELETE w SUBSET IMAGE (u:num->A->bool) ns` THEN
  REWRITE_TAC[SUBSET; IN_DELETE; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `v:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_UNION; IN_UNIONS] THEN DISJ2_TAC THEN
  EXISTS_TAC `(u:num->A->bool) n` THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `n:num` THEN
    REWRITE_TAC[] THEN USE_THEN "bd" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `(x:A) IN v` THEN ASM_REWRITE_TAC[]]);;

(* The Haar integral of a continuous function with compact support whose     *)
(* real part is nowhere negative and positive at some point is not 0 (the    *)
(* set where the real part is positive is open and not empty, so not a null  *)
(* set).                                                                     *)

let HAAR_MEASURE_INTEGRAL_RE_POS_NONZERO = prove
 (`!G (top:A topology) (m:A measure_space) (h:A->complex) c x0.
        haar_measure G top m /\
        continuous_map (top,euclidean) h /\
        compact_in top c /\
        (!x. x IN topspace top /\ ~(x IN c) ==> h x = Cx(&0)) /\
        (!x. x IN topspace top ==> &0 <= Re(h x)) /\
        x0 IN topspace top /\ &0 < Re(h x0)
        ==> ~(measure_integral m h = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier (m:A measure_space) = topspace top`
  ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure G (top:A topology) m` THEN
    SIMP_TAC[haar_measure; radon_measure];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `m:A measure_space`; `h:A->complex`;
    `c:A->bool`] HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `h:A->complex`; `1`]
    MEASURE_INTEGRAL_COMPONENT) THEN
  ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[GSYM RE_DEF; RE_CX] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. Re((h:A->complex) x)`]
    MEASURE_REAL_INTEGRAL_POS_EQ_0) THEN
  ASM_REWRITE_TAC[measure_ae] THEN
  DISCH_THEN(X_CHOOSE_THEN `nn:A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ae"))) THEN
  MP_TAC(ISPECL
   [`h:A->complex`; `top:A topology`; `euclidean:(complex)topology`;
    `{z:complex | Re z > &0}`] OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_REWRITE_TAC[GSYM OPEN_IN; OPEN_HALFSPACE_RE_GT] THEN
  REWRITE_TAC[IN_ELIM_THM; real_gt] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~({x:A | x IN topspace top /\ &0 < Re((h:A->complex) x)} = {})`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `x0:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_null (m:A measure_space)
      {x:A | x IN topspace top /\ &0 < Re((h:A->complex) x)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_NULL_SUBSET THEN EXISTS_TAC `nn:A->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(x:A) IN nn` THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "ae" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `&0 < Re((h:A->complex) x)` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `m:A measure_space`;
    `{x:A | x IN topspace top /\ &0 < Re((h:A->complex) x)}`]
   HAAR_MEASURE_OPEN_POS) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The two small statements.                                                 *)
(* ========================================================================= *)

(* The Galois group of K6 over K lies in that of K6 over the prime field Q0  *)
(* (so that G1_SEED_INVARIANT applies): the prime field lies in K.           *)

let A1_SEED_GALOIS_SUBGROUP = prove
 (cbd_lt_statement
   `!s. s IN group_carrier(galois_group (Kf:A ring,K6f:A ring) I)
        ==> s IN group_carrier(galois_group (Q0f:A ring,K6f) I)`,
  REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`L:A ring`; `{}:A->bool`;
    `fixed_field (L:A ring) (lt_det_ker L (e:(A->A)->int^2^2))`]
   SUBFIELD_GENERATED_MONO) THEN
  REWRITE_TAC[EMPTY_SUBSET] THEN REWRITE_TAC[SUBSET] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* A Hecke character that is the idele norm on the ideles has modulus 1, is  *)
(* positive on the ideles with finite part 1, and is invariant under the     *)
(* transport by the elements of a Galois group (the idele norm is invariant  *)
(* under every automorphism: IDELE_NORM_GALOIS_INVARIANT of                  *)
(* FLT/ideleclass_descent.ml; the transport is a ring automorphism of the    *)
(* adeles: ADELE_GALOIS_ACTION of FLT/adele_galois.ml).                      *)

let IDELE_NORM_HECKE_CHARACTER_FACTS = prove
 (`!(k0:C ring) (k:A ring) (h:C->A) xc.
     number_field k /\ hecke_character k xc /\
     (!z. ring_unit (adele_ring k) z ==> xc z = Cx(idele_norm k z))
     ==> has_modulus k xc (&1) /\ cbd_xi_positive k xc /\
         (!s z. number_field k0 /\ ring_homomorphism (k0,k) h /\
                s IN group_carrier(galois_group (k0,k) h) /\
                ring_unit (adele_ring k) z
                ==> xc(adele_transport (k,k) s z) = xc z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[has_modulus] THEN GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_NORM_CX; RPOW_POW; REAL_POW_1] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> abs x = x`) THEN
    MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[cbd_xi_positive] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_CX; RE_CX] THEN
    MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k0:C ring`; `k:A ring`; `h:C->A`]
      ADELE_GALOIS_ACTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->A` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
      GEN_REWRITE_RULE I [ring_automorphism]) THEN
    FIRST_ASSUM(fun uth -> FIRST_ASSUM(fun hth ->
      ASSUME_TAC(MATCH_MP RING_UNIT_HOMOMORPHIC_IMAGE (CONJ hth uth)))) THEN
    ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC IDELE_NORM_GALOIS_INVARIANT THEN
    ASM_REWRITE_TAC[GSYM ring_automorphism] THEN
    ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]]);;

(* ========================================================================= *)
(* A1_SEED_CLASS_MEMBER: the theta lift, cut off outside GL2 of the          *)
(* adeles, in the class space of the seed.                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Preparations: L^p membership depends on the values on the carrier (the    *)
(* lemma MEASURE_LP_EQ_ON of FLT/cbd_gps_domain.ml, repeated here            *)
(* because that file is not under this one); the production pins that        *)
(* production_pins_of chooses are production pins (copies of                 *)
(* LTST_FINITE_ADELIC_GL_SUBGROUP and LTST_PRODUCTION_PINS_OF of             *)
(* FLT/ltstar.ml, which is not under this file; the Haar measure of GL2 of   *)
(* the adeles from EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD); the full     *)
(* integral group of the finite part is a level for every bad set.           *)
(* ------------------------------------------------------------------------- *)

let A1D_MEASURE_LP_EQ_ON = prove
 (`!(m:A measure_space) p (f:A->real^N) f'.
        f IN measure_lp m p /\
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> f' IN measure_lp m p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_lp; IN_ELIM_THM] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
    EXISTS_TAC `f:A->real^N` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`m:A measure_space`; `\x:A. norm((f:A->real^N) x) rpow p`;
      `\x:A. norm((f':A->real^N) x) rpow p`]
     MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
      FIRST_ASSUM ACCEPT_TAC]]);;

let A1D_FINITE_ADELIC_GL_SUBGROUP = prove
 (`!k:A ring.
        finite_adelic_gl_subgroup k =
        {x:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 |
             x IN group_carrier(general_linear_group(adele_ring k)) /\
             ((lambda i j. FST(x$i$j)):((A->complex)->complex)^2^2) =
             ring_mat2 (ring_1(infinite_adele_ring k))
                       (ring_0(infinite_adele_ring k))
                       (ring_0(infinite_adele_ring k))
                       (ring_1(infinite_adele_ring k))}`,
  GEN_TAC THEN
  REWRITE_TAC[finite_adelic_gl_subgroup; EXTENSION; IN_ELIM_THM] THEN
  GEN_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_mat2; DIMINDEX_2] THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> e <=> a /\ b ==> c /\ d ==> e`;
              RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[FORALL_2; ARITH_EQ]);;

let A1D_PRODUCTION_PINS = prove
 (`!(k:A ring) d.
        number_field k
        ==> production_pins k d
             (production_pins_of k d
                (\J. adelic_level_one k J INTER finite_adelic_gl_subgroup k)
                (hecke_generator k)
                (adelic_box k
                   (@w. free_basis (integer_ring,ring_of_integers k)
                          (ring_of_int k)
                          (extension_degree (subfield_generated k {},k) I)
                          w)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[production_pins_of; production_pins;
              A1D_FINITE_ADELIC_GL_SUBGROUP] THEN
  CONJ_TAC THENL
   [CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `@h. haar_measure (ring_additive_group(adele_ring (k:A ring)))
          (adele_topology k) h` THEN
  EXISTS_TAC
   `@w. free_basis (integer_ring,ring_of_integers (k:A ring))
          (ring_of_int k)
          (extension_degree (subfield_generated k {},k) I) w` THEN
  REWRITE_TAC[] THEN CONJ_TAC THEN CONV_TAC SELECT_CONV THEN
  ASM_SIMP_TAC[ADELE_RING_HAAR_EXISTS; RING_OF_INTEGERS_FREE]);;

let A1D_LEVEL_ZERO_LEVEL = prove
 (`!(k:A ring) s.
     number_field k /\ FINITE s /\
     (!p. p IN s ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}))
     ==> cbd_level k s
           (adelic_level_zero k (ring_carrier(ring_of_integers k)) INTER
            finite_adelic_gl_subgroup k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_level] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    REWRITE_TAC[ADELIC_LEVEL_ZERO_SUBGROUP; FINITE_ADELIC_GL_SUBGROUP];
    REWRITE_TAC[is_integral_level; IN_INTER;
                IN_FINITE_ADELIC_GL_SUBGROUP_FST; adelic_level_zero;
                IN_ELIM_THM; GSYM ring_matrix_map] THEN
    SIMP_TAC[];
    REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    EXISTS_TAC
     `adelic_level_zero (k:A ring) (ring_carrier(ring_of_integers k))` THEN
    ASM_SIMP_TAC[OPEN_IN_ADELIC_LEVEL_ZERO_CARRIER];
    SIMP_TAC[IN_INTER];
    EXISTS_TAC `\p:A->bool. (:((num->A->bool)#(num->A->bool)->bool)^2^2)` THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The L2 clause. A function that is automorphic on every Siegel union (for  *)
(* the chosen Haar measure) is automorphic on every slab fundamental domain  *)
(* (CENTRE_CUT_SIEGEL_SET_FINITE_COVER of FLT/siegelsets.ml: one Siegel      *)
(* union covers modulo the centre; IS_AUTOMORPHIC_FN_AT_OF_FUNDAMENTAL_      *)
(* DOMAIN_COVERS_MOD_CENTRE of FLT/spectralcuspfd.ml), and so is the         *)
(* function cut off outside GL2 of the adeles (a slab fundamental domain is  *)
(* a measurable subset of GL2).                                              *)
(* ------------------------------------------------------------------------- *)

let A1D_SLAB_AUTOMORPHIC = prove
 (`!(k:A ring) alpha beta s0 xc (f:a1d_gl->complex).
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     group_homomorphism (unit_group (adele_ring k),unit_group complex_ring)
                        xc /\
     (!reps c u d1 d2.
         FINITE reps /\
         reps SUBSET group_carrier(general_linear_group(adele_ring k)) /\
         &0 < c /\ &0 < d1
         ==> automorphic_function k
               (@m. haar_measure (general_linear_group(adele_ring k))
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k)) m)
               (siegel_union k reps c u d1 d2)
               {x | ring_unit (adele_ring k) x} xc f)
     ==> automorphic_function k
           (@m. haar_measure (general_linear_group(adele_ring k))
                  (general_linear_topology (adele_ring k)
                                           (adele_topology k)) m)
           s0 {x | ring_unit (adele_ring k) x} xc f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_slab_fundamental_domain] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "su")))) THEN
  MP_TAC(ISPEC `k:A ring` CENTRE_CUT_SIEGEL_SET_FINITE_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(A1D_CHOOSE ["t"; "c"; "u"] (fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs] THEN
    MP_TAC(SPECL [`&1`; `&2`] (el 3 cs)))) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_TAC] THEN
  W(fun gl -> let v = a1d_fv gl in
    MP_TAC(ISPECL [v "k"; v "c"; v "u"; `&1`; `&2`; v "t"; v "alpha";
                   v "beta"; v "s0"; v "xc"; v "f"]
      IS_AUTOMORPHIC_FN_AT_OF_FUNDAMENTAL_DOMAIN_COVERS_MOD_CENTRE)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[siegel_union; SIMPLE_IMAGE] THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "su" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC]);;

let A1D_CUTOFF_AUTOMORPHIC = prove
 (`!(k:A ring) alpha beta s0 xc (f:a1d_gl->complex).
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     automorphic_function k
       (@m. haar_measure (general_linear_group(adele_ring k))
              (general_linear_topology (adele_ring k) (adele_topology k)) m)
       s0 {x | ring_unit (adele_ring k) x} xc f
     ==> automorphic_function k
           (@m. haar_measure (general_linear_group(adele_ring k))
                  (general_linear_topology (adele_ring k)
                                           (adele_topology k)) m)
           s0 {x | ring_unit (adele_ring k) x} xc
           (\x. if x IN group_carrier(general_linear_group(adele_ring k))
                then f x else Cx(&0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_slab_fundamental_domain; automorphic_function;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_HAAR_ADELE_GL2) THEN
  ABBREV_TAC
   `m0:a1d_gl measure_space =
    @m. haar_measure (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring k) (adele_topology k)) m` THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_map (adele_map (k:A ring)) (c:A^2^2) IN
      group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
      EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_ADELE_MAP;
                   RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP;
                 IN_GENERAL_LINEAR_GROUP_SCALAR];
    MATCH_MP_TAC A1D_MEASURE_LP_EQ_ON THEN
    EXISTS_TAC `f:a1d_gl->complex` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `det_norm_slab (k:A ring) alpha beta IN measure_sets m0`
    ASSUME_TAC THENL
     [MATCH_MP_TAC DET_NORM_SLAB_HAAR_MEASURABLE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s0:a1d_gl->bool) IN measure_sets m0` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [fundamental_domain]) THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE] THEN
    X_GEN_TAC `x:a1d_gl` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `(s0:a1d_gl->bool) SUBSET det_norm_slab (k:A ring) alpha beta` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `x:a1d_gl`) THEN
    ASM_REWRITE_TAC[det_norm_slab; IN_ELIM_THM] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The constant term. The measure of the pins lives on the adelic box,       *)
(* inside the adeles, so the unipotent translates stay in GL2 and the        *)
(* constant terms of the function and of its cut-off agree.                  *)
(* ------------------------------------------------------------------------- *)

let A1D_BOX_MEASURE_CARRIER = prove
 (`!k:A ring.
     number_field k
     ==> measure_carrier
          (measure_scale
            (inv(measure_value
                  (@h. haar_measure (ring_additive_group(adele_ring k))
                         (adele_topology k) h)
                  (adelic_box k
                    (@w. free_basis (integer_ring,ring_of_integers k)
                           (ring_of_int k)
                           (extension_degree (subfield_generated k {},k) I)
                           w))))
            (restrict_measure
              (@h. haar_measure (ring_additive_group(adele_ring k))
                     (adele_topology k) h)
              (adelic_box k
                (@w. free_basis (integer_ring,ring_of_integers k)
                       (ring_of_int k)
                       (extension_degree (subfield_generated k {},k) I)
                       w))))
         SUBSET ring_carrier(adele_ring k)`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `ha0:a1d_adele measure_space =
    @h. haar_measure (ring_additive_group(adele_ring (k:A ring)))
          (adele_topology k) h` THEN
  ABBREV_TAC
   `w0:num->A =
    @w. free_basis (integer_ring,ring_of_integers (k:A ring))
          (ring_of_int k)
          (extension_degree (subfield_generated k {},k) I) w` THEN
  SUBGOAL_THEN
   `haar_measure (ring_additive_group(adele_ring (k:A ring)))
      (adele_topology k) (ha0:a1d_adele measure_space)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ha0" THEN CONV_TAC SELECT_CONV THEN
    ASM_SIMP_TAC[ADELE_RING_HAAR_EXISTS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `free_basis (integer_ring,ring_of_integers (k:A ring)) (ring_of_int k)
      (extension_degree (subfield_generated k {},k) I) (w0:num->A)`
  ASSUME_TAC THENL
   [EXPAND_TAC "w0" THEN CONV_TAC SELECT_CONV THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_FREE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w0:num->A`; `ha0:a1d_adele measure_space`;
    `measure_scale
      (inv(measure_value (ha0:a1d_adele measure_space)
                         (adelic_box (k:A ring) w0)))
      (restrict_measure ha0 (adelic_box k w0))`]
   ADELIC_BOX_HAAR_MEASURE_FINITE) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let A1D_CUTOFF_CONSTANT_TERM = prove
 (`!(k:A ring) nu (f:a1d_gl->complex) y.
     measure_carrier nu SUBSET ring_carrier(adele_ring k) /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> constant_term (general_linear_group(adele_ring k)) nu
           (\x. ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                          (ring_1(adele_ring k)))
           (\x. if x IN group_carrier(general_linear_group(adele_ring k))
                then f x else Cx(&0)) y =
         constant_term (general_linear_group(adele_ring k)) nu
           (\x. ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                          (ring_1(adele_ring k)))
           f y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[constant_term] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
  X_GEN_TAC `q:a1d_adele` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(q:a1d_adele) IN ring_carrier(adele_ring (k:A ring))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL; IN_GENERAL_LINEAR_GROUP_MAT2_UPPER;
               RING_UNIT_1]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke coset clause. The realization has it for the level one group    *)
(* u1 = K1(N) of the finite part, the class space wants it for the principal *)
(* level u = K(N). The system of GPS_COSET_SYSTEM serves every               *)
(* level outside its bad set: u and the full integral group u0 (a level by   *)
(* A1D_LEVEL_ZERO_LEVEL), so by HECKE_COSET_SYSTEM_INTERMEDIATE also u1      *)
(* between them, and on u1 the coset sum does not depend on the system       *)
(* (HECKE_COSET_SYSTEM_SUM_EQ of FLT/localgl2.ml).                           *)
(* ------------------------------------------------------------------------- *)

(* The representatives lie in the group (the lemma                           *)
(* HECKE_COSET_SYSTEM_IN_CARRIER of FLT/cbd_stf_action.ml, repeated          *)
(* here because that file is not under this one).                            *)

let A1D_COSET_SYSTEM_IN_CARRIER = prove
 (`!(G:A group) (u:A->bool) (x:A) (s:K->bool) (reps:K->A) i.
        u subgroup_of G /\ x IN group_carrier G /\
        hecke_coset_system G u x s reps /\ i IN s
        ==> reps i IN group_carrier G`,
  REWRITE_TAC[hecke_coset_system] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `right_coset G u (x:A)`; `u:A->bool`]
    GROUP_SETMUL) THEN
  ASM_SIMP_TAC[RIGHT_COSET; SUBGROUP_OF_IMP_SUBSET] THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let A1D_LEVEL_ONE_SUBSET_LEVEL_ZERO = prove
 (`!(k:A ring) N.
     adelic_level_one k N SUBSET
     adelic_level_zero k (ring_carrier(ring_of_integers k))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SUBSET; adelic_level_one; adelic_level_zero; IN_ELIM_THM;
              finite_level_one; finite_level_zero; finite_level_one_matrix;
              finite_level_zero_matrix] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC INTEGRAL_FINITE_ADELE_IN_IDEAL_BALL_CARRIER THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC);;

let A1D_COSET_CLAUSE = prove
 (`!(k:A ring) N s P (f:a1d_gl->complex) (reps':num->a1d_gl) (ev:complex).
     number_field k /\
     ring_ideal (ring_of_integers k) N /\ ~(N = {ring_0 k}) /\
     FINITE s /\
     (!p. p IN s
          ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
     (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
          N SUBSET p
          ==> p IN s) /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
     ~(P IN s) /\
     (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
            y IN adelic_level_one k N INTER finite_adelic_gl_subgroup k
            ==> f(ring_matrix_mul (adele_ring k) x y) = f x) /\
     hecke_coset_system (general_linear_group(adele_ring k))
       (adelic_level_one k N INTER finite_adelic_gl_subgroup k)
       (hecke_generator k P) (0..ideal_norm (ring_of_integers k) P) reps' /\
     (!x. x IN group_carrier(general_linear_group(adele_ring k))
          ==> vsum (0..ideal_norm (ring_of_integers k) P)
                (\i. f(ring_matrix_mul (adele_ring k) x (reps' i))) =
              ev * f x)
     ==> ?reps.
           hecke_coset_system (general_linear_group(adele_ring k))
             (adelic_principal_level k N INTER finite_adelic_gl_subgroup k)
             (hecke_generator k P) (0..ideal_norm (ring_of_integers k) P)
             reps /\
           (!i. i IN 0..ideal_norm (ring_of_integers k) P
                ==> reps i IN
                    group_carrier(general_linear_group(adele_ring k))) /\
           (!x. x IN group_carrier(general_linear_group(adele_ring k))
                ==> vsum (0..ideal_norm (ring_of_integers k) P)
                      (\i. f(ring_matrix_mul (adele_ring k) x (reps i))) =
                    ev * f x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i cs) [0;1;2;3;4;5;6;7;8]) THEN
    LABEL_TAC "inv" (el 9 cs) THEN LABEL_TAC "sys1" (el 10 cs) THEN
    LABEL_TAC "sum1" (el 11 cs)) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] GPS_COSET_SYSTEM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `reps:num->a1d_gl`
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "gps"))) THEN
  EXISTS_TAC `reps:num->a1d_gl` THEN
  SUBGOAL_THEN
   `cbd_level (k:A ring) s
      (adelic_principal_level k N INTER finite_adelic_gl_subgroup k) /\
    cbd_level k s
      (adelic_level_zero k (ring_carrier(ring_of_integers k)) INTER
       finite_adelic_gl_subgroup k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GPS_LEVEL_PRINCIPAL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC A1D_LEVEL_ZERO_LEVEL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_coset_system (general_linear_group(adele_ring (k:A ring)))
      (adelic_principal_level k N INTER finite_adelic_gl_subgroup k)
      (hecke_generator k P) (0..ideal_norm (ring_of_integers k) P)
      (reps:num->a1d_gl) /\
    hecke_coset_system (general_linear_group(adele_ring k))
      (adelic_level_zero k (ring_carrier(ring_of_integers k)) INTER
       finite_adelic_gl_subgroup k)
      (hecke_generator k P) (0..ideal_norm (ring_of_integers k) P) reps`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "gps" MATCH_MP_TAC THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(adelic_level_one (k:A ring) N INTER finite_adelic_gl_subgroup k)
    subgroup_of general_linear_group(adele_ring k) /\
    (adelic_level_zero k (ring_carrier(ring_of_integers k)) INTER
     finite_adelic_gl_subgroup k)
    subgroup_of general_linear_group(adele_ring k) /\
    (adelic_principal_level k N INTER finite_adelic_gl_subgroup k) SUBSET
    (adelic_level_one k N INTER finite_adelic_gl_subgroup k) /\
    (adelic_level_one k N INTER finite_adelic_gl_subgroup k) SUBSET
    (adelic_level_zero k (ring_carrier(ring_of_integers k)) INTER
     finite_adelic_gl_subgroup k) /\
    hecke_generator k P IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SIMP_TAC[SUBGROUP_OF_INTER; ADELIC_LEVEL_ONE_SUBGROUP;
               FINITE_ADELIC_GL_SUBGROUP];
      SIMP_TAC[SUBGROUP_OF_INTER; ADELIC_LEVEL_ZERO_SUBGROUP;
               FINITE_ADELIC_GL_SUBGROUP];
      REWRITE_TAC[SUBSET; IN_INTER; adelic_principal_level; IN_ELIM_THM] THEN
      SIMP_TAC[];
      MATCH_MP_TAC(SET_RULE
       `(s:B->bool) SUBSET t ==> s INTER u SUBSET t INTER u`) THEN
      REWRITE_TAC[A1D_LEVEL_ONE_SUBSET_LEVEL_ZERO];
      ASM_SIMP_TAC[HECKE_GENERATOR]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_coset_system (general_linear_group(adele_ring (k:A ring)))
      (adelic_level_one k N INTER finite_adelic_gl_subgroup k)
      (hecke_generator k P) (0..ideal_norm (ring_of_integers k) P)
      (reps:num->a1d_gl)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_group(adele_ring (k:A ring)):a1d_gl group`;
      `adelic_principal_level (k:A ring) N INTER
       finite_adelic_gl_subgroup k`;
      `adelic_level_one (k:A ring) N INTER finite_adelic_gl_subgroup k`;
      `adelic_level_zero (k:A ring) (ring_carrier(ring_of_integers k)) INTER
       finite_adelic_gl_subgroup k`;
      `hecke_generator (k:A ring) P`;
      `0..ideal_norm (ring_of_integers (k:A ring)) P`;
      `reps:num->a1d_gl`;
      `0..ideal_norm (ring_of_integers (k:A ring)) P`;
      `reps':num->a1d_gl`]
     HECKE_COSET_SYSTEM_INTERMEDIATE) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[FINITE_NUMSEG];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC A1D_COSET_SYSTEM_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC
     [`adelic_level_one (k:A ring) N INTER finite_adelic_gl_subgroup k`;
      `hecke_generator (k:A ring) P`;
      `0..ideal_norm (ring_of_integers (k:A ring)) P`] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:a1d_gl` THEN DISCH_TAC THEN
    USE_THEN "sum1" (MP_TAC o SPEC `x:a1d_gl`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring (k:A ring)):a1d_gl group`;
      `adelic_level_one (k:A ring) N INTER finite_adelic_gl_subgroup k`;
      `hecke_generator (k:A ring) P`;
      `0..ideal_norm (ring_of_integers (k:A ring)) P`;
      `reps':num->a1d_gl`;
      `0..ideal_norm (ring_of_integers (k:A ring)) P`;
      `reps:num->a1d_gl`; `f:a1d_gl->complex`; `x:a1d_gl`]
     HECKE_COSET_SYSTEM_SUM_EQ) THEN
    REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The isotypic clause of the class space: a function with a smooth cuspidal *)
(* realization of the raw central normalization of (N,a,b) at the production *)
(* pins of every Siegel union, continuous on GL2 of the adeles, gives, cut   *)
(* off outside GL2, an isotypic cusp form at the pins of the class space on  *)
(* every slab domain, at the principal level of N, with the bad set the      *)
(* nonzero primes of the exceptional set t (they contain the primes that     *)
(* divide N).                                                                *)
(* ------------------------------------------------------------------------- *)

let A1D_ISOTYPIC = prove
 (`!(k:A ring) N t (f:a1d_gl->complex) xc a b N' alpha beta s0.
     number_field k /\
     ring_ideal (ring_of_integers k) N /\ ~(N = {ring_0 k}) /\ FINITE t /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          ~(P IN t)
          ==> ~(N SUBSET P)) /\
     hecke_character k xc /\
     (!reps c u d1 d2 pm pd pz pu pgen pn.
         FINITE reps /\
         reps SUBSET group_carrier(general_linear_group(adele_ring k)) /\
         &0 < c /\ &0 < d1 /\
         production_pins k (siegel_union k reps c u d1 d2)
           (pm,pd,pz,pu,pgen,pn)
         ==> smooth_cusp_realization_at k (pm,pd,pz,pu,pgen,pn)
               (N,a,
                (\P. inv(Cx(&(ideal_norm (ring_of_integers k) P))) * b P))
               (f,xc,t)) /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
       f /\
     is_slab_fundamental_domain k alpha beta s0
     ==> isotypic_cusp_form_at k
           (production_pins_of k s0
              (\J:A->bool. adelic_principal_level k N INTER
                           finite_adelic_gl_subgroup k)
              (hecke_generator k)
              (adelic_box k
                 (@w. free_basis (integer_ring,ring_of_integers k)
                        (ring_of_int k)
                        (extension_degree (subfield_generated k {},k) I)
                        w)))
           xc N'
           {P | P IN t /\ prime_ideal (ring_of_integers k) P /\
                ~(P = {ring_0 k})}
           (N',a,b)
           (\x. if x IN group_carrier(general_linear_group(adele_ring k))
                then f x else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i cs) [0;1;2;3;5;7;8]) THEN
    LABEL_TAC "tN" (el 4 cs) THEN LABEL_TAC "real" (el 6 cs)) THEN
  SUBGOAL_THEN
   `!d. production_pins (k:A ring) d
          (production_pins_of k d
             (\J. adelic_level_one k J INTER finite_adelic_gl_subgroup k)
             (hecke_generator k)
             (adelic_box k
                (@w. free_basis (integer_ring,ring_of_integers k)
                       (ring_of_int k)
                       (extension_degree (subfield_generated k {},k) I)
                       w)))`
  MP_TAC THENL [ASM_SIMP_TAC[A1D_PRODUCTION_PINS]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` A1D_BOX_MEASURE_CARRIER) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[production_pins_of; isotypic_cusp_form_at] THEN
  ABBREV_TAC
   `m0:a1d_gl measure_space =
    @m. haar_measure (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring k) (adele_topology k)) m` THEN
  ABBREV_TAC
   `ha0:a1d_adele measure_space =
    @h. haar_measure (ring_additive_group(adele_ring (k:A ring)))
          (adele_topology k) h` THEN
  ABBREV_TAC
   `w0:num->A =
    @w. free_basis (integer_ring,ring_of_integers (k:A ring))
          (ring_of_int k)
          (extension_degree (subfield_generated k {},k) I) w` THEN
  ABBREV_TAC
   `n0:a1d_adele measure_space =
    measure_scale
      (inv(measure_value (ha0:a1d_adele measure_space)
                         (adelic_box (k:A ring) w0)))
      (restrict_measure ha0 (adelic_box k w0))` THEN
  DISCH_THEN(LABEL_TAC "car") THEN DISCH_THEN(LABEL_TAC "pins") THEN
  SUBGOAL_THEN
   `!reps c u d1 d2.
       FINITE reps /\
       reps SUBSET
       group_carrier(general_linear_group(adele_ring (k:A ring))) /\
       &0 < c /\ &0 < d1
       ==> smooth_cusp_realization_at k
             (m0:a1d_gl measure_space,siegel_union k reps c u d1 d2,
              {x | ring_unit (adele_ring k) x},
              (\J. adelic_level_one k J INTER finite_adelic_gl_subgroup k),
              hecke_generator k,(n0:a1d_adele measure_space))
             (N,a,
              (\P. inv(Cx(&(ideal_norm (ring_of_integers k) P))) * b P))
             ((f:a1d_gl->complex),xc,t)`
  (LABEL_TAC "rsu") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "real" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`reps:a1d_gl->bool`; `c:real`; `u:real`; `d1:real`; `d2:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "rsu" (MP_TAC o SPECL
   [`{}:a1d_gl->bool`; `&1`; `&1`; `&1`; `&1`]) THEN
  REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; REAL_LT_01] THEN
  REWRITE_TAC[smooth_cusp_realization_at; adelic_cusp_form] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "nz" (el 0 cs) THEN LABEL_TAC "mul" (el 1 cs) THEN
    LABEL_TAC "nzx" (el 2 cs) THEN LABEL_TAC "ct" (el 4 cs) THEN
    LABEL_TAC "lc" (el 5 cs) THEN LABEL_TAC "lev" (el 6 cs) THEN
    LABEL_TAC "cos" (el 8 cs) THEN LABEL_TAC "sca" (el 9 cs)) THEN
  (* 1, 2: the character on the ideles *)
  CONJ_TAC THENL [USE_THEN "mul" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "nzx" ACCEPT_TAC; ALL_TAC] THEN
  (* 3: the bad set is finite *)
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `t:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  (* 4: zero off GL2 *)
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  (* 5: the cusp form clause *)
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "m0" THEN MATCH_MP_TAC A1D_CUTOFF_AUTOMORPHIC THEN
      MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
      ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "m0" THEN MATCH_MP_TAC A1D_SLAB_AUTOMORPHIC THEN
      MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `hecke_character (k:A ring) xc` THEN
        SIMP_TAC[hecke_character];
        REPEAT STRIP_TAC THEN
        USE_THEN "rsu" (MP_TAC o SPECL
         [`reps:a1d_gl->bool`; `c:real`; `u:real`; `d1:real`; `d2:real`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[smooth_cusp_realization_at; adelic_cusp_form] THEN
        DISCH_THEN(fun th -> ACCEPT_TAC(el 3 (CONJUNCTS th)))];
      X_GEN_TAC `y:a1d_gl` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `n0:a1d_adele measure_space`; `f:a1d_gl->complex`;
        `y:a1d_gl`] A1D_CUTOFF_CONSTANT_TERM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "ct" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* 6: local constancy *)
  CONJ_TAC THENL
   [USE_THEN "lc" (X_CHOOSE_THEN `v:a1d_gl->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `v:a1d_gl->bool` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`y:a1d_gl`; `z:a1d_gl`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(z:a1d_gl) IN group_carrier(general_linear_group(adele_ring (k:A ring)))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                  SUBSET; IN_INTER] THEN
      DISCH_THEN(MP_TAC o SPEC `z:a1d_gl`) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[];
      ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP]];
    ALL_TAC] THEN
  (* 7: continuity *)
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC `f:a1d_gl->complex` THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* 8: invariance under the principal level *)
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y:a1d_gl`; `z:a1d_gl`] THEN
    REWRITE_TAC[IN_INTER; adelic_principal_level; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(z:a1d_gl) IN group_carrier(general_linear_group(adele_ring (k:A ring)))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(z:a1d_gl) IN adelic_level_one (k:A ring) N` THEN
      REWRITE_TAC[adelic_level_one; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP] THEN
    USE_THEN "lev" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INTER];
    ALL_TAC] THEN
  (* 9: the Hecke coset clause *)
  CONJ_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[TAUT `p /\ ~q /\ ~(r /\ p /\ ~q) <=> p /\ ~q /\ ~r`] THEN
    STRIP_TAC THEN
    USE_THEN "cos" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `reps':num->a1d_gl` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `FINITE {P | P IN t /\ prime_ideal (ring_of_integers (k:A ring)) P /\
                  ~(P = {ring_0 k})} /\
      (!p. p IN {P | P IN t /\ prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k})}
           ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
      (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
           N SUBSET p
           ==> p IN {P | P IN t /\ prime_ideal (ring_of_integers k) P /\
                         ~(P = {ring_0 k})}) /\
      ~(P IN {P | P IN t /\ prime_ideal (ring_of_integers k) P /\
                    ~(P = {ring_0 k})})`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `t:(A->bool)->bool` THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        SIMP_TAC[];
        X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_CASES_TAC `(p:A->bool) IN t` THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "tN" (MP_TAC o SPEC `p:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `N:A->bool`;
      `{P | P IN t /\ prime_ideal (ring_of_integers (k:A ring)) P /\
            ~(P = {ring_0 k})}`;
      `P:A->bool`; `f:a1d_gl->complex`; `reps':num->a1d_gl`;
      `(a:(A->bool)->complex) P`] A1D_COSET_CLAUSE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[hecke_coset_system]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `reps:num->a1d_gl` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `reps:num->a1d_gl` THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [hecke_coset_system]) THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:a1d_gl` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `vsum (0..ideal_norm (ring_of_integers (k:A ring)) P)
        (\i. (f:a1d_gl->complex)
             (ring_matrix_mul (adele_ring k) (y:a1d_gl) (reps i)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      BETA_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* 10: the scalar clause *)
  MAP_EVERY X_GEN_TAC [`P:A->bool`; `y:a1d_gl`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  REWRITE_TAC[TAUT
   `p /\ ~q /\ ~(r /\ p /\ ~q) /\ w <=> p /\ ~q /\ ~r /\ w`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(ring_matrix_scalar (adele_ring (k:A ring))
       (ring_matrix_det (adele_ring k) (hecke_generator k P)):a1d_gl) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP] THEN
  USE_THEN "sca" (MP_TAC o SPECL [`P:A->bool`; `y:a1d_gl`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The K-type and the archimedean algebra. The cut-off keeps the character   *)
(* at an infinite place (the inclusions of the row isometries of determinant *)
(* 1 lie in GL2 of the adeles: ARCH_GL_INCL_AT_IN_GL of                      *)
(* FLT/cuspconstituent.ml) and is not seen by cbd_arch_conv (the Haar        *)
(* measure of GL2 of the infinite adeles lives on that group, whose          *)
(* embedding lies in GL2 of the adeles). So the weak Casimir equation of the *)
(* lift for every test factor is the fifth hypothesis of ANN_SELBERG for the *)
(* cut-off (an element of the algebra is a test factor:                      *)
(* STF_ARCH_ALGEBRA_TEST_FACTOR), and the Casimir clause of the table        *)
(* follows by evaluation at a point where the member is not 0                *)
(* (ANN_ARCH_CASIMIR_CUTOFF puts the cut-off of the left Casimir operator    *)
(* into the algebra).                                                        *)
(* ------------------------------------------------------------------------- *)

let A1D_CUTOFF_ARCH_CHARACTER = prove
 (`!(k:A ring) w chi (f:a1d_gl->complex).
     w IN infinite_places k /\ has_arch_character_at0 k w chi f
     ==> has_arch_character_at0 k w chi
           (\x. if x IN group_carrier(general_linear_group(adele_ring k))
                then f x else Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[has_arch_character_at0] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `arch_gl_incl_at (k:A ring) w m IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ARCH_GL_INCL_AT_IN_GL THEN
    ASM_REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM];
    ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP]]);;

let A1D_ARCH_CONV_CUTOFF = prove
 (`!(k:A ring) fa (f:a1d_gl->complex).
     number_field k
     ==> cbd_arch_conv k fa
           (\x. if x IN group_carrier(general_linear_group(adele_ring k))
                then f x else Cx(&0)) =
         cbd_arch_conv k fa f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_arch_conv; FUN_EQ_THM] THEN
  X_GEN_TAC `x:a1d_gl` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP STF_HAAR_FUBINI) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  X_GEN_TAC `y:a1d_inf` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP;
               ADELE_GL2_EMBEDDINGS_IN]);;

let A1D_SELBERG_WEAK_CASIMIR = prove
 (`!(k:A ring) (f:a1d_gl->complex) lam w fa.
     number_field k /\ w IN infinite_places k /\
     fa IN cbd_arch_algebra k (cbd_ktypes k) /\
     (!w fa x.
         w IN infinite_places k /\ is_arch_test_factor k fa /\
         x IN group_carrier(general_linear_group(adele_ring k))
         ==> measure_integral (arch_haar_gl2 k)
               (\y. f(ring_matrix_mul (adele_ring k) x
                        (arch_gl_embedding k y)) *
                    (if y IN group_carrier
                               (general_linear_group(infinite_adele_ring k))
                     then arch_left_casimir k w fa y else Cx(&0))) =
             lam *
             measure_integral (arch_haar_gl2 k)
               (\y. f(ring_matrix_mul (adele_ring k) x
                        (arch_gl_embedding k y)) * fa y))
     ==> cbd_arch_conv k
           (\x. if x IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                then arch_left_casimir k w fa x else Cx(&0))
           (\x. if x IN group_carrier(general_linear_group(adele_ring k))
                then f x else Cx(&0)) =
         (\x. lam *
              cbd_arch_conv k fa
                (\x. if x IN group_carrier(general_linear_group(adele_ring k))
                     then f x else Cx(&0)) x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[A1D_ARCH_CONV_CUTOFF] THEN
  REWRITE_TAC[cbd_arch_conv; FUN_EQ_THM] THEN X_GEN_TAC `x:a1d_gl` THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC STF_ARCH_ALGEBRA_TEST_FACTOR THEN
  EXISTS_TAC `cbd_ktypes (k:A ring)` THEN ASM_REWRITE_TAC[]);;

let A1D_TABLE_CASIMIR = prove
 (`!(k:A ring) chv lam (v:a1d_gl->complex) x0.
     number_field k /\ ~(v x0 = Cx(&0)) /\
     (!fa. fa IN cbd_arch_algebra k (cbd_ktypes k)
           ==> cbd_arch_conv k fa v = (\x. chv fa * v x)) /\
     (!w fa. w IN infinite_places k /\
             fa IN cbd_arch_algebra k (cbd_ktypes k)
             ==> cbd_arch_conv k
                   (\x. if x IN group_carrier
                                  (general_linear_group
                                    (infinite_adele_ring k))
                        then arch_left_casimir k w fa x else Cx(&0)) v =
                 (\x. lam * cbd_arch_conv k fa v x))
     ==> !w fa. w IN infinite_places k /\
                fa IN cbd_arch_algebra k (cbd_ktypes k)
                ==> chv(\x. if x IN group_carrier
                                      (general_linear_group
                                        (infinite_adele_ring k))
                            then arch_left_casimir k w fa x else Cx(&0)) =
                    lam * chv fa`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    ASSUME_TAC (el 0 cs) THEN ASSUME_TAC (el 1 cs) THEN
    LABEL_TAC "act" (el 2 cs) THEN LABEL_TAC "weak" (el 3 cs)) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `fa:a1d_inf->complex`]
    ANN_ARCH_CASIMIR_CUTOFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REMOVE_THEN "weak" (MP_TAC o SPECL [`w:A->real`; `fa:a1d_inf->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[FUN_EQ_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `x0:a1d_gl`) THEN
  UNDISCH_TAC `~((v:a1d_gl->complex) x0 = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Invariance under ALL row isometries at the infinite places. The lift is   *)
(* invariant under the row isometries of determinant 1 (the K-type) and its  *)
(* central character is the idele norm. A row isometry m is e times one of   *)
(* determinant 1 (e a square root of the determinant, of norm 1), the        *)
(* inclusion of e times a matrix is the scalar matrix of the idele z with    *)
(* the component e at the embedding of the place, cnj e at the conjugate     *)
(* embedding and 1 elsewhere, times the inclusion of the matrix, and z is an *)
(* idele of norm 1.                                                          *)
(* ------------------------------------------------------------------------- *)

let A1D_UNITARY_SPLIT = prove
 (`!(a:complex) (b:complex) (c:complex) (d:complex).
     complex_row_isometry (ring_mat2 a b c d)
     ==> ?e. norm e = &1 /\
             complex_row_isometry
               (ring_mat2 (inv e * a) (inv e * b) (inv e * c) (inv e * d)) /\
             ring_matrix_det complex_ring
               (ring_mat2 (inv e * a) (inv e * b) (inv e * c) (inv e * d)) =
             Cx(&1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2; COMPLEX_RING_MATRIX_DET_MAT2] THEN
  STRIP_TAC THEN EXISTS_TAC `csqrt(a * d - b * c)` THEN
  MP_TAC(SPEC `a * d - b * c:complex` CSQRT) THEN
  ABBREV_TAC `e = csqrt(a * d - b * c)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `norm(e:complex) = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_EQ THEN EXISTS_TAC `2` THEN
    REWRITE_TAC[NORM_POS_LE; REAL_POS; ARITH_EQ; REAL_POW_ONE] THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_NORM_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(e = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `norm(Cx(&0)) = &1` THEN
    REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(inv e * a) * (inv e * d) - (inv e * b) * (inv e * c) = Cx(&1)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `~(e = Cx(&0))` THEN
    UNDISCH_TAC `(e:complex) pow 2 = a * d - b * c` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN
  REWRITE_TAC[COMPLEX_RING
   `(x:complex) * (inv e * a) + y * (inv e * c) =
    inv e * (x * a + y * c)`] THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV; REAL_INV_1;
                  REAL_MUL_LID]);;

(* The embedding of a place of a field without real places is not its own    *)
(* conjugate (the local lemma h0 of ARCH_GL_INCL_AT_IN_GL,                   *)
(* FLT/cuspconstituent.ml), and conjugation moves the other embeddings off   *)
(* the pair.                                                                 *)

let A1D_COMPLEX_PLACE_EMBEDDING = prove
 (`!(k:A ring) (w:A->real).
     w IN infinite_places k /\ real_infinite_places k = {}
     ==> infinite_place_embedding k w IN complex_embeddings k /\
         ~(RESTRICTION (ring_carrier k)
             (cnj o infinite_place_embedding k w) =
           infinite_place_embedding k w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:A->real) IN complex_infinite_places k` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[complex_infinite_places; IN_DIFF; NOT_IN_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `infinite_place_embedding (k:A ring) (w:A->real) IN complex_embeddings k`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS];
    ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[real_embeddings; IN_ELIM_THM; REAL_CNJ] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `x:A`) THEN
  ASM_REWRITE_TAC[RESTRICTION; o_THM]);;

let A1D_CNJ_EMBEDDING_NE = prove
 (`!(k:A ring) s ew.
     s IN complex_embeddings k /\ ew IN complex_embeddings k /\
     ~(s = ew) /\ ~(s = RESTRICTION (ring_carrier k) (cnj o ew))
     ==> ~(RESTRICTION (ring_carrier k) (cnj o s) = ew) /\
         ~(RESTRICTION (ring_carrier k) (cnj o s) =
           RESTRICTION (ring_carrier k) (cnj o ew))`,
  MESON_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ]);;

let A1D_ARCH_GL_INCL_AT_SCALAR = prove
 (`!(k:A ring) w (e:complex) a b c d.
     number_field k /\ w IN infinite_places k /\
     real_infinite_places k = {} /\ norm e = &1 /\
     arch_gl_incl_at k w (ring_mat2 a b c d) IN
     group_carrier(general_linear_group(adele_ring k))
     ==> ?z. ring_unit (adele_ring k) z /\ idele_norm k z = &1 /\
             arch_gl_incl_at k w
               (ring_mat2 (e * a) (e * b) (e * c) (e * d)) =
             ring_matrix_mul (adele_ring k)
               (ring_matrix_scalar (adele_ring k) z)
               (arch_gl_incl_at k w (ring_mat2 a b c d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`] A1D_COMPLEX_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ew = infinite_place_embedding (k:A ring) w` THEN
  ABBREV_TAC
   `ec = RESTRICTION (ring_carrier (k:A ring)) (cnj o (ew:A->complex))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(e = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `norm(Cx(&0)) = &1` THEN
    REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `zi = RESTRICTION (complex_embeddings (k:A ring))
           (\s:A->complex. if s = ew then (e:complex)
                           else if s = ec then cnj e else Cx(&1))` THEN
  EXISTS_TAC
   `(zi:(A->complex)->complex),
    ring_1(finite_adele_ring(ring_of_integers (k:A ring)))` THEN
  SUBGOAL_THEN
   `(zi:(A->complex)->complex) IN ring_carrier(infinite_adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "zi" THEN REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION (ring_carrier (k:A ring)) (cnj o (ec:A->complex)) = ew`
    ASSUME_TAC THENL
     [EXPAND_TAC "ec" THEN MATCH_MP_TAC COMPLEX_EMBEDDINGS_CNJ_CNJ THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `(s:A->complex) = ew` THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(s:A->complex) = ec` THENL
     [ASM_REWRITE_TAC[CNJ_CNJ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[CNJ_CX] THEN
    SUBGOAL_THEN
     `~(RESTRICTION (ring_carrier (k:A ring)) (cnj o (s:A->complex)) = ew) /\
      ~(RESTRICTION (ring_carrier k) (cnj o s) = ec)`
    (fun th -> REWRITE_TAC[th]) THEN
    EXPAND_TAC "ec" THEN MATCH_MP_TAC A1D_CNJ_EMBEDDING_NE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring))
      ((zi:(A->complex)->complex),
       ring_1(finite_adele_ring(ring_of_integers k)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1;
                RING_UNIT_INFINITE_ADELE] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    EXPAND_TAC "zi" THEN ASM_SIMP_TAC[RESTRICTION] THEN
    REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[CNJ_EQ_0; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[idele_norm; FST; SND] THEN
    SUBGOAL_THEN
     `finite_idele_norm (ring_of_integers (k:A ring))
        (ring_1(finite_adele_ring(ring_of_integers k))) = &1`
    SUBST1_TAC THENL
     [MATCH_MP_TAC FINITE_IDELE_NORM_INTEGRAL_UNITS THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
      MP_TAC(ISPEC
       `subring_generated (finite_adele_ring(ring_of_integers (k:A ring)))
          (integral_finite_adeles(ring_of_integers k))` RING_UNIT_1) THEN
      REWRITE_TAC[SUBRING_GENERATED];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_RID; infinite_idele_norm] THEN
    MATCH_MP_TAC PRODUCT_EQ_1 THEN X_GEN_TAC `s:A->complex` THEN
    DISCH_TAC THEN EXPAND_TAC "zi" THEN ASM_SIMP_TAC[RESTRICTION] THEN
    REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CNJ; COMPLEX_NORM_CX; REAL_ABS_NUM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring (k:A ring))
      (arch_gl_incl_at k w (ring_mat2 a b c d))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `arch_gl_incl_at (k:A ring) w (ring_mat2 a b c d) IN
      group_carrier(general_linear_group(adele_ring k))` THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
  REWRITE_TAC[arch_gl_incl_at] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[adele_ring; PROD_RING; INFINITE_ADELE_RING; PAIR_EQ;
              RESTRICTION_EXTENSION; ARITH_EQ] THEN
  SIMP_TAC[RING_MUL_LID; RING_0; RING_1] THEN
  EXPAND_TAC "zi" THEN SIMP_TAC[RESTRICTION] THEN
  REPEAT STRIP_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[CNJ_MUL; CNJ_CX] THEN CONV_TAC COMPLEX_RING);;

let A1D_UNITARY_INVARIANT = prove
 (`!(k:A ring) (f:a1d_gl->complex) xc w m x.
     number_field k /\ real_infinite_places k = {} /\
     (!z. ring_unit (adele_ring k) z ==> xc z = Cx(idele_norm k z)) /\
     (!z y. ring_unit (adele_ring k) z /\
            y IN group_carrier(general_linear_group(adele_ring k))
            ==> f(ring_matrix_mul (adele_ring k)
                   (ring_matrix_scalar (adele_ring k) z) y) = xc z * f y) /\
     (!w. w IN infinite_places k
          ==> has_arch_character_at0 k w (\u:complex^2^2. Cx(&1)) f) /\
     w IN infinite_places k /\ complex_row_isometry m /\
     x IN group_carrier(general_linear_group(adele_ring k))
     ==> ring_matrix_mul (adele_ring k) x (arch_gl_incl_at k w m) IN
         group_carrier(general_linear_group(adele_ring k)) /\
         f(ring_matrix_mul (adele_ring k) x (arch_gl_incl_at k w m)) = f x`,
  REPEAT GEN_TAC THEN
  SUBST1_TAC(ISPEC `m:complex^2^2` RING_MAT2_EXPAND) THEN
  ABBREV_TAC `a = (m:complex^2^2)$1$1` THEN
  ABBREV_TAC `b = (m:complex^2^2)$1$2` THEN
  ABBREV_TAC `c = (m:complex^2^2)$2$1` THEN
  ABBREV_TAC `d = (m:complex^2^2)$2$2` THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i cs) [0;1;5;6;7]) THEN
    LABEL_TAC "norm" (el 2 cs) THEN LABEL_TAC "cen" (el 3 cs) THEN
    LABEL_TAC "kty" (el 4 cs)) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e:complex` STRIP_ASSUME_TAC o
    MATCH_MP A1D_UNITARY_SPLIT) THEN
  SUBGOAL_THEN `~(e = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `norm(Cx(&0)) = &1` THEN
    REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `m1 = ring_mat2 (inv (e:complex) * a) (inv e * b) (inv e * c)
                   (inv e * d)` THEN
  SUBGOAL_THEN
   `arch_gl_incl_at (k:A ring) w m1 IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ARCH_GL_INCL_AT_IN_GL THEN
    ASM_REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `e:complex`; `inv (e:complex) * a`;
    `inv (e:complex) * b`; `inv (e:complex) * c`; `inv (e:complex) * d`]
   A1D_ARCH_GL_INCL_AT_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(e:complex) * inv e * a = a /\ e * inv e * b = b /\
    e * inv e * c = c /\ e * inv e * d = d`
  (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `~(e = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:a1d_adele` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `(ring_matrix_scalar (adele_ring (k:A ring)) z:a1d_gl) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix (adele_ring k) (x:a1d_gl)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    UNDISCH_TAC
     `(x:a1d_gl) IN group_carrier(general_linear_group(adele_ring (k:A ring)))`
    THEN SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_ASSOC;
               RING_MATRIX_MUL_GENERAL_LINEAR_GROUP] THEN
  USE_THEN "kty" (MP_TAC o SPEC `w:A->real`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[has_arch_character_at0] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`m1:complex^2^2`;
    `ring_matrix_mul (adele_ring (k:A ring)) (x:a1d_gl)
       (ring_matrix_scalar (adele_ring k) z)`]) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP; NOT_IN_EMPTY] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_LID] THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `z:a1d_adele`; `x:a1d_gl`]
    RING_MATRIX_SCALAR_CENTRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "cen" (MP_TAC o SPECL [`z:a1d_adele`; `x:a1d_gl`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "norm" (MP_TAC o SPEC `z:a1d_adele`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The class member for a number field without real places: a function with  *)
(* the properties (1) to (7) of the theta lift (the conclusion of            *)
(* A1_THETA_FORM, for a complex eigensystem (N,a,b)) gives, cut off outside  *)
(* GL2 of the adeles, a nonzero member of the class space of the table       *)
(* ((N',a,b),weight 0,chv) on every slab domain, at the principal level of N *)
(* with the bad set the nonzero primes of t; chv is the character that       *)
(* ANN_SELBERG attaches to the central character and the Casimir eigenvalue  *)
(* 1/4, the table has that Casimir eigenvalue, and the member is right       *)
(* invariant under all row isometries.                                       *)
(* ------------------------------------------------------------------------- *)

let A1D_BAD_SET = prove
 (`!(k:A ring) N t.
     FINITE t /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          ~(P IN t)
          ==> ~(N SUBSET P))
     ==> FINITE {P | P IN t /\ prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k})} /\
         (!p. p IN {P | P IN t /\ prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k})}
              ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
         (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
              N SUBSET p
              ==> p IN {P | P IN t /\ prime_ideal (ring_of_integers k) P /\
                            ~(P = {ring_0 k})})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tN")) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `t:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    SIMP_TAC[];
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(p:A->bool) IN t` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "tN" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]]);;

let A1D_REALIZATION_BASIC = prove
 (`!(k:A ring) N t (f:a1d_gl->complex) xc a b'.
     number_field k /\
     (!reps c u d1 d2 pm pd pz pu pgen pn.
         FINITE reps /\
         reps SUBSET group_carrier(general_linear_group(adele_ring k)) /\
         &0 < c /\ &0 < d1 /\
         production_pins k (siegel_union k reps c u d1 d2)
           (pm,pd,pz,pu,pgen,pn)
         ==> smooth_cusp_realization_at k (pm,pd,pz,pu,pgen,pn) (N,a,b')
               (f,xc,t))
     ==> (?x. x IN group_carrier(general_linear_group(adele_ring k)) /\
              ~(f x = Cx(&0))) /\
         (!z y. ring_unit (adele_ring k) z /\
                y IN group_carrier(general_linear_group(adele_ring k))
                ==> f(ring_matrix_mul (adele_ring k)
                       (ring_matrix_scalar (adele_ring k) z) y) =
                    xc z * f y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "real")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `siegel_union (k:A ring) {} (&1) (&1) (&1) (&1)`]
   A1D_PRODUCTION_PINS) THEN
  ASM_REWRITE_TAC[production_pins_of] THEN DISCH_TAC THEN
  USE_THEN "real" (MP_TAC o SPECL
   [`{}:a1d_gl->bool`; `&1`; `&1`; `&1`; `&1`]) THEN
  REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; REAL_LT_01] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  REWRITE_TAC[smooth_cusp_realization_at; adelic_cusp_form;
              automorphic_function; IN_ELIM_THM] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in ACCEPT_TAC(CONJ (el 0 cs) (el 4 cs))));;

let A1D_CLASS_MEMBER_GEN = prove
 (`!(k:A ring) N t (f:a1d_gl->complex) xc a b N'.
     number_field k /\ real_infinite_places k = {} /\
     ring_ideal (ring_of_integers k) N /\ ~(N = {ring_0 k}) /\ FINITE t /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          ~(P IN t)
          ==> ~(N SUBSET P)) /\
     hecke_character k xc /\
     (!z. ring_unit (adele_ring k) z ==> xc z = Cx(idele_norm k z)) /\
     (!reps c u d1 d2 pm pd pz pu pgen pn.
         FINITE reps /\
         reps SUBSET group_carrier(general_linear_group(adele_ring k)) /\
         &0 < c /\ &0 < d1 /\
         production_pins k (siegel_union k reps c u d1 d2)
           (pm,pd,pz,pu,pgen,pn)
         ==> smooth_cusp_realization_at k (pm,pd,pz,pu,pgen,pn)
               (N,a,
                (\P. inv(Cx(&(ideal_norm (ring_of_integers k) P))) * b P))
               (f,xc,t)) /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
       f /\
     (!w. w IN infinite_places k
          ==> has_arch_character_at0 k w (\u:complex^2^2. Cx(&1)) f) /\
     (!w fa x.
         w IN infinite_places k /\ is_arch_test_factor k fa /\
         x IN group_carrier(general_linear_group(adele_ring k))
         ==> measure_integral (arch_haar_gl2 k)
               (\y. f(ring_matrix_mul (adele_ring k) x
                        (arch_gl_embedding k y)) *
                    (if y IN group_carrier
                               (general_linear_group(infinite_adele_ring k))
                     then arch_left_casimir k w fa y else Cx(&0))) =
             Cx(&1 / &4) *
             measure_integral (arch_haar_gl2 k)
               (\y. f(ring_matrix_mul (adele_ring k) x
                        (arch_gl_embedding k y)) * fa y))
     ==> ?U s chv (fc:a1d_gl->complex).
           cbd_level k s U /\
           ~(fc = (\x. Cx(&0))) /\
           (!alpha beta s0.
               is_slab_fundamental_domain k alpha beta s0
               ==> fc IN cbd_class_space k s0 xc U s (cbd_ktypes k)
                           ((N',a,b),cbd_weight_type k (&0),chv)) /\
           cbd_table_casimir k (cbd_ktypes k)
             ((N',a,b),cbd_weight_type k (&0),chv) (Cx(&1 / &4)) /\
           (!w m x. w IN infinite_places k /\ complex_row_isometry m /\
                    x IN group_carrier(general_linear_group(adele_ring k))
                    ==> fc(ring_matrix_mul (adele_ring k) x
                             (arch_gl_incl_at k w m)) = fc x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i cs) [0;1;2;3;4;6;9]) THEN
    LABEL_TAC "tN" (el 5 cs) THEN LABEL_TAC "norm" (el 7 cs) THEN
    LABEL_TAC "real" (el 8 cs) THEN LABEL_TAC "kty" (el 10 cs) THEN
    LABEL_TAC "weak" (el 11 cs)) THEN
  (* nonvanishing and the central character of f *)
  FIRST_ASSUM(fun nf -> USE_THEN "real" (fun th ->
    MP_TAC(MATCH_MP A1D_REALIZATION_BASIC (CONJ nf th)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `x0:a1d_gl` STRIP_ASSUME_TAC) (LABEL_TAC "cen")) THEN
  (* the bad set *)
  MP_TAC(ISPECL [`k:A ring`; `N:A->bool`; `t:(A->bool)->bool`]
    A1D_BAD_SET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* the weak Casimir equation of the cut-off on the algebra *)
  SUBGOAL_THEN
   `!w fa. w IN infinite_places (k:A ring) /\
           fa IN cbd_arch_algebra k (cbd_ktypes k)
           ==> cbd_arch_conv k
                 (\x. if x IN group_carrier
                                (general_linear_group(infinite_adele_ring k))
                      then arch_left_casimir k w fa x else Cx(&0))
                 (\x. if x IN group_carrier
                                (general_linear_group(adele_ring k))
                      then (f:a1d_gl->complex) x else Cx(&0)) =
               (\x. Cx(&1 / &4) *
                    cbd_arch_conv k fa
                      (\x. if x IN group_carrier
                                     (general_linear_group(adele_ring k))
                           then f x else Cx(&0)) x)`
  (LABEL_TAC "wk") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC A1D_SELBERG_WEAK_CASIMIR THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "weak" ACCEPT_TAC;
    ALL_TAC] THEN
  (* the character of Selberg's principle and the action of the algebra *)
  MP_TAC(ISPECL
   [`k:A ring`; `xc:a1d_adele->complex`; `\w:A->real. Cx(&1 / &4)`]
   ANN_SELBERG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `chv:(a1d_inf->complex)->complex`
    (LABEL_TAC "sel")) THEN
  SUBGOAL_THEN
   `!fa. fa IN cbd_arch_algebra (k:A ring) (cbd_ktypes k)
         ==> cbd_arch_conv k fa
               (\x. if x IN group_carrier
                              (general_linear_group(adele_ring k))
                    then (f:a1d_gl->complex) x else Cx(&0)) =
             (\x. chv fa *
                  (if x IN group_carrier(general_linear_group(adele_ring k))
                   then f x else Cx(&0)))`
  (LABEL_TAC "act") THENL
   [USE_THEN "sel" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `f:a1d_gl->complex` THEN
      ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN SIMP_TAC[];
      SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`z:a1d_adele`; `y:a1d_gl`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_matrix_mul (adele_ring (k:A ring))
          (ring_matrix_scalar (adele_ring k) (z:a1d_adele)) (y:a1d_gl) IN
        group_carrier(general_linear_group(adele_ring k))`
      (fun th -> REWRITE_TAC[th]) THENL
       [MATCH_MP_TAC RING_MATRIX_MUL_GENERAL_LINEAR_GROUP THEN
        ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "cen" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
      MATCH_MP_TAC A1D_CUTOFF_ARCH_CHARACTER THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "kty" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "wk" ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`adelic_principal_level (k:A ring) N INTER finite_adelic_gl_subgroup k`;
    `{P | P IN t /\ prime_ideal (ring_of_integers (k:A ring)) P /\
          ~(P = {ring_0 k})}`;
    `chv:(a1d_inf->complex)->complex`;
    `\x:a1d_gl. if x IN group_carrier
                          (general_linear_group(adele_ring (k:A ring)))
                then (f:a1d_gl->complex) x else Cx(&0)`] THEN
  (* the level *)
  CONJ_TAC THENL
   [MATCH_MP_TAC GPS_LEVEL_PRINCIPAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the member is not 0 *)
  CONJ_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN DISCH_THEN(MP_TAC o SPEC `x0:a1d_gl`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the class space on every slab domain *)
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[cbd_class_space; IN_ELIM_THM; FST] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC A1D_ISOTYPIC THEN
      MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[cbd_weight_type; NOT_IN_EMPTY] THEN
      MATCH_MP_TAC A1D_CUTOFF_ARCH_CHARACTER THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "kty" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "act" ACCEPT_TAC];
    ALL_TAC] THEN
  (* the Casimir clause of the table *)
  CONJ_TAC THENL
   [REWRITE_TAC[cbd_table_casimir] THEN
    MATCH_MP_TAC A1D_TABLE_CASIMIR THEN
    MAP_EVERY EXISTS_TAC
     [`\x:a1d_gl. if x IN group_carrier
                           (general_linear_group(adele_ring (k:A ring)))
                  then (f:a1d_gl->complex) x else Cx(&0)`;
      `x0:a1d_gl`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST [USE_THEN "act" ACCEPT_TAC; USE_THEN "wk" ACCEPT_TAC];
    ALL_TAC] THEN
  (* invariance under all row isometries *)
  MAP_EVERY X_GEN_TAC [`w:A->real`; `m:complex^2^2`; `x:a1d_gl`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:a1d_gl->complex`; `xc:a1d_adele->complex`; `w:A->real`;
    `m:complex^2^2`; `x:a1d_gl`] A1D_UNITARY_INVARIANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A1_SEED_CLASS_MEMBER: the case of the field K6 of the tower and the theta *)
(* lift of A1_THETA_FORM, with the eigensystem the complex image of the      *)
(* seed. K6 is a number field without real places (G1_TOWER).                *)
(* ------------------------------------------------------------------------- *)

let A1_SEED_CLASS_MEMBER = prove
 (cbd_lt_statement
   `?xc U s chv (f:a1d_gl->complex).
       hecke_character (K6f:A ring) xc /\
       (!z. ring_unit (adele_ring K6f) z ==> xc z = Cx(idele_norm K6f z)) /\
       cbd_level K6f s U /\
       ~(f = (\x. Cx(&0))) /\
       (!alpha beta s0.
           is_slab_fundamental_domain K6f alpha beta s0
           ==> f IN cbd_class_space K6f s0 xc U s (cbd_ktypes K6f)
                      (SEEDf,cbd_weight_type K6f (&0),chv)) /\
       cbd_table_casimir K6f (cbd_ktypes K6f)
         (SEEDf,cbd_weight_type K6f (&0),chv) (Cx(&1 / &4)) /\
       (!w m x. w IN infinite_places K6f /\ complex_row_isometry m /\
                x IN group_carrier(general_linear_group(adele_ring K6f))
                ==> f(ring_matrix_mul (adele_ring K6f) x
                        (arch_gl_incl_at K6f w m)) = f x)`,
  MAP_EVERY X_GEN_TAC [`L:A ring`; `e:(A->A)->int^2^2`] THEN
  DISCH_THEN(LABEL_TAC "hyp") THEN
  A1D_LT G1_TOWER (fun th ->
    MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th))) THEN
  (* the seed as a triple *)
  MP_TAC(ISPEC
   `lt_lift_trace_seed (L:A ring) (e:(A->A)->int^2^2) (lt_quat_h L e)`
   PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `N0:A->bool` (X_CHOOSE_THEN
    `ab0:((A->bool)->int#int)#((A->bool)->int#int)` ASSUME_TAC)) THEN
  MP_TAC(ISPEC `ab0:((A->bool)->int#int)#((A->bool)->int#int)`
    PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:(A->bool)->int#int` (X_CHOOSE_THEN
    `b0:(A->bool)->int#int` SUBST_ALL_TAC)) THEN
  (* the theta lift *)
  MP_TAC(ISPECL
   [`L:A ring`; `e:(A->A)->int^2^2`; `N0:A->bool`;
    `a0:(A->bool)->int#int`; `b0:(A->bool)->int#int`] A1_THETA_FORM) THEN
  ANTS_TAC THENL
   [USE_THEN "hyp" (fun th -> REWRITE_TAC[th]) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `k6 = subfield_generated (L:A ring)
           (fixed_field L (lt_quat_h L (e:(A->A)->int^2^2)))` THEN
  DISCH_THEN(A1D_CHOOSE ["N"; "t"; "f"; "xc"] (MP_TAC o BETA_RULE)) THEN
  A1D_FOLD "k6" THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i cs) [0;1;2;3;4;5;7;11;12]) THEN
    LABEL_TAC "r6" (el 6 cs)) THEN
  (* the realization in the form of the general lemma *)
  SUBGOAL_THEN
   `!reps c u d1 d2 pm pd pz pu pgen pn.
       FINITE reps /\
       reps SUBSET
       group_carrier(general_linear_group(adele_ring (k6:A ring))) /\
       &0 < c /\ &0 < d1 /\
       production_pins k6 (siegel_union k6 reps c u d1 d2)
         (pm,pd,pz,pu,pgen,pn)
       ==> smooth_cusp_realization_at k6 (pm,pd,pz,pu,pgen,pn)
             (N,(\P. lt_iota((a0:(A->bool)->int#int) P)),
              (\P. inv(Cx(&(ideal_norm (ring_of_integers k6) P))) *
                   lt_iota((b0:(A->bool)->int#int) P)))
             ((f:a1d_gl->complex),xc,t)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    W(fun gl -> let v = a1d_fv gl in
      USE_THEN "r6" (MP_TAC o SPECL (map v
       ["reps"; "c"; "u"; "d1"; "d2"; "pm"; "pd"; "pz"; "pu"; "pgen";
        "pn"]))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[to_raw_central; eigensystem_map] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k6:A ring`; `N:A->bool`; `t:(A->bool)->bool`; `f:a1d_gl->complex`;
    `xc:a1d_adele->complex`; `\P:A->bool. lt_iota((a0:(A->bool)->int#int) P)`;
    `\P:A->bool. lt_iota((b0:(A->bool)->int#int) P)`; `N0:A->bool`]
   A1D_CLASS_MEMBER_GEN) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(A1D_CHOOSE ["U"; "s"; "chv"; "fc"] STRIP_ASSUME_TAC) THEN
  W(fun gl -> let v = a1d_fv gl in
    MAP_EVERY EXISTS_TAC [v "xc"; v "U"; v "s"; v "chv"; v "fc"]) THEN
  ASM_REWRITE_TAC[eigensystem_map]);;

(* ------------------------------------------------------------------------- *)
(* The spherical clause of a table (CBD_SPHERICAL_OF_UNITARY_INVARIANT): a   *)
(* nonzero member f of a class space that is invariant under all row         *)
(* isometries at the infinite places has a table that is not 0 at some       *)
(* accepted factor. The factor is a pure tensor of bumps b(g) = Q(|det g|^2, *)
(* frob g) concentrated at U(2) (class of CR_RANGE_CLASS, work/cbd_real_     *)
(* twisted.ml; LS_ARCH_TENSOR puts the tensor into the algebra): for a point *)
(* x0 with f x0 not 0 the function y |-> f(x0 * y) / f x0 on GL2 of the      *)
(* infinite adeles is continuous and equal to 1 where all components are     *)
(* unitary, so its real part is positive on the support of a tensor of small *)
(* bumps (compactness), and the integral of the product, which is ch(tensor) *)
(* by the last clause of the class space, is not 0 (a Haar measure is        *)
(* positive on nonempty open sets).                                          *)
(*                                                                           *)
(* First part: the gauge ee (0 exactly on U(2)) and the bumps.               *)
(* ------------------------------------------------------------------------- *)

(* A complex 2 x 2 matrix with orthonormal rows is a row isometry (copy of   *)
(* COMPLEX_ROW_ISOMETRY_OF_ROWS of FLT/cbd_real_twistedorb.ml).              *)

let A1D_ROW_ISOMETRY_OF_ROWS = prove
 (`!(a:complex) (b:complex) (c:complex) (d:complex).
     a * cnj a + b * cnj b = Cx(&1) /\
     c * cnj c + d * cnj d = Cx(&1) /\
     a * cnj c + b * cnj d = Cx(&0)
     ==> complex_row_isometry (ring_mat2 a b c d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`norm(a * d - b * c:complex)`; `2`] REAL_POW_EQ_1_IMP) THEN
    REWRITE_TAC[REAL_ABS_NORM; ARITH_EQ] THEN DISCH_THEN MATCH_MP_TAC;
    REPEAT GEN_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  REWRITE_TAC[COMPLEX_EQ; COMPLEX_SQNORM; complex_mul; complex_add;
              complex_sub; complex_neg; cnj; CX_DEF; RE; IM] THEN
  CONV_TAC REAL_RING);;

(* A matrix with |det|^2 = 1 and squared Frobenius norm 2 is a row isometry: *)
(* with r1 the squared norm of the first row and h the product of the rows,  *)
(* (r1 - 1)^2 + |h|^2 = r1 (frob - 2) - (|det|^2 - 1) (Lagrange).            *)

let A1D_GAUGE_ZERO = prove
 (`!(a:complex) (b:complex) (c:complex) (d:complex).
     norm(a * d - b * c) pow 2 = &1 /\
     norm a pow 2 + norm b pow 2 + norm c pow 2 + norm d pow 2 = &2
     ==> complex_row_isometry (ring_mat2 a b c d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(norm(a:complex) pow 2 + norm(b:complex) pow 2 - &1) pow 2 +
    Re(a * cnj c + b * cnj d) pow 2 + Im(a * cnj c + b * cnj d) pow 2 =
    (norm a pow 2 + norm b pow 2) *
    ((norm a pow 2 + norm b pow 2 + norm c pow 2 + norm d pow 2) - &2) -
    (norm(a * d - b * c) pow 2 - &1)`
  MP_TAC THENL
   [REWRITE_TAC[COMPLEX_SQNORM; complex_mul; complex_add; complex_sub;
                complex_neg; cnj; RE; IM] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RZERO] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH
   `x + y + z = &0
    ==> &0 <= x /\ &0 <= y /\ &0 <= z ==> x = &0 /\ y = &0 /\ z = &0`)) THEN
  REWRITE_TAC[REAL_LE_POW_2; REAL_POW_EQ_0; ARITH_EQ] THEN STRIP_TAC THEN
  MATCH_MP_TAC A1D_ROW_ISOMETRY_OF_ROWS THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; GSYM CX_ADD; CX_INJ] THEN
    UNDISCH_TAC `norm(a:complex) pow 2 + norm(b:complex) pow 2 - &1 = &0` THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; GSYM CX_ADD; CX_INJ] THEN
    UNDISCH_TAC `norm(a:complex) pow 2 + norm(b:complex) pow 2 - &1 = &0` THEN
    UNDISCH_TAC
     `norm(a:complex) pow 2 + norm(b:complex) pow 2 +
      norm(c:complex) pow 2 + norm(d:complex) pow 2 = &2` THEN
    REAL_ARITH_TAC;
    ASM_REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX]]);;

let A1D_NORM_VECTOR_2_SCALE = prove
 (`!n x y. norm(vector[&n * x; &n * y]:real^2) =
           &n * norm(vector[x; y]:real^2)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `vector[&n * x; &n * y]:real^2 = &n % vector[x; y]`
  SUBST1_TAC THENL
   [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_MUL_COMPONENT;
                VECTOR_2];
    REWRITE_TAC[NORM_MUL; REAL_ABS_NUM]]);;

(* The gauge and the bumps: ee is 0 exactly on the row isometries; br n is a *)
(* real function with values >= 0 such that m |-> Cx(br n m) is smooth of    *)
(* compact support on GL2(C) and invariant under U(2) on both sides, equal   *)
(* to 1 where (n + 4) * ee <= 1 and to 0 where 2 <= (n + 4) * ee.            *)

let A1D_BUMPS = prove
 (`?(ee:complex^2^2->real) (br:num->complex^2^2->real).
      (!m. &0 <= ee m) /\
      (!m. ee m = &0 <=> complex_row_isometry m) /\
      (!n. smooth_compact_gl2c (\m. Cx(br n m)) /\
           cbd_real_u2_bi_invariant (\m. Cx(br n m))) /\
      (!n m. &0 <= br n m) /\
      (!n m. &(n + 4) * ee m <= &1 ==> br n m = &1) /\
      (!n m. &2 <= &(n + 4) * ee m ==> br n m = &0)`,
  X_CHOOSE_THEN `gb:real^2->complex`
   (fun th ->
      let cs = CONJUNCTS th in
      LABEL_TAC "smo" (el 0 cs) THEN LABEL_TAC "rea" (el 2 cs) THEN
      LABEL_TAC "one" (el 4 cs) THEN LABEL_TAC "zer" (el 5 cs))
   (INST_TYPE [`:2`,`:N`]
     EXISTS_HAS_COMPACT_SUPPORT_RE_NONNEG_APPLY_EQ_ONE_OF_NORM_LE_ONE) THEN
  EXISTS_TAC
   `\m:complex^2^2.
      norm(vector[norm(ring_matrix_det complex_ring m) pow 2 - &1;
                  inv_frob_sq m - &2]:real^2)` THEN
  EXISTS_TAC
   `\(n:num) (m:complex^2^2).
      Re((gb:real^2->complex)
         (vector[&(n + 4) *
                 (norm(ring_matrix_det complex_ring m) pow 2 - &1);
                 &(n + 4) * (inv_frob_sq m - &2)]))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `!z. Cx(Re((gb:real^2->complex) z)) = gb z`
  (LABEL_TAC "cxre") THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM REAL; real] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* 1: the gauge is not negative *)
  CONJ_TAC THENL [REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  (* 2: its zero set *)
  CONJ_TAC THENL
   [REWRITE_TAC[NORM_EQ_0; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                VEC_COMPONENT; REAL_SUB_0] THEN
    REWRITE_TAC[FORALL_RING_MAT2; COMPLEX_RING_MATRIX_DET_MAT2; inv_frob_sq;
                RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC
     [`a:complex`; `b:complex`; `c:complex`; `d:complex`] THEN
    EQ_TAC THENL [MATCH_ACCEPT_TAC A1D_GAUGE_ZERO; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP COMPLEX_ROW_ISOMETRY_ROWS) THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[REAL_POW_ONE]; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`norm(a:complex) pow 2 + norm(b:complex) pow 2 = &1`;
      `norm(c:complex) pow 2 + norm(d:complex) pow 2 = &1`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* 3: the class of the bumps *)
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN USE_THEN "cxre" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPEC
     `\x:real^2. (gb:real^2->complex)
                 (vector[&(n + 4) * (x$1 - &1); &(n + 4) * (x$2 - &2)])`
     CR_RANGE_CLASS) THEN
    REWRITE_TAC[VECTOR_2] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\x:real^2. vector[&(n + 4) * (x$1 - &1);
                           &(n + 4) * (x$2 - &2)]:real^2`;
        `gb:real^2->complex`] ARL_SMOOTH_ON_COMPOSE_UNIV) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_ON_VECTOR_2_UNIV THEN REWRITE_TAC[] THEN
        CONJ_TAC THEN SMOOTH_ON_LIFT_UNIV_TAC;
        USE_THEN "smo" ACCEPT_TAC];
      ALL_TAC] THEN
    EXISTS_TAC
     `interval[vector[&1 / &2; &3 / &2]:real^2,vector[&3 / &2; &5 / &2]]` THEN
    REWRITE_TAC[COMPACT_INTERVAL; IN_INTERVAL; DIMINDEX_2; FORALL_2;
                VECTOR_2] THEN
    CONJ_TAC THENL [GEN_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
    USE_THEN "zer" MATCH_MP_TAC THEN
    REWRITE_TAC[A1D_NORM_VECTOR_2_SCALE] THEN
    SUBGOAL_THEN
     `&1 / &2 <= norm(vector[(x:real^2)$1 - &1; x$2 - &2]:real^2)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`vector[(x:real^2)$1 - &1; x$2 - &2]:real^2`; `1`]
        COMPONENT_LE_NORM) THEN
      MP_TAC(ISPECL [`vector[(x:real^2)$1 - &1; x$2 - &2]:real^2`; `2`]
        COMPONENT_LE_NORM) THEN
      REWRITE_TAC[VECTOR_2] THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&4 <= &(n + 4)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`&4`; `&(n + 4)`; `&1 / &2`;
      `norm(vector[(x:real^2)$1 - &1; x$2 - &2]:real^2)`] REAL_LE_MUL2) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* 4: the values are not negative *)
  CONJ_TAC THENL [REPEAT GEN_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* 5, 6: the values 1 and 0 *)
  CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC(MESON[RE_CX] `!z. z = Cx(&1) ==> Re z = &1`) THEN
    USE_THEN "one" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[A1D_NORM_VECTOR_2_SCALE];
    MATCH_MP_TAC(MESON[RE_CX] `!z. z = Cx(&0) ==> Re z = &0`) THEN
    USE_THEN "zer" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[A1D_NORM_VECTOR_2_SCALE]]);;

(* ------------------------------------------------------------------------- *)
(* Second part: a function on GL2 of the adeles that is invariant under the  *)
(* inclusions of the row isometries at every infinite place is invariant     *)
(* under the embedding of every matrix y of infinite adeles whose components *)
(* at the embeddings of the places are row isometries. (y is the product     *)
(* over the places w of the infinite parts of the inclusions at w of its     *)
(* components: induction on a finite set of places, with the values of a     *)
(* matrix of infinite adeles at the embeddings of the places.)               *)
(* ------------------------------------------------------------------------- *)

(* The inclusion of a row isometry lies in GL2 of the adeles (for            *)
(* determinant 1 this is ARCH_GL_INCL_AT_IN_GL of FLT/cuspconstituent.ml).   *)

let A1D_ARCH_GL_INCL_AT_UNITARY_IN_GL = prove
 (`!(k:A ring) w m.
     number_field k /\ real_infinite_places k = {} /\
     w IN infinite_places k /\ complex_row_isometry m
     ==> arch_gl_incl_at k w m IN
         group_carrier(general_linear_group(adele_ring k))`,
  REPEAT GEN_TAC THEN
  SUBST1_TAC(ISPEC `m:complex^2^2` RING_MAT2_EXPAND) THEN
  ABBREV_TAC `a = (m:complex^2^2)$1$1` THEN
  ABBREV_TAC `b = (m:complex^2^2)$1$2` THEN
  ABBREV_TAC `c = (m:complex^2^2)$2$1` THEN
  ABBREV_TAC `d = (m:complex^2^2)$2$2` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e:complex` STRIP_ASSUME_TAC o
    MATCH_MP A1D_UNITARY_SPLIT) THEN
  SUBGOAL_THEN `~(e = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `norm(Cx(&0)) = &1` THEN
    REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `m1 = ring_mat2 (inv (e:complex) * a) (inv e * b) (inv e * c)
                   (inv e * d)` THEN
  SUBGOAL_THEN
   `arch_gl_incl_at (k:A ring) w m1 IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ARCH_GL_INCL_AT_IN_GL THEN
    ASM_REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `e:complex`; `inv (e:complex) * a`;
    `inv (e:complex) * b`; `inv (e:complex) * c`; `inv (e:complex) * d`]
   A1D_ARCH_GL_INCL_AT_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(e:complex) * inv e * a = a /\ e * inv e * b = b /\
    e * inv e * c = c /\ e * inv e * d = d`
  (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `~(e = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:a1d_adele` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_MATRIX_MUL_GENERAL_LINEAR_GROUP THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]);;

(* The embedding of GL2 of the infinite adeles: a homomorphism of groups.    *)

let A1D_ARCH_EMBEDDING_HOM = prove
 (`!k:A ring.
     (!a:a1d_inf.
        a IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> arch_gl_embedding k a IN
            group_carrier(general_linear_group(adele_ring k))) /\
     arch_gl_embedding k (ring_matrix_1 (infinite_adele_ring k):a1d_inf) =
     ring_matrix_1 (adele_ring k) /\
     (!(a:a1d_inf) b.
        a IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
        b IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> arch_gl_embedding k
              (ring_matrix_mul (infinite_adele_ring k) a b) =
            ring_matrix_mul (adele_ring k)
              (arch_gl_embedding k a) (arch_gl_embedding k b))`,
  GEN_TAC THEN
  MP_TAC(MATCH_MP GROUP_FRAME_CLAUSES
   (ISPEC `k:A ring` ADELE_GL2_GROUP_FRAME_EMBEDDINGS)) THEN
  REWRITE_TAC[el 1 (CONJUNCTS GENERAL_LINEAR_GROUP);
              el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  SIMP_TAC[]);;

(* The inclusion at a place is the embedding of its infinite part, which     *)
(* lies in GL2 of the infinite adeles, and the values of the infinite part   *)
(* at the complex embeddings.                                                *)

let A1D_INCL_EMBEDDING = prove
 (`!(k:A ring) w c.
     arch_gl_incl_at k w c =
     arch_gl_embedding k (ring_matrix_map FST (arch_gl_incl_at k w c))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
  REWRITE_TAC[arch_gl_embedding; arch_gl_incl_at; ring_matrix_map] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; FST]);;

let A1D_INCL_PART_IN_GL = prove
 (`!(k:A ring) w m.
     number_field k /\ real_infinite_places k = {} /\
     w IN infinite_places k /\ complex_row_isometry m
     ==> ring_matrix_map FST (arch_gl_incl_at k w m) IN
         group_carrier(general_linear_group(infinite_adele_ring k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(MATCH_MP GROUP_FRAME_CLAUSES
   (ISPEC `k:A ring` ADELE_GL2_GROUP_FRAME_EMBEDDINGS)) THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC A1D_ARCH_GL_INCL_AT_UNITARY_IN_GL THEN ASM_REWRITE_TAC[]);;

let A1D_INCL_EVAL = prove
 (`!(k:A ring) w (c:complex^2^2) s.
     s IN complex_embeddings k
     ==> ring_matrix_map (\u:(A->complex)->complex. u s)
           (ring_matrix_map FST (arch_gl_incl_at k w c)) =
         if s = infinite_place_embedding k w then c
         else if s = RESTRICTION (ring_carrier k)
                       (cnj o infinite_place_embedding k w)
         then ring_matrix_map cnj c
         else ring_matrix_1 complex_ring`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
  REWRITE_TAC[ring_matrix_map; arch_gl_incl_at] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; FST] THEN
  ASM_SIMP_TAC[RESTRICTION] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RING_MATRIX_1_COMPONENT;
           COMPLEX_RING_CLAUSES]);;

(* Invariance under the embeddings of the matrices of infinite adeles with   *)
(* unitary components.                                                       *)

let A1D_UNITARY_PART_INVARIANT = prove
 (`!(k:A ring) (f:a1d_gl->complex) (y:a1d_inf) x.
     number_field k /\ real_infinite_places k = {} /\
     (!w m x. w IN infinite_places k /\ complex_row_isometry m /\
              x IN group_carrier(general_linear_group(adele_ring k))
              ==> f(ring_matrix_mul (adele_ring k) x
                     (arch_gl_incl_at k w m)) = f x) /\
     y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!w. w IN infinite_places k
          ==> complex_row_isometry
                (ring_matrix_map
                  (\u:(A->complex)->complex. u (infinite_place_embedding k w))
                  y)) /\
     x IN group_carrier(general_linear_group(adele_ring k))
     ==> f(ring_matrix_mul (adele_ring k) x (arch_gl_embedding k y)) = f x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i cs) [0;1;3;5]) THEN
    LABEL_TAC "inv" (el 2 cs) THEN LABEL_TAC "uni" (el 4 cs)) THEN
  SUBGOAL_THEN
   `!t. FINITE t
        ==> t SUBSET infinite_places (k:A ring)
            ==> ?z:a1d_inf.
                  z IN group_carrier
                        (general_linear_group(infinite_adele_ring k)) /\
                  (!q. q IN group_carrier
                             (general_linear_group(adele_ring k))
                       ==> (f:a1d_gl->complex)
                           (ring_matrix_mul (adele_ring k) q
                              (arch_gl_embedding k z)) = f q) /\
                  (!w. w IN infinite_places k
                       ==> ring_matrix_map
                             (\u:(A->complex)->complex.
                                 u (infinite_place_embedding k w)) z =
                           if w IN t
                           then ring_matrix_map
                                  (\u:(A->complex)->complex.
                                      u (infinite_place_embedding k w))
                                  (y:a1d_inf)
                           else ring_matrix_1 complex_ring)`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [(* the empty set: the identity matrix *)
      REWRITE_TAC[EMPTY_SUBSET; NOT_IN_EMPTY] THEN
      EXISTS_TAC `ring_matrix_1 (infinite_adele_ring (k:A ring)):a1d_inf` THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[GSYM(el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)); GROUP_ID];
        X_GEN_TAC `q:a1d_gl` THEN
        REWRITE_TAC[A1D_ARCH_EMBEDDING_HOM; IN_GENERAL_LINEAR_GROUP] THEN
        SIMP_TAC[RING_MATRIX_MUL_RID];
        X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_MATRIX_MAP_1 THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_INFINITE_ADELE_EVAL THEN
        ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDING]];
      ALL_TAC] THEN
    (* one more place w0: multiply by the infinite part of the inclusion *)
    MAP_EVERY X_GEN_TAC [`w0:A->real`; `t:(A->real)->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    STRIP_TAC THEN
    REMOVE_THEN "ih" MP_TAC THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:a1d_inf`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "zinv") (LABEL_TAC "zval")))) THEN
    USE_THEN "uni" (MP_TAC o SPEC `w0:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    ABBREV_TAC
     `c0:complex^2^2 =
      ring_matrix_map
        (\u:(A->complex)->complex. u (infinite_place_embedding (k:A ring) w0))
        (y:a1d_inf)` THEN
    MP_TAC(ISPECL [`k:A ring`; `w0:A->real`; `c0:complex^2^2`]
      A1D_INCL_PART_IN_GL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `jm:a1d_inf = ring_matrix_map FST (arch_gl_incl_at (k:A ring) w0 c0)` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `arch_gl_embedding (k:A ring) (z:a1d_inf) IN
      group_carrier(general_linear_group(adele_ring k)) /\
      arch_gl_embedding k (jm:a1d_inf) IN
      group_carrier(general_linear_group(adele_ring k))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[A1D_ARCH_EMBEDDING_HOM]; ALL_TAC] THEN
    EXISTS_TAC
     `ring_matrix_mul (infinite_adele_ring (k:A ring)) (z:a1d_inf)
        (jm:a1d_inf)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP];
      X_GEN_TAC `q:a1d_gl` THEN DISCH_TAC THEN
      MP_TAC(ISPEC `k:A ring` A1D_ARCH_EMBEDDING_HOM) THEN
      DISCH_THEN(MP_TAC o SPECL [`z:a1d_inf`; `jm:a1d_inf`] o
        CONJUNCT2 o CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       [`adele_ring (k:A ring)`; `q:a1d_gl`;
        `arch_gl_embedding (k:A ring) (z:a1d_inf)`;
        `arch_gl_embedding (k:A ring) (jm:a1d_inf)`]
       GENERAL_LINEAR_GROUP_MUL_ASSOC) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN
       `arch_gl_embedding (k:A ring) (jm:a1d_inf) = arch_gl_incl_at k w0 c0`
      SUBST1_TAC THENL
       [EXPAND_TAC "jm" THEN MATCH_ACCEPT_TAC(GSYM A1D_INCL_EMBEDDING);
        ALL_TAC] THEN
      USE_THEN "inv" (MP_TAC o SPECL
       [`w0:A->real`; `c0:complex^2^2`;
        `ring_matrix_mul (adele_ring (k:A ring)) (q:a1d_gl)
           (arch_gl_embedding k (z:a1d_inf))`]) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP];
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "zinv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->real`] INFINITE_PLACE_EMBEDDING) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL
     [`infinite_adele_ring (k:A ring)`; `complex_ring`;
      `\u:(A->complex)->complex. u (infinite_place_embedding (k:A ring) w)`;
      `z:a1d_inf`; `jm:a1d_inf`] RING_MATRIX_MAP_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_EVAL] THEN
      MAP_EVERY UNDISCH_TAC
       [`(z:a1d_inf) IN
         group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`;
        `(jm:a1d_inf) IN
         group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`]
      THEN SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
      DISCH_THEN SUBST1_TAC] THEN
    REMOVE_THEN "zval" (MP_TAC o SPEC `w:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w0:A->real`; `c0:complex^2^2`;
      `infinite_place_embedding (k:A ring) w`] A1D_INCL_EVAL) THEN
    A1D_FOLD "jm" THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_CASES_TAC `w:A->real = w0` THENL
     [ASM_REWRITE_TAC[IN_INSERT] THEN
      MATCH_MP_TAC RING_MATRIX_MUL_LID THEN
      REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV];
      MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `w0:A->real`]
        INFINITE_PLACE_EMBEDDING_NE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[IN_INSERT] THEN
      MATCH_MP_TAC RING_MATRIX_MUL_RID THEN
      REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]];
    ALL_TAC] THEN
  (* all places: the matrix is y *)
  DISCH_THEN(MP_TAC o SPEC `infinite_places (k:A ring)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_INFINITE_PLACES THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:a1d_inf`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "zinv") (LABEL_TAC "zval")))) THEN
  SUBGOAL_THEN `(y:a1d_inf) = z` SUBST1_TAC THENL
   [MATCH_MP_TAC INFINITE_ADELE_MATRIX_EQ_PLACES THEN
    EXISTS_TAC `k:A ring` THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `(y:a1d_inf) IN
        group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
      THEN SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
      UNDISCH_TAC
       `(z:a1d_inf) IN
        group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
      THEN SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
      X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
      REMOVE_THEN "zval" (MP_TAC o SPEC `w:A->real`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[]];
    USE_THEN "zinv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Third part: the embedding of GL2 of the infinite adeles is continuous;    *)
(* the pure tensors of the bumps: accepted factors, continuous with compact  *)
(* support, with values >= 0, equal to 1 where all components have a small   *)
(* gauge and to 0 where one component has a large gauge.                     *)
(* ------------------------------------------------------------------------- *)

(* As STF_CONTINUOUS_FINITE_GL_EMBEDDING of FLT/cbd_stf_testfn.ml.           *)

let A1D_CONTINUOUS_ARCH_GL_EMBEDDING = prove
 (`!k:A ring.
     number_field k
     ==> continuous_map
           (general_linear_topology (infinite_adele_ring k)
              (infinite_adele_topology k),
            general_linear_topology (adele_ring k) (adele_topology k))
           (arch_gl_embedding k:a1d_inf->a1d_gl)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (k:A ring)`;
    `finite_adele_ring(ring_of_integers (k:A ring))`;
    `infinite_adele_topology (k:A ring)`;
    `finite_adele_topology(ring_of_integers (k:A ring))`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(a1d_inf)topology`;
    `\a:a1d_inf. a`;
    `\a:a1d_inf.
        (ring_matrix_1 (finite_adele_ring(ring_of_integers (k:A ring)))
         :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`]
   CONTINUOUS_MAP_GENERAL_LINEAR_PROD_RING_PAIR) THEN
  REWRITE_TAC[GSYM adele_ring; GSYM adele_topology; CONTINUOUS_MAP_ID;
              CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MESON_TAC[TOPOLOGICAL_RING_INFINITE_ADELE_RING; topological_ring];
      ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS];
      DISJ2_TAC THEN
      REWRITE_TAC[GSYM(el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)); GROUP_ID]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; arch_gl_embedding] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_1]);;

(* Preimages of a half plane and of a disc under a continuous complex        *)
(* function.                                                                 *)

let A1D_OPEN_IN_RE_POS = prove
 (`!(top:B topology) (q:B->complex).
     continuous_map (top,euclidean) q
     ==> open_in top {x | x IN topspace top /\ &0 < Re(q x)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`q:B->complex`; `top:B topology`; `euclidean:(complex)topology`;
    `{z:complex | Re z > &0}`] OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_REWRITE_TAC[GSYM OPEN_IN; OPEN_HALFSPACE_RE_GT] THEN
  REWRITE_TAC[IN_ELIM_THM; real_gt]);;

let A1D_OPEN_IN_NORM_LT = prove
 (`!(top:B topology) (q:B->complex) e.
     continuous_map (top,euclidean) q
     ==> open_in top {x | x IN topspace top /\ norm(q x) < e}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`q:B->complex`; `top:B topology`; `euclidean:(complex)topology`;
    `ball(vec 0:complex,e)`] OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_REWRITE_TAC[GSYM OPEN_IN; OPEN_BALL] THEN
  REWRITE_TAC[IN_BALL_0]);;

(* The pure tensor of a smooth function of compact support on GL2(C) that is *)
(* invariant under U(2) on both sides (the same at every place) is accepted, *)
(* continuous, and vanishes off a compact set.                               *)

let A1D_TENSOR_ACCEPTED = prove
 (`!(k:A ring) (b:complex^2^2->complex).
     number_field k /\ real_infinite_places k = {} /\
     smooth_compact_gl2c b /\ cbd_real_u2_bi_invariant b
     ==> cbd_arch_pure_tensor k (\w:A->real. b) IN cbd_arch_accepted k /\
         cbd_arch_pure_tensor k (\w:A->real. b) IN
         cbd_arch_algebra k (cbd_ktypes k) /\
         continuous_map
           (general_linear_topology (infinite_adele_ring k)
              (infinite_adele_topology k),euclidean)
           (cbd_arch_pure_tensor k (\w:A->real. b)) /\
         ?c. compact_in
               (general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k)) c /\
             !y. y IN group_carrier
                        (general_linear_group(infinite_adele_ring k)) /\
                 ~(y IN c)
                 ==> cbd_arch_pure_tensor k (\w:A->real. b) y = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `\w:A->real. (b:complex^2^2->complex)`]
    LS_ARCH_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [DISJ2_TAC THEN REWRITE_TAC[cbd_arch_tensors; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`1`; `\(j:num) (w:A->real). (b:complex^2^2->complex)`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `{j:num | j < 1} = {0}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[VSUM_SING; ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC IS_ARCH_TEST_FACTOR_CONTINUOUS_COMPACT_SUPPORT THEN
  MATCH_MP_TAC STF_ARCH_ALGEBRA_TEST_FACTOR THEN
  EXISTS_TAC `cbd_ktypes (k:A ring)` THEN ASM_REWRITE_TAC[]);;

(* The value of the pure tensor of a real function.                          *)

let A1D_TENSOR_VALUE = prove
 (`!(k:A ring) (r:complex^2^2->real) (y:a1d_inf).
     y IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_arch_pure_tensor k (\w:A->real. \m. Cx(r m)) y =
         Cx(product (infinite_places k)
              (\w. r (ring_matrix_map
                        (\u:(A->complex)->complex.
                            u (infinite_place_embedding k w)) y)))`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[cbd_arch_pure_tensor; INFINITE_ADELE_MATRIX_LAMBDA_EVAL;
                  CX_PRODUCT_GEN]);;

(* The gauge and the tensors.                                                *)

let A1D_TENSORS = prove
 (`!k:A ring.
     number_field k /\ real_infinite_places k = {}
     ==> ?(ee:complex^2^2->real) (tn:num->a1d_inf->complex).
           (!m. &0 <= ee m) /\
           (!m. ee m = &0 <=> complex_row_isometry m) /\
           (!n. tn n IN cbd_arch_accepted k /\
                tn n IN cbd_arch_algebra k (cbd_ktypes k) /\
                continuous_map
                  (general_linear_topology (infinite_adele_ring k)
                     (infinite_adele_topology k),euclidean) (tn n) /\
                ?c. compact_in
                      (general_linear_topology (infinite_adele_ring k)
                         (infinite_adele_topology k)) c /\
                    !y. y IN group_carrier
                               (general_linear_group(infinite_adele_ring k)) /\
                        ~(y IN c)
                        ==> tn n y = Cx(&0)) /\
           (!n y. y IN group_carrier
                         (general_linear_group(infinite_adele_ring k))
                  ==> ?t. &0 <= t /\ tn n y = Cx t) /\
           (!n y. y IN group_carrier
                         (general_linear_group(infinite_adele_ring k)) /\
                  (!w. w IN infinite_places k
                       ==> &(n + 4) *
                           ee (ring_matrix_map
                                (\u:(A->complex)->complex.
                                    u (infinite_place_embedding k w)) y) <=
                           &1)
                  ==> tn n y = Cx(&1)) /\
           (!n y w. y IN group_carrier
                           (general_linear_group(infinite_adele_ring k)) /\
                    w IN infinite_places k /\
                    &2 <= &(n + 4) *
                          ee (ring_matrix_map
                               (\u:(A->complex)->complex.
                                   u (infinite_place_embedding k w)) y)
                    ==> tn n y = Cx(&0))`,
  GEN_TAC THEN STRIP_TAC THEN
  X_CHOOSE_THEN `ee:complex^2^2->real`
   (X_CHOOSE_THEN `br:num->complex^2^2->real`
     (fun th ->
        let cs = CONJUNCTS th in
        LABEL_TAC "eepos" (el 0 cs) THEN LABEL_TAC "eezero" (el 1 cs) THEN
        LABEL_TAC "brcls" (el 2 cs) THEN LABEL_TAC "brpos" (el 3 cs) THEN
        LABEL_TAC "brone" (el 4 cs) THEN LABEL_TAC "brzer" (el 5 cs)))
   A1D_BUMPS THEN
  EXISTS_TAC `ee:complex^2^2->real` THEN
  EXISTS_TAC
   `\n:num. cbd_arch_pure_tensor (k:A ring)
              (\w:A->real. \m:complex^2^2.
                  Cx((br:num->complex^2^2->real) n m))` THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL [USE_THEN "eepos" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "eezero" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL
     [`k:A ring`; `\m:complex^2^2. Cx((br:num->complex^2^2->real) n m)`]
     A1D_TENSOR_ACCEPTED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n:num`; `y:a1d_inf`] THEN DISCH_TAC THEN
    EXISTS_TAC
     `product (infinite_places (k:A ring))
        (\w. (br:num->complex^2^2->real) n
               (ring_matrix_map
                 (\u:(A->complex)->complex. u (infinite_place_embedding k w))
                 (y:a1d_inf)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_POS_LE THEN
      ASM_SIMP_TAC[FINITE_INFINITE_PLACES];
      MP_TAC(ISPECL
       [`k:A ring`; `(br:num->complex^2^2->real) n`; `y:a1d_inf`]
       A1D_TENSOR_VALUE) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n:num`; `y:a1d_inf`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "small")) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(br:num->complex^2^2->real) n`; `y:a1d_inf`]
     A1D_TENSOR_VALUE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[CX_INJ] THEN MATCH_MP_TAC PRODUCT_EQ_1 THEN
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "brone" MATCH_MP_TAC THEN
    USE_THEN "small" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `y:a1d_inf`; `w:A->real`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(br:num->complex^2^2->real) n`; `y:a1d_inf`]
   A1D_TENSOR_VALUE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[CX_INJ] THEN
  ASM_SIMP_TAC[PRODUCT_EQ_0; FINITE_INFINITE_PLACES] THEN
  EXISTS_TAC `w:A->real` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "brzer" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Fourth part: the support of a tensor of small bumps lies in the set where *)
(* a continuous function that is positive on the zero set of the gauge has   *)
(* positive real part (compactness: the support of the first tensor is       *)
(* covered by that open set and the open sets where the n-th tensor is       *)
(* smaller than 1/2), and the theorem.                                       *)
(* ------------------------------------------------------------------------- *)

let A1D_SPHERICAL_SUPPORT = prove
 (`!(k:A ring) (ee:complex^2^2->real) (tn:num->a1d_inf->complex)
    (q:a1d_inf->complex).
     (!m. &0 <= ee m) /\
     (!n. continuous_map
            (general_linear_topology (infinite_adele_ring k)
               (infinite_adele_topology k),euclidean) (tn n)) /\
     (?c. compact_in
            (general_linear_topology (infinite_adele_ring k)
               (infinite_adele_topology k)) c /\
          !y. y IN group_carrier
                     (general_linear_group(infinite_adele_ring k)) /\
              ~(y IN c)
              ==> tn 0 y = Cx(&0)) /\
     (!n y. y IN group_carrier
                   (general_linear_group(infinite_adele_ring k)) /\
            (!w. w IN infinite_places k
                 ==> &(n + 4) *
                     ee (ring_matrix_map
                          (\u:(A->complex)->complex.
                              u (infinite_place_embedding k w)) y) <=
                     &1)
            ==> tn n y = Cx(&1)) /\
     (!n y w. y IN group_carrier
                     (general_linear_group(infinite_adele_ring k)) /\
              w IN infinite_places k /\
              &2 <= &(n + 4) *
                    ee (ring_matrix_map
                         (\u:(A->complex)->complex.
                             u (infinite_place_embedding k w)) y)
              ==> tn n y = Cx(&0)) /\
     continuous_map
       (general_linear_topology (infinite_adele_ring k)
          (infinite_adele_topology k),euclidean) q /\
     (!y. y IN group_carrier
                 (general_linear_group(infinite_adele_ring k)) /\
          (!w. w IN infinite_places k
               ==> ee (ring_matrix_map
                        (\u:(A->complex)->complex.
                            u (infinite_place_embedding k w)) y) = &0)
          ==> &0 < Re(q y))
     ==> ?M. !y. y IN group_carrier
                        (general_linear_group(infinite_adele_ring k)) /\
                 ~(tn M y = Cx(&0))
                 ==> &0 < Re(q y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "eepos" (el 0 cs) THEN LABEL_TAC "tcont" (el 1 cs) THEN
    X_CHOOSE_THEN `cs:a1d_inf->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c00")) (el 2 cs) THEN
    LABEL_TAC "tone" (el 3 cs) THEN LABEL_TAC "tzer" (el 4 cs) THEN
    LABEL_TAC "qc" (el 5 cs) THEN LABEL_TAC "qpos" (el 6 cs)) THEN
  MP_TAC(ISPECL
   [`general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(a1d_inf)topology`;
    `cs:a1d_inf->bool`;
    `{y:a1d_inf |
        y IN topspace(general_linear_topology (infinite_adele_ring (k:A ring))
                        (infinite_adele_topology k)) /\
        &0 < Re((q:a1d_inf->complex) y)}`;
    `\n:num.
       {y:a1d_inf |
          y IN topspace(general_linear_topology
                          (infinite_adele_ring (k:A ring))
                          (infinite_adele_topology k)) /\
          norm((tn:num->a1d_inf->complex) n y) < &1 / &2}`]
   COMPACT_IN_OPEN_SEQUENCE_COVER) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_topology (infinite_adele_ring (k:A ring))
           (infinite_adele_topology k):(a1d_inf)topology`;
        `q:a1d_inf->complex`] A1D_OPEN_IN_RE_POS) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL
       [`general_linear_topology (infinite_adele_ring (k:A ring))
           (infinite_adele_topology k):(a1d_inf)topology`;
        `(tn:num->a1d_inf->complex) n`; `&1 / &2`] A1D_OPEN_IN_NORM_LT) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    (* the cover *)
    REWRITE_TAC[SUBSET; IN_UNION; IN_UNIONS; EXISTS_IN_IMAGE; IN_UNIV;
                IN_ELIM_THM; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    X_GEN_TAC `y:a1d_inf` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(y:a1d_inf) IN
      group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_topology (infinite_adele_ring (k:A ring))
           (infinite_adele_topology k):(a1d_inf)topology`;
        `cs:a1d_inf->bool`] COMPACT_IN_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `?n. norm((tn:num->a1d_inf->complex) n y) < &1 / &2` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "qpos" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(&0 < x) ==> x = &0`) THEN
    CONJ_TAC THENL [USE_THEN "eepos" MATCH_ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(SPEC
     `(ee:complex^2^2->real)
      (ring_matrix_map
        (\u:(A->complex)->complex. u (infinite_place_embedding (k:A ring) w))
        (y:a1d_inf))` REAL_ARCH) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `&2`) THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (LABEL_TAC "arch")) THEN
    USE_THEN "tzer" (MP_TAC o SPECL [`n:num`; `y:a1d_inf`; `w:A->real`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`&n`; `&(n + 4)`;
        `(ee:complex^2^2->real)
         (ring_matrix_map
           (\u:(A->complex)->complex.
               u (infinite_place_embedding (k:A ring) w))
           (y:a1d_inf))`] REAL_LE_RMUL) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LE; LE_ADD] THEN
        USE_THEN "eepos" MATCH_ACCEPT_TAC;
        USE_THEN "arch" MP_TAC THEN REAL_ARITH_TAC];
      DISCH_TAC] THEN
    UNDISCH_TAC `~(?n. norm((tn:num->a1d_inf->complex) n y) < &1 / &2)` THEN
    REWRITE_TAC[] THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (LABEL_TAC "cov")) THEN
  EXISTS_TAC `2 * N + 4` THEN X_GEN_TAC `y:a1d_inf` THEN STRIP_TAC THEN
  (* all components have a small gauge *)
  SUBGOAL_THEN
   `!w. w IN infinite_places (k:A ring)
        ==> &((2 * N + 4) + 4) *
            (ee:complex^2^2->real)
            (ring_matrix_map
              (\u:(A->complex)->complex. u (infinite_place_embedding k w))
              (y:a1d_inf)) < &2`
  (LABEL_TAC "sm") THENL
   [X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    USE_THEN "tzer" (MP_TAC o SPECL
     [`2 * N + 4`; `y:a1d_inf`; `w:A->real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* so the first tensors are 1 at y *)
  SUBGOAL_THEN
   `!n. n <= N ==> (tn:num->a1d_inf->complex) n y = Cx(&1)`
  (LABEL_TAC "ones") THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "tone" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    USE_THEN "sm" (MP_TAC o SPEC `w:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`&2 * &(n + 4)`; `&((2 * N + 4) + 4)`;
      `(ee:complex^2^2->real)
       (ring_matrix_map
         (\u:(A->complex)->complex. u (infinite_place_embedding (k:A ring) w))
         (y:a1d_inf))`] REAL_LE_RMUL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
        UNDISCH_TAC `(n:num) <= N` THEN ARITH_TAC;
        USE_THEN "eepos" MATCH_ACCEPT_TAC];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* y lies in the compact set *)
  SUBGOAL_THEN `(y:a1d_inf) IN cs` ASSUME_TAC THENL
   [ASM_CASES_TAC `(y:a1d_inf) IN cs` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "c00" (MP_TAC o SPEC `y:a1d_inf`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "ones" (MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[LE_0] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CX_INJ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "cov" MP_TAC THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM;
              TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(MP_TAC o SPEC `y:a1d_inf`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC
   (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
  USE_THEN "ones" (MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  UNDISCH_TAC `norm((tn:num->a1d_inf->complex) n y) < &1 / &2` THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC);;

let CBD_SPHERICAL_OF_UNITARY_INVARIANT = prove
 (`!(k:A ring) alpha beta s0 xc U s ev chi chv (f:a1d_gl->complex).
     number_field k /\ real_infinite_places k = {} /\
     is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ cbd_level k s U /\
     f IN cbd_class_space k s0 xc U s (cbd_ktypes k) (ev,chi,chv) /\
     ~(f = (\x. Cx(&0))) /\
     (!w m x. w IN infinite_places k /\ complex_row_isometry m /\
              x IN group_carrier(general_linear_group(adele_ring k))
              ==> f(ring_matrix_mul (adele_ring k) x
                     (arch_gl_incl_at k w m)) = f x)
     ==> cbd_table_spherical k (cbd_ktypes k) (ev,chi,chv)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i cs) [0;1]) THEN
    LABEL_TAC "inv" (el 7 cs) THEN
    X_CHOOSE_TAC `x0:a1d_gl`
      (REWRITE_RULE[FUN_EQ_THM; NOT_FORALL_THM] (el 6 cs)) THEN
    MP_TAC(MATCH_MP STF_CLASS_SPACE_MEMBER (el 5 cs))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "off") (LABEL_TAC "alg"))) THEN
  (* the point x0 lies in GL2 of the adeles *)
  SUBGOAL_THEN
   `(x0:a1d_gl) IN group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [ASM_CASES_TAC
     `(x0:a1d_gl) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "off" (MP_TAC o SPEC `x0:a1d_gl`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the gauge and the tensors *)
  MP_TAC(ISPEC `k:A ring` A1D_TENSORS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ee:complex^2^2->real`
   (X_CHOOSE_THEN `tn:num->a1d_inf->complex`
     (fun th ->
        let cs = CONJUNCTS th in
        LABEL_TAC "eepos" (el 0 cs) THEN LABEL_TAC "eezero" (el 1 cs) THEN
        LABEL_TAC "tacc" (el 2 cs) THEN LABEL_TAC "tpos" (el 3 cs) THEN
        LABEL_TAC "tone" (el 4 cs) THEN LABEL_TAC "tzer" (el 5 cs)))) THEN
  (* the function y |-> f(x0 * y) / f x0 is continuous *)
  SUBGOAL_THEN
   `continuous_map
      (general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k),euclidean)
      (\y:a1d_inf.
          inv((f:a1d_gl->complex) x0) *
          f(ring_matrix_mul (adele_ring k) x0 (arch_gl_embedding k y)))`
  (LABEL_TAC "psic") THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_LMUL THEN
    SUBGOAL_THEN
     `(\y:a1d_inf.
          (f:a1d_gl->complex)
          (ring_matrix_mul (adele_ring (k:A ring)) x0
             (arch_gl_embedding k y))) =
      (\q:a1d_gl. f(ring_matrix_mul (adele_ring k) x0 q)) o
      arch_gl_embedding k`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (k:A ring))
        (adele_topology k):(a1d_gl)topology` THEN
    ASM_SIMP_TAC[A1D_CONTINUOUS_ARCH_GL_EMBEDDING] THEN
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring (k:A ring)):(a1d_gl)group`;
      `general_linear_topology (adele_ring (k:A ring))
         (adele_topology k):(a1d_gl)topology`;
      `euclidean:(complex)topology`; `f:a1d_gl->complex`; `x0:a1d_gl`]
     CONTINUOUS_MAP_GROUP_TRANSLATES_COMPOSE) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_GL2_ADELE_RING] THEN
    REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* it is 1 where all components are row isometries *)
  SUBGOAL_THEN
   `!y:a1d_inf.
       y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
       (!w. w IN infinite_places (k:A ring)
            ==> complex_row_isometry
                  (ring_matrix_map
                    (\u:(A->complex)->complex.
                        u (infinite_place_embedding k w)) y))
       ==> inv((f:a1d_gl->complex) x0) *
           f(ring_matrix_mul (adele_ring k) x0 (arch_gl_embedding k y)) =
           Cx(&1)`
  (LABEL_TAC "psi1") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `f:a1d_gl->complex`; `y:a1d_inf`; `x0:a1d_gl`]
     A1D_UNITARY_PART_INVARIANT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC COMPLEX_MUL_LINV THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the identity matrix *)
  SUBGOAL_THEN
   `(ring_matrix_1 (infinite_adele_ring (k:A ring)):a1d_inf) IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  (LABEL_TAC "id1") THENL
   [REWRITE_TAC[GSYM(el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)); GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN infinite_places (k:A ring)
        ==> ring_matrix_map
              (\u:(A->complex)->complex. u (infinite_place_embedding k w))
              (ring_matrix_1 (infinite_adele_ring k):a1d_inf) =
            ring_matrix_1 complex_ring`
  (LABEL_TAC "id2") THENL
   [X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_MATRIX_MAP_1 THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INFINITE_ADELE_EVAL THEN
    ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `inv((f:a1d_gl->complex) x0) *
    f(ring_matrix_mul (adele_ring (k:A ring)) x0
        (arch_gl_embedding k
           (ring_matrix_1 (infinite_adele_ring k):a1d_inf))) = Cx(&1)`
  (LABEL_TAC "idpsi") THENL
   [USE_THEN "psi1" MATCH_MP_TAC THEN
    CONJ_TAC THENL [USE_THEN "id1" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    USE_THEN "id2" (MP_TAC o SPEC `w:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    ACCEPT_TAC COMPLEX_ROW_ISOMETRY_1;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (tn:num->a1d_inf->complex) n
        (ring_matrix_1 (infinite_adele_ring (k:A ring)):a1d_inf) = Cx(&1)`
  (LABEL_TAC "idtn") THENL
   [X_GEN_TAC `n:num` THEN USE_THEN "tone" MATCH_MP_TAC THEN
    CONJ_TAC THENL [USE_THEN "id1" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    USE_THEN "id2" (MP_TAC o SPEC `w:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `(ee:complex^2^2->real) (ring_matrix_1 complex_ring) = &0`
    SUBST1_TAC THENL
     [USE_THEN "eezero" (fun th ->
        REWRITE_TAC[th; COMPLEX_ROW_ISOMETRY_1]);
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* a tensor whose support lies where the real part is positive *)
  MP_TAC(ISPECL
   [`k:A ring`; `ee:complex^2^2->real`; `tn:num->a1d_inf->complex`;
    `\y:a1d_inf.
        inv((f:a1d_gl->complex) x0) *
        f(ring_matrix_mul (adele_ring (k:A ring)) x0
            (arch_gl_embedding k y))`] A1D_SPHERICAL_SUPPORT) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "eepos" ACCEPT_TAC;
      X_GEN_TAC `n:num` THEN USE_THEN "tacc" (MP_TAC o SPEC `n:num`) THEN
      SIMP_TAC[];
      USE_THEN "tacc" (MP_TAC o SPEC `0`) THEN SIMP_TAC[];
      USE_THEN "tone" ACCEPT_TAC;
      USE_THEN "tzer" ACCEPT_TAC;
      USE_THEN "psic" ACCEPT_TAC;
      X_GEN_TAC `y:a1d_inf` THEN
      USE_THEN "eezero" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
      USE_THEN "psi1" (MP_TAC o SPEC `y:a1d_inf`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[RE_CX; REAL_LT_01]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num` (LABEL_TAC "star")) THEN
  (* the table is not 0 at this tensor *)
  REWRITE_TAC[cbd_table_spherical] THEN
  EXISTS_TAC `(tn:num->a1d_inf->complex) M` THEN
  USE_THEN "tacc" (MP_TAC o SPEC `M:num`) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `cm:a1d_inf->bool`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cm0")))))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring (k:A ring)):(a1d_inf)group`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(a1d_inf)topology`;
    `arch_haar_gl2 (k:A ring)`;
    `\y:a1d_inf.
        (inv((f:a1d_gl->complex) x0) *
         f(ring_matrix_mul (adele_ring (k:A ring)) x0
             (arch_gl_embedding k y))) *
        (tn:num->a1d_inf->complex) M y`;
    `cm:a1d_inf->bool`;
    `ring_matrix_1 (infinite_adele_ring (k:A ring)):a1d_inf`]
   HAAR_MEASURE_INTEGRAL_RE_POS_NONZERO) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPEC `k:A ring` STF_HAAR_FUBINI) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      MP_TAC(ISPECL
       [`general_linear_topology (infinite_adele_ring (k:A ring))
           (infinite_adele_topology k):(a1d_inf)topology`;
        `\y:a1d_inf.
            inv((f:a1d_gl->complex) x0) *
            f(ring_matrix_mul (adele_ring (k:A ring)) x0
                (arch_gl_embedding k y))`;
        `(tn:num->a1d_inf->complex) M`] CONTINUOUS_MAP_COMPLEX_MUL) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `y:a1d_inf` THEN STRIP_TAC THEN
      USE_THEN "cm0" (MP_TAC o SPEC `y:a1d_inf`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO];
      X_GEN_TAC `y:a1d_inf` THEN DISCH_TAC THEN
      USE_THEN "tpos" (MP_TAC o SPECL [`M:num`; `y:a1d_inf`]) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[RE_MUL_CX] THEN
      ASM_CASES_TAC `t = &0` THENL
       [ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_LE_REFL]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN
      USE_THEN "star" MATCH_MP_TAC THEN ASM_REWRITE_TAC[CX_INJ];
      USE_THEN "id1" ACCEPT_TAC;
      ASM_REWRITE_TAC[COMPLEX_MUL_LID; RE_CX; REAL_LT_01]];
    ALL_TAC] THEN
  (* if the table were 0 there, the integral would be 0 *)
  MATCH_MP_TAC(TAUT `(c ==> b) ==> (~b ==> ~c)`) THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  USE_THEN "alg" (MP_TAC o SPEC `(tn:num->a1d_inf->complex) M`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `x0:a1d_gl`) THEN
  ASM_REWRITE_TAC[cbd_arch_conv] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]);;

(* ========================================================================= *)
(* A1_SEED: the main statement, derived from the four statements above and   *)
(* the statements G1_TOWER, G1_SEED_INVARIANT, ORB_DATA,                     *)
(* FIB_CONJUGATE_CHARACTER, FIB_CONJUGATE_TABLE, ANN_SPHERICAL. The three    *)
(* hypotheses of A1_SEED (the clauses of                                     *)
(* LT_DIHEDRAL_FORM) are not used. The invariance of the character under     *)
(* Gal(K6/K) is logic: the conjugate table (FIB_CONJUGATE_TABLE with sg the  *)
(* inverse of s) is cuspidal, spherical, with the Casimir eigenvalue 1/4,    *)
(* and ANN_SPHERICAL identifies the two characters.                          *)
(* ========================================================================= *)

(* The K-type of weight 0 is in the family (CBD_WEIGHT_TYPE_ZERO_IN_KTYPES   *)
(* of FLT/cbd_cmp_tables.ml, copied).                                        *)

let A1D_WEIGHT_TYPE_ZERO_IN_KTYPES = prove
 (`!(k:A ring). cbd_weight_type k (&0) IN cbd_ktypes k`,
  GEN_TAC THEN REWRITE_TAC[cbd_ktypes] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
  REWRITE_TAC[IN_INSERT]);;

let A1_SEED = prove
 (cbd_lt_statement
   `!N a b.
     hecke_eigensystem (K6f:A ring) (zsqrtd_ring(--(&2))) (N,a,b) /\
     agrees_away_from_finite K6f (N,a,b)
       (lt_lift_trace_seed (L:A ring) e (lt_quat_h L e)) /\
     (!t c u d1 d2.
         FINITE t /\
         t SUBSET group_carrier(general_linear_group(adele_ring K6f)) /\
         &0 < c /\ &0 < d1
         ==> arith_bounded_genuine_cusp_realizable K6f
               (production_pins K6f (siegel_union K6f t c u d1 d2))
               (eigensystem_map lt_iota (N,a,b)))
     ==> ?xc chv.
           hecke_character K6f xc /\ has_modulus K6f xc (&1) /\
           cbd_xi_positive K6f xc /\
           cbd_cuspidal K6f xc (cbd_ktypes K6f)
             (SEEDf,cbd_weight_type K6f (&0),chv) /\
           cbd_table_casimir K6f (cbd_ktypes K6f)
             (SEEDf,cbd_weight_type K6f (&0),chv) (Cx(&1 / &4)) /\
           cbd_table_spherical K6f (cbd_ktypes K6f)
             (SEEDf,cbd_weight_type K6f (&0),chv) /\
           !s. s IN group_carrier(galois_group (Kf:A ring,K6f) I)
               ==> (!z. ring_unit (adele_ring K6f) z
                        ==> xc(adele_transport (K6f,K6f) s z) = xc z) /\
                   cbd_table_invariant K6f s (cbd_ktypes K6f)
                     (SEEDf,cbd_weight_type K6f (&0),chv)`,
  MAP_EVERY X_GEN_TAC [`L:A ring`; `e:(A->A)->int^2^2`] THEN
  DISCH_THEN(LABEL_TAC "hyp") THEN REPEAT GEN_TAC THEN
  DISCH_THEN(K ALL_TAC) THEN
  A1D_LT G1_TOWER (fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN
    A1D_CHOOSE ["sg3"; "hq"; "sgq"] A1D_ASSUME (last cs)) THEN
  EVERY_ASSUM(fun th ->
    if a1d_is_app "cbd_cyclic_extension" th
    then STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [cbd_cyclic_extension] th)
    else ALL_TAC) THEN
  A1D_LT A1_SEED_CLASS_MEMBER
   (A1D_CHOOSE ["xc"; "U"; "s"; "chv"; "f"] (fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs; el 3 cs; el 5 cs] THEN
    LABEL_TAC "mem" (el 4 cs) THEN LABEL_TAC "u2" (el 6 cs))) THEN
  A1D_LT G1_SEED_INVARIANT (LABEL_TAC "seedinv") THEN
  A1D_LT A1_SEED_GALOIS_SUBGROUP (LABEL_TAC "galsub") THEN
  MP_TAC(ISPEC (a1d_f `K6f:A ring`) ORB_DATA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(A1D_CHOOSE ["alpha"; "beta"; "s0"; "nuz"; "omega"]
    (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_measure_data])) THEN
  W(fun gl -> let v = a1d_fv gl in
    let tK = a1d_f `Kf:A ring` and tK6 = a1d_f `K6f:A ring` in
    let tSEED =
      a1d_f `SEEDf:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`
    and wt0 = a1d_f `cbd_weight_type (K6f:A ring) (&0)`
    and kt6 = a1d_f `cbd_ktypes (K6f:A ring)` in
    (* modulus, positivity, invariance of the idele norm *)
    MP_TAC(ISPECL [tK; tK6; `I:A->A`; v "xc"]
      IDELE_NORM_HECKE_CHARACTER_FACTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xiinv"))) THEN
    (* the member on the slab domain of ORB_DATA *)
    USE_THEN "mem" (MP_TAC o SPECL [v "alpha"; v "beta"; v "s0"]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    (* cuspidal *)
    SUBGOAL_THEN
      (list_mk_comb(
         `cbd_cuspidal:A ring->
            (((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)->
            (((A->real)->complex^2^2->complex)->bool)->
            ((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
            ((A->real)->complex^2^2->complex)#
            ((((A->complex)->complex)^2^2->complex)->complex)->bool`,
         [tK6; v "xc"; kt6; mk_pair(tSEED,mk_pair(wt0,v "chv"))]))
    ASSUME_TAC THENL
     [REWRITE_TAC[cbd_cuspidal] THEN
      MAP_EVERY EXISTS_TAC [v "U"; v "s"] THEN ASM_REWRITE_TAC[] THEN
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
      EXISTS_TAC (v "f") THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "mem" MATCH_MP_TAC THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    (* spherical *)
    MP_TAC(ISPECL [tK6; v "alpha"; v "beta"; v "s0"; v "xc"; v "U"; v "s";
                   tSEED; wt0; v "chv"; v "f"]
      CBD_SPHERICAL_OF_UNITARY_INVARIANT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "u2" ACCEPT_TAC; DISCH_TAC] THEN
    MAP_EVERY EXISTS_TAC [v "xc"; v "chv"] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s':A->A` THEN DISCH_TAC THEN
    (* the inverse of s' *)
    SUBGOAL_THEN
      (mk_comb(mk_comb(
         `(IN):(A->A)->((A->A)->bool)->bool`,`inverse (s':A->A)`),
         a1d_f `group_carrier(galois_group (Kf:A ring,K6f:A ring) I)`))
    ASSUME_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_INVERSE THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
      (mk_conj(mk_comb(mk_comb(`ring_automorphism:A ring->(A->A)->bool`,tK6),
                       `s':A->A`),
        mk_conj(mk_comb(mk_comb(`ring_automorphism:A ring->(A->A)->bool`,tK6),
                        `inverse (s':A->A)`),
                `!x:A. (s':A->A)(inverse s' x) = x`)))
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM];
        ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM];
        ASM_SMT_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_INVERSES]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC
       `z:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      DISCH_TAC THEN USE_THEN "xiinv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    (* the seed as a triple *)
    MP_TAC(ISPEC tSEED PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `N6:A->bool` (X_CHOOSE_THEN
      `ab6:((A->bool)->complex)#((A->bool)->complex)` SUBST_ALL_TAC)) THEN
    MP_TAC(ISPEC `ab6:((A->bool)->complex)#((A->bool)->complex)`
      PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `a6:(A->bool)->complex` (X_CHOOSE_THEN
      `b6:(A->bool)->complex` SUBST_ALL_TAC)) THEN
    REWRITE_TAC[cbd_table_invariant] THEN CONJ_TAC THENL
     [USE_THEN "seedinv" (MP_TAC o SPECL
       [`s':A->A`; `N6:A->bool`; `a6:(A->bool)->complex`;
        `b6:(A->bool)->complex`]) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[] THEN USE_THEN "galsub" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    (* the character: the conjugate table and ANN_SPHERICAL *)
    W(fun gl ->
      let fct = BETA_RULE(ISPECL
        [tK6; `inverse (s':A->A)`; `s':A->A`; v "xc"; `N6:A->bool`;
         `a6:(A->bool)->complex`; `b6:(A->bool)->complex`; `&0:int`;
         v "chv"] FIB_CONJUGATE_TABLE) in
      let cusp3 = lhand(rand(concl fct)) in
      let tb3 = rand cusp3 in
      let xi3 = rand(rator(rator cusp3)) in
      let ev3 = fst(dest_pair tb3) in
      let ab3 = snd(dest_pair ev3) in
      let a3 = fst(dest_pair ab3) and b3 = snd(dest_pair ab3) in
      let ch3 = snd(dest_pair(snd(dest_pair tb3))) in
      MP_TAC fct THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[A1D_WEIGHT_TYPE_ZERO_IN_KTYPES]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 MP_TAC MP_TAC)) THEN
      DISCH_THEN(MP_TAC o SPEC `Cx(&1 / &4)`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
      MP_TAC(BETA_RULE(ISPECL [tK6; `inverse (s':A->A)`; v "xc"]
        FIB_CONJUGATE_CHARACTER)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
      MP_TAC(BETA_RULE(ISPECL
        [tK6; v "xc"; xi3; `N6:A->bool`; `a6:(A->bool)->complex`;
         `b6:(A->bool)->complex`; v "chv"; `N6:A->bool`; a3; b3; ch3;
         `Cx(&1 / &4)`] ANN_SPHERICAL)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        CONV_TAC SYM_CONV THEN USE_THEN "xiinv" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN ACCEPT_TAC])));;

(* ------------------------------------------------------------------------- *)
(* The end of the file: the abbreviations and the interface.                 *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "a1d_adele";;
remove_type_abbrev "a1d_gl";;
remove_type_abbrev "a1d_inf";;

the_interface := cbd_seed_class_saved_interface;;
type_invention_error := cbd_seed_class_saved_tie;;

