(* ========================================================================= *)
(* Langlands-Tunnell at 3, the descent of tables: the base change relation   *)
(* of tables transports the Casimir eigenvalue.                              *)
(*                                                                           *)
(*   D12_CASIMIR   Let l over k be a cyclic                                  *)
(*                 extension of number fields of prime degree, l without     *)
(*                 real places, of one of the two kinds of cbd_arch_kind     *)
(*                 (k without real places and l embedded in the infinite     *)
(*                 adeles of k; or k with one infinite place, real, and l of *)
(*                 degree 2). If a cuspidal table over k is in the base      *)
(*                 change relation with a cuspidal table over l that is      *)
(*                 spherical and has Casimir eigenvalue lam, then the table  *)
(*                 over k has Casimir eigenvalue lam.                        *)
(*                                                                           *)
(* The statements proved here outright:                                      *)
(*                                                                           *)
(*   INFINITE_PLACES_ABOVE_EXISTS   every infinite place                     *)
(*                 of a number field k has a place above it in a number      *)
(*                 field l over k (places_above of cuspspectral.ml): an      *)
(*                 embedding of k in the complex numbers extends to l, which *)
(*                 is algebraic over k.                                      *)
(*   CR_ARCH_PARTNER_CASIMIR   at the place C over R the named partner       *)
(*                 (cbd_real_arch_partner) of the cut-off left Casimir of an *)
(*                 element pa of the archimedean algebra of l is the cut-off *)
(*                 left Casimir of the partner of pa: the twin at the real   *)
(*                 place of the statement LS_K3_CASIMIR_ACCEPTED.            *)
(*                                                                           *)
(* and, from statements of other files:                                      *)
(*                                                                           *)
(*   D12_CASIMIR_ONE_FACTOR_COMPLEX, D12_CASIMIR_ONE_FACTOR_REAL   if ONE    *)
(*                 element fa0 of the archimedean algebra of k has ch fa0    *)
(*                 not 0 and ch(cut-off Casimir of fa0) = lam * ch fa0 at    *)
(*                 every infinite place, then the table has the Casimir      *)
(*                 eigenvalue lam (k without real places; k with one         *)
(*                 infinite place, real).                                    *)
(*   D12_CASIMIR   as above.                                                 *)
(*                                                                           *)
(* Method. CR_ARCH_PARTNER_CASIMIR: the partner is the sum of the two        *)
(* summands cbd_real_arch_bc k l v w kap m (m = 0, 1) at the one infinite    *)
(* place v of k, the one infinite place w of l (CR_ARCH_QUADRATIC_PLACES)    *)
(* and the chosen constant kap, of which nothing is used. Each summand reads *)
(* its argument at the points arch_inf_gl_incl_at l w c with det c not 0,    *)
(* which lie in GL2 of the infinite adeles of l (CR_ARCH_COORD_COMPLEX_      *)
(* FACTS), so the cut-off of the argument does not matter                    *)
(* (D3_REAL_ARCH_BC_CUTOFF); an element of the algebra of l is a test factor *)
(* (CRS_ALGEBRA_TEST_FACTOR of cbd_real_partner.ml), and for bi-invariant    *)
(* test factors the summands and their sum intertwine the left Casimir       *)
(* operators: the theorems CR_ARCH_BC_CASIMIR_SHIFT and                      *)
(* CR_ARCH_BC_CASIMIR_SHIFT_SUM of cbd_real_adelic.ml at lam = 0, j = 1      *)
(* (D3_REAL_ARCH_BC_LEFT_CASIMIR). Off GL2 of the infinite adeles of k both  *)
(* sides are 0.                                                              *)
(* D12_CASIMIR: the spherical table over l has an accepted factor pa0 with   *)
(* chl pa0 not 0; its named partner fa0 (LS_K3, CR_ARCH_PARTNER) has         *)
(* ch fa0 = c * chl pa0 not 0 by the relation of tables; at a place w above  *)
(* v the cut-off Casimir of pa0 is accepted (ANN_ARCH_CASIMIR_CUTOFF) and    *)
(* its partner is the cut-off Casimir of fa0 (LS_K3_CASIMIR_ACCEPTED,        *)
(* CR_ARCH_PARTNER_CASIMIR), so ch(cut-off Casimir of fa0) = lam * ch fa0.   *)
(* From the one factor fa0 to the whole algebra: on a nonzero member f of a  *)
(* class space (ORB_DATA gives a slab domain) the convolution with the       *)
(* cut-off Casimir of fa is a multiple of the convolution with fa by a       *)
(* constant that does not depend on fa: ANN_CLASS_SELBERG over k without     *)
(* real places; over k with one real place the Casimir operator of the group *)
(* applied to the convolution (CBD_CLASS_SPACE_ARCH_CONV_CASIMIR,            *)
(* ARCH_CASIMIR_REAL_CMUL of FLT/cbd_end_real.ml).                           *)
(*                                                                           *)
(* Loading. FLT/cbd_real_adelic.ml is loaded with the constant eta of the    *)
(* Fourier library hidden (files under it use eta as a variable). The loads  *)
(* run with type_invention_error off and the text of this file with it on;   *)
(* the numeral priorities are pinned after the loads and the interface is    *)
(* restored at the end.                                                      *)
(*                                                                           *)
(* The file uses CR_ARCH_PARTNER (FLT/cbd_real_partner.ml);                  *)
(* ANN_ARCH_CASIMIR_CUTOFF (FLT/cbd_ann_cutoff.ml); ANN_CLASS_SELBERG        *)
(* (FLT/cbd_ann_selberg.ml); LS_K3_CASIMIR_ACCEPTED                          *)
(* (FLT/cbd_split_arch_casimir.ml); LS_K3 (FLT/cbd_split_k3_join.ml);        *)
(* ORB_DATA (FLT/cbd_orb_characters.ml); CBD_CLASS_SPACE_ARCH_CONV_CASIMIR,  *)
(* ARCH_CASIMIR_REAL_CMUL (FLT/cbd_end_real.ml).                             *)
(* ========================================================================= *)

let cbd_descent_casimir_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
(* The place C over R in adelic form, with eta hidden.                       *)
hide_constant "eta";;
type_invention_error := false;;
needs "FLT/cbd_real_adelic.ml";;
unhide_constant "eta";;
(* The designated partner at the place C over R.                             *)
(* CRS_ALGEBRA_TEST_FACTOR, CR_ARCH_PARTNER.                                 *)
type_invention_error := false;;
needs "FLT/cbd_real_partner.ml";;
(* ANN_ARCH_CASIMIR_CUTOFF.                                                  *)
type_invention_error := false;;
needs "FLT/cbd_ann_cutoff.ml";;
(* ANN_CLASS_SELBERG.                                                        *)
type_invention_error := false;;
needs "FLT/cbd_ann_selberg.ml";;
(* The fibre integral at the split complex places (under LS_K3).             *)
type_invention_error := false;;
needs "FLT/cbd_split_arch.ml";;
(* LS_K3.                                                                    *)
type_invention_error := false;;
needs "FLT/cbd_split_k3_join.ml";;
(* CBD_CLASS_SPACE_ARCH_CONV_CASIMIR, ARCH_CASIMIR_REAL_CMUL.                *)
type_invention_error := false;;
needs "FLT/cbd_end_real.ml";;
(* ORB_DATA.                                                                 *)
type_invention_error := false;;
needs "FLT/cbd_orb_characters.ml";;
(* LS_K3_CASIMIR_ACCEPTED: the partner at the split complex places and the   *)
(* Casimir operator, on accepted factors.                                    *)
type_invention_error := false;;
needs "FLT/cbd_split_arch_casimir.ml";;
type_invention_error := true;;

let cbd_descent_casimir_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* Every infinite place of a number field k has a place above it in a number *)
(* field l over k. The place is the absolute value of an embedding of k in   *)
(* the complex numbers; l is finite, so algebraic, over k                    *)
(* (NUMBER_FIELD_TOWER_LAW), and the embedding extends to l                  *)
(* (RING_HOMOMORPHISM_EXTENSIONS_NONEMPTY). The tree has the statement for   *)
(* an algebraic extension, without places_above, as INFINITE_PLACE_ABOVE in  *)
(* FLT/sidele_cohomology.ml, which is not loaded by cuspspectral.ml;         *)
(* the proof below is that argument from library theorems alone.             *)

let INFINITE_PLACES_ABOVE_EXISTS = prove
 (`!(k:A ring) (l:B ring) h v.
   number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
   v IN infinite_places k
   ==> ?w. w IN places_above (k,l) h v`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[places_above; IN_ELIM_THM; infinite_places; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `ek:A->complex` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`h:A->B`; `ek:A->complex`; `k:A ring`; `l:B ring`;
                 `complex_ring`] RING_HOMOMORPHISM_EXTENSIONS_NONEMPTY) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
      ASM_MESON_TAC[NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
      UNDISCH_TAC `(ek:A->complex) IN complex_embeddings k` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM]];
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; ring_homomorphism_extensions;
                IN_ELIM_THM]] THEN
  DISCH_THEN(X_CHOOSE_THEN `el:B->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\x:B. norm((el:B->complex) x)` THEN ASM_SIMP_TAC[] THEN
  EXISTS_TAC `el:B->complex` THEN
  ASM_REWRITE_TAC[complex_embeddings; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Tools.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* The free variable of the goal with a given name.                          *)

let d3_fv ((asl,w):goal) (name:string) =
  try find (fun v -> fst(dest_var v) = name)
           (freesl (w :: map (concl o snd) asl))
  with Failure _ -> failwith ("d3_fv: no free variable "^name);;

(* Strip existential quantifiers, with the given names.                      *)

let rec D3_CHOOSE (names:string list) (ttac:thm_tactic) (th:thm) : tactic =
  match names with
    [] -> ttac th
  | n::rest -> let v = fst(dest_exists(concl th)) in
               X_CHOOSE_THEN (mk_var(n,type_of v)) (D3_CHOOSE rest ttac) th;;

(* Forward step: th is |- !x1 .. xn. P ==> Q; specialize to the terms given  *)
(* by f (from the names of free variables of the goal), prove P from the     *)
(* assumptions by rewriting, and pass |- Q on.                               *)

let D3_STEP (f:(string->term)->term list) (th:thm) (ttac:thm_tactic)
    : tactic =
  fun gl ->
    let th' = SPECL (f (d3_fv gl)) th in
    (SUBGOAL_THEN (lhand(concl th')) ASSUME_TAC THENL
      [ASM_REWRITE_TAC[] THEN NO_TAC;
       POP_ASSUM(fun pth -> ttac (MP th' pth))]) gl;;

(* Is a theorem an application of the constant c?                            *)

let d3_is_app (c:string) (th:thm) =
  try fst(dest_const(fst(strip_comb(concl th)))) = c
  with Failure _ -> false;;

(* ------------------------------------------------------------------------- *)
(* The members of a class space vanish off GL2 of the adeles, are right      *)
(* invariant under the level group and continuous.                           *)
(* ------------------------------------------------------------------------- *)

let D3_CLASS_SPACE_INVARIANT = prove
 (`!(k:A ring) d xc U s chis tb f.
     f IN cbd_class_space k d xc U s chis tb
     ==> (!y. ~(y IN group_carrier(general_linear_group(adele_ring k)))
              ==> f y = Cx(&0)) /\
         (!y x. y IN group_carrier(general_linear_group(adele_ring k)) /\
                x IN U
                ==> f(ring_matrix_mul (adele_ring k) y x) = f y) /\
         continuous_map
           (general_linear_topology (adele_ring k) (adele_topology k),
            euclidean) f`,
  REWRITE_TAC[FORALL_PAIR_THM; cbd_class_space; IN_ELIM_THM;
              production_pins_of; isotypic_cusp_form_at] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The partner at the place C over R and the left Casimir operator.          *)
(* ------------------------------------------------------------------------- *)

(* The summands of the base change read their argument on GL2 of the         *)
(* infinite adeles of l only: the points arch_inf_gl_incl_at l w c with      *)
(* det c not 0 lie in it.                                                    *)

let D3_REAL_ARCH_BC_CUTOFF = prove
 (`!(k:A ring) (l:B ring) (v:A->real) (w:B->real) (kap:real) (m:num)
    (f:((B->complex)->complex)^2^2->complex).
     number_field l /\ infinite_places l = {w} /\
     real_infinite_places l = {}
     ==> cbd_real_arch_bc k l v w kap m
           (\y. if y IN group_carrier
                         (general_linear_group(infinite_adele_ring l))
                then f y else Cx(&0)) =
         cbd_real_arch_bc k l v w kap m f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_real_arch_bc; FUN_EQ_THM] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `c:complex^2^2` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_COORD_COMPLEX_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `c:complex^2^2` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The two summands and their sum intertwine the left Casimir operators: the *)
(* theorems CR_ARCH_BC_CASIMIR_SHIFT and CR_ARCH_BC_CASIMIR_SHIFT_SUM of     *)
(* FLT/cbd_real_adelic.ml at lam = 0 and j = 1.                              *)

let D3_REAL_ARCH_BC_LEFT_CASIMIR = prove
 (`!(k:A ring) (l:B ring) (v:A->real) (w:B->real) (kap:real)
    (phia:((B->complex)->complex)^2^2->complex).
     number_field k /\ infinite_places k = {v} /\
     v IN real_infinite_places k /\
     number_field l /\ infinite_places l = {w} /\
     real_infinite_places l = {} /\
     is_arch_test_factor l phia /\ arch_bi_invariant l phia
     ==> (!(m:num) x.
            (m = 0 \/ m = 1) /\
            x IN group_carrier(general_linear_group(infinite_adele_ring k))
            ==> cbd_real_arch_bc k l v w kap m
                  (arch_left_casimir l w phia) x =
                arch_left_casimir k v
                  (cbd_real_arch_bc k l v w kap m phia) x) /\
         (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
              ==> arch_left_casimir k v
                    (\x. cbd_real_arch_bc k l v w kap 0 phia x +
                         cbd_real_arch_bc k l v w kap 1 phia x) x =
                  arch_left_casimir k v
                    (cbd_real_arch_bc k l v w kap 0 phia) x +
                  arch_left_casimir k v
                    (cbd_real_arch_bc k l v w kap 1 phia) x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `v:A->real`; `w:B->real`; `kap:real`;
      `Cx(&0)`; `SUC 0`; `phia:((B->complex)->complex)^2^2->complex`]
     CR_ARCH_BC_CASIMIR_SHIFT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CR_ADELIC_CASIMIR_SHIFT_CLAUSES; COMPLEX_MUL_LZERO;
                COMPLEX_SUB_RZERO; ETA_AX] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2);
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `v:A->real`; `w:B->real`; `kap:real`;
      `Cx(&0)`; `phia:((B->complex)->complex)^2^2->complex`]
     CR_ARCH_BC_CASIMIR_SHIFT_SUM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `SUC 0`) THEN
    REWRITE_TAC[CR_ADELIC_CASIMIR_SHIFT_CLAUSES; COMPLEX_MUL_LZERO;
                COMPLEX_SUB_RZERO; ETA_AX] THEN
    DISCH_THEN ACCEPT_TAC]);;

(* The named partner at the place C over R of the cut-off left Casimir of pa *)
(* is the cut-off left Casimir of the partner of pa (the twin of             *)
(* LS_K3_CASIMIR_ACCEPTED).                                                  *)
(* CRS_ALGEBRA_TEST_FACTOR is the theorem of FLT/cbd_real_partner.ml.        *)

let CR_ARCH_PARTNER_CASIMIR = prove
 (`!(k:A ring) (l:B ring) h sg pa v w.
   cbd_cyclic_extension (k,l) h sg /\
   infinite_places k = {v} /\ v IN real_infinite_places k /\
   extension_degree (k,l) h = 2 /\ real_infinite_places l = {} /\
   w IN infinite_places l /\
   pa IN cbd_arch_algebra l (cbd_ktypes l) /\ arch_bi_invariant l pa
   ==> cbd_real_arch_partner (k,l) h sg
         (\y. if y IN group_carrier
                       (general_linear_group(infinite_adele_ring l))
              then arch_left_casimir l w pa y else Cx(&0)) =
       (\x. if x IN group_carrier
                     (general_linear_group(infinite_adele_ring k))
            then arch_left_casimir k v
                   (cbd_real_arch_partner (k,l) h sg pa) x
            else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [cbd_cyclic_extension]) THEN
  (* the one infinite place of l, and pa is a test factor *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->real`; `w:B->real`]
    CR_ARCH_QUADRATIC_PLACES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`;
                 `pa:((B->complex)->complex)^2^2->complex`]
    CRS_ALGEBRA_TEST_FACTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the chosen places are v and w *)
  SUBGOAL_THEN
   `(@v':A->real. v' IN infinite_places (k:A ring)) = v /\
    (@w':B->real. w' IN infinite_places (l:B ring)) = w`
   (fun th -> REWRITE_TAC[cbd_real_arch_partner; th])
  THENL [ASM_REWRITE_TAC[IN_SING; SELECT_REFL]; ALL_TAC] THEN
  ABBREV_TAC `kap = cbd_real_arch_scale (k:A ring,l:B ring) h sg v w` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `v:A->real`; `w:B->real`; `kap:real`;
    `pa:((B->complex)->complex)^2^2->complex`]
   D3_REAL_ARCH_BC_LEFT_CASIMIR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bc") (LABEL_TAC "sum")) THEN
  (* the cut-off of the argument does not matter *)
  SUBGOAL_THEN
   `!m:num. cbd_real_arch_bc (k:A ring) (l:B ring) v w kap m
              (\y. if y IN group_carrier
                            (general_linear_group(infinite_adele_ring l))
                   then arch_left_casimir l w pa y else Cx(&0)) =
            cbd_real_arch_bc k l v w kap m (arch_left_casimir l w pa)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `v:A->real`; `w:B->real`; `kap:real`;
      `m:num`; `arch_left_casimir (l:B ring) w pa`]
     D3_REAL_ARCH_BC_CUTOFF) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN
  COND_CASES_TAC THENL
   [REMOVE_THEN "sum" (MP_TAC o SPEC `x:((A->complex)->complex)^2^2`) THEN
    REMOVE_THEN "bc" (fun th ->
      MP_TAC(SPECL [`0`; `x:((A->complex)->complex)^2^2`] th) THEN
      MP_TAC(SPECL [`1`; `x:((A->complex)->complex)^2^2`] th)) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN CONV_TAC COMPLEX_RING;
    ASM_REWRITE_TAC[cbd_real_arch_bc] THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* From one factor to the algebra.                                           *)
(* ------------------------------------------------------------------------- *)

(* A nonzero member f of a class space of a cuspidal table, on a slab domain *)
(* that exists (ORB_DATA), with a point g1 where it does not vanish; the     *)
(* clause of the class space on the archimedean algebra is labelled "alg".   *)

let D3_CUSPIDAL_MEMBER_TAC : tactic =
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_cuspidal] o
    check (d3_is_app "cbd_cuspidal")) THEN
  DISCH_THEN(D3_CHOOSE ["U"; "s"] (fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN LABEL_TAC "slab" (CONJUNCT2 th))) THEN
  MP_TAC(ISPEC `k:A ring` ORB_DATA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(D3_CHOOSE ["alpha"; "beta"; "s0"; "nuz"; "omega"]
    (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_measure_data])) THEN
  USE_THEN "slab" (fun th ->
    D3_STEP (fun v -> [v "alpha"; v "beta"; v "s0"]) th MP_TAC) THEN
  REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(D3_CHOOSE ["f"] STRIP_ASSUME_TAC) THEN
  W(fun gl ->
    let f = d3_fv gl "f" in
    let g1 = mk_var("g1",fst(dest_fun_ty(type_of f))) in
    SUBGOAL_THEN (mk_exists(g1,mk_neg(mk_eq(mk_comb(f,g1),`Cx(&0)`))))
      (D3_CHOOSE ["g1"] ASSUME_TAC) THENL
     [REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_neg(concl th) && is_eq(rand(concl th)) &&
        lhand(rand(concl th)) = f)) THEN
      ASM_REWRITE_TAC[FUN_EQ_THM];
      ALL_TAC]) THEN
  FIRST_ASSUM(fun th ->
    if d3_is_app "IN" th &&
       (try fst(dest_const(fst(strip_comb(rand(concl th))))) =
            "cbd_class_space" with Failure _ -> false)
    then LABEL_TAC "alg"
          (CONJUNCT2(CONJUNCT2
            (REWRITE_RULE[cbd_class_space; IN_ELIM_THM] th)))
    else NO_TAC);;

(* Over a field without real places: ANN_CLASS_SELBERG on the member.        *)

let D12_CASIMIR_ONE_FACTOR_COMPLEX = prove
 (`!(k:A ring) xi ev chi ch fa0 lam.
   number_field k /\ real_infinite_places k = {} /\ hecke_character k xi /\
   chi IN cbd_ktypes k /\
   cbd_cuspidal k xi (cbd_ktypes k) (ev,chi,ch) /\
   fa0 IN cbd_arch_algebra k (cbd_ktypes k) /\ ~(ch fa0 = Cx(&0)) /\
   (!w. w IN infinite_places k
        ==> ch (\x. if x IN group_carrier
                             (general_linear_group(infinite_adele_ring k))
                    then arch_left_casimir k w fa0 x else Cx(&0)) =
            lam * ch fa0)
   ==> cbd_table_casimir k (cbd_ktypes k) (ev,chi,ch) lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN D3_CUSPIDAL_MEMBER_TAC THEN
  W(fun gl -> let v = d3_fv gl in
    MP_TAC(ISPECL [v "k"; v "s0"; v "xi"; v "U"; v "s"; v "ev"; v "chi";
                   v "ch"; v "fa0"; v "f"] ANN_CLASS_SELBERG)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "sel" o last o CONJUNCTS) THEN
  REWRITE_TAC[cbd_table_casimir] THEN
  MAP_EVERY X_GEN_TAC
   [`w:A->real`; `fa:((A->complex)->complex)^2^2->complex`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`;
                 `fa:((A->complex)->complex)^2^2->complex`]
    ANN_ARCH_CASIMIR_CUTOFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REMOVE_THEN "sel" (MP_TAC o SPECL
    [`w:A->real`; `fa:((A->complex)->complex)^2^2->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "alg" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  W(fun gl -> DISCH_THEN(MP_TAC o SPEC (d3_fv gl "g1"))) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) && is_eq(rand(concl th)) &&
    type_of(lhand(rand(concl th))) = `:complex`))) THEN
  CONV_TAC COMPLEX_FIELD);;

(* Over a field with one infinite place, real: the Casimir operator of the   *)
(* group on the convolutions of the member (two statements of                *)
(* FLT/cbd_end_real.ml).                                                     *)

let D12_CASIMIR_ONE_FACTOR_REAL = prove
 (`!(k:A ring) xi ev chi ch fa0 lam v.
   number_field k /\ hecke_character k xi /\
   cbd_cuspidal k xi (cbd_ktypes k) (ev,chi,ch) /\
   infinite_places k = {v} /\ v IN real_infinite_places k /\
   fa0 IN cbd_arch_algebra k (cbd_ktypes k) /\ ~(ch fa0 = Cx(&0)) /\
   ch (\x. if x IN group_carrier
                    (general_linear_group(infinite_adele_ring k))
           then arch_left_casimir k v fa0 x else Cx(&0)) =
   lam * ch fa0
   ==> cbd_table_casimir k (cbd_ktypes k) (ev,chi,ch) lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN D3_CUSPIDAL_MEMBER_TAC THEN
  (* the point g1 lies in GL2 of the adeles *)
  W(fun gl -> let v = d3_fv gl in
    SUBGOAL_THEN
     (mk_comb(mk_comb(
        mk_const("IN",[type_of(v "g1"),`:A`]),v "g1"),
        `group_carrier(general_linear_group(adele_ring (k:A ring))):
         (((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`))
     ASSUME_TAC THENL
     [MP_TAC(ISPECL [v "k"; v "s0"; v "xi"; v "U"; v "s";
                     `cbd_ktypes (k:A ring)`;
                     mk_pair(v "ev",mk_pair(v "chi",v "ch"));
                     v "f"] D3_CLASS_SPACE_INVARIANT) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC]) THEN
  REWRITE_TAC[cbd_table_casimir] THEN
  MAP_EVERY X_GEN_TAC
   [`w:A->real`; `fa:((A->complex)->complex)^2^2->complex`] THEN
  ASM_REWRITE_TAC[IN_SING] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`;
                 `fa:((A->complex)->complex)^2^2->complex`]
    ANN_ARCH_CASIMIR_CUTOFF) THEN
  ASM_REWRITE_TAC[IN_SING] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`;
                 `fa0:((A->complex)->complex)^2^2->complex`]
    ANN_ARCH_CASIMIR_CUTOFF) THEN
  ASM_REWRITE_TAC[IN_SING] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  W(fun gl -> let v = d3_fv gl in
    let inst fa =
      ISPECL [v "k"; v "alpha"; v "beta"; v "s0"; v "xi"; v "U"; v "s";
              `cbd_ktypes (k:A ring)`;
              mk_pair(v "ev",mk_pair(v "chi",v "ch"));
              `v:A->real`; fa; v "f"] CBD_CLASS_SPACE_ARCH_CONV_CASIMIR in
    MP_TAC(inst `fa:((A->complex)->complex)^2^2->complex`) THEN
    MP_TAC(inst `fa0:((A->complex)->complex)^2^2->complex`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC (v "g1") o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o SPEC (v "g1") o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC) THEN
  USE_THEN "alg" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[ARCH_CASIMIR_REAL_CMUL] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) && is_eq(rand(concl th)) &&
    type_of(lhand(rand(concl th))) = `:complex`))) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* D12_CASIMIR.                                                              *)
(* ------------------------------------------------------------------------- *)

let D12_CASIMIR = prove
 (`!(k:A ring) (l:B ring) h sg xi xil ev chi ch evl chil chl lam.
     cbd_cyclic_extension (k,l) h sg /\
     hecke_character l xil /\ hecke_character k xi /\
     real_infinite_places l = {} /\
     chi IN cbd_ktypes k /\ chil IN cbd_ktypes l /\
     cbd_cuspidal l xil (cbd_ktypes l) (evl,chil,chl) /\
     cbd_cuspidal k xi (cbd_ktypes k) (ev,chi,ch) /\
     cbd_table_base_change (k,l) h sg (cbd_ktypes k) (cbd_ktypes l)
       (ev,chi,ch) (evl,chil,chl) /\
     cbd_table_casimir l (cbd_ktypes l) (evl,chil,chl) lam /\
     cbd_table_spherical l (cbd_ktypes l) (evl,chil,chl) /\
     cbd_arch_kind (k,l) h
     ==> cbd_table_casimir k (cbd_ktypes k) (ev,chi,ch) lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension] o
    check (d3_is_app "cbd_cyclic_extension")) THEN
  (* an accepted factor over l with nonzero value *)
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_table_spherical] o
    check (d3_is_app "cbd_table_spherical")) THEN
  DISCH_THEN(X_CHOOSE_THEN `pa0:((B->complex)->complex)^2^2->complex`
    STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(fun th ->
    if d3_is_app "IN" th &&
       (try fst(dest_const(fst(strip_comb(rand(concl th))))) =
            "cbd_arch_accepted" with Failure _ -> false)
    then let th' = REWRITE_RULE[cbd_arch_accepted; IN_ELIM_THM] th in
         ASSUME_TAC(CONJUNCT1 th') THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th'))
    else NO_TAC) THEN
  (* the relation of tables *)
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_table_base_change] o
    check (d3_is_app "cbd_table_base_change")) THEN
  REWRITE_TAC[cbd_table_lift] THEN
  DISCH_THEN(X_CHOOSE_THEN `sl:(B->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (X_CHOOSE_THEN `c:complex`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lift")))))) THEN
  (* the Casimir clause over l, kept for the places above *)
  FIRST_X_ASSUM(LABEL_TAC "casl" o GEN_REWRITE_RULE I [cbd_table_casimir] o
    check (d3_is_app "cbd_table_casimir")) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_arch_kind] o check (d3_is_app "cbd_arch_kind"))
  THENL
   [(* the infinite places split *)
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                   `pa0:((B->complex)->complex)^2^2->complex`] LS_K3) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC D12_CASIMIR_ONE_FACTOR_COMPLEX THEN
    W(fun gl -> MAP_EVERY EXISTS_TAC
     [d3_fv gl "xi";
      `cbd_split_arch_partner (k:A ring,l:B ring) h sg pa0`]) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "lift" (MP_TAC o SPECL
     [`pa0:((B->complex)->complex)^2^2->complex`;
      `cbd_split_arch_partner (k:A ring,l:B ring) h sg pa0`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE] THEN
    X_GEN_TAC `w0:A->real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w0:A->real`]
      INFINITE_PLACES_ABOVE_EXISTS) THEN
    ASM_REWRITE_TAC[places_above; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `w1:B->real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`l:B ring`; `w1:B->real`;
                   `pa0:((B->complex)->complex)^2^2->complex`]
      ANN_ARCH_CASIMIR_CUTOFF) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                   `pa0:((B->complex)->complex)^2^2->complex`;
                   `w0:A->real`; `w1:B->real`] LS_K3_CASIMIR_ACCEPTED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[places_above; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
      `(\y. if y IN group_carrier(general_linear_group(infinite_adele_ring l))
            then arch_left_casimir (l:B ring) w1 pa0 y else Cx(&0))`]
      LS_K3) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; STRIP_TAC] THEN
    USE_THEN "lift" (MP_TAC o SPECL
     [`(\y. if y IN group_carrier(general_linear_group(infinite_adele_ring l))
            then arch_left_casimir (l:B ring) w1 pa0 y else Cx(&0))`;
      `cbd_split_arch_partner (k:A ring,l:B ring) h sg
        (\y. if y IN group_carrier(general_linear_group(infinite_adele_ring l))
             then arch_left_casimir (l:B ring) w1 pa0 y else Cx(&0))`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "casl" (MP_TAC o SPECL
     [`w1:B->real`; `pa0:((B->complex)->complex)^2^2->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC COMPLEX_RING;
    (* k has one infinite place, real; l has degree 2 and no real place *)
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                   `pa0:((B->complex)->complex)^2^2->complex`]
      CR_ARCH_PARTNER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC D12_CASIMIR_ONE_FACTOR_REAL THEN
    W(fun gl -> MAP_EVERY EXISTS_TAC
     [d3_fv gl "xi";
      `cbd_real_arch_partner (k:A ring,l:B ring) h sg pa0`;
      `v:A->real`]) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "lift" (MP_TAC o SPECL
     [`pa0:((B->complex)->complex)^2^2->complex`;
      `cbd_real_arch_partner (k:A ring,l:B ring) h sg pa0`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->real`]
      INFINITE_PLACES_ABOVE_EXISTS) THEN
    ASM_REWRITE_TAC[places_above; IN_ELIM_THM; IN_SING] THEN
    DISCH_THEN(X_CHOOSE_THEN `w1:B->real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`l:B ring`; `w1:B->real`;
                   `pa0:((B->complex)->complex)^2^2->complex`]
      ANN_ARCH_CASIMIR_CUTOFF) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                   `pa0:((B->complex)->complex)^2^2->complex`;
                   `v:A->real`; `w1:B->real`] CR_ARCH_PARTNER_CASIMIR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
      `(\y. if y IN group_carrier(general_linear_group(infinite_adele_ring l))
            then arch_left_casimir (l:B ring) w1 pa0 y else Cx(&0))`]
      CR_ARCH_PARTNER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; STRIP_TAC] THEN
    USE_THEN "lift" (MP_TAC o SPECL
     [`(\y. if y IN group_carrier(general_linear_group(infinite_adele_ring l))
            then arch_left_casimir (l:B ring) w1 pa0 y else Cx(&0))`;
      `cbd_real_arch_partner (k:A ring,l:B ring) h sg
        (\y. if y IN group_carrier(general_linear_group(infinite_adele_ring l))
             then arch_left_casimir (l:B ring) w1 pa0 y else Cx(&0))`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "casl" (MP_TAC o SPECL
     [`w1:B->real`; `pa0:((B->complex)->complex)^2^2->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC COMPLEX_RING]);;

the_interface := cbd_descent_casimir_saved_interface;;
type_invention_error := cbd_descent_casimir_saved_tie;;
