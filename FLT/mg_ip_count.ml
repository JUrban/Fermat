(* ========================================================================= *)
(* THE PRIME p THAT DIVIDES THE LEVEL ONCE: THE COUNT OF THE FINITE PART,    *)
(* AND THE FINITE PART FIXED BY THE SQUARE OF U_p.                           *)
(*                                                                           *)
(* Setting of FLT/mg_ip_defs.ml: k algebraically closed and algebraic        *)
(* over the rationals, N <> 0, p an odd prime that does not divide N, (v,m)  *)
(* a place of k over p; J = jzero k h (N * p), J0 = jzero k h N, a and b the *)
(* two push forwards J -> J0 (degeneracy_pushforward_pair k h N p 0 and 1),  *)
(* fin n and toric n the finite and the toric part of J[n] at the chosen     *)
(* instance of the covering (mg_ip_fin, mg_ip_toric), sp the specialization  *)
(* of the good classes of that covering (curve_cover_sp), mm its number of   *)
(* nodes, g and g0 the genera of the levels N p and N.                       *)
(*                                                                           *)
(* The main theorem MG_IP_P8: there is c such that for all j and all x in    *)
(* fin (p^j) with U_p (U_p x) = x the power x^(p^c) lies in toric (p^j)      *)
(* (U_p = hecke_module_bar k h (N * p) (hecke_gen p)). It follows from       *)
(* MG_IP_P8_OF_COUNT of FLT/mg_ip_p8_join.ml and the count                   *)
(* MG_IP_COUNT_DATUM, whose parts are, with cs = the classes of fin (p^j)    *)
(* with trivial specialization in the kernels of a and b:                    *)
(*  MG_IP_COUNT_TORIC     a and b are trivial on toric n;                    *)
(*  MG_IP_COUNT_STEP2     there is c such that x^(p^c) has trivial           *)
(*     specialization for x in fin (p^j) in the kernels of a and b: the      *)
(*     classes y1, y2 of the two reductions of a divisor of x have           *)
(*     y1 + F y2 = 0 = F y1 + y2 for the Frobenius endomorphism F of Pic0 of *)
(*     the residue curve (MG_IP_P6), and F o F has finitely many fixed       *)
(*     classes (X0_PIC0_FROBENIUS_ITERATE_FIXED_FINITE); then                *)
(*     CURVE_COVER_SP_ANTIFIXED_POW of FLT/mg_cover_count.ml;                *)
(*  MG_IP_COUNT_WILD      CARD cs <= p^((mm - 1) * j): the count of          *)
(*     FLT/mg_cover_wild.ml in the form CURVE_COVER_WILD_TOWER_CARD,         *)
(*     with the condition on the residues of the Kummer functions at the     *)
(*     instance;                                                             *)
(*  MG_IP_COUNT_GENUS     g + 1 = 2 * g0 + mm: the genus clause of the       *)
(*     covering and the genus of the residue curve;                          *)
(*  MG_IP_COUNT_PAIRING   p^(2 * g * j) <= CARD (fin (p^j)) *                *)
(*     CARD (toric (p^j)): the orthogonal of fin (p^j) for the Weil pairing  *)
(*     lies in toric (p^j), and CURVE_WEIL_ORTHOGONAL_PRIME_POWER_CARD_LE of *)
(*     FLT/mg_weil_card.ml.                                                  *)
(* The images of a and b on fin (p^j) lie in J0[p^j], which has p^(2 g0 j)   *)
(* elements, and J[p^c] has p^(2 g c) elements (FLT/curveabelthm.ml).        *)
(*                                                                           *)
(* The needs lines, with a name that needs each:                             *)
(*   FLT/mg_ip_push.ml        MG_IP_P6; it brings the vocabulary of the      *)
(*                                 coverings first                           *)
(*   FLT/mg_ip_frobfix.ml     X0_PIC0_FROBENIUS_ITERATE_FIXED_FINITE         *)
(*   FLT/mg_ip_p8_join.ml     MG_IP_P8_OF_COUNT                              *)
(*   FLT/mg_ip_dual_push.ml   MG_IP_TORIC_PUSHFORWARD                        *)
(*   FLT/mg_cover_count.ml    CURVE_COVER_SP_ANTIFIXED_POW                   *)
(*   100/unsolvability.ml and FLT/reducedtorsionbound2.ml: two files         *)
(*                                 below the next line, read here so that    *)
(*                                 they are read as in its first load        *)
(*   FLT/mg_weil_card.ml      CURVE_WEIL_ORTHOGONAL_PRIME_POWER_CARD_LE      *)
(*   FLT/mg_ip_exists.ml      MG_IP_INSTANCE_EXISTS                          *)
(*   FLT/mg_ip_dual.ml        MG_IP_P3                                       *)
(*   FLT/mg_ip_norms.ml       MG_IP_KUMMER_RESIDUES_BY_NORMS                 *)
(*   FLT/mg_genus_level.ml    GENUS_X0_FUNCTION_FIELD_FULL_EQ_GENUS_BAR      *)
(*   FLT/modcurve_fullcpsi.ml X0_FUNCTION_FIELD_EQ_FULL_RING_CHAR            *)
(* The numeral priorities are set before the second line and before each of  *)
(* the two lines in front of FLT/mg_weil_card.ml, so that the files          *)
(* that these lines still read are read as files that need them read them.   *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_ip_count_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ip_push.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ip_frobfix.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_p8_join.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_dual_push.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_count.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
prioritize_num();;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/reducedtorsionbound2.ml";;
type_invention_error := false;;
needs "FLT/mg_weil_card.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_exists.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_dual.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_norms.ml";;
type_invention_error := false;;
needs "FLT/mg_genus_level.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fullcpsi.ml";;
type_invention_error := true;;

let mg_ip_count_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* The assumptions with the labels of a list, in that order; a rule          *)
(* application that fails names its step.                                    *)

let mg_ip_count_labels_then (ls:string list) (ttac:thm list -> tactic)
    : tactic =
  fun (asl,w) -> ttac (map (fun l -> assoc l asl) ls) (asl,w);;

let mg_ip_count_step (s:string) (f:unit->thm) : thm =
  try f() with Failure e -> failwith ("mg_ip_count step " ^ s ^ ": " ^ e);;

(* ------------------------------------------------------------------------- *)
(* The covering of the chosen instance, by its components.                   *)
(* ------------------------------------------------------------------------- *)

let MG_IP_COUNT_COVERING = prove
 (`!(k:A ring) (h:real->A) N p v m dom1 pm1 dom2 pm2
    abv w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
     ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
     mg_ip_cover k h N p (v,m) =
     (((dom1,pm1),(dom2,pm2)),
      (abv,(w1,r1),(w2,r2),mm,(adom,t1,t2,qe,wd),xs))
     ==> curve_two_component_covering
           (k,modular_function_field_bar k h (N * p)) (laurent_const k)
           (v,abv,ring_of_num k p)
           (x0_function_field (quotient_ring (subring_generated k v) m) N,
            laurent_const (quotient_ring (subring_generated k v) m) o
            ring_coset (subring_generated k v) m)
           (w1,r1)
           (dom1,ss_places p N (quotient_ring (subring_generated k v) m),pm1)
           (w2,r2)
           (dom2,ss_places p N (quotient_ring (subring_generated k v) m),pm2)
           mm (adom,t1,t2,qe,wd)
           (xs,
            (\e. IMAGE
                  (FST(arith_frob_c
                         (quotient_ring (subring_generated k v) m) p N))
                  (xs e)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`; `p:num`; `v:A->bool`;
                 `m:A->bool`] MG_IP_COVER) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MG_IP_INSTANCE_EXISTS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[FST; SND] THEN REWRITE_TAC[mg_ip_instance] THEN
  STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The two push forwards on the class of a divisor d of degree 0 of the      *)
(* level N p: the class is in the kernel exactly when the push forward of d  *)
(* is principal. (General: any field k with a homomorphism of the rational   *)
(* field into it.)                                                           *)
(* ------------------------------------------------------------------------- *)

let MG_IP_DEGENERACY_KERNEL = prove
 (`!(k:A ring) (h:real->A) N p d.
     field k /\ ring_homomorphism (rational_field,k) h /\ ~(N = 0) /\
     prime p /\
     d IN group_carrier
           (free_abelian_group
             {w | curve_place (k,modular_function_field_bar k h (N * p))
                              (laurent_const k) w}) /\
     curve_divisor_degree (k,modular_function_field_bar k h (N * p))
       (laurent_const k) d = &0
     ==> (degeneracy_pushforward_pair k h N p 0
           (right_coset
             (free_abelian_group
               {w | curve_place (k,modular_function_field_bar k h (N * p))
                                (laurent_const k) w})
             (curve_principal_divisors
               (k,modular_function_field_bar k h (N * p)) (laurent_const k)
              INTER
              {c | curve_divisor_degree
                    (k,modular_function_field_bar k h (N * p))
                    (laurent_const k) c = &0}) d) =
          group_id (jzero k h N) <=>
          curve_divisor_pushforward
            (modular_function_field_bar k h N,
             modular_function_field_bar k h (N * p))
            (hecke_alpha_bar k N p) d IN
          curve_principal_divisors (k,modular_function_field_bar k h N)
            (laurent_const k)) /\
         (degeneracy_pushforward_pair k h N p 1
           (right_coset
             (free_abelian_group
               {w | curve_place (k,modular_function_field_bar k h (N * p))
                                (laurent_const k) w})
             (curve_principal_divisors
               (k,modular_function_field_bar k h (N * p)) (laurent_const k)
              INTER
              {c | curve_divisor_degree
                    (k,modular_function_field_bar k h (N * p))
                    (laurent_const k) c = &0}) d) =
          group_id (jzero k h N) <=>
          curve_divisor_pushforward
            (modular_function_field_bar k h N,
             modular_function_field_bar k h (N * p))
            (hecke_beta_bar k N p) d IN
          curve_principal_divisors (k,modular_function_field_bar k h N)
            (laurent_const k))`,
  let l0 = `modular_function_field_bar (k:A ring) (h:real->A) N`
  and l1 = `modular_function_field_bar (k:A ring) (h:real->A) (N * p)`
  and d = `d:((((1->num)->A)#((1->num)->A)->bool)->bool)frag` in
  let push_tac j jh =
    MP_TAC(ISPECL [`k:A ring`; l0; l1; `laurent_const (k:A ring)`; j]
      CURVE_PIC0_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC d o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; l0; l1; `laurent_const (k:A ring)`; j; d]
      CURVE_DIVISOR_PUSHFORWARD_DIVISOR) THEN
    MP_TAC(ISPECL [`k:A ring`; l0; l1; `laurent_const (k:A ring)`; j; d]
      CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
    MP_TAC(ISPECL [`k:A ring`; l1; jh; `laurent_const (k:A ring)`]
      CURVE_PLACE_CONG) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[o_THM; hecke_alpha_bar; hecke_beta_bar;
                   LAURENT_QEXPAND_CONST];
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC CURVE_PIC0_EQ_ID THEN
    ASM_REWRITE_TAC[] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`; `p:num`]
    DEGENERACY_PUSHFORWARD_INPUTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[degeneracy_pushforward_inputs] th)) THEN
  SUBGOAL_THEN `field(modular_function_field_bar (k:A ring) (h:real->A) N)`
  ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  ASM_REWRITE_TAC[degeneracy_pushforward_pair; jzero; ARITH_EQ] THEN
  CONJ_TAC THENL
   [push_tac `hecke_alpha_bar (k:A ring) N p`
             `hecke_alpha_bar (k:A ring) N p o laurent_const k`;
    push_tac `hecke_beta_bar (k:A ring) N p`
             `hecke_beta_bar (k:A ring) N p o laurent_const k`]);;

(* ------------------------------------------------------------------------- *)
(* Both push forwards are trivial on the toric part.                         *)
(* ------------------------------------------------------------------------- *)

let MG_IP_COUNT_TORIC = prove
 (`!(k:A ring) (h:real->A) N p v m n x.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
     ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
     x IN mg_ip_toric k h N p (v,m) n
     ==> degeneracy_pushforward_pair k h N p 0 x = group_id (jzero k h N) /\
         degeneracy_pushforward_pair k h N p 1 x = group_id (jzero k h N)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac al nz pp p2 pn vl xt" THEN
  mg_ip_count_labels_then ["ac"; "al"; "nz"] (fun ths ->
    let c = CONJUNCTS(MATCH_MP MODULAR_FUNCTION_FIELD_BAR_CURVE_FACTS
              (end_itlist CONJ ths)) in
    ASSUME_TAC(el 0 c) THEN ASSUME_TAC(el 1 c)) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`; `p:num`]
    DEGENERACY_PUSHFORWARD_INPUTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[degeneracy_pushforward_pair; ARITH_EQ] THEN
  MATCH_MP_TAC MG_IP_TORIC_PUSHFORWARD THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `n:num`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Step (2) of the count: there is c such that for x in fin (p^j) in the     *)
(* kernels of both push forwards the power x^(p^c) has trivial               *)
(* specialization.                                                           *)
(* ------------------------------------------------------------------------- *)

let MG_IP_COUNT_STEP2 = prove
 (`!(k:A ring) (h:real->A) N p v m dom1 pm1 dom2 pm2
    abv w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
     ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
     mg_ip_cover k h N p (v,m) =
     (((dom1,pm1),(dom2,pm2)),
      (abv,(w1,r1),(w2,r2),mm,(adom,t1,t2,qe,wd),xs))
     ==> ?c. !j x.
           x IN mg_ip_fin k h N p (v,m) (p EXP j) /\
           degeneracy_pushforward_pair k h N p 0 x =
           group_id (jzero k h N) /\
           degeneracy_pushforward_pair k h N p 1 x =
           group_id (jzero k h N)
           ==> curve_cover_sp
                 (k,modular_function_field_bar k h (N * p)) (laurent_const k)
                 v
                 (x0_function_field
                    (quotient_ring (subring_generated k v) m) N,
                  laurent_const (quotient_ring (subring_generated k v) m) o
                  ring_coset (subring_generated k v) m)
                 (dom1,pm1) (dom2,pm2)
                 (curve_cover_nodes mm
                   (xs,
                    (\e. IMAGE
                          (FST(arith_frob_c
                                 (quotient_ring (subring_generated k v) m)
                                 p N))
                          (xs e))))
                 (group_pow (jzero k h (N * p)) x (p EXP c)) =
               group_id
                (curve_glued_pic0
                  (subfield_generated
                    (x0_function_field
                       (quotient_ring (subring_generated k v) m) N)
                    (IMAGE
                      (laurent_const
                         (quotient_ring (subring_generated k v) m) o
                       ring_coset (subring_generated k v) m) v),
                   x0_function_field
                     (quotient_ring (subring_generated k v) m) N) I
                  (curve_cover_nodes mm
                    (xs,
                     (\e. IMAGE
                           (FST(arith_frob_c
                                  (quotient_ring (subring_generated k v) m)
                                  p N))
                           (xs e)))))`,
  let stp = mg_ip_count_step in
  let fb =
   `x0_function_field (quotient_ring (subring_generated (k:A ring) v) m) N`
  in
  REPEAT GEN_TAC THEN INTRO_TAC "ac al nz pp p2 pn vl ce" THEN
  mg_ip_count_labels_then
   ["ac"; "al"; "nz"; "pp"; "p2"; "pn"; "vl"; "ce"] (fun ths ->
    LABEL_TAC "cov" (MATCH_MP MG_IP_COUNT_COVERING (end_itlist CONJ ths)))
  THEN
  mg_ip_count_labels_then ["ac"; "al"; "pp"; "vl"] (fun ths ->
    let c = CONJUNCTS(MATCH_MP MG_IP_RESIDUE_FIELD (end_itlist CONJ ths)) in
    LABEL_TAC "ackr" (el 0 c) THEN LABEL_TAC "chkr" (el 1 c) THEN
    LABEL_TAC "algkr" (el 2 c)) THEN
  mg_ip_count_labels_then ["ac"; "al"; "nz"; "pp"; "pn"; "vl"] (fun ths ->
    let c = CONJUNCTS(MATCH_MP MG_IP_SETTING (end_itlist CONJ ths)) in
    LABEL_TAC "fk" (el 0 c) THEN LABEL_TAC "imc" (el 9 c)) THEN
  (* the two presentations of the residue curve have the same constants *)
  SUBGOAL_THEN
   `IMAGE I
     (ring_carrier
       (subfield_generated
         (x0_function_field (quotient_ring (subring_generated k v) m) N)
         (IMAGE
           (laurent_const (quotient_ring (subring_generated (k:A ring) v) m) o
            ring_coset (subring_generated k v) m) v))) =
    IMAGE (laurent_const (quotient_ring (subring_generated k v) m))
     (ring_carrier (quotient_ring (subring_generated k v) m))`
  (LABEL_TAC "imeq") THENL
   [REWRITE_TAC[IMAGE_I] THEN
    USE_THEN "cov" (fun th -> REWRITE_TAC
     [el 10 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))]) THEN
    REWRITE_TAC[IMAGE_o] THEN USE_THEN "imc" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_pic0
     (subfield_generated
       (x0_function_field (quotient_ring (subring_generated k v) m) N)
       (IMAGE
         (laurent_const (quotient_ring (subring_generated (k:A ring) v) m) o
          ring_coset (subring_generated k v) m) v),
      x0_function_field (quotient_ring (subring_generated k v) m) N) I =
    curve_pic0
     (quotient_ring (subring_generated k v) m,
      x0_function_field (quotient_ring (subring_generated k v) m) N)
     (laurent_const (quotient_ring (subring_generated k v) m))`
  (LABEL_TAC "pic") THENL
   [REWRITE_TAC[curve_pic0] THEN USE_THEN "imeq" (fun th ->
      REWRITE_TAC[ISPEC fb (MATCH_MP CURVE_PLACE_CONG_IMAGE th)]);
    ALL_TAC] THEN
  (* the endomorphism of Pic0 of the residue curve and the exponent *)
  mg_ip_count_labels_then
   ["ackr"; "pp"; "chkr"; "nz"; "algkr"; "cov"; "imeq"; "pic"] (fun ths ->
    let ackr = el 0 ths and pp = el 1 ths and chkr = el 2 ths
    and nz = el 3 ths and cov = el 5 ths and imeq = el 6 ths
    and pic = el 7 ths in
    let tex = stp "tex" (fun () -> MATCH_MP
      X0_PIC0_FROBENIUS_ITERATE_FIXED_FINITE
      (end_itlist CONJ (fst(chop_list 5 ths)))) in
    let cg = stp "cg" (fun () ->
      ISPEC fb (MATCH_MP CURVE_PLACE_CONG_IMAGE imeq)) in
    let fexr = stp "fexr" (fun () -> el 1 (CONJUNCTS(MATCH_MP
      X0_FUNCTION_FIELD_FROBENIUS_MODEL
      (end_itlist CONJ [ackr; pp; chkr; nz])))) in
    let chfb = stp "chfb" (fun () -> TRANS (SYM (MATCH_MP
      RING_CHAR_MONOMORPHIC_IMAGE
      (MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM fexr))) chkr) in
    let a8 = stp "a8" (fun () -> REWRITE_RULE[pic; cg]
      (MATCH_MP CURVE_COVER_SP_ANTIFIXED_POW cov)) in
    X_CHOOSE_THEN (fst(dest_exists(concl tex))) (fun th ->
      let c = CONJUNCTS th in
      let tef = stp "tef" (fun () ->
        REWRITE_RULE[TWO; ONE; ITER; LT_0] (SPEC `2` (el 2 c))) in
      let a8' = stp "a8'" (fun () ->
        MATCH_MP (SPECL [rand(concl(el 0 c)); `p:num`] a8)
          (end_itlist CONJ [pp; chfb; el 0 c; tef])) in
      LABEL_TAC "tec" (el 1 c) THEN
      X_CHOOSE_THEN `c0:num` (LABEL_TAC "a8") a8') tex) THEN
  EXISTS_TAC `c0:num` THEN
  USE_THEN "ce" (fun th ->
    REWRITE_TAC[CONJUNCT1(MATCH_MP MG_IP_PARTS th)]) THEN
  REWRITE_TAC[IN_CURVE_COVER_FIN; curve_cover_good_class; jzero] THEN
  X_GEN_TAC `j:num` THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ax") (LABEL_TAC "bx"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "xp")
   (X_CHOOSE_THEN `d:((((1->num)->A)#((1->num)->A)->bool)->bool)frag`
     (CONJUNCTS_THEN2 (LABEL_TAC "adm") SUBST_ALL_TAC)))) THEN
  (* a divisor d' in the class with the two relations of its reductions *)
  mg_ip_count_labels_then
   ["ac"; "al"; "nz"; "pp"; "p2"; "pn"; "vl"; "ce"; "cov"; "adm"; "ax"; "bx";
    "fk"]
   (fun ths ->
    let al = el 1 ths and nz = el 2 ths and pp = el 3 ths
    and cov = el 8 ths and adm = el 9 ths and ax = el 10 ths
    and bx = el 11 ths and fk = el 12 ths in
    let hh = stp "hh" (fun () -> MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM
      (MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION al)) in
    let acl = stp "acl" (fun () ->
      MATCH_MP (MATCH_MP CURVE_COVER_ADMISSIBLE_CLASS cov) adm) in
    let din = CONJUNCT1 acl and dg = CONJUNCT1(CONJUNCT2 acl) in
    let dk = stp "dk" (fun () -> REWRITE_RULE[jzero]
      (MATCH_MP MG_IP_DEGENERACY_KERNEL
        (end_itlist CONJ [fk; hh; nz; pp; din; dg]))) in
    let pal = stp "pal" (fun () -> EQ_MP (CONJUNCT1 dk) ax)
    and pbe = stp "pbe" (fun () -> EQ_MP (CONJUNCT2 dk) bx) in
    let p6 = stp "p6" (fun () -> CONV_RULE(TOP_DEPTH_CONV let_CONV)
      (MATCH_MP MG_IP_P6
        (end_itlist CONJ (fst(chop_list 8 ths) @ [din; adm; pal; pbe])))) in
    X_CHOOSE_THEN `d':((((1->num)->A)#((1->num)->A)->bool)->bool)frag`
     (fun th -> let c = CONJUNCTS th in
        LABEL_TAC "adm'" (el 0 c) THEN LABEL_TAC "sub" (el 1 c) THEN
        LABEL_TAC "q1" (el 2 c) THEN LABEL_TAC "q2" (el 3 c)) p6) THEN
  (* the classes y1, y2 of the reductions of d' have y1 * te y2 = 1 and  *)
  (* te y1 * y2 = 1; then the general statement on the specialization    *)
  mg_ip_count_labels_then
   ["ackr"; "pp"; "chkr"; "nz"; "cov"; "imeq"; "adm"; "adm'"; "sub"; "q1";
    "q2"; "xp"; "tec"; "a8"]
   (fun ths ->
    let cov = el 4 ths and imeq = el 5 ths and adm = el 6 ths
    and adm' = el 7 ths and sub = el 8 ths and q1 = el 9 ths
    and q2 = el 10 ths and xp = el 11 ths and tec = el 12 ths
    and a8 = el 13 ths in
    let kr = `quotient_ring (subring_generated (k:A ring) v) m`
    and lcr =
     `laurent_const (quotient_ring (subring_generated (k:A ring) v) m)` in
    let cg = stp "cg" (fun () ->
      ISPEC fb (MATCH_MP CURVE_PLACE_CONG_IMAGE imeq)) in
    let tor = REWRITE_RULE[cg] in
    let ffb = stp "ffb" (fun () -> el 7 (CONJUNCTS
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS cov))) in
    let ceq = stp "ceq" (fun () ->
      MATCH_MP (MATCH_MP CURVE_COVER_CLASS_EQ cov) (CONJ adm sub)) in
    let d'in = CONJUNCT1 ceq and cq = CONJUNCT2(CONJUNCT2 ceq) in
    let xp' = stp "xp'" (fun () -> SUBS [SYM cq] xp) in
    let ch1,ch2 =
      CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS cov) in
    let adu = CONJUNCTS(REWRITE_RULE[curve_cover_admissible] adm') in
    let e1in = stp "e1in" (fun () -> tor
      (MATCH_MP COMPONENT_CHART_REDUCTION_IN_DIVISORS (CONJ ch1 d'in)))
    and e2in = stp "e2in" (fun () -> tor
      (MATCH_MP COMPONENT_CHART_REDUCTION_IN_DIVISORS (CONJ ch2 d'in)))
    and e1dg = tor (el 1 adu) and e2dg = tor (el 2 adu) in
    let base = fst(chop_list 4 ths) in
    let qp ein = CONJUNCTS(stp "qp" (fun () -> MATCH_MP
      X0_FUNCTION_FIELD_QEXPAND_PUSHFORWARD (end_itlist CONJ (base @ [ein]))))
    in
    let qp1 = qp e1in and qp2 = qp e2in in
    let te1 = stp "te1" (fun () ->
      SUBS [el 0 qp1] (MATCH_MP tec (CONJ e1in e1dg)))
    and te2 = stp "te2" (fun () ->
      SUBS [el 0 qp2] (MATCH_MP tec (CONJ e2in e2dg)))
    and f1in = SUBS [el 0 qp1] (el 1 qp1)
    and f2in = SUBS [el 0 qp2] (el 1 qp2)
    and f1dg = TRANS (SUBS [el 0 qp1] (el 2 qp1)) e1dg
    and f2dg = TRANS (SUBS [el 0 qp2] (el 2 qp2)) e2dg in
    let mu1 = stp "mu1" (fun () -> MATCH_MP CURVE_PIC0_MUL
      (end_itlist CONJ [ffb; e1in; f2in; e1dg; f2dg]))
    and mu2 = stp "mu2" (fun () -> MATCH_MP CURVE_PIC0_MUL
      (end_itlist CONJ [ffb; f1in; e2in; f1dg; e2dg])) in
    let unit_of mu q da db =
      let sum = rand(rand(concl mu)) in
      let sdg = REWRITE_RULE[da; db; INT_ADD_LID]
        (ISPECL [kr; fb; lcr; lhand sum; rand sum] CURVE_DIVISOR_DEGREE_ADD)
      and sin = CONJUNCT1
        (REWRITE_RULE[curve_principal_divisors; IN_ELIM_THM] q) in
      EQ_MP (SYM (MATCH_MP CURVE_PIC0_EQ_ID
        (end_itlist CONJ [ffb; sin; sdg]))) q in
    let id1 = stp "id1" (fun () -> unit_of mu1 q1 e1dg f2dg)
    and id2 = stp "id2" (fun () -> unit_of mu2 q2 f1dg e2dg) in
    let m1 = stp "m1" (fun () ->
      TRANS (AP_TERM (rator(lhand(concl mu1))) te2) (TRANS mu1 id1))
    and m2 = stp "m2" (fun () ->
      TRANS (AP_THM (AP_TERM (rator(rator(lhand(concl mu2)))) te1)
                    (rand(lhand(concl mu2))))
            (TRANS mu2 id2)) in
    let fin = stp "fin" (fun () ->
      MATCH_MP a8 (end_itlist CONJ [adm'; xp'; m1; m2])) in
    ACCEPT_TAC(SUBS [cq] fin)));;

(* ------------------------------------------------------------------------- *)
(* The good classes with trivial specialization in the kernels of both push  *)
(* forwards are a subgroup of J, and it has at most p^((mm - 1) * j)         *)
(* elements killed by p^j.                                                   *)
(* ------------------------------------------------------------------------- *)

let MG_IP_COUNT_WILD = prove
 (`!(k:A ring) (h:real->A) N p v m dom1 pm1 dom2 pm2
    abv w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
     ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
     mg_ip_cover k h N p (v,m) =
     (((dom1,pm1),(dom2,pm2)),
      (abv,(w1,r1),(w2,r2),mm,(adom,t1,t2,qe,wd),xs))
     ==> {x | curve_cover_good_class
                (k,modular_function_field_bar k h (N * p))
                (laurent_const k) v
                (x0_function_field
                   (quotient_ring (subring_generated k v) m) N,
                 laurent_const
                   (quotient_ring (subring_generated k v) m) o
                 ring_coset (subring_generated k v) m)
                (dom1,pm1) (dom2,pm2) x /\
              curve_cover_sp
                (k,modular_function_field_bar k h (N * p))
                (laurent_const k) v
                (x0_function_field
                   (quotient_ring (subring_generated k v) m) N,
                 laurent_const
                   (quotient_ring (subring_generated k v) m) o
                 ring_coset (subring_generated k v) m)
                (dom1,pm1) (dom2,pm2)
                (curve_cover_nodes mm
                  (xs,
                   (\e. IMAGE
                         (FST(arith_frob_c
                                (quotient_ring
                                  (subring_generated k v) m) p N))
                         (xs e)))) x =
              group_id
               (curve_glued_pic0
                 (subfield_generated
                   (x0_function_field
                      (quotient_ring (subring_generated k v) m) N)
                   (IMAGE
                     (laurent_const
                        (quotient_ring (subring_generated k v) m) o
                      ring_coset (subring_generated k v) m) v),
                  x0_function_field
                    (quotient_ring (subring_generated k v) m) N) I
                 (curve_cover_nodes mm
                   (xs,
                    (\e. IMAGE
                          (FST(arith_frob_c
                                 (quotient_ring
                                   (subring_generated k v) m) p N))
                          (xs e))))) /\
              degeneracy_pushforward_pair k h N p 0 x =
              group_id (jzero k h N) /\
              degeneracy_pushforward_pair k h N p 1 x =
              group_id (jzero k h N)}
         subgroup_of jzero k h (N * p) /\
         (!j. FINITE
               {x | x IN
                     {x | curve_cover_good_class
                            (k,modular_function_field_bar k h (N * p))
                            (laurent_const k) v
                            (x0_function_field
                               (quotient_ring (subring_generated k v) m) N,
                             laurent_const
                               (quotient_ring (subring_generated k v) m) o
                             ring_coset (subring_generated k v) m)
                            (dom1,pm1) (dom2,pm2) x /\
                          curve_cover_sp
                            (k,modular_function_field_bar k h (N * p))
                            (laurent_const k) v
                            (x0_function_field
                               (quotient_ring (subring_generated k v) m) N,
                             laurent_const
                               (quotient_ring (subring_generated k v) m) o
                             ring_coset (subring_generated k v) m)
                            (dom1,pm1) (dom2,pm2)
                            (curve_cover_nodes mm
                              (xs,
                               (\e. IMAGE
                                     (FST(arith_frob_c
                                            (quotient_ring
                                              (subring_generated k v) m) p N))
                                     (xs e)))) x =
                          group_id
                           (curve_glued_pic0
                             (subfield_generated
                               (x0_function_field
                                  (quotient_ring (subring_generated k v) m) N)
                               (IMAGE
                                 (laurent_const
                                    (quotient_ring (subring_generated k v) m) o
                                  ring_coset (subring_generated k v) m) v),
                              x0_function_field
                                (quotient_ring (subring_generated k v) m) N) I
                             (curve_cover_nodes mm
                               (xs,
                                (\e. IMAGE
                                      (FST(arith_frob_c
                                             (quotient_ring
                                               (subring_generated k v) m) p N))
                                      (xs e))))) /\
                          degeneracy_pushforward_pair k h N p 0 x =
                          group_id (jzero k h N) /\
                          degeneracy_pushforward_pair k h N p 1 x =
                          group_id (jzero k h N)} /\
                    group_pow (jzero k h (N * p)) x (p EXP j) =
                    group_id (jzero k h (N * p))} /\
              CARD
               {x | x IN
                     {x | curve_cover_good_class
                            (k,modular_function_field_bar k h (N * p))
                            (laurent_const k) v
                            (x0_function_field
                               (quotient_ring (subring_generated k v) m) N,
                             laurent_const
                               (quotient_ring (subring_generated k v) m) o
                             ring_coset (subring_generated k v) m)
                            (dom1,pm1) (dom2,pm2) x /\
                          curve_cover_sp
                            (k,modular_function_field_bar k h (N * p))
                            (laurent_const k) v
                            (x0_function_field
                               (quotient_ring (subring_generated k v) m) N,
                             laurent_const
                               (quotient_ring (subring_generated k v) m) o
                             ring_coset (subring_generated k v) m)
                            (dom1,pm1) (dom2,pm2)
                            (curve_cover_nodes mm
                              (xs,
                               (\e. IMAGE
                                     (FST(arith_frob_c
                                            (quotient_ring
                                              (subring_generated k v) m) p N))
                                     (xs e)))) x =
                          group_id
                           (curve_glued_pic0
                             (subfield_generated
                               (x0_function_field
                                  (quotient_ring (subring_generated k v) m) N)
                               (IMAGE
                                 (laurent_const
                                    (quotient_ring (subring_generated k v) m) o
                                  ring_coset (subring_generated k v) m) v),
                              x0_function_field
                                (quotient_ring (subring_generated k v) m) N) I
                             (curve_cover_nodes mm
                               (xs,
                                (\e. IMAGE
                                      (FST(arith_frob_c
                                             (quotient_ring
                                               (subring_generated k v) m) p N))
                                      (xs e))))) /\
                          degeneracy_pushforward_pair k h N p 0 x =
                          group_id (jzero k h N) /\
                          degeneracy_pushforward_pair k h N p 1 x =
                          group_id (jzero k h N)} /\
                    group_pow (jzero k h (N * p)) x (p EXP j) =
                    group_id (jzero k h (N * p))} <=
              p EXP ((mm - 1) * j))`,
  let stp = mg_ip_count_step in
  let rw = REWRITE_RULE[jzero; group_homomorphism; SUBSET; FORALL_IN_IMAGE] in
  REPEAT GEN_TAC THEN INTRO_TAC "ac al nz pp p2 pn vl ce" THEN
  mg_ip_count_labels_then
   ["ac"; "al"; "nz"; "pp"; "p2"; "pn"; "vl"; "ce"] (fun ths ->
    LABEL_TAC "cov" (MATCH_MP MG_IP_COUNT_COVERING (end_itlist CONJ ths)))
  THEN
  mg_ip_count_labels_then ["ac"; "al"; "nz"] (fun ths ->
    let c = CONJUNCTS(MATCH_MP MODULAR_FUNCTION_FIELD_BAR_CURVE_FACTS
              (end_itlist CONJ ths)) in
    LABEL_TAC "fk" (el 0 c) THEN LABEL_TAC "hh" (el 1 c) THEN
    LABEL_TAC "chz" (el 2 c)) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[jzero; subgroup_of; SUBSET; IN_ELIM_THM] THEN
    USE_THEN "cov" (fun th -> STRIP_ASSUME_TAC
     (REWRITE_RULE[subgroup_of; SUBSET; IN_ELIM_THM]
       (MATCH_MP CURVE_COVER_SP_KERNEL_SUBGROUP th))) THEN
    mg_ip_count_labels_then ["fk"; "hh"; "nz"; "pp"] (fun ths ->
      let hm = MATCH_MP DEGENERACY_PUSHFORWARD_PAIR_HOMOMORPHISM
                 (end_itlist CONJ ths) in
      STRIP_ASSUME_TAC(rw (SPEC `0` hm)) THEN
      STRIP_ASSUME_TAC(rw (SPEC `1` hm))) THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID];
    DISCH_THEN(LABEL_TAC "sbs" o REWRITE_RULE[jzero])] THEN
  (* a p-th root of unity other than 1 *)
  SUBGOAL_THEN
   `?zeta:A. zeta IN ring_carrier k /\ ring_pow k zeta p = ring_1 k /\
             ~(zeta = ring_1 k)`
  (X_CHOOSE_THEN `zeta:A` (CONJUNCTS_THEN2 (LABEL_TAC "zc")
    (CONJUNCTS_THEN2 (LABEL_TAC "zp") (LABEL_TAC "z1")))) THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_TOWER) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `zt:num->A`
     (MP_TAC o SPEC `1` o CONJUNCT1)) THEN
    REWRITE_TAC[EXP_1] THEN STRIP_TAC THEN
    EXISTS_TAC `(zt:num->A) 1` THEN
    ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL] THEN DISCH_TAC THEN
    UNDISCH_TAC `ring_order k ((zt:num->A) 1) = p` THEN
    ASM_REWRITE_TAC[RING_ORDER_1] THEN ASM_SMT_TAC[PRIME_1];
    ALL_TAC] THEN
  REWRITE_TAC[jzero] THEN
  USE_THEN "cov" (fun th -> LABEL_TAC "pu"
    (el 9 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)))) THEN
  mg_ip_count_labels_then ["cov"; "sbs"] (fun ths ->
    MATCH_MP_TAC(ISPECL [`p:num`; `zeta:A`; lhand(concl(el 1 ths))]
      (MATCH_MP CURVE_COVER_WILD_TOWER_CARD (el 0 ths)))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  INTRO_TAC "(gx spx ax bx) xp adm xe g1 g2 r1 r2 ord" THEN
  REMOVE_THEN "xe" SUBST_ALL_TAC THEN
  mg_ip_count_labels_then
   ["ac"; "al"; "nz"; "pp"; "p2"; "pn"; "vl"; "ce"; "zc"; "zp"; "z1"; "adm";
    "g1"; "g2"; "r1"; "r2"; "ord"; "cov"; "fk"; "hh"; "ax"; "bx"]
   (fun ths ->
    let nz = el 2 ths and pp = el 3 ths and adm = el 11 ths
    and cov = el 17 ths and fk = el 18 ths and hh = el 19 ths
    and ax = el 20 ths and bx = el 21 ths in
    let acl = stp "acl" (fun () ->
      MATCH_MP (MATCH_MP CURVE_COVER_ADMISSIBLE_CLASS cov) adm) in
    let din = CONJUNCT1 acl and dg = CONJUNCT1(CONJUNCT2 acl) in
    let dk = stp "dk" (fun () -> REWRITE_RULE[jzero]
      (MATCH_MP MG_IP_DEGENERACY_KERNEL
        (end_itlist CONJ [fk; hh; nz; pp; din; dg]))) in
    let pal = stp "pal" (fun () -> EQ_MP (CONJUNCT1 dk) ax)
    and pbe = stp "pbe" (fun () -> EQ_MP (CONJUNCT2 dk) bx) in
    let l1,l2 = chop_list 12 (fst(chop_list 17 ths)) in
    ACCEPT_TAC(stp "pph" (fun () -> MATCH_MP MG_IP_KUMMER_RESIDUES_BY_NORMS
      (end_itlist CONJ (l1 @ [pal; pbe] @ l2))))));;

(* ------------------------------------------------------------------------- *)
(* The genus of the level N p by the genus of the level N and the number of  *)
(* nodes: the genus clause of the covering, and the genus of the residue     *)
(* curve of the level N.                                                     *)
(* ------------------------------------------------------------------------- *)

let MG_IP_COUNT_GENUS = prove
 (`!(k:A ring) (h:real->A) N p v m dom1 pm1 dom2 pm2
    abv w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
     ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
     mg_ip_cover k h N p (v,m) =
     (((dom1,pm1),(dom2,pm2)),
      (abv,(w1,r1),(w2,r2),mm,(adom,t1,t2,qe,wd),xs))
     ==> 0 < mm /\
         curve_genus (k,modular_function_field_bar k h (N * p))
                     (laurent_const k) + 1 =
         2 * curve_genus (k,modular_function_field_bar k h N)
                         (laurent_const k) + mm`,
  let stp = mg_ip_count_step in
  REPEAT GEN_TAC THEN INTRO_TAC "ac al nz pp p2 pn vl ce" THEN
  mg_ip_count_labels_then
   ["ac"; "al"; "nz"; "pp"; "p2"; "pn"; "vl"; "ce"] (fun ths ->
    LABEL_TAC "cov" (MATCH_MP MG_IP_COUNT_COVERING (end_itlist CONJ ths)))
  THEN
  mg_ip_count_labels_then ["ac"; "al"; "pp"; "vl"] (fun ths ->
    let c = CONJUNCTS(MATCH_MP MG_IP_RESIDUE_FIELD (end_itlist CONJ ths)) in
    LABEL_TAC "ackr" (el 0 c) THEN LABEL_TAC "chkr" (el 1 c)) THEN
  SUBGOAL_THEN
   `~(ring_of_num (quotient_ring (subring_generated (k:A ring) v) m) N =
      ring_0 (quotient_ring (subring_generated k v) m))`
  (LABEL_TAC "nzn") THENL
   [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    USE_THEN "chkr" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "pn" ACCEPT_TAC;
    ALL_TAC] THEN
  mg_ip_count_labels_then
   ["ac"; "al"; "nz"; "pp"; "pn"; "vl"; "cov"; "ackr"; "chkr"; "nzn"]
   (fun ths ->
    let ac = el 0 ths and al = el 1 ths and nz = el 2 ths and pp = el 3 ths
    and pn = el 4 ths and cov = el 6 ths and ackr = el 7 ths
    and chkr = el 8 ths and nzn = el 9 ths in
    let st = CONJUNCTS(stp "st" (fun () ->
      MATCH_MP MG_IP_SETTING (end_itlist CONJ (fst(chop_list 6 ths))))) in
    let fk = el 0 st and fkr = el 7 st in
    let vs = el 4 (CONJUNCTS
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE cov))
    and rp1 = el 5 (CONJUNCTS
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS cov))
    and m0 = CONJUNCT1(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES cov)
    and gen = MATCH_MP CURVE_TWO_COMPONENT_COVERING_GENUS cov in
    let g1 = stp "g1" (fun () -> el 2 (CONJUNCTS
      (MATCH_MP X0NQ_COVER_RESIDUE_CURVE (end_itlist CONJ
        [fk; ac; al; vs; fkr; ackr; nz; pp; el 8 st; el 9 st; el 10 st;
         rp1])))) in
    let feq = stp "feq" (fun () -> MATCH_MP
      (INST_TYPE [`:A->bool`,`:A`] X0_FUNCTION_FIELD_EQ_FULL_RING_CHAR)
      (end_itlist CONJ [fkr; chkr; nz; pn])) in
    let gl = stp "gl" (fun () -> MATCH_MP
      (INST_TYPE [`:A->bool`,`:A`; `:A`,`:B`]
        GENUS_X0_FUNCTION_FIELD_FULL_EQ_GENUS_BAR)
      (end_itlist CONJ [fkr; ackr; nz; nzn; fk; ac; al])) in
    let g0 = stp "g0" (fun () ->
      TRANS (CONV_RULE(RAND_CONV(REWRITE_CONV[feq])) g1) gl) in
    ACCEPT_TAC(CONJ m0 (stp "gen" (fun () -> SUBS [g0] gen)))));;

(* ------------------------------------------------------------------------- *)
(* The finite part is finite, and p^(2 * g * j) is at most the product of    *)
(* the sizes of the finite part and of the toric part of J[p^j]: the         *)
(* orthogonal of the finite part lies in the toric part.                     *)
(* ------------------------------------------------------------------------- *)

let MG_IP_COUNT_PAIRING = prove
 (`!(k:A ring) (h:real->A) N p v m j.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
     ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p
     ==> FINITE (mg_ip_fin k h N p (v,m) (p EXP j)) /\
         p EXP (2 * curve_genus (k,modular_function_field_bar k h (N * p))
                                (laurent_const k) * j) <=
         CARD (mg_ip_fin k h N p (v,m) (p EXP j)) *
         CARD (mg_ip_toric k h N p (v,m) (p EXP j))`,
  let l1 = `modular_function_field_bar (k:A ring) (h:real->A) (N * p)` in
  REPEAT GEN_TAC THEN INTRO_TAC "ac al nz pp p2 pn vl" THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(N * p = 0) /\ ~(p EXP j = 0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N * p`]
    MODULAR_FUNCTION_FIELD_BAR_CURVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fk") (CONJUNCTS_THEN2
   (LABEL_TAC "hh") (CONJUNCTS_THEN2 (LABEL_TAC "chz") (CONJUNCTS_THEN2
     (LABEL_TAC "fex") (CONJUNCTS_THEN2 (LABEL_TAC "ex")
       (LABEL_TAC "co")))))) THEN
  SUBGOAL_THEN
   `finitely_generated_extension
     (k:A ring,modular_function_field_bar k (h:real->A) (N * p))
     (laurent_const k)`
  (LABEL_TAC "fg") THENL
   [USE_THEN "ex" (X_CHOOSE_THEN
     `z:((1->num)->A)#((1->num)->A)->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
    EXISTS_TAC `z:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; l1; `laurent_const (k:A ring)`; `p:num`;
                 `j:num`] CURVE_PIC0_PRIME_POWER_TORSION_CARD) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tfin") (LABEL_TAC "tcard")) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N * p`; `p EXP j`]
    MODULAR_FUNCTION_FIELD_BAR_WEIL_PAIRING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    X_CHOOSE_THEN (fst(dest_exists(concl th))) (LABEL_TAC "pe") th) THEN
  mg_ip_count_labels_then ["ac"; "al"; "nz"; "pp"; "p2"; "pn"; "vl"]
   (fun ths ->
    let b7 = end_itlist CONJ ths in
    LABEL_TAC "fsub" (REWRITE_RULE[jzero] (SPEC `p EXP j`
      (MATCH_MP MG_IP_FIN_SUBGROUP_OF_INSTANCE
        (MATCH_MP MG_IP_INSTANCE_EXISTS b7)))) THEN
    LABEL_TAC "p3" (REWRITE_RULE[jzero] (el 1 (CONJUNCTS
      (CONV_RULE(TOP_DEPTH_CONV let_CONV) (MATCH_MP MG_IP_P3 b7)))))) THEN
  SUBGOAL_THEN
   `!a. a IN mg_ip_fin (k:A ring) h N p (v,m) (p EXP j)
        ==> group_pow
             (curve_pic0 (k,modular_function_field_bar k h (N * p))
                         (laurent_const k)) a (p EXP j) =
            group_id
             (curve_pic0 (k,modular_function_field_bar k h (N * p))
                         (laurent_const k))`
  (LABEL_TAC "fkil") THENL
   [REWRITE_TAC[GSYM jzero] THEN MESON_TAC[MG_IP_FIN_SUBSET_TORSION];
    ALL_TAC] THEN
  mg_ip_count_labels_then
   ["ac"; "chz"; "fex"; "ex"; "co"; "pp"; "pe"; "fsub"; "fkil"] (fun ths ->
    MP_TAC(MATCH_MP CURVE_WEIL_ORTHOGONAL_PRIME_POWER_CARD_LE
      (end_itlist CONJ ths))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ffin") (LABEL_TAC "le")) THEN
  USE_THEN "ffin" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "tcard" (SUBST1_TAC o SYM) THEN
  USE_THEN "le" (fun th ->
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC (rand(concl th)) THEN
    CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC]) THEN
  REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
  MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "p3" MATCH_MP_TAC THEN
    USE_THEN "pe" (fun th -> EXISTS_TAC (rand(concl th))) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `mg_ip_fin (k:A ring) h N p (v,m) (p EXP j)` THEN
    ASM_REWRITE_TAC[MG_IP_TORIC_SUBSET_FIN]]);;

(* ------------------------------------------------------------------------- *)
(* THE COUNT. With c the exponent of step (2) and, for each j, cs the        *)
(* classes killed by p^j of the subgroup of MG_IP_COUNT_WILD: the fifteen    *)
(* clauses that MG_IP_P8_OF_COUNT asks for, with d = 2 * g * c,              *)
(* u = 2 * g0 * j and s = (mm - 1) * j.                                      *)
(* ------------------------------------------------------------------------- *)

let MG_IP_COUNT_DATUM = prove
 (`!(k:A ring) (h:real->A) N p v m.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
     ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p
     ==> ?c d. !j. ?u s cs.
        mg_ip_fin k h N p (v,m) (p EXP j) subgroup_of jzero k h (N * p) /\
        FINITE (mg_ip_fin k h N p (v,m) (p EXP j)) /\
        (!x. x IN mg_ip_fin k h N p (v,m) (p EXP j)
             ==> group_pow (jzero k h (N * p)) x (p EXP j) =
                 group_id (jzero k h (N * p))) /\
        mg_ip_toric k h N p (v,m) (p EXP j) subgroup_of
        jzero k h (N * p) /\
        mg_ip_toric k h N p (v,m) (p EXP j) SUBSET
        mg_ip_fin k h N p (v,m) (p EXP j) /\
        cs subgroup_of jzero k h (N * p) /\
        cs SUBSET mg_ip_fin k h N p (v,m) (p EXP j) /\
        (!x. x IN mg_ip_toric k h N p (v,m) (p EXP j)
             ==> degeneracy_pushforward_pair k h N p 0 x =
                 group_id (jzero k h N) /\
                 degeneracy_pushforward_pair k h N p 1 x =
                 group_id (jzero k h N)) /\
        (!x. x IN mg_ip_fin k h N p (v,m) (p EXP j) /\
             degeneracy_pushforward_pair k h N p 0 x =
             group_id (jzero k h N) /\
             degeneracy_pushforward_pair k h N p 1 x =
             group_id (jzero k h N)
             ==> group_pow (jzero k h (N * p)) x (p EXP c) IN cs) /\
        CARD (IMAGE (degeneracy_pushforward_pair k h N p 0)
                    (mg_ip_fin k h N p (v,m) (p EXP j))) <= p EXP u /\
        CARD (IMAGE (degeneracy_pushforward_pair k h N p 1)
                    (mg_ip_fin k h N p (v,m) (p EXP j))) <= p EXP u /\
        CARD cs <= p EXP s /\
        FINITE {x | x IN group_carrier (jzero k h (N * p)) /\
                    group_pow (jzero k h (N * p)) x (p EXP c) =
                    group_id (jzero k h (N * p))} /\
        CARD {x | x IN group_carrier (jzero k h (N * p)) /\
                  group_pow (jzero k h (N * p)) x (p EXP c) =
                  group_id (jzero k h (N * p))} <= p EXP d /\
        p EXP (2 * u + 2 * s) <=
        CARD (mg_ip_fin k h N p (v,m) (p EXP j)) *
        CARD (mg_ip_toric k h N p (v,m) (p EXP j))`,
  let stp = mg_ip_count_step in
  let xv = `x:(((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`
  and b7 = ["ac"; "al"; "nz"; "pp"; "p2"; "pn"; "vl"] in
  let card_tac labs e lab =
    mg_ip_count_labels_then labs (fun ths ->
      LABEL_TAC lab (REWRITE_RULE[HAS_SIZE] (SPEC e
        (MATCH_MP CURVE_PIC0_PRIME_POWER_TORSION_CARD
          (end_itlist CONJ ths))))) in
  (* the image of fin (p^j) under a push forward lies in J0[p^j] *)
  let img_tac hl =
    USE_THEN "t0" (fun th ->
      SUBST1_TAC(SYM(CONJUNCT2 th)) THEN MATCH_MP_TAC CARD_SUBSET THEN
      REWRITE_TAC[CONJUNCT1 th]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; GSYM jzero] THEN
    X_GEN_TAC xv THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP MG_IP_FIN_SUBSET_TORSION) THEN
    USE_THEN hl (fun hm -> CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_CARRIER_IMP THEN
      EXISTS_TAC `jzero (k:A ring) (h:real->A) (N * p)` THEN
      ASM_REWRITE_TAC[hm];
      MP_TAC(SPECL [xv; `p EXP j`] (MATCH_MP GROUP_HOMOMORPHISM_POW hm)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2(REWRITE_RULE[group_homomorphism] hm))]])
  in
  REPEAT GEN_TAC THEN INTRO_TAC "ac al nz pp p2 pn vl" THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`; `p:num`; `v:A->bool`;
                 `m:A->bool`] MG_IP_COVER_EXPAND) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MG_IP_INSTANCE_EXISTS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (LABEL_TAC "ce" o CONJUNCT1)) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  (* the curve of the level N; the lemmas at the instance *)
  mg_ip_count_labels_then ["ac"; "al"; "nz"] (fun ths ->
    let c = CONJUNCTS(MATCH_MP MODULAR_FUNCTION_FIELD_BAR_CURVE_FACTS
              (end_itlist CONJ ths)) in
    LABEL_TAC "fk" (el 0 c) THEN LABEL_TAC "hh" (el 1 c) THEN
    LABEL_TAC "chz" (el 2 c) THEN LABEL_TAC "fex" (el 3 c) THEN
    LABEL_TAC "ex" (el 4 c) THEN LABEL_TAC "co" (el 5 c)) THEN
  SUBGOAL_THEN
   `finitely_generated_extension
     (k:A ring,modular_function_field_bar k (h:real->A) N) (laurent_const k)`
  (LABEL_TAC "fg") THENL
   [USE_THEN "ex" (X_CHOOSE_THEN
     `z:((1->num)->A)#((1->num)->A)->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
    EXISTS_TAC `z:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  mg_ip_count_labels_then (b7 @ ["ce"]) (fun ths ->
    let b8 = end_itlist CONJ ths in
    let s2 = stp "s2" (fun () -> MATCH_MP MG_IP_COUNT_STEP2 b8)
    and wl = stp "wl" (fun () -> MATCH_MP MG_IP_COUNT_WILD b8)
    and gn = stp "gn" (fun () -> MATCH_MP MG_IP_COUNT_GENUS b8)
    and cov = stp "cov" (fun () -> MATCH_MP MG_IP_COUNT_COVERING b8) in
    let bs = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE cov) in
    LABEL_TAC "cov" cov THEN LABEL_TAC "sbs" (CONJUNCT1 wl) THEN
    LABEL_TAC "wj" (CONJUNCT2 wl) THEN LABEL_TAC "m0" (CONJUNCT1 gn) THEN
    LABEL_TAC "gn" (CONJUNCT2 gn) THEN
    LABEL_TAC "co1" (el 2 bs) THEN LABEL_TAC "fg1" (el 3 bs) THEN
    X_CHOOSE_THEN `c0:num` (LABEL_TAC "s2") s2) THEN
  mg_ip_count_labels_then ["fk"; "hh"; "nz"; "pp"] (fun ths ->
    let hm = MATCH_MP DEGENERACY_PUSHFORWARD_PAIR_HOMOMORPHISM
               (end_itlist CONJ ths) in
    LABEL_TAC "ha" (SPEC `0` hm) THEN LABEL_TAC "hb" (SPEC `1` hm)) THEN
  SUBGOAL_THEN `abelian_group (jzero (k:A ring) (h:real->A) (N * p))`
  (LABEL_TAC "ab1") THENL
   [REWRITE_TAC[jzero] THEN MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
    USE_THEN "cov" (fun th -> REWRITE_TAC
     [el 1 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))]);
    ALL_TAC] THEN
  EXISTS_TAC `c0:num` THEN
  EXISTS_TAC
   `2 * curve_genus (k:A ring,modular_function_field_bar k (h:real->A) (N * p))
                    (laurent_const k) * c0` THEN
  X_GEN_TAC `j:num` THEN
  mg_ip_count_labels_then b7 (fun ths ->
    let pr = stp "pr" (fun () -> SPEC `j:num`
      (MATCH_MP MG_IP_COUNT_PAIRING (end_itlist CONJ ths))) in
    LABEL_TAC "ffin" (CONJUNCT1 pr) THEN LABEL_TAC "pair" (CONJUNCT2 pr)) THEN
  card_tac ["ac"; "chz"; "fg"; "co"; "pp"] `j:num` "t0" THEN
  card_tac ["ac"; "chz"; "fg1"; "co1"; "pp"] `c0:num` "t1" THEN
  EXISTS_TAC
   `2 * curve_genus (k:A ring,modular_function_field_bar k (h:real->A) N)
                    (laurent_const k) * j` THEN
  EXISTS_TAC `(mm - 1) * j` THEN
  USE_THEN "wj" (fun th ->
    EXISTS_TAC (rand(lhand(concl(SPEC `j:num` th))))) THEN
  REPEAT CONJ_TAC THENL
   [(* 1: fin (p^j) is a subgroup *)
    mg_ip_count_labels_then b7 (fun ths -> MATCH_ACCEPT_TAC
     (MATCH_MP MG_IP_FIN_SUBGROUP_OF_INSTANCE
       (MATCH_MP MG_IP_INSTANCE_EXISTS (end_itlist CONJ ths))));
    (* 2: it is finite *)
    USE_THEN "ffin" ACCEPT_TAC;
    (* 3: it is killed by p^j *)
    MESON_TAC[MG_IP_FIN_SUBSET_TORSION];
    (* 4: toric (p^j) is a subgroup *)
    mg_ip_count_labels_then b7 (fun ths -> MATCH_MP_TAC
     (el 2 (CONJUNCTS(CONV_RULE(TOP_DEPTH_CONV let_CONV)
       (MATCH_MP MG_IP_P3 (end_itlist CONJ ths)))))) THEN
    ASM_REWRITE_TAC[EXP_EQ_0];
    (* 5: toric (p^j) lies in fin (p^j) *)
    REWRITE_TAC[MG_IP_TORIC_SUBSET_FIN];
    (* 6: cs is a subgroup *)
    MATCH_MP_TAC SUBGROUP_OF_LOWER_ORDER_SUBGROUP THEN
    USE_THEN "ab1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sbs" ACCEPT_TAC;
    (* 7: cs lies in fin (p^j) *)
    USE_THEN "ce" (fun th ->
      REWRITE_TAC[CONJUNCT1(MATCH_MP MG_IP_PARTS th)]) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_CURVE_COVER_FIN; jzero] THEN
    X_GEN_TAC xv THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "sbs" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; jzero] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    (* 8: both push forwards are trivial on toric (p^j) *)
    X_GEN_TAC xv THEN DISCH_TAC THEN MATCH_MP_TAC MG_IP_COUNT_TORIC THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `p EXP j`] THEN
    ASM_REWRITE_TAC[];
    (* 9: step (2) *)
    X_GEN_TAC xv THEN INTRO_TAC "xf ax bx" THEN
    USE_THEN "xf" (fun th ->
      let c = MATCH_MP MG_IP_FIN_SUBSET_TORSION th in
      LABEL_TAC "xc" (CONJUNCT1 c) THEN LABEL_TAC "xp" (CONJUNCT2 c)) THEN
    USE_THEN "xf" MP_TAC THEN
    USE_THEN "ce" (fun th ->
      REWRITE_TAC[CONJUNCT1(MATCH_MP MG_IP_PARTS th)]) THEN
    REWRITE_TAC[IN_CURVE_COVER_FIN] THEN
    DISCH_THEN(LABEL_TAC "gx" o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[jzero] THEN USE_THEN "cov" (fun th ->
        MATCH_MP_TAC(MATCH_MP CURVE_COVER_GOOD_CLASS_POW th)) THEN
      USE_THEN "gx" ACCEPT_TAC;
      mg_ip_count_labels_then ["s2"; "xf"; "ax"; "bx"] (fun ths ->
        ACCEPT_TAC(MATCH_MP (hd ths) (end_itlist CONJ (tl ths))));
      USE_THEN "ha" (fun hm ->
        ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW hm; GROUP_POW_ID]);
      USE_THEN "hb" (fun hm ->
        ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW hm; GROUP_POW_ID]);
      USE_THEN "xc" (fun th -> SUBST1_TAC
       (SPECL [`p EXP c0`; `p EXP j`] (MATCH_MP GROUP_POW_POW_SWAP th))) THEN
      ASM_REWRITE_TAC[GROUP_POW_ID]];
    (* 10, 11: the images of the push forwards *)
    img_tac "ha";
    img_tac "hb";
    (* 12: the count of cs *)
    USE_THEN "wj" (fun th -> ACCEPT_TAC(CONJUNCT2(SPEC `j:num` th)));
    (* 13, 14: the classes killed by p^c *)
    REWRITE_TAC[jzero] THEN USE_THEN "t1" (fun th -> REWRITE_TAC[th]);
    REWRITE_TAC[jzero] THEN
    USE_THEN "t1" (fun th -> REWRITE_TAC[th; LE_REFL]);
    (* 15: the pairing and the genus *)
    SUBGOAL_THEN
     `2 * (2 * curve_genus
                (k:A ring,modular_function_field_bar k (h:real->A) N)
                (laurent_const k) * j) +
      2 * ((mm - 1) * j) =
      2 * curve_genus
           (k:A ring,modular_function_field_bar k (h:real->A) (N * p))
           (laurent_const k) * j`
    SUBST1_TAC THENL
     [USE_THEN "gn" MP_TAC THEN USE_THEN "m0" MP_TAC THEN
      SPEC_TAC
       (`curve_genus
          (k:A ring,modular_function_field_bar k (h:real->A) (N * p))
          (laurent_const k)`,`g1:num`) THEN
      SPEC_TAC
       (`curve_genus
          (k:A ring,modular_function_field_bar k (h:real->A) N)
          (laurent_const k)`,`g0:num`) THEN
      REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `g1 = 2 * g0 + (mm - 1)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      SPEC_TAC(`mm - 1`,`t:num`) THEN GEN_TAC THEN CONV_TAC NUM_RING;
      USE_THEN "pair" ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* THE FINITE PART FIXED BY THE SQUARE OF U_p: a fixed power of p carries it *)
(* into the toric part.                                                      *)
(* ------------------------------------------------------------------------- *)

let MG_IP_P8 = prove
 (`!(k:A ring) (h:real->A) (N:num) (p:num) v m.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p
    ==> ?c. !j x. x IN mg_ip_fin k h N p (v,m) (p EXP j) /\
                  hecke_module_bar k h (N * p) (hecke_gen p)
                    (hecke_module_bar k h (N * p) (hecke_gen p) x) = x
                  ==> group_pow (jzero k h (N * p)) x (p EXP c) IN
                      mg_ip_toric k h N p (v,m) (p EXP j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MG_IP_P8_OF_COUNT THEN
  FIRST_ASSUM(fun th -> ACCEPT_TAC(end_itlist CONJ
    (CONJUNCTS th @ [MATCH_MP MG_IP_COUNT_DATUM th]))));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ip_count_saved_interface;;
type_invention_error := mg_ip_count_saved_tie;;
