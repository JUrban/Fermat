(* ========================================================================= *)
(* THE TOWER X_0(N q l) OVER X_0(N q) AT q: THE INCLUSION OF THE FUNCTION    *)
(* FIELDS IS A MORPHISM OF THE COVERINGS BY TWO CHARTS.                      *)
(*                                                                           *)
(* For primes q and l, l other than q, and N prime to q, the function field  *)
(* of X_0(N q) over k0 lies in that of X_0(N q l). Both have coverings by    *)
(* two charts at q (X0NQ_COVERING_EXPLICIT of FLT/mg_x0model_cover.ml,       *)
(* for the second field at the level N l in the place of N), with the        *)
(* residue curves X_0(N) and X_0(N l) over the residue field k, the          *)
(* supersingular places as nodes and Frobenius between the two nodes of a    *)
(* crossing. X0NQ_TOWER_MORPHISM_INCL: the                                   *)
(* inclusion is a morphism of these coverings (curve_cover_morphism of       *)
(* FLT/mg_cover_corr_defs.ml) with the residue maps (I,I), for any data      *)
(* of the two coverings: the first of the two degeneracy maps of the Hecke   *)
(* correspondence of l. The second, the substitution f(q) -> f(q^l), is in   *)
(* FLT/mg_x0tower_morphisms.ml.                                              *)
(*                                                                           *)
(* How the proof goes. X0NQ_TOWER_MORPHISM_ALONG is the theorem for one map  *)
(* of the tower and abstract charts: the place clauses of a morphism follow  *)
(* from the charts (CURVE_COVER_MORPHISM_OF_CHARTS_NODE_MAP of FLT/          *)
(* mg_cover_corr_nodes.ml), the group of divisor classes of degree 0 over    *)
(* k0 being divisible and the fundamental identities holding by              *)
(* separability. Its hypotheses for the inclusion:                           *)
(*  - the charts of the two levels are compatible                            *)
(*    (X0NQ_TOWER_CHARTS_RESIDUE of FLT/mg_x0tower_charts.ml);               *)
(*  - the residue map is finite and separable, has the degree of the map     *)
(*    over k0, and the restriction of places commutes with Frobenius         *)
(*    (X0NQ_TOWER_RESIDUE_MAPS, X0NQ_TOWER_DEGREES_EQ,                       *)
(*    X0NQ_TOWER_FROB_RESTRICT of FLT/mg_x0tower_residue.ml);                *)
(*  - a place of X_0(N l) is supersingular exactly when its restriction is   *)
(*    (X0NQ_TOWER_SS_PLACES_INCL of FLT/mg_x0tower_ssplaces.ml).             *)
(* X0NQ_TOWER_SETUP_TAC is the common first part of the proofs for the two   *)
(* maps. The prime l may divide N.                                           *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0tower_incl_saved_tie = !type_invention_error;;
(* The needs lines. The covering vocabulary comes first: its files of glued  *)
(* curves use the name places as a variable and must be read before          *)
(* ANT/number_field_places.ml, which the files of the model bring. The lines *)
(* with priorities put files into the numeral priorities of their own fresh  *)
(* loads.                                                                    *)
type_invention_error := false;;
needs "FLT/mg_cover_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_corr_nodes.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
prioritize_int();;
needs "Library/integer.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_cover_base.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_doms.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "FLT/mg_x0tower_charts.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/modcurve_heckecfinite.ml";;
type_invention_error := false;;
needs "FLT/mg_x0tower_ssplaces.ml";;
type_invention_error := true;;

let mg_x0tower_incl_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;


(* ========================================================================= *)
(* THE TWO MAPS OF THE TOWER AS MORPHISMS OF THE COVERINGS.                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* One map of the tower. Two coverings of the function fields of the levels  *)
(* N q and (N q) l over k0 with the residue curves X_0(N) and X_0(N l) over  *)
(* k, the supersingular places as the nodes of both charts and Frobenius     *)
(* between the two nodes of a crossing; al a finite embedding of the         *)
(* function fields that fixes the constants, ph a finite separable           *)
(* embedding of the residue curves compatible with the charts; a place of    *)
(* X_0(N l) is supersingular exactly when its restriction along ph is, and   *)
(* the restriction commutes with Frobenius; equal degrees. Then al is a      *)
(* morphism of the coverings with the residue maps (ph,ph) (the theorem of   *)
(* FLT/mg_cover_corr_nodes.ml; the group of divisor classes of degree        *)
(* 0 is divisible in characteristic 0, and both fundamental identities hold  *)
(* by separability).                                                         *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TOWER_MORPHISM_ALONG = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q l v abv pv (red:B->A)
    w1 r1 dom1 pm1 w2 r2 dom2 pm2 mm adom t1 t2 qe wd xs
    w1' r1' dom1' pm1' w2' r2' dom2' pm2' mm' adom' t1' t2' qe' wd' xs'
    al ph.
        ring_char k0 = 0 /\ field k /\ prime q /\ ring_char k = q /\
        ~(N = 0) /\ ~(q divides N) /\ prime l /\ ~(l = q) /\
        IMAGE red v = ring_carrier k /\
        curve_two_component_covering
          (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0)
          (v,abv,pv) (x0_function_field k N,laurent_const k o red)
          (w1,r1) (dom1,ss_places q N k,pm1)
          (w2,r2) (dom2,ss_places q N k,pm2)
          mm (adom,t1,t2,qe,wd)
          (xs,(\e. IMAGE (FST(arith_frob_c k q N)) (xs e))) /\
        curve_two_component_covering
          (k0,modular_function_field_bar k0 hq ((N * q) * l))
          (laurent_const k0)
          (v,abv,pv) (x0_function_field k (N * l),laurent_const k o red)
          (w1',r1') (dom1',ss_places q (N * l) k,pm1')
          (w2',r2') (dom2',ss_places q (N * l) k,pm2')
          mm' (adom',t1',t2',qe',wd')
          (xs',(\e. IMAGE (FST(arith_frob_c k q (N * l))) (xs' e))) /\
        finite_extension
          (modular_function_field_bar k0 hq (N * q),
           modular_function_field_bar k0 hq ((N * q) * l)) al /\
        (!c. c IN ring_carrier k0
             ==> al(laurent_const k0 c) = laurent_const k0 c) /\
        finite_extension
          (x0_function_field k N,x0_function_field k (N * l)) ph /\
        separable_extension
          (x0_function_field k N,x0_function_field k (N * l)) ph /\
        (!f. f IN w1 ==> al f IN w1' /\ r1'(al f) = ph(r1 f)) /\
        (!f. f IN w2 ==> al f IN w2' /\ r2'(al f) = ph(r2 f)) /\
        (!y. curve_place (k,x0_function_field k (N * l)) (laurent_const k) y
             ==> ({c | c IN ring_carrier(x0_function_field k N) /\
                       ph c IN y} IN ss_places q N k <=>
                  y IN ss_places q (N * l) k)) /\
        (!y. curve_place (k,x0_function_field k (N * l)) (laurent_const k) y
             ==> {c | c IN ring_carrier(x0_function_field k N) /\
                      ph c IN IMAGE (FST(arith_frob_c k q (N * l))) y} =
                 IMAGE (FST(arith_frob_c k q N))
                   {c | c IN ring_carrier(x0_function_field k N) /\
                        ph c IN y}) /\
        extension_degree
          (x0_function_field k N,x0_function_field k (N * l)) ph =
        extension_degree
          (modular_function_field_bar k0 hq (N * q),
           modular_function_field_bar k0 hq ((N * q) * l)) al
        ==> ?pe. curve_cover_morphism
                  (k0,modular_function_field_bar k0 hq (N * q))
                  (laurent_const k0) abv (x0_function_field k N)
                  (w1,r1) (dom1,pm1) (w2,r2) (dom2,pm2) mm adom
                  (xs,(\e. IMAGE (FST(arith_frob_c k q N)) (xs e)))
                  (modular_function_field_bar k0 hq ((N * q) * l))
                  (laurent_const k0) (x0_function_field k (N * l))
                  (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2') mm' adom'
                  (xs',(\e. IMAGE (FST(arith_frob_c k q (N * l))) (xs' e)))
                  (ph,ph,pe) (al,I)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ch0 fk pq ch n0 qn pl lq im cov cov' fal alc fph sph c1 c2 \
             nd fr deg" THEN
  USE_THEN "cov" (MP_TAC o MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "fe" (el 0 ths) THEN LABEL_TAC "ac0" (el 1 ths) THEN
    LABEL_TAC "co" (el 2 ths) THEN LABEL_TAC "fg" (el 3 ths)) THEN
  SUBGOAL_THEN `~(N * l = 0)` (LABEL_TAC "nl") THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  (* the classes of degree 0 of the lower field are divisible                *)
  SUBGOAL_THEN
   `!n x. ~(n = 0) /\
          x IN group_carrier(curve_pic0
            (k0,modular_function_field_bar (k0:B ring) hq (N * q))
            (laurent_const k0))
          ==> ?y. y IN group_carrier(curve_pic0
                    (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0)) /\
                  group_pow (curve_pic0
                    (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0)) y n = x`
  (LABEL_TAC "div") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PIC0_DIVISIBLE THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `laurent_const (k0:B ring)`] CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MP_TAC(ISPECL
       [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
        `laurent_const (k0:B ring)`] FIELD_EXTENSION_CHAR0_PERFECT) THEN
      ASM_REWRITE_TAC[];
      MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]];
    ALL_TAC] THEN
  (* the two fundamental identities: both maps are separable                 *)
  SUBGOAL_THEN
   `curve_fundamental_identity
     (k0,modular_function_field_bar (k0:B ring) hq (N * q),
      modular_function_field_bar k0 hq ((N * q) * l)) (laurent_const k0) al`
  (LABEL_TAC "fia") THENL
   [MATCH_MP_TAC CURVE_FUNDAMENTAL_IDENTITY_SEPARABLE THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    USE_THEN "fe" (MP_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE o
      CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_fundamental_identity
     (subfield_generated (x0_function_field (k:A ring) N)
        (IMAGE (laurent_const k o (red:B->A)) v),
      x0_function_field k N,x0_function_field k (N * l)) I ph`
  (LABEL_TAC "fip") THENL
   [MATCH_MP_TAC CURVE_FUNDAMENTAL_IDENTITY_SEPARABLE THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    USE_THEN "fph" (MP_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  (* a place of the upper residue curve over its constants is one over k     *)
  SUBGOAL_THEN
   `curve_place
     (subfield_generated (x0_function_field (k:A ring) (N * l))
        (IMAGE (laurent_const k o (red:B->A)) v),
      x0_function_field k (N * l)) I =
    curve_place (k,x0_function_field k (N * l)) (laurent_const k)`
  (LABEL_TAC "pc") THENL
   [MATCH_MP_TAC(MATCH_MP (TAUT `(a ==> b /\ c) ==> a ==> b`)
      (SPEC_ALL CURVE_PLACE_CONG_IMAGE)) THEN
    REWRITE_TAC[IMAGE_I; IMAGE_o] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN
    MP_TAC(ISPECL
     [`laurent_const (k:A ring)`; `k:A ring`;
      `x0_function_field (k:A ring) (N * l)`]
     RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MP_TAC(ISPECL [`k:A ring`; `N * l`] X0_FUNCTION_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[field_extension] THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  (* the theorem on coverings with one node set and a node map              *)
  MATCH_MP_TAC CURVE_COVER_MORPHISM_OF_CHARTS_NODE_MAP THEN
  COVER_EXISTS_BY_NAMES_TAC ["v"; "pv"] THEN
  EXISTS_TAC `laurent_const (k:A ring) o (red:B->A)` THEN
  EXISTS_TAC `ss_places q N (k:A ring)` THEN
  COVER_EXISTS_BY_NAMES_TAC ["t1"; "t2"; "qe"; "wd"] THEN
  EXISTS_TAC `IMAGE (FST(arith_frob_c (k:A ring) q N))` THEN
  COVER_EXISTS_BY_NAMES_TAC ["pv"] THEN
  EXISTS_TAC `laurent_const (k:A ring) o (red:B->A)` THEN
  EXISTS_TAC `ss_places q (N * l) (k:A ring)` THEN
  COVER_EXISTS_BY_NAMES_TAC ["t1'"; "t2'"; "qe'"; "wd'"] THEN
  EXISTS_TAC `IMAGE (FST(arith_frob_c (k:A ring) q (N * l)))` THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "cov" ACCEPT_TAC;
    USE_THEN "cov'" ACCEPT_TAC;
    REWRITE_TAC[];
    REWRITE_TAC[];
    USE_THEN "div" ACCEPT_TAC;
    USE_THEN "fal" ACCEPT_TAC;
    REWRITE_TAC[RING_AUTOMORPHISM_I];
    REWRITE_TAC[I_THM] THEN USE_THEN "alc" ACCEPT_TAC;
    REWRITE_TAC[I_THM];
    USE_THEN "fph" ACCEPT_TAC;
    USE_THEN "c1" ACCEPT_TAC;
    USE_THEN "c2" ACCEPT_TAC;
    USE_THEN "pc" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "nd" ACCEPT_TAC;
    GEN_TAC THEN REWRITE_TAC[SS_PLACES; IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> USE_THEN "fr" (fun fr ->
      ACCEPT_TAC(MATCH_MP fr (CONJUNCT1 th))));
    USE_THEN "fia" ACCEPT_TAC;
    USE_THEN "fip" ACCEPT_TAC;
    USE_THEN "deg" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The common first part of the proofs for the two maps: from the            *)
(* antecedent of the theorems below (the base, the two coverings with their  *)
(* tuples) to the facts of the tower, each under a label: the residue field  *)
(* ("chk", "ack"), characteristic 0 of k0 ("ch0"), the residue maps ("fi",   *)
(* "si", "fq", "sq"), the degrees ("dgi", "dgq"), the two maps over k0       *)
(* ("fai", "faq") and the compatible charts ("chs").                         *)
(* ------------------------------------------------------------------------- *)

let (X0NQ_TOWER_SETUP_TAC:tactic) =
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ac alg pq n0 qn vl fk red im ker av ub pl lq sp tup cov \
             ad sp' tup' cov' ad'" THEN
  (* the base *)
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `v:B->bool`;
                 `m:B->bool`; `red:B->A`] X0NQ_COVER_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "chk" (el 4 ths) THEN LABEL_TAC "ack" (el 5 ths)) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  (LABEL_TAC "hq") THENL
   [USE_THEN "alg" MP_TAC THEN REWRITE_TAC[algebraic_extension] THEN
    MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (k0:B ring) = 0` (LABEL_TAC "ch0") THENL
   [MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(l = 0) /\ ~(N * q = 0) /\ ~((N * q) * l = 0) /\
    (N * l) * q = (N * q) * l`
  (CONJUNCTS_THEN2 (LABEL_TAC "l0") (CONJUNCTS_THEN2 (LABEL_TAC "nq")
    (CONJUNCTS_THEN2 (LABEL_TAC "nql") (LABEL_TAC "com")))) THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; MULT_AC] THEN ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  (* the residue maps: finite, separable, of the degrees of the maps over k0 *)
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; `l:num`]
    X0NQ_TOWER_RESIDUE_MAPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fi") (CONJUNCTS_THEN2
    (LABEL_TAC "si") (CONJUNCTS_THEN2 (LABEL_TAC "fq") (LABEL_TAC "sq")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `N:num`;
                 `l:num`] X0NQ_TOWER_DEGREES_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dgi") (LABEL_TAC "dgq")) THEN
  (* the two maps over k0 are finite *)
  SUBGOAL_THEN
   `finite_extension
     (modular_function_field_bar (k0:B ring) hq (N * q),
      modular_function_field_bar k0 hq ((N * q) * l)) I /\
    finite_extension
     (modular_function_field_bar k0 hq (N * q),
      modular_function_field_bar k0 hq ((N * q) * l)) (laurent_qexpand k0 l)`
  (CONJUNCTS_THEN2 (LABEL_TAC "fai") (LABEL_TAC "faq")) THENL
   [SUBGOAL_THEN
     `I = hecke_alpha_bar (k0:B ring) (N * q) l /\
      laurent_qexpand k0 l = hecke_beta_bar k0 (N * q) l`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[FUN_EQ_THM; hecke_alpha_bar; hecke_beta_bar; I_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME;
                 FINITE_ALONG_HECKE_BETA_BAR_OF_PRIME];
    ALL_TAC] THEN
  (* the charts of the two levels are compatible along both maps             *)
  TOWER_SPECL_TAC
   ["k"; "k0"; "hq"; "N"; "q"; "l"; "v"; "m"; "red"; "redbar"; "iota";
    "w1"; "r1"; "w2"; "r2"; "redbar'"; "iota'"; "w1'"; "r1'"; "w2'"; "r2'"]
   X0NQ_TOWER_CHARTS_RESIDUE (fun th ->
     TOWER_LABELS_TAC
      ["fk0"; "ac"; "alg"; "pq"; "n0"; "qn"; "vl"; "fk"; "red"; "im"; "ker";
       "pl"; "lq"; "tup"; "tup'"]
      (fun ths -> LABEL_TAC "chs" (MATCH_MP th (end_itlist CONJ ths))));;

(* ------------------------------------------------------------------------- *)
(* THE INCLUSION IS A MORPHISM OF THE COVERINGS. For primes q and l, l other *)
(* than q, N prime to q, and any data of the coverings by two charts of the  *)
(* function fields of the levels N q and (N q) l (the conclusions of         *)
(* X0NQ_COVERING_EXPLICIT at the levels N and N l): the                      *)
(* inclusion of the function fields is a morphism of the coverings with the  *)
(* residue maps (I,I) and some map of the crossings. The prime l may divide  *)
(* N.                                                                        *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TOWER_MORPHISM_INCL = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q l v m (red:B->A) abv
   (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool))
   (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs
   (sp':((((1->num)->B)#((1->num)->B)->bool)->bool)->
       ((((1->num)->A)#((1->num)->A)->bool)->bool))
   (sppic':(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
   redbar' iota' w1' r1' w2' r2' mm' adom' t1' t2' qe' wd' xs'.
   field k0 /\ algebraically_closed_field k0 /\
   algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
   ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\ field k /\
   ring_homomorphism(subring_generated k0 v,k) red /\
   IMAGE red v = ring_carrier k /\
   (!a. a IN v ==> (red a = ring_0 k <=>
                    a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
   absolute_value k0 abv /\
   (!a. a IN ring_carrier k0 ==> (a IN v <=> abv a <= &1)) /\
   prime l /\ ~(l = q) /\
   place_specialization k k0 hq N q v m red sp sppic /\
   prolongation_tuple k k0 hq q N v red (k,red)
     (redbar,iota,(w1,r1),(w2,r2)) /\
   curve_two_component_covering
     (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0)
     (v,abv,ring_of_num k0 q)
     (x0_function_field k N,laurent_const k o red)
     (w1,iota o r1)
     (({U | curve_place
             (k0,modular_function_field_bar k0 hq (N * q))
             (laurent_const k0) U /\
           place_spec_strict_fst k k0 hq N q sp U} UNION
      x0nq_fixed_dom_fst k k0 hq N q v red sp
        (ss_places q N k)),
      ss_places q N k,
      place_spec_reduce_fst k0 hq N q sp)
     (w2,iota o r2)
     (({U | curve_place
             (k0,modular_function_field_bar k0 hq (N * q))
             (laurent_const k0) U /\
           place_spec_strict_snd k k0 hq N q sp U} UNION
      x0nq_fixed_dom_snd k k0 hq N q v red sp
        (ss_places q N k)),
      ss_places q N k,
      place_spec_reduce_snd k0 hq N q sp)
     mm (adom,t1,t2,qe,wd)
     (xs,(\e. IMAGE (FST(arith_frob_c k q N)) (xs e))) /\
   (!e. e < mm
        ==> adom e =
            {W | curve_place
                  (k0,modular_function_field_bar k0 hq (N * q))
                  (laurent_const k0) W /\
                 place_spec_reduce_fst k0 hq N q sp W = xs e} /\
            wd e = place_width_char k q N (xs e)) /\
   place_specialization k k0 hq (N * l) q v m red sp' sppic' /\
   prolongation_tuple k k0 hq q (N * l) v red (k,red)
     (redbar',iota',(w1',r1'),(w2',r2')) /\
   curve_two_component_covering
     (k0,modular_function_field_bar k0 hq ((N * q) * l)) (laurent_const k0)
     (v,abv,ring_of_num k0 q)
     (x0_function_field k (N * l),laurent_const k o red)
     (w1',iota' o r1')
     (({U | curve_place
             (k0,modular_function_field_bar k0 hq ((N * q) * l))
             (laurent_const k0) U /\
           place_spec_strict_fst k k0 hq (N * l) q sp' U} UNION
      x0nq_fixed_dom_fst k k0 hq (N * l) q v red sp'
        (ss_places q (N * l) k)),
      ss_places q (N * l) k,
      place_spec_reduce_fst k0 hq (N * l) q sp')
     (w2',iota' o r2')
     (({U | curve_place
             (k0,modular_function_field_bar k0 hq ((N * q) * l))
             (laurent_const k0) U /\
           place_spec_strict_snd k k0 hq (N * l) q sp' U} UNION
      x0nq_fixed_dom_snd k k0 hq (N * l) q v red sp'
        (ss_places q (N * l) k)),
      ss_places q (N * l) k,
      place_spec_reduce_snd k0 hq (N * l) q sp')
     mm' (adom',t1',t2',qe',wd')
     (xs',(\e. IMAGE (FST(arith_frob_c k q (N * l))) (xs' e))) /\
   (!e. e < mm'
        ==> adom' e =
            {W | curve_place
                  (k0,modular_function_field_bar k0 hq ((N * q) * l))
                  (laurent_const k0) W /\
                 place_spec_reduce_fst k0 hq (N * l) q sp' W = xs' e} /\
            wd' e = place_width_char k q (N * l) (xs' e))
   ==> ?pe.
     curve_cover_morphism
        (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) abv
        (x0_function_field k N)
        (w1,iota o r1)
        (({U | curve_place
             (k0,modular_function_field_bar k0 hq (N * q))
             (laurent_const k0) U /\
           place_spec_strict_fst k k0 hq N q sp U} UNION
      x0nq_fixed_dom_fst k k0 hq N q v red sp
        (ss_places q N k)),
         place_spec_reduce_fst k0 hq N q sp)
        (w2,iota o r2)
        (({U | curve_place
             (k0,modular_function_field_bar k0 hq (N * q))
             (laurent_const k0) U /\
           place_spec_strict_snd k k0 hq N q sp U} UNION
      x0nq_fixed_dom_snd k k0 hq N q v red sp
        (ss_places q N k)),
         place_spec_reduce_snd k0 hq N q sp)
        mm adom
        (xs,(\e. IMAGE (FST(arith_frob_c k q N)) (xs e)))
        (modular_function_field_bar k0 hq ((N * q) * l)) (laurent_const k0)
        (x0_function_field k (N * l))
        (w1',iota' o r1')
        (({U | curve_place
             (k0,modular_function_field_bar k0 hq ((N * q) * l))
             (laurent_const k0) U /\
           place_spec_strict_fst k k0 hq (N * l) q sp' U} UNION
      x0nq_fixed_dom_fst k k0 hq (N * l) q v red sp'
        (ss_places q (N * l) k)),
         place_spec_reduce_fst k0 hq (N * l) q sp')
        (w2',iota' o r2')
        (({U | curve_place
             (k0,modular_function_field_bar k0 hq ((N * q) * l))
             (laurent_const k0) U /\
           place_spec_strict_snd k k0 hq (N * l) q sp' U} UNION
      x0nq_fixed_dom_snd k k0 hq (N * l) q v red sp'
        (ss_places q (N * l) k)),
         place_spec_reduce_snd k0 hq (N * l) q sp')
        mm' adom'
        (xs',(\e. IMAGE (FST(arith_frob_c k q (N * l))) (xs' e)))
        (I,I,pe) (I,I)`,
  X0NQ_TOWER_SETUP_TAC THEN
  MATCH_MP_TAC X0NQ_TOWER_MORPHISM_ALONG THEN
  COVER_EXISTS_BY_NAMES_TAC ["v"] THEN
  EXISTS_TAC `ring_of_num (k0:B ring) q` THEN
  COVER_EXISTS_BY_NAMES_TAC
   ["red"; "t1"; "t2"; "qe"; "wd"; "t1'"; "t2'"; "qe'"; "wd'"] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "ch0" ACCEPT_TAC; USE_THEN "fk" ACCEPT_TAC;
    USE_THEN "pq" ACCEPT_TAC; USE_THEN "chk" ACCEPT_TAC;
    USE_THEN "n0" ACCEPT_TAC; USE_THEN "qn" ACCEPT_TAC;
    USE_THEN "pl" ACCEPT_TAC; USE_THEN "lq" ACCEPT_TAC;
    USE_THEN "im" ACCEPT_TAC; USE_THEN "cov" ACCEPT_TAC;
    USE_THEN "cov'" ACCEPT_TAC; USE_THEN "fai" ACCEPT_TAC;
    REWRITE_TAC[I_THM];
    USE_THEN "fi" ACCEPT_TAC; USE_THEN "si" ACCEPT_TAC;
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[I_THM; o_THM] THEN
    USE_THEN "chs" (fun th -> ASM_SIMP_TAC[th]);
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[I_THM; o_THM] THEN
    USE_THEN "chs" (fun th -> ASM_SIMP_TAC[th]);
    REWRITE_TAC[I_THM] THEN GEN_TAC THEN DISCH_TAC THEN
    TOWER_SPECL_TAC ["k"; "q"; "N"; "l"; "y"] X0NQ_TOWER_SS_PLACES_INCL
      MP_TAC THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    REWRITE_TAC[I_THM] THEN GEN_TAC THEN DISCH_TAC THEN
    TOWER_SPECL_TAC ["k"; "q"; "N"; "l"; "y"] X0NQ_TOWER_FROB_RESTRICT
      MP_TAC THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    USE_THEN "dgi" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0tower_incl_saved_interface;;
type_invention_error := mg_x0tower_incl_saved_tie;;
