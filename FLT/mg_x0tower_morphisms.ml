(* ========================================================================= *)
(* THE TOWER X_0(N q l) OVER X_0(N q) AT q: THE TWO DEGENERACY MAPS ARE      *)
(* MORPHISMS OF THE COVERINGS BY TWO CHARTS.                                 *)
(*                                                                           *)
(* For primes q and l, l other than q, and N prime to q, the function field  *)
(* of X_0(N q) over k0 embeds into that of X_0(N q l) in two ways: by the    *)
(* inclusion and by the substitution f(q) -> f(q^l) (the two degeneracy maps *)
(* of the Hecke correspondence of l). Both function fields have coverings by *)
(* two charts at q (X0NQ_COVERING_EXPLICIT of FLT/mg_x0model_cover.ml,       *)
(* for the second field at the level N l in the place of N).                 *)
(* FLT/mg_x0tower_incl.ml has the first map as a morphism of these           *)
(* coverings (X0NQ_TOWER_MORPHISM_INCL). Here:                               *)
(*  - X0NQ_TOWER_MORPHISM_SUBST: the substitution is a morphism of the       *)
(*    coverings (curve_cover_morphism of FLT/mg_cover_corr_defs.ml)          *)
(*    with the substitution f(q) -> f(q^l) over the residue field k as the   *)
(*    residue map on both charts;                                            *)
(*  - X0NQ_TOWER_MORPHISMS: the two morphisms in one statement, for any data *)
(*    of the two coverings. With the fundamental identities and the push     *)
(*    forward of principal divisors these are the two halves of the Hecke    *)
(*    correspondence of l as a correspondence of coverings (the operator     *)
(*    pulls back along the substitution and pushes forward along the         *)
(*    inclusion);                                                            *)
(*  - X0NQ_TOWER_SS_PLACES_RESTRICT: a place of X_0(N l) over k is           *)
(*    supersingular exactly when its restriction along the inclusion is, and *)
(*    exactly when its restriction along the substitution is.                *)
(* The proof for the substitution is that for the inclusion (the common      *)
(* part X0NQ_TOWER_SETUP_TAC and X0NQ_TOWER_MORPHISM_ALONG of FLT/           *)
(* mg_x0tower_incl.ml), with one more input: a place of X_0(N l) is          *)
(* supersingular exactly when its restriction along the substitution is      *)
(* (X0NQ_TOWER_SS_PLACES_SUBST of FLT/mg_x0tower_sssubst.ml: the unit        *)
(* Delta / Delta(q^l) has no zero and no pole where j is finite). The prime  *)
(* l may divide N.                                                           *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

let mg_x0tower_morphisms_saved_tie = !type_invention_error;;
(* The needs lines. The covering vocabulary comes first: its files of glued  *)
(* curves use the name places as a variable and must be read before          *)
(* ANT/number_field_places.ml, which the files of the model bring. The lines *)
(* with priorities put files into the numeral priorities of their own fresh  *)
(* loads.                                                                    *)
type_invention_error := false;;
needs "FLT/mg_cover_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0tower_incl.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/mg_x0tower_sssubst.ml";;
type_invention_error := true;;

let mg_x0tower_morphisms_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* THE SUBSTITUTION IS A MORPHISM OF THE COVERINGS. Under the same           *)
(* antecedent the substitution f(q) -> f(q^l) of the function fields over k0 *)
(* is a morphism of the coverings, with the substitution f(q) -> f(q^l) over *)
(* k as the residue map on both charts and some map of the crossings. It     *)
(* uses X0NQ_TOWER_SS_PLACES_SUBST of FLT/mg_x0tower_sssubst.ml.             *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TOWER_MORPHISM_SUBST = prove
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
   ==> ?pf.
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
        (laurent_qexpand k l,laurent_qexpand k l,pf)
        (laurent_qexpand k0 l,I)`,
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
    USE_THEN "cov'" ACCEPT_TAC; USE_THEN "faq" ACCEPT_TAC;
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LAURENT_QEXPAND_CONST THEN
    ASM_REWRITE_TAC[];
    USE_THEN "fq" ACCEPT_TAC; USE_THEN "sq" ACCEPT_TAC;
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    USE_THEN "chs" (fun th -> ASM_SIMP_TAC[th]);
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    USE_THEN "chs" (fun th -> ASM_SIMP_TAC[th]);
    GEN_TAC THEN DISCH_TAC THEN
    TOWER_SPECL_TAC ["k"; "q"; "N"; "l"; "y"] X0NQ_TOWER_SS_PLACES_SUBST
      MP_TAC THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    GEN_TAC THEN DISCH_TAC THEN
    TOWER_SPECL_TAC ["k"; "q"; "N"; "l"; "y"] X0NQ_TOWER_FROB_RESTRICT
      MP_TAC THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    USE_THEN "dgq" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* THE TWO MORPHISMS OF THE TOWER, with their two maps of the crossings: the *)
(* two theorems together, in the form that takes the conclusions of the two  *)
(* covering theorems as they are.                                            *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TOWER_MORPHISMS = prove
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
   ==> ?pe pf.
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
        (I,I,pe) (I,I) /\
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
        (laurent_qexpand k l,laurent_qexpand k l,pf)
        (laurent_qexpand k0 l,I)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `pe:num->num` o
    MATCH_MP X0NQ_TOWER_MORPHISM_INCL) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `pf:num->num` o
    MATCH_MP X0NQ_TOWER_MORPHISM_SUBST) THEN
  MAP_EVERY EXISTS_TAC [`pe:num->num`; `pf:num->num`] THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0tower_morphisms_saved_interface;;
type_invention_error := mg_x0tower_morphisms_saved_tie;;
