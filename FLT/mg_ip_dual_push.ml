(* ========================================================================= *)
(* THE PRIME p THAT DIVIDES THE LEVEL ONCE: THE TORIC PART OF THE TORSION OF *)
(* J_0(N p) IS KILLED BY THE PUSH FORWARD ALONG BOTH DEGENERACY MAPS TO THE  *)
(* LEVEL N.                                                                  *)
(*                                                                           *)
(* Let k be an algebraically closed field that is algebraic over the         *)
(* rational field through h, N a nonzero number, p an odd prime that does    *)
(* not divide N and (v,m) a place of k over p. For a class u of the toric    *)
(* part mg_ip_toric k h N p (v,m) n (FLT/mg_ip_defs.ml) the push             *)
(* forward of its chosen divisor along hecke_alpha_bar k N p and along       *)
(* hecke_beta_bar k N p has the class 0 in jzero k h N                       *)
(* (MG_IP_TORIC_PUSHFORWARD).                                                *)
(*                                                                           *)
(* This is MG_IP_TORIC_PUSHFORWARD_ALONG of FLT/mg_ip_push_along.ml at       *)
(* the two maps. Both make the function field of the level N p a finite      *)
(* extension of that of the level N, with the fundamental identity and with  *)
(* principal divisors pushed forward to principal divisors                   *)
(* (FLT/modcurve_heckeprime.ml); the pull backs of the classes of the        *)
(* level N along both maps are good for the chosen covering at the place     *)
(* (MG_IP_PULLBACK_FIN of FLT/mg_ip_pull.ml, where an instance of the        *)
(* covering exists; it exists by MG_IP_INSTANCE_EXISTS of FLT/               *)
(* mg_ip_exists.ml). No statement on the commutation of the Hecke operators  *)
(* is used.                                                                  *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_ip_dual_push_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ip_hecke.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_exists.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_cover.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_push_along.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_pull.ml";;
type_invention_error := true;;

let mg_ip_dual_push_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The push forward of the toric part along both degeneracy maps.            *)
(* ------------------------------------------------------------------------- *)

let MG_IP_TORIC_PUSHFORWARD = prove
 (`!(k:A ring) (h:real->A) (N:num) (p:num) v m n u.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
    u IN mg_ip_toric k h N p (v,m) n
    ==> right_coset
          (free_abelian_group
            {w | curve_place (k,modular_function_field_bar k h N)
                             (laurent_const k) w})
          (curve_principal_divisors (k,modular_function_field_bar k h N)
                                    (laurent_const k) INTER
           {c | curve_divisor_degree (k,modular_function_field_bar k h N)
                                     (laurent_const k) c = &0})
          (curve_divisor_pushforward
            (modular_function_field_bar k h N,
             modular_function_field_bar k h (N * p))
            (hecke_alpha_bar k N p) (@d. d IN u)) =
        group_id(jzero k h N) /\
        right_coset
          (free_abelian_group
            {w | curve_place (k,modular_function_field_bar k h N)
                             (laurent_const k) w})
          (curve_principal_divisors (k,modular_function_field_bar k h N)
                                    (laurent_const k) INTER
           {c | curve_divisor_degree (k,modular_function_field_bar k h N)
                                     (laurent_const k) c = &0})
          (curve_divisor_pushforward
            (modular_function_field_bar k h N,
             modular_function_field_bar k h (N * p))
            (hecke_beta_bar k N p) (@d. d IN u)) =
        group_id(jzero k h N)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac al nz pp p2 pn vl ut" THEN
  W(fun (asl,w) ->
    let lab s = snd(find (fun (l,_) -> l = s) asl) in
    let ac = lab "ac" and al = lab "al" and nz = lab "nz" and pp = lab "pp"
    and p2 = lab "p2" and pn = lab "pn" and vl = lab "vl"
    and ut = lab "ut" in
    let fk = MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD ac
    and hh = MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM
              (MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION al)
    and pz = MATCH_MP PRIME_IMP_NZ pp in
    (* the two degeneracy maps: finite, the fundamental identity, the *)
    (* principal divisors                                              *)
    let base = end_itlist CONJ [fk; hh; nz; pp] in
    let hi = CONJUNCTS(GEN_REWRITE_RULE I [hecke_inputs_along]
              (MATCH_MP HECKE_INPUTS_ALONG_OF_PRIME base))
    and ht = CONJUNCTS(MATCH_MP HECKE_INPUTS_ALL_TRANSPOSE base)
    and fal = MATCH_MP FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME
               (end_itlist CONJ [fk; hh; pp; nz])
    and knp = [`k:A ring`; `N:num`; `p:num`] in
    let cal = ISPECL knp HECKE_ALPHA_BAR_CONST
    and cbe = MATCH_MP (ISPECL knp HECKE_BETA_BAR_CONST) (CONJ fk pz) in
    (* the pull backs of the classes of the level N are good *)
    let inst = MATCH_MP MG_IP_INSTANCE_EXISTS
                (end_itlist CONJ [ac; al; nz; pp; p2; pn; vl]) in
    let yc = ASSUME `y IN group_carrier(jzero (k:A ring) (h:real->A) N)` in
    let pbf = MATCH_MP MG_IP_PULLBACK_FIN
               (end_itlist CONJ [ac; al; nz; pp; pn; vl; inst; yc]) in
    let gen th = GEN (lhand(concl yc)) (DISCH (concl yc) th) in
    let pbe = SUBS [SYM(ISPECL knp HECKE_BETA_BAR_EQ_QEXPAND)]
               (gen(CONJUNCT1 pbf))
    and pal = SUBS [SYM(ISPECL knp HECKE_ALPHA_BAR_EQ_I)]
               (gen(CONJUNCT2 pbf)) in
    (* the push forward along each map *)
    let tal = MATCH_MP MG_IP_TORIC_PUSHFORWARD_ALONG (end_itlist CONJ
               [ac; al; nz; pz; fal; cal; el 4 ht; el 6 hi; pal; ut])
    and tbe = MATCH_MP MG_IP_TORIC_PUSHFORWARD_ALONG (end_itlist CONJ
               [ac; al; nz; pz; el 1 hi; cbe; el 5 hi; el 5 ht; pbe; ut]) in
    ACCEPT_TAC(CONJ tal tbe)));;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ip_dual_push_saved_interface;;
type_invention_error := mg_ip_dual_push_saved_tie;;
