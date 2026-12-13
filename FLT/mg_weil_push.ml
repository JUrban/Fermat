(* ========================================================================= *)
(* THE PUSH FORWARD OF AN ORTHOGONAL COMPLEMENT FOR THE WEIL PAIRING.        *)
(*                                                                           *)
(* Let l' be a finite extension, through j, of the function field l of a     *)
(* curve over an algebraically closed field k of characteristic 0 (through   *)
(* h), so that the curve of l' covers the curve of l. Let g be the base map  *)
(* of l', equal to j o h on k. A class x of Pic0 of l has its pull back, the *)
(* class of the pull back of the chosen divisor of x, and a class u of Pic0  *)
(* of l' has its push forward, the class of the push forward of the chosen   *)
(* divisor of u (FLT/curvepushpull.ml). For the Weil pairings e, e' of       *)
(* a level n <> 0 of the two curves (FLT/curveweilpair.ml):                  *)
(*                                                                           *)
(*  - CURVE_WEIL_ORTHOGONAL_PUSHFORWARD: if u is killed by n and e' u a = 1  *)
(*    for every a of a set f that holds the pull backs of all classes of l   *)
(*    killed by n, then the push forward of u is the class 0. For: e x (push *)
(*    forward of u) = e' (pull back of x) u = 1 for every x killed by n (the *)
(*    adjunction, CURVE_DIVISORIAL_WEIL_PAIRING_PULLBACK_PUSHFORWARD, and    *)
(*    the antisymmetry of e'), and e is nondegenerate                        *)
(*    (CURVE_DIVISORIAL_WEIL_PAIRING_RIGHT_NONDEGENERATE of FLT/             *)
(*    mg_weil_orth.ml).                                                      *)
(*  - CURVE_PIC0_PULLBACK_TORSION, CURVE_PIC0_PUSHFORWARD_TORSION: pull back *)
(*    and push forward map classes killed by n to classes killed by n.       *)
(*  - CURVE_PIC0_PULLBACK_TRIVIAL: the pull back of a divisor of degree 0    *)
(*    whose class is 0 has the class 0.                                      *)
(*  - CURVE_PIC0_IMAGE_INVOLUTION: an involution of a field acts on the sets *)
(*    of divisors, so on the classes of Pic0, as an involution.              *)
(*  - CURVE_DIVISORIAL_WEIL_PAIRING_BASE_CONG: whether e is a Weil pairing   *)
(*    of the level n depends on the base map only through its values on k    *)
(*    (the companion of CURVE_PLACE_CONG and CURVE_BASE_MAP_CONG). So the    *)
(*    statements hold for every base map g of l' that agrees with j o h on   *)
(*    k, as for the two degeneracy maps of modular curves.                   *)
(*  - GROUP_HOMOMORPHISM_TORSION: a homomorphism of groups maps elements     *)
(*    killed by n to elements killed by n.                                   *)
(*                                                                           *)
(* GENERAL LEMMAS: GROUP_HOMOMORPHISM_TORSION;                               *)
(* CURVE_DIVISORIAL_WEIL_PAIRING_BASE_CONG and the two torsion lemmas.       *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_weil_push_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_weil_orth.ml";;
type_invention_error := false;;
needs "FLT/curvefrobendo.ml";;
type_invention_error := true;;

let mg_weil_push_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A homomorphism maps the elements killed by n to elements killed by n.     *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_TORSION = prove
 (`!G G' (f:A->B) x n.
        group_homomorphism(G,G') f /\
        x IN group_carrier G /\ group_pow G x n = group_id G
        ==> f x IN group_carrier G' /\ group_pow G' (f x) n = group_id G'`,
  REPEAT GEN_TAC THEN INTRO_TAC "hm xc xt" THEN
  USE_THEN "hm" (fun hm ->
    let c = CONJUNCTS(GEN_REWRITE_RULE I [group_homomorphism] hm) in
    LABEL_TAC "im" (el 0 c) THEN LABEL_TAC "id" (el 1 c)) THEN
  CONJ_TAC THENL
   [USE_THEN "im" MP_TAC THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "xc" ACCEPT_TAC;
    USE_THEN "hm" (fun hm -> USE_THEN "xc" (fun xc ->
      SUBST1_TAC(SYM(MP (SPECL [`x:A`; `n:num`]
        (MATCH_MP GROUP_HOMOMORPHISM_POW hm)) xc)))) THEN
    USE_THEN "xt" SUBST1_TAC THEN USE_THEN "id" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Weil pairings of a level depend on the base map only through its      *)
(* values on the constants.                                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISORIAL_WEIL_PAIRING_BASE_CONG = prove
 (`!k l (h1:A->B) h2 n e.
        (!c. c IN ring_carrier k ==> h1 c = h2 c)
        ==> (curve_divisorial_weil_pairing (k,l) h1 n e <=>
             curve_divisorial_weil_pairing (k,l) h2 n e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_CONG) THEN
  SUBGOAL_THEN `curve_eval (k:A ring,l:B ring) h1 = curve_eval (k,l) h2`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
    MATCH_MP_TAC CURVE_EVAL_BASE_CONG THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[curve_divisorial_weil_pairing; curve_weil_datum;
                  curve_divisor_eval; curve_pic0]);;

(* ------------------------------------------------------------------------- *)
(* The pull back of a class killed by n is a class killed by n, for a base   *)
(* map g of the upper field that agrees with j o h on the constants.         *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_PULLBACK_TORSION = prove
 (`!k l l' (h:A->B) (j:B->C) g n x.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> g c = j (h c)) /\
        (!v. curve_place (k,l) h v
             ==> nsum {w | curve_place (k,l') (j o h) w /\
                           !z. z IN ring_carrier l ==> (j z IN w <=> z IN v)}
                      (\w. ramification_index
                            (subring_generated l v,subring_generated l' w) j
                            {y | y IN w /\
                                 (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                           curve_place_degree (k,l') (j o h) w) =
                 extension_degree (l,l') j * curve_place_degree (k,l) h v) /\
        x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h)
        ==> right_coset (free_abelian_group {w | curve_place (k,l') g w})
              (curve_principal_divisors (k,l') g INTER
               {z | curve_divisor_degree (k,l') g z = &0})
              (curve_divisor_pullback (k,l,l') h j (@d. d IN x)) IN
            group_carrier(curve_pic0 (k,l') g) /\
            group_pow (curve_pic0 (k,l') g)
              (right_coset (free_abelian_group {w | curve_place (k,l') g w})
                (curve_principal_divisors (k,l') g INTER
                 {z | curve_divisor_degree (k,l') g z = &0})
                (curve_divisor_pullback (k,l,l') h j (@d. d IN x))) n =
            group_id(curve_pic0 (k,l') g)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe fj gj fid xc xt" THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `g:A->C`; `(j:B->C) o (h:A->B)`]
    CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[o_THM] THEN USE_THEN "gj" ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "pc")] THEN
  SUBGOAL_THEN
   `curve_pic0 (k:A ring,l':C ring) g =
    curve_pic0 (k,l') ((j:B->C) o (h:A->B))`
  (LABEL_TAC "pg") THENL
   [USE_THEN "pc" (fun pc -> REWRITE_TAC[curve_pic0; pc]); ALL_TAC] THEN
  USE_THEN "pc" (fun pc -> USE_THEN "pg" (fun pg ->
    REWRITE_TAC[pc; pg])) THEN
  USE_THEN "fe" (fun fe -> USE_THEN "fj" (fun fj -> USE_THEN "fid" (fun fid ->
   USE_THEN "xc" (fun xc -> USE_THEN "xt" (fun xt ->
    let hm = CONJUNCT1(MATCH_MP CURVE_PIC0_PULLBACK (CONJ fe (CONJ fj fid))) in
    ACCEPT_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)
     (MATCH_MP GROUP_HOMOMORPHISM_TORSION (CONJ hm (CONJ xc xt))))))))));;

(* ------------------------------------------------------------------------- *)
(* The push forward of a class killed by n is a class killed by n.           *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_PUSHFORWARD_TORSION = prove
 (`!k l l' (h:A->B) (j:B->C) g n u.
        field_extension (k,l) h /\ algebraic_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> g c = j (h c)) /\
        (!d. d IN curve_principal_divisors (k,l') (j o h)
             ==> curve_divisor_pushforward (l,l') j d IN
                 curve_principal_divisors (k,l) h) /\
        u IN group_carrier(curve_pic0 (k,l') g) /\
        group_pow (curve_pic0 (k,l') g) u n = group_id(curve_pic0 (k,l') g)
        ==> right_coset (free_abelian_group {v | curve_place (k,l) h v})
              (curve_principal_divisors (k,l) h INTER
               {z | curve_divisor_degree (k,l) h z = &0})
              (curve_divisor_pushforward (l,l') j (@d. d IN u)) IN
            group_carrier(curve_pic0 (k,l) h) /\
            group_pow (curve_pic0 (k,l) h)
              (right_coset (free_abelian_group {v | curve_place (k,l) h v})
                (curve_principal_divisors (k,l) h INTER
                 {z | curve_divisor_degree (k,l) h z = &0})
                (curve_divisor_pushforward (l,l') j (@d. d IN u))) n =
            group_id(curve_pic0 (k,l) h)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe aj gj ppf uc ut" THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `g:A->C`; `(j:B->C) o (h:A->B)`]
    CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[o_THM] THEN USE_THEN "gj" ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "pc")] THEN
  SUBGOAL_THEN
   `curve_pic0 (k:A ring,l':C ring) g =
    curve_pic0 (k,l') ((j:B->C) o (h:A->B))`
  (LABEL_TAC "pg") THENL
   [USE_THEN "pc" (fun pc -> REWRITE_TAC[curve_pic0; pc]); ALL_TAC] THEN
  USE_THEN "fe" (fun fe -> USE_THEN "aj" (fun aj -> USE_THEN "ppf" (fun ppf ->
   USE_THEN "pg" (fun pg -> USE_THEN "uc" (fun uc -> USE_THEN "ut" (fun ut ->
    let hm = CONJUNCT1(MATCH_MP CURVE_PIC0_PUSHFORWARD
               (CONJ fe (CONJ aj ppf))) in
    ACCEPT_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)
     (MATCH_MP GROUP_HOMOMORPHISM_TORSION
       (CONJ hm (CONJ (REWRITE_RULE[pg] uc) (REWRITE_RULE[pg] ut))))))))))));;

(* ------------------------------------------------------------------------- *)
(* The pull back of a divisor of degree 0 with the class 0 has the class 0.  *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_PULLBACK_TRIVIAL = prove
 (`!k l l' (h:A->B) (j:B->C) g d.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> g c = j (h c)) /\
        (!v. curve_place (k,l) h v
             ==> nsum {w | curve_place (k,l') (j o h) w /\
                           !z. z IN ring_carrier l ==> (j z IN w <=> z IN v)}
                      (\w. ramification_index
                            (subring_generated l v,subring_generated l' w) j
                            {y | y IN w /\
                                 (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                           curve_place_degree (k,l') (j o h) w) =
                 extension_degree (l,l') j * curve_place_degree (k,l) h v) /\
        d IN group_carrier(free_abelian_group {v | curve_place (k,l) h v}) /\
        curve_divisor_degree (k,l) h d = &0 /\
        right_coset (free_abelian_group {v | curve_place (k,l) h v})
          (curve_principal_divisors (k,l) h INTER
           {z | curve_divisor_degree (k,l) h z = &0}) d =
        group_id(curve_pic0 (k,l) h)
        ==> right_coset (free_abelian_group {w | curve_place (k,l') g w})
              (curve_principal_divisors (k,l') g INTER
               {z | curve_divisor_degree (k,l') g z = &0})
              (curve_divisor_pullback (k,l,l') h j d) =
            group_id(curve_pic0 (k,l') g)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe fj gj fid dc dd dz" THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `g:A->C`; `(j:B->C) o (h:A->B)`]
    CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[o_THM] THEN USE_THEN "gj" ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "pc")] THEN
  SUBGOAL_THEN
   `curve_pic0 (k:A ring,l':C ring) g =
    curve_pic0 (k,l') ((j:B->C) o (h:A->B))`
  (LABEL_TAC "pg") THENL
   [USE_THEN "pc" (fun pc -> REWRITE_TAC[curve_pic0; pc]); ALL_TAC] THEN
  USE_THEN "pc" (fun pc -> USE_THEN "pg" (fun pg ->
    REWRITE_TAC[pc; pg])) THEN
  USE_THEN "fe" (fun fe -> USE_THEN "fj" (fun fj -> USE_THEN "fid" (fun fid ->
   USE_THEN "dc" (fun dc -> USE_THEN "dd" (fun dd -> USE_THEN "dz" (fun dz ->
    let pbk = MATCH_MP CURVE_PIC0_PULLBACK (CONJ fe (CONJ fj fid)) in
    let idc = el 1 (CONJUNCTS(GEN_REWRITE_RULE I [group_homomorphism]
                (CONJUNCT1 pbk)))
    and eq2 = MATCH_MP (CONJUNCT2 pbk) (CONJ dc dd) in
    ACCEPT_TAC(TRANS (SYM eq2)
     (TRANS (AP_TERM (rator(lhand(concl eq2))) dz) idc)))))))));;

(* ------------------------------------------------------------------------- *)
(* An involution of a field acts on sets of divisors as an involution.       *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_IMAGE_INVOLUTION = prove
 (`!(w:A->A) u.
        (!x. w (w x) = x)
        ==> IMAGE (frag_extend (frag_of o IMAGE w))
                  (IMAGE (frag_extend (frag_of o IMAGE w)) u) = u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(w:A->A) o w = I` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM]; ALL_TAC] THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN
  ASM_REWRITE_TAC[GSYM FRAG_EXTEND_IMAGE_COMPOSE; FRAG_EXTEND_IMAGE_I;
                  IMAGE_I]);;

(* ========================================================================= *)
(* THE PUSH FORWARD OF THE ORTHOGONAL COMPLEMENT OF THE PULL BACKS.          *)
(* ========================================================================= *)

let CURVE_WEIL_ORTHOGONAL_PUSHFORWARD = prove
 (`!k l l' (h:A->B) (j:B->C) g n e e' f u.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_over (k,l) h /\
        finite_extension (l,l') j /\
        curve_over (k,l') g /\
        (!c. c IN ring_carrier k ==> g c = j (h c)) /\
        (!v. curve_place (k,l) h v
             ==> nsum {w | curve_place (k,l') (j o h) w /\
                           !z. z IN ring_carrier l ==> (j z IN w <=> z IN v)}
                      (\w. ramification_index
                            (subring_generated l v,subring_generated l' w) j
                            {y | y IN w /\
                                 (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                           curve_place_degree (k,l') (j o h) w) =
                 extension_degree (l,l') j * curve_place_degree (k,l) h v) /\
        (!d. d IN curve_principal_divisors (k,l') (j o h)
             ==> curve_divisor_pushforward (l,l') j d IN
                 curve_principal_divisors (k,l) h) /\
        ~(n = 0) /\
        curve_divisorial_weil_pairing (k,l) h n e /\
        curve_divisorial_weil_pairing (k,l') g n e' /\
        (!x. x IN group_carrier(curve_pic0 (k,l) h) /\
             group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h)
             ==> right_coset (free_abelian_group {w | curve_place (k,l') g w})
                   (curve_principal_divisors (k,l') g INTER
                    {z | curve_divisor_degree (k,l') g z = &0})
                   (curve_divisor_pullback (k,l,l') h j (@d. d IN x)) IN f) /\
        u IN group_carrier(curve_pic0 (k,l') g) /\
        group_pow (curve_pic0 (k,l') g) u n = group_id(curve_pic0 (k,l') g) /\
        (!a. a IN f ==> e' u a = ring_1 k)
        ==> right_coset (free_abelian_group {v | curve_place (k,l) h v})
              (curve_principal_divisors (k,l) h INTER
               {z | curve_divisor_degree (k,l) h z = &0})
              (curve_divisor_pushforward (l,l') j (@d. d IN u)) =
            group_id(curve_pic0 (k,l) h)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ac cz fe ex co fj cg gj fid ppf nz pe pe' pb uc ut uo" THEN
  (* the fields and the extensions *)
  USE_THEN "fe" (fun fe -> USE_THEN "fj" (fun fj ->
    let fej = MATCH_MP FINITE_IMP_FIELD_EXTENSION fj in
    LABEL_TAC "fl" (CONJUNCT1(CONJUNCT2
      (GEN_REWRITE_RULE I [field_extension] fe))) THEN
    LABEL_TAC "fej" fej THEN
    LABEL_TAC "aj" (MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION fj) THEN
    LABEL_TAC "fek" (MATCH_MP FIELD_EXTENSION_TRANS (CONJ fe fej)))) THEN
  (* the base map g against j o h *)
  SUBGOAL_THEN
   `!c. c IN ring_carrier k ==> (g:A->C) c = ((j:B->C) o (h:A->B)) c`
  (LABEL_TAC "gjo") THENL
   [REWRITE_TAC[o_THM] THEN USE_THEN "gj" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "gjo" (fun gjo ->
    let bc = CONJUNCTS(MP (ISPECL
      [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `g:A->C`]
      CURVE_BASE_MAP_CONG) gjo) in
    LABEL_TAC "pcg" (MP (ISPECL
      [`k:A ring`; `l':C ring`; `g:A->C`; `(j:B->C) o (h:A->B)`]
      CURVE_PLACE_CONG) gjo) THEN
    LABEL_TAC "bf" (el 5 bc) THEN LABEL_TAC "bc" (el 7 bc) THEN
    LABEL_TAC "wc" (MP (ISPECL
      [`k:A ring`; `l':C ring`; `g:A->C`; `(j:B->C) o (h:A->B)`; `n:num`;
       `e':((C->bool)frag->bool)->((C->bool)frag->bool)->A`]
      CURVE_DIVISORIAL_WEIL_PAIRING_BASE_CONG) gjo)) THEN
  SUBGOAL_THEN
   `curve_pic0 (k:A ring,l':C ring) g =
    curve_pic0 (k,l') ((j:B->C) o (h:A->B))`
  (LABEL_TAC "pg") THENL
   [USE_THEN "pcg" (fun pc -> REWRITE_TAC[curve_pic0; pc]); ALL_TAC] THEN
  (* the push forward of u is a class killed by n *)
  USE_THEN "fe" (fun fe -> USE_THEN "aj" (fun aj -> USE_THEN "gj" (fun gj ->
   USE_THEN "ppf" (fun ppf -> USE_THEN "uc" (fun uc -> USE_THEN "ut" (fun ut ->
    CONJUNCTS_THEN2 (LABEL_TAC "yc") (LABEL_TAC "yt")
     (MATCH_MP CURVE_PIC0_PUSHFORWARD_TORSION
       (end_itlist CONJ [fe; aj; gj; ppf; uc; ut])))))))) THEN
  (* the pairing e is nondegenerate on the right *)
  W(fun (asl,w) -> MP_TAC(ISPECL
    [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
     `e:((B->bool)frag->bool)->((B->bool)frag->bool)->A`; lhand w]
    CURVE_DIVISORIAL_WEIL_PAIRING_RIGHT_NONDEGENERATE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `x:(B->bool)frag->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xc") (LABEL_TAC "xt")) THEN
  (* the pull back of x: a class killed by n that lies in f *)
  USE_THEN "fe" (fun fe -> USE_THEN "fj" (fun fj -> USE_THEN "gj" (fun gj ->
   USE_THEN "fid" (fun fid -> USE_THEN "xc" (fun xc -> USE_THEN "xt" (fun xt ->
    CONJUNCTS_THEN2 (LABEL_TAC "pbc") (LABEL_TAC "pbt")
     (MATCH_MP CURVE_PIC0_PULLBACK_TORSION
       (end_itlist CONJ [fe; fj; gj; fid; xc; xt])))))))) THEN
  USE_THEN "pb" (fun pb -> USE_THEN "xc" (fun xc -> USE_THEN "xt" (fun xt ->
   USE_THEN "uo" (fun uo ->
    LABEL_TAC "po" (MATCH_MP uo (MATCH_MP pb (CONJ xc xt))))))) THEN
  (* by the antisymmetry its pairing with u on the right is 1 as well *)
  USE_THEN "fek" (fun fek -> USE_THEN "bf" (fun bf ->
   USE_THEN "pe'" (fun pe' -> USE_THEN "uc" (fun uc -> USE_THEN "ut" (fun ut ->
    USE_THEN "pbc" (fun pbc -> USE_THEN "pbt" (fun pbt ->
     USE_THEN "po" (fun po ->
      let sw = MATCH_MP CURVE_DIVISORIAL_WEIL_PAIRING_SWAP_INV
       (end_itlist CONJ [EQ_MP (SYM bf) fek; pe'; uc; ut; pbc; pbt]) in
      LABEL_TAC "sw" (REWRITE_RULE[RING_INV_1] (SUBS [po] sw)))))))))) THEN
  (* a divisor d0 of the class x *)
  USE_THEN "fl" (fun fl -> USE_THEN "xc" (fun xc ->
    X_CHOOSE_THEN `d0:(B->bool)frag`
     (CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 (LABEL_TAC "d0c") (LABEL_TAC "d0d"))
       (LABEL_TAC "xd"))
     (REWRITE_RULE[MATCH_MP CURVE_PIC0 fl; IN_ELIM_THM] xc))) THEN
  (* the adjunction of pull back and push forward at d0 *)
  W(fun (asl,w) ->
    let pf = rand(lhand w) in
    let lab s = snd(find (fun (l,_) -> l = s) asl) in
    let ac = lab "ac" and cz = lab "cz" and fe = lab "fe" and co = lab "co"
    and fej = lab "fej" and fj = lab "fj" and fid = lab "fid"
    and ppf = lab "ppf" and nz = lab "nz" and pe = lab "pe"
    and xc = lab "xc" and xt = lab "xt" and yt = lab "yt"
    and d0c = lab "d0c" and d0d = lab "d0d" and xd = lab "xd"
    and pcg = lab "pcg" and pg = lab "pg" in
    let cg = EQ_MP (lab "bc") (lab "cg")
    and pe' = EQ_MP (lab "wc") (lab "pe'")
    and uc = REWRITE_RULE[pg] (lab "uc")
    and ut = REWRITE_RULE[pg] (lab "ut") in
    let eq2 = CONV_RULE(DEPTH_CONV BETA_CONV)
     (MATCH_MP (CONJUNCT2(MATCH_MP CURVE_PIC0_PULLBACK
                 (CONJ fe (CONJ fj fid)))) (CONJ d0c d0d)) in
    let tr th = SUBS [eq2] (SUBS [xd] (REWRITE_RULE[pcg; pg] th)) in
    let adj = MATCH_MP CURVE_DIVISORIAL_WEIL_PAIRING_PULLBACK_PUSHFORWARD
     (end_itlist CONJ
       [ac; cz; fe; co; fej; cg; fj; fid; ppf; nz; pe'; pe; xc; xt; uc; ut;
        d0c; d0d; SYM xd; REFL(rand(concl eq2)); tr(lab "pbt"); REFL pf;
        yt]) in
    ACCEPT_TAC(TRANS (SYM adj) (tr(lab "sw")))));;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_weil_push_saved_interface;;
type_invention_error := mg_weil_push_saved_tie;;
