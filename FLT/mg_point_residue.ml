(* ========================================================================= *)
(* A POINT OF A LOCAL ALGEBRA REDUCES TO THE RESIDUE MAP.                    *)
(*                                                                           *)
(* l is a local ring with residue map pl onto k; a is a local l-algebra      *)
(* (structure map h) with a residue map pa onto the same field k that        *)
(* extends pl. A point of a over l is a ring homomorphism y of a to l with   *)
(* y (h c) = c.                                                              *)
(*                                                                           *)
(* MAIN STATEMENTS.                                                          *)
(*  MLC3_POINT_RESIDUE: pl (y t) = pa t for every t of a.                    *)
(*  MLC3_IMAGE_POINT_RESIDUE: the same for a point x of an epimorphic image  *)
(*    b of a whose residue map pb is induced by pa: pl (x z) = pb z. (For    *)
(*    the Hecke rings of modularity lifting: a point of the image ring of a  *)
(*    local Hecke algebra reduces to its residue map.)                       *)
(*                                                                           *)
(* How the proofs go. For t in a take c in l with the residue of t; then     *)
(* u = t - h c is no unit of a. If y u were a unit of l with inverse d, then *)
(* 1 - u * h d would be a unit of a (its residue is that of 1) that y maps   *)
(* to 0, which is no unit. So y u has residue 0, and y t = y u + c. For an   *)
(* image b: x o f is a point of a (MLRLNT_POINT_REDUCTION).                  *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs line and restores the interface of the parser and the flag          *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

let mg_point_residue_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* MLRLNT_POINT_REDUCTION; in its closure MLRLN_HOM_IN (FLT/                 *)
(* ml_aut_rungln.ml), RESIDUE_MAP_UNIT (FLT/artinlocal.ml).                  *)
needs "FLT/ml_aut_rungln_tside.ml";;

let mg_point_residue_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* An element of residue 0 of a has a value of residue 0 under y.            *)

let MLC3_POINT_RESIDUE_ZERO = prove
 (`!(a:T ring) (l:L ring) (k:K ring) (pa:T->K) (pl:L->K) (h:L->T) (y:T->L).
        residue_map (a,k) pa /\ residue_map (l,k) pl /\
        ring_homomorphism (l,a) h /\
        (!c. c IN ring_carrier l ==> pa (h c) = pl c) /\
        ring_homomorphism (a,l) y /\
        (!c. c IN ring_carrier l ==> y (h c) = c)
        ==> !u. u IN ring_carrier a /\ pa u = ring_0 k
                ==> pl (y u) = ring_0 k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["ra"; "rl"; "hh"; "hp"; "yh"; "ys"] (CONJUNCTS th))) THEN
  USE_THEN "ra" (fun th -> LABEL_TAC "pah"
   (MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM
     (CONJUNCT1(GEN_REWRITE_RULE I [residue_map] th)))) THEN
  USE_THEN "rl" (fun th -> LABEL_TAC "plh"
   (MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM
     (CONJUNCT1(GEN_REWRITE_RULE I [residue_map] th)))) THEN
  X_GEN_TAC `u:T` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uin") (LABEL_TAC "pu0")) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_THEN(LABEL_TAC "nz") THEN
  (* y u is a unit of l: d with y u * d = 1 *)
  SUBGOAL_THEN `ring_unit l ((y:T->L) u)` MP_TAC THENL
   [(fun (asl,w) ->
       let th nm = assoc nm asl in
       let yuin = MP (SPEC `u:T` (MATCH_MP MLRLN_HOM_IN (th "yh")))
                     (th "uin") in
       ACCEPT_TAC (EQ_MP (SYM(MP (ISPECL
         [`l:L ring`; `k:K ring`; `pl:L->K`; `(y:T->L) u`] RESIDUE_MAP_UNIT)
         (CONJ (th "rl") yuin))) (th "nz")) (asl,w));
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:L`
    (CONJUNCTS_THEN2 (LABEL_TAC "din") (LABEL_TAC "de")) o CONJUNCT2) THEN
  (fun (asl,w) ->
     let th nm = assoc nm asl in
     let car hom tm inth = MP (SPEC tm (MATCH_MP MLRLN_HOM_IN hom)) inth in
     let uin = th "uin" and din = th "din" and pah = th "pah"
     and yh = th "yh" in
     let a = `a:T ring` and l = `l:L ring` and k = `k:K ring`
     and u = `u:T` and d = `d:L` in
     let hd = `(h:L->T) d` and one = `ring_1 (a:T ring)` in
     let hdin = car (th "hh") d din and onein = ISPEC a RING_1 in
     let wt = mk_comb(mk_comb(`ring_mul (a:T ring)`,u),hd) in
     let win = MP (ISPECL [a; u; hd] RING_MUL) (CONJ uin hdin) in
     let vt = mk_comb(mk_comb(`ring_sub (a:T ring)`,one),wt) in
     let vin = MP (ISPECL [a; one; wt] RING_SUB) (CONJ onein win) in
     (* the residue of v = 1 - u * h d is the residue of 1 *)
     let pa_sub = MP (SPECL [one; wt] (MATCH_MP RING_HOMOMORPHISM_SUB pah))
                     (CONJ onein win)
     and pa_mul = MP (SPECL [u; hd] (MATCH_MP RING_HOMOMORPHISM_MUL pah))
                     (CONJ uin hdin) in
     let pahd = `(pa:T->K) ((h:L->T) d)` and pa1 = `(pa:T->K) (ring_1 a)` in
     let z1 = AP_THM (AP_TERM `ring_mul (k:K ring)` (th "pu0")) pahd in
     let z2 = MP (ISPECL [k; pahd] RING_MUL_LZERO) (car pah hd hdin) in
     let pw0 = TRANS pa_mul (TRANS z1 z2) in
     let s1 = AP_TERM (mk_comb(`ring_sub (k:K ring)`,pa1)) pw0 in
     let s2 = MP (ISPECL [k; pa1] RING_SUB_RZERO) (car pah one onein) in
     let pav = TRANS pa_sub (TRANS s1 s2) in
     (* so v is a unit of a, and y v a unit of l *)
     let u1 = EQ_MP (MP (ISPECL [a; k; `pa:T->K`; one] RESIDUE_MAP_UNIT)
                        (CONJ (th "ra") onein)) (ISPEC a RING_UNIT_1) in
     let unit_v = EQ_MP (SYM(MP (ISPECL [a; k; `pa:T->K`; vt]
                    RESIDUE_MAP_UNIT) (CONJ (th "ra") vin)))
                    (SUBS [SYM pav] u1) in
     let unit_yv = MATCH_MP RING_UNIT_HOMOMORPHIC_IMAGE (CONJ yh unit_v) in
     (* but y v = 1 - y u * d = 0 *)
     let y_sub = MP (SPECL [one; wt] (MATCH_MP RING_HOMOMORPHISM_SUB yh))
                    (CONJ onein win)
     and y_mul = MP (SPECL [u; hd] (MATCH_MP RING_HOMOMORPHISM_MUL yh))
                    (CONJ uin hdin) in
     let yw1 = TRANS y_mul (TRANS
       (AP_TERM `ring_mul (l:L ring) ((y:T->L) u)` (MP (SPEC d (th "ys")) din))
       (th "de")) in
     let t1 = MK_COMB (AP_TERM `ring_sub (l:L ring)`
                (MATCH_MP RING_HOMOMORPHISM_1 yh),yw1) in
     let t2 = MP (ISPECL [l; `ring_1 (l:L ring)`] RING_SUB_REFL)
                 (ISPEC l RING_1) in
     let unit_0 = SUBS [TRANS y_sub (TRANS t1 t2)] unit_yv in
     (* and 0 is no unit of l *)
     let e0 = MP (ISPECL [l; k; `pl:L->K`; `ring_0 (l:L ring)`]
                RESIDUE_MAP_UNIT) (CONJ (th "rl") (ISPEC l RING_0)) in
     ACCEPT_TAC (MP (NOT_ELIM (EQ_MP e0 unit_0))
                    (MATCH_MP RING_HOMOMORPHISM_0 (th "plh"))) (asl,w)));;

(* A POINT REDUCES TO THE RESIDUE MAP.                                       *)

let MLC3_POINT_RESIDUE = prove
 (`!(a:T ring) (l:L ring) (k:K ring) (pa:T->K) (pl:L->K) (h:L->T) (y:T->L).
        residue_map (a,k) pa /\ residue_map (l,k) pl /\
        ring_homomorphism (l,a) h /\
        (!c. c IN ring_carrier l ==> pa (h c) = pl c) /\
        ring_homomorphism (a,l) y /\
        (!c. c IN ring_carrier l ==> y (h c) = c)
        ==> !t. t IN ring_carrier a ==> pl (y t) = pa t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> LABEL_TAC "all" th THEN EVERY (map2 LABEL_TAC
    ["ra"; "rl"; "hh"; "hp"; "yh"; "ys"] (CONJUNCTS th))) THEN
  USE_THEN "ra" (fun th -> LABEL_TAC "pah"
   (MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM
     (CONJUNCT1(GEN_REWRITE_RULE I [residue_map] th)))) THEN
  USE_THEN "rl" (fun th ->
    let e = CONJUNCT1(GEN_REWRITE_RULE I [residue_map] th) in
    LABEL_TAC "plh" (MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM e) THEN
    LABEL_TAC "pls" (CONJUNCT2(GEN_REWRITE_RULE I [ring_epimorphism] e)))
  THEN
  X_GEN_TAC `t:T` THEN DISCH_THEN(LABEL_TAC "tin") THEN
  SUBGOAL_THEN `?c:L. c IN ring_carrier l /\ (pl:L->K) c = (pa:T->K) t`
   (X_CHOOSE_THEN `c:L`
     (CONJUNCTS_THEN2 (LABEL_TAC "cin") (LABEL_TAC "ce"))) THENL
   [SUBGOAL_THEN `(pa:T->K) t IN ring_carrier k` MP_TAC THENL
     [USE_THEN "pah" (MATCH_MP_TAC o MATCH_MP MLRLN_HOM_IN) THEN
      USE_THEN "tin" ACCEPT_TAC;
      USE_THEN "pls" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  (fun (asl,w) ->
     let th nm = assoc nm asl in
     let car hom tm inth = MP (SPEC tm (MATCH_MP MLRLN_HOM_IN hom)) inth in
     let tin = th "tin" and cin = th "cin" and pah = th "pah"
     and yh = th "yh" and plh = th "plh" in
     let a = `a:T ring` and k = `k:K ring`
     and t = `t:T` and c = `c:L` in
     let hc = `(h:L->T) c` and pat = `(pa:T->K) t` and yt = `(y:T->L) t` in
     let hcin = car (th "hh") c cin and ytin = car yh t tin in
     let ut = mk_comb(mk_comb(`ring_sub (a:T ring)`,t),hc) in
     let uin = MP (ISPECL [a; t; hc] RING_SUB) (CONJ tin hcin) in
     (* the residue of u = t - h c is 0, so that of y u *)
     let pa_sub = MP (SPECL [t; hc] (MATCH_MP RING_HOMOMORPHISM_SUB pah))
                     (CONJ tin hcin) in
     let e1 = TRANS (MP (SPEC c (th "hp")) cin) (th "ce") in
     let s1 = AP_TERM (mk_comb(`ring_sub (k:K ring)`,pat)) e1 in
     let s2 = MP (ISPECL [k; pat] RING_SUB_REFL) (car pah t tin) in
     let pu0 = TRANS pa_sub (TRANS s1 s2) in
     let z = MP (SPEC ut (MATCH_MP MLC3_POINT_RESIDUE_ZERO (th "all")))
                (CONJ uin pu0) in
     (* y u = y t - c *)
     let y_sub = MP (SPECL [t; hc] (MATCH_MP RING_HOMOMORPHISM_SUB yh))
                    (CONJ tin hcin) in
     let y2 = TRANS y_sub (AP_TERM (mk_comb(`ring_sub (l:L ring)`,yt))
                (MP (SPEC c (th "ys")) cin)) in
     let p_sub = MP (SPECL [yt; c] (MATCH_MP RING_HOMOMORPHISM_SUB plh))
                    (CONJ ytin cin) in
     let q = TRANS (SYM p_sub) (TRANS (AP_TERM `pl:L->K` (SYM y2)) z) in
     let eq = EQ_MP (MP (ISPECL [k; `(pl:L->K) ((y:T->L) t)`; `(pl:L->K) c`]
                RING_SUB_EQ_0) (CONJ (car plh yt ytin) (car plh c cin))) q in
     ACCEPT_TAC (TRANS eq (th "ce")) (asl,w)));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_point_residue_saved_interface;;
type_invention_error := mg_point_residue_saved_tie;;
