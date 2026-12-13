(* ========================================================================= *)
(* THE RESIDUE CURVE OF GENUS 0 WITH A COORDINATE DATUM: functions with at   *)
(* most simple poles at the places of the datum.                             *)
(*                                                                           *)
(* Setting: a covering with two components (FLT/mg_cover_defs.ml) whose      *)
(* residue curve fb has genus 0, and a coordinate datum (t,ys,ts) of FLT/    *)
(* FLT/mg_cover_k0.ml: t + 1 = m places ys j of fb off the nodes, with       *)
(* functions ts j whose residues u j = r1 (ts j) have order 1 at ys j. Let   *)
(* V = L(ys 0 + .. + ys (t - 1)) on fb, a space of dimension m over the      *)
(* constants s(v) of fb.                                                     *)
(*                                                                           *)
(* CURVE_COVER_GENUS_ZERO_NODE_VALUES: a function of V is determined by its  *)
(*   values at the m nodes xs e of the first chart, and every m-tuple of     *)
(*   constants occurs.                                                       *)
(* CURVE_COVER_POLAR_PARTS: the polar parts pol j hh = (u j hh) (ys j) of    *)
(*   the functions hh of V are all t-tuples of constants, and pol hh = 0     *)
(*   only for the constants.                                                 *)
(* CURVE_COVER_FROBENIUS_FIXED_SIZE: in characteristic p the polar parts of  *)
(*   the hh in V for which hh(xs e)^p - hh(xs e) does not depend on the node *)
(*   are exactly p^t (hh is determined up to a constant by the differences   *)
(*   hh(xs e) - hh(xs 0), which are fixed by x |-> x^p, that is lie in the   *)
(*   prime field).                                                           *)
(*                                                                           *)
(* Method: Riemann-Roch at genus 0 gives a function with prescribed zeros    *)
(* and simple poles whenever the poles are not fewer (CURVE_GENUS_ZERO_      *)
(* SECTION_EXISTS); so there are functions of V that vanish at all nodes but *)
(* one, and functions with one simple pole; RING_LINEAR_INTERPOLATION        *)
(* combines them. Uniqueness is the general position of the datum            *)
(* (CURVE_COVER_COORDINATES_GENERAL_POSITION of FLT/mg_cover_k0.ml).         *)
(*                                                                           *)
(* The needs line is read as in a fresh load of that file. The text is       *)
(* priority-robust (num on top, then real, then int); the interface and      *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)

let mg_cover_k0_genus0_saved_tie = !type_invention_error;;
(* The one needs line is read as in a fresh load of that file.               *)
type_invention_error := false;;
needs "FLT/mg_cover_k0.ml";;
type_invention_error := true;;

let mg_cover_k0_genus0_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Linear interpolation. Let wv be a set of elements of a field fb closed    *)
(* under addition and under multiplication by the scalars of a set kc        *)
(* (closed under products and inverses), and lf 0, .., lf (n - 1) maps on    *)
(* wv with values in kc that are additive and homogeneous. If for every i    *)
(* some element of wv has lf i not 0 and lf j = 0 for all other j, then      *)
(* every n-tuple of scalars is the tuple of values of an element of wv.      *)
(* ------------------------------------------------------------------------- *)

let RING_LINEAR_INTERPOLATION = prove
 (`!(fb:C ring) kc wv (lf:num->C->C) n.
        field fb /\ kc SUBSET ring_carrier fb /\ ring_0 fb IN kc /\
        (!a b. a IN kc /\ b IN kc ==> ring_mul fb a b IN kc) /\
        (!a. a IN kc /\ ~(a = ring_0 fb) ==> ring_inv fb a IN kc) /\
        wv SUBSET ring_carrier fb /\ ring_0 fb IN wv /\
        (!x y. x IN wv /\ y IN wv ==> ring_add fb x y IN wv) /\
        (!a x. a IN kc /\ x IN wv ==> ring_mul fb a x IN wv) /\
        (!i x. i < n /\ x IN wv ==> lf i x IN kc) /\
        (!i x y. i < n /\ x IN wv /\ y IN wv
                 ==> lf i (ring_add fb x y) =
                     ring_add fb (lf i x) (lf i y)) /\
        (!i a x. i < n /\ a IN kc /\ x IN wv
                 ==> lf i (ring_mul fb a x) = ring_mul fb a (lf i x)) /\
        (!i. i < n
             ==> ?w. w IN wv /\ ~(lf i w = ring_0 fb) /\
                     !j. j < n /\ ~(j = i) ==> lf j w = ring_0 fb)
        ==> !c. (!i. i < n ==> c i IN kc)
                ==> ?w. w IN wv /\ !i. i < n ==> lf i w = c i`,
  let lemma_a = prove
   (`!(r:C ring) x a.
        x IN ring_carrier r /\ a IN ring_carrier r
        ==> ring_add r x (ring_mul r a (ring_0 r)) = x`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemma_b = prove
   (`!(r:C ring) x d.
        field r /\ x IN ring_carrier r /\ d IN ring_carrier r /\
        ~(d = ring_0 r)
        ==> ring_add r (ring_0 r)
              (ring_mul r (ring_mul r x (ring_inv r d)) d) = x`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:C ring`; `d:C`] FIELD_MUL_LINV) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_inv r (d:C) IN ring_carrier r` MP_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    SPEC_TAC(`ring_inv r (d:C)`,`e:C`) THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "ffb kcs k0 kmul kinv wvs w0 wadd wmul pk padd pmul bas" THEN
  X_GEN_TAC `c:num->C` THEN DISCH_THEN(LABEL_TAC "ck") THEN
  USE_THEN "kcs" (LABEL_TAC "kcc" o REWRITE_RULE[SUBSET]) THEN
  SUBGOAL_THEN
   `!n'. n' <= n
         ==> ?w:C. w IN wv /\
                   (!i. i < n' ==> (lf:num->C->C) i w = c i) /\
                   (!i. n' <= i /\ i < n ==> lf i w = ring_0 fb)`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[LE_REFL] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:C` (fun th ->
      EXISTS_TAC `w:C` THEN
      REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)]))] THEN
  INDUCT_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `ring_0 fb:C` THEN REWRITE_TAC[LT; LE_0] THEN
    USE_THEN "w0" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "il") THEN
    USE_THEN "pmul" (fun th -> MP_TAC(SPECL
     [`i:num`; `ring_0 fb:C`; `ring_0 fb:C`] th)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[MATCH_MP RING_MUL_LZERO (ISPEC `fb:C ring` RING_0)] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_MUL_LZERO THEN
    USE_THEN "kcc" MATCH_MP_TAC THEN USE_THEN "pk" MATCH_MP_TAC THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "sn") THEN
  SUBGOAL_THEN `n' < n /\ n' <= n`
   (CONJUNCTS_THEN2 (LABEL_TAC "nl") (LABEL_TAC "nle")) THENL
   [USE_THEN "sn" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  USE_THEN "nle" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:C` (CONJUNCTS_THEN2 (LABEL_TAC "ww")
   (CONJUNCTS_THEN2 (LABEL_TAC "wlo") (LABEL_TAC "whi")))) THEN
  USE_THEN "nl" (fun nl -> USE_THEN "bas" (fun bs ->
    MP_TAC(MATCH_MP bs nl))) THEN
  DISCH_THEN(X_CHOOSE_THEN `wb:C` (CONJUNCTS_THEN2 (LABEL_TAC "bw")
   (CONJUNCTS_THEN2 (LABEL_TAC "bn") (LABEL_TAC "bz")))) THEN
  ABBREV_TAC `d = (lf:num->C->C) n' wb` THEN POP_ASSUM(LABEL_TAC "ddef") THEN
  SUBGOAL_THEN `(d:C) IN kc /\ d IN ring_carrier fb /\ (c:num->C) n' IN kc`
   (CONJUNCTS_THEN2 (LABEL_TAC "dk") (CONJUNCTS_THEN2 (LABEL_TAC "dc")
     (LABEL_TAC "cnk"))) THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "ddef" (SUBST1_TAC o SYM) THEN USE_THEN "pk" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "kcc" (fun th -> ACCEPT_TAC(SPEC `d:C` th));
      USE_THEN "ck" MATCH_MP_TAC THEN USE_THEN "nl" ACCEPT_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `a = ring_mul fb ((c:num->C) n') (ring_inv fb d)` THEN
  POP_ASSUM(LABEL_TAC "adef") THEN
  SUBGOAL_THEN `(a:C) IN kc /\ a IN ring_carrier fb`
   (CONJUNCTS_THEN2 (LABEL_TAC "ak") (LABEL_TAC "ac")) THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [USE_THEN "adef" (SUBST1_TAC o SYM) THEN USE_THEN "kmul" MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [USE_THEN "cnk" ACCEPT_TAC;
        USE_THEN "kinv" MATCH_MP_TAC THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "kcc" (fun th -> ACCEPT_TAC(SPEC `a:C` th))];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul fb (a:C) wb IN wv` (LABEL_TAC "abw") THENL
   [USE_THEN "wmul" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `ring_add fb (w:C) (ring_mul fb a wb)` THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> (lf:num->C->C) i (ring_add fb w (ring_mul fb a wb)) =
            ring_add fb (lf i w) (ring_mul fb a (lf i wb)) /\
            lf i w IN ring_carrier fb`
   (LABEL_TAC "frm") THENL
   [X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "il") THEN CONJ_TAC THENL
     [USE_THEN "padd" (fun th -> MP_TAC(SPECL
       [`i:num`; `w:C`; `ring_mul fb (a:C) wb`] th)) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN USE_THEN "pmul" MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "kcc" MATCH_MP_TAC THEN USE_THEN "pk" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "wadd" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `i:num` THENL
   [REWRITE_TAC[LT] THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
     (LABEL_TAC "il")) THENL
     [USE_THEN "nl" (fun nl -> USE_THEN "frm" (fun fr ->
        REWRITE_TAC[MATCH_MP fr nl])) THEN
      USE_THEN "ddef" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "nl" (fun nl -> USE_THEN "whi" (fun wh ->
        REWRITE_TAC[MATCH_MP wh (CONJ (SPEC `n':num` LE_REFL) nl)])) THEN
      USE_THEN "adef" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC lemma_b THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "kcc" MATCH_MP_TAC THEN USE_THEN "cnk" ACCEPT_TAC;
      SUBGOAL_THEN `i < n /\ ~(i = n')`
       (CONJUNCTS_THEN2 (LABEL_TAC "in") (LABEL_TAC "ine")) THENL
       [USE_THEN "il" MP_TAC THEN USE_THEN "nl" MP_TAC THEN ARITH_TAC;
        ALL_TAC] THEN
      USE_THEN "in" (fun nl -> USE_THEN "frm" (fun fr ->
        REWRITE_TAC[MATCH_MP fr nl])) THEN
      USE_THEN "in" (fun a -> USE_THEN "ine" (fun b -> USE_THEN "bz"
       (fun bz -> REWRITE_TAC[MATCH_MP bz (CONJ a b)]))) THEN
      USE_THEN "il" (fun il -> USE_THEN "wlo" (fun wl ->
        REWRITE_TAC[MATCH_MP wl il])) THEN
      MATCH_MP_TAC lemma_a THEN
      USE_THEN "ac" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "kcc" MATCH_MP_TAC THEN USE_THEN "ck" MATCH_MP_TAC THEN
      USE_THEN "in" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "ih2") THEN
    SUBGOAL_THEN `i < n /\ ~(i = n') /\ n' <= i`
     (CONJUNCTS_THEN2 (LABEL_TAC "in") (CONJUNCTS_THEN2 (LABEL_TAC "ine")
       (LABEL_TAC "ige"))) THENL
     [USE_THEN "ih2" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    USE_THEN "in" (fun nl -> USE_THEN "frm" (fun fr ->
      REWRITE_TAC[MATCH_MP fr nl])) THEN
    USE_THEN "in" (fun a -> USE_THEN "ine" (fun b -> USE_THEN "bz"
     (fun bz -> REWRITE_TAC[MATCH_MP bz (CONJ a b)]))) THEN
    USE_THEN "in" (fun a -> USE_THEN "ige" (fun b -> USE_THEN "whi"
     (fun wh -> REWRITE_TAC[MATCH_MP wh (CONJ b a)]))) THEN
    MATCH_MP_TAC lemma_a THEN
    USE_THEN "ac" (fun th -> REWRITE_TAC[th; RING_0])]);;

(* ------------------------------------------------------------------------- *)
(* The fixed points of x |-> x^p in a domain of prime characteristic p are   *)
(* exactly p.                                                                *)
(* ------------------------------------------------------------------------- *)

let FROBENIUS_FIXED_HAS_SIZE = prove
 (`!(r:A ring).
        integral_domain r /\ prime(ring_char r)
        ==> {x | x IN ring_carrier r /\ ring_pow r x (ring_char r) = x}
            HAS_SIZE (ring_char r)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[FROBENIUS_FIXED] THEN
  ASM_SIMP_TAC[PRIME_SUBRING_FINITE; PRIME_IMP_NZ] THEN
  ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN
  MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
  REWRITE_TAC[HAS_SIZE_NUMSEG_LT; IN_ELIM_THM; RING_OF_NUM_EQ;
              CONG_IMP_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Riemann-Roch at genus 0, as an existence statement: for finite sets u, n  *)
(* of places with n not larger than u there is a function, not 0, with at    *)
(* most simple poles on u, no other pole, and zeros on n.                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_GENUS_ZERO_SECTION_EXISTS = prove
 (`!k l (h:A->B) u n.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
        curve_genus (k,l) h = 0 /\
        (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
        FINITE u /\ FINITE n /\
        (!w. w IN u ==> curve_place (k,l) h w) /\
        (!w. w IN n ==> curve_place (k,l) h w) /\
        CARD n <= CARD u
        ==> ?x. x IN ring_carrier l /\ ~(x = ring_0 l) /\
                !w. curve_place (k,l) h w
                    ==> &0 <= curve_ord l w x +
                              ((if w IN u then &1 else &0) -
                               (if w IN n then &1 else &0))`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac fe co fg g0 deg fu fn up np cd" THEN
  SUBGOAL_THEN
   `iterate frag_add u (frag_of:(B->bool)->(B->bool)frag) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    iterate frag_add n (frag_of:(B->bool)->(B->bool)frag) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
   (CONJUNCTS_THEN2 (LABEL_TAC "ug") (LABEL_TAC "ng")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC ITERATE_FRAG_OF_SET_IN_FREE_ABELIAN_GROUP THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `dv = frag_sub (iterate frag_add u frag_of)
                  (iterate frag_add n (frag_of:(B->bool)->(B->bool)frag))` THEN
  POP_ASSUM(LABEL_TAC "dvdef") THEN
  SUBGOAL_THEN
   `(dv:(B->bool)frag) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h dv =
    &(CARD(u:(B->bool)->bool)) - &(CARD(n:(B->bool)->bool))`
   (CONJUNCTS_THEN2 (LABEL_TAC "dvg") (LABEL_TAC "dd")) THENL
   [USE_THEN "dvdef" (SUBST1_TAC o SYM) THEN CONJ_TAC THENL
     [MATCH_MP_TAC FREE_ABELIAN_GROUP_FRAG_SUB THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB] THEN BINOP_TAC THEN
      MATCH_MP_TAC CURVE_DIVISOR_DEGREE_ITERATE_SET THEN
      (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      USE_THEN "deg" MATCH_MP_TAC THENL
       [USE_THEN "up" MATCH_MP_TAC; USE_THEN "np" MATCH_MP_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `dv:(B->bool)frag`]
    CURVE_GENUS_ZERO_LSPACE_DIMENSION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN USE_THEN "dd" SUBST1_TAC THEN
  ANTS_TAC THENL
   [USE_THEN "cd" MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    INT_ARITH_TAC;
    DISCH_THEN(LABEL_TAC "dim")] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `dv:(B->bool)frag`]
    CURVE_LSPACE_NONZERO_EXISTS) THEN
  ANTS_TAC THENL
   [USE_THEN "fe" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> USE_THEN "dim" MP_TAC THEN REWRITE_TAC[th]) THEN
    USE_THEN "cd" MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B`
   (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "xn"))) THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
  USE_THEN "xn" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xc") (LABEL_TAC "xo")) THEN
  EXISTS_TAC `x:B` THEN
  USE_THEN "xc" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "xn" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `w:B->bool` THEN
  DISCH_THEN(fun pw -> USE_THEN "xo" (fun xo -> MP_TAC(MATCH_MP xo pw))) THEN
  USE_THEN "dvdef" (SUBST1_TAC o SYM) THEN REWRITE_TAC[DEST_FRAG_SUB] THEN
  USE_THEN "fu" (fun th ->
    REWRITE_TAC[MATCH_MP DEST_FRAG_ITERATE_FRAG_OF th]) THEN
  USE_THEN "fn" (fun th ->
    REWRITE_TAC[MATCH_MP DEST_FRAG_ITERATE_FRAG_OF th]));;

(* ========================================================================= *)
(* 1. THE RESIDUE CURVE WITH A COORDINATE DATUM: THE FACTS IN ONE STATEMENT. *)
(* ========================================================================= *)

let CURVE_COVER_DATUM_RESIDUE_FACTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts)
     ==> field fb /\
         field_extension (subfield_generated fb (IMAGE s v),fb) I /\
         algebraically_closed_field (subfield_generated fb (IMAGE s v)) /\
         ring_carrier (subfield_generated fb (IMAGE s v)) = IMAGE s v /\
         curve_over (subfield_generated fb (IMAGE s v),fb) I /\
         finitely_generated_extension
           (subfield_generated fb (IMAGE s v),fb) I /\
         (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
              ==> curve_place_degree
                    (subfield_generated fb (IMAGE s v),fb) I y = 1) /\
         t + 1 = m /\
         FINITE (IMAGE ys {j | j < t}) /\
         CARD (IMAGE ys {j | j < t}) = t /\
         (!i j. i < t /\ j < t /\ ys i = ys j ==> i = j) /\
         (!j. j < t
              ==> curve_place (subfield_generated fb (IMAGE s v),fb) I
                    (ys j) /\
                  ~(ys j IN nodes1) /\ ts j IN w1 /\
                  r1 (ts j) IN ring_carrier fb /\
                  curve_ord fb (ys j) (r1 (ts j)) = &1) /\
         nodes1 = IMAGE xs {e | e < m} /\ FINITE nodes1 /\
         CARD nodes1 = m /\
         (!e. e < m
              ==> curve_place (subfield_generated fb (IMAGE s v),fb) I
                    (xs e) /\
                  xs e IN nodes1) /\
         (!e e'. e < m /\ e' < m /\ xs e = xs e' ==> e = e') /\
         (!x. x IN ring_carrier fb /\
              (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                   ~(y IN IMAGE ys {j | j < t}) ==> &0 <= curve_ord fb y x) /\
              (!y. y IN IMAGE ys {j | j < t} ==> -- &1 <= curve_ord fb y x) /\
              (!e. e < m ==> &0 < curve_ord fb (xs e) x)
              ==> x = ring_0 fb) /\
         (!x. x IN ring_carrier fb /\
              (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
                   ==> &0 <= curve_ord fb y x)
              ==> x IN IMAGE s v /\
                  !y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
                      ==> curve_eval (subfield_generated fb (IMAGE s v),fb)
                            I y x = x)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dat" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    LABEL_TAC "rp1" (el 5 ths) THEN LABEL_TAC "ffb" (el 7 ths) THEN
    LABEL_TAC "feb" (el 8 ths) THEN LABEL_TAC "acb" (el 9 ths) THEN
    LABEL_TAC "carb" (el 10 ths) THEN LABEL_TAC "degb" (el 12 ths)) THEN
  USE_THEN "cov" (fun th ->
    let c1 = CONJUNCT1(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    let i1 = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1) in
    LABEL_TAC "fn" (el 2 i1) THEN LABEL_TAC "np" (el 3 i1)) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    LABEL_TAC "xinj" (el 3 ths) THEN LABEL_TAC "xin" (el 5 ths)) THEN
  USE_THEN "dat" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [curve_cover_coordinates] th) in
    LABEL_TAC "tm" (el 0 ths) THEN LABEL_TAC "yinj" (el 1 ths) THEN
    LABEL_TAC "yd" (el 2 ths)) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_COORDINATES_GENERAL_POSITION
               (CONJ c a)) in
    LABEL_TAC "gpos" (el 0 ths) THEN LABEL_TAC "fy" (el 1 ths) THEN
    LABEL_TAC "cy" (el 2 ths))) THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_RESIDUE_CURVE) THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "jl" (fun jl -> USE_THEN "yd" (fun yd ->
      let cs = CONJUNCTS(REWRITE_RULE[component_chart_coordinate]
                 (MATCH_MP yd jl)) in
      REWRITE_TAC[el 0 cs; el 1 cs; el 2 cs; el 4 cs] THEN
      USE_THEN "rp1" (fun rp -> MATCH_MP_TAC(el 3 (CONJUNCTS
        (MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp)))) THEN
      ACCEPT_TAC(el 2 cs)));
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "cov" (fun th -> ACCEPT_TAC(CONJUNCT1
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES_IMAGE th)));
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "fn" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "cov" (fun th -> ACCEPT_TAC(CONJUNCT1
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES_CARD th)));
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `e:num` THEN
    DISCH_THEN(fun le -> USE_THEN "xin" (fun xi ->
      let th = CONJUNCT1(MATCH_MP xi le) in
      REWRITE_TAC[th] THEN USE_THEN "np" MATCH_MP_TAC THEN ACCEPT_TAC th));
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "xinj" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "gpos" (fun th -> ACCEPT_TAC
     (find (fun c -> free_in `xs:num->C->bool` (concl c))
       (CONJUNCTS(REWRITE_RULE[curve_cover_general_position] th))));
    USE_THEN "cov" (fun th ->
      ACCEPT_TAC(MATCH_MP CURVE_COVER_RESIDUE_CONSTANT th))]);;

(* ========================================================================= *)
(* 2. THE SPACE OF FUNCTIONS WITH AT MOST SIMPLE POLES AT THE ys j.          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* vsp = L(ys 0 + .. + ys (t - 1)): a space over the constants; its          *)
(* functions are regular at the nodes; u j hh is regular at ys j; membership *)
(* by orders.                                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_DATUM_LSPACE_FACTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts vsp.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     curve_lspace (subfield_generated fb (IMAGE s v),fb) I
       (iterate frag_add (IMAGE ys {j | j < t}) frag_of) = vsp
     ==> vsp SUBSET ring_carrier fb /\
         ring_0 fb IN vsp /\
         (!x. x IN vsp ==> ring_neg fb x IN vsp) /\
         (!x y. x IN vsp /\ y IN vsp ==> ring_add fb x y IN vsp) /\
         (!a x. a IN IMAGE s v /\ x IN vsp ==> ring_mul fb a x IN vsp) /\
         (!x. x IN ring_carrier fb /\
              (!w. curve_place (subfield_generated fb (IMAGE s v),fb) I w
                   ==> &0 <= curve_ord fb w x +
                             (if w IN IMAGE ys {j | j < t} then &1 else &0))
              ==> x IN vsp) /\
         (!x w. x IN vsp /\ ~(x = ring_0 fb) /\
                curve_place (subfield_generated fb (IMAGE s v),fb) I w
                ==> &0 <= curve_ord fb w x +
                          (if w IN IMAGE ys {j | j < t} then &1 else &0)) /\
         (!x e. x IN vsp /\ e < m ==> x IN xs e) /\
         (!x j. x IN vsp /\ j < t ==> ring_mul fb (r1 (ts j)) x IN ys j)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dat vdef" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_RESIDUE_FACTS
               (CONJ c a)) in
    LABEL_TAC "ffb" (el 0 ths) THEN LABEL_TAC "feb" (el 1 ths) THEN
    LABEL_TAC "carb" (el 3 ths) THEN LABEL_TAC "fy" (el 8 ths) THEN
    LABEL_TAC "yf" (el 11 ths) THEN LABEL_TAC "xf" (el 15 ths))) THEN
  SUBGOAL_THEN
   `!x:C. x IN vsp <=>
          x IN ring_carrier fb /\
          (x = ring_0 fb \/
           !w. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I w
               ==> &0 <= curve_ord fb w x +
                         (if w IN IMAGE (ys:num->C->bool) {j | j < t}
                          then &1 else &0))`
   (LABEL_TAC "vmem") THENL
   [GEN_TAC THEN USE_THEN "vdef" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
    USE_THEN "fy" (fun th ->
      REWRITE_TAC[MATCH_MP DEST_FRAG_ITERATE_FRAG_OF th]);
    ALL_TAC] THEN
  USE_THEN "feb" (fun fe ->
    MP_TAC(REWRITE_RULE[algebra_module; submodule; subgroup_of;
                        RING_ADDITIVE_GROUP; I_THM]
     (ISPEC `iterate frag_add (IMAGE (ys:num->C->bool) {j | j < t}) frag_of`
       (MATCH_MP CURVE_LSPACE_SUBMODULE fe)))) THEN
  USE_THEN "vdef" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "carb" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "vsub") (CONJUNCTS_THEN2 (LABEL_TAC "v0")
     (CONJUNCTS_THEN2 (LABEL_TAC "vneg") (LABEL_TAC "vadd"))))
   (LABEL_TAC "vmul")) THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:C` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "xo")) THEN
    USE_THEN "vmem" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISJ2_TAC THEN USE_THEN "xo" ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:C`; `w:C->bool`] THEN
    USE_THEN "vmem" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "xn") (LABEL_TAC "pw"))) THEN
    USE_THEN "xn" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> USE_THEN "pw" (fun pw ->
      ACCEPT_TAC(MATCH_MP th pw)));
    ALL_TAC] THEN
  USE_THEN "vsub" (LABEL_TAC "vc" o REWRITE_RULE[SUBSET]) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:C`; `e:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xv") (LABEL_TAC "el")) THEN
    USE_THEN "el" (fun le -> USE_THEN "xf" (fun xf ->
      LABEL_TAC "pe" (CONJUNCT1(MATCH_MP xf le)) THEN
      LABEL_TAC "xn1" (CONJUNCT2(MATCH_MP xf le)))) THEN
    ASM_CASES_TAC `x:C = ring_0 fb` THENL
     [POP_ASSUM SUBST1_TAC THEN USE_THEN "pe" (fun th ->
        ACCEPT_TAC(el 4 (CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th))));
      POP_ASSUM(LABEL_TAC "xnz")] THEN
    USE_THEN "xv" (fun xv -> USE_THEN "vmem" (fun vm ->
      MP_TAC(GEN_REWRITE_RULE I [vm] xv))) THEN
    USE_THEN "xnz" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xc") (LABEL_TAC "xall")) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xs:num->C->bool) e`; `x:C`] CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "pe" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "xc" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "pe" (fun pe -> USE_THEN "xall" (fun xa ->
      MP_TAC(MATCH_MP xa pe))) THEN
    SUBGOAL_THEN
     `~((xs:num->C->bool) e IN IMAGE (ys:num->C->bool) {j | j < t})`
     (fun th -> REWRITE_TAC[th; INT_ADD_RID]) THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num`
     (CONJUNCTS_THEN2 (LABEL_TAC "eq") (LABEL_TAC "jl"))) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "yf" (fun yf ->
      MP_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP yf jl))))) THEN
    USE_THEN "eq" (SUBST1_TAC o SYM) THEN
    USE_THEN "xn1" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:C`; `j:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xv") (LABEL_TAC "jl")) THEN
  USE_THEN "jl" (fun jl -> USE_THEN "yf" (fun yf ->
    let cs = CONJUNCTS(MATCH_MP yf jl) in
    LABEL_TAC "pj" (el 0 cs) THEN LABEL_TAC "uc" (el 3 cs) THEN
    LABEL_TAC "uo" (el 4 cs))) THEN
  ASM_CASES_TAC `x:C = ring_0 fb` THENL
   [POP_ASSUM SUBST1_TAC THEN
    USE_THEN "uc" (fun th -> REWRITE_TAC[MATCH_MP RING_MUL_RZERO th]) THEN
    USE_THEN "pj" (fun th ->
      ACCEPT_TAC(el 4 (CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th))));
    POP_ASSUM(LABEL_TAC "xnz")] THEN
  USE_THEN "xv" (fun xv -> USE_THEN "vmem" (fun vm ->
    MP_TAC(GEN_REWRITE_RULE I [vm] xv))) THEN
  USE_THEN "xnz" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xc") (LABEL_TAC "xall")) THEN
  SUBGOAL_THEN `~((r1:B->C) (ts (j:num)) = ring_0 fb)` (LABEL_TAC "un") THENL
   [DISCH_THEN(fun th -> USE_THEN "uo" MP_TAC THEN
      REWRITE_TAC[th; CURVE_ORD_0]) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `(ys:num->C->bool) j`; `ring_mul fb ((r1:B->C) (ts (j:num))) x`]
   CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "pj" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `(ys:num->C->bool) j`; `(r1:B->C) (ts (j:num))`; `x:C`]
   CURVE_ORD_MUL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "uo" SUBST1_TAC THEN
  USE_THEN "pj" (fun pj -> USE_THEN "xall" (fun xa ->
    MP_TAC(MATCH_MP xa pj))) THEN
  SUBGOAL_THEN `(ys:num->C->bool) j IN IMAGE ys {j | j < t}`
   (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN REWRITE_TAC[IN_ELIM_THM] THEN
    USE_THEN "jl" ACCEPT_TAC;
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The constants s(v) of the residue curve: a subfield of fb (closed under   *)
(* the field operations of fb); the value of a function at a place is a      *)
(* constant, constants are their own values, and the value is additive and   *)
(* multiplicative on the functions regular at the place.                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_RESIDUE_CONSTANTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> IMAGE s v SUBSET ring_carrier fb /\
         ring_0 fb IN IMAGE s v /\ ring_1 fb IN IMAGE s v /\
         (!a b. a IN IMAGE s v /\ b IN IMAGE s v
                ==> ring_mul fb a b IN IMAGE s v) /\
         (!a b. a IN IMAGE s v /\ b IN IMAGE s v
                ==> ring_add fb a b IN IMAGE s v) /\
         (!a. a IN IMAGE s v ==> ring_neg fb a IN IMAGE s v) /\
         (!a. a IN IMAGE s v /\ ~(a = ring_0 fb)
              ==> ring_inv fb a IN IMAGE s v) /\
         (!y x. curve_eval (subfield_generated fb (IMAGE s v),fb) I y x IN
                IMAGE s v) /\
         (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
              ==> (!a. a IN IMAGE s v
                       ==> a IN y /\
                           curve_eval (subfield_generated fb (IMAGE s v),fb)
                             I y a = a) /\
                  (!x z. x IN y /\ z IN y
                         ==> curve_eval (subfield_generated fb (IMAGE s v),fb)
                               I y (ring_add fb x z) =
                             ring_add fb
                              (curve_eval
                                (subfield_generated fb (IMAGE s v),fb) I y x)
                              (curve_eval
                                (subfield_generated fb (IMAGE s v),fb) I y
                                z)) /\
                  (!x z. x IN y /\ z IN y
                         ==> curve_eval (subfield_generated fb (IMAGE s v),fb)
                               I y (ring_mul fb x z) =
                             ring_mul fb
                              (curve_eval
                                (subfield_generated fb (IMAGE s v),fb) I y x)
                              (curve_eval
                                (subfield_generated fb (IMAGE s v),fb) I y
                                z)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    LABEL_TAC "feb" (el 8 ths) THEN
    LABEL_TAC "fkb" (MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD
                      (el 9 ths)) THEN
    LABEL_TAC "carb" (el 10 ths) THEN LABEL_TAC "degb" (el 12 ths)) THEN
  LABEL_TAC "k0" (ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`]
    (el 1 (CONJUNCTS SUBFIELD_GENERATED))) THEN
  LABEL_TAC "k1" (ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`]
    (el 2 (CONJUNCTS SUBFIELD_GENERATED))) THEN
  LABEL_TAC "kneg" (ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`]
    (el 3 (CONJUNCTS SUBFIELD_GENERATED))) THEN
  LABEL_TAC "kadd" (ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`]
    (el 4 (CONJUNCTS SUBFIELD_GENERATED))) THEN
  LABEL_TAC "kmul" (ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`]
    (el 5 (CONJUNCTS SUBFIELD_GENERATED))) THEN
  LABEL_TAC "ksub" (ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`]
    RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
  LABEL_TAC "kinv" (ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`]
    RING_INV_SUBFIELD_GENERATED) THEN
  ABBREV_TAC `kb = subfield_generated fb (IMAGE (s:A->C) v)` THEN
  POP_ASSUM(K ALL_TAC) THEN
  USE_THEN "carb" (fun th -> REWRITE_TAC[GSYM th]) THEN
  USE_THEN "ksub" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `kb:C ring` RING_0) THEN
    USE_THEN "k0" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `kb:C ring` RING_1) THEN
    USE_THEN "k1" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:C`; `b:C`] THEN
    MP_TAC(ISPECL [`kb:C ring`; `a:C`; `b:C`] RING_MUL) THEN
    USE_THEN "kmul" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:C`; `b:C`] THEN
    MP_TAC(ISPECL [`kb:C ring`; `a:C`; `b:C`] RING_ADD) THEN
    USE_THEN "kadd" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:C` THEN MP_TAC(ISPECL [`kb:C ring`; `a:C`] RING_NEG) THEN
    USE_THEN "kneg" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:C` THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ak")
     (LABEL_TAC "an")) THEN
    USE_THEN "fkb" (fun fk -> USE_THEN "ak" (fun ak -> USE_THEN "an"
     (fun an -> USE_THEN "kinv" (fun ki ->
        SUBST1_TAC(SYM(MATCH_MP ki (CONJ fk (CONJ ak an)))))))) THEN
    MATCH_MP_TAC RING_INV THEN USE_THEN "ak" ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  X_GEN_TAC `y:C->bool` THEN DISCH_THEN(LABEL_TAC "py") THEN
  USE_THEN "py" (fun th -> USE_THEN "degb" (fun dg ->
    LABEL_TAC "dy" (MATCH_MP dg th))) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:C` THEN DISCH_THEN(LABEL_TAC "ak") THEN CONJ_TAC THENL
     [USE_THEN "py" (fun th -> MATCH_MP_TAC(REWRITE_RULE[I_THM]
        (el 6 (CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th))))) THEN
      USE_THEN "ak" ACCEPT_TAC;
      MP_TAC(ISPECL [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`; `a:C`]
        CURVE_EVAL_CONST) THEN
      REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`x:C`; `z:C`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`; `x:C`;
                   `z:C`] CURVE_EVAL_ADD) THEN
    USE_THEN "kadd" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`x:C`; `z:C`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`kb:C ring`; `fb:C ring`; `I:C->C`; `y:C->bool`; `x:C`;
                   `z:C`] CURVE_EVAL_MUL) THEN
    USE_THEN "kmul" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* 3. THE VALUES AT THE NODES AND THE POLAR PARTS.                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For every node xs e there is a function of vsp that vanishes at all the   *)
(* other nodes and not at xs e (Riemann-Roch for the t poles ys j and the    *)
(* t zeros xs e', e' <> e; it does not vanish at xs e by general position).  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GENUS_ZERO_NODE_BASIS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts vsp.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     curve_lspace (subfield_generated fb (IMAGE s v),fb) I
       (iterate frag_add (IMAGE ys {j | j < t}) frag_of) = vsp
     ==> !e. e < m
             ==> ?x. x IN vsp /\
                     ~(curve_eval (subfield_generated fb (IMAGE s v),fb) I
                         (xs e) x = ring_0 fb) /\
                     !e'. e' < m /\ ~(e' = e)
                          ==> curve_eval (subfield_generated fb (IMAGE s v),fb)
                                I (xs e') x = ring_0 fb`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat vdef" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_RESIDUE_FACTS
               (CONJ c a)) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["feb",1; "acb",2; "co",4; "fg",5; "degb",6; "tm",7; "fy",8; "cy",9;
      "yf",11; "nim",12; "fn",13; "cn",14; "xf",15; "xinj",16; "gp",17])) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "vdef" (fun d ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_LSPACE_FACTS
               (CONJ c (CONJ a d))) in
    LABEL_TAC "vord" (el 5 ths) THEN LABEL_TAC "vnode" (el 7 ths)))) THEN
  LABEL_TAC "k0" (ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`]
    (el 1 (CONJUNCTS SUBFIELD_GENERATED))) THEN
  X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "el") THEN
  USE_THEN "el" (fun le -> USE_THEN "xf" (fun xf ->
    LABEL_TAC "xen" (CONJUNCT2(MATCH_MP xf le)))) THEN
  SUBGOAL_THEN
   `!w:C->bool. w IN IMAGE (ys:num->C->bool) {j | j < t}
        ==> curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I w /\
            ~(w IN nodes1)`
   (LABEL_TAC "tp") THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN
    DISCH_THEN(fun jl -> USE_THEN "yf" (fun yf ->
      let cs = CONJUNCTS(MATCH_MP yf jl) in
      REWRITE_TAC[el 0 cs; el 1 cs]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:C->bool. w IN nodes1
        ==> curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I w`
   (LABEL_TAC "np") THENL
   [USE_THEN "nim" SUBST1_TAC THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `e1:num` THEN
    DISCH_THEN(fun le -> USE_THEN "xf" (fun xf ->
      ACCEPT_TAC(CONJUNCT1(MATCH_MP xf le))));
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `IMAGE (ys:num->C->bool) {j | j < t}`;
    `(nodes1:(C->bool)->bool) DELETE (xs (e:num))`]
   CURVE_GENUS_ZERO_SECTION_EXISTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "fn" (fun th -> REWRITE_TAC[MATCH_MP FINITE_DELETE_IMP th]);
      GEN_TAC THEN DISCH_THEN(fun th -> USE_THEN "tp" (fun tp ->
        ACCEPT_TAC(CONJUNCT1(MATCH_MP tp th))));
      REWRITE_TAC[IN_DELETE] THEN GEN_TAC THEN
      DISCH_THEN(fun th -> USE_THEN "np" (fun np ->
        ACCEPT_TAC(MATCH_MP np (CONJUNCT1 th))));
      USE_THEN "fn" (fun th -> REWRITE_TAC[MATCH_MP CARD_DELETE th]) THEN
      USE_THEN "xen" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "cn" SUBST1_TAC THEN USE_THEN "cy" SUBST1_TAC THEN
      USE_THEN "tm" MP_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[IN_DELETE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:C` (CONJUNCTS_THEN2 (LABEL_TAC "xc")
   (CONJUNCTS_THEN2 (LABEL_TAC "xn") (LABEL_TAC "xo")))) THEN
  SUBGOAL_THEN
   `!w. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I w
        ==> (w IN IMAGE (ys:num->C->bool) {j | j < t}
             ==> -- &1 <= curve_ord fb w x) /\
            (~(w IN IMAGE ys {j | j < t}) ==> &0 <= curve_ord fb w x) /\
            (w IN nodes1 /\ ~(w = xs (e:num)) ==> &1 <= curve_ord fb w x)`
   (LABEL_TAC "xb") THENL
   [X_GEN_TAC `w:C->bool` THEN DISCH_THEN(LABEL_TAC "pw") THEN
    USE_THEN "pw" (fun pw -> USE_THEN "xo" (fun xo ->
      MP_TAC(MATCH_MP xo pw))) THEN
    ASM_CASES_TAC `(w:C->bool) IN IMAGE (ys:num->C->bool) {j | j < t}` THENL
     [FIRST_ASSUM(fun th -> USE_THEN "tp" (fun tp ->
        REWRITE_TAC[th; CONJUNCT2(MATCH_MP tp th)])) THEN
      INT_ARITH_TAC;
      FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
      ASM_CASES_TAC `(w:C->bool) IN nodes1 /\ ~(w = xs (e:num))` THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e'. e' < m /\ ~(e' = e)
         ==> &1 <= curve_ord fb ((xs:num->C->bool) e') x`
   (LABEL_TAC "xz") THENL
   [X_GEN_TAC `e1:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1l") (LABEL_TAC "e1n")) THEN
    USE_THEN "e1l" (fun le -> USE_THEN "xf" (fun xf ->
      LABEL_TAC "p1" (CONJUNCT1(MATCH_MP xf le)) THEN
      LABEL_TAC "n1" (CONJUNCT2(MATCH_MP xf le)))) THEN
    USE_THEN "p1" (fun p1 -> USE_THEN "xb" (fun xb ->
      MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(MATCH_MP xb p1))))) THEN
    USE_THEN "n1" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> USE_THEN "e1n" MP_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "xinj" MATCH_MP_TAC THEN REWRITE_TAC[th]) THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:C) IN vsp` (LABEL_TAC "xv") THENL
   [USE_THEN "vord" MATCH_MP_TAC THEN
    USE_THEN "xc" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `w:C->bool` THEN
    DISCH_THEN(fun pw -> USE_THEN "xb" (fun xb ->
      let th = MATCH_MP xb pw in
      COND_CASES_TAC THENL
       [FIRST_ASSUM(fun c -> MP_TAC(MATCH_MP (CONJUNCT1 th) c)) THEN
        INT_ARITH_TAC;
        FIRST_ASSUM(fun c ->
          MP_TAC(MATCH_MP (CONJUNCT1(CONJUNCT2 th)) c)) THEN
        INT_ARITH_TAC]));
    ALL_TAC] THEN
  EXISTS_TAC `x:C` THEN USE_THEN "xv" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `!e'. e' < m
         ==> (curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                (xs e') x = ring_0 fb <=>
              &1 <= curve_ord fb (xs e') x)`
   (LABEL_TAC "ev0") THENL
   [X_GEN_TAC `e1:num` THEN DISCH_THEN(LABEL_TAC "e1l") THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xs:num->C->bool) e1`; `x:C`] CURVE_EVAL_EQ_0) THEN
    USE_THEN "k0" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "e1l" (fun le -> USE_THEN "xf" (fun xf ->
      ASSUME_TAC(CONJUNCT1(MATCH_MP xf le)))) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "degb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "vnode" MATCH_MP_TAC THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "el" (fun le -> USE_THEN "ev0" (fun ev ->
      REWRITE_TAC[MATCH_MP ev le])) THEN
    DISCH_THEN(LABEL_TAC "oe") THEN
    USE_THEN "xn" MP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "gp" MATCH_MP_TAC THEN
    USE_THEN "xc" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `y:C->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "py") (LABEL_TAC "ny")) THEN
      USE_THEN "py" (fun py -> USE_THEN "ny" (fun ny -> USE_THEN "xb"
       (fun xb -> ACCEPT_TAC
         (MATCH_MP (CONJUNCT1(CONJUNCT2(MATCH_MP xb py))) ny))));
      X_GEN_TAC `y:C->bool` THEN DISCH_THEN(LABEL_TAC "yt") THEN
      USE_THEN "yt" (fun yt -> USE_THEN "tp" (fun tp -> USE_THEN "xb"
       (fun xb -> ACCEPT_TAC
         (MATCH_MP (CONJUNCT1(MATCH_MP xb (CONJUNCT1(MATCH_MP tp yt))))
                   yt))));
      X_GEN_TAC `e1:num` THEN DISCH_THEN(LABEL_TAC "e1l") THEN
      ASM_CASES_TAC `e1:num = e` THENL
       [POP_ASSUM SUBST1_TAC THEN USE_THEN "oe" MP_TAC THEN INT_ARITH_TAC;
        POP_ASSUM(fun ne -> USE_THEN "e1l" (fun l1 -> USE_THEN "xz"
         (fun xz -> MP_TAC(MATCH_MP xz (CONJ l1 ne))))) THEN
        INT_ARITH_TAC]];
    X_GEN_TAC `e1:num` THEN DISCH_THEN(fun th ->
      USE_THEN "ev0" (fun ev ->
        REWRITE_TAC[MATCH_MP ev (CONJUNCT1 th)]) THEN
      USE_THEN "xz" (fun xz -> ACCEPT_TAC(MATCH_MP xz th)))]);;

(* ------------------------------------------------------------------------- *)
(* For every j < t there is a function of vsp whose polar part at ys j is    *)
(* not 0 and whose polar parts at the other ys i are 0: a function with one  *)
(* simple pole, at ys j (Riemann-Roch for the pole ys j and the zero xs 0;   *)
(* it has the pole, since a function without poles is a constant and         *)
(* vanishes at xs 0).                                                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GENUS_ZERO_POLE_BASIS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts vsp.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     curve_lspace (subfield_generated fb (IMAGE s v),fb) I
       (iterate frag_add (IMAGE ys {j | j < t}) frag_of) = vsp
     ==> !j. j < t
             ==> ?x. x IN vsp /\
                     ~(curve_eval (subfield_generated fb (IMAGE s v),fb) I
                         (ys j) (ring_mul fb (r1 (ts j)) x) = ring_0 fb) /\
                     !i. i < t /\ ~(i = j)
                         ==> curve_eval (subfield_generated fb (IMAGE s v),fb)
                               I (ys i) (ring_mul fb (r1 (ts i)) x) =
                             ring_0 fb`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat vdef" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_RESIDUE_FACTS
               (CONJ c a)) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["ffb",0; "feb",1; "acb",2; "co",4; "fg",5; "degb",6; "tm",7;
      "yinj",10; "yf",11; "xf",15; "const",18])) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "vdef" (fun d ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_LSPACE_FACTS
               (CONJ c (CONJ a d))) in
    LABEL_TAC "vord" (el 5 ths) THEN LABEL_TAC "vnode" (el 7 ths) THEN
    LABEL_TAC "vpol" (el 8 ths)))) THEN
  LABEL_TAC "k0" (ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`]
    (el 1 (CONJUNCTS SUBFIELD_GENERATED))) THEN
  X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
  USE_THEN "jl" (fun jl -> USE_THEN "yf" (fun yf ->
    let cs = CONJUNCTS(MATCH_MP yf jl) in
    LABEL_TAC "pj" (el 0 cs) THEN LABEL_TAC "nj" (el 1 cs))) THEN
  SUBGOAL_THEN `0 < m` (LABEL_TAC "m0") THENL
   [USE_THEN "tm" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  USE_THEN "m0" (fun m0 -> USE_THEN "xf" (fun xf ->
    LABEL_TAC "p0" (CONJUNCT1(MATCH_MP xf m0)) THEN
    LABEL_TAC "n0" (CONJUNCT2(MATCH_MP xf m0)))) THEN
  SUBGOAL_THEN `~((ys:num->C->bool) j = xs 0)` (LABEL_TAC "yx") THENL
   [DISCH_THEN(fun th -> USE_THEN "nj" MP_TAC THEN REWRITE_TAC[th]) THEN
    USE_THEN "n0" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `{(ys:num->C->bool) j}`; `{(xs:num->C->bool) 0}`]
   CURVE_GENUS_ZERO_SECTION_EXISTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[FINITE_SING; IN_SING; CARD_SING; LE_REFL;
                FORALL_UNWIND_THM2] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:C` (CONJUNCTS_THEN2 (LABEL_TAC "xc")
   (CONJUNCTS_THEN2 (LABEL_TAC "xn") (LABEL_TAC "xo")))) THEN
  SUBGOAL_THEN
   `!w. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I w /\
        ~(w = (ys:num->C->bool) j)
        ==> &0 <= curve_ord fb w x`
   (LABEL_TAC "xb") THENL
   [X_GEN_TAC `w:C->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pw") (LABEL_TAC "nw")) THEN
    USE_THEN "pw" (fun pw -> USE_THEN "xo" (fun xo ->
      MP_TAC(MATCH_MP xo pw))) THEN
    USE_THEN "nw" (fun th -> REWRITE_TAC[th]) THEN
    COND_CASES_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:C) IN vsp` (LABEL_TAC "xv") THENL
   [USE_THEN "vord" MATCH_MP_TAC THEN
    USE_THEN "xc" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `w:C->bool` THEN DISCH_THEN(LABEL_TAC "pw") THEN
    ASM_CASES_TAC `w = (ys:num->C->bool) j` THENL
     [POP_ASSUM(fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN `(ys:num->C->bool) j IN IMAGE ys {j | j < t}`
       (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `j:num` THEN
        USE_THEN "jl" (fun th -> REWRITE_TAC[th]);
        ALL_TAC] THEN
      USE_THEN "pj" (fun pj -> USE_THEN "xo" (fun xo ->
        MP_TAC(MATCH_MP xo pj))) THEN
      USE_THEN "yx" (fun th -> REWRITE_TAC[th]) THEN INT_ARITH_TAC;
      POP_ASSUM(fun nw -> USE_THEN "pw" (fun pw -> USE_THEN "xb" (fun xb ->
        MP_TAC(MATCH_MP xb (CONJ pw nw))))) THEN
      COND_CASES_TAC THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= curve_ord fb ((xs:num->C->bool) 0) (x:C)`
   (LABEL_TAC "o0") THENL
   [USE_THEN "p0" (fun p0 -> USE_THEN "xo" (fun xo ->
      MP_TAC(MATCH_MP xo p0))) THEN
    USE_THEN "yx" (fun th -> REWRITE_TAC[GSYM th]) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord fb ((ys:num->C->bool) j) (x:C) = -- &1`
   (LABEL_TAC "oj") THENL
   [MATCH_MP_TAC(INT_ARITH
     `&0 <= d + &1 /\ ~(&0 <= d) ==> d:int = -- &1`) THEN
    CONJ_TAC THENL
     [USE_THEN "pj" (fun pj -> USE_THEN "xo" (fun xo ->
        MP_TAC(MATCH_MP xo pj))) THEN
      USE_THEN "yx" (fun th -> REWRITE_TAC[th]) THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "reg") THEN
    USE_THEN "xn" (fun th ->
      MATCH_MP_TAC(MATCH_MP (TAUT `~p ==> p ==> F`) th)) THEN
    SUBGOAL_THEN
     `curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
        ((xs:num->C->bool) 0) x = x`
     (fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THENL
     [USE_THEN "const" (MP_TAC o SPEC `x:C`) THEN ANTS_TAC THENL
       [USE_THEN "xc" (fun th -> REWRITE_TAC[th]) THEN
        X_GEN_TAC `w:C->bool` THEN DISCH_THEN(LABEL_TAC "pw") THEN
        ASM_CASES_TAC `w = (ys:num->C->bool) j` THENL
         [POP_ASSUM SUBST1_TAC THEN USE_THEN "reg" ACCEPT_TAC;
          POP_ASSUM(fun nw -> USE_THEN "pw" (fun pw ->
            USE_THEN "xb" (fun xb ->
              ACCEPT_TAC(MATCH_MP xb (CONJ pw nw)))))];
        DISCH_THEN(fun th -> USE_THEN "p0" (fun p0 ->
          ACCEPT_TAC(MATCH_MP (CONJUNCT2 th) p0)))];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xs:num->C->bool) 0`; `x:C`] CURVE_EVAL_EQ_0) THEN
    USE_THEN "k0" (fun th -> REWRITE_TAC[th]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [USE_THEN "degb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "vnode" MATCH_MP_TAC THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC THEN USE_THEN "o0" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < t
        ==> ring_mul fb ((r1:B->C) (ts i)) x IN ring_carrier fb /\
            ~(ring_mul fb (r1 (ts i)) x = ring_0 fb) /\
            curve_ord fb ((ys:num->C->bool) i) (ring_mul fb (r1 (ts i)) x) =
            &1 + curve_ord fb (ys i) x`
   (LABEL_TAC "ui") THENL
   [X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "il") THEN
    USE_THEN "il" (fun il -> USE_THEN "yf" (fun yf ->
      let cs = CONJUNCTS(MATCH_MP yf il) in
      LABEL_TAC "pi" (el 0 cs) THEN LABEL_TAC "uc" (el 3 cs) THEN
      LABEL_TAC "uo" (el 4 cs))) THEN
    SUBGOAL_THEN `~((r1:B->C) (ts (i:num)) = ring_0 fb)`
     (LABEL_TAC "un") THENL
     [DISCH_THEN(fun th -> USE_THEN "uo" MP_TAC THEN
        REWRITE_TAC[th; CURVE_ORD_0]) THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "ffb" (fun ff -> USE_THEN "uc" (fun uc -> USE_THEN "xc" (fun xc ->
      REWRITE_TAC[MATCH_MP RING_MUL (CONJ uc xc);
                  MATCH_MP FIELD_MUL_EQ_0 (CONJ ff (CONJ uc xc))]))) THEN
    USE_THEN "un" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "xn" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(ys:num->C->bool) i`; `(r1:B->C) (ts (i:num))`; `x:C`]
     CURVE_ORD_MUL) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "uo" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  EXISTS_TAC `x:C` THEN USE_THEN "xv" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(ys:num->C->bool) j`; `ring_mul fb ((r1:B->C) (ts (j:num))) x`]
     CURVE_EVAL_NONZERO) THEN
    USE_THEN "k0" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "jl" (fun jl -> USE_THEN "ui" (fun ui ->
      let cs = CONJUNCTS(MATCH_MP ui jl) in
      REWRITE_TAC[el 0 cs; el 1 cs; el 2 cs])) THEN
    USE_THEN "oj" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "feb" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "pj" (fun pj -> USE_THEN "degb" (fun dg ->
      REWRITE_TAC[pj; MATCH_MP dg pj])) THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "il") (LABEL_TAC "ij")) THEN
  USE_THEN "il" (fun il -> USE_THEN "yf" (fun yf ->
    LABEL_TAC "pi" (CONJUNCT1(MATCH_MP yf il)))) THEN
  USE_THEN "il" (fun il -> USE_THEN "ui" (fun ui ->
    let cs = CONJUNCTS(MATCH_MP ui il) in
    LABEL_TAC "un" (el 1 cs) THEN LABEL_TAC "uo" (el 2 cs))) THEN
  SUBGOAL_THEN `&0 <= curve_ord fb ((ys:num->C->bool) i) (x:C)`
   (LABEL_TAC "oi") THENL
   [USE_THEN "xb" MATCH_MP_TAC THEN
    USE_THEN "pi" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> USE_THEN "ij" MP_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "yinj" MATCH_MP_TAC THEN REWRITE_TAC[th]) THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `(ys:num->C->bool) i`; `ring_mul fb ((r1:B->C) (ts (i:num))) x`]
   CURVE_EVAL_EQ_0) THEN
  USE_THEN "k0" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "degb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "vpol" MATCH_MP_TAC THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC THEN USE_THEN "uo" SUBST1_TAC THEN
    USE_THEN "oi" MP_TAC THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The value at a place of the residue curve commutes with subtraction on    *)
(* the functions regular at the place.                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_RESIDUE_EVAL_SUB = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !y x z.
           curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
           x IN y /\ z IN y
           ==> ring_sub fb x z IN y /\
               curve_eval (subfield_generated fb (IMAGE s v),fb) I y
                 (ring_sub fb x z) =
               ring_sub fb
                (curve_eval (subfield_generated fb (IMAGE s v),fb) I y x)
                (curve_eval (subfield_generated fb (IMAGE s v),fb) I y z)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_RESIDUE_CONSTANTS th) in
    LABEL_TAC "kcs" (el 0 ths) THEN LABEL_TAC "evk" (el 7 ths) THEN
    LABEL_TAC "evp" (el 8 ths)) THEN
  MAP_EVERY X_GEN_TAC [`y:C->bool`; `x:C`; `z:C`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "py")
   (CONJUNCTS_THEN2 (LABEL_TAC "xy") (LABEL_TAC "zy"))) THEN
  USE_THEN "py" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th) in
    LABEL_TAC "sub" (el 2 ths) THEN LABEL_TAC "yc" (el 3 ths)) THEN
  USE_THEN "py" (fun th -> USE_THEN "evp" (fun ev ->
    LABEL_TAC "eadd" (el 1 (CONJUNCTS(MATCH_MP ev th))))) THEN
  SUBGOAL_THEN `(x:C) IN ring_carrier fb /\ z IN ring_carrier fb`
   (CONJUNCTS_THEN2 (LABEL_TAC "xc") (LABEL_TAC "zc")) THENL
   [CONJ_TAC THEN
    USE_THEN "yc" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub fb (x:C) z IN y` (LABEL_TAC "dy") THENL
   [MATCH_MP_TAC IN_SUBRING_SUB THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "dy" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`fb:C ring`;
    `curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I y
       (ring_sub fb x z)`;
    `curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I y x`;
    `curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I y z`]
   RING_EQ_SUB_LADD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    USE_THEN "kcs" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    USE_THEN "evk" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "dy" (fun dy -> USE_THEN "zy" (fun zy -> USE_THEN "eadd" (fun ea ->
    REWRITE_TAC[GSYM(MATCH_MP ea (CONJ dy zy))]))) THEN
  AP_TERM_TAC THEN
  MATCH_MP_TAC(RING_RULE `!r x y:A. ring_add r (ring_sub r x y) y = x`) THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The values at the nodes as maps on vsp: the constants lie in vsp, vsp is  *)
(* closed under subtraction, and the value at xs e is additive, homogeneous  *)
(* over the constants, subtractive, and the identity on the constants.       *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_DATUM_NODE_VALUE_FACTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts vsp.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     curve_lspace (subfield_generated fb (IMAGE s v),fb) I
       (iterate frag_add (IMAGE ys {j | j < t}) frag_of) = vsp
     ==> (!c. c IN IMAGE s v ==> c IN vsp) /\
         (!x z. x IN vsp /\ z IN vsp ==> ring_sub fb x z IN vsp) /\
         (!e x z. e < m /\ x IN vsp /\ z IN vsp
                  ==> curve_eval (subfield_generated fb (IMAGE s v),fb) I
                        (xs e) (ring_add fb x z) =
                      ring_add fb
                       (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                          (xs e) x)
                       (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                          (xs e) z)) /\
         (!e a x. e < m /\ a IN IMAGE s v /\ x IN vsp
                  ==> curve_eval (subfield_generated fb (IMAGE s v),fb) I
                        (xs e) (ring_mul fb a x) =
                      ring_mul fb a
                       (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                          (xs e) x)) /\
         (!e x z. e < m /\ x IN vsp /\ z IN vsp
                  ==> curve_eval (subfield_generated fb (IMAGE s v),fb) I
                        (xs e) (ring_sub fb x z) =
                      ring_sub fb
                       (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                          (xs e) x)
                       (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                          (xs e) z)) /\
         (!e c. e < m /\ c IN IMAGE s v
                ==> curve_eval (subfield_generated fb (IMAGE s v),fb) I
                      (xs e) c = c)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dat vdef" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_RESIDUE_FACTS
               (CONJ c a)) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["feb",1; "carb",3; "xf",15])) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "vdef" (fun d ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_LSPACE_FACTS
               (CONJ c (CONJ a d))) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["vneg",2; "vadd",3; "vord",5; "vnode",7]))) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_RESIDUE_CONSTANTS th) in
    LABEL_TAC "kcs" (el 0 ths) THEN LABEL_TAC "evp" (el 8 ths)) THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "evs" (MATCH_MP CURVE_COVER_RESIDUE_EVAL_SUB th)) THEN
  SUBGOAL_THEN
   `!e x. e < m /\ x IN vsp
          ==> curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                ((xs:num->C->bool) e) /\
              x IN xs e`
   (LABEL_TAC "nx") THENL
   [MAP_EVERY X_GEN_TAC [`e:num`; `x:C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "le") (LABEL_TAC "xv")) THEN
    USE_THEN "le" (fun le -> USE_THEN "xf" (fun xf ->
      REWRITE_TAC[CONJUNCT1(MATCH_MP xf le)])) THEN
    USE_THEN "vnode" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:C` THEN DISCH_THEN(LABEL_TAC "ck") THEN
    USE_THEN "vord" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "kcs" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      USE_THEN "ck" ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `w:C->bool` THEN DISCH_THEN(LABEL_TAC "pw") THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `w:C->bool`; `c:C`] CURVE_ORD_CONST) THEN
    REWRITE_TAC[I_THM] THEN
    USE_THEN "carb" (fun th -> REWRITE_TAC[th]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN INT_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`x:C`; `z:C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xv") (LABEL_TAC "zv")) THEN
    REWRITE_TAC[ring_sub] THEN USE_THEN "vadd" MATCH_MP_TAC THEN
    USE_THEN "xv" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "vneg" MATCH_MP_TAC THEN USE_THEN "zv" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`e:num`; `x:C`; `z:C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "le")
     (CONJUNCTS_THEN2 (LABEL_TAC "xv") (LABEL_TAC "zv"))) THEN
    USE_THEN "le" (fun le -> USE_THEN "xv" (fun xv -> USE_THEN "zv" (fun zv ->
     USE_THEN "nx" (fun nx -> USE_THEN "evp" (fun ev ->
      let px = MATCH_MP nx (CONJ le xv) and pz = MATCH_MP nx (CONJ le zv) in
      ACCEPT_TAC(MATCH_MP (el 1 (CONJUNCTS(MATCH_MP ev (CONJUNCT1 px))))
                  (CONJ (CONJUNCT2 px) (CONJUNCT2 pz))))))));
    MAP_EVERY X_GEN_TAC [`e:num`; `a:C`; `x:C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "le")
     (CONJUNCTS_THEN2 (LABEL_TAC "ak") (LABEL_TAC "xv"))) THEN
    USE_THEN "le" (fun le -> USE_THEN "xv" (fun xv -> USE_THEN "ak" (fun ak ->
     USE_THEN "nx" (fun nx -> USE_THEN "evp" (fun ev ->
      let px = MATCH_MP nx (CONJ le xv) in
      let cs = CONJUNCTS(MATCH_MP ev (CONJUNCT1 px)) in
      let ca = MATCH_MP (el 0 cs) ak in
      REWRITE_TAC[MATCH_MP (el 2 cs) (CONJ (CONJUNCT1 ca) (CONJUNCT2 px));
                  CONJUNCT2 ca])))));
    MAP_EVERY X_GEN_TAC [`e:num`; `x:C`; `z:C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "le")
     (CONJUNCTS_THEN2 (LABEL_TAC "xv") (LABEL_TAC "zv"))) THEN
    USE_THEN "le" (fun le -> USE_THEN "xv" (fun xv -> USE_THEN "zv" (fun zv ->
     USE_THEN "nx" (fun nx -> USE_THEN "evs" (fun ev ->
      let px = MATCH_MP nx (CONJ le xv) and pz = MATCH_MP nx (CONJ le zv) in
      ACCEPT_TAC(CONJUNCT2(MATCH_MP ev
       (CONJ (CONJUNCT1 px) (CONJ (CONJUNCT2 px) (CONJUNCT2 pz))))))))));
    MAP_EVERY X_GEN_TAC [`e:num`; `c:C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "le") (LABEL_TAC "ck")) THEN
    USE_THEN "le" (fun le -> USE_THEN "ck" (fun ck ->
     USE_THEN "xf" (fun xf -> USE_THEN "evp" (fun ev ->
      ACCEPT_TAC(CONJUNCT2(MATCH_MP
       (el 0 (CONJUNCTS(MATCH_MP ev (CONJUNCT1(MATCH_MP xf le))))) ck))))))]);;

(* ------------------------------------------------------------------------- *)
(* The polar parts as maps on vsp: pol j x = (u j x)(ys j) is additive,      *)
(* homogeneous over the constants, subtractive, and 0 on the constants.      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_DATUM_POLAR_FACTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts vsp.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     curve_lspace (subfield_generated fb (IMAGE s v),fb) I
       (iterate frag_add (IMAGE ys {j | j < t}) frag_of) = vsp
     ==> (!j x z. j < t /\ x IN vsp /\ z IN vsp
                  ==> curve_eval (subfield_generated fb (IMAGE s v),fb) I
                        (ys j) (ring_mul fb (r1 (ts j)) (ring_add fb x z)) =
                      ring_add fb
                       (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                          (ys j) (ring_mul fb (r1 (ts j)) x))
                       (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                          (ys j) (ring_mul fb (r1 (ts j)) z))) /\
         (!j a x. j < t /\ a IN IMAGE s v /\ x IN vsp
                  ==> curve_eval (subfield_generated fb (IMAGE s v),fb) I
                        (ys j) (ring_mul fb (r1 (ts j)) (ring_mul fb a x)) =
                      ring_mul fb a
                       (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                          (ys j) (ring_mul fb (r1 (ts j)) x))) /\
         (!j x z. j < t /\ x IN vsp /\ z IN vsp
                  ==> curve_eval (subfield_generated fb (IMAGE s v),fb) I
                        (ys j) (ring_mul fb (r1 (ts j)) (ring_sub fb x z)) =
                      ring_sub fb
                       (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                          (ys j) (ring_mul fb (r1 (ts j)) x))
                       (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                          (ys j) (ring_mul fb (r1 (ts j)) z))) /\
         (!j c. j < t /\ c IN IMAGE s v
                ==> curve_eval (subfield_generated fb (IMAGE s v),fb) I
                      (ys j) (ring_mul fb (r1 (ts j)) c) = ring_0 fb)`,
  let lemma1 = prove
   (`!(r:C ring) u a x.
        u IN ring_carrier r /\ a IN ring_carrier r /\ x IN ring_carrier r
        ==> ring_mul r u (ring_mul r a x) = ring_mul r a (ring_mul r u x)`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemma2 = prove
   (`!(r:C ring) u x z.
        u IN ring_carrier r /\ x IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_mul r u (ring_sub r x z) =
            ring_sub r (ring_mul r u x) (ring_mul r u z)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov dat vdef" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_RESIDUE_FACTS
               (CONJ c a)) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["ffb",0; "feb",1; "degb",6; "yf",11])) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "vdef" (fun d ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_LSPACE_FACTS
               (CONJ c (CONJ a d))) in
    LABEL_TAC "vsub" (el 0 ths) THEN LABEL_TAC "vpol" (el 8 ths)))) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_RESIDUE_CONSTANTS th) in
    LABEL_TAC "kcs" (el 0 ths) THEN LABEL_TAC "evp" (el 8 ths)) THEN
  USE_THEN "cov" (fun th ->
    LABEL_TAC "evs" (MATCH_MP CURVE_COVER_RESIDUE_EVAL_SUB th)) THEN
  LABEL_TAC "k0" (ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`]
    (el 1 (CONJUNCTS SUBFIELD_GENERATED))) THEN
  SUBGOAL_THEN
   `!j x. j < t /\ x IN vsp
          ==> x IN ring_carrier fb /\
              ring_mul fb ((r1:B->C) (ts j)) x IN (ys:num->C->bool) j`
   (LABEL_TAC "ux") THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `x:C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jl") (LABEL_TAC "xv")) THEN
    CONJ_TAC THENL
     [USE_THEN "vsub" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      USE_THEN "xv" ACCEPT_TAC;
      USE_THEN "vpol" MATCH_MP_TAC THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < t
        ==> curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
              ((ys:num->C->bool) j) /\
            (r1:B->C) (ts j) IN ring_carrier fb /\
            r1 (ts j) IN ys j /\
            curve_eval (subfield_generated fb (IMAGE s v),fb) I (ys j)
              (r1 (ts j)) = ring_0 fb`
   (LABEL_TAC "uf") THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "jl" (fun jl -> USE_THEN "yf" (fun yf ->
      let cs = CONJUNCTS(MATCH_MP yf jl) in
      LABEL_TAC "pj" (el 0 cs) THEN LABEL_TAC "uc" (el 3 cs) THEN
      LABEL_TAC "uo" (el 4 cs))) THEN
    SUBGOAL_THEN `~((r1:B->C) (ts (j:num)) = ring_0 fb)`
     (LABEL_TAC "un") THENL
     [DISCH_THEN(fun th -> USE_THEN "uo" MP_TAC THEN
        REWRITE_TAC[th; CURVE_ORD_0]) THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(r1:B->C) (ts (j:num)) IN (ys:num->C->bool) j`
     (LABEL_TAC "uy") THENL
     [MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `(ys:num->C->bool) j`; `(r1:B->C) (ts (j:num))`]
       CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "uo" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "pj" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "uc" (fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    USE_THEN "pj" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "uc" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "uy" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(ys:num->C->bool) j`; `(r1:B->C) (ts (j:num))`] CURVE_EVAL_EQ_0) THEN
    USE_THEN "k0" (fun th -> REWRITE_TAC[th]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "degb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN USE_THEN "uo" SUBST1_TAC THEN
      CONV_TAC INT_REDUCE_CONV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `x:C`; `z:C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jl")
     (CONJUNCTS_THEN2 (LABEL_TAC "xv") (LABEL_TAC "zv"))) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "xv" (fun xv -> USE_THEN "zv" (fun zv ->
     USE_THEN "ux" (fun ux -> USE_THEN "uf" (fun uf ->
     USE_THEN "evp" (fun ev ->
      let px = MATCH_MP ux (CONJ jl xv) and pz = MATCH_MP ux (CONJ jl zv) in
      let fj = CONJUNCTS(MATCH_MP uf jl) in
      REWRITE_TAC[MATCH_MP RING_ADD_LDISTRIB
        (CONJ (el 1 fj) (CONJ (CONJUNCT1 px) (CONJUNCT1 pz)))] THEN
      ACCEPT_TAC(MATCH_MP (el 1 (CONJUNCTS(MATCH_MP ev (el 0 fj))))
                  (CONJ (CONJUNCT2 px) (CONJUNCT2 pz)))))))));
    MAP_EVERY X_GEN_TAC [`j:num`; `a:C`; `x:C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jl")
     (CONJUNCTS_THEN2 (LABEL_TAC "ak") (LABEL_TAC "xv"))) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "xv" (fun xv -> USE_THEN "ak" (fun ak ->
     USE_THEN "ux" (fun ux -> USE_THEN "uf" (fun uf ->
     USE_THEN "evp" (fun ev -> USE_THEN "kcs" (fun kcs ->
      let px = MATCH_MP ux (CONJ jl xv) in
      let fj = CONJUNCTS(MATCH_MP uf jl) in
      let cs = CONJUNCTS(MATCH_MP ev (el 0 fj)) in
      let ca = MATCH_MP (el 0 cs) ak in
      let ac = MATCH_MP (GEN_REWRITE_RULE I [SUBSET] kcs) ak in
      REWRITE_TAC[MATCH_MP lemma1
        (CONJ (el 1 fj) (CONJ ac (CONJUNCT1 px)))] THEN
      REWRITE_TAC[MATCH_MP (el 2 cs) (CONJ (CONJUNCT1 ca) (CONJUNCT2 px));
                  CONJUNCT2 ca])))))));
    MAP_EVERY X_GEN_TAC [`j:num`; `x:C`; `z:C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jl")
     (CONJUNCTS_THEN2 (LABEL_TAC "xv") (LABEL_TAC "zv"))) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "xv" (fun xv -> USE_THEN "zv" (fun zv ->
     USE_THEN "ux" (fun ux -> USE_THEN "uf" (fun uf ->
     USE_THEN "evs" (fun ev ->
      let px = MATCH_MP ux (CONJ jl xv) and pz = MATCH_MP ux (CONJ jl zv) in
      let fj = CONJUNCTS(MATCH_MP uf jl) in
      REWRITE_TAC[MATCH_MP lemma2
        (CONJ (el 1 fj) (CONJ (CONJUNCT1 px) (CONJUNCT1 pz)))] THEN
      ACCEPT_TAC(CONJUNCT2(MATCH_MP ev
       (CONJ (el 0 fj) (CONJ (CONJUNCT2 px) (CONJUNCT2 pz)))))))))));
    MAP_EVERY X_GEN_TAC [`j:num`; `c:C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jl") (LABEL_TAC "ck")) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "ck" (fun ck ->
     USE_THEN "uf" (fun uf -> USE_THEN "evp" (fun ev ->
     USE_THEN "kcs" (fun kcs ->
      let fj = CONJUNCTS(MATCH_MP uf jl) in
      let cs = CONJUNCTS(MATCH_MP ev (el 0 fj)) in
      let ca = MATCH_MP (el 0 cs) ck in
      let ccar = MATCH_MP (GEN_REWRITE_RULE I [SUBSET] kcs) ck in
      REWRITE_TAC[MATCH_MP (el 2 cs) (CONJ (el 2 fj) (CONJUNCT1 ca));
                  el 3 fj; CONJUNCT2 ca; MATCH_MP RING_MUL_LZERO ccar])))))]);;

(* ------------------------------------------------------------------------- *)
(* A function of vsp that vanishes at all the nodes is 0 (general position   *)
(* of the datum).                                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_DATUM_NODE_VALUES_EQ_0 = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts vsp.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     curve_lspace (subfield_generated fb (IMAGE s v),fb) I
       (iterate frag_add (IMAGE ys {j | j < t}) frag_of) = vsp
     ==> !x. x IN vsp /\
             (!e. e < m
                  ==> curve_eval (subfield_generated fb (IMAGE s v),fb) I
                        (xs e) x = ring_0 fb)
             ==> x = ring_0 fb`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dat vdef" THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_RESIDUE_FACTS
               (CONJ c a)) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["feb",1; "degb",6; "yf",11; "xf",15; "gp",17])) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "vdef" (fun d ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_LSPACE_FACTS
               (CONJ c (CONJ a d))) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["vsub",0; "vmo",6; "vnode",7]))) THEN
  LABEL_TAC "k0" (ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`]
    (el 1 (CONJUNCTS SUBFIELD_GENERATED))) THEN
  X_GEN_TAC `x:C` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xv") (LABEL_TAC "xe")) THEN
  ASM_CASES_TAC `x = ring_0 (fb:C ring)` THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "xn") THEN
  SUBGOAL_THEN `(x:C) IN ring_carrier fb` (LABEL_TAC "xc") THENL
   [USE_THEN "vsub" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    USE_THEN "xv" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "gp" MATCH_MP_TAC THEN
  USE_THEN "xc" (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `w:C->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pw") (LABEL_TAC "nw")) THEN
    USE_THEN "xv" (fun xv -> USE_THEN "xn" (fun xn -> USE_THEN "pw" (fun pw ->
      USE_THEN "vmo" (fun vm ->
        MP_TAC(MATCH_MP vm (CONJ xv (CONJ xn pw))))))) THEN
    USE_THEN "nw" (fun th -> REWRITE_TAC[th]) THEN INT_ARITH_TAC;
    REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN
    DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "jl" (fun jl -> USE_THEN "yf" (fun yf ->
      LABEL_TAC "pj" (CONJUNCT1(MATCH_MP yf jl)))) THEN
    USE_THEN "xv" (fun xv -> USE_THEN "xn" (fun xn -> USE_THEN "pj" (fun pw ->
      USE_THEN "vmo" (fun vm ->
        MP_TAC(MATCH_MP vm (CONJ xv (CONJ xn pw))))))) THEN
    COND_CASES_TAC THEN INT_ARITH_TAC;
    X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "le") THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xs:num->C->bool) e`; `x:C`] CURVE_EVAL_EQ_0) THEN
    USE_THEN "k0" (fun th -> REWRITE_TAC[th]) THEN
    ANTS_TAC THENL
     [USE_THEN "le" (fun le -> USE_THEN "xf" (fun xf ->
        ASSUME_TAC(CONJUNCT1(MATCH_MP xf le)))) THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [USE_THEN "degb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "vnode" MATCH_MP_TAC THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "le" (fun le -> USE_THEN "xe" (fun xe ->
        REWRITE_TAC[MATCH_MP xe le])) THEN
      INT_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The values at the nodes: every m-tuple of constants is the tuple of       *)
(* values of exactly one function of vsp.                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GENUS_ZERO_NODE_VALUES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts)
     ==> !c. (!e. e < m ==> c e IN IMAGE s v)
             ==> ?!hh. hh IN curve_lspace
                         (subfield_generated fb (IMAGE s v),fb) I
                         (iterate frag_add (IMAGE ys {j | j < t}) frag_of) /\
                       !e. e < m
                           ==> curve_eval
                                 (subfield_generated fb (IMAGE s v),fb) I
                                 (xs e) hh = c e`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat" THEN
  ABBREV_TAC
   `vsp = curve_lspace (subfield_generated fb (IMAGE (s:A->C) v),fb) I
            (iterate frag_add (IMAGE (ys:num->C->bool) {j | j < t})
               frag_of)` THEN
  POP_ASSUM(LABEL_TAC "vdef") THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    LABEL_TAC "ffb" (el 0 (CONJUNCTS(MATCH_MP
      CURVE_COVER_DATUM_RESIDUE_FACTS (CONJ c a)))))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "vdef" (fun d ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_LSPACE_FACTS
               (CONJ c (CONJ a d))) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["vsub",0; "v0",1; "vadd",3; "vmul",4]))) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_RESIDUE_CONSTANTS th) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["kcs",0; "kz",1; "kmul",3; "kinv",6; "evk",7]) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "vdef" (fun d ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_NODE_VALUE_FACTS
               (CONJ c (CONJ a d))) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["vsb",1; "eadd",2; "emul",3; "esub",4]))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "vdef" (fun d ->
    LABEL_TAC "ez" (MATCH_MP CURVE_COVER_DATUM_NODE_VALUES_EQ_0
      (CONJ c (CONJ a d)))))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "vdef" (fun d ->
    LABEL_TAC "bas" (MATCH_MP CURVE_COVER_GENUS_ZERO_NODE_BASIS
      (CONJ c (CONJ g (CONJ a d)))))))) THEN
  X_GEN_TAC `c:num->C` THEN DISCH_THEN(LABEL_TAC "ck") THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`fb:C ring`; `IMAGE (s:A->C) v`; `vsp:C->bool`;
      `\e x. curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
               ((xs:num->C->bool) e) x`; `m:num`]
     RING_LINEAR_INTERPOLATION)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "evk" (fun th -> REWRITE_TAC[th]);
      DISCH_THEN(MP_TAC o SPEC `c:num->C`) THEN ANTS_TAC THENL
       [USE_THEN "ck" ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:C`; `z:C`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "xv") (LABEL_TAC "xe"))
   (CONJUNCTS_THEN2 (LABEL_TAC "zv") (LABEL_TAC "ze"))) THEN
  USE_THEN "xv" (fun xv -> USE_THEN "zv" (fun zv -> USE_THEN "vsub" (fun vs ->
    let sb = GEN_REWRITE_RULE I [SUBSET] vs in
    REWRITE_TAC[GSYM(MATCH_MP RING_SUB_EQ_0
      (CONJ (MATCH_MP sb xv) (MATCH_MP sb zv)))]))) THEN
  USE_THEN "ez" MATCH_MP_TAC THEN CONJ_TAC THENL
   [USE_THEN "vsb" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "le") THEN
  USE_THEN "le" (fun le -> USE_THEN "xv" (fun xv -> USE_THEN "zv" (fun zv ->
    USE_THEN "esub" (fun es ->
      REWRITE_TAC[MATCH_MP es (CONJ le (CONJ xv zv))])))) THEN
  USE_THEN "le" (fun le -> USE_THEN "xe" (fun xe -> USE_THEN "ze" (fun ze ->
    REWRITE_TAC[MATCH_MP xe le; MATCH_MP ze le]))) THEN
  MATCH_MP_TAC RING_SUB_REFL THEN
  USE_THEN "kcs" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  USE_THEN "ck" MATCH_MP_TAC THEN USE_THEN "le" ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The polar parts: every t-tuple of constants is the tuple of polar parts   *)
(* of a function of vsp, and the functions of vsp without polar part are     *)
(* the constants.                                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_POLAR_PARTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts)
     ==> (!a. (!j. j < t ==> a j IN IMAGE s v)
              ==> ?hh. hh IN curve_lspace
                         (subfield_generated fb (IMAGE s v),fb) I
                         (iterate frag_add (IMAGE ys {j | j < t}) frag_of) /\
                       !j. j < t
                           ==> curve_eval
                                 (subfield_generated fb (IMAGE s v),fb) I
                                 (ys j) (ring_mul fb (r1 (ts j)) hh) = a j) /\
         (!hh. hh IN curve_lspace (subfield_generated fb (IMAGE s v),fb) I
                       (iterate frag_add (IMAGE ys {j | j < t}) frag_of) /\
               (!j. j < t
                    ==> curve_eval (subfield_generated fb (IMAGE s v),fb) I
                          (ys j) (ring_mul fb (r1 (ts j)) hh) = ring_0 fb)
               ==> hh IN IMAGE s v)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat" THEN
  ABBREV_TAC
   `vsp = curve_lspace (subfield_generated fb (IMAGE (s:A->C) v),fb) I
            (iterate frag_add (IMAGE (ys:num->C->bool) {j | j < t})
               frag_of)` THEN
  POP_ASSUM(LABEL_TAC "vdef") THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_RESIDUE_FACTS
               (CONJ c a)) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["ffb",0; "feb",1; "degb",6; "yf",11; "const",18])) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "vdef" (fun d ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_LSPACE_FACTS
               (CONJ c (CONJ a d))) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["vsub",0; "v0",1; "vadd",3; "vmul",4; "vmo",6; "vpol",8]))) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_RESIDUE_CONSTANTS th) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["kcs",0; "kz",1; "kmul",3; "kinv",6; "evk",7]) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "vdef" (fun d ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_POLAR_FACTS
               (CONJ c (CONJ a d))) in
    LABEL_TAC "padd" (el 0 ths) THEN LABEL_TAC "pmul" (el 1 ths)))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "vdef" (fun d ->
    LABEL_TAC "bas" (MATCH_MP CURVE_COVER_GENUS_ZERO_POLE_BASIS
      (CONJ c (CONJ g (CONJ a d)))))))) THEN
  LABEL_TAC "k0" (ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`]
    (el 1 (CONJUNCTS SUBFIELD_GENERATED))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:num->C` THEN DISCH_THEN(LABEL_TAC "ak") THEN
    MP_TAC(BETA_RULE(ISPECL
     [`fb:C ring`; `IMAGE (s:A->C) v`; `vsp:C->bool`;
      `\j x. curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
               ((ys:num->C->bool) j) (ring_mul fb ((r1:B->C) (ts j)) x)`;
      `t:num`]
     RING_LINEAR_INTERPOLATION)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "evk" (fun th -> REWRITE_TAC[th]);
      DISCH_THEN(MP_TAC o SPEC `a:num->C`) THEN ANTS_TAC THENL
       [USE_THEN "ak" ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  X_GEN_TAC `x:C` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xv") (LABEL_TAC "xe")) THEN
  ASM_CASES_TAC `x = ring_0 (fb:C ring)` THENL
   [POP_ASSUM SUBST1_TAC THEN USE_THEN "kz" ACCEPT_TAC; ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "xn") THEN
  SUBGOAL_THEN `(x:C) IN ring_carrier fb` (LABEL_TAC "xc") THENL
   [USE_THEN "vsub" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    USE_THEN "xv" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < t ==> &0 <= curve_ord fb ((ys:num->C->bool) j) (x:C)`
   (LABEL_TAC "oy") THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "jl" (fun jl -> USE_THEN "yf" (fun yf ->
      let cs = CONJUNCTS(MATCH_MP yf jl) in
      LABEL_TAC "pj" (el 0 cs) THEN LABEL_TAC "uc" (el 3 cs) THEN
      LABEL_TAC "uo" (el 4 cs))) THEN
    SUBGOAL_THEN `~((r1:B->C) (ts (j:num)) = ring_0 fb)`
     (LABEL_TAC "un") THENL
     [DISCH_THEN(fun th -> USE_THEN "uo" MP_TAC THEN
        REWRITE_TAC[th; CURVE_ORD_0]) THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_mul fb ((r1:B->C) (ts (j:num))) x = ring_0 fb)`
     (LABEL_TAC "uxn") THENL
     [USE_THEN "ffb" (fun ff -> USE_THEN "uc" (fun uc ->
       USE_THEN "xc" (fun xc ->
        REWRITE_TAC[MATCH_MP FIELD_MUL_EQ_0 (CONJ ff (CONJ uc xc))]))) THEN
      USE_THEN "un" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "xn" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(ys:num->C->bool) j`; `ring_mul fb ((r1:B->C) (ts (j:num))) x`]
     CURVE_EVAL_EQ_0) THEN
    USE_THEN "k0" (fun th -> REWRITE_TAC[th]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [USE_THEN "degb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "vpol" MATCH_MP_TAC THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "jl" (fun jl -> USE_THEN "xe" (fun xe ->
      REWRITE_TAC[MATCH_MP xe jl])) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(ys:num->C->bool) j`; `(r1:B->C) (ts (j:num))`; `x:C`]
     CURVE_ORD_MUL) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "uo" SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "const" (MP_TAC o SPEC `x:C`) THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)] THEN
  USE_THEN "xc" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `w:C->bool` THEN DISCH_THEN(LABEL_TAC "pw") THEN
  ASM_CASES_TAC `(w:C->bool) IN IMAGE (ys:num->C->bool) {j | j < t}` THENL
   [POP_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_IMAGE]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 SUBST1_TAC
     (LABEL_TAC "jl"))) THEN
    USE_THEN "oy" MATCH_MP_TAC THEN USE_THEN "jl" ACCEPT_TAC;
    POP_ASSUM(LABEL_TAC "nw") THEN
    USE_THEN "xv" (fun xv -> USE_THEN "xn" (fun xn -> USE_THEN "pw" (fun pw ->
      USE_THEN "vmo" (fun vm ->
        MP_TAC(MATCH_MP vm (CONJ xv (CONJ xn pw))))))) THEN
    USE_THEN "nw" (fun th -> REWRITE_TAC[th]) THEN INT_ARITH_TAC]);;

(* ========================================================================= *)
(* 4. THE COUNT OF THE POLAR PARTS WITH FROBENIUS-CONSTANT NODE VALUES.      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The linear algebra of the count, without the curve. In a field fb of      *)
(* prime characteristic p let kc be a set of constants that contains the     *)
(* fixed points of x |-> x^p, wv a set closed under subtraction that         *)
(* contains kc, evf 0, .., evf t and plf 0, .., plf (t - 1) maps on wv that  *)
(* commute with subtraction, the evf e the identity on kc and the plf j zero *)
(* on kc. If the evf give a bijection of wv with the (t + 1)-tuples of       *)
(* constants and the common zeros of the plf are the constants, then the     *)
(* tuples (plf j x) for the x in wv with evf e x ^ p - evf e x independent   *)
(* of e are exactly p^t: x is determined up to a constant by the differences *)
(* evf e x - evf 0 x, which are fixed by x |-> x^p.                          *)
(* ------------------------------------------------------------------------- *)

let FROBENIUS_DIFFERENCE_COUNT = prove
 (`!(fb:C ring) kc wv (evf:num->C->C) (plf:num->C->C) p m t.
        field fb /\ prime p /\ ring_char fb = p /\ t + 1 = m /\
        kc SUBSET ring_carrier fb /\ wv SUBSET ring_carrier fb /\
        (!c. c IN kc ==> c IN wv) /\
        (!x. x IN ring_carrier fb /\ ring_pow fb x p = x ==> x IN kc) /\
        (!x z. x IN wv /\ z IN wv ==> ring_sub fb x z IN wv) /\
        (!e x. e < m /\ x IN wv ==> evf e x IN kc) /\
        (!e x z. e < m /\ x IN wv /\ z IN wv
                 ==> evf e (ring_sub fb x z) =
                     ring_sub fb (evf e x) (evf e z)) /\
        (!e c. e < m /\ c IN kc ==> evf e c = c) /\
        (!j x. j < t /\ x IN wv ==> plf j x IN ring_carrier fb) /\
        (!j x z. j < t /\ x IN wv /\ z IN wv
                 ==> plf j (ring_sub fb x z) =
                     ring_sub fb (plf j x) (plf j z)) /\
        (!j c. j < t /\ c IN kc ==> plf j c = ring_0 fb) /\
        (!c. (!e. e < m ==> c e IN kc)
             ==> ?!x. x IN wv /\ !e. e < m ==> evf e x = c e) /\
        (!x. x IN wv /\ (!j. j < t ==> plf j x = ring_0 fb) ==> x IN kc)
        ==> {a | (!j. ~(j < t) ==> a j = ring_0 fb) /\
                 ?x. x IN wv /\ (!j. j < t ==> plf j x = a j) /\
                     !e. e < m
                         ==> ring_sub fb (ring_pow fb (evf e x) p) (evf e x) =
                             ring_sub fb (ring_pow fb (evf 0 x) p) (evf 0 x)}
            HAS_SIZE (p EXP t)`,
  let lemma = prove
   (`!(r:C ring) p y c.
        prime p /\ ring_of_num r p = ring_0 r /\
        y IN ring_carrier r /\ c IN ring_carrier r /\
        ring_sub r (ring_pow r y p) y = ring_sub r (ring_pow r c p) c
        ==> ring_pow r (ring_sub r y c) p = ring_sub r y c`,
    REPEAT GEN_TAC THEN INTRO_TAC "pp pz yc cc eq" THEN
    MP_TAC(ISPECL [`r:C ring`; `p:num`; `ring_sub r y c:C`; `c:C`]
      RING_FRESHMAN_PRIME) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC RING_SUB THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "yc" (fun yc -> USE_THEN "cc" (fun cc ->
      REWRITE_TAC[MATCH_MP
       (RING_RULE `!r x y:C. ring_add r (ring_sub r x y) y = x`)
       (CONJ yc cc)])) THEN
    DISCH_THEN(LABEL_TAC "fr") THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `!r a b c d e:C.
        a = ring_add r e d /\ ring_sub r a b = ring_sub r d c
        ==> e = ring_sub r b c`)) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_pow r y p:C`; `ring_pow r c p:C`] THEN
    USE_THEN "fr" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "eq" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(MATCH_MP_TAC RING_POW) THEN TRY(MATCH_MP_TAC RING_SUB) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC)) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "ffb pp chp tm kcs wvs kwv fpk wsub evk evsub evc plc plsub \
             plk ev polb" THEN
  USE_THEN "pp" (fun th -> LABEL_TAC "p0" (MATCH_MP PRIME_IMP_NZ th)) THEN
  USE_THEN "chp" (fun th ->
    LABEL_TAC "pz"
     (REWRITE_RULE[th] (ISPEC `fb:C ring` RING_OF_NUM_CHAR))) THEN
  SUBGOAL_THEN `ring_0 fb:C IN kc` (LABEL_TAC "z0") THENL
   [USE_THEN "fpk" MATCH_MP_TAC THEN
    REWRITE_TAC[RING_0; RING_POW_ZERO] THEN
    USE_THEN "p0" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{n:num->C | (!j. j < t
                     ==> n j IN ring_carrier fb /\
                         ring_pow fb (n j) p = n j) /\
                (!j. ~(j < t) ==> n j = ring_0 fb)} HAS_SIZE (p EXP t)`
   (LABEL_TAC "tsz") THENL
   [MP_TAC(ISPECL
     [`ring_0 fb:C`; `p:num`;
      `{x:C | x IN ring_carrier fb /\ ring_pow fb x p = x}`; `t:num`;
      `{j:num | j < t}`] HAS_SIZE_FUNSPACE) THEN
    REWRITE_TAC[IN_ELIM_THM; HAS_SIZE_NUMSEG_LT] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "chp" (fun th -> MP_TAC(REWRITE_RULE[th]
      (ISPEC `fb:C ring` FROBENIUS_FIXED_HAS_SIZE))) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "pp" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN USE_THEN "ffb" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x z:C. x IN wv /\ z IN wv /\
            (!e. e < m ==> (evf:num->C->C) e x = evf e z)
            ==> x = z`
   (LABEL_TAC "uniq") THENL
   [MAP_EVERY X_GEN_TAC [`x:C`; `z:C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xw")
     (CONJUNCTS_THEN2 (LABEL_TAC "zw") (LABEL_TAC "xz"))) THEN
    USE_THEN "ev" (MP_TAC o SPEC `\e:num. (evf:num->C->C) e z`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      USE_THEN "evk" MATCH_MP_TAC THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    USE_THEN "xw" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "zw" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "xz" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?hn. !n:num->C.
           (!j. j < t
                ==> n j IN ring_carrier fb /\ ring_pow fb (n j) p = n j) /\
           (!j. ~(j < t) ==> n j = ring_0 fb)
           ==> hn n IN wv /\ (evf:num->C->C) 0 (hn n) = ring_0 fb /\
               !j. j < t ==> evf (j + 1) (hn n) = n j`
   (X_CHOOSE_THEN `hn:(num->C)->C` (LABEL_TAC "hnf")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `n:num->C` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nf") (LABEL_TAC "nz")) THEN
    USE_THEN "ev" (MP_TAC o SPEC
     `\e:num. if e = 0 then ring_0 fb else (n:num->C) (e - 1)`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "le") THEN
      COND_CASES_TAC THENL [USE_THEN "z0" ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "fpk" MATCH_MP_TAC THEN USE_THEN "nf" MATCH_MP_TAC THEN
      POP_ASSUM MP_TAC THEN USE_THEN "le" MP_TAC THEN
      USE_THEN "tm" MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:C` (CONJUNCTS_THEN2 (LABEL_TAC "xw")
     (LABEL_TAC "xe")) o CONJUNCT1) THEN
    EXISTS_TAC `x:C` THEN USE_THEN "xw" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [USE_THEN "xe" (MP_TAC o SPEC `0`) THEN REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN USE_THEN "tm" MP_TAC THEN ARITH_TAC;
      X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
      USE_THEN "xe" (MP_TAC o SPEC `j + 1`) THEN
      REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB] THEN
      DISCH_THEN MATCH_MP_TAC THEN USE_THEN "jl" MP_TAC THEN
      USE_THEN "tm" MP_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?phf:(num->C)->num->C.
       !n j. phf n j =
             if j < t then (plf:num->C->C) j ((hn:(num->C)->C) n)
             else ring_0 fb`
   (X_CHOOSE_THEN `phf:(num->C)->num->C` (LABEL_TAC "phf")) THENL
   [EXISTS_TAC
     `\(n:num->C) (j:num).
        if j < t then (plf:num->C->C) j ((hn:(num->C)->C) n)
        else ring_0 fb` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!(u:(num->C)->bool) w n. w HAS_SIZE n /\ u = w ==> u HAS_SIZE n`) THEN
  EXISTS_TAC
   `IMAGE (phf:(num->C)->num->C)
      {n | (!j. j < t
                ==> n j IN ring_carrier fb /\ ring_pow fb (n j) p = n j) /\
           (!j. ~(j < t) ==> n j = ring_0 fb)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
    USE_THEN "tsz" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`n:num->C`; `n':num->C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nt")
     (CONJUNCTS_THEN2 (LABEL_TAC "nt'") (LABEL_TAC "pheq"))) THEN
    USE_THEN "nt" (fun nt -> USE_THEN "hnf" (fun hf ->
      let cs = CONJUNCTS(MATCH_MP hf nt) in
      LABEL_TAC "hw" (el 0 cs) THEN LABEL_TAC "h0" (el 1 cs) THEN
      LABEL_TAC "hj" (el 2 cs))) THEN
    USE_THEN "nt'" (fun nt -> USE_THEN "hnf" (fun hf ->
      let cs = CONJUNCTS(MATCH_MP hf nt) in
      LABEL_TAC "hw'" (el 0 cs) THEN LABEL_TAC "h0'" (el 1 cs) THEN
      LABEL_TAC "hj'" (el 2 cs))) THEN
    SUBGOAL_THEN
     `!j. j < t
          ==> (plf:num->C->C) j ((hn:(num->C)->C) n) = plf j (hn n')`
     (LABEL_TAC "pl") THENL
     [X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
      USE_THEN "pheq" (MP_TAC o C AP_THM `j:num`) THEN
      USE_THEN "phf" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "jl" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub fb ((hn:(num->C)->C) n) (hn n') IN wv`
     (LABEL_TAC "dw") THENL
     [USE_THEN "wsub" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub fb ((hn:(num->C)->C) n) (hn n') IN kc`
     (LABEL_TAC "dk") THENL
     [USE_THEN "polb" MATCH_MP_TAC THEN
      USE_THEN "dw" (fun th -> REWRITE_TAC[th]) THEN
      X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
      USE_THEN "jl" (fun jl -> USE_THEN "hw" (fun hw ->
       USE_THEN "hw'" (fun hw' -> USE_THEN "plsub" (fun ps ->
        REWRITE_TAC[MATCH_MP ps (CONJ jl (CONJ hw hw'))])))) THEN
      USE_THEN "jl" (fun jl -> USE_THEN "pl" (fun pl ->
        REWRITE_TAC[MATCH_MP pl jl])) THEN
      MATCH_MP_TAC RING_SUB_REFL THEN USE_THEN "plc" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(hn:(num->C)->C) n = hn n'` (LABEL_TAC "heq") THENL
     [USE_THEN "hw" (fun hw -> USE_THEN "hw'" (fun hw' ->
       USE_THEN "wvs" (fun ws ->
        let sb = GEN_REWRITE_RULE I [SUBSET] ws in
        REWRITE_TAC[GSYM(MATCH_MP RING_SUB_EQ_0
          (CONJ (MATCH_MP sb hw) (MATCH_MP sb hw')))]))) THEN
      SUBGOAL_THEN `0 < m` (LABEL_TAC "m0") THENL
       [USE_THEN "tm" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
      USE_THEN "m0" (fun m0 -> USE_THEN "dk" (fun dk -> USE_THEN "evc"
       (fun ec -> GEN_REWRITE_TAC LAND_CONV
          [SYM(MATCH_MP ec (CONJ m0 dk))]))) THEN
      USE_THEN "m0" (fun m0 -> USE_THEN "hw" (fun hw ->
       USE_THEN "hw'" (fun hw' -> USE_THEN "evsub" (fun es ->
        REWRITE_TAC[MATCH_MP es (CONJ m0 (CONJ hw hw'))])))) THEN
      USE_THEN "h0" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "h0'" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC RING_SUB_REFL THEN REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
    ASM_CASES_TAC `j < t` THENL
     [FIRST_ASSUM(fun jl -> USE_THEN "hj" (fun hj ->
        GEN_REWRITE_TAC LAND_CONV [SYM(MATCH_MP hj jl)])) THEN
      USE_THEN "heq" (fun th -> REWRITE_TAC[th]) THEN
      FIRST_ASSUM(fun jl -> USE_THEN "hj'" (fun hj ->
        ACCEPT_TAC(MATCH_MP hj jl)));
      FIRST_ASSUM(fun nj -> USE_THEN "nt" (fun nt -> USE_THEN "nt'"
       (fun nt' -> REWRITE_TAC[MATCH_MP (CONJUNCT2 nt) nj;
                               MATCH_MP (CONJUNCT2 nt') nj])))];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `a:num->C` THEN
  EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(X_CHOOSE_THEN `n:num->C` (CONJUNCTS_THEN2 SUBST1_TAC
     (LABEL_TAC "nt"))) THEN
    USE_THEN "nt" (fun nt -> USE_THEN "hnf" (fun hf ->
      let cs = CONJUNCTS(MATCH_MP hf nt) in
      LABEL_TAC "hw" (el 0 cs) THEN LABEL_TAC "h0" (el 1 cs) THEN
      LABEL_TAC "hj" (el 2 cs))) THEN
    USE_THEN "phf" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    EXISTS_TAC `(hn:(num->C)->C) n` THEN
    USE_THEN "hw" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    USE_THEN "h0" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RING_POW_ZERO] THEN
    USE_THEN "p0" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[MATCH_MP RING_SUB_REFL (ISPEC `fb:C ring` RING_0)] THEN
    X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "le") THEN
    ASM_CASES_TAC `e = 0` THENL
     [POP_ASSUM SUBST1_TAC THEN
      USE_THEN "h0" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[RING_POW_ZERO] THEN
      USE_THEN "p0" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[MATCH_MP RING_SUB_REFL (ISPEC `fb:C ring` RING_0)];
      ALL_TAC] THEN
    SUBGOAL_THEN `?j. j < t /\ e = j + 1`
     (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 (LABEL_TAC "jl")
       SUBST_ALL_TAC)) THENL
     [EXISTS_TAC `e - 1` THEN POP_ASSUM MP_TAC THEN
      USE_THEN "le" MP_TAC THEN USE_THEN "tm" MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "jl" (fun jl -> USE_THEN "hj" (fun hj ->
      REWRITE_TAC[MATCH_MP hj jl])) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "nt" (fun nt ->
      let cs = MATCH_MP (CONJUNCT1 nt) jl in
      REWRITE_TAC[CONJUNCT2 cs] THEN MATCH_MP_TAC RING_SUB_REFL THEN
      ACCEPT_TAC(CONJUNCT1 cs)))] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "az")
   (X_CHOOSE_THEN `x:C` (CONJUNCTS_THEN2 (LABEL_TAC "xw")
     (CONJUNCTS_THEN2 (LABEL_TAC "xa") (LABEL_TAC "xf"))))) THEN
  SUBGOAL_THEN `0 < m` (LABEL_TAC "m0") THENL
   [USE_THEN "tm" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(evf:num->C->C) 0 x IN kc` (LABEL_TAC "c0k") THENL
   [USE_THEN "evk" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "c0k" (fun th -> USE_THEN "kcs" (fun ks ->
    LABEL_TAC "c0c" (MATCH_MP (GEN_REWRITE_RULE I [SUBSET] ks) th))) THEN
  USE_THEN "c0k" (fun th -> USE_THEN "kwv" (fun kw ->
    LABEL_TAC "c0w" (MATCH_MP kw th))) THEN
  SUBGOAL_THEN
   `?n:num->C.
      !j. n j = if j < t
                then ring_sub fb ((evf:num->C->C) (j + 1) x) (evf 0 x)
                else ring_0 fb`
   (X_CHOOSE_THEN `n:num->C` (LABEL_TAC "ndef")) THENL
   [EXISTS_TAC
     `\j:num. if j < t
              then ring_sub fb ((evf:num->C->C) (j + 1) x) (evf 0 x)
              else ring_0 fb` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < t ==> (evf:num->C->C) (j + 1) x IN ring_carrier fb`
   (LABEL_TAC "ejc") THENL
   [X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "kcs" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    USE_THEN "evk" MATCH_MP_TAC THEN
    USE_THEN "xw" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "jl" MP_TAC THEN USE_THEN "tm" MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j. j < t
         ==> (n:num->C) j IN ring_carrier fb /\ ring_pow fb (n j) p = n j) /\
    (!j. ~(j < t) ==> n j = ring_0 fb)`
   (LABEL_TAC "nt") THENL
   [CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jl") THEN
    USE_THEN "ndef" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "jl" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "jl" (fun jl -> USE_THEN "ejc" (fun ej ->
      LABEL_TAC "yc" (MATCH_MP ej jl))) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC lemma THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "xf" MATCH_MP_TAC THEN USE_THEN "jl" MP_TAC THEN
      USE_THEN "tm" MP_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(hn:(num->C)->C) n = ring_sub fb x ((evf:num->C->C) 0 x)`
   (LABEL_TAC "hx") THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "uniq" MATCH_MP_TAC THEN
    USE_THEN "nt" (fun nt -> USE_THEN "hnf" (fun hf ->
      let cs = CONJUNCTS(MATCH_MP hf nt) in
      LABEL_TAC "hw" (el 0 cs) THEN LABEL_TAC "h0" (el 1 cs) THEN
      LABEL_TAC "hj" (el 2 cs))) THEN
    USE_THEN "hw" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [USE_THEN "wsub" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "le") THEN
    USE_THEN "le" (fun le -> USE_THEN "xw" (fun xw -> USE_THEN "c0w" (fun cw ->
      USE_THEN "evsub" (fun es ->
        REWRITE_TAC[MATCH_MP es (CONJ le (CONJ xw cw))])))) THEN
    USE_THEN "le" (fun le -> USE_THEN "c0k" (fun ck -> USE_THEN "evc"
     (fun ec -> REWRITE_TAC[MATCH_MP ec (CONJ le ck)]))) THEN
    ASM_CASES_TAC `e = 0` THENL
     [POP_ASSUM SUBST1_TAC THEN
      USE_THEN "h0" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC RING_SUB_REFL THEN USE_THEN "c0c" ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `?j. j < t /\ e = j + 1`
     (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 (LABEL_TAC "jl")
       SUBST_ALL_TAC)) THENL
     [EXISTS_TAC `e - 1` THEN POP_ASSUM MP_TAC THEN
      USE_THEN "le" MP_TAC THEN USE_THEN "tm" MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "jl" (fun jl -> USE_THEN "hj" (fun hj ->
      REWRITE_TAC[MATCH_MP hj jl])) THEN
    USE_THEN "ndef" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "jl" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  EXISTS_TAC `n:num->C` THEN
  USE_THEN "nt" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
  USE_THEN "phf" (fun th -> REWRITE_TAC[th]) THEN
  ASM_CASES_TAC `j < t` THENL
   [ALL_TAC;
    FIRST_ASSUM(fun nj -> USE_THEN "az" (fun az ->
      REWRITE_TAC[nj; MATCH_MP az nj]))] THEN
  POP_ASSUM(LABEL_TAC "jl") THEN
  USE_THEN "jl" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "hx" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "jl" (fun jl -> USE_THEN "xw" (fun xw -> USE_THEN "c0w" (fun cw ->
    USE_THEN "plsub" (fun ps ->
      REWRITE_TAC[MATCH_MP ps (CONJ jl (CONJ xw cw))])))) THEN
  USE_THEN "jl" (fun jl -> USE_THEN "c0k" (fun ck -> USE_THEN "plk" (fun pk ->
    REWRITE_TAC[MATCH_MP pk (CONJ jl ck)]))) THEN
  USE_THEN "jl" (fun jl -> USE_THEN "xa" (fun xa ->
    REWRITE_TAC[MATCH_MP xa jl])) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUB_RZERO THEN
  USE_THEN "jl" (fun jl -> USE_THEN "xa" (fun xa ->
    SUBST1_TAC(SYM(MATCH_MP xa jl)))) THEN
  USE_THEN "plc" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The count on the residue curve: in characteristic p the polar parts of    *)
(* the functions hh of vsp for which hh(xs e)^p - hh(xs e) does not depend   *)
(* on the node are exactly p^t.                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_FROBENIUS_FIXED_SIZE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     prime p /\ ring_char fb = p
     ==> {a | (!j. ~(j < t) ==> a j = ring_0 fb) /\
              ?hh. hh IN curve_lspace (subfield_generated fb (IMAGE s v),fb)
                           I
                           (iterate frag_add (IMAGE ys {j | j < t})
                              frag_of) /\
                   (!j. j < t
                        ==> curve_eval
                              (subfield_generated fb (IMAGE s v),fb) I
                              (ys j) (ring_mul fb (r1 (ts j)) hh) = a j) /\
                   !e. e < m
                       ==> ring_sub fb
                            (ring_pow fb
                              (curve_eval
                                (subfield_generated fb (IMAGE s v),fb) I
                                (xs e) hh) p)
                            (curve_eval
                              (subfield_generated fb (IMAGE s v),fb) I
                              (xs e) hh) =
                           ring_sub fb
                            (ring_pow fb
                              (curve_eval
                                (subfield_generated fb (IMAGE s v),fb) I
                                (xs 0) hh) p)
                            (curve_eval
                              (subfield_generated fb (IMAGE s v),fb) I
                              (xs 0) hh)}
         HAS_SIZE (p EXP t)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat pp chp" THEN
  ABBREV_TAC
   `vsp = curve_lspace (subfield_generated fb (IMAGE (s:A->C) v),fb) I
            (iterate frag_add (IMAGE (ys:num->C->bool) {j | j < t})
               frag_of)` THEN
  POP_ASSUM(LABEL_TAC "vdef") THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_RESIDUE_FACTS
               (CONJ c a)) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["ffb",0; "carb",3; "tm",7])) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "vdef" (fun d ->
    LABEL_TAC "vsub" (el 0 (CONJUNCTS(MATCH_MP
      CURVE_COVER_DATUM_LSPACE_FACTS (CONJ c (CONJ a d)))))))) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_RESIDUE_CONSTANTS th) in
    LABEL_TAC "kcs" (el 0 ths) THEN LABEL_TAC "evk" (el 7 ths)) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "vdef" (fun d ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_NODE_VALUE_FACTS
               (CONJ c (CONJ a d))) in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i ths))
     ["kwv",0; "wsub",1; "evsub",4; "evc",5]))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> USE_THEN "vdef" (fun d ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_DATUM_POLAR_FACTS
               (CONJ c (CONJ a d))) in
    LABEL_TAC "plsub" (el 2 ths) THEN LABEL_TAC "plk" (el 3 ths)))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
   USE_THEN "vdef" (fun d ->
    LABEL_TAC "ev" (REWRITE_RULE[d]
      (MATCH_MP CURVE_COVER_GENUS_ZERO_NODE_VALUES (CONJ c (CONJ g a)))) THEN
    LABEL_TAC "polb" (CONJUNCT2(REWRITE_RULE[d]
      (MATCH_MP CURVE_COVER_POLAR_PARTS
        (CONJ c (CONJ g a))))))))) THEN
  SUBGOAL_THEN
   `!x:C. x IN ring_carrier fb /\ ring_pow fb x p = x
          ==> x IN IMAGE (s:A->C) v`
   (LABEL_TAC "fpk") THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(x:C) IN {x | x IN ring_carrier fb /\ ring_pow fb x p = x}`
     MP_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "chp" (fun th -> MP_TAC(REWRITE_RULE[th]
      (ISPEC `fb:C ring` FROBENIUS_FIXED))) THEN
    ANTS_TAC THENL
     [USE_THEN "pp" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN USE_THEN "ffb" ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:int` SUBST1_TAC) THEN
    USE_THEN "carb" (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
    SUBST1_TAC(SYM(ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`]
      RING_OF_INT_SUBFIELD_GENERATED)) THEN
    MATCH_ACCEPT_TAC RING_OF_INT;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`fb:C ring`; `IMAGE (s:A->C) v`; `vsp:C->bool`;
    `\e x. curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
             ((xs:num->C->bool) e) x`;
    `\j x. curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
             ((ys:num->C->bool) j) (ring_mul fb ((r1:B->C) (ts j)) x)`;
    `p:num`; `m:num`; `t:num`] FROBENIUS_DIFFERENCE_COUNT)) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [USE_THEN "evk" (fun th -> REWRITE_TAC[th]);
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "kcs" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    USE_THEN "evk" (fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* The interface and type_invention_error as they were.                      *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_k0_genus0_saved_interface;;
type_invention_error := mg_cover_k0_genus0_saved_tie;;
