(* ========================================================================= *)
(* A part of the flat tangent bound: the classes of the ordinary unit        *)
(* cocycles span a finite submodule Lt of H^1_cont(G, ad) with dim Lt <=     *)
(* h^0(G, ad) + 1 (PADIC_ORDINARY_UNIT_CLASSES_BOUND).                       *)
(*                                                                           *)
(* The setting is that of flatcases.ml and flatordinary.ml: c is             *)
(* algebraically closed and algebraic over Q_p through h, G =                *)
(* galois_group(Q_p,c) h with its Krull topology, g is an absolute value of  *)
(* c whose closed unit ball is the integral closure of Z_p, inertia elements *)
(* are the t with g(t y - y) < 1 whenever g y <= 1, and p is odd. V = k^2    *)
(* for a finite field k of characteristic p, with a discrete action whose    *)
(* line k u is G-stable (hstab), with inertia acting on V/k u trivially      *)
(* (hdisp) and on k u by the cyclotomic exponent (hcyc), and ad = Hom_k(V,V) *)
(* with the conjugation action. J (inline) is the set of inertia elements    *)
(* fixing the p-th roots of unity and every unit b whose p-th power is fixed *)
(* by all inertia; G acts trivially through J (hunit). The ordinary unit     *)
(* cocycles OU are the continuous crossed homomorphisms z into ad with z t u *)
(* IN k u, with z t mapping V into k u and killing u for inertia t, and with *)
(* z t = 0 on J. The bound for the cohomology of a twisted cyclotomic line   *)
(* (PADIC_TWISTED_CYCLOTOMIC_LINE_COHOMOLOGY_1 of localfield_twistkummer.ml) *)
(* is used for the lines below.                                              *)
(*                                                                           *)
(* - Borel coboundaries (B2-4a): for X with X u IN k u, dX satisfies the     *)
(* three conditions (FREE_MODULE_2_BOREL_COBOUNDARY_ORDINARY).               *)
(* - Frobenius (B2-2): the levelwise inertia lies in the g-inertia           *)
(* (PADIC_GALOIS_LEVEL_INERTIA_IMP_INERTIA), so by the procyclic G/I every   *)
(* open subgroup containing the g-inertia and a lift f of the generator is G *)
(* (PADIC_GALOIS_INERTIA_FROBENIUS_OPEN_SUBGROUP).                           *)
(* - The Kummer class of p (B2-3a, B2-3b): by compactness of G over          *)
(* PADIC_ALGEBRAIC_CLOSURE_KUMMER_INERTIA, an element of J moves a p-th root *)
(* of any x whose valuation is prime to p (PADIC_UNIT_ROOT_INERTIA_KUMMER),  *)
(* so the Kummer cocycle of p on a line with the cyclotomic action does not  *)
(* vanish on J (PADIC_CYCLOTOMIC_LINE_KUMMER_COCYCLE, with                   *)
(* PADIC_DEDEKIND_VALUATION_P).                                              *)
(* - Lines (B2-3c, B2-3d): on a 1-dimensional finite discrete line on which  *)
(* inertia acts by the cyclotomic character, the cocycles vanishing on J     *)
(* have dimension at most 2: by PADIC_TWISTED_CYCLOTOMIC_LINE_COHOMOLOGY_1   *)
(* if the action is not cyclotomic, and otherwise by kummerlocal.ml's        *)
(* |H^1| = |k|^2 and the Kummer class (PADIC_UNIT_ROOT_LINE_COCYCLES). The   *)
(* endomorphisms n_u that kill u and map into k u form such a line           *)
(* (PADIC_ORDINARY_NILPOTENT_LINE).                                          *)
(* - The count (B2-4b): z |-> (psi_w(z f u), psi_u(z f w)), for an adapted   *)
(* basis (u, w) and a Frobenius f, is additive with kernel in the n_u-valued *)
(* cocycles vanishing on J, so OU is finite of dimension at most 4           *)
(* (PADIC_ORDINARY_UNIT_COCYCLES_BOUND).                                     *)
(* - The bound: Lt' = span(dX1 INSERT OU), for X1 = psi(.) w with X1 u = w,  *)
(* contains every coboundary (ad = Borel + k X1, B2-4a) and has dimension at *)
(* most 5, so contlocal.ml's class count gives dim of its classes <= h^0 +   *)
(* 1; the classes of OU form a submodule of those.                           *)
(* ========================================================================= *)

needs "FLT/flatordinary.ml";;
needs "FLT/ordinarybound.ml";;
needs "FLT/tamecohomology.ml";;
needs "FLT/localfield_euler.ml";;
needs "FLT/localfield_twistkummer.ml";;

(* ------------------------------------------------------------------------- *)
(* Borel coboundaries in k^2 (B2-4a). For an endomorphism X of V = k^2 with  *)
(* X u IN k u, the coboundary t |-> t.X - X kills u everywhere, maps V into  *)
(* k u at the inertia elements (hdisp) and vanishes on J (hunit)             *)
(* (FREE_MODULE_2_BOREL_COBOUNDARY_ORDINARY).                                *)
(* FREE_MODULE_DIV_SHIFT_SMUL is the free module identity it uses.           *)
(* ------------------------------------------------------------------------- *)

let FREE_MODULE_DIV_SHIFT_SMUL = prove
 (`!(r:A ring) (s:I->bool) w x a b c.
        w IN group_carrier(FST(free_module r s)) /\
        x IN group_carrier(FST(free_module r s)) /\
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> group_div (FST(free_module r s))
              (group_mul (FST(free_module r s)) w (SND(free_module r s) a x))
              (group_mul (FST(free_module r s)) w
                (SND(free_module r s) b (SND(free_module r s) c x))) =
            SND(free_module r s) (ring_sub r a (ring_mul r b c)) x`,
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
  REWRITE_TAC[FREE_MODULE_OPERATIONS; FREE_MODULE_INV_DIV;
              RESTRICTION_EXTENSION] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_sub (r:A ring) (ring_add r w (ring_mul r a x))
      (ring_add r w (ring_mul r b (ring_mul r c x))) =
    ring_mul r (ring_sub r a (ring_mul r b c)) x`) THEN
  ASM_SIMP_TAC[]);;

let FREE_MODULE_2_BOREL_COBOUNDARY_ORDINARY = prove
 (`!(G:H group) (k:K ring) act u X II JJ.
        field k /\
        group_action G (group_carrier(FST(free_module k {j:num | j < 2}))) act
            /\
        (!t. t IN group_carrier G
             ==> module_homomorphism k (free_module k {j:num | j < 2},
                                        free_module k {j | j < 2}) (act t)) /\
        module_homomorphism k (free_module k {j:num | j < 2},
                               free_module k {j | j < 2}) X /\
        u IN group_carrier(FST(free_module k {j:num | j < 2})) /\
        (?c. c IN ring_carrier k /\
             X u = SND(free_module k {j:num | j < 2}) c u) /\
        (!t. t IN group_carrier G
             ==> ?a. a IN ring_carrier k /\
                     act t u = SND(free_module k {j:num | j < 2}) a u) /\
        II SUBSET group_carrier G /\
        (!t v. t IN II /\
               v IN group_carrier(FST(free_module k {j:num | j < 2}))
               ==> ?a. a IN ring_carrier k /\
                       act t v =
                       group_mul (FST(free_module k {j:num | j < 2})) v
                         (SND(free_module k {j:num | j < 2}) a u)) /\
        JJ SUBSET group_carrier G /\
        (!t v. t IN JJ /\
               v IN group_carrier(FST(free_module k {j:num | j < 2}))
               ==> act t v = v)
        ==> (!t. t IN group_carrier G
                 ==> group_div (FST(free_module k {j:num | j < 2}))
                       (act t (X (act (group_inv G t) u))) (X u) =
                     group_id(FST(free_module k {j:num | j < 2}))) /\
            (!t v. t IN II /\
                   v IN group_carrier(FST(free_module k {j:num | j < 2}))
                   ==> ?a. a IN ring_carrier k /\
                           group_div (FST(free_module k {j:num | j < 2}))
                             (act t (X (act (group_inv G t) v))) (X v) =
                           SND(free_module k {j:num | j < 2}) a u) /\
            (!t v. t IN JJ /\
                   v IN group_carrier(FST(free_module k {j:num | j < 2}))
                   ==> group_div (FST(free_module k {j:num | j < 2}))
                         (act t (X (act (group_inv G t) v))) (X v) =
                       group_id(FST(free_module k {j:num | j < 2})))`,
  let mh f th = MP (REWRITE_RULE[PAIR] (ISPECL
     [`k:K ring`; `FST(free_module (k:K ring) {j:num | j < 2})`;
      `SND(free_module (k:K ring) {j:num | j < 2})`; f]
     MODULE_HOMOMORPHISM_ENDO_CLAUSES)) th in
  let mvth th = MP (REWRITE_RULE[PAIR] (ISPECL
     [`k:K ring`; `FST(free_module (k:K ring) {j:num | j < 2})`;
      `SND(free_module (k:K ring) {j:num | j < 2})`] th))
     (ISPECL [`k:K ring`; `{j:num | j < 2}`] MODULE_FREE_MODULE) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> if aconv (concl th) `module_homomorphism k
      (free_module k {j:num | j < 2},free_module k {j | j < 2})
      (X:(num->K)->num->K)` then STRIP_ASSUME_TAC(mh `X:(num->K)->num->K` th)
      else failwith "") THEN
  SUBGOAL_THEN
   `!t x. t IN group_carrier G /\
          x IN group_carrier(FST(free_module k {j:num | j < 2}))
          ==> (act:H->(num->K)->num->K) t x IN
              group_carrier(FST(free_module k {j:num | j < 2}))`
  (LABEL_TAC "actin") THENL
   [UNDISCH_TAC `group_action (G:H group)
      (group_carrier(FST(free_module (k:K ring) {j:num | j < 2})))
      (act:H->(num->K)->num->K)` THEN
    SIMP_TAC[group_action];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t a x. t IN group_carrier G /\ a IN ring_carrier k /\
          x IN group_carrier(FST(free_module k {j:num | j < 2}))
            ==> (act:H->(num->K)->num->K) t
                  (SND(free_module k {j:num | j < 2}) a x) =
                SND(free_module k {j:num | j < 2}) a (act t x)`
  (LABEL_TAC "actl") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:H` o check (fun th ->
      is_forall(concl th) && can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "module_homomorphism")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC(mh `(act:H->(num->K)->num->K)
        t` th)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t IN group_carrier G /\
          x IN group_carrier(FST(free_module k {j:num | j < 2}))
          ==> (act:H->(num->K)->num->K) t (act (group_inv G t) x) = x`
  (LABEL_TAC "rinv") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_ACTION_RINV THEN
    EXISTS_TAC `group_carrier(FST(free_module (k:K ring) {j:num | j < 2}))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:H` THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_inv G (t:H) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `group_inv G (t:H)` o check (fun th ->
      is_forall(concl th) && free_in `u:num->K` (concl th) &&
      not(free_in `II:H->bool` (concl th)) &&
      not(free_in `JJ:H->bool` (concl th)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:K` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(act:H->(num->K)->num->K) t (X (act (group_inv G t) u)) = X u`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `(X:(num->K)->num->K) (act (group_inv G t) u) =
        SND(free_module k {j:num | j < 2}) c
          ((act:H->(num->K)->num->K) (group_inv G t) u)`
      SUBST1_TAC THENL
       [FIRST_ASSUM(fun th -> if aconv (concl th) `(act:H->(num->K)->num->K)
            (group_inv G t) u = SND(free_module k {j:num | j < 2}) e u`
          then REWRITE_TAC[th] else failwith "") THEN
        ASM_SIMP_TAC[] THEN MATCH_MP_TAC(mvth MODULE_SMUL_SMUL_SYM) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "actin" (MP_TAC o SPECL [`group_inv G (t:H)`; `u:num->K`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      USE_THEN "actl" (fun th -> REWRITE_TAC[MP (SPECL [`t:H`; `c:K`;
        `(act:H->(num->K)->num->K) (group_inv G t) u`] th)
        (CONJ (ASSUME `(t:H) IN group_carrier G`) (CONJ
          (ASSUME `(c:K) IN ring_carrier k`)
          (ASSUME `(act:H->(num->K)->num->K) (group_inv G t) u IN
                   group_carrier(FST(free_module k {j:num | j < 2}))`)))]) THEN
      USE_THEN "rinv" (fun th -> REWRITE_TAC[MP (SPECL [`t:H`; `u:num->K`] th)
        (CONJ (ASSUME `(t:H) IN group_carrier G`)
          (ASSUME `(u:num->K) IN group_carrier
                     (FST(free_module (k:K ring) {j:num | j < 2}))`))]) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_DIV_REFL THEN ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`t:H`; `v:num->K`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:H) IN group_carrier G /\ group_inv G t IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET; GROUP_INV]; ALL_TAC] THEN
  ABBREV_TAC `w = (act:H->(num->K)->num->K) (group_inv G t) v` THEN
  SUBGOAL_THEN `(w:num->K) IN group_carrier(FST(free_module k {j:num | j < 2}))`
  ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN USE_THEN "actin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(act:H->(num->K)->num->K) t w = v` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN USE_THEN "rinv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`t:H`; `(X:(num->K)->num->K) w`] o check (fun th
      ->
    is_forall(concl th) && free_in `II:H->bool` (concl th))) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(X_CHOOSE_THEN
      `a:K` STRIP_ASSUME_TAC)] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`t:H`; `w:num->K`] o check (fun th ->
    is_forall(concl th) && free_in `II:H->bool` (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN
      `b:K` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `ring_sub k a (ring_mul k b c):K` THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN
  SUBGOAL_THEN `SND(free_module (k:K ring) {j:num | j < 2}) b (u:num->K) IN
                group_carrier(FST(free_module k {j:num | j < 2}))` ASSUME_TAC
                    THENL
   [MATCH_MP_TAC(mvth MODULE_SMUL) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(v:num->K) = group_mul (FST(free_module (k:K ring) {j:num | j < 2})) w
          (SND(free_module k {j:num | j < 2}) b u)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `(act:H->(num->K)->num->K) t w` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC FREE_MODULE_DIV_SHIFT_SMUL THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`t:H`; `v:num->K`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:H) IN group_carrier G /\ group_inv G t IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `(act:H->(num->K)->num->K) (group_inv G t) v = v` SUBST1_TAC
      THENL
   [TRANS_TAC EQ_TRANS
     `(act:H->(num->K)->num->K) t (act (group_inv G t) v)` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && free_in `JJ:H->bool` (concl th))) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "actin" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "rinv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(act:H->(num->K)->num->K) t ((X:(num->K)->num->K) v) = X v`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && free_in `JJ:H->bool` (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_DIV_REFL THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Inertia and Frobenius in the absolute Galois group of Q_p (B2-2). At a    *)
(* finite Galois level e containing y, the ball {x IN e | g x < 1} is a      *)
(* maximal ideal of the level integers, so the levelwise inertia lies in the *)
(* g-inertia (PADIC_GALOIS_LEVEL_INERTIA_IMP_INERTIA). With the procyclic    *)
(* G/Ig (PADIC_GALOIS_INERTIA_QUOTIENT_PROCYCLIC), an open subgroup of G     *)
(* containing the g-inertia and a lift f of the generator is G               *)
(* (PADIC_GALOIS_INERTIA_FROBENIUS_OPEN_SUBGROUP).                           *)
(* ------------------------------------------------------------------------- *)

let PADIC_GALOIS_INERTIA_FROBENIUS_OPEN_SUBGROUP = prove
 (`!p (c:C ring) h g.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x))
        ==> ?f. f IN group_carrier(galois_group(padic_number_field p,c) h) /\
                !H. H subgroup_of galois_group(padic_number_field p,c) h /\
                    open_in (krull_topology(padic_number_field p,c) h) H /\
                    (!t. t IN group_carrier
                              (galois_group(padic_number_field p,c) h) /\
                         (!y. y IN ring_carrier c /\ g y <= &1
                              ==> g(ring_sub c (t y) y) < &1)
                         ==> t IN H) /\
                    f IN H
                    ==> H = group_carrier
                             (galois_group(padic_number_field p,c) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ field(padic_number_field p) /\
    galois_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    finite_extension(padic_number_field p,padic_number_field p) I`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[galois_extension] THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                   SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
      MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
      REWRITE_TAC[RING_ISOMORPHISM_I] THEN
      ASM_SMT_TAC[algebraic_extension; field_extension]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topological_group (galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C))
      (krull_topology(padic_number_field p,c) h)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `c:C ring`]
      PROFINITE_GALOIS_GROUP) THEN
    ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION; profinite_group];
    ALL_TAC] THEN
  ABBREV_TAC
   `oe = \e. subring_generated (subfield_generated c e)
               {x | integral_element
                     (padic_integer_ring p,subfield_generated (c:C ring) e)
                     (((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                       I) o padic_integer_inclusion p) x}` THEN
  SUBGOAL_THEN
   `!e. (oe:(C->bool)->C ring) e =
        subring_generated (subfield_generated c e)
         {x | integral_element
               (padic_integer_ring p,subfield_generated (c:C ring) e)
               (((h:((num->int->bool)#(num->int->bool)->bool)->C) o I) o
                padic_integer_inclusion p) x}`
  ASSUME_TAC THENL [EXPAND_TAC "oe" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `Ig = {f | f IN group_carrier(galois_group(padic_number_field p,c) h) /\
              !e Q. e IN finite_galois_subfields(padic_number_field p,c) h /\
                    maximal_ideal ((oe:(C->bool)->C ring) e) Q
                    ==> (\x. if x IN e then f x else x) IN
                        group_carrier
                         (inertia_group(padic_number_field p,
                                        subfield_generated c e) h (oe e)
                           Q)}` THEN
  MP_TAC(ISPECL
   [`p:num`; `padic_number_field p`; `c:C ring`;
    `I:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `oe:(C->bool)->C ring`; `Ig:(C->C)->bool`]
   PADIC_GALOIS_INERTIA_QUOTIENT_PROCYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(C->C)->bool`
    (X_CHOOSE_THEN `p0:num->((C->C)->bool)->int` ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`p:num`; `padic_number_field p`; `c:C ring`;
    `I:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `oe:(C->bool)->C ring`;
    `{f | f IN group_carrier(galois_group(padic_number_field p,c) h) /\
          !e Q. e IN finite_galois_subfields(padic_number_field p,c) h /\
                maximal_ideal ((oe:(C->bool)->C ring) e) Q
                ==> (\x. if x IN e then f x else x) IN
                    group_carrier
                     (inertia_group(padic_number_field p,
                                    subfield_generated c e) h (oe e)
                       (ideal_pow (oe e) Q 2))}`;
    `Ig:(C->C)->bool`] PADIC_GALOIS_INERTIA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* the generator is the coset of some f *)
  SUBGOAL_THEN
   `?f. f IN group_carrier(galois_group(padic_number_field p,c)
               (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
        s = right_coset (galois_group(padic_number_field p,c) h) Ig f`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [procyclic_presentation] o check
      (fun th -> can (find_term (fun t -> is_const t &&
         fst(dest_const t) = "procyclic_presentation")) (concl th))) THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `f:C->C` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `H:(C->C)->bool` THEN STRIP_TAC THEN
  (* Ig lies in H *)
  SUBGOAL_THEN `(Ig:(C->C)->bool) SUBSET H` ASSUME_TAC THENL
   [EXPAND_TAC "Ig" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    MATCH_MP_TAC PADIC_GALOIS_LEVEL_INERTIA_IMP_INERTIA THEN
    MAP_EVERY EXISTS_TAC
     [`p:num`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
      `oe:(C->bool)->C ring`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the image of H in G/Ig *)
  SUBGOAL_THEN
   `!z. z IN group_carrier(galois_group(padic_number_field p,c)
               (h:((num->int->bool)#(num->int->bool)->bool)->C))
        ==> (right_coset (galois_group(padic_number_field p,c) h) Ig z IN
             IMAGE (right_coset (galois_group(padic_number_field p,c) h) Ig)
                   H <=>
             z IN H)`
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `z:C->C` THEN DISCH_TAC THEN EQ_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:C->C` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `(w:C->C) IN group_carrier(galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C))`
      ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
        `Ig:(C->C)->bool`; `z:C->C`; `w:C->C`] RIGHT_COSET_EQ) THEN
      ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `z = group_mul (galois_group(padic_number_field p,c)
              (h:((num->int->bool)#(num->int->bool)->bool)->C))
              (group_div (galois_group(padic_number_field p,c) h) z w) w`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[group_div; GROUP_INV; GROUP_MUL_ASSOC;
                     GROUP_MUL_LINV; GROUP_MUL_RID] THEN
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                     GROUP_MUL_RID];
        MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM SET_TAC[]];
      DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `z:C->C` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* it is open and contains the identity *)
  FIRST_ASSUM(MP_TAC o SPEC
   `IMAGE (right_coset (galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)) Ig) H` o
   CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
   GEN_REWRITE_RULE I [procyclic_presentation] o check
   (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "procyclic_presentation")) (concl th))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[OPEN_IN_QUOTIENT_TOPOLOGY] THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT1(GEN_REWRITE_RULE I
        [topological_group] th)]) o check
        (fun th -> is_binary "topological_group" (concl th))) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IMAGE_SUBSET THEN ASM_SMT_TAC[subgroup_of];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `{x | x IN group_carrier(galois_group(padic_number_field p,c)
                (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
             right_coset (galois_group(padic_number_field p,c) h) Ig x IN
             IMAGE (right_coset (galois_group(padic_number_field p,c) h)
                     Ig) H} = H`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:C->C` THEN
      ASM_CASES_TAC
       `(x:C->C) IN group_carrier(galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C))` THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[subgroup_of; SUBSET];
      ASM_SIMP_TAC[QUOTIENT_GROUP; IN_IMAGE] THEN
      EXISTS_TAC `group_id(galois_group(padic_number_field p,c)
                   (h:((num->int->bool)#(num->int->bool)->bool)->C))` THEN
      ASM_SIMP_TAC[IN_SUBGROUP_ID; RIGHT_COSET_ID;
                   NORMAL_SUBGROUP_IMP_SUBGROUP; SUBGROUP_OF_IMP_SUBSET]];
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)] THEN
  (* every z is in H *)
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  CONJ_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `z:C->C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`quotient_group (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) Ig`;
    `quotient_topology
      (krull_topology(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C),
       right_coset (galois_group(padic_number_field p,c) h) Ig)`;
    `s:(C->C)->bool`; `p0:num->((C->C)->bool)->int`; `n:num`]
   PROCYCLIC_PRESENTATION_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `right_coset (galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)) Ig z` o
   CONJUNCT2) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
    `Ig:(C->C)->bool`] GROUP_HOMOMORPHISM_RIGHT_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul (quotient_group (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) Ig)
      (group_inv (quotient_group (galois_group(padic_number_field p,c) h)
                   Ig)
        (right_coset (galois_group(padic_number_field p,c) h) Ig z))
      (group_pow (quotient_group (galois_group(padic_number_field p,c) h)
                   Ig) s k) =
    right_coset (galois_group(padic_number_field p,c) h) Ig
     (group_mul (galois_group(padic_number_field p,c) h)
       (group_inv (galois_group(padic_number_field p,c) h) z)
       (group_pow (galois_group(padic_number_field p,c) h) f k))`
  ASSUME_TAC THENL
   [FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                   MATCH_MP GROUP_HOMOMORPHISM_INV th;
                   MATCH_MP GROUP_HOMOMORPHISM_POW th; GROUP_INV; GROUP_POW]) o
      check (is_binary "group_homomorphism" o concl));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
      (group_inv (galois_group(padic_number_field p,c) h) z)
      (group_pow (galois_group(padic_number_field p,c) h) f k) IN H`
  ASSUME_TAC THENL
   [USE_THEN "key" (fun th ->
      W(MP_TAC o PART_MATCH (rand o rand) th o snd)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW];
                    DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t -> t = `s:(C->C)->bool`)) (lhs(concl th)))) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_INV; MATCH_MP_TAC GROUP_POW] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv (galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)) z IN H`
  MP_TAC THENL
   [SUBGOAL_THEN
     `group_inv (galois_group(padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C)) z =
      group_mul (galois_group(padic_number_field p,c) h)
       (group_mul (galois_group(padic_number_field p,c) h)
         (group_inv (galois_group(padic_number_field p,c) h) z)
         (group_pow (galois_group(padic_number_field p,c) h) f k))
       (group_inv (galois_group(padic_number_field p,c) h)
         (group_pow (galois_group(padic_number_field p,c) h) f k))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_POW;
                   GROUP_MUL_RINV; GROUP_MUL_RID];
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN
      ASM_SIMP_TAC[IN_SUBGROUP_INV; IN_SUBGROUP_POW]];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`galois_group(padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
      `H:(C->C)->bool`;
      `group_inv (galois_group(padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C)) z`]
     IN_SUBGROUP_INV) THEN
    ASM_SIMP_TAC[GROUP_INV_INV]]);;

(* ------------------------------------------------------------------------- *)
(* The unit-root inertia and the Kummer class of p (B2-3a, B2-3b). For x in  *)
(* Q_p whose valuation is prime to p and y0 a p-th root of x, some t IN J    *)
(* moves y0: PADIC_ALGEBRAIC_CLOSURE_KUMMER_INERTIA gives such inertia       *)
(* elements for each finite set of units, and the closed sets of them have   *)
(* the finite intersection property in the compact G                         *)
(* (PADIC_UNIT_ROOT_INERTIA_KUMMER).                                         *)
(* For x = p (PADIC_DEDEKIND_VALUATION_P), on a line M where G acts by the   *)
(* mod-p cyclotomic character, the Kummer cocycle t |-> m(t) m0, for t(y0)   *)
(* = zeta^m(t) y0, is a continuous crossed homomorphism that does not        *)
(* vanish on J (PADIC_CYCLOTOMIC_LINE_KUMMER_COCYCLE).                       *)
(* ------------------------------------------------------------------------- *)

let PADIC_UNIT_ROOT_INERTIA_KUMMER = prove
 (`!p (c:C ring) h g x y.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!z. z IN ring_carrier c
             ==> (g z <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) z)) /\
        x IN ring_carrier(padic_number_field p) /\
        ~(x = ring_0(padic_number_field p)) /\
        ~(&p divides
          dedekind_valuation (padic_integer_ring p,padic_number_field p)
           (padic_integer_inclusion p)
           (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})
           x) /\
        y IN ring_carrier c /\ ring_pow c y p = h x
        ==> ?t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
                (!z. z IN ring_carrier c /\ g z <= &1
                     ==> g(ring_sub c (t z) z) < &1) /\
                (!z. z IN ring_carrier c /\ ring_pow c z p = ring_1 c
                     ==> t z = z) /\
                (!b. b IN ring_carrier c /\ g b = &1 /\
                     (!s. s IN group_carrier
                                (galois_group(padic_number_field p,c) h) /\
                          (!z. z IN ring_carrier c /\ g z <= &1
                               ==> g(ring_sub c (s z) z) < &1)
                          ==> s(ring_pow c b p) = ring_pow c b p)
                     ==> t b = b) /\
                ~(t y = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `profinite_group (galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C))
      (krull_topology(padic_number_field p,c) h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROFINITE_GALOIS_GROUP THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION];
    ALL_TAC] THEN
  ABBREV_TAC
   `B = {b | b IN ring_carrier c /\ (g:C->real) b = &1 /\
             (!s. s IN group_carrier(galois_group(padic_number_field p,c)
                     (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
                  (!z. z IN ring_carrier c /\ g z <= &1
                       ==> g(ring_sub c (s z) z) < &1)
                  ==> s(ring_pow c b p) = ring_pow c b p)}` THEN
  ABBREV_TAC
   `cs = \fs. {t | t IN group_carrier(galois_group(padic_number_field p,c)
                    (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
                 (!z. z IN ring_carrier c /\ (g:C->real) z <= &1
                      ==> g(ring_sub c (t z) z) < &1) /\
                 (!z. z IN ring_carrier c /\ ring_pow c z p = ring_1 c
                      ==> t z = z) /\
                 (!b. b IN fs ==> t b = b) /\ ~(t y = y)}` THEN
  (* each cs fs with fs finite inside B is nonempty *)
  SUBGOAL_THEN
   `!fs. FINITE fs /\ fs SUBSET B ==> ~((cs:(C->bool)->(C->C)->bool) fs = {})`
  (LABEL_TAC "ne") THENL
   [X_GEN_TAC `fs:C->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`p:num`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
      `LENGTH(list_of_set(fs:C->bool))`;
      `\i. ring_pow c (EL i (list_of_set(fs:C->bool))) p`;
      `\i. EL i (list_of_set(fs:C->bool))`;
      `x:(num->int->bool)#(num->int->bool)->bool`; `y:C`]
     PADIC_ALGEBRAIC_CLOSURE_KUMMER_INERTIA) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `EL i (list_of_set(fs:C->bool)) IN B` MP_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check
          (fun th -> is_binary "SUBSET" (concl th))) THEN
        ASM_SIMP_TAC[GSYM MEM_LIST_OF_SET] THEN
        REWRITE_TAC[MEM_EXISTS_EL] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      EXPAND_TAC "B" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_POW] THEN
      MP_TAC(ISPECL [`c:C ring`; `g:C->real`;
                     `EL i (list_of_set(fs:C->bool))`; `p:num`]
        ABSOLUTE_VALUE_POW) THEN
      ASM_SIMP_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; REAL_POW_ONE;
                   FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:C->C`
      (STRIP_ASSUME_TAC o CONV_RULE(DEPTH_CONV BETA_CONV))) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `t:C->C` THEN
    EXPAND_TAC "cs" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `MEM (b:C) (list_of_set fs)` MP_TAC THENL
     [ASM_SIMP_TAC[MEM_LIST_OF_SET]; ALL_TAC] THEN
    REWRITE_TAC[MEM_EXISTS_EL] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the cs fs are closed *)
  SUBGOAL_THEN
   `!fs. closed_in (krull_topology(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C))
        ((cs:(C->bool)->(C->C)->bool) fs)`
  (LABEL_TAC "cl") THENL
   [X_GEN_TAC `fs:C->bool` THEN
    SUBGOAL_THEN
     `(cs:(C->bool)->(C->C)->bool) fs =
      {t | t IN group_carrier(galois_group(padic_number_field p,c)
             (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
           !z. z IN {z | z IN ring_carrier c /\ (g:C->real) z <= &1}
               ==> (\z w. g(ring_sub c w z) < &1) z (t z)} INTER
      {t | t IN group_carrier(galois_group(padic_number_field p,c) h) /\
           !z. z IN {z | z IN ring_carrier c /\ ring_pow c z p = ring_1 c}
                    UNION fs
               ==> (\z w. w = z) z (t z)} INTER
      {t | t IN group_carrier(galois_group(padic_number_field p,c) h) /\
           !z. z IN {y} ==> (\z w. ~(w = z)) z (t z)}`
    SUBST1_TAC THENL
     [EXPAND_TAC "cs" THEN REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM;
        IN_UNION; IN_SING] THEN
      SMT_TAC[];
      REWRITE_TAC[krull_topology] THEN
      REPEAT(MATCH_MP_TAC CLOSED_IN_INTER THEN CONJ_TAC) THEN
      REWRITE_TAC[CLOSED_IN_POINTWISE_TOPOLOGY_PREDICATE]];
    ALL_TAC] THEN
  (* compactness *)
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [profinite_group]) THEN
  REWRITE_TAC[COMPACT_SPACE_FIP] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{(cs:(C->bool)->(C->C)->bool) fs | FINITE fs /\ fs SUBSET B}`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_GSPEC] THEN USE_THEN "cl" (fun th ->
        REWRITE_TAC[th]);
      ALL_TAC] THEN
    X_GEN_TAC `f:((C->C)->bool)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`cs:(C->bool)->(C->C)->bool`;
                   `{fs:C->bool | FINITE fs /\ fs SUBSET B}`;
                   `f:((C->C)->bool)->bool`] FINITE_SUBSET_IMAGE) THEN
    SUBGOAL_THEN
     `{(cs:(C->bool)->(C->C)->bool) fs | FINITE fs /\ fs SUBSET B} =
      IMAGE cs {fs | FINITE fs /\ fs SUBSET B}`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `ssf:(C->bool)->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `FINITE(UNIONS ssf:C->bool) /\ UNIONS ssf SUBSET B`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    USE_THEN "ne" (MP_TAC o SPEC `UNIONS ssf:C->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE
     `!s t:(C->C)->bool. s SUBSET t ==> ~(s = {}) ==> ~(t = {})`) THEN
    ASM_REWRITE_TAC[SUBSET_INTERS; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `fs:C->bool` THEN DISCH_TAC THEN
    EXPAND_TAC "cs" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    REWRITE_TAC[IN_UNIONS] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTERS; FORALL_IN_GSPEC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:C->C` (LABEL_TAC "t")) THEN
  EXISTS_TAC `t:C->C` THEN
  USE_THEN "t" (MP_TAC o SPEC `{}:C->bool`) THEN
  REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET] THEN
  EXPAND_TAC "cs" THEN REWRITE_TAC[IN_ELIM_THM; NOT_IN_EMPTY] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `b:C` THEN STRIP_TAC THEN
  USE_THEN "t" (MP_TAC o SPEC `{b:C}`) THEN
  REWRITE_TAC[FINITE_SING; SING_SUBSET] THEN ANTS_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    EXPAND_TAC "cs" THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
    MESON_TAC[]]);;

let PADIC_CYCLOTOMIC_LINE_KUMMER_COCYCLE = prove
 (`!p (c:C ring) h g (k:K ring) (M:X group#(K->X->X)) act m0.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!z. z IN ring_carrier c
             ==> (g z <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) z)) /\
        field k /\ ring_char k = p /\
        discrete_group_module k (galois_group(padic_number_field p,c) h)
          (krull_topology(padic_number_field p,c) h) M act /\
        (!t x. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               x IN group_carrier(FST M)
               ==> act t x =
                   SND M (ring_of_int k (cyclotomic_character c p t)) x) /\
        m0 IN group_carrier(FST M) /\ ~(m0 = group_id(FST M))
        ==> ?z. z IN continuous_crossed_homomorphisms
                       (galois_group(padic_number_field p,c) h)
                       (krull_topology(padic_number_field p,c) h) M act /\
                ?t. t IN group_carrier
                           (galois_group(padic_number_field p,c) h) /\
                    (!y. y IN ring_carrier c /\ g y <= &1
                         ==> g(ring_sub c (t y) y) < &1) /\
                    (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                         ==> t y = y) /\
                    (!b. b IN ring_carrier c /\ g b = &1 /\
                         (!s. s IN group_carrier
                                    (galois_group(padic_number_field p,c) h) /\
                              (!y. y IN ring_carrier c /\ g y <= &1
                                   ==> g(ring_sub c (s y) y) < &1)
                              ==> s(ring_pow c b p) = ring_pow c b p)
                         ==> t b = b) /\
                    ~(z t = group_id(FST M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ ~(p = 0) /\
    ring_monomorphism(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    ring_homomorphism(padic_number_field p,c) h /\
    ring_char c = 0 /\ module (k:K ring) (M:X group#(K->X->X))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; PRIME_IMP_NZ] THEN
    SUBGOAL_THEN
     `ring_monomorphism(padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
      ASM_SMT_TAC[discrete_group_module; group_module]];
    ALL_TAC] THEN
  ABBREV_TAC
   `G = galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C)` THEN
  (* a primitive p-th root of unity *)
  MP_TAC(ISPECL [`c:C ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `rtu:C` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_pow c (rtu:C) p = ring_1 c /\ ~(rtu = ring_0 c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_order c (ring_0 c:C) = p` THEN
    REWRITE_TAC[RING_ORDER_0; TRIVIAL_RING_10] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  (* a p-th root y0 of p *)
  MP_TAC(ISPECL [`c:C ring`;
    `(h:((num->int->bool)#(num->int->bool)->bool)->C)
       (ring_of_num (padic_number_field p) p)`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_OF_NUM]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(y0 = ring_0(c:C ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_pow c (ring_0 c) p =
      (h:((num->int->bool)#(num->int->bool)->bool)->C)
        (ring_of_num (padic_number_field p) p)` THEN
    ASM_SIMP_TAC[RING_POW_ZERO] THEN
    MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    GEN_REWRITE_TAC RAND_CONV [EQ_SYM_EQ] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO];
    ALL_TAC] THEN
  (* every t moves y0 by a power of zeta *)
  SUBGOAL_THEN
   `!t. t IN group_carrier G
        ==> ?m. m < p /\ t (y0:C) = ring_mul c (ring_pow c rtu m) y0`
  (LABEL_TAC "ex") THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(c,c) (t:C->C) /\
      t((h:((num->int->bool)#(num->int->bool)->bool)->C)
          (ring_of_num (padic_number_field p) p)) =
      h(ring_of_num (padic_number_field p) p)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(t:C->C) IN group_carrier G` THEN EXPAND_TAC "G" THEN
      DISCH_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
        FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[IN_GALOIS_GROUP]) THEN
        SIMP_TAC[RING_OF_NUM]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `p:num`; `rtu:C`;
                   `ring_mul c ((t:C->C) y0) (ring_inv c y0)`]
      FIELD_ROOTS_OF_UNITY_PRIME_GENERATOR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(t:C->C) y0 IN ring_carrier c` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV; RING_MUL_POW] THEN
      CONJ_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `ring_order c (ring_1 c:C) = p` THEN
        REWRITE_TAC[RING_ORDER_1] THEN DISCH_TAC THEN
        UNDISCH_TAC `prime p` THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[PRIME_1];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_POW_INV] THEN
      SUBGOAL_THEN
       `ring_pow c ((t:C->C) y0) p =
        (h:((num->int->bool)#(num->int->bool)->bool)->C)
          (ring_of_num (padic_number_field p) p)`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
          RING_HOMOMORPHISM_POW) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`y0:C`; `p:num`]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC FIELD_MUL_RINV THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `ring_pow c (y0:C) p`)) THEN
      ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `(t:C->C) y0 IN ring_carrier c` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                 RING_MUL_RID];
    ALL_TAC] THEN
  (* uniqueness of the exponent *)
  SUBGOAL_THEN
   `!m n. ring_mul c (ring_pow c rtu m) (y0:C) =
          ring_mul c (ring_pow c rtu n) y0
          ==> (m == n) (mod p)`
  (LABEL_TAC "cong") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `rtu:C`; `m:num`; `n:num`] RING_POW_EQ) THEN
    ASM_SIMP_TAC[FIELD_REGULAR] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `y0:C`] THEN
    ASM_SIMP_TAC[RING_POW; FIELD_REGULAR];
    ALL_TAC] THEN
  ABBREV_TAC
   `mm = \t:C->C. @m. m < p /\
                      t (y0:C) = ring_mul c (ring_pow c rtu m) y0` THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier G
        ==> (mm:(C->C)->num) t < p /\
            t (y0:C) = ring_mul c (ring_pow c rtu (mm t)) y0`
  (LABEL_TAC "mm") THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN EXPAND_TAC "mm" THEN
    CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN CONV_TAC SELECT_CONV THEN
    USE_THEN "ex" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `RESTRICTION (group_carrier G)
     (\t. SND (M:X group#(K->X->X)) (ring_of_num (k:K ring)
            ((mm:(C->C)->num) t)) m0)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    (* the unit-root inertia element *)
    MP_TAC(ISPECL
     [`p:num`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
      `ring_of_num (padic_number_field p) p`; `y0:C`]
     PADIC_UNIT_ROOT_INERTIA_KUMMER) THEN
    ANTS_TAC THENL
     [MP_TAC(SPEC `p:num` PADIC_DEDEKIND_VALUATION_P) THEN
      ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN ASM_SMT_TAC[PRIME_1];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:C->C` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "mm" (MP_TAC o SPEC `t:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `~((mm:(C->C)->num) t = 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((t:C->C) y0 = y0)` THEN
      ASM_REWRITE_TAC[ring_pow] THEN ASM_SIMP_TAC[RING_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num (k:K ring) ((mm:(C->C)->num) t) = ring_0 k)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `FST(M:X group#(K->X->X))`;
                   `SND(M:X group#(K->X->X))`;
                   `ring_of_num (k:K ring) ((mm:(C->C)->num) t)`; `m0:X`]
      FIELD_MODULE_SMUL_EQ_ID) THEN
    ASM_REWRITE_TAC[PAIR; RING_OF_NUM]] THEN
  (* continuity and the cocycle identity *)
  SUBGOAL_THEN
   `topological_group G (krull_topology(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C))`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_CONTINUOUS_CROSSED_HOMOMORPHISMS] THEN CONJ_TAC THENL
   [REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
                RESTRICTION_IN_EXTENSIONAL] THEN
    SIMP_TAC[RESTRICTION; GROUP_MUL] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MP_TAC(ISPECL [`k:K ring`;
        `FST(M:X group#(K->X->X))`; `SND(M:X group#(K->X->X))`]
        MODULE_SMUL) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RING_OF_NUM];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`s:C->C`; `t:C->C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_mul G = ((o):(C->C)->(C->C)->(C->C))` ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN `(s:C->C) o (t:C->C) IN group_carrier (G:(C->C)group)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `group_mul (G:(C->C)group)`)) THEN
      ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_automorphism c (s:C->C) /\ ring_homomorphism(c,c) s /\
      ring_homomorphism(c,c) (t:C->C)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(s:C->C) IN group_carrier G` THEN
      UNDISCH_TAC `(t:C->C) IN group_carrier G` THEN EXPAND_TAC "G" THEN
      MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM; GALOIS_GROUP_RING_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= cyclotomic_character (c:C ring) p s /\
                  (s:C->C) rtu =
                  ring_pow c rtu (num_of_int(cyclotomic_character c p s))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `p:num`; `rtu:C`; `s:C->C`]
        CYCLOTOMIC_CHARACTER) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; STRIP_TAC] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `cyclotomic_character (c:C ring) p s IN
          group_carrier(unit_group(integer_mod_ring p))` THEN
        REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
        ASM_SIMP_TAC[INTEGER_MOD_RING; LE_1; IN_ELIM_THM];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ABBREV_TAC `e = num_of_int(cyclotomic_character (c:C ring) p s)` THEN
    SUBGOAL_THEN
     `((mm:(C->C)->num) ((s:C->C) o t) == e * mm t + mm s) (mod p)`
    ASSUME_TAC THENL
     [USE_THEN "cong" MATCH_MP_TAC THEN
      USE_THEN "mm" (MP_TAC o SPEC `(s:C->C) o (t:C->C)`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
      REWRITE_TAC[o_THM] THEN
      USE_THEN "mm" (MP_TAC o SPEC `t:C->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      USE_THEN "mm" (MP_TAC o SPEC `s:C->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
      MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `s:C->C`]
        RING_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `s:C->C`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      ASM_SIMP_TAC[RING_POW] THEN
      ASM_SIMP_TAC[RING_POW_POW; RING_POW_ADD; RING_MUL_ASSOC; RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `cyclotomic_character (c:C ring) p s = &e` ASSUME_TAC THENL
     [MP_TAC(ISPEC `cyclotomic_character (c:C ring) p s` INT_OF_NUM_OF_INT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `SND (M:X group#(K->X->X)) (ring_of_num (k:K ring)
        ((mm:(C->C)->num) t)) m0 IN group_carrier (FST M)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`;
        `FST(M:X group#(K->X->X))`; `SND(M:X group#(K->X->X))`]
        MODULE_SMUL) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(act:(C->C)->X->X) s (SND (M:X group#(K->X->X))
        (ring_of_num (k:K ring) ((mm:(C->C)->num) t)) m0) =
      SND M (ring_of_num k e) (SND M (ring_of_num k (mm t)) m0)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_OF_INT_OF_NUM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (FST(M:X group#(K->X->X)))
        (SND M (ring_of_num (k:K ring) ((mm:(C->C)->num) s)) m0)
        (SND M (ring_of_num k e) (SND M (ring_of_num k (mm t)) m0)) =
      SND M (ring_of_num k (mm s + e * mm t)) m0`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`;
        `FST(M:X group#(K->X->X))`; `SND(M:X group#(K->X->X))`]
        MODULE_MUL_SMUL) THEN
      MP_TAC(ISPECL [`k:K ring`;
        `FST(M:X group#(K->X->X))`; `SND(M:X group#(K->X->X))`]
        MODULE_ADD_SMUL) THEN
      ASM_REWRITE_TAC[PAIR] THEN REPEAT DISCH_TAC THEN
      ASM_SIMP_TAC[RING_OF_NUM_ADD; RING_OF_NUM_MUL; RING_OF_NUM; RING_MUL];
      ALL_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[RING_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `t0:C->C` THEN DISCH_TAC THEN
    EXISTS_TAC
     `{t | t IN group_carrier (G:(C->C)group) /\ t (y0:C) = (t0:C->C) y0}` THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[krull_topology] THEN
      REWRITE_TAC[OPEN_IN_POINTWISE_TOPOLOGY_POINT];
      ASM_REWRITE_TAC[IN_ELIM_THM];
      X_GEN_TAC `t:C->C` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "mm" (MP_TAC o SPEC `t:C->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "mm" (MP_TAC o SPEC `t0:C->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `p:num` THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "cong" MATCH_MP_TAC THEN
      ASM_SMT_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Cocycles on cyclotomic lines (B2-3c, B2-3d). For a 1-dimensional finite   *)
(* discrete M on which inertia acts by the mod-p cyclotomic character, the   *)
(* continuous crossed homomorphisms vanishing on J form a finite set of size *)
(* at most |k|^2, of dimension at most 2: if M is not k(chi), by             *)
(* PADIC_TWISTED_CYCLOTOMIC_LINE_COHOMOLOGY_1 and h1 - h0 = dim Z1 - 1       *)
(* (tamecohomology.ml); if M = k(chi), by kummerlocal.ml's |H^1| = |k|^2 and *)
(* the Kummer cocycle of p, which does not vanish on J                       *)
(* (PADIC_UNIT_ROOT_LINE_COCYCLES). The endomorphisms n_u that kill u and    *)
(* map into k u form a finite discrete G-submodule of ad of dimension 1 on   *)
(* which inertia acts by the cyclotomic character                            *)
(* (PADIC_ORDINARY_NILPOTENT_LINE, from FREE_MODULE_2_LINE_NILPOTENT and     *)
(* FREE_MODULE_2_LINE_NILPOTENT_CONJUGATE).                                  *)
(* ------------------------------------------------------------------------- *)

let PADIC_UNIT_ROOT_LINE_COCYCLES = prove
 (`!p (c:C ring) h g (k:K ring) (M:X group#(K->X->X)) act.
        prime p /\ ~(p = 2) /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        discrete_group_module k (galois_group(padic_number_field p,c) h)
          (krull_topology(padic_number_field p,c) h) M act /\
        FINITE(group_carrier(FST M)) /\ module_dimension k M = 1 /\
        (!t x. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               x IN group_carrier(FST M)
               ==> act t x =
                   SND M (ring_of_int k (cyclotomic_character c p t)) x)
        ==> FINITE {z | z IN continuous_crossed_homomorphisms
                               (galois_group(padic_number_field p,c) h)
                               (krull_topology(padic_number_field p,c) h)
                               M act /\
                        !t. t IN group_carrier
                                  (galois_group(padic_number_field p,c) h) /\
                            (!y. y IN ring_carrier c /\ g y <= &1
                                 ==> g(ring_sub c (t y) y) < &1) /\
                            (!y. y IN ring_carrier c /\
                                 ring_pow c y p = ring_1 c
                                 ==> t y = y) /\
                            (!b. b IN ring_carrier c /\ g b = &1 /\
                                 (!s. s IN group_carrier
                                        (galois_group(padic_number_field p,c)
                                          h) /\
                                      (!y. y IN ring_carrier c /\ g y <= &1
                                           ==> g(ring_sub c (s y) y) < &1)
                                      ==> s(ring_pow c b p) = ring_pow c b p)
                                 ==> t b = b)
                            ==> z t = group_id(FST M)} /\
            CARD {z | z IN continuous_crossed_homomorphisms
                               (galois_group(padic_number_field p,c) h)
                               (krull_topology(padic_number_field p,c) h)
                               M act /\
                        !t. t IN group_carrier
                                  (galois_group(padic_number_field p,c) h) /\
                            (!y. y IN ring_carrier c /\ g y <= &1
                                 ==> g(ring_sub c (t y) y) < &1) /\
                            (!y. y IN ring_carrier c /\
                                 ring_pow c y p = ring_1 c
                                 ==> t y = y) /\
                            (!b. b IN ring_carrier c /\ g b = &1 /\
                                 (!s. s IN group_carrier
                                        (galois_group(padic_number_field p,c)
                                          h) /\
                                      (!y. y IN ring_carrier c /\ g y <= &1
                                           ==> g(ring_sub c (s y) y) < &1)
                                      ==> s(ring_pow c b p) = ring_pow c b p)
                                 ==> t b = b)
                            ==> z t = group_id(FST M)} <=
            CARD(ring_carrier k) EXP 2 /\
            module_dimension k
             (subgroup_generated
               (FST(product_module
                     (group_carrier(galois_group(padic_number_field p,c) h))
                     (\g. M)))
               {z | z IN continuous_crossed_homomorphisms
                               (galois_group(padic_number_field p,c) h)
                               (krull_topology(padic_number_field p,c) h)
                               M act /\
                        !t. t IN group_carrier
                                  (galois_group(padic_number_field p,c) h) /\
                            (!y. y IN ring_carrier c /\ g y <= &1
                                 ==> g(ring_sub c (t y) y) < &1) /\
                            (!y. y IN ring_carrier c /\
                                 ring_pow c y p = ring_1 c
                                 ==> t y = y) /\
                            (!b. b IN ring_carrier c /\ g b = &1 /\
                                 (!s. s IN group_carrier
                                        (galois_group(padic_number_field p,c)
                                          h) /\
                                      (!y. y IN ring_carrier c /\ g y <= &1
                                           ==> g(ring_sub c (s y) y) < &1)
                                      ==> s(ring_pow c b p) = ring_pow c b p)
                                 ==> t b = b)
                            ==> z t = group_id(FST M)},
              SND(product_module
                    (group_carrier(galois_group(padic_number_field p,c) h))
                    (\g. M))) <= 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC(CONJ th PADIC_TWISTED_CYCLOTOMIC_LINE_COHOMOLOGY_1)) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "h12" o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "group_continuous_cohomology")) (concl th))) THEN
  SUBGOAL_THEN
   `profinite_group (galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C))
      (krull_topology(padic_number_field p,c) h) /\
    field(c:C ring) /\ ~(p = 0) /\ ODD p /\
    module (k:K ring) (M:X group#(K->X->X)) /\
    finitely_generated_module k M`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; PRIME_IMP_NZ] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC PROFINITE_GALOIS_GROUP THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION];
      ASM_SMT_TAC[PRIME_ODD];
      ASM_SMT_TAC[discrete_group_module; group_module];
      MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      ASM_SMT_TAC[discrete_group_module; group_module]];
    ALL_TAC] THEN
  ABBREV_TAC
   `Z1J = {z | z IN continuous_crossed_homomorphisms
                     (galois_group(padic_number_field p,c)
                        (h:((num->int->bool)#(num->int->bool)->bool)->C))
                     (krull_topology(padic_number_field p,c) h)
                     (M:X group#(K->X->X)) act /\
              !t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
                  (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                       ==> g(ring_sub c (t y) y) < &1) /\
                  (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                       ==> t y = y) /\
                  (!b. b IN ring_carrier c /\ g b = &1 /\
                       (!s. s IN group_carrier
                                (galois_group(padic_number_field p,c) h) /\
                            (!y. y IN ring_carrier c /\ g y <= &1
                                 ==> g(ring_sub c (s y) y) < &1)
                            ==> s(ring_pow c b p) = ring_pow c b p)
                       ==> t b = b)
                  ==> z t = group_id(FST M)}` THEN
  SUBGOAL_THEN
   `group_module (k:K ring) (galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C))
      (M:X group#(K->X->X)) act /\
    topological_group (galois_group(padic_number_field p,c) h)
      (krull_topology(padic_number_field p,c) h)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; profinite_group]; ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule (k:K ring)
      (product_module (group_carrier(galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)))
         (\g. (M:X group#(K->X->X))))
      (continuous_crossed_homomorphisms (galois_group(padic_number_field p,c) h)
         (krull_topology(padic_number_field p,c) h) M act)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Z1J SUBSET continuous_crossed_homomorphisms
      (galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))
      (krull_topology(padic_number_field p,c) h) (M:X group#(K->X->X)) act /\
    submodule (k:K ring)
      (product_module (group_carrier(galois_group(padic_number_field p,c) h))
         (\g. M)) Z1J`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [EXPAND_TAC "Z1J" THEN SET_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "continuous_crossed_homomorphisms")) (concl th) &&
      can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "submodule")) (concl th))) THEN
    EXPAND_TAC "Z1J" THEN
    REWRITE_TAC[product_module; submodule; subgroup_of; PRODUCT_GROUP] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(MP (REWRITE_RULE[PAIR] (ISPECL [`k:K ring`;
      `FST(M:X group#(K->X->X))`; `SND(M:X group#(K->X->X))`]
      MODULE_SMUL_ID)) (ASSUME `module (k:K ring) (M:X group#(K->X->X))`)) THEN
    DISCH_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN TRY CONJ_TAC THEN
    TRY(FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `t:C->C` o check (fun th ->
      is_forall(concl th) &&
      (try rand(rand(snd(dest_forall(concl th)))) =
           `group_id(FST(M:X group#(K->X->X)))`
       with Failure _ -> false))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
    ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(FST(group_continuous_cohomology
       (galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (krull_topology(padic_number_field p,c) h)
       (M:X group#(K->X->X)) act 1)))
    ==> FINITE Z1J /\
        CARD Z1J =
        CARD(ring_carrier(k:K ring)) EXP
        module_dimension k
         (subgroup_generated
           (FST(product_module
                 (group_carrier(galois_group(padic_number_field p,c) h))
                 (\g. M))) Z1J,
          SND(product_module
                 (group_carrier(galois_group(padic_number_field p,c) h))
                 (\g. M))) /\
        CARD(continuous_crossed_homomorphisms
          (galois_group(padic_number_field p,c) h)
          (krull_topology(padic_number_field p,c) h) M act) =
        CARD(ring_carrier k) EXP
        module_dimension k
         (subgroup_generated
           (FST(product_module
                 (group_carrier(galois_group(padic_number_field p,c) h))
                 (\g. M)))
           (continuous_crossed_homomorphisms
             (galois_group(padic_number_field p,c) h)
             (krull_topology(padic_number_field p,c) h) M act),
          SND(product_module
                 (group_carrier(galois_group(padic_number_field p,c) h))
                 (\g. M))) /\
        FINITE(continuous_crossed_homomorphisms
          (galois_group(padic_number_field p,c) h)
          (krull_topology(padic_number_field p,c) h) M act) /\
        &(module_dimension k
           (group_continuous_cohomology
             (galois_group(padic_number_field p,c) h)
             (krull_topology(padic_number_field p,c) h) M act 1)) -
        &(module_dimension k
           (group_continuous_cohomology
             (galois_group(padic_number_field p,c) h)
             (krull_topology(padic_number_field p,c) h) M act 0)):int =
        &(module_dimension k
           (subgroup_generated
             (FST(product_module
                   (group_carrier(galois_group(padic_number_field p,c) h))
                   (\g. M)))
             (continuous_crossed_homomorphisms
               (galois_group(padic_number_field p,c) h)
               (krull_topology(padic_number_field p,c) h) M act),
            SND(product_module
                   (group_carrier(galois_group(padic_number_field p,c) h))
                   (\g. M)))) - &1`
  (LABEL_TAC "fin") THENL
   [DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
    `krull_topology(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
    `M:X group#(K->X->X)`; `act:(C->C)->X->X`]
    FINITE_CONTINUOUS_CROSSED_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
   `!S. submodule (k:K ring)
          (product_module
             (group_carrier(galois_group(padic_number_field p,c)
               (h:((num->int->bool)#(num->int->bool)->bool)->C)))
             (\g. (M:X group#(K->X->X)))) S /\ FINITE S
        ==> module k
             (subgroup_generated
               (FST(product_module
                 (group_carrier(galois_group(padic_number_field p,c) h))
                 (\g. M))) S,
              SND(product_module
                 (group_carrier(galois_group(padic_number_field p,c) h))
                 (\g. M))) /\
            finitely_generated_module k
             (subgroup_generated
               (FST(product_module
                 (group_carrier(galois_group(padic_number_field p,c) h))
                 (\g. M))) S,
              SND(product_module
                 (group_carrier(galois_group(padic_number_field p,c) h))
                 (\g. M))) /\
            CARD S =
            CARD(ring_carrier k) EXP
            module_dimension k
             (subgroup_generated
               (FST(product_module
                 (group_carrier(galois_group(padic_number_field p,c) h))
                 (\g. M))) S,
              SND(product_module
                 (group_carrier(galois_group(padic_number_field p,c) h))
                 (\g. M)))`
  (LABEL_TAC "card") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `module (k:K ring)
       (product_module
          (group_carrier(galois_group(padic_number_field p,c)
            (h:((num->int->bool)#(num->int->bool)->bool)->C)))
          (\g. (M:X group#(K->X->X))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_carrier(subgroup_generated
        (FST(product_module
          (group_carrier(galois_group(padic_number_field p,c)
            (h:((num->int->bool)#(num->int->bool)->bool)->C)))
          (\g. (M:X group#(K->X->X))))) S) = S`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
      MP_TAC(ISPECL [`k:K ring`; `FST(product_module
          (group_carrier(galois_group(padic_number_field p,c)
            (h:((num->int->bool)#(num->int->bool)->bool)->C)))
          (\g. (M:X group#(K->X->X))))`; `SND(product_module
          (group_carrier(galois_group(padic_number_field p,c)
            (h:((num->int->bool)#(num->int->bool)->bool)->C)))
          (\g. (M:X group#(K->X->X))))`; `S:((C->C)->X)->bool`]
        SUBMODULE_IMP_SUBGROUP) THEN
      ASM_REWRITE_TAC[PAIR];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module (k:K ring)
       (subgroup_generated
         (FST(product_module
           (group_carrier(galois_group(padic_number_field p,c)
             (h:((num->int->bool)#(num->int->bool)->bool)->C)))
           (\g. (M:X group#(K->X->X))))) S,
        SND(product_module
           (group_carrier(galois_group(padic_number_field p,c) h))
           (\g. M)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`;
      `(subgroup_generated
         (FST(product_module
           (group_carrier(galois_group(padic_number_field p,c)
             (h:((num->int->bool)#(num->int->bool)->bool)->C)))
           (\g. (M:X group#(K->X->X))))) S,
        SND(product_module
           (group_carrier(galois_group(padic_number_field p,c) h))
           (\g. M)))`] CARD_MODULE_DIMENSION) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `finitely_generated_module (k:K ring)
       (subgroup_generated
         (FST(product_module
           (group_carrier(galois_group(padic_number_field p,c)
             (h:((num->int->bool)#(num->int->bool)->bool)->C)))
           (\g. (M:X group#(K->X->X))))) S,
        SND(product_module
           (group_carrier(galois_group(padic_number_field p,c) h))
           (\g. M)))`
    (fun th -> REWRITE_TAC[th] THEN SIMP_TAC[]) THEN
    MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(Z1J:((C->C)->X)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  USE_THEN "card" (MP_TAC o SPEC `Z1J:((C->C)->X)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "card" (MP_TAC o SPEC `continuous_crossed_homomorphisms
    (galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C))
    (krull_topology(padic_number_field p,c) h) (M:X group#(K->X->X)) act`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:K ring`; `galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
    `krull_topology(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
    `M:X group#(K->X->X)`; `act:(C->C)->X->X`]
    MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_1_CROSSED) THEN
  ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= CARD(ring_carrier(k:K ring))` ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `CARD{ring_0 k:K, ring_1 k}` THEN CONJ_TAC THENL
     [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY] THEN
      ASM_SMT_TAC[FIELD_NONTRIVIAL; ARITH_RULE `2 <= SUC(SUC 0)`];
      MATCH_MP_TAC CARD_SUBSET THEN
      ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1]];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!t x. t IN group_carrier(galois_group(padic_number_field p,c)
            (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
          x IN group_carrier(FST(M:X group#(K->X->X)))
          ==> act t x =
              SND M (ring_of_int (k:K ring) (cyclotomic_character c p t))
                  x` THENL
   [(
    SUBGOAL_THEN
   `group_carrier(FST(group_continuous_cohomology
       (galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (krull_topology(padic_number_field p,c) h)
       (M:X group#(K->X->X)) act 1)) HAS_SIZE CARD(ring_carrier(k:K ring)) EXP
           2`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:K ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC)
        THEN
    SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_monomorphism(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)` MP_TAC THENL
       [ASM_SMT_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `p:num`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
    DISCH_THEN(X_CHOOSE_THEN `rtu:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`c:C ring`; `p:num`;
      `galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
      `krull_topology(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
      `p EXP 2`; `k:K ring`; `M:X group#(K->X->X)`; `act:(C->C)->X->X`;
      `d:num`] CYCLOTOMIC_LINE_COHOMOLOGY_1_CARD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[];
        MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM];
        MP_TAC(ISPECL [`integer_ring`;
          `galois_group(padic_number_field p,c)
             (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
          `krull_topology(padic_number_field p,c)
             (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
          `(unit_group(c:C ring),\j x. group_zpow (unit_group c) x j)`;
          `\f:C->C x:C. f x`; `p:num`] KUMMER_DISCRETE_GROUP_MODULE) THEN
        REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN SIMP_TAC[];
        MATCH_MP_TAC PADIC_KUMMER_ROOTS_COHOMOLOGY_1 THEN ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[EXP_EXP] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `FINITE(group_carrier(FST(group_continuous_cohomology
       (galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (krull_topology(padic_number_field p,c) h)
       (M:X group#(K->X->X)) act 1))) /\
    module_dimension (k:K ring) (group_continuous_cohomology
       (galois_group(padic_number_field p,c) h)
       (krull_topology(padic_number_field p,c) h) M act 1) = 2`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`;
     `group_continuous_cohomology
        (galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C))
        (krull_topology(padic_number_field p,c) h)
        (M:X group#(K->X->X)) act 1`] CARD_MODULE_DIMENSION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
        ASM_SMT_TAC[HAS_SIZE]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_binary "HAS_SIZE" (concl th)))
    THEN REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[EQ_EXP] THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= n ==> ~(n = 0) /\ ~(n = 1)`] THEN
    MESON_TAC[];
    ALL_TAC] THEN
    REMOVE_THEN "fin" MP_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(b ==> a) /\ b ==> a /\ b`) THEN CONJ_TAC THENL
   [DISCH_TAC THEN ASM_REWRITE_TAC[LE_EXP] THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= n ==> ~(n = 0)`];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `?m0. m0 IN group_carrier(FST(M:X group#(K->X->X))) /\
         ~(m0 = group_id(FST M))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(a:X) IN s /\ ~(s = {a}) ==> ?x. x IN s /\ ~(x = a)`) THEN
    REWRITE_TAC[GROUP_ID; GSYM trivial_group] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `M:X group#(K->X->X)`] MODULE_DIMENSION_TRIVIAL)
    THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
    MP_TAC(ISPECL
   [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `g:C->real`; `k:K ring`; `M:X group#(K->X->X)`; `act:(C->C)->X->X`;
    `m0:X`] PADIC_CYCLOTOMIC_LINE_KUMMER_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:(C->C)->X` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
   `CARD(Z1J:((C->C)->X)->bool) <
    CARD(continuous_crossed_homomorphisms
          (galois_group(padic_number_field p,c)
            (h:((num->int->bool)#(num->int->bool)->bool)->C))
          (krull_topology(padic_number_field p,c) h) (M:X group#(K->X->X)) act)`
  MP_TAC THENL
   [MATCH_MP_TAC CARD_PSUBSET THEN ASM_REWRITE_TAC[PSUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `z0:(C->C)->X` o REWRITE_RULE[EXTENSION]) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "Z1J" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `t:C->C` o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[LT_EXP] THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= n ==> ~(n = 0)`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    can (find_term (fun t -> t = `&1:int`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC);
    (USE_THEN "h12" (MP_TAC o SPECL
   [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `g:C->real`; `k:K ring`; `M:X group#(K->X->X)`; `act:(C->C)->X->X`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; STRIP_TAC] THEN
  REMOVE_THEN "fin" MP_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(b ==> a) /\ b ==> a /\ b`) THEN CONJ_TAC THENL
   [DISCH_TAC THEN ASM_REWRITE_TAC[LE_EXP] THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= n ==> ~(n = 0)`];
    ALL_TAC] THEN
    
  SUBGOAL_THEN
   `CARD(Z1J:((C->C)->X)->bool) <=
    CARD(continuous_crossed_homomorphisms
          (galois_group(padic_number_field p,c)
            (h:((num->int->bool)#(num->int->bool)->bool)->C))
          (krull_topology(padic_number_field p,c) h) (M:X group#(K->X->X)) act)`
  MP_TAC THENL [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LE_EXP] THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= n ==> ~(n = 0) /\ ~(n = 1)`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    can (find_term (fun t -> t = `&1:int`)) (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "module_dimension")) (concl th) &&
    is_binary "<=" (concl th))) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC)]);;

let PADIC_ORDINARY_NILPOTENT_LINE = prove
 (`!p (c:C ring) h g (k:K ring) act u nu.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        discrete_group_module k (galois_group(padic_number_field p,c) h)
          (krull_topology(padic_number_field p,c) h)
          (free_module k {j:num | j < 2}) act /\
        u IN group_carrier(FST(free_module k {j:num | j < 2})) /\
        ~(u = group_id(FST(free_module k {j:num | j < 2}))) /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> ?a. a IN ring_carrier k /\
                     act t u = SND(free_module k {j:num | j < 2}) a u) /\
        (!t v. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               v IN group_carrier(FST(free_module k {j:num | j < 2}))
               ==> ?a. a IN ring_carrier k /\
                       act t v =
                       group_mul (FST(free_module k {j:num | j < 2})) v
                         (SND(free_module k {j:num | j < 2}) a u)) /\
        (!t n. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                    ==> t y = ring_pow c y n)
               ==> act t u =
                   SND(free_module k {j:num | j < 2}) (ring_of_num k n) u) /\
        nu = {X | X IN group_carrier(FST(hom_module k
                         (free_module k {j:num | j < 2},free_module k {j | j <
                             2}))) /\
                   X u = group_id(FST(free_module k {j:num | j < 2})) /\
                   (!v. v IN group_carrier(FST(free_module k {j:num | j < 2}))
                        ==> ?a. a IN ring_carrier k /\
                                X v = SND(free_module k {j:num | j < 2}) a u)}
        ==> discrete_group_module k (galois_group(padic_number_field p,c) h)
              (krull_topology(padic_number_field p,c) h)
              (subgroup_generated (FST(hom_module k (free_module k {j:num | j <
                  2},
                                                     free_module k {j | j <
                                                         2}))) nu,
               SND(hom_module k (free_module k {j:num | j < 2},free_module k {j
                   | j < 2})))
              (hom_module_action (galois_group(padic_number_field p,c) h)
                 (free_module k {j:num | j < 2}) act act) /\
            FINITE nu /\
            submodule k (hom_module k (free_module k {j:num | j < 2},
                                       free_module k {j | j < 2})) nu /\
            (!t X. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
                   X IN nu
                   ==> hom_module_action (galois_group(padic_number_field p,c)
                       h)
                         (free_module k {j:num | j < 2}) act act t X IN nu) /\
            module_dimension k
              (subgroup_generated (FST(hom_module k (free_module k {j:num | j <
                  2},
                                                     free_module k {j | j <
                                                         2}))) nu,
               SND(hom_module k (free_module k {j:num | j < 2},free_module k {j
                   | j < 2}))) = 1 /\
            (!t x. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
                   (!y. y IN ring_carrier c /\ g y <= &1
                        ==> g(ring_sub c (t y) y) < &1) /\
                   x IN nu
                   ==> hom_module_action (galois_group(padic_number_field p,c)
                       h)
                         (free_module k {j:num | j < 2}) act act t x =
                       SND(hom_module k (free_module k {j:num | j < 2},
                                         free_module k {j | j < 2}))
                        (ring_of_int k (cyclotomic_character c p t)) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ ~(p = 0) /\
    module (k:K ring) (free_module k {j:num | j < 2}) /\
    module k (hom_module k (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) /\
    FINITE(group_carrier(FST(free_module (k:K ring) {j:num | j < 2})))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; PRIME_IMP_NZ;
                 MODULE_FREE_MODULE; MODULE_HOM_MODULE; FINITE_FREE_MODULE;
                 FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit k ((u:num->K) 0) \/ ring_unit k (u 1)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN
    MP_TAC(ISPECL [`k:K ring`; `u:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM DE_MORGAN_THM] THEN STRIP_TAC THEN
    UNDISCH_TAC `~(u = group_id(FST(free_module (k:K ring) {j:num | j < 2})))`
    THEN REWRITE_TAC[] THEN
    REWRITE_TAC[FREE_MODULE_OPERATIONS; FUN_EQ_THM; RESTRICTION; IN_ELIM_THM]
    THEN X_GEN_TAC `i:num` THEN
    UNDISCH_TAC `(u:num->K) IN group_carrier(FST(free_module (k:K ring)
                      {j:num | j < 2}))` THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; EXTENSIONAL] THEN
    ASM_CASES_TAC `i < 2` THEN ASM_SIMP_TAC[IN_ELIM_THM] THEN
    FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP (ARITH_RULE
      `i < 2 ==> i = 0 \/ i = 1`)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `n0 = RESTRICTION (group_carrier(FST(free_module k {j:num | j < 2})))
          (\v. SND(free_module k {j | j < 2})
                 (ring_sub k (ring_mul k ((u:num->K) 0) (v 1))
                             (ring_mul k (u 1) (v 0))) u)` THEN
  MP_TAC(ISPECL [`k:K ring`; `u:num->K`; `n0:(num->K)->num->K`]
    FREE_MODULE_2_LINE_NILPOTENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN EXPAND_TAC "n0" THEN
    REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nspan")))))) THEN
  SUBGOAL_THEN
   `nu = {SND(hom_module k (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) a
            (n0:(num->K)->num->K) |a| a IN ring_carrier k}`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `X:(num->K)->num->K` THEN EQ_TAC THENL
     [STRIP_TAC THEN USE_THEN "nspan" (MP_TAC o SPEC `X:(num->K)->num->K`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `a:K` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
         lhs(concl th) = `X:(num->K)->num->K`)) THEN
      SUBGOAL_THEN
       `!x. x IN group_carrier(FST(free_module k {j:num | j < 2}))
            ==> SND(hom_module k (free_module k {j:num | j < 2},
                                  free_module k {j | j < 2})) a
                  (n0:(num->K)->num->K) x =
                SND(free_module k {j:num | j < 2}) a (n0 x)`
      (LABEL_TAC "ev") THENL
       [MP_TAC(MP (ISPECL [`k:K ring`; `free_module (k:K ring) {j:num | j < 2}`;
                       `free_module (k:K ring) {j:num | j < 2}`] HOM_MODULE_GEN)
          (CONJ (ASSUME `module (k:K ring) (free_module k {j:num | j < 2})`)
                (ASSUME `module (k:K ring) (free_module k {j:num | j < 2})`)))
                    THEN
        DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 th))])
            THEN
        SIMP_TAC[RESTRICTION];
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:K ring`;
          `FST(hom_module (k:K ring) (free_module k {j:num | j < 2},
                                      free_module k {j | j < 2}))`;
          `SND(hom_module (k:K ring) (free_module k {j:num | j < 2},
                                      free_module k {j | j < 2}))`]
          MODULE_SMUL) THEN
        REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th]) THEN
        MP_TAC(ISPECL [`k:K ring`;
          `FST(free_module (k:K ring) {j:num | j < 2})`;
          `SND(free_module (k:K ring) {j:num | j < 2})`] MODULE_SMUL_ID) THEN
        REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
        USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th]) THEN
        FIRST_ASSUM(MP_TAC o SPEC `v:num->K` o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t -> t = `n0:(num->K)->num->K`)) (concl th) &&
          (try is_exists(snd(dest_imp(snd(strip_forall(concl th)))))
           with Failure _ -> false))) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `e:K` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `ring_mul k (a:K) e` THEN ASM_SIMP_TAC[RING_MUL] THEN
        MP_TAC(ISPECL [`k:K ring`;
          `FST(free_module (k:K ring) {j:num | j < 2})`;
          `SND(free_module (k:K ring) {j:num | j < 2})`] MODULE_MUL_SMUL) THEN
        REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th -> ASM_SIMP_TAC[th])]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_action (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
      (group_carrier(FST(free_module (k:K ring) {j:num | j < 2}))) act /\
    (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
         ==> module_homomorphism k
              (free_module k {j:num | j < 2},free_module k {j | j < 2})
              (act t)) /\
    module k (hom_module k (free_module k {j:num | j < 2},
                            free_module k {j | j < 2}))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t la z. t IN group_carrier(galois_group(padic_number_field p,c)
               (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
             la IN ring_carrier k /\ z IN ring_carrier k /\
             act t u = SND(free_module (k:K ring) {j:num | j < 2}) la u /\
             (!v. v IN group_carrier(FST(free_module k {j:num | j < 2}))
                  ==> ?e. e IN ring_carrier k /\
                          act t v =
                          group_mul (FST(free_module k {j:num | j < 2}))
                            (SND(free_module k {j:num | j < 2}) z v)
                            (SND(free_module k {j:num | j < 2}) e u))
             ==> hom_module_action (galois_group(padic_number_field p,c) h)
                   (free_module k {j:num | j < 2}) act act t n0 =
                 SND(hom_module k (free_module k {j:num | j < 2},
                                   free_module k {j | j < 2}))
                   (ring_mul k la (ring_inv k z)) (n0:(num->K)->num->K)`
  (LABEL_TAC "actn0") THENL
   [MAP_EVERY X_GEN_TAC [`t:C->C`; `la:K`; `z:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_inv (galois_group(padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C)) t IN
      group_carrier(galois_group(padic_number_field p,c) h)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `group_inv (galois_group(padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C)) t` o check
      (fun th -> is_forall(concl th) &&
        (try is_exists(snd(dest_imp(snd(dest_forall(concl th)))))
         with Failure _ -> false) &&
        length(fst(strip_forall(concl th))) = 1 &&
        can (find_term (fun t -> t = `u:num->K`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `la':K`
      STRIP_ASSUME_TAC)] THEN
    ABBREV_TAC `B = (act:(C->C)->(num->K)->num->K)
       (group_inv (galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C)) t)` THEN
    SUBGOAL_THEN
     `module_homomorphism k
        (free_module k {j:num | j < 2},free_module k {j | j < 2})
        (B:(num->K)->num->K)`
    ASSUME_TAC THENL [EXPAND_TAC "B" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `B:(num->K)->num->K`; `u:num->K`; `la':K`]
      FREE_MODULE_2_LINE_STABLE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `z' = ring_sub k
         (ring_add k ((B:(num->K)->num->K)
            (free_module_basis k {i:num | i < 2} 0) 0)
            (B (free_module_basis k {i:num | i < 2} 1) 1)) la'` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(z':K) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "z'" THEN MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_ADD THEN
      SUBGOAL_THEN
       `!i. i < 2 ==> (B:(num->K)->num->K)
            (free_module_basis k {i:num | i < 2} i) IN
            group_carrier(FST(free_module k {i:num | i < 2}))`
      (fun th -> ASM_SMT_TAC[th; FREE_MODULE_2_IN_CARRIER; ARITH_RULE
        `0 < 2 /\ 1 < 2`]) THEN
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o check
        (fun th -> aconv (concl th) `module_homomorphism k
          (free_module k {j:num | j < 2},free_module k {j | j < 2})
          (B:(num->K)->num->K)`)) THEN
      ASM_SIMP_TAC[FREE_MODULE_2_CLOSED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier(FST(free_module k {j:num | j < 2}))
          ==> (act:(C->C)->(num->K)->num->K) t ((B:(num->K)->num->K) x) = x`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:num->K` THEN DISCH_TAC THEN EXPAND_TAC "B" THEN
      MP_TAC(ISPECL [`galois_group(padic_number_field p,c)
           (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
        `group_carrier(FST(free_module (k:K ring) {j:num | j < 2}))`;
        `act:(C->C)->(num->K)->num->K`; `t:C->C`;
        `group_inv (galois_group(padic_number_field p,c)
           (h:((num->int->bool)#(num->int->bool)->bool)->C)) t`; `x:num->K`]
        GROUP_ACTION_MUL) THEN
      ASM_SIMP_TAC[GROUP_MUL_RINV] THEN DISCH_THEN(K ALL_TAC) THEN
      ASM_SMT_TAC[group_action];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `u:num->K`; `(act:(C->C)->(num->K)->num->K) t`;
      `B:(num->K)->num->K`; `la:K`; `la':K`; `z:K`; `z':K`]
      FREE_MODULE_2_LINE_SCALARS_INVERSE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`; `u:num->K`; `n0:(num->K)->num->K`;
      `(act:(C->C)->(num->K)->num->K) t`;
      `B:(num->K)->num->K`; `la:K`; `z':K`]
      FREE_MODULE_2_LINE_NILPOTENT_CONJUGATE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[] THEN EXPAND_TAC "n0" THEN REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k (z:K) = z'` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[hom_module_action] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module k (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
      (krull_topology(padic_number_field p,c) h)
      (hom_module k (free_module (k:K ring) {j:num | j < 2},
                     free_module k {j | j < 2}))
      (hom_module_action (galois_group(padic_number_field p,c) h)
         (free_module k {j:num | j < 2}) act act)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_ADJOINT THEN
    ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `nu:((num->K)->num->K)->bool` &&
    can (find_term (fun t -> t = `X:(num->K)->num->K`)) (rhs(concl th)))) THEN
  SUBGOAL_THEN
   `!t X. t IN group_carrier(galois_group(padic_number_field p,c)
            (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
          X IN nu
          ==> ?b. b IN ring_carrier k /\
                  X = SND(hom_module k (free_module k {j:num | j < 2},
                                        free_module k {j | j < 2})) b n0 /\
                  hom_module_action (galois_group(padic_number_field p,c) h)
                    (free_module k {j:num | j < 2}) act act t X =
                  SND(hom_module k (free_module k {j:num | j < 2},
                                    free_module k {j | j < 2}))
                    b (hom_module_action
                        (galois_group(padic_number_field p,c) h)
                        (free_module k {j:num | j < 2}) act act t
                        (n0:(num->K)->num->K))`
  (LABEL_TAC "actX") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `(X:(num->K)->num->K) IN nu` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `b:K` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `t:C->C` o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_module] o CONJUNCT1 o
      GEN_REWRITE_RULE I [discrete_group_module] o check (fun th ->
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "hom_module_action")) (concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "discrete_group_module")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[PAIR] (ISPECL
     [`k:K ring`;
      `FST(hom_module (k:K ring) (free_module k {j:num | j < 2},
                                  free_module k {j | j < 2}))`;
      `SND(hom_module (k:K ring) (free_module k {j:num | j < 2},
                                  free_module k {j | j < 2}))`;
      `FST(hom_module (k:K ring) (free_module k {j:num | j < 2},
                                  free_module k {j | j < 2}))`;
      `SND(hom_module (k:K ring) (free_module k {j:num | j < 2},
                                  free_module k {j | j < 2}))`;
      `hom_module_action (galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))
         (free_module (k:K ring) {j:num | j < 2}) act act t`]
     MODULE_HOMOMORPHISM_SMUL))) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nu = module_span k (hom_module k (free_module k {j:num | j < 2},
                                     free_module k {j | j < 2}))
          {n0:(num->K)->num->K}`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`k:K ring`;
      `FST(hom_module (k:K ring) (free_module k {j:num | j < 2},
                                  free_module k {j | j < 2}))`;
      `SND(hom_module (k:K ring) (free_module k {j:num | j < 2},
                                  free_module k {j | j < 2}))`;
      `n0:(num->K)->num->K`] MODULE_SPAN_SING) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t X. t IN group_carrier(galois_group(padic_number_field p,c)
            (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
          (X:(num->K)->num->K) IN nu
          ==> hom_module_action (galois_group(padic_number_field p,c) h)
                (free_module k {j:num | j < 2}) act act t X IN nu`
  (LABEL_TAC "stab") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "actX" (MP_TAC o SPECL [`t:C->C`; `X:(num->K)->num->K`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:K` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `t:C->C` o check (fun th ->
      is_forall(concl th) &&
      (try is_exists(snd(dest_imp(snd(dest_forall(concl th)))))
       with Failure _ -> false) &&
      length(fst(strip_forall(concl th))) = 1 &&
      can (find_term (fun t -> t = `u:num->K`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `la:K`
      STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`k:K ring`; `(act:(C->C)->(num->K)->num->K) t`;
                   `u:num->K`; `la:K`] FREE_MODULE_2_LINE_STABLE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `z = ring_sub k
         (ring_add k ((act:(C->C)->(num->K)->num->K) t
            (free_module_basis k {i:num | i < 2} 0) 0)
            (act t (free_module_basis k {i:num | i < 2} 1) 1)) la` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(z:K) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_ADD THEN
      SUBGOAL_THEN
       `!i. i < 2 ==> (act:(C->C)->(num->K)->num->K) t
            (free_module_basis k {i:num | i < 2} i) IN
            group_carrier(FST(free_module k {i:num | i < 2}))`
      (fun th -> ASM_SMT_TAC[th; FREE_MODULE_2_IN_CARRIER; ARITH_RULE
        `0 < 2 /\ 1 < 2`]) THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {j:num | j < 2}`;
        `free_module (k:K ring) {j:num | j < 2}`;
        `(act:(C->C)->(num->K)->num->K) t`] MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SIMP_TAC[FREE_MODULE_2_CLOSED];
      ALL_TAC] THEN
    USE_THEN "actn0" (MP_TAC o SPECL [`t:C->C`; `la:K`; `z:K`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `ring_mul k b (ring_mul k la (ring_inv k (z:K)))` THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    MP_TAC(ISPECL [`k:K ring`;
        `FST(hom_module (k:K ring) (free_module k {j:num | j < 2},
                                    free_module k {j | j < 2}))`;
        `SND(hom_module (k:K ring) (free_module k {j:num | j < 2},
                                    free_module k {j | j < 2}))`]
        MODULE_MUL_SMUL) THEN
    REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_MUL; RING_INV]);
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(MATCH_MP_TAC DISCRETE_GROUP_MODULE_GROUP_SUBMODULE THEN
  REWRITE_TAC[group_submodule] THEN
    REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [th]) o check
      (fun th -> is_eq(concl th) &&
         lhs(concl th) = `nu:((num->K)->num->K)->bool` &&
         can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "module_span")) (rhs(concl th)))) THEN
    MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN USE_THEN "stab" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);
    (FIRST_ASSUM(SUBST1_TAC o check
      (fun th -> is_eq(concl th) &&
         lhs(concl th) = `nu:((num->K)->num->K)->bool` &&
         not(can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "module_span")) (rhs(concl th))))) THEN
  REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
  ASM_REWRITE_TAC[]);
    (FIRST_ASSUM(SUBST1_TAC o check
      (fun th -> is_eq(concl th) &&
         lhs(concl th) = `nu:((num->K)->num->K)->bool` &&
         can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "module_span")) (rhs(concl th)))) THEN
     MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[]);
    (USE_THEN "stab" ACCEPT_TAC);
    (FIRST_ASSUM(SUBST1_TAC o check
      (fun th -> is_eq(concl th) &&
         lhs(concl th) = `nu:((num->K)->num->K)->bool` &&
         can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "module_span")) (rhs(concl th)))) THEN
  MP_TAC(ISPECL [`k:K ring`;
      `FST(hom_module (k:K ring) (free_module k {j:num | j < 2},
                                  free_module k {j | j < 2}))`;
      `SND(hom_module (k:K ring) (free_module k {j:num | j < 2},
                                  free_module k {j | j < 2}))`;
      `n0:(num->K)->num->K`] MODULE_DIMENSION_SPAN_SING) THEN
  ASM_REWRITE_TAC[PAIR]);
    (MAP_EVERY X_GEN_TAC [`t:C->C`; `x:(num->K)->num->K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
   `act t (u:num->K) =
    SND(free_module k {j:num | j < 2})
      (ring_of_int k (cyclotomic_character (c:C ring) p t)) u`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_monomorphism(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)` MP_TAC THENL
       [ASM_SMT_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `p:num`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
    DISCH_THEN(X_CHOOSE_THEN `rtu:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`c:C ring`; `p:num`; `rtu:C`; `t:C->C`]
      CYCLOTOMIC_CHARACTER) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
      ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM];
      STRIP_TAC] THEN
    SUBGOAL_THEN `&0 <= cyclotomic_character (c:C ring) p t` ASSUME_TAC THENL
     [UNDISCH_TAC `cyclotomic_character (c:C ring) p t IN
        group_carrier(unit_group(integer_mod_ring p))` THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      ASM_SIMP_TAC[INTEGER_MOD_RING; LE_1; IN_ELIM_THM];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`t:C->C`; `num_of_int(cyclotomic_character (c:C ring) p t)`] o check
     (fun th -> is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "ring_of_num")) (concl th))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
    USE_THEN "actX" (MP_TAC o SPECL [`t:C->C`; `x:(num->K)->num->K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:K` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "actn0" (MP_TAC o SPECL
   [`t:C->C`; `ring_of_int (k:K ring) (cyclotomic_character (c:C ring) p t)`;
    `ring_1 (k:K ring)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT; RING_1] THEN
    X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`t:C->C`; `v:num->K`] o check (fun th ->
      is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 2 &&
      can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "group_mul")) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:K` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:K ring`;
      `FST(free_module (k:K ring) {j:num | j < 2})`;
      `SND(free_module (k:K ring) {j:num | j < 2})`] MODULE_1_SMUL) THEN
    REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_INV_1] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_OF_INT] THEN
  MP_TAC(ISPECL [`k:K ring`;
      `FST(hom_module (k:K ring) (free_module k {j:num | j < 2},
                                  free_module k {j | j < 2}))`;
      `SND(hom_module (k:K ring) (free_module k {j:num | j < 2},
                                  free_module k {j | j < 2}))`]
      MODULE_MUL_SMUL) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; RING_OF_INT]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[RING_MUL_SYM; RING_OF_INT])]);;

(* ------------------------------------------------------------------------- *)
(* The ordinary unit cocycles and their classes (B2-4b, B2). With an adapted *)
(* basis (u, w) (FREE_MODULE_2_UNIMODULAR_COMPLEMENT) and a Frobenius f, z   *)
(* |-> (psi_w(z f u), psi_u(z f w)) is additive on OU, and its kernel lies   *)
(* in the n_u-valued cocycles vanishing on J: the cocycles in the kernel     *)
(* take values in n_u on the open subgroup generated by the inertia and f,   *)
(* which is G. So OU is a finite submodule with |OU| <= |k|^4 and dim OU <=  *)
(* 4 (PADIC_ORDINARY_UNIT_COCYCLES_BOUND). For the bound, Lt' = span(dX1     *)
(* INSERT OU) with X1 = psi(.) w: every coboundary dX is a dX1 + dY with Y   *)
(* Borel, so dY IN OU (B2-4a), and |Lt'| <= |k| |OU| gives dim Lt' <= 5.     *)
(* contlocal.ml's MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_1_            *)
(* CLASSES_0 with dim ad = 4 gives dim (classes of Lt') <= h^0 + 1, and the  *)
(* classes of OU are a submodule of those                                    *)
(* (PADIC_ORDINARY_UNIT_CLASSES_BOUND).                                      *)
(* ------------------------------------------------------------------------- *)

let PADIC_ORDINARY_UNIT_COCYCLES_BOUND = prove
 (`!p (c:C ring) h g (k:K ring) act u OU.
        prime p /\ ~(p = 2) /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        discrete_group_module k (galois_group(padic_number_field p,c) h)
          (krull_topology(padic_number_field p,c) h)
          (free_module k {j:num | j < 2}) act /\
        u IN group_carrier(FST(free_module k {j:num | j < 2})) /\
        ~(u = group_id(FST(free_module k {j:num | j < 2}))) /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> ?a. a IN ring_carrier k /\
                     act t u = SND(free_module k {j:num | j < 2}) a u) /\
        (!t v. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               v IN group_carrier(FST(free_module k {j:num | j < 2}))
               ==> ?a. a IN ring_carrier k /\
                       act t v =
                       group_mul (FST(free_module k {j:num | j < 2})) v
                         (SND(free_module k {j:num | j < 2}) a u)) /\
        (!t n. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                    ==> t y = ring_pow c y n)
               ==> act t u =
                   SND(free_module k {j:num | j < 2}) (ring_of_num k n) u) /\
        (!t v. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                    ==> t y = y) /\
               (!b. b IN ring_carrier c /\ g b = &1 /\
                    (!s. s IN group_carrier(galois_group(padic_number_field p,
                        c) h) /\
                         (!y. y IN ring_carrier c /\ g y <= &1
                              ==> g(ring_sub c (s y) y) < &1)
                         ==> s(ring_pow c b p) = ring_pow c b p)
                    ==> t b = b) /\
               v IN group_carrier(FST(free_module k {j:num | j < 2}))
               ==> act t v = v) /\
        OU = {z | z IN continuous_crossed_homomorphisms
                    (galois_group(padic_number_field p,c) h)
                    (krull_topology(padic_number_field p,c) h)
                    (hom_module k (free_module k {j:num | j < 2},
                                   free_module k {j | j < 2}))
                    (hom_module_action (galois_group(padic_number_field p,c) h)
                      (free_module k {j:num | j < 2}) act act) /\
                  (!t. t IN group_carrier(galois_group(padic_number_field p,c)
                      h)
                       ==> ?a. a IN ring_carrier k /\
                               z t u = SND(free_module k {j:num | j < 2}) a u)
                                   /\
                  (!t. t IN group_carrier(galois_group(padic_number_field p,c)
                      h) /\
                       (!y. y IN ring_carrier c /\ g y <= &1
                            ==> g(ring_sub c (t y) y) < &1)
                       ==> (!v. v IN group_carrier(FST(free_module k {j:num | j
                           < 2}))
                                ==> ?a. a IN ring_carrier k /\
                                        z t v = SND(free_module k {j:num | j <
                                            2}) a u) /\
                           z t u = group_id(FST(free_module k {j:num | j <
                               2}))) /\
                  (!t v. t IN group_carrier(galois_group(padic_number_field p,
                      c) h) /\
                         (!y. y IN ring_carrier c /\ g y <= &1
                              ==> g(ring_sub c (t y) y) < &1) /\
                         (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                              ==> t y = y) /\
                         (!b. b IN ring_carrier c /\ g b = &1 /\
                              (!s. s IN
                                  group_carrier(galois_group(padic_number_field
                                      p,c) h) /\
                                   (!y. y IN ring_carrier c /\ g y <= &1
                                        ==> g(ring_sub c (s y) y) < &1)
                                   ==> s(ring_pow c b p) = ring_pow c b p)
                              ==> t b = b) /\
                         v IN group_carrier(FST(free_module k {j:num | j < 2}))
                         ==> z t v = group_id(FST(free_module k {j:num | j <
                             2})))}
        ==> submodule k
              (product_module (group_carrier(galois_group(padic_number_field p,
                  c) h))
                 (\g. hom_module k (free_module k {j:num | j < 2},
                                    free_module k {j | j < 2}))) OU /\
            OU SUBSET continuous_crossed_homomorphisms
                       (galois_group(padic_number_field p,c) h)
                       (krull_topology(padic_number_field p,c) h)
                       (hom_module k (free_module k {j:num | j < 2},
                                      free_module k {j | j < 2}))
                       (hom_module_action (galois_group(padic_number_field p,c)
                           h)
                          (free_module k {j:num | j < 2}) act act) /\
            FINITE OU /\
            module_dimension k
             (subgroup_generated (FST(product_module
                 (group_carrier(galois_group(padic_number_field p,c) h))
                           (\g. hom_module k (free_module k {j:num | j < 2},
                                              free_module k {j | j < 2})))) OU,
              SND(product_module (group_carrier(galois_group(padic_number_field
                  p,c) h))
                    (\g. hom_module k (free_module k {j:num | j < 2},
                                       free_module k {j | j < 2})))) <= 4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ ~(p = 0) /\
    module (k:K ring) (free_module k {j:num | j < 2}) /\
    module k (hom_module k (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) /\
    FINITE(group_carrier(FST(free_module (k:K ring) {j:num | j < 2}))) /\
    profinite_group (galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C))
      (krull_topology(padic_number_field p,c) h) /\
    topological_group (galois_group(padic_number_field p,c) h)
      (krull_topology(padic_number_field p,c) h)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; PRIME_IMP_NZ;
                 MODULE_FREE_MODULE; MODULE_HOM_MODULE; FINITE_FREE_MODULE;
                 FINITE_NUMSEG_LT; TOPOLOGICAL_GROUP_KRULL_TOPOLOGY] THEN
    MATCH_MP_TAC PROFINITE_GALOIS_GROUP THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module k (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
      (krull_topology(padic_number_field p,c) h)
      (hom_module k (free_module (k:K ring) {j:num | j < 2},
                     free_module k {j | j < 2}))
      (hom_module_action (galois_group(padic_number_field p,c) h)
         (free_module k {j:num | j < 2}) act act)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_ADJOINT THEN
    ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit k ((u:num->K) 0) \/ ring_unit k (u 1)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN
    MP_TAC(ISPECL [`k:K ring`; `u:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM DE_MORGAN_THM] THEN STRIP_TAC THEN
    UNDISCH_TAC `~(u = group_id(FST(free_module (k:K ring) {j:num | j < 2})))`
    THEN REWRITE_TAC[] THEN
    REWRITE_TAC[FREE_MODULE_OPERATIONS; FUN_EQ_THM; RESTRICTION; IN_ELIM_THM]
    THEN X_GEN_TAC `i:num` THEN
    UNDISCH_TAC `(u:num->K) IN group_carrier(FST(free_module (k:K ring)
                      {j:num | j < 2}))` THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; EXTENSIONAL] THEN
    ASM_CASES_TAC `i < 2` THEN ASM_SIMP_TAC[IN_ELIM_THM] THEN
    FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP (ARITH_RULE
      `i < 2 ==> i = 0 \/ i = 1`)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `nu = {X | X IN group_carrier(FST(hom_module k
                 (free_module k {j:num | j < 2},free_module k {j | j < 2}))) /\
              X (u:num->K) = group_id(FST(free_module (k:K ring)
                                            {j:num | j < 2})) /\
              (!v. v IN group_carrier(FST(free_module k {j:num | j < 2}))
                   ==> ?a. a IN ring_carrier k /\
                           X v = SND(free_module k {j:num | j < 2}) a u)}` THEN
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `g:C->real`; `k:K ring`; `act:(C->C)->(num->K)->num->K`; `u:num->K`;
    `nu:((num->K)->num->K)->bool`] PADIC_ORDINARY_NILPOTENT_LINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated
      (FST(hom_module (k:K ring) (free_module k {j:num | j < 2},
                                  free_module k {j | j < 2}))) nu) = nu`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MP_TAC(ISPECL [`k:K ring`;
      `FST(hom_module (k:K ring) (free_module k {j:num | j < 2},
                                  free_module k {j | j < 2}))`;
      `SND(hom_module (k:K ring) (free_module k {j:num | j < 2},
                                  free_module k {j | j < 2}))`;
      `nu:((num->K)->num->K)->bool`] SUBMODULE_IMP_SUBGROUP) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `g:C->real`; `k:K ring`;
    `(subgroup_generated (FST(hom_module (k:K ring)
        (free_module k {j:num | j < 2},free_module k {j | j < 2}))) nu,
      SND(hom_module k (free_module k {j:num | j < 2},
                        free_module k {j | j < 2})))`;
    `hom_module_action (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) act act`]
   PADIC_UNIT_ROOT_LINE_COCYCLES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "finZN")
   (CONJUNCTS_THEN2 (LABEL_TAC "cardZN") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `(!x y. x IN group_carrier(FST(free_module (k:K ring) {j:num | j < 2})) /\
           y IN group_carrier(FST(free_module k {j:num | j < 2})) /\
           (?a. a IN ring_carrier k /\
                x = SND(free_module k {j:num | j < 2}) a u) /\
           (?b. b IN ring_carrier k /\
                y = SND(free_module k {j:num | j < 2}) b u)
           ==> ?e. e IN ring_carrier k /\
                   group_mul (FST(free_module k {j:num | j < 2})) x y =
                   SND(free_module k {j:num | j < 2}) e u) /\
    (!x. x IN group_carrier(FST(free_module (k:K ring) {j:num | j < 2})) /\
         (?a. a IN ring_carrier k /\
              x = SND(free_module k {j:num | j < 2}) a u)
         ==> ?e. e IN ring_carrier k /\
                 group_inv (FST(free_module k {j:num | j < 2})) x =
                 SND(free_module k {j:num | j < 2}) e u) /\
    (?e. e IN ring_carrier k /\
         group_id (FST(free_module (k:K ring) {j:num | j < 2})) =
         SND(free_module k {j:num | j < 2}) e u) /\
    (!d x. d IN ring_carrier k /\
           (?a. a IN ring_carrier k /\
                x = SND(free_module (k:K ring) {j:num | j < 2}) a u)
           ==> ?e. e IN ring_carrier k /\
                   SND(free_module k {j:num | j < 2}) d x =
                   SND(free_module k {j:num | j < 2}) e u)`
  (LABEL_TAC "line") THENL
   [MP_TAC(MP (REWRITE_RULE[PAIR] (ISPECL [`k:K ring`;
      `FST(free_module (k:K ring) {j:num | j < 2})`;
      `SND(free_module (k:K ring) {j:num | j < 2})`] MODULE_ADD_SMUL))
      (ASSUME `module (k:K ring) (free_module k {j:num | j < 2})`)) THEN
    MP_TAC(MP (REWRITE_RULE[PAIR] (ISPECL [`k:K ring`;
      `FST(free_module (k:K ring) {j:num | j < 2})`;
      `SND(free_module (k:K ring) {j:num | j < 2})`] MODULE_MUL_SMUL))
      (ASSUME `module (k:K ring) (free_module k {j:num | j < 2})`)) THEN
    MP_TAC(MP (REWRITE_RULE[PAIR] (ISPECL [`k:K ring`;
      `FST(free_module (k:K ring) {j:num | j < 2})`;
      `SND(free_module (k:K ring) {j:num | j < 2})`] MODULE_NEG_SMUL))
      (ASSUME `module (k:K ring) (free_module k {j:num | j < 2})`)) THEN
    MP_TAC(MP (REWRITE_RULE[PAIR] (ISPECL [`k:K ring`;
      `FST(free_module (k:K ring) {j:num | j < 2})`;
      `SND(free_module (k:K ring) {j:num | j < 2})`] MODULE_0_SMUL))
      (ASSUME `module (k:K ring) (free_module k {j:num | j < 2})`)) THEN
    REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN EXISTS_TAC `ring_add k (a:K) b` THEN
      ASM_SIMP_TAC[RING_ADD];
      REPEAT STRIP_TAC THEN EXISTS_TAC `ring_neg k (a:K)` THEN
      ASM_SIMP_TAC[RING_NEG];
      EXISTS_TAC `ring_0(k:K ring)` THEN ASM_SIMP_TAC[RING_0];
      REPEAT STRIP_TAC THEN EXISTS_TAC `ring_mul k (d:K) a` THEN
      ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z z' t v.
       t IN group_carrier(galois_group(padic_number_field p,c)
               (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
       v IN group_carrier(FST(free_module (k:K ring) {j:num | j < 2}))
       ==> group_mul (FST(product_module
             (group_carrier(galois_group(padic_number_field p,c) h))
             (\g. hom_module k (free_module k {j:num | j < 2},
                                free_module k {j | j < 2})))) z z' t v =
           group_mul (FST(free_module k {j:num | j < 2})) (z t v) (z' t v)) /\
    (!z t v.
       t IN group_carrier(galois_group(padic_number_field p,c) h) /\
       v IN group_carrier(FST(free_module (k:K ring) {j:num | j < 2}))
       ==> group_inv (FST(product_module
             (group_carrier(galois_group(padic_number_field p,c) h))
             (\g. hom_module k (free_module k {j:num | j < 2},
                                free_module k {j | j < 2})))) z t v =
           group_inv (FST(free_module k {j:num | j < 2})) (z t v)) /\
    (!t v.
       t IN group_carrier(galois_group(padic_number_field p,c) h) /\
       v IN group_carrier(FST(free_module (k:K ring) {j:num | j < 2}))
       ==> group_id (FST(product_module
             (group_carrier(galois_group(padic_number_field p,c) h))
             (\g. hom_module k (free_module k {j:num | j < 2},
                                free_module k {j | j < 2})))) t v =
           group_id (FST(free_module k {j:num | j < 2}))) /\
    (!a z t v.
       t IN group_carrier(galois_group(padic_number_field p,c) h) /\
       v IN group_carrier(FST(free_module (k:K ring) {j:num | j < 2}))
       ==> SND(product_module
             (group_carrier(galois_group(padic_number_field p,c) h))
             (\g. hom_module k (free_module k {j:num | j < 2},
                                free_module k {j | j < 2}))) a z t v =
           SND(free_module k {j:num | j < 2}) a (z t v))`
  (LABEL_TAC "ev") THENL
   [MP_TAC(MP (ISPECL [`k:K ring`; `free_module (k:K ring) {j:num | j < 2}`;
                   `free_module (k:K ring) {j:num | j < 2}`] HOM_MODULE_GEN)
      (CONJ (ASSUME `module (k:K ring) (free_module k {j:num | j < 2})`)
            (ASSUME `module (k:K ring) (free_module k {j:num | j < 2})`))) THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[product_module; PRODUCT_GROUP; RESTRICTION; HOM_MODULE_INV;
                 HOM_MODULE_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z t v. z IN continuous_crossed_homomorphisms
                 (galois_group(padic_number_field p,c)
                    (h:((num->int->bool)#(num->int->bool)->bool)->C))
                 (krull_topology(padic_number_field p,c) h)
                 (hom_module (k:K ring) (free_module k {j:num | j < 2},
                                         free_module k {j | j < 2}))
                 (hom_module_action (galois_group(padic_number_field p,c) h)
                    (free_module k {j:num | j < 2}) act act) /\
            t IN group_carrier(galois_group(padic_number_field p,c) h) /\
            v IN group_carrier(FST(free_module k {j:num | j < 2}))
            ==> z t v IN group_carrier(FST(free_module k {j:num | j < 2})) /\
                z t IN group_carrier(FST(hom_module k
                  (free_module k {j:num | j < 2},free_module k {j | j < 2})))`
  (LABEL_TAC "zin") THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[continuous_crossed_homomorphisms; crossed_homomorphisms;
                IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(z:(C->C)->(num->K)->num->K) t IN
      group_carrier(FST(hom_module k
        (free_module (k:K ring) {j:num | j < 2},free_module k {j | j < 2})))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
    MP_TAC(MP (ISPECL [`k:K ring`; `free_module (k:K ring) {j:num | j < 2}`;
                   `free_module (k:K ring) {j:num | j < 2}`] HOM_MODULE_GEN)
      (CONJ (ASSUME `module (k:K ring) (free_module k {j:num | j < 2})`)
            (ASSUME `module (k:K ring) (free_module k {j:num | j < 2})`))) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    DISCH_THEN(fun th -> UNDISCH_TAC `(z:(C->C)->(num->K)->num->K) t IN
      group_carrier(FST(hom_module k
        (free_module (k:K ring) {j:num | j < 2},free_module k {j | j < 2})))`
      THEN REWRITE_TAC[th; IN_ELIM_THM]) THEN
    STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule (k:K ring)
      (product_module (group_carrier(galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)))
         (\g. hom_module k (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))
      (continuous_crossed_homomorphisms (galois_group(padic_number_field p,c) h)
         (krull_topology(padic_number_field p,c) h)
         (hom_module k (free_module k {j:num | j < 2},
                        free_module k {j | j < 2}))
         (hom_module_action (galois_group(padic_number_field p,c) h)
            (free_module k {j:num | j < 2}) act act))`
  (LABEL_TAC "subZ1") THENL
   [MATCH_MP_TAC SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS THEN
    ASM_SMT_TAC[discrete_group_module];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `OU SUBSET continuous_crossed_homomorphisms
      (galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))
      (krull_topology(padic_number_field p,c) h)
      (hom_module (k:K ring) (free_module k {j:num | j < 2},
                              free_module k {j | j < 2}))
      (hom_module_action (galois_group(padic_number_field p,c) h)
         (free_module k {j:num | j < 2}) act act)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[] THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule (k:K ring)
      (product_module (group_carrier(galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)))
         (\g. hom_module k (free_module k {j:num | j < 2},
                            free_module k {j | j < 2}))) OU`
  ASSUME_TAC THENL
   [(USE_THEN "subZ1" MP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
  GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[submodule; subgroup_of] THEN STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `OU:((C->C)->(num->K)->num->K)->bool`)) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT CONJ_TAC) THENL
    [(GEN_TAC THEN STRIP_TAC THEN ASM_SMT_TAC[]);
     (ASM_REWRITE_TAC[]);
     (REPEAT STRIP_TAC THEN USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th]) THEN
  USE_THEN "line" (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2));
     (REPEAT STRIP_TAC THEN USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th]) THEN
  USE_THEN "line" (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2));
     (REPEAT STRIP_TAC THEN USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th]));
     (X_GEN_TAC `x:(C->C)->(num->K)->num->K` THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "line" (MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_MESON_TAC[];
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
      USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "line" (MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      ASM_MESON_TAC[];
      USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th]) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:C->C` o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
        can (find_term (fun t -> t = `x:(C->C)->(num->K)->num->K`))
          (concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "group_id")) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[GROUP_INV_ID]];
    MAP_EVERY X_GEN_TAC [`t:C->C`; `v:num->K`] THEN STRIP_TAC THEN
    USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th]) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t:C->C`; `v:num->K`] o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      can (find_term (fun t -> t = `x:(C->C)->(num->K)->num->K`))
        (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GROUP_INV_ID]]);
     (MAP_EVERY X_GEN_TAC [`x:(C->C)->(num->K)->num->K`;
                        `y:(C->C)->(num->K)->num->K`] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "line" (MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_MESON_TAC[];
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
      USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "line" (MATCH_MP_TAC o CONJUNCT1) THEN
      ASM_MESON_TAC[];
      USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th]) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:C->C` o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
        can (find_term (fun t -> t = `x:(C->C)->(num->K)->num->K`))
          (concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "group_id")) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:C->C` o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
        can (find_term (fun t -> t = `y:(C->C)->(num->K)->num->K`))
          (concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "group_id")) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      SIMP_TAC[GROUP_MUL_LID; GROUP_ID]];
    MAP_EVERY X_GEN_TAC [`t:C->C`; `v:num->K`] THEN STRIP_TAC THEN
    USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th]) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t:C->C`; `v:num->K`] o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      can (find_term (fun t -> t = `x:(C->C)->(num->K)->num->K`))
        (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t:C->C`; `v:num->K`] o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      can (find_term (fun t -> t = `y:(C->C)->(num->K)->num->K`))
        (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[GROUP_MUL_LID; GROUP_ID]]);
     (MAP_EVERY X_GEN_TAC [`a:K`; `x:(C->C)->(num->K)->num->K`] THEN
  STRIP_TAC THEN
  MP_TAC(MP (REWRITE_RULE[PAIR] (ISPECL [`k:K ring`;
      `FST(free_module (k:K ring) {j:num | j < 2})`;
      `SND(free_module (k:K ring) {j:num | j < 2})`] MODULE_SMUL_ID))
      (ASSUME `module (k:K ring) (free_module k {j:num | j < 2})`)) THEN
  DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "line" (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_MESON_TAC[];
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
      USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "line" (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
      ASM_MESON_TAC[];
      USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th]) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:C->C` o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
        can (find_term (fun t -> t = `x:(C->C)->(num->K)->num->K`))
          (concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "group_id")) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`t:C->C`; `v:num->K`] THEN STRIP_TAC THEN
    USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th]) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t:C->C`; `v:num->K`] o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      can (find_term (fun t -> t = `x:(C->C)->(num->K)->num->K`))
        (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[]])];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `u:num->K`] FREE_MODULE_2_UNIMODULAR_COMPLEMENT)
      THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->K` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "decomp")))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`]
    PADIC_GALOIS_INERTIA_FROBENIUS_OPEN_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:C->C`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "frob"))) THEN
  ABBREV_TAC
   `ZN = {z | z IN continuous_crossed_homomorphisms
                    (galois_group(padic_number_field p,c)
                       (h:((num->int->bool)#(num->int->bool)->bool)->C))
                    (krull_topology(padic_number_field p,c) h)
                    (subgroup_generated (FST(hom_module (k:K ring)
                       (free_module k {j:num | j < 2},free_module k {j | j <
                           2})))
                       nu,
                     SND(hom_module k (free_module k {j:num | j < 2},
                                       free_module k {j | j < 2})))
                    (hom_module_action (galois_group(padic_number_field p,c) h)
                       (free_module k {j:num | j < 2}) act act) /\
              !t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
                  (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                       ==> g(ring_sub c (t y) y) < &1) /\
                  (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                       ==> t y = y) /\
                  (!b. b IN ring_carrier c /\ g b = &1 /\
                       (!s. s IN group_carrier
                                (galois_group(padic_number_field p,c) h) /\
                            (!y. y IN ring_carrier c /\ g y <= &1
                                 ==> g(ring_sub c (s y) y) < &1)
                            ==> s(ring_pow c b p) = ring_pow c b p)
                       ==> t b = b)
                  ==> z t = group_id(FST(subgroup_generated (FST(hom_module k
                       (free_module k {j:num | j < 2},free_module k {j | j <
                           2})))
                       nu,
                     SND(hom_module k (free_module k {j:num | j < 2},
                                       free_module k {j | j < 2}))))}` THEN
  SUBGOAL_THEN
   `!z. z IN OU /\
        ring_sub k (ring_mul k ((w:num->K) 0) (z (f:C->C) (u:num->K) 1))
                   (ring_mul k (w 1) (z f u 0)) = ring_0 k /\
        ring_sub k (ring_mul k (u 0) (z f w 1))
                   (ring_mul k (u 1) (z f w 0)) = ring_0 k
        ==> z IN ZN`
  (LABEL_TAC "ker") THENL
   [X_GEN_TAC `z:(C->C)->(num->K)->num->K` THEN STRIP_TAC THEN
    UNDISCH_TAC `(z:(C->C)->(num->K)->num->K) IN OU` THEN
  FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `OU:((C->C)->(num->K)->num->K)->bool`)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
   `(z:(C->C)->(num->K)->num->K) f u = group_id(FST(free_module (k:K ring)
      {j:num | j < 2}))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `f:C->C` o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      can (find_term (fun t -> t = `z:(C->C)->(num->K)->num->K`)) (concl th) &&
      not(can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "group_id")) (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:K` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `a = ring_0(k:K ring)` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `ring_sub k (ring_mul k ((w:num->K) 0)
        ((z:(C->C)->(num->K)->num->K) f u 1))
        (ring_mul k (w 1) (z f u 0)) = ring_0 k` THEN
      ASM_REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `u:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
      MP_TAC(ISPECL [`k:K ring`; `w:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`a:K`; `(u:num->K) 0`; `(u:num->K) 1`; `(w:num->K) 0`;
                    `(w:num->K) 1`]
        (RING_RULE `!a u0 u1 w0 w1.
           ring_sub (k:K ring) (ring_mul k u0 w1) (ring_mul k u1 w0) =
           ring_1 k /\
           ring_sub k (ring_mul k w0 (ring_mul k a u1))
                      (ring_mul k w1 (ring_mul k a u0)) = ring_0 k
           ==> a = ring_0 k`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(MP (REWRITE_RULE[PAIR] (ISPECL [`k:K ring`;
      `FST(free_module (k:K ring) {j:num | j < 2})`;
      `SND(free_module (k:K ring) {j:num | j < 2})`] MODULE_0_SMUL))
      (ASSUME `module (k:K ring) (free_module k {j:num | j < 2})`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `(z:(C->C)->(num->K)->num->K) f IN nu`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `nu:((num->K)->num->K)->bool` &&
      (try fst(dest_const(rator(lhand(concl th)))) = "GSPEC"
       with Failure _ -> false))) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    USE_THEN "zin" (MP_TAC o SPECL [`z:(C->C)->(num->K)->num->K`; `f:C->C`;
      `u:num->K`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `?d. d IN ring_carrier k /\
          (z:(C->C)->(num->K)->num->K) f w =
          SND(free_module (k:K ring) {j:num | j < 2}) d u`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; `u:num->K`;
        `(z:(C->C)->(num->K)->num->K) f w`] FREE_MODULE_2_LINE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        USE_THEN "zin" (MP_TAC o SPECL [`z:(C->C)->(num->K)->num->K`;
          `f:C->C`; `w:num->K`]) THEN ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`k:K ring`; `(z:(C->C)->(num->K)->num->K) f w`]
        FREE_MODULE_2_IN_CARRIER) THEN
      ANTS_TAC THENL
       [USE_THEN "zin" (MP_TAC o SPECL [`z:(C->C)->(num->K)->num->K`;
          `f:C->C`; `w:num->K`]) THEN ASM_SIMP_TAC[];
        STRIP_TAC] THEN
      MP_TAC(ISPECL [`k:K ring`; `u:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      UNDISCH_TAC `ring_sub k (ring_mul k ((u:num->K) 0)
        ((z:(C->C)->(num->K)->num->K) f w 1))
        (ring_mul k (u 1) (z f w 0)) = ring_0 k` THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0; RING_MUL];
      ALL_TAC] THEN
    X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
    USE_THEN "decomp" (MP_TAC o SPEC `v:num->K`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:K` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `module_homomorphism (k:K ring)
      (free_module k {j:num | j < 2},free_module k {j | j < 2})
      ((z:(C->C)->(num->K)->num->K) f)`
  MP_TAC THENL
   [MP_TAC(MP (ISPECL [`k:K ring`; `free_module (k:K ring) {j:num | j < 2}`;
                   `free_module (k:K ring) {j:num | j < 2}`] HOM_MODULE_GEN)
      (CONJ (ASSUME `module (k:K ring) (free_module k {j:num | j < 2})`)
            (ASSUME `module (k:K ring) (free_module k {j:num | j < 2})`))) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    DISCH_THEN(fun th -> UNDISCH_TAC `(z:(C->C)->(num->K)->num->K) f IN
      group_carrier(FST(hom_module k
        (free_module (k:K ring) {j:num | j < 2},free_module k {j | j < 2})))`
      THEN REWRITE_TAC[th; IN_ELIM_THM]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP (REWRITE_RULE[PAIR] (ISPECL
     [`k:K ring`; `FST(free_module (k:K ring) {j:num | j < 2})`;
      `SND(free_module (k:K ring) {j:num | j < 2})`;
      `(z:(C->C)->(num->K)->num->K) f`]
     MODULE_HOMOMORPHISM_ENDO_CLAUSES))) THEN
    ABBREV_TAC `s = ring_sub k (ring_mul k ((u:num->K) 0) (v 1))
                              (ring_mul k (u 1) (v 0))` THEN
  SUBGOAL_THEN `(s:K) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    MP_TAC(ISPECL [`k:K ring`; `u:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
    MP_TAC(ISPECL [`k:K ring`; `v:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul k (s:K) d` THEN ASM_SIMP_TAC[RING_MUL] THEN
    SUBGOAL_THEN
   `SND(free_module (k:K ring) {j:num | j < 2}) s w IN
    group_carrier(FST(free_module k {j:num | j < 2})) /\
    SND(free_module (k:K ring) {j:num | j < 2}) e u IN
    group_carrier(FST(free_module k {j:num | j < 2}))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[FREE_MODULE_2_CLOSED]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(MP (REWRITE_RULE[PAIR] (ISPECL [`k:K ring`;
      `FST(free_module (k:K ring) {j:num | j < 2})`;
      `SND(free_module (k:K ring) {j:num | j < 2})`] MODULE_SMUL_ID))
      (ASSUME `module (k:K ring) (free_module k {j:num | j < 2})`)) THEN
  MP_TAC(MP (REWRITE_RULE[PAIR] (ISPECL [`k:K ring`;
      `FST(free_module (k:K ring) {j:num | j < 2})`;
      `SND(free_module (k:K ring) {j:num | j < 2})`] MODULE_MUL_SMUL))
      (ASSUME `module (k:K ring) (free_module k {j:num | j < 2})`)) THEN
  REPEAT DISCH_TAC THEN ASM_SIMP_TAC[GROUP_MUL_RID; FREE_MODULE_2_CLOSED];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C))
        ==> (z:(C->C)->(num->K)->num->K) t IN nu`
  (LABEL_TAC "allnu") THENL
    [SUBGOAL_THEN
   `{t | t IN group_carrier(galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
         (z:(C->C)->(num->K)->num->K) t IN nu} =
    group_carrier(galois_group(padic_number_field p,c) h)`
  MP_TAC THENL
   [(USE_THEN "frob" MATCH_MP_TAC THEN
      SUBGOAL_THEN
   `group_module (k:K ring) (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
      (hom_module k (free_module k {j:num | j < 2},
                     free_module k {j | j < 2}))
      (hom_module_action (galois_group(padic_number_field p,c) h)
         (free_module k {j:num | j < 2}) act act) /\
    (z:(C->C)->(num->K)->num->K) IN crossed_homomorphisms
      (galois_group(padic_number_field p,c) h)
      (hom_module k (free_module k {j:num | j < 2},
                     free_module k {j | j < 2}))
      (hom_module_action (galois_group(padic_number_field p,c) h)
         (free_module k {j:num | j < 2}) act act) /\
    group_id(FST(hom_module k (free_module k {j:num | j < 2},
                              free_module k {j | j < 2}))) IN nu /\
    (!X Y. X IN nu /\ Y IN nu
           ==> group_mul (FST(hom_module k (free_module k {j:num | j < 2},
                                            free_module k {j | j < 2}))) X Y
               IN nu) /\
    (!X. X IN nu
         ==> group_inv (FST(hom_module k (free_module k {j:num | j < 2},
                                          free_module k {j | j < 2}))) X
             IN nu)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(z:(C->C)->(num->K)->num->K) IN
        continuous_crossed_homomorphisms
        (galois_group(padic_number_field p,c)
           (h:((num->int->bool)#(num->int->bool)->bool)->C))
        (krull_topology(padic_number_field p,c) h)
        (hom_module (k:K ring) (free_module k {j:num | j < 2},
                                free_module k {j | j < 2}))
        (hom_module_action (galois_group(padic_number_field p,c) h)
           (free_module k {j:num | j < 2}) act act)` THEN
      SIMP_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`;
      `FST(hom_module (k:K ring) (free_module k {j:num | j < 2},
                                  free_module k {j | j < 2}))`;
      `SND(hom_module (k:K ring) (free_module k {j:num | j < 2},
                                  free_module k {j | j < 2}))`;
      `nu:((num->K)->num->K)->bool`] SUBMODULE_IMP_SUBGROUP) THEN
    ASM_REWRITE_TAC[PAIR] THEN SIMP_TAC[subgroup_of];
    ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [(FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[crossed_homomorphisms;
    IN_ELIM_THM] o check (fun th ->
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "crossed_homomorphisms")) (concl th) &&
    not(can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "continuous_crossed_homomorphisms")) (concl th))))
          THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[] THEN
      CONJ_TAC THENL
   [SIMP_TAC[GROUP_ID] THEN
    MP_TAC(ISPECL [`k:K ring`; `galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
      `hom_module (k:K ring) (free_module k {j:num | j < 2},
                              free_module k {j | j < 2})`;
      `hom_module_action (galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))
         (free_module (k:K ring) {j:num | j < 2}) act act`;
      `z:(C->C)->(num->K)->num->K`] CROSSED_HOMOMORPHISM_ID) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
      CONJ_TAC THENL
       [(X_GEN_TAC `x:C->C` THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
  SUBGOAL_THEN
   `group_mul (FST(hom_module (k:K ring) (free_module k {j:num | j < 2},
                                         free_module k {j | j < 2})))
     ((z:(C->C)->(num->K)->num->K)
       (group_inv (galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)) x))
     (hom_module_action (galois_group(padic_number_field p,c) h)
        (free_module k {j:num | j < 2}) act act
        (group_inv (galois_group(padic_number_field p,c) h) x) (z x)) =
    group_id(FST(hom_module k (free_module k {j:num | j < 2},
                              free_module k {j | j < 2})))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL
     [`group_inv (galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)) x`; `x:C->C`] o
     check (fun th -> is_forall(concl th) &&
       length(fst(strip_forall(concl th))) = 2 &&
       can (find_term (fun t -> t = `z:(C->C)->(num->K)->num->K`))
         (concl th) &&
       can (find_term (fun t -> is_const t &&
         fst(dest_const t) = "group_mul")) (concl th))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[GROUP_MUL_LINV] THEN
    MP_TAC(ISPECL [`k:K ring`; `galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
      `hom_module (k:K ring) (free_module k {j:num | j < 2},
                              free_module k {j | j < 2})`;
      `hom_module_action (galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))
         (free_module (k:K ring) {j:num | j < 2}) act act`;
      `z:(C->C)->(num->K)->num->K`] CROSSED_HOMOMORPHISM_ID) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hom_module_action (galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C))
      (free_module (k:K ring) {j:num | j < 2}) act act
      (group_inv (galois_group(padic_number_field p,c) h) x)
      ((z:(C->C)->(num->K)->num->K) x) IN nu`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 2 &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "hom_module_action")) (concl th) &&
      can (find_term (fun t -> t = `nu:((num->K)->num->K)->bool`))
        (concl th))) THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:(C->C)->(num->K)->num->K)
      (group_inv (galois_group(padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C)) x) =
    group_inv (FST(hom_module (k:K ring) (free_module k {j:num | j < 2},
                                          free_module k {j | j < 2})))
     (hom_module_action (galois_group(padic_number_field p,c) h)
        (free_module k {j:num | j < 2}) act act
        (group_inv (galois_group(padic_number_field p,c) h) x) (z x))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`FST(hom_module (k:K ring) (free_module k {j:num | j < 2},
                                  free_module k {j | j < 2}))`;
      `hom_module_action (galois_group(padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C))
        (free_module (k:K ring) {j:num | j < 2}) act act
        (group_inv (galois_group(padic_number_field p,c) h) x)
        ((z:(C->C)->(num->K)->num->K) x)`;
      `(z:(C->C)->(num->K)->num->K)
        (group_inv (galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C)) x)`]
     GROUP_RINV_EQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV] THEN ASM SET_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[]]);
        (MAP_EVERY X_GEN_TAC [`x:C->C`; `y:C->C`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:C->C`; `y:C->C`] o
     check (fun th -> is_forall(concl th) &&
       length(fst(strip_forall(concl th))) = 2 &&
       can (find_term (fun t -> t = `z:(C->C)->(num->K)->num->K`))
         (concl th) &&
       can (find_term (fun t -> is_const t &&
         fst(dest_const t) = "group_mul")) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
    length(fst(strip_forall(concl th))) = 2 &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "group_mul")) (concl th) &&
    can (find_term (fun t -> t = `nu:((num->K)->num->K)->bool`))
      (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
    length(fst(strip_forall(concl th))) = 2 &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "hom_module_action")) (concl th) &&
    can (find_term (fun t -> t = `nu:((num->K)->num->K)->bool`))
      (concl th))) THEN
  ASM_REWRITE_TAC[])]);
        (ALL_TAC THEN
  GEN_REWRITE_TAC I [OPEN_IN_SUBOPEN] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `t:C->C` THEN
  STRIP_TAC THEN
  UNDISCH_TAC `(z:(C->C)->(num->K)->num->K) IN
        continuous_crossed_homomorphisms
        (galois_group(padic_number_field p,c)
           (h:((num->int->bool)#(num->int->bool)->bool)->C))
        (krull_topology(padic_number_field p,c) h)
        (hom_module (k:K ring) (free_module k {j:num | j < 2},
                                free_module k {j | j < 2}))
        (hom_module_action (galois_group(padic_number_field p,c) h)
           (free_module k {j:num | j < 2}) act act)` THEN
  MP_TAC(ISPECL [`galois_group(padic_number_field p,c)
           (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
    `krull_topology(padic_number_field p,c)
           (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
    `hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})`;
    `hom_module_action (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) act act`;
    `z:(C->C)->(num->K)->num->K`] IN_CONTINUOUS_CROSSED_HOMOMORPHISMS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `t:C->C` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:(C->C)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "const")))) THEN
  EXISTS_TAC `v:(C->C)->bool` THEN ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
      `v:(C->C)->bool`] OPEN_IN_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT1(GEN_REWRITE_RULE I
      [topological_group] th)]) o check
      (fun th -> is_binary "topological_group" (concl th))) THEN
    ASM SET_TAC[];
    USE_THEN "const" (MP_TAC o SPEC `s:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[]]);
        (X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    rand(concl th) = `nu:((num->K)->num->K)->bool` &&
    (try fst(dest_const(rator(lhand(concl th)))) = "GSPEC"
     with Failure _ -> false))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  USE_THEN "zin" (MP_TAC o SPECL [`z:(C->C)->(num->K)->num->K`; `t:C->C`;
    `u:num->K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:C->C` o check (fun th ->
    is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
    can (find_term (fun t -> t = `z:(C->C)->(num->K)->num->K`)) (concl th) &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "group_id")) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
        (REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[])]);
            REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]];
     ALL_TAC] THEN
    EXPAND_TAC "ZN" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [UNDISCH_TAC `(z:(C->C)->(num->K)->num->K) IN
        continuous_crossed_homomorphisms
        (galois_group(padic_number_field p,c)
           (h:((num->int->bool)#(num->int->bool)->bool)->C))
        (krull_topology(padic_number_field p,c) h)
        (hom_module (k:K ring) (free_module k {j:num | j < 2},
                                free_module k {j | j < 2}))
        (hom_module_action (galois_group(padic_number_field p,c) h)
           (free_module k {j:num | j < 2}) act act)` THEN
    MP_TAC(ISPECL [`galois_group(padic_number_field p,c)
           (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
      `krull_topology(padic_number_field p,c)
           (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
      `hom_module (k:K ring) (free_module k {j:num | j < 2},
                              free_module k {j | j < 2})`;
      `hom_module_action (galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))
         (free_module (k:K ring) {j:num | j < 2}) act act`;
      `z:(C->C)->(num->K)->num->K`] IN_CONTINUOUS_CROSSED_HOMOMORPHISMS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`galois_group(padic_number_field p,c)
           (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
      `krull_topology(padic_number_field p,c)
           (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
      `(subgroup_generated (FST(hom_module (k:K ring)
          (free_module k {j:num | j < 2},free_module k {j | j < 2}))) nu,
        SND(hom_module k (free_module k {j:num | j < 2},
                          free_module k {j | j < 2})))`;
      `hom_module_action (galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))
         (free_module (k:K ring) {j:num | j < 2}) act act`;
      `z:(C->C)->(num->K)->num->K`] IN_CONTINUOUS_CROSSED_HOMOMORPHISMS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
                CONJUNCT2(CONJUNCT2(CONJUNCT2 SUBGROUP_GENERATED))] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    (X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBGROUP_GENERATED); HOM_MODULE_ID] THEN
  USE_THEN "zin" (MP_TAC o SPECL [`z:(C->C)->(num->K)->num->K`; `t:C->C`;
    `u:num->K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(MP (ISPECL [`k:K ring`; `free_module (k:K ring) {j:num | j < 2}`;
                   `free_module (k:K ring) {j:num | j < 2}`] HOM_MODULE_GEN)
      (CONJ (ASSUME `module (k:K ring) (free_module k {j:num | j < 2})`)
            (ASSUME `module (k:K ring) (free_module k {j:num | j < 2})`))) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(fun th -> UNDISCH_TAC `(z:(C->C)->(num->K)->num->K) t IN
      group_carrier(FST(hom_module k
        (free_module (k:K ring) {j:num | j < 2},free_module k {j | j < 2})))`
      THEN REWRITE_TAC[th; IN_ELIM_THM]) THEN
  REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:num->K` THEN
  REWRITE_TAC[RESTRICTION] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`t:C->C`; `x:num->K`] o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      can (find_term (fun t -> t = `z:(C->C)->(num->K)->num->K`))
        (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "ARB")) (concl th))) THEN
    ASM_REWRITE_TAC[]])];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `OU:((C->C)->(num->K)->num->K)->bool`)) THEN
  SUBGOAL_THEN `(OU:((C->C)->(num->K)->num->K)->bool) subgroup_of
      FST(product_module (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `FST(product_module
       (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))`; `SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))`;
                                `OU:((C->C)->(num->K)->num->K)->bool`]
      SUBMODULE_IMP_SUBGROUP) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated (FST(product_module
      (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) OU) = OU` ASSUME_TAC
                                THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:num->K i. x IN group_carrier(FST(free_module (k:K ring) {j:num | j <
       2})) /\ i < 2
                 ==> x i IN ring_carrier k`
  (LABEL_TAC "entry") THENL
   [REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN group_carrier(FST(free_module (k:K ring) {j:num | j < 2}))
        ==> !z:(C->C)->(num->K)->num->K. z IN OU ==> z (f:C->C) b IN
            group_carrier(FST(free_module (k:K ring) {j:num | j < 2}))`
  (LABEL_TAC "zb") THENL
   [X_GEN_TAC `b:num->K` THEN DISCH_TAC THEN
    X_GEN_TAC `z:(C->C)->(num->K)->num->K` THEN DISCH_TAC THEN
    USE_THEN "zin" (MP_TAC o SPECL [`z:(C->C)->(num->K)->num->K`; `f:C->C`;
        `b:num->K`]) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      is_binary "SUBSET" (concl th) && lhand(concl th) =
          `OU:((C->C)->(num->K)->num->K)->bool`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN group_carrier(FST(free_module (k:K ring) {j:num | j < 2})) /\ b
       IN group_carrier(FST(free_module (k:K ring) {j:num | j < 2}))
          ==> group_homomorphism (subgroup_generated (FST(product_module
              (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) OU,
                                ring_additive_group k)
               (\z:(C->C)->(num->K)->num->K. ring_sub k (ring_mul k (a 0) (z f
                   b 1))
                                (ring_mul k (a 1) (z f b 0)))`
  (LABEL_TAC "dethom") THENL
   [MAP_EVERY X_GEN_TAC [`a:num->K`; `b:num->K`] THEN STRIP_TAC THEN
    USE_THEN "zb" (MP_TAC o SPEC `b:num->K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "zbb")] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                RING_ADDITIVE_GROUP] THEN
    ASM_REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 SUBGROUP_GENERATED))] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `z:(C->C)->(num->K)->num->K` THEN DISCH_TAC THEN
      USE_THEN "zbb" (MP_TAC o SPEC `z:(C->C)->(num->K)->num->K`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      MATCH_MP_TAC RING_SUB THEN CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN
      CONJ_TAC THEN USE_THEN "entry" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ARITH];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`z:(C->C)->(num->K)->num->K`;
        `z':(C->C)->(num->K)->num->K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (FST(product_module
         (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) z z' f b =
      group_mul (FST(free_module (k:K ring) {j:num | j < 2}))
          ((z:(C->C)->(num->K)->num->K) f b) (z' f b)`
    SUBST1_TAC THENL
     [USE_THEN "ev" (MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FREE_MODULE_OPERATIONS; RESTRICTION; IN_ELIM_THM; ARITH] THEN
    USE_THEN "zbb" (MP_TAC o SPEC `z:(C->C)->(num->K)->num->K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "zbb" (MP_TAC o SPEC `z':(C->C)->(num->K)->num->K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub (r:K ring) (ring_mul r a0 (ring_add r x1 y1))
        (ring_mul r a1 (ring_add r x0 y0)) =
      ring_add r (ring_sub r (ring_mul r a0 x1) (ring_mul r a1 x0))
        (ring_sub r (ring_mul r a0 y1) (ring_mul r a1 y0))`) THEN
    REPEAT CONJ_TAC THEN USE_THEN "entry" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism (subgroup_generated (FST(product_module
      (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) OU,prod_group
                                (ring_additive_group (k:K ring))
                                    (ring_additive_group k))
                                        (\z:(C->C)->(num->K)->num->K.
       ring_sub k (ring_mul k ((w:num->K) 0) (z (f:C->C) (u:num->K) 1))
         (ring_mul k (w 1) (z f u 0)),
       ring_sub k (ring_mul k (u 0) (z f w 1)) (ring_mul k (u 1) (z f w
           0)))` (LABEL_TAC "hom") THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM_PAIRED] THEN CONJ_TAC THEN
    USE_THEN "dethom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_kernel (subgroup_generated (FST(product_module
      (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) OU,prod_group
                                (ring_additive_group (k:K ring))
                                    (ring_additive_group k))
                                        (\z:(C->C)->(num->K)->num->K.
       ring_sub k (ring_mul k ((w:num->K) 0) (z (f:C->C) (u:num->K) 1))
         (ring_mul k (w 1) (z f u 0)),
       ring_sub k (ring_mul k (u 0) (z f w 1)) (ring_mul k (u 1) (z f w 0)))
           SUBSET ZN` ASSUME_TAC THENL
   [REWRITE_TAC[group_kernel; SUBSET; IN_ELIM_THM; PROD_GROUP;
                RING_ADDITIVE_GROUP; PAIR_EQ] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:(C->C)->(num->K)->num->K` THEN
        STRIP_TAC THEN
    USE_THEN "ker" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_image (subgroup_generated (FST(product_module
       (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) OU,prod_group
                                (ring_additive_group (k:K ring))
                                    (ring_additive_group k))
                                        (\z:(C->C)->(num->K)->num->K.
       ring_sub k (ring_mul k ((w:num->K) 0) (z (f:C->C) (u:num->K) 1))
         (ring_mul k (w 1) (z f u 0)),
       ring_sub k (ring_mul k (u 0) (z f w 1)) (ring_mul k (u 1) (z f w 0)))
           SUBSET
    ring_carrier k CROSS ring_carrier k`
  ASSUME_TAC THENL
   [USE_THEN "hom" (MP_TAC o CONJUNCT1 o REWRITE_RULE[group_homomorphism]) THEN
    REWRITE_TAC[group_image; PROD_GROUP; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= CARD(ring_carrier(k:K ring))` ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `CARD{ring_0 k:K, ring_1 k}` THEN CONJ_TAC THENL
     [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY] THEN
      ASM_SMT_TAC[FIELD_NONTRIVIAL; ARITH_RULE `2 <= SUC(SUC 0)`];
      MATCH_MP_TAC CARD_SUBSET THEN
      ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1]];
    ALL_TAC] THEN
  USE_THEN "hom" (MP_TAC o MATCH_MP CARD_EQ_GROUP_IMAGE_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE(group_image (subgroup_generated (FST(product_module
       (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) OU,prod_group
                                (ring_additive_group (k:K ring))
                                    (ring_additive_group k))
                                        (\z:(C->C)->(num->K)->num->K.
       ring_sub k (ring_mul k ((w:num->K) 0) (z (f:C->C) (u:num->K) 1))
         (ring_mul k (w 1) (z f u 0)),
       ring_sub k (ring_mul k (u 0) (z f w 1)) (ring_mul k (u 1) (z f w 0)))) /\
    CARD(group_image (subgroup_generated (FST(product_module
        (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) OU,prod_group
                                (ring_additive_group (k:K ring))
                                    (ring_additive_group k))
                                        (\z:(C->C)->(num->K)->num->K.
       ring_sub k (ring_mul k ((w:num->K) 0) (z (f:C->C) (u:num->K) 1))
         (ring_mul k (w 1) (z f u 0)),
       ring_sub k (ring_mul k (u 0) (z f w 1)) (ring_mul k (u 1) (z f w 0))))
           <= CARD(ring_carrier(k:K ring)) EXP 2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `ring_carrier(k:K ring) CROSS ring_carrier k` THEN
      ASM_REWRITE_TAC[FINITE_CROSS_EQ];
      TRANS_TAC LE_TRANS `CARD(ring_carrier(k:K ring) CROSS ring_carrier
          k)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[FINITE_CROSS_EQ];
        ASM_SIMP_TAC[CARD_CROSS; EXP_2; LE_REFL]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_kernel (subgroup_generated (FST(product_module
       (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) OU,prod_group
                                (ring_additive_group (k:K ring))
                                    (ring_additive_group k))
                                        (\z:(C->C)->(num->K)->num->K.
       ring_sub k (ring_mul k ((w:num->K) 0) (z (f:C->C) (u:num->K) 1))
         (ring_mul k (w 1) (z f u 0)),
       ring_sub k (ring_mul k (u 0) (z f w 1)) (ring_mul k (u 1) (z f w 0)))) /\
    CARD(group_kernel (subgroup_generated (FST(product_module
        (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) OU,prod_group
                                (ring_additive_group (k:K ring))
                                    (ring_additive_group k))
                                        (\z:(C->C)->(num->K)->num->K.
       ring_sub k (ring_mul k ((w:num->K) 0) (z (f:C->C) (u:num->K) 1))
         (ring_mul k (w 1) (z f u 0)),
       ring_sub k (ring_mul k (u 0) (z f w 1)) (ring_mul k (u 1) (z f w 0))))
           <= CARD(ring_carrier(k:K ring)) EXP 2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `ZN:((C->C)->(num->K)->num->K)->bool` THEN ASM_REWRITE_TAC[];
      TRANS_TAC LE_TRANS `CARD(ZN:((C->C)->(num->K)->num->K)->bool)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(OU:((C->C)->(num->K)->num->K)->bool) /\ CARD OU <=
       CARD(ring_carrier(k:K ring)) EXP 4`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP CARD_FINITE_CONG o check (fun th ->
      is_binary "=_c" (concl th))) THEN
    ASM_SIMP_TAC[CARD_MUL_FINITE] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP
      (ONCE_REWRITE_RULE[IMP_CONJ_ALT] CARD_EQ_CARD_IMP) o check (fun th ->
      is_binary "=_c" (concl th))) THEN
    ASM_SIMP_TAC[CARD_MUL_C] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ARITH_RULE `4 = 2 + 2`; EXP_ADD] THEN
    MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `module (k:K ring) (subgroup_generated (FST(product_module
      (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) OU,SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2}))))` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR] THEN
    MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_dimension k (subgroup_generated (FST(product_module
       (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) OU,SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) <= 4 <=>
    CARD(ring_carrier(k:K ring)) EXP module_dimension k (subgroup_generated
        (FST(product_module (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) OU,SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) <=
    CARD(ring_carrier k) EXP 4`
  SUBST1_TAC THENL
   [REWRITE_TAC[LE_EXP] THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= n ==> ~(n = 0) /\ ~(n = 1)`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `(subgroup_generated (FST(product_module
      (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) OU,SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2}))))`]
                                CARD_MODULE_DIMENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE
       THEN
    ASM_REWRITE_TAC[FST];
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[FST]);;

let PADIC_ORDINARY_UNIT_CLASSES_BOUND = prove
 (`!p (c:C ring) h g (k:K ring) act u.
        prime p /\ ~(p = 2) /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        discrete_group_module k (galois_group(padic_number_field p,c) h)
          (krull_topology(padic_number_field p,c) h)
          (free_module k {j:num | j < 2}) act /\
        u IN group_carrier(FST(free_module k {j:num | j < 2})) /\
        ~(u = group_id(FST(free_module k {j:num | j < 2}))) /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> ?a. a IN ring_carrier k /\
                     act t u = SND(free_module k {j:num | j < 2}) a u) /\
        (!t v. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               v IN group_carrier(FST(free_module k {j:num | j < 2}))
               ==> ?a. a IN ring_carrier k /\
                       act t v =
                       group_mul (FST(free_module k {j:num | j < 2})) v
                         (SND(free_module k {j:num | j < 2}) a u)) /\
        (!t n. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                    ==> t y = ring_pow c y n)
               ==> act t u =
                   SND(free_module k {j:num | j < 2}) (ring_of_num k n) u) /\
        (!t v. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                    ==> t y = y) /\
               (!b. b IN ring_carrier c /\ g b = &1 /\
                    (!s. s IN group_carrier(galois_group(padic_number_field p,
                        c) h) /\
                         (!y. y IN ring_carrier c /\ g y <= &1
                              ==> g(ring_sub c (s y) y) < &1)
                         ==> s(ring_pow c b p) = ring_pow c b p)
                    ==> t b = b) /\
               v IN group_carrier(FST(free_module k {j:num | j < 2}))
               ==> act t v = v)
        ==> FINITE(module_span k
                (group_continuous_cohomology
                   (galois_group(padic_number_field p,c) h)
                   (krull_topology(padic_number_field p,c) h)
                   (hom_module k (free_module k {j:num | j < 2},
                                 free_module k {j | j < 2}))
                   (hom_module_action (galois_group(padic_number_field p,c) h)
                      (free_module k {j:num | j < 2}) act act) 1)
                {right_coset
                   (subgroup_generated
                     (FST(group_cochains (galois_group(padic_number_field p,c)
                         h)
                           (hom_module k (free_module k {j:num | j < 2},
                                         free_module k {j | j < 2})) 1))
                     (group_continuous_cocycles
                         (galois_group(padic_number_field p,c) h)
                       (krull_topology(padic_number_field p,c) h)
                       (hom_module k (free_module k {j:num | j < 2},
                                     free_module k {j | j < 2}))
                       (hom_module_action (galois_group(padic_number_field p,c)
                           h)
                          (free_module k {j:num | j < 2}) act act) 1))
                   (group_continuous_coboundaries
                       (galois_group(padic_number_field p,c) h)
                     (krull_topology(padic_number_field p,c) h)
                     (hom_module k (free_module k {j:num | j < 2},
                                   free_module k {j | j < 2}))
                     (hom_module_action (galois_group(padic_number_field p,c) h)
                        (free_module k {j:num | j < 2}) act act) 1)
                   (RESTRICTION (group_tuples (galois_group(padic_number_field
                       p,c) h) 1)
                     (\t. z(t 0))) | z |
                 z IN continuous_crossed_homomorphisms
                        (galois_group(padic_number_field p,c) h)
                        (krull_topology(padic_number_field p,c) h)
                        (hom_module k (free_module k {j:num | j < 2},
                                       free_module k {j | j < 2}))
                        (hom_module_action (galois_group(padic_number_field p,
                            c) h)
                          (free_module k {j:num | j < 2}) act act) /\
                      (!t. t IN group_carrier(galois_group(padic_number_field p,
                          c) h)
                           ==> ?a. a IN ring_carrier k /\
                                   z t u = SND(free_module k {j:num | j < 2}) a
                                       u) /\
                      (!t. t IN group_carrier(galois_group(padic_number_field p,
                          c) h) /\
                           (!y. y IN ring_carrier c /\ g y <= &1
                                ==> g(ring_sub c (t y) y) < &1)
                           ==> (!v. v IN group_carrier(FST(free_module k {j:num
                               | j < 2}))
                                    ==> ?a. a IN ring_carrier k /\
                                            z t v = SND(free_module k {j:num |
                                                j < 2}) a u) /\
                               z t u = group_id(FST(free_module k {j:num | j <
                                   2}))) /\
                      (!t v. t IN group_carrier(galois_group(padic_number_field
                          p,c) h) /\
                             (!y. y IN ring_carrier c /\ g y <= &1
                                  ==> g(ring_sub c (t y) y) < &1) /\
                             (!y. y IN ring_carrier c /\ ring_pow c y p =
                                 ring_1 c
                                  ==> t y = y) /\
                             (!b. b IN ring_carrier c /\ g b = &1 /\
                                  (!s. s IN
                                  group_carrier(galois_group(padic_number_field
                                      p,c) h) /\
                                       (!y. y IN ring_carrier c /\ g y <= &1
                                            ==> g(ring_sub c (s y) y) < &1)
                                       ==> s(ring_pow c b p) = ring_pow c b p)
                                  ==> t b = b) /\
                             v IN group_carrier(FST(free_module k {j:num | j <
                                 2}))
                             ==> z t v = group_id(FST(free_module k {j:num | j
                                 < 2})))}) /\
            module_dimension k
             (subgroup_generated (FST(group_continuous_cohomology
                           (galois_group(padic_number_field p,c) h)
                           (krull_topology(padic_number_field p,c) h)
                           (hom_module k (free_module k {j:num | j < 2},
                                         free_module k {j | j < 2}))
                           (hom_module_action (galois_group(padic_number_field
                               p,c) h)
                              (free_module k {j:num | j < 2}) act act) 1))
               (module_span k
                 (group_continuous_cohomology
                    (galois_group(padic_number_field p,c) h)
                    (krull_topology(padic_number_field p,c) h)
                    (hom_module k (free_module k {j:num | j < 2},
                                  free_module k {j | j < 2}))
                    (hom_module_action (galois_group(padic_number_field p,c) h)
                       (free_module k {j:num | j < 2}) act act) 1)
                 {right_coset
                    (subgroup_generated
                      (FST(group_cochains (galois_group(padic_number_field p,c)
                          h)
                            (hom_module k (free_module k {j:num | j < 2},
                                          free_module k {j | j < 2})) 1))
                      (group_continuous_cocycles
                          (galois_group(padic_number_field p,c) h)
                        (krull_topology(padic_number_field p,c) h)
                        (hom_module k (free_module k {j:num | j < 2},
                                      free_module k {j | j < 2}))
                        (hom_module_action (galois_group(padic_number_field p,
                            c) h)
                           (free_module k {j:num | j < 2}) act act) 1))
                    (group_continuous_coboundaries
                        (galois_group(padic_number_field p,c) h)
                      (krull_topology(padic_number_field p,c) h)
                      (hom_module k (free_module k {j:num | j < 2},
                                    free_module k {j | j < 2}))
                      (hom_module_action (galois_group(padic_number_field p,c)
                          h)
                         (free_module k {j:num | j < 2}) act act) 1)
                    (RESTRICTION (group_tuples (galois_group(padic_number_field
                        p,c) h) 1)
                      (\t. z(t 0))) | z |
                  z IN continuous_crossed_homomorphisms
                         (galois_group(padic_number_field p,c) h)
                         (krull_topology(padic_number_field p,c) h)
                         (hom_module k (free_module k {j:num | j < 2},
                                        free_module k {j | j < 2}))
                         (hom_module_action (galois_group(padic_number_field p,
                             c) h)
                           (free_module k {j:num | j < 2}) act act) /\
                       (!t. t IN group_carrier(galois_group(padic_number_field
                           p,c) h)
                            ==> ?a. a IN ring_carrier k /\
                                    z t u = SND(free_module k {j:num | j < 2})
                                        a u) /\
                       (!t. t IN group_carrier(galois_group(padic_number_field
                           p,c) h) /\
                            (!y. y IN ring_carrier c /\ g y <= &1
                                 ==> g(ring_sub c (t y) y) < &1)
                            ==> (!v. v IN group_carrier(FST(free_module k
                                {j:num | j < 2}))
                                     ==> ?a. a IN ring_carrier k /\
                                             z t v = SND(free_module k {j:num |
                                                 j < 2}) a u) /\
                                z t u = group_id(FST(free_module k {j:num | j <
                                    2}))) /\
                       (!t v. t IN
                           group_carrier(galois_group(padic_number_field p,c)
                               h) /\
                              (!y. y IN ring_carrier c /\ g y <= &1
                                   ==> g(ring_sub c (t y) y) < &1) /\
                              (!y. y IN ring_carrier c /\ ring_pow c y p =
                                  ring_1 c
                                   ==> t y = y) /\
                              (!b. b IN ring_carrier c /\ g b = &1 /\
                                   (!s. s IN
                                  group_carrier(galois_group(padic_number_field
                                      p,c) h) /\
                                        (!y. y IN ring_carrier c /\ g y <= &1
                                             ==> g(ring_sub c (s y) y) < &1)
                                        ==> s(ring_pow c b p) = ring_pow c b p)
                                   ==> t b = b) /\
                              v IN group_carrier(FST(free_module k {j:num | j <
                                  2}))
                              ==> z t v = group_id(FST(free_module k {j:num | j
                                  < 2})))}),
              SND(group_continuous_cohomology
                    (galois_group(padic_number_field p,c) h)
                    (krull_topology(padic_number_field p,c) h)
                    (hom_module k (free_module k {j:num | j < 2},
                                  free_module k {j | j < 2}))
                    (hom_module_action (galois_group(padic_number_field p,c) h)
                       (free_module k {j:num | j < 2}) act act) 1)) <=
            module_dimension k
             (group_continuous_cohomology
                (galois_group(padic_number_field p,c) h)
                (krull_topology(padic_number_field p,c) h)
                (hom_module k (free_module k {j:num | j < 2},
                              free_module k {j | j < 2}))
                (hom_module_action (galois_group(padic_number_field p,c) h)
                   (free_module k {j:num | j < 2}) act act) 0) + 1`,
  let hmg = MP (ISPECL [`k:K ring`; `free_module (k:K ring) {j:num | j < 2}`;
                        `free_module (k:K ring) {j:num | j < 2}`]
                            HOM_MODULE_GEN)
    (CONJ (ISPECL [`k:K ring`; `{j:num | j < 2}`] MODULE_FREE_MODULE)
          (ISPECL [`k:K ring`; `{j:num | j < 2}`] MODULE_FREE_MODULE))
  and v0 = MP (REWRITE_RULE[PAIR] (ISPECL [`k:K ring`;
      `FST(free_module (k:K ring) {j:num | j < 2})`;
      `SND(free_module (k:K ring) {j:num | j < 2})`] MODULE_0_SMUL))
    (ISPECL [`k:K ring`; `{j:num | j < 2}`] MODULE_FREE_MODULE) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `OU = {z:(C->C)->(num->K)->num->K | z IN
      continuous_crossed_homomorphisms
       (galois_group(padic_number_field p,c) h)
       (krull_topology(padic_number_field p,c) h)
       (hom_module k (free_module k {j:num | j < 2},
                      free_module k {j | j < 2}))
       (hom_module_action (galois_group(padic_number_field p,c) h)
         (free_module k {j:num | j < 2}) act act) /\
     (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
          ==> ?a. a IN ring_carrier k /\
                  z t u = SND(free_module k {j:num | j < 2}) a u) /\
     (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
          (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
               ==> g(ring_sub c (t y) y) < &1)
          ==> (!v. v IN group_carrier(FST(free_module k {j:num | j < 2}))
                   ==> ?a. a IN ring_carrier k /\
                           z t v = SND(free_module k {j:num | j < 2}) a u) /\
              z t u = group_id(FST(free_module k {j:num | j < 2}))) /\
     (!t v. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
            (!y. y IN ring_carrier c /\ g y <= &1
                 ==> g(ring_sub c (t y) y) < &1) /\
            (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
                 ==> t y = y) /\
            (!b. b IN ring_carrier c /\ g b = &1 /\
                 (!s. s IN group_carrier(galois_group(padic_number_field p,c)
                     h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (s y) y) < &1)
                      ==> s(ring_pow c b p) = ring_pow c b p)
                 ==> t b = b) /\
            v IN group_carrier(FST(free_module k {j:num | j < 2}))
            ==> z t v = group_id(FST(free_module k {j:num | j < 2})))}` THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`; `k:K ring`;
                 `act:(C->C)->(num->K)->num->K`; `u:num->K`;
                     `OU:((C->C)->(num->K)->num->K)->bool`]
    PADIC_ORDINARY_UNIT_COCYCLES_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[REWRITE_RULE[EXTENSION; IN_ELIM_THM] th]) o
    check (fun th -> is_eq(concl th) && rand(concl th) =
        `OU:((C->C)->(num->K)->num->K)->bool`)) THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ ~(p = 0) /\
    module (k:K ring) (free_module k {j:num | j < 2}) /\
    module k (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) /\
    module k (product_module (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2}))) /\
    FINITE(group_carrier(FST(free_module (k:K ring) {j:num | j < 2}))) /\
    profinite_group (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
    topological_group (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; PRIME_IMP_NZ;
                 MODULE_FREE_MODULE; MODULE_HOM_MODULE; FINITE_FREE_MODULE;
                 FINITE_NUMSEG_LT; TOPOLOGICAL_GROUP_KRULL_TOPOLOGY] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN
      SIMP_TAC[MODULE_HOM_MODULE; MODULE_FREE_MODULE];
      MATCH_MP_TAC PROFINITE_GALOIS_GROUP THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `discrete_group_module k (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DISCRETE_GROUP_MODULE_ADJOINT THEN
    ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit k ((u:num->K) 0) \/ ring_unit k (u 1)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN
    MP_TAC(ISPECL [`k:K ring`; `u:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM DE_MORGAN_THM] THEN STRIP_TAC THEN
    UNDISCH_TAC `~(u = group_id(FST(free_module (k:K ring) {j:num | j < 2})))`
    THEN REWRITE_TAC[] THEN
    REWRITE_TAC[FREE_MODULE_OPERATIONS; FUN_EQ_THM; RESTRICTION; IN_ELIM_THM]
    THEN X_GEN_TAC `i:num` THEN
    UNDISCH_TAC `(u:num->K) IN group_carrier(FST(free_module (k:K ring)
                      {j:num | j < 2}))` THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; EXTENSIONAL] THEN
    ASM_CASES_TAC `i < 2` THEN ASM_SIMP_TAC[IN_ELIM_THM] THEN
    FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP (ARITH_RULE
      `i < 2 ==> i = 0 \/ i = 1`)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `u:num->K`] FREE_MODULE_2_UNIMODULAR_COMPLEMENT)
      THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->K` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "decomp")))) THEN
  MP_TAC(ISPECL [`k:K ring`; `galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
           `krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`; `hom_module (k:K
           ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})`; `hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act`; `OU:((C->C)->(num->K)->num->K)->bool`]
    GROUP_CONTINUOUS_COHOMOLOGY_1_SUBMODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `module (k:K ring) (group_continuous_cohomology
      (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let t = find_term (fun t -> is_comb t &&
      (try fst(dest_const(repeat rator t)) = "module_span"
       with Failure _ -> false)) w in
    SUBGOAL_THEN (mk_eq(t,rand t)) SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; rand(rator t); rand t] MODULE_SPAN_EQ_SELF)
         THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  MP_TAC(ISPECL [`k:K ring`; `u:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `w:num->K`] FREE_MODULE_2_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `X1 = RESTRICTION (group_carrier(FST(free_module (k:K ring) {i:num
      | i < 2})))
      (\v. group_mul (FST(free_module k {i | i < 2}))
             (SND(free_module k {i | i < 2}) (ring_0 k) v)
             (SND(free_module k {i | i < 2})
               (ring_add k (ring_mul k ((w:num->K) 1) (v 0))
                           (ring_mul k (ring_neg k (w 0)) (v 1))) w))` THEN
  MP_TAC(ISPECL [`k:K ring`; `ring_0(k:K ring)`; `(w:num->K) 1`;
                 `ring_neg k ((w:num->K) 0)`; `w:num->K`]
    FREE_MODULE_2_HOMOMORPHISM_SCALAR_RANK_ONE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_0; RING_NEG]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `(X1:(num->K)->num->K) u = w` ASSUME_TAC THENL
   [EXPAND_TAC "X1" THEN REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `k:K ring` FREE_MODULE_2_EQ) o
      snd) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC; DISCH_THEN
                    SUBST1_TAC] THEN
    REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
    UNDISCH_TAC
     `ring_sub k (ring_mul k ((u:num->K) 0) ((w:num->K) 1))
                 (ring_mul k (u 1) (w 0)) = ring_1 k` THEN
    RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_module k (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `discrete_group_module k (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act)` THEN
    SIMP_TAC[discrete_group_module];
    ALL_TAC] THEN
  ABBREV_TAC `D = \X:(num->K)->num->K. RESTRICTION
      (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
       (\g. group_mul (FST(hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2}))) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act g X)
              (group_inv (FST(hom_module (k:K ring) (free_module k {j:num | j <
                  2},
                            free_module k {j | j < 2}))) X))` THEN
  SUBGOAL_THEN
   `module_homomorphism k (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2}),product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))
      (D:((num->K)->num->K)->(C->C)->(num->K)->num->K)`
  ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_PRINCIPAL_CROSSED THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `principal_crossed_homomorphisms (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) = IMAGE (D:((num->K)->num->K)->(C->C)->(num->K)->num->K)
                 (group_carrier(FST(hom_module (k:K ring) (free_module k {j:num
                     | j < 2},
                            free_module k {j | j < 2}))))`
  ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[principal_crossed_homomorphisms];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Y t v. Y IN group_carrier(FST(hom_module (k:K ring) (free_module k {j:num
       | j < 2},
                            free_module k {j | j < 2}))) /\ t IN
                                group_carrier(galois_group(padic_number_field p,
                                    c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
            v IN group_carrier(FST(free_module (k:K ring) {j:num | j < 2}))
            ==> (D:((num->K)->num->K)->(C->C)->(num->K)->num->K) Y t v =
                group_div (FST(free_module (k:K ring) {j:num | j < 2}))
                    ((act:(C->C)->(num->K)->num->K) t (Y (act (group_inv
                        (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) t) v)))
                  (Y v)`
  (LABEL_TAC "dval") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "D" THEN
    MP_TAC(MP (ISPECL [`k:K ring`; `free_module (k:K ring) {j:num | j < 2}`;
        `free_module (k:K ring) {j:num | j < 2}`] HOM_MODULE_GEN)
      (CONJ (ASSUME `module (k:K ring) (free_module k {j:num | j < 2})`)
            (ASSUME `module (k:K ring) (free_module k {j:num | j < 2})`))) THEN
    STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; HOM_MODULE_INV; hom_module_action; group_div];
    ALL_TAC] THEN
  SUBGOAL_THEN `principal_crossed_homomorphisms
      (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) SUBSET continuous_crossed_homomorphisms
               (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act)` ASSUME_TAC THENL
   [MATCH_MP_TAC PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS THEN
    EXISTS_TAC `k:K ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule k (product_module
      (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))
                                (continuous_crossed_homomorphisms
                                    (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act))` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(OU:((C->C)->(num->K)->num->K)->bool) subgroup_of
      FST(product_module (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `FST(product_module
       (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))`; `SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))`;
                                `OU:((C->C)->(num->K)->num->K)->bool`]
      SUBMODULE_IMP_SUBGROUP) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN `(continuous_crossed_homomorphisms
      (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act)) SUBSET group_carrier(FST(product_module
               (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2}))))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `FST(product_module
       (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))`; `SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))`;
                                `continuous_crossed_homomorphisms
                                    (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act)`]
      SUBMODULE_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  ABBREV_TAC
   `d1 = (D:((num->K)->num->K)->(C->C)->(num->K)->num->K) X1` THEN
  SUBGOAL_THEN `(d1:(C->C)->(num->K)->num->K) IN
      principal_crossed_homomorphisms (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "d1" THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(d1:(C->C)->(num->K)->num->K) IN continuous_crossed_homomorphisms
       (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) /\
    d1 IN group_carrier(FST(product_module
        (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2}))))`
  STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `Lt = {group_mul (FST(product_module
       (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) (SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2}))) a d1) y | a,y |
          a IN ring_carrier (k:K ring) /\ y IN
              (OU:((C->C)->(num->K)->num->K)->bool)}` THEN
  SUBGOAL_THEN
   `module_span k (product_module
       (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))
                                ((d1:(C->C)->(num->K)->num->K) INSERT OU) = Lt`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `FST(product_module
       (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))`; `SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))`;
                                `OU:((C->C)->(num->K)->num->K)->bool`;
                   `d1:(C->C)->(num->K)->num->K`] MODULE_SPAN_INSERT) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `product_module
        (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2}))`;
                                `OU:((C->C)->(num->K)->num->K)->bool`]
                                    MODULE_SPAN_EQ_SELF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(ACCEPT_TAC o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `Lt:((C->C)->(num->K)->num->K)->bool`));
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule k (product_module
      (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))
                                (Lt:((C->C)->(num->K)->num->K)->bool)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `Lt:((C->C)->(num->K)->num->K)->bool` &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "module_span")) (lhs(concl th)))) THEN
    MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Lt:((C->C)->(num->K)->num->K)->bool) SUBSET
      continuous_crossed_homomorphisms (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act)` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `Lt:((C->C)->(num->K)->num->K)->bool` &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "module_span")) (lhs(concl th)))) THEN
    MP_TAC(ISPECL [`k:K ring`; `FST(product_module
        (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))`; `SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))`;
                   `(d1:(C->C)->(num->K)->num->K) INSERT OU`;
                       `continuous_crossed_homomorphisms
                           (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act)`]
      MODULE_SPAN_MINIMAL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `(x:A) IN t /\ s SUBSET t ==> u INTER (x INSERT s) SUBSET t`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= CARD(ring_carrier(k:K ring))` ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `CARD{ring_0 k:K, ring_1 k}` THEN CONJ_TAC THENL
     [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY] THEN
      ASM_SMT_TAC[FIELD_NONTRIVIAL; ARITH_RULE `2 <= SUC(SUC 0)`];
      MATCH_MP_TAC CARD_SUBSET THEN
      ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!S. submodule k (product_module
       (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2}))) S /\ FINITE S
        ==> CARD(S:((C->C)->(num->K)->num->K)->bool) =
            CARD(ring_carrier(k:K ring)) EXP
            module_dimension k (subgroup_generated (FST(product_module
                (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) S,SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2}))))`
  (LABEL_TAC "cardpm") THENL
   [X_GEN_TAC `S:((C->C)->(num->K)->num->K)->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_carrier(subgroup_generated (FST(product_module
        (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) S) = S`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
      MP_TAC(ISPECL [`k:K ring`; `FST(product_module
          (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))`; `SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))`;
                     `S:((C->C)->(num->K)->num->K)->bool`]
        SUBMODULE_IMP_SUBGROUP) THEN
      ASM_REWRITE_TAC[PAIR];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module (k:K ring) (subgroup_generated (FST(product_module
         (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) S,SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2}))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`;
                   `(subgroup_generated (FST(product_module
                       (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) S,SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2}))))`]
      CARD_MODULE_DIMENSION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE
      THEN ASM_REWRITE_TAC[FST];
      ASM_REWRITE_TAC[FST] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Lt:((C->C)->(num->K)->num->K)->bool) = IMAGE (\(a,y). group_mul
       (FST(product_module (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) (SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2}))) a d1) y)
                   (ring_carrier k CROSS OU)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `Lt:((C->C)->(num->K)->num->K)->bool` &&
      (try fst(dest_const(rator(lhs(concl th)))) = "GSPEC"
       with Failure _ -> false))) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(Lt:((C->C)->(num->K)->num->K)->bool) /\
    CARD(Lt:((C->C)->(num->K)->num->K)->bool) <= CARD(ring_carrier(k:K ring)) *
        CARD(OU:((C->C)->(num->K)->num->K)->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[FINITE_CROSS_EQ];
      TRANS_TAC LE_TRANS `CARD(ring_carrier(k:K ring) CROSS
          (OU:((C->C)->(num->K)->num->K)->bool))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CARD_IMAGE_LE THEN ASM_REWRITE_TAC[FINITE_CROSS_EQ];
        ASM_SIMP_TAC[CARD_CROSS; LE_REFL]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `Lt:((C->C)->(num->K)->num->K)->bool`)) THEN
  SUBGOAL_THEN
   `module_dimension k (subgroup_generated (FST(product_module
       (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) Lt,SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) <= 5`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `CARD(ring_carrier(k:K ring)) EXP
        module_dimension k (subgroup_generated (FST(product_module
            (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) Lt,SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) <=
      CARD(ring_carrier k) EXP 5`
    MP_TAC THENL
     [USE_THEN "cardpm" (MP_TAC o SPEC `Lt:((C->C)->(num->K)->num->K)->bool`)
         THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "cardpm" (MP_TAC o SPEC `OU:((C->C)->(num->K)->num->K)->bool`)
          THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      TRANS_TAC LE_TRANS `CARD(ring_carrier(k:K ring)) *
          CARD(OU:((C->C)->(num->K)->num->K)->bool)` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `5 = SUC 4`; EXP] THEN
      REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
      REWRITE_TAC[LE_EXP] THEN
      ASM_SIMP_TAC[ARITH_RULE `2 <= n ==> ~(n = 0) /\ ~(n = 1)`];
      REWRITE_TAC[LE_EXP] THEN
      ASM_SIMP_TAC[ARITH_RULE `2 <= n ==> ~(n = 0) /\ ~(n = 1)`]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
    check (fun th -> try rand(concl th) =
      `D:((num->K)->num->K)->(C->C)->(num->K)->num->K`
      with Failure _ -> false)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Dgrp") (LABEL_TAC "Dsmul")) THEN
  SUBGOAL_THEN `abelian_group(FST(product_module
      (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2}))))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `FST(product_module
       (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))`; `SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))`]
      MODULE_IMP_ABELIAN_GROUP) THEN ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_module k (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (free_module (k:K
           ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)` MP_TAC THENL
   [UNDISCH_TAC
     `discrete_group_module k (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (free_module (k:K
           ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)` THEN
    SIMP_TAC[discrete_group_module];
    REWRITE_TAC[group_module] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
      (LABEL_TAC "gact") (LABEL_TAC "acthom")))] THEN
  SUBGOAL_THEN
   `!X. X IN group_carrier(FST(hom_module (k:K ring)
          (free_module k {j:num | j < 2},free_module k {j | j < 2})))
        ==> (D:((num->K)->num->K)->(C->C)->(num->K)->num->K) X IN Lt`
  (LABEL_TAC "DinLt") THENL
   [X_GEN_TAC `X:(num->K)->num->K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `module_homomorphism k (free_module (k:K ring) {j:num | j < 2},
      free_module (k:K ring) {j:num | j < 2}) (X:(num->K)->num->K)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(X:(num->K)->num->K) IN group_carrier(FST(hom_module (k:K
       ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))` THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 hmg)] THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(X:(num->K)->num->K) u IN group_carrier(FST(free_module (k:K
      ring) {j:num | j < 2}))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[FST] o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `(X:(num->K)->num->K) u`]
    FREE_MODULE_2_IN_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "decomp" (MP_TAC o SPEC `(X:(num->K)->num->K) u`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `al = ring_sub k (ring_mul k ((u:num->K) 0) ((X:(num->K)->num->K) u 1))
                    (ring_mul k (u 1) (X u 0))` THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:K` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(al:K) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "al" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) al
                                (X1:(num->K)->num->K) IN
                                    group_carrier(FST(hom_module (k:K ring)
                                        (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `FST(hom_module (k:K ring) (free_module k {j:num
       | j < 2},
                            free_module k {j | j < 2}))`; `SND(hom_module (k:K
                                ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2}))`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `Y = group_div (FST(hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2}))) (X:(num->K)->num->K)
                                (SND(hom_module (k:K ring) (free_module k
                                    {j:num | j < 2},
                            free_module k {j | j < 2})) al X1)` THEN
  SUBGOAL_THEN `(Y:(num->K)->num->K) IN group_carrier(FST(hom_module (k:K ring)
      (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))`
  ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_homomorphism k (free_module (k:K ring) {j:num | j < 2},
      free_module (k:K ring) {j:num | j < 2}) (Y:(num->K)->num->K)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(Y:(num->K)->num->K) IN group_carrier(FST(hom_module (k:K
       ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))` THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 hmg)] THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Y:(num->K)->num->K) u = SND(free_module (k:K ring) {j:num | j
      < 2}) t0 u` ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN REWRITE_TAC[group_div; HOM_MODULE_INV] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 hmg))] THEN
        REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 hmg))] THEN
    ASM_REWRITE_TAC[RESTRICTION; GSYM group_div] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `k:K ring` FREE_MODULE_2_EQ) o
      snd) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC; DISCH_THEN
                    SUBST1_TAC] THEN
    REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN RING_ATOMS_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
    SUBGOAL_THEN
   `(D:((num->K)->num->K)->(C->C)->(num->K)->num->K) Y IN
       principal_crossed_homomorphisms (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c. c IN ring_carrier k /\
        (Y:(num->K)->num->K) u = SND(free_module (k:K ring) {j:num | j < 2}) c
            u`
  ASSUME_TAC THENL
   [EXISTS_TAC `t0:K` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(D:((num->K)->num->K)->(C->C)->(num->K)->num->K) Y IN OU`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`; `k:K ring`;
           `act:(C->C)->(num->K)->num->K`; `u:num->K`;
                   `Y:(num->K)->num->K`; `{t:C->C | t IN
                       group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
          (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
               ==> g(ring_sub c (t y) y) < &1)}`; `{t:C->C | t IN
                   group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
          (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
               ==> g(ring_sub c (t y) y) < &1) /\
          (!y. y IN ring_carrier c /\ ring_pow c y p = ring_1 c
               ==> t y = y) /\
          (!b. b IN ring_carrier c /\ g b = &1 /\
               (!s. s IN group_carrier(galois_group(padic_number_field p,c) h)
                   /\
                    (!y. y IN ring_carrier c /\ g y <= &1
                         ==> g(ring_sub c (s y) y) < &1)
                    ==> s(ring_pow c b p) = ring_pow c b p)
               ==> t b = b)}`]
      FREE_MODULE_2_BOREL_COBOUNDARY_ORDINARY) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM; GSYM CONJ_ASSOC] THEN ASM_SIMP_TAC[] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN STRIP_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `OU:((C->C)->(num->K)->num->K)->bool`)) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        is_binary "SUBSET" (concl th) && aconv (lhand(concl th))
            `principal_crossed_homomorphisms (galois_group(padic_number_field p,
                c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      EXISTS_TAC `ring_0(k:K ring)` THEN
      USE_THEN "dval" (fun th -> ASM_SIMP_TAC[th; RING_0; v0]);
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
        USE_THEN "dval" (fun th -> ASM_SIMP_TAC[th]);
        USE_THEN "dval" (fun th -> ASM_SIMP_TAC[th])];
      REPEAT STRIP_TAC THEN USE_THEN "dval" (fun th -> ASM_SIMP_TAC[th]) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(D:((num->K)->num->K)->(C->C)->(num->K)->num->K) X =
    group_mul (FST(product_module
        (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) (SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2}))) al d1) (D Y)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `(X:(num->K)->num->K) = group_mul (FST(hom_module (k:K ring) (free_module
         k {j:num | j < 2},
                            free_module k {j | j < 2}))) Y (SND(hom_module (k:K
                                ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) al X1)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [EXPAND_TAC "Y" THEN REWRITE_TAC[group_div] THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_RID];
      ALL_TAC] THEN
    USE_THEN "Dgrp" (fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL
        th]) THEN
    USE_THEN "Dsmul" (fun th -> ASM_SIMP_TAC[th]) THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[abelian_group] o check (fun th ->
      is_comb(concl th) &&
      (try fst(dest_const(rator(concl th))) = "abelian_group"
       with Failure _ -> false))) THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[FST] o
        MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o check (fun th ->
          try rand(concl th) =
            `D:((num->K)->num->K)->(C->C)->(num->K)->num->K`
          with Failure _ -> false)) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:K ring`; `FST(product_module
          (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))`; `SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))`] MODULE_SMUL) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    rand(concl th) = `Lt:((C->C)->(num->K)->num->K)->bool` &&
    (try fst(dest_const(rator(lhs(concl th)))) = "GSPEC"
     with Failure _ -> false))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`al:K`; `(D:((num->K)->num->K)->(C->C)->(num->K)->num->K) Y`] THEN
  ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `principal_crossed_homomorphisms
      (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) SUBSET Lt:((C->C)->(num->K)->num->K)->bool` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated (FST(product_module
      (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) Lt) =
                                Lt:((C->C)->(num->K)->num->K)->bool`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MP_TAC(ISPECL [`k:K ring`; `FST(product_module
        (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))`; `SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))`;
                                `Lt:((C->C)->(num->K)->num->K)->bool`]
      SUBMODULE_IMP_SUBGROUP) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module k (subgroup_generated (FST(product_module
       (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) Lt,SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2}))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
    ASM_REWRITE_TAC[FST] THEN
    MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `{j:num | j < 2}`]
    MODULE_DIMENSION_HOM_MODULE_FREE_MODULE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
           `krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`; `hom_module (k:K
           ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})`; `hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act`; `Lt:((C->C)->(num->K)->num->K)->bool`]
    MODULE_DIMENSION_GROUP_CONTINUOUS_COHOMOLOGY_1_CLASSES_0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `module_dimension k (subgroup_generated (FST(group_continuous_cohomology
       (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)) ({right_coset
      (subgroup_generated (FST(group_cochains (galois_group(padic_number_field
          p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) 1))
        (group_continuous_cocycles (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1))
      (group_continuous_coboundaries (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)
      (RESTRICTION (group_tuples (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) 1) (\t. z(t 0))) | z
           IN (Lt:((C->C)->(num->K)->num->K)->bool)}),
               SND(group_continuous_cohomology (galois_group(padic_number_field
                   p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)) <=
    module_dimension k (group_continuous_cohomology
        (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 0) + 1`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      type_of(lhs(concl th)) = `:int`)) THEN
    UNDISCH_TAC
     `module_dimension k (subgroup_generated (FST(product_module
         (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) Lt,SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))) <= 5` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL]
        THEN
    MATCH_ACCEPT_TAC(INT_ARITH
     `!a b c:int. a <= &5 ==> b - c = a - &2 * &2 ==> b <= c + &1`);
    ALL_TAC] THEN
  SUBGOAL_THEN `(OU:((C->C)->(num->K)->num->K)->bool) SUBSET
      Lt:((C->C)->(num->K)->num->K)->bool` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `y:(C->C)->(num->K)->num->K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:(C->C)->(num->K)->num->K) IN
        group_carrier(FST(product_module
            (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2}))))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        is_binary "SUBSET" (concl th) && aconv (lhand(concl th))
            `continuous_crossed_homomorphisms (galois_group(padic_number_field
                p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act)`)) THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        is_binary "SUBSET" (concl th) && lhand(concl th) =
            `OU:((C->C)->(num->K)->num->K)->bool`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `Lt:((C->C)->(num->K)->num->K)->bool` &&
      (try fst(dest_const(rator(lhs(concl th)))) = "GSPEC"
       with Failure _ -> false))) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`ring_0(k:K ring)`; `y:(C->C)->(num->K)->num->K`] THEN
    ASM_REWRITE_TAC[RING_0] THEN
    MP_TAC(ISPECL [`k:K ring`; `FST(product_module
        (group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))`; `SND(product_module
                                (group_carrier(galois_group(padic_number_field
                                    p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)))
      (\g. hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})))`] MODULE_0_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[GROUP_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
           `krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`; `hom_module (k:K
           ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})`; `hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act`; `Lt:((C->C)->(num->K)->num->K)->bool`]
    GROUP_CONTINUOUS_COHOMOLOGY_1_SUBMODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!S. submodule k (group_continuous_cohomology
       (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1) S /\ FINITE S
        ==> CARD S =
            CARD(ring_carrier(k:K ring)) EXP
            module_dimension k (subgroup_generated
                (FST(group_continuous_cohomology
                    (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)) S,SND(group_continuous_cohomology
               (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1))`
  (LABEL_TAC "cardh1") THENL
   [X_GEN_TAC `S:(((num->C->C)->(num->K)->num->K)->bool)->bool` THEN STRIP_TAC
       THEN
    SUBGOAL_THEN `group_carrier(subgroup_generated
        (FST(group_continuous_cohomology (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)) S) = S`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
      MP_TAC(ISPECL [`k:K ring`; `FST(group_continuous_cohomology
          (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)`; `SND(group_continuous_cohomology
               (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)`;
                     `S:(((num->C->C)->(num->K)->num->K)->bool)->bool`]
        SUBMODULE_IMP_SUBGROUP) THEN
      ASM_REWRITE_TAC[PAIR];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module (k:K ring) (subgroup_generated (FST(group_continuous_cohomology
         (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)) S,SND(group_continuous_cohomology
               (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`;
                   `(subgroup_generated (FST(group_continuous_cohomology
                       (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)) S,SND(group_continuous_cohomology
               (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1))`]
      CARD_MODULE_DIMENSION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE
      THEN ASM_REWRITE_TAC[FST];
      ASM_REWRITE_TAC[FST] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE({right_coset
      (subgroup_generated (FST(group_cochains (galois_group(padic_number_field
          p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) 1))
        (group_continuous_cocycles (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1))
      (group_continuous_coboundaries (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)
      (RESTRICTION (group_tuples (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) 1) (\t. z(t 0))) | z
           IN (OU:((C->C)->(num->K)->num->K)->bool)}) /\ FINITE({right_coset
      (subgroup_generated (FST(group_cochains (galois_group(padic_number_field
          p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) 1))
        (group_continuous_cocycles (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1))
      (group_continuous_coboundaries (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)
      (RESTRICTION (group_tuples (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) 1) (\t. z(t 0))) | z
           IN (Lt:((C->C)->(num->K)->num->K)->bool)}) /\ ({right_coset
      (subgroup_generated (FST(group_cochains (galois_group(padic_number_field
          p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) 1))
        (group_continuous_cocycles (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1))
      (group_continuous_coboundaries (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)
      (RESTRICTION (group_tuples (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) 1) (\t. z(t 0))) | z
           IN (OU:((C->C)->(num->K)->num->K)->bool)}) SUBSET ({right_coset
      (subgroup_generated (FST(group_cochains (galois_group(padic_number_field
          p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) 1))
        (group_continuous_cocycles (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1))
      (group_continuous_coboundaries (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)
      (RESTRICTION (group_tuples (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) 1) (\t. z(t 0))) | z
           IN (Lt:((C->C)->(num->K)->num->K)->bool)})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SIMPLE_IMAGE] THEN ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_SUBSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC LE_TRANS
   `module_dimension k (subgroup_generated (FST(group_continuous_cohomology
       (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)) ({right_coset
      (subgroup_generated (FST(group_cochains (galois_group(padic_number_field
          p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) 1))
        (group_continuous_cocycles (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1))
      (group_continuous_coboundaries (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)
      (RESTRICTION (group_tuples (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) 1) (\t. z(t 0))) | z
           IN (Lt:((C->C)->(num->K)->num->K)->bool)}),
               SND(group_continuous_cohomology (galois_group(padic_number_field
                   p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `module_dimension k (subgroup_generated (FST(group_continuous_cohomology
       (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)) ({right_coset
      (subgroup_generated (FST(group_cochains (galois_group(padic_number_field
          p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) 1))
        (group_continuous_cocycles (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1))
      (group_continuous_coboundaries (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)
      (RESTRICTION (group_tuples (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) 1) (\t. z(t 0))) | z
           IN (OU:((C->C)->(num->K)->num->K)->bool)}),
               SND(group_continuous_cohomology (galois_group(padic_number_field
                   p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)) <=
    module_dimension k (subgroup_generated (FST(group_continuous_cohomology
        (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)) ({right_coset
      (subgroup_generated (FST(group_cochains (galois_group(padic_number_field
          p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) 1))
        (group_continuous_cocycles (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1))
      (group_continuous_coboundaries (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)
      (RESTRICTION (group_tuples (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) 1) (\t. z(t 0))) | z
           IN (Lt:((C->C)->(num->K)->num->K)->bool)}),
               SND(group_continuous_cohomology (galois_group(padic_number_field
                   p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)) <=>
    CARD(ring_carrier(k:K ring)) EXP
      module_dimension k (subgroup_generated (FST(group_continuous_cohomology
          (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)) ({right_coset
      (subgroup_generated (FST(group_cochains (galois_group(padic_number_field
          p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) 1))
        (group_continuous_cocycles (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1))
      (group_continuous_coboundaries (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)
      (RESTRICTION (group_tuples (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) 1) (\t. z(t 0))) | z
           IN (OU:((C->C)->(num->K)->num->K)->bool)}),
               SND(group_continuous_cohomology (galois_group(padic_number_field
                   p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)) <=
    CARD(ring_carrier k) EXP
      module_dimension k (subgroup_generated (FST(group_continuous_cohomology
          (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)) ({right_coset
      (subgroup_generated (FST(group_cochains (galois_group(padic_number_field
          p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) 1))
        (group_continuous_cocycles (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1))
      (group_continuous_coboundaries (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)
      (RESTRICTION (group_tuples (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) 1) (\t. z(t 0))) | z
           IN (Lt:((C->C)->(num->K)->num->K)->bool)}),
               SND(group_continuous_cohomology (galois_group(padic_number_field
                   p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (hom_module (k:K ring) (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[LE_EXP] THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= n ==> ~(n = 0) /\ ~(n = 1)`];
    ALL_TAC] THEN
  USE_THEN "cardh1" (MP_TAC o SPEC `{right_coset
      (subgroup_generated (FST(group_cochains (galois_group(padic_number_field
          p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) 1))
        (group_continuous_cocycles (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1))
      (group_continuous_coboundaries (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)
      (RESTRICTION (group_tuples (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) 1) (\t. z(t 0))) | z
           IN (OU:((C->C)->(num->K)->num->K)->bool)}`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])]
  THEN
  USE_THEN "cardh1" (MP_TAC o SPEC `{right_coset
      (subgroup_generated (FST(group_cochains (galois_group(padic_number_field
          p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) 1))
        (group_continuous_cocycles (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1))
      (group_continuous_coboundaries (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
           (krull_topology(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) (hom_module (k:K ring)
           (free_module k {j:num | j < 2},
                            free_module k {j | j < 2})) (hom_module_action
                                (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (free_module (k:K ring) {j:num | j < 2}) (act:(C->C)->(num->K)->num->K)
           act) 1)
      (RESTRICTION (group_tuples (galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)) 1) (\t. z(t 0))) | z
           IN (Lt:((C->C)->(num->K)->num->K)->bool)}`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])]
  THEN
  MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[]);;
