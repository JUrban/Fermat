(* ========================================================================= *)
(* Pic0 of a function field: classes, torsion, trivial Pic0, transport and   *)
(* the maps of Pic0 along extensions.                                        *)
(*                                                                           *)
(* Built on the files FLT/curvedivisor.ml, curvepushpull.ml,                 *)
(* curvegalois.ml, curvetransport.ml, curveplace.ml, curvedegree.ml,         *)
(* curvekahler.ml. A divisor of l over k is a frag of places w, curve_place  *)
(* (k,l) h w; the class of D is the right coset of D by the principal        *)
(* divisors of degree 0 (CURVE_PIC0). curve_genus is defined in              *)
(* FLT/curveweil.ml. A non-vacuous instance of                               *)
(* CURVE_PIC0_TRIVIAL_GENUS_ZERO is the rational function field k(x) over an *)
(* algebraically closed k (l = k fails curve_over).                          *)
(*                                                                           *)
(* No new constants. The file needs FLT/curvedegree.ml.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 27 theorems of this file are kept.  *)

needs "FLT/curvedegree.ml";;

(* ------------------------------------------------------------------------- *)
(* Integer multiples of classes, their orders, torsion                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_ZPOW = prove
 (`!k l (h:A->B) d (m:int).
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0
        ==> group_zpow (curve_pic0 (k,l) h)
             (right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {e | curve_divisor_degree (k,l) h e = &0}) d) m =
            right_coset (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {e | curve_divisor_degree (k,l) h e = &0})
             (frag_cmul m d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_pic0] THEN
  MP_TAC(ISPECL
   [`subgroup_generated
      (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
      {d | curve_divisor_degree (k,l) h d = &0}`;
    `curve_principal_divisors (k,l) (h:A->B) INTER
     {c | curve_divisor_degree (k,l) h c = &0}`;
    `d:(B->bool)frag`; `m:int`] QUOTIENT_GROUP_ZPOW) THEN
  ASM_SIMP_TAC[CURVE_PIC0_NORMAL; CURVE_DIVISOR_DEGREE_ZERO; IN_ELIM_THM;
               RIGHT_COSET_SUBGROUP_GENERATED;
               GROUP_ZPOW_SUBGROUP_GENERATED; FREE_ABELIAN_GROUP_ZPOW]);;

let CURVE_PIC0_ZPOW_EQ_ID = prove
 (`!k l (h:A->B) d (m:int).
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0 /\
        frag_cmul m d IN curve_principal_divisors (k,l) h
        ==> group_zpow (curve_pic0 (k,l) h)
             (right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {e | curve_divisor_degree (k,l) h e = &0}) d) m =
            group_id(curve_pic0 (k,l) h)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CURVE_PIC0_ZPOW] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_cmul m (d:(B->bool)frag)`] CURVE_PIC0_EQ_ID) THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL; INT_MUL_RZERO] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM(ISPEC `{w | curve_place (k,l) (h:A->B) w}`
                   FREE_ABELIAN_GROUP_ZPOW)] THEN
  ASM_SIMP_TAC[GROUP_ZPOW]);;

let CURVE_PIC0_POW_EQ_ID = prove
 (`!k l (h:A->B) d m.
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0 /\
        frag_cmul (&m) d IN curve_principal_divisors (k,l) h
        ==> group_pow (curve_pic0 (k,l) h)
             (right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {e | curve_divisor_degree (k,l) h e = &0}) d) m =
            group_id(curve_pic0 (k,l) h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
  MATCH_MP_TAC CURVE_PIC0_ZPOW_EQ_ID THEN ASM_REWRITE_TAC[]);;

let CURVE_PIC0_ORDER_DIVIDES = prove
 (`!k l (h:A->B) d m.
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0 /\
        frag_cmul (&m) d IN curve_principal_divisors (k,l) h
        ==> group_element_order (curve_pic0 (k,l) h)
             (right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {e | curve_divisor_degree (k,l) h e = &0}) d) divides m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`curve_pic0 (k,l) (h:A->B)`;
    `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
      (curve_principal_divisors (k,l) h INTER
       {e | curve_divisor_degree (k,l) h e = &0}) (d:(B->bool)frag)`;
    `m:num`] GROUP_POW_EQ_ID) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CURVE_PIC0_POW_EQ_ID THEN ASM_REWRITE_TAC[]]);;

let CURVE_PIC0_POW_EQ_ID_ORD = prove
 (`!k l (h:A->B) d n.
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0 /\
        group_pow (curve_pic0 (k,l) h)
         (right_coset (free_abelian_group {w | curve_place (k,l) h w})
           (curve_principal_divisors (k,l) h INTER
            {e | curve_divisor_degree (k,l) h e = &0}) d) n =
        group_id(curve_pic0 (k,l) h)
        ==> ?f. f IN ring_carrier l /\ ~(f = ring_0 l) /\
                !v. curve_place (k,l) h v
                    ==> curve_ord l v f = &n * dest_frag d v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `frag_cmul (&n) d IN curve_principal_divisors (k,l) (h:A->B)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `frag_cmul (&n) (d:(B->bool)frag)`] CURVE_PIC0_EQ_ID) THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL; INT_MUL_RZERO] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM(ISPEC `{w | curve_place (k,l) (h:A->B) w}`
                       FREE_ABELIAN_GROUP_ZPOW)] THEN
      ASM_SIMP_TAC[GROUP_ZPOW];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[GSYM CURVE_PIC0_ZPOW; CONJUNCT1 GROUP_ZPOW_POW];
    REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS; DEST_FRAG_CMUL] THEN
    MESON_TAC[]]);;

let CURVE_PIC0_TORSION_ORD = prove
 (`!k l (h:A->B) n x d.
        field l /\ x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0 /\
        right_coset (free_abelian_group {w | curve_place (k,l) h w})
         (curve_principal_divisors (k,l) h INTER
          {e | curve_divisor_degree (k,l) h e = &0}) d = x
        ==> ?f. f IN ring_carrier l /\ ~(f = ring_0 l) /\
                !v. curve_place (k,l) h v
                    ==> curve_ord l v f = &n * dest_frag d v`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PIC0_POW_EQ_ID_ORD THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let CURVE_PIC0_TORSION_DIVIDES_ORD = prove
 (`!k l (h:A->B) n x.
        field l /\ x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h)
        ==> ?d f. d IN group_carrier
                       (free_abelian_group {w | curve_place (k,l) h w}) /\
                  curve_divisor_degree (k,l) h d = &0 /\
                  right_coset
                   (free_abelian_group {w | curve_place (k,l) h w})
                   (curve_principal_divisors (k,l) h INTER
                    {e | curve_divisor_degree (k,l) h e = &0}) d = x /\
                  f IN ring_carrier l /\ ~(f = ring_0 l) /\
                  (!v. curve_place (k,l) h v
                       ==> &n divides curve_ord l v f) /\
                  (!v. curve_place (k,l) h v
                       ==> curve_ord l v f = &n * dest_frag d v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `x IN group_carrier(curve_pic0 (k,l) (h:A->B))` THEN
  ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
                 `n:num`] CURVE_PIC0_POW_EQ_ID_ORD) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`d:(B->bool)frag`; `f:B`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[int_divides] THEN MESON_TAC[]);;

let CURVE_PIC0_TORSION_NOT_POW = prove
 (`!k l (h:A->B) n x.
        field l /\ ~(n = 0) /\ x IN group_carrier(curve_pic0 (k,l) h) /\
        group_pow (curve_pic0 (k,l) h) x n = group_id(curve_pic0 (k,l) h) /\
        ~(x = group_id(curve_pic0 (k,l) h))
        ==> ?d f. d IN group_carrier
                       (free_abelian_group {w | curve_place (k,l) h w}) /\
                  curve_divisor_degree (k,l) h d = &0 /\
                  right_coset
                   (free_abelian_group {w | curve_place (k,l) h w})
                   (curve_principal_divisors (k,l) h INTER
                    {e | curve_divisor_degree (k,l) h e = &0}) d = x /\
                  f IN ring_carrier l /\ ~(f = ring_0 l) /\
                  (!v. curve_place (k,l) h v
                       ==> curve_ord l v f = &n * dest_frag d v) /\
                  (!b. b IN ring_carrier l ==> ~(ring_pow l b n = f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`;
                 `x:(B->bool)frag->bool`] CURVE_PIC0_TORSION_DIVIDES_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` (X_CHOOSE_THEN `f:B`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`d:(B->bool)frag`; `f:B`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `b:B` THEN DISCH_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~(x = group_id(curve_pic0 (k,l) (h:A->B)))` THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`]
    CURVE_PIC0_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `b:B` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ring_pow l b n = (f:B)` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[];
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&n * curve_ord l w (b:B) = &n * dest_frag d w`
    MP_TAC THENL
     [ASM_SMT_TAC[CURVE_ORD_POW];
      ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ] THEN
      MESON_TAC[]]]);;

let CURVE_PIC0_EQ_ID_EXISTS_POW = prove
 (`!k l (h:A->B) n f d.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        (!u. u IN ring_carrier l /\ ~(u = ring_0 l) /\
             (!v. curve_place (k,l) h v ==> curve_ord l v u = &0)
             ==> ?c. c IN ring_carrier k /\ u = h c) /\
        ~(n = 0) /\ f IN ring_carrier l /\ ~(f = ring_0 l) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0 /\
        (!v. curve_place (k,l) h v ==> curve_ord l v f = &n * dest_frag d v)
        ==> (right_coset (free_abelian_group {w | curve_place (k,l) h w})
              (curve_principal_divisors (k,l) h INTER
               {e | curve_divisor_degree (k,l) h e = &0}) d =
             group_id(curve_pic0 (k,l) h) <=>
             ?y. y IN ring_carrier l /\ ~(y = ring_0 l) /\
                 f = ring_pow l y n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_PIC0_EQ_ID; IN_CURVE_PRINCIPAL_DIVISORS] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_pow l (z:B) n IN ring_carrier l /\
                  ~(ring_pow l z n = ring_0 l)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_div l f (ring_pow l z n) IN ring_carrier l /\
      ring_mul l (ring_div l f (ring_pow l z n)) (ring_pow l z n) = (f:B)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_DIV] THEN REWRITE_TAC[ring_div] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                   RING_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_div l f (ring_pow l z n) = ring_0 (l:B ring))`
    ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC
       `ring_mul l (ring_div l f (ring_pow l z n)) (ring_pow l z n) = (f:B)`
      THEN ASM_SIMP_TAC[RING_MUL_LZERO] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_div l f (ring_pow l z n):B`) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `f:B`; `ring_pow l (z:B) n`] CURVE_ORD_DIV) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `z:B`; `n:num`] CURVE_ORD_POW) THEN
      ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A`; `n:num`]
      ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(h:A->B) c0 IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[FIELD_EXTENSION_IMP_SUBSET; SUBSET; FUN_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow l (ring_mul l ((h:A->B) c0) z) n = f`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `(h:A->B) c0`; `z:B`; `n:num`]
        RING_MUL_POW) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`c0:A`; `n:num`]) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul l ((h:A->B) c0) z` THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `ring_pow l (ring_mul l ((h:A->B) c0) z) n = f` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&n * dest_frag d w = &n * curve_ord l w (y:B)` MP_TAC THENL
     [ASM_SMT_TAC[CURVE_ORD_POW];
      ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ]]]);;

(* ------------------------------------------------------------------------- *)
(* Representatives avoiding a finite set; trivial Pic0                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_AVOID_SUPPORT = prove
 (`!k l (h:A->B) x s.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        x IN group_carrier(curve_pic0 (k,l) h) /\ FINITE s
        ==> ?d. d IN group_carrier
                     (free_abelian_group {w | curve_place (k,l) h w}) /\
                curve_divisor_degree (k,l) h d = &0 /\
                right_coset (free_abelian_group {w | curve_place (k,l) h w})
                 (curve_principal_divisors (k,l) h INTER
                  {e | curve_divisor_degree (k,l) h e = &0}) d = x /\
                !v. v IN frag_support d ==> ~(v IN s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ASSUME `x IN group_carrier(curve_pic0 (k,l) (h:A->B))`) THEN
  REWRITE_TAC[MATCH_MP CURVE_PIC0 (ASSUME `field (l:B ring)`);
              IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `{w | w IN s /\ curve_place (k,l) (h:A->B) w}`;
                 `\w:B->bool. --(dest_frag (d0:(B->bool)frag) w)`]
                CURVE_PLACES_APPROX_ORD) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `y:B` o
    REWRITE_RULE[curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dq:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `frag_add d0 dq IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
      `d0:(B->bool)frag`; `dq:(B->bool)frag`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[FREE_ABELIAN_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
     (curve_principal_divisors (k,l) h INTER
      {c | curve_divisor_degree (k,l) h c = &0}) dq =
    group_id(curve_pic0 (k,l) h)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CURVE_PIC0_EQ_ID; IN_CURVE_PRINCIPAL_DIVISORS] THEN
    EXISTS_TAC `y:B` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `frag_add d0 dq:(B->bool)frag` THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD; INT_ADD_LID] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM CURVE_PIC0_MUL] THEN ASM_SIMP_TAC[GROUP_MUL_RID];
    X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) v` ASSUME_TAC THENL
     [UNDISCH_TAC
       `frag_add d0 dq IN
        group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
      THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
      DISCH_THEN(MP_TAC o SPEC `v:B->bool`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `(v:B->bool) IN frag_support (frag_add d0 dq)` THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM; DEST_FRAG_ADD] THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC]);;

let CURVE_PIC0_TRIVIAL = prove
 (`!k l (h:A->B).
        field l /\
        (!d. d IN group_carrier
                   (free_abelian_group {w | curve_place (k,l) h w}) /\
             curve_divisor_degree (k,l) h d = &0
             ==> d IN curve_principal_divisors (k,l) h)
        ==> trivial_group (curve_pic0 (k,l) h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[trivial_group] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[CURVE_PIC0; SUBSET; FORALL_IN_GSPEC; IN_SING] THEN
    ASM_SIMP_TAC[CURVE_PIC0_EQ_ID];
    REWRITE_TAC[SING_SUBSET; GROUP_ID]]);;

let CURVE_PIC0_GENERATED_PLACE_DIFFERENCES = prove
 (`!k l (h:A->B) v0 x.
        field l /\
        (!v. curve_place (k,l) h v ==> curve_place_degree (k,l) h v = 1) /\
        curve_place (k,l) h v0 /\ x IN group_carrier(curve_pic0 (k,l) h)
        ==> x IN group_carrier
                 (subgroup_generated (curve_pic0 (k,l) h)
                   {right_coset
                     (free_abelian_group {w | curve_place (k,l) h w})
                     (curve_principal_divisors (k,l) h INTER
                      {e | curve_divisor_degree (k,l) h e = &0})
                     (frag_sub (frag_of v) (frag_of v0)) |v|
                    curve_place (k,l) h v})`,
  let div_of_mul = prove
   (`!G x y z:A.
        x IN group_carrier G /\ y IN group_carrier G /\
        z IN group_carrier G /\ group_mul G z y = x
        ==> z = group_div G x y`,
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID]) in
  let sub_in_divisors = prove
   (`!s a b:(B->bool)frag.
        a IN group_carrier(free_abelian_group s) /\
        b IN group_carrier(free_abelian_group s)
        ==> frag_sub a b IN group_carrier(free_abelian_group s)`,
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `frag_support (a:(B->bool)frag) UNION frag_support b` THEN
    ASM_REWRITE_TAC[FRAG_SUPPORT_SUB; UNION_SUBSET]) in
  let class_in_pic0 = prove
   (`!k l (h:A->B) d.
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0
        ==> right_coset (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {e | curve_divisor_degree (k,l) h e = &0}) d IN
            group_carrier(curve_pic0 (k,l) h)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CURVE_PIC0] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `d:(B->bool)frag` THEN
    ASM_REWRITE_TAC[]) in
  let sub_cmul_shift = prove
   (`!x y z:(B->bool)frag a b:int.
        frag_sub (frag_sub x y) (frag_cmul (a - b) z) =
        frag_sub (frag_sub x (frag_cmul a z)) (frag_sub y (frag_cmul b z))`,
    REPEAT GEN_TAC THEN CONV_TAC FRAG_MODULE) in
  let shift_degree_zero = prove
   (`!k l (h:A->B) v0 d.
        (!v. curve_place (k,l) h v ==> curve_place_degree (k,l) h v = 1) /\
        curve_place (k,l) h v0 /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> frag_sub d (frag_cmul (curve_divisor_degree (k,l) h d)
                                  (frag_of v0)) IN
            group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
            curve_divisor_degree (k,l) h
             (frag_sub d (frag_cmul (curve_divisor_degree (k,l) h d)
                                    (frag_of v0))) = &0`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC sub_in_divisors THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `frag_support(frag_of (v0:B->bool))` THEN
      REWRITE_TAC[FRAG_SUPPORT_CMUL] THEN REWRITE_TAC[FRAG_SUPPORT_OF] THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_ELIM_THM];
      ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_CMUL;
                   CURVE_DIVISOR_DEGREE_OF] THEN
      INT_ARITH_TAC]) in
  let class_sub_in_generated = prove
   (`!k l (h:A->B) s a b.
        field l /\
        a IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h a = &0 /\
        b IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h b = &0 /\
        right_coset (free_abelian_group {w | curve_place (k,l) h w})
         (curve_principal_divisors (k,l) h INTER
          {e | curve_divisor_degree (k,l) h e = &0}) a IN
        group_carrier(subgroup_generated (curve_pic0 (k,l) h) s) /\
        right_coset (free_abelian_group {w | curve_place (k,l) h w})
         (curve_principal_divisors (k,l) h INTER
          {e | curve_divisor_degree (k,l) h e = &0}) b IN
        group_carrier(subgroup_generated (curve_pic0 (k,l) h) s)
        ==> right_coset (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {e | curve_divisor_degree (k,l) h e = &0}) (frag_sub a b) IN
            group_carrier(subgroup_generated (curve_pic0 (k,l) h) s)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
       (curve_principal_divisors (k,l) h INTER
        {e | curve_divisor_degree (k,l) h e = &0}) (frag_sub a b) =
      group_div (curve_pic0 (k,l) h)
       (right_coset (free_abelian_group {w | curve_place (k,l) h w})
         (curve_principal_divisors (k,l) h INTER
          {e | curve_divisor_degree (k,l) h e = &0}) a)
       (right_coset (free_abelian_group {w | curve_place (k,l) h w})
         (curve_principal_divisors (k,l) h INTER
          {e | curve_divisor_degree (k,l) h e = &0}) b)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC div_of_mul THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[class_in_pic0];
        ASM_SIMP_TAC[class_in_pic0];
        ASM_SIMP_TAC[class_in_pic0; sub_in_divisors; CURVE_DIVISOR_DEGREE_SUB;
                     INT_SUB_REFL];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                       `frag_sub a b:(B->bool)frag`; `b:(B->bool)frag`]
          CURVE_PIC0_MUL) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[sub_in_divisors; CURVE_DIVISOR_DEGREE_SUB; INT_SUB_REFL];
          DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
        REWRITE_TAC[FRAG_MODULE
         `frag_add (frag_sub a b) b = (a:(B->bool)frag)`] THEN
        REFL_TAC];
      ONCE_REWRITE_TAC[SYM(ISPECL [`curve_pic0 (k,l) (h:A->B)`;
         `s:((B->bool)frag->bool)->bool`] GROUP_DIV_SUBGROUP_GENERATED)] THEN
      MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!u. curve_place (k,l) (h:A->B) u
        ==> right_coset (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {e | curve_divisor_degree (k,l) h e = &0})
             (frag_sub (frag_of u) (frag_of v0)) IN
            group_carrier
             (subgroup_generated (curve_pic0 (k,l) h)
               {right_coset
                 (free_abelian_group {w | curve_place (k,l) h w})
                 (curve_principal_divisors (k,l) h INTER
                  {e | curve_divisor_degree (k,l) h e = &0})
                 (frag_sub (frag_of v) (frag_of v0)) |v|
                curve_place (k,l) h v})`
  (LABEL_TAC "gen") THENL
   [X_GEN_TAC `u:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `t:B->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC class_in_pic0 THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_OF;
                   INT_SUB_REFL] THEN
      MATCH_MP_TAC sub_in_divisors THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_OF;
                  SING_SUBSET] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `u:B->bool` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC `x IN group_carrier(curve_pic0 (k,l) (h:A->B))` THEN
  ASM_SIMP_TAC[CURVE_PIC0] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier
              (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
        ==> right_coset (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {e | curve_divisor_degree (k,l) h e = &0})
             (frag_sub d (frag_cmul (curve_divisor_degree (k,l) h d)
                                    (frag_of v0))) IN
            group_carrier
             (subgroup_generated (curve_pic0 (k,l) h)
               {right_coset
                 (free_abelian_group {w | curve_place (k,l) h w})
                 (curve_principal_divisors (k,l) h INTER
                  {e | curve_divisor_degree (k,l) h e = &0})
                 (frag_sub (frag_of v) (frag_of v0)) |v|
                curve_place (k,l) h v})`
  MP_TAC THENL
   [MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[CURVE_DIVISOR_DEGREE_0] THEN
      SUBGOAL_THEN
       `frag_sub frag_0 (frag_cmul (&0:int) (frag_of (v0:B->bool))) =
        frag_sub (frag_of v0) (frag_of v0)`
      SUBST1_TAC THENL
       [CONV_TAC FRAG_MODULE;
        USE_THEN "gen" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`a:(B->bool)frag`; `b:(B->bool)frag`] THEN
      STRIP_TAC THEN
      REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; sub_cmul_shift] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v0:B->bool`;
                     `a:(B->bool)frag`] shift_degree_zero) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v0:B->bool`;
                     `b:(B->bool)frag`] shift_degree_zero) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC class_sub_in_generated THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `u:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_TAC THEN REWRITE_TAC[CURVE_DIVISOR_DEGREE_OF] THEN
      SUBGOAL_THEN `curve_place_degree (k,l) (h:A->B) u = 1` SUBST1_TAC
      THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `frag_sub (frag_of u) (frag_cmul (&1:int) (frag_of (v0:B->bool))) =
        frag_sub (frag_of u) (frag_of v0)`
      SUBST1_TAC THENL
       [CONV_TAC FRAG_MODULE;
        USE_THEN "gen" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `frag_sub d (frag_cmul (&0:int) (frag_of (v0:B->bool))) = d`
    SUBST1_TAC THENL [CONV_TAC FRAG_MODULE; DISCH_THEN ACCEPT_TAC]]);;

let CURVE_PIC0_TRIVIAL_GENUS_ZERO = prove
 (`!k l (h:A->B).
        algebraically_closed_field k /\ field_extension (k,l) h /\
        finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
        curve_genus (k,l) h = 0
        ==> trivial_group (curve_pic0 (k,l) h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PIC0_TRIVIAL THEN
  CONJ_TAC THENL [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PRINCIPAL_OF_GENUS_ZERO THEN
  ASM_SIMP_TAC[CURVE_HAS_CANONICAL_DIVISOR;
               ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT]);;

(* ------------------------------------------------------------------------- *)
(* Pushforward and pullback on Pic0                                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_CORRESPONDENCE_COMM = prove
 (`!k l l1 l2 (h:A->B) (p1:B->C) (q1:B->C) (p2:B->D) (q2:B->D) x1.
        field_extension (k,l) h /\
        finite_extension (l,l1) p1 /\
        algebraic_extension (l,l1) q1 /\
        (!c. c IN ring_carrier k ==> q1(h c) = p1(h c)) /\
        (!v. curve_place (k,l) h v
             ==> nsum {w | curve_place (k,l1) (p1 o h) w /\
                           !x. x IN ring_carrier l ==> (p1 x IN w <=> x IN v)}
                      (\w. ramification_index
                            (subring_generated l v,subring_generated l1 w) p1
                            {y | y IN w /\
                                 (y = ring_0 l1 \/ ~(ring_inv l1 y IN w))} *
                           curve_place_degree (k,l1) (p1 o h) w) =
                 extension_degree (l,l1) p1 * curve_place_degree (k,l) h v) /\
        (!d. d IN curve_principal_divisors (k,l1) (q1 o h)
             ==> curve_divisor_pushforward (l,l1) q1 d IN
                 curve_principal_divisors (k,l) h) /\
        finite_extension (l,l2) p2 /\
        algebraic_extension (l,l2) q2 /\
        (!c. c IN ring_carrier k ==> q2(h c) = p2(h c)) /\
        (!v. curve_place (k,l) h v
             ==> nsum {w | curve_place (k,l2) (p2 o h) w /\
                           !x. x IN ring_carrier l ==> (p2 x IN w <=> x IN v)}
                      (\w. ramification_index
                            (subring_generated l v,subring_generated l2 w) p2
                            {y | y IN w /\
                                 (y = ring_0 l2 \/ ~(ring_inv l2 y IN w))} *
                           curve_place_degree (k,l2) (p2 o h) w) =
                 extension_degree (l,l2) p2 * curve_place_degree (k,l) h v) /\
        (!d. d IN curve_principal_divisors (k,l2) (q2 o h)
             ==> curve_divisor_pushforward (l,l2) q2 d IN
                 curve_principal_divisors (k,l) h) /\
        (!d. d IN group_carrier(free_abelian_group {v | curve_place (k,l) h v})
             ==> curve_divisor_pushforward (l,l1) q1
                  (curve_divisor_pullback (k,l,l1) h p1
                    (curve_divisor_pushforward (l,l2) q2
                      (curve_divisor_pullback (k,l,l2) h p2 d))) =
                 curve_divisor_pushforward (l,l2) q2
                  (curve_divisor_pullback (k,l,l2) h p2
                    (curve_divisor_pushforward (l,l1) q1
                      (curve_divisor_pullback (k,l,l1) h p1 d)))) /\
        x1 IN group_carrier(curve_pic0 (k,l) h)
        ==> (\c. right_coset
                   (free_abelian_group {v | curve_place (k,l) h v})
                   (curve_principal_divisors (k,l) h INTER
                    {e | curve_divisor_degree (k,l) h e = &0})
                   (curve_divisor_pushforward (l,l1) q1
                     (curve_divisor_pullback (k,l,l1) h p1 (@d. d IN c))))
            ((\c. right_coset
                    (free_abelian_group {v | curve_place (k,l) h v})
                    (curve_principal_divisors (k,l) h INTER
                     {e | curve_divisor_degree (k,l) h e = &0})
                    (curve_divisor_pushforward (l,l2) q2
                      (curve_divisor_pullback (k,l,l2) h p2 (@d. d IN c))))
             x1) =
            (\c. right_coset
                   (free_abelian_group {v | curve_place (k,l) h v})
                   (curve_principal_divisors (k,l) h INTER
                    {e | curve_divisor_degree (k,l) h e = &0})
                   (curve_divisor_pushforward (l,l2) q2
                     (curve_divisor_pullback (k,l,l2) h p2 (@d. d IN c))))
            ((\c. right_coset
                    (free_abelian_group {v | curve_place (k,l) h v})
                    (curve_principal_divisors (k,l) h INTER
                     {e | curve_divisor_degree (k,l) h e = &0})
                    (curve_divisor_pushforward (l,l1) q1
                      (curve_divisor_pullback (k,l,l1) h p1 (@d. d IN c))))
             x1)`,
  let corr_degree_zero = prove
   (`!k l l' (h:A->B) (j1:B->C) (j2:B->C) d.
        field_extension (k,l) h /\ finite_extension (l,l') j1 /\
        algebraic_extension (l,l') j2 /\
        (!c. c IN ring_carrier k ==> j2(h c) = j1(h c)) /\
        (!v. curve_place (k,l) h v
             ==> nsum {w | curve_place (k,l') (j1 o h) w /\
                           !x. x IN ring_carrier l ==> (j1 x IN w <=> x IN v)}
                      (\w. ramification_index
                            (subring_generated l v,subring_generated l' w) j1
                            {y | y IN w /\
                                 (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                           curve_place_degree (k,l') (j1 o h) w) =
                 extension_degree (l,l') j1 * curve_place_degree (k,l) h v) /\
        d IN group_carrier(free_abelian_group {v | curve_place (k,l) h v}) /\
        curve_divisor_degree (k,l) h d = &0
        ==> curve_divisor_pushforward (l,l') j2
             (curve_divisor_pullback (k,l,l') h j1 d) IN
            group_carrier(free_abelian_group {v | curve_place (k,l) h v}) /\
            curve_divisor_degree (k,l) h
             (curve_divisor_pushforward (l,l') j2
               (curve_divisor_pullback (k,l,l') h j1 d)) = &0`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j2:B->C) o (h:A->B)`;
                   `(j1:B->C) o (h:A->B)`] CURVE_PLACE_CONG) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                   `d:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                   `d:(B->bool)frag`] CURVE_DIVISOR_DEGREE_PULLBACK) THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j2:B->C`;
                   `curve_divisor_pullback (k,l,l') (h:A->B) (j1:B->C) d`]
      CURVE_DIVISOR_PUSHFORWARD_DIVISOR) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j2:B->C`;
                   `curve_divisor_pullback (k,l,l') (h:A->B) (j1:B->C) d`]
      CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  UNDISCH_TAC `x1 IN group_carrier(curve_pic0 (k,l) (h:A->B))` THEN
  ASM_SIMP_TAC[CURVE_PIC0] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l1:C ring`; `h:A->B`;
                 `p1:B->C`; `q1:B->C`] CURVE_PIC0_CORRESPONDENCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "c1" o BETA_RULE o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l2:D ring`; `h:A->B`;
                 `p2:B->D`; `q2:B->D`] CURVE_PIC0_CORRESPONDENCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "c2" o BETA_RULE o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l1:C ring`; `h:A->B`;
                 `p1:B->C`; `q1:B->C`; `d:(B->bool)frag`] corr_degree_zero) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l2:D ring`; `h:A->B`;
                 `p2:B->D`; `q2:B->D`; `d:(B->bool)frag`] corr_degree_zero) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "c2" (MP_TAC o SPEC `d:(B->bool)frag`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  USE_THEN "c1" (MP_TAC o SPEC `d:(B->bool)frag`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  USE_THEN "c1" (MP_TAC o SPEC
   `curve_divisor_pushforward (l,l2) (q2:B->D)
     (curve_divisor_pullback (k,l,l2) (h:A->B) (p2:B->D) d)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  USE_THEN "c2" (MP_TAC o SPEC
   `curve_divisor_pushforward (l,l1) (q1:B->C)
     (curve_divisor_pullback (k,l,l1) (h:A->B) (p1:B->C) d)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
