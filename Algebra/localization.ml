(* ========================================================================= *)
(* Localization of modules. For a multiplicative system s of the ring r and  *)
(* an r-module M, the fractions x/a (x in M, a in s), with x/a = y/b iff     *)
(* (u b) x = (u a) y for some u in s, form a module S^-1 M over the ring     *)
(* ring_localization r s. It is compared with the base change S^-1 r (x) M,  *)
(* and used for exactness, flatness and local-global principles.             *)
(* ========================================================================= *)

needs "Library/tensor.ml";;

(* ------------------------------------------------------------------------- *)
(* The equivalence on pairs (x,a), x in M and a in s, whose classes are the  *)
(* fractions x/a: (x,a) ~ (y,b) <=> (u b) x = (u a) y for some u in s.       *)
(* ------------------------------------------------------------------------- *)

let module_localequiv = new_definition
 `module_localequiv (r:A ring) s (M:B group#(A->B->B)) (x,a) (y,b) <=>
        x IN group_carrier(FST M) /\ y IN group_carrier(FST M) /\
        a IN s /\ b IN s /\
        ?u. u IN s /\ SND M (ring_mul r u b) x = SND M (ring_mul r u a) y`;;

let MODULE_LOCALEQUIV_REFL = prove
 (`!r s (M:B group#(A->B->B)) x a.
        ring_multsys r s
        ==> (module_localequiv r s M (x,a) (x,a) <=>
             x IN group_carrier(FST M) /\ a IN s)`,
  REWRITE_TAC[module_localequiv] THEN MESON_TAC[RING_MULTSYS]);;

let MODULE_LOCALEQUIV_SYM = prove
 (`!r s (M:B group#(A->B->B)) x a y b.
        module_localequiv r s M (x,a) (y,b) <=>
        module_localequiv r s M (y,b) (x,a)`,
  REWRITE_TAC[module_localequiv] THEN MESON_TAC[]);;

let MODULE_LOCALEQUIV_TRANS = prove
 (`!r s (M:B group#(A->B->B)) x a y b z c.
        ring_multsys r s /\ module r M /\
        module_localequiv r s M (x,a) (y,b) /\
        module_localequiv r s M (y,b) (z,c)
        ==> module_localequiv r s M (x,a) (z,c)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; module_localequiv] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:A->bool`; `G:B group`; `e:A->B->B`;
    `x:B`; `a:A`; `y:B`; `b:A`; `z:B`; `c:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `u:A` THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `v:A` THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ring_mul r (ring_mul r u v) (b:A)` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier r /\ v IN ring_carrier r /\
    a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `(e:A->B->B) (ring_mul r u a)` o
    check (free_in `v:A` o concl) o check (is_eq o concl)) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `(e:A->B->B) (ring_mul r v c)` o
    check (free_in `u:A` o concl) o check (is_eq o concl)) THEN
  MODULE_NORM_TAC[]);;

let MODULE_LOCALEQUIV_EQUIV = prove
 (`!r s (M:B group#(A->B->B)) x a y b.
        ring_multsys r s /\ module r M /\
        x IN group_carrier(FST M) /\ a IN s /\
        y IN group_carrier(FST M) /\ b IN s
        ==> (module_localequiv r s M (x,a) (y,b) <=>
             module_localequiv r s M (x,a) = module_localequiv r s M (y,b))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
  EQ_TAC THENL
   [ASM_MESON_TAC[MODULE_LOCALEQUIV_SYM; MODULE_LOCALEQUIV_TRANS];
    DISCH_THEN(MP_TAC o SPECL [`y:B`; `b:A`]) THEN
    ASM_MESON_TAC[MODULE_LOCALEQUIV_REFL]]);;

let MODULE_LOCALEQUIV_NEG = prove
 (`!r s (M:B group#(A->B->B)) x a y b.
        ring_multsys r s /\ module r M /\
        module_localequiv r s M (x,a) (y,b)
        ==> module_localequiv r s M (group_inv (FST M) x,a)
                                    (group_inv (FST M) y,b)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; module_localequiv] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:A->bool`; `G:B group`; `e:A->B->B`;
    `x:B`; `a:A`; `y:B`; `b:A`] THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `u:A` THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_INV] THEN EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN MODULE_NORM_TAC[]);;

let MODULE_LOCALEQUIV_ADD = prove
 (`!r s (M:B group#(A->B->B)) x a x' a' y b y' b'.
        ring_multsys r s /\ module r M /\
        module_localequiv r s M (x,a) (x',a') /\
        module_localequiv r s M (y,b) (y',b')
        ==> module_localequiv r s M
             (group_mul (FST M) (SND M b x) (SND M a y),ring_mul r a b)
             (group_mul (FST M) (SND M b' x') (SND M a' y'),ring_mul r a' b')`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; module_localequiv] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:A->bool`; `G:B group`; `e:A->B->B`;
    `x:B`; `a:A`; `x':B`; `a':A`; `y:B`; `b:A`; `y':B`; `b':A`] THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `u:A` THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `v:A` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier r /\ v IN ring_carrier r /\
    a IN ring_carrier r /\ b IN ring_carrier r /\
    a' IN ring_carrier r /\ b' IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul r a b IN s /\ ring_mul r a' (b':A) IN s`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GROUP_MUL; MATCH_MP MODULE_SMUL th]) THEN
  EXISTS_TAC `ring_mul r u (v:A)` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    AP_TERM `(e:A->B->B) (ring_mul r u (ring_mul r a' a))` o
    check (free_in `v:A` o concl) o check (is_eq o concl)) THEN
  FIRST_X_ASSUM(MP_TAC o
    AP_TERM `(e:A->B->B) (ring_mul r v (ring_mul r b' b))` o
    check (free_in `u:A` o concl) o check (is_eq o concl)) THEN
  MODULE_NORM_TAC[]);;

let MODULE_LOCALEQUIV_SMUL = prove
 (`!r s (M:B group#(A->B->B)) c t c' t' x a x' a'.
        ring_multsys r s /\ module r M /\
        ring_localequiv r s (c,t) (c',t') /\
        module_localequiv r s M (x,a) (x',a')
        ==> module_localequiv r s M (SND M c x,ring_mul r t a)
                                    (SND M c' x',ring_mul r t' a')`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; module_localequiv;
              ring_localequiv] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:A->bool`; `G:B group`; `e:A->B->B`;
    `c:A`; `t:A`; `c':A`; `t':A`; `x:B`; `a:A`; `x':B`; `a':A`] THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `u:A` THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `v:A` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier r /\ v IN ring_carrier r /\
    t IN ring_carrier r /\ t' IN ring_carrier r /\
    a IN ring_carrier r /\ a' IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_mul r u c) t' = ring_mul r (ring_mul r u c') (t:A)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (free_in `ring_sub (r:A ring)` o concl)) THEN
    RING_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul r t a IN s /\ ring_mul r t' (a':A) IN s`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]) THEN
  EXISTS_TAC `ring_mul r u (v:A)` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    AP_TERM `(e:A->B->B) (ring_mul r u (ring_mul r t' c))` o
    check (free_in `v:A` o concl) o check (is_eq o concl)) THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `(e:A->B->B) (ring_mul r v a) x'` o
    AP_TERM `e:A->B->B` o
    check (free_in `c':A` o concl) o check (is_eq o concl)) THEN
  MODULE_NORM_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The operations on fractions are well defined. Two factorization lemmas    *)
(* (LOCALIZATION_FACTOR_1 and LOCALIZATION_FACTOR_2 below, as in             *)
(* ringtheory's construction of ring_localization) turn the compatibility    *)
(* results into functions on the classes.                                    *)
(* ------------------------------------------------------------------------- *)

let LOCALIZATION_FACTOR_1 = prove
 (`!(q:A->B) (q':C->D) P (f:A->C).
        (!x x'. P x /\ P x' /\ q x = q x' ==> q'(f x) = q'(f x'))
        ==> ?g. !x. P x ==> g(q x) = q'(f x)`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[MESON[]
   `(!x:A. P x ==> (g:B->D)(q x) = (q':C->D)((f:A->C) x)) <=>
    (!w x. P x /\ q x = w ==> g w = q'(f x))`] THEN
  REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `w:B` THEN
  ASM_CASES_TAC `?x:A. P x /\ (q:A->B) x = w` THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `x0:A`) THEN
    EXISTS_TAC `(q':C->D)((f:A->C) x0)` THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let LOCALIZATION_FACTOR_2 = prove
 (`!(q1:A->B) (q2:C->D) (q:E->F) P (f:A->C->E).
        (!x x' y y'. P x y /\ P x' y' /\ q1 x = q1 x' /\ q2 y = q2 y'
                     ==> q(f x y) = q(f x' y'))
        ==> ?g. !x y. P x y ==> g (q1 x) (q2 y) = q(f x y)`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[MESON[]
   `(!(x:A) (y:C). P x y
          ==> (g:B->D->F) (q1 x) (q2 y) = (q:E->F)((f:A->C->E) x y)) <=>
    (!w z x y. P x y /\ q1 x = w /\ q2 y = z ==> g w z = q(f x y))`] THEN
  REWRITE_TAC[GSYM SKOLEM_THM] THEN MAP_EVERY X_GEN_TAC [`w:B`; `z:D`] THEN
  ASM_CASES_TAC `?(x:A) (y:C). P x y /\ (q1:A->B) x = w /\ (q2:C->D) y = z`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `x0:A` (X_CHOOSE_TAC `y0:C`)) THEN
    EXISTS_TAC `(q:E->F)((f:A->C->E) x0 y0)` THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let MODULE_LOCALIZATION_NEG_EXISTS = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M
        ==> ?f. !x a. x IN group_carrier(FST M) /\ a IN s
                      ==> f (module_localequiv r s M (x,a)) =
                          module_localequiv r s M (group_inv (FST M) x,a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`module_localequiv r s (M:B group#(A->B->B))`;
    `module_localequiv r s (M:B group#(A->B->B))`;
    `\p:B#A. FST p IN group_carrier(FST(M:B group#(A->B->B))) /\
             SND p IN s`;
    `\p:B#A. group_inv (FST(M:B group#(A->B->B))) (FST p),SND p`]
   LOCALIZATION_FACTOR_1) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `a:A`; `y:B`; `b:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV; GROUP_INV] THEN
    MATCH_MP_TAC MODULE_LOCALEQUIV_NEG THEN
    ASM_SIMP_TAC[MODULE_LOCALEQUIV_EQUIV];
    REWRITE_TAC[]]);;

let MODULE_LOCALIZATION_ADD_EXISTS = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M
        ==> ?f. !x a y b. x IN group_carrier(FST M) /\ a IN s /\
                          y IN group_carrier(FST M) /\ b IN s
                          ==> f (module_localequiv r s M (x,a))
                                (module_localequiv r s M (y,b)) =
                              module_localequiv r s M
                               (group_mul (FST M) (SND M b x) (SND M a y),
                                ring_mul r a b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`module_localequiv r s (M:B group#(A->B->B))`;
    `module_localequiv r s (M:B group#(A->B->B))`;
    `module_localequiv r s (M:B group#(A->B->B))`;
    `\p q:B#A. FST p IN group_carrier(FST(M:B group#(A->B->B))) /\
               SND p IN s /\
               FST q IN group_carrier(FST M) /\ SND q IN s`;
    `\p q:B#A. group_mul (FST(M:B group#(A->B->B)))
                (SND M (SND q) (FST p)) (SND M (SND p) (FST q)),
               ring_mul r (SND p) (SND q)`]
   LOCALIZATION_FACTOR_2) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`x:B`; `a:A`; `x':B`; `a':A`; `y:B`; `b:A`; `y':B`; `b':A`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (FST M) (SND M b x) (SND M a y) IN
        group_carrier(FST(M:B group#(A->B->B))) /\
      group_mul (FST M) (SND M b' x') (SND M a' y') IN
        group_carrier(FST M) /\
      ring_mul r a b IN s /\ ring_mul r a' b' IN s`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_MUL; MODULE_SMUL_GEN; RING_MULTSYS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV] THEN
    MATCH_MP_TAC MODULE_LOCALEQUIV_ADD THEN
    ASM_SIMP_TAC[MODULE_LOCALEQUIV_EQUIV];
    REWRITE_TAC[]]);;

let MODULE_LOCALIZATION_SMUL_EXISTS = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M
        ==> ?f. !c t x a. c IN ring_carrier r /\ t IN s /\
                          x IN group_carrier(FST M) /\ a IN s
                          ==> f (ring_localequiv r s (c,t))
                                (module_localequiv r s M (x,a)) =
                              module_localequiv r s M
                               (SND M c x,ring_mul r t a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_localequiv r (s:A->bool)`;
    `module_localequiv r s (M:B group#(A->B->B))`;
    `module_localequiv r s (M:B group#(A->B->B))`;
    `\(p:A#A) (q:B#A). FST p IN ring_carrier r /\ SND p IN s /\
                       FST q IN group_carrier(FST(M:B group#(A->B->B))) /\
                       SND q IN s`;
    `\(p:A#A) (q:B#A). SND (M:B group#(A->B->B)) (FST p) (FST q),
                       ring_mul r (SND p) (SND q)`]
   LOCALIZATION_FACTOR_2) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`c:A`; `t:A`; `c':A`; `t':A`; `x:B`; `a:A`; `x':B`; `a':A`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `SND M c x IN group_carrier(FST(M:B group#(A->B->B))) /\
      SND M c' x' IN group_carrier(FST M) /\
      ring_mul (r:A ring) t a IN s /\ ring_mul r t' a' IN s`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_SMUL_GEN; RING_MULTSYS]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV] THEN
    MATCH_MP_TAC MODULE_LOCALEQUIV_SMUL THEN
    ASM_SIMP_TAC[MODULE_LOCALEQUIV_EQUIV; RING_LOCALEQUIV_EQUIV];
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The group of fractions and the module S^-1 M over ring_localization r s.  *)
(* ------------------------------------------------------------------------- *)

let localization_group = new_definition
 `localization_group (r:A ring) s (M:B group#(A->B->B)) =
        group({module_localequiv r s M (x,a) |x,a|
                 x IN group_carrier(FST M) /\ a IN s},
              module_localequiv r s M (group_id(FST M),ring_1 r),
              (@f. !x a. x IN group_carrier(FST M) /\ a IN s
                         ==> f (module_localequiv r s M (x,a)) =
                             module_localequiv r s M
                              (group_inv (FST M) x,a)),
              (@f. !x a y b. x IN group_carrier(FST M) /\ a IN s /\
                             y IN group_carrier(FST M) /\ b IN s
                             ==> f (module_localequiv r s M (x,a))
                                   (module_localequiv r s M (y,b)) =
                                 module_localequiv r s M
                                  (group_mul (FST M) (SND M b x) (SND M a y),
                                   ring_mul r a b)))`;;

let module_localization = new_definition
 `module_localization (r:A ring) s (M:B group#(A->B->B)) =
        localization_group r s M,
        (@f. !c t x a. c IN ring_carrier r /\ t IN s /\
                       x IN group_carrier(FST M) /\ a IN s
                       ==> f (ring_localequiv r s (c,t))
                             (module_localequiv r s M (x,a)) =
                           module_localequiv r s M
                            (SND M c x,ring_mul r t a))`;;

let LOCALIZATION_GROUP = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M
        ==> group_carrier(localization_group r s M) =
              {module_localequiv r s M (x,a) |x,a|
                 x IN group_carrier(FST M) /\ a IN s} /\
            group_id(localization_group r s M) =
              module_localequiv r s M (group_id(FST M),ring_1 r) /\
            (!x a. x IN group_carrier(FST M) /\ a IN s
                   ==> group_inv (localization_group r s M)
                         (module_localequiv r s M (x,a)) =
                       module_localequiv r s M (group_inv (FST M) x,a)) /\
            (!x a y b. x IN group_carrier(FST M) /\ a IN s /\
                       y IN group_carrier(FST M) /\ b IN s
                       ==> group_mul (localization_group r s M)
                             (module_localequiv r s M (x,a))
                             (module_localequiv r s M (y,b)) =
                           module_localequiv r s M
                            (group_mul (FST M) (SND M b x) (SND M a y),
                             ring_mul r a b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl localization_group)))))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM localization_group] THEN
  MAP_EVERY ABBREV_TAC
   [`lneg = @f. !x a. x IN group_carrier(FST(M:B group#(A->B->B))) /\ a IN s
                      ==> f (module_localequiv r s M (x,a)) =
                          module_localequiv r s M (group_inv (FST M) x,a)`;
    `ladd = @f. !x a y b. x IN group_carrier(FST(M:B group#(A->B->B))) /\
                          a IN s /\ y IN group_carrier(FST M) /\ b IN s
                          ==> f (module_localequiv r s M (x,a))
                                (module_localequiv r s M (y,b)) =
                              module_localequiv r s M
                               (group_mul (FST M) (SND M b x) (SND M a y),
                                ring_mul r a b)`] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
                MODULE_LOCALIZATION_NEG_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
                MODULE_LOCALIZATION_ADD_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RIGHT_FORALL_IMP_THM; IMP_CONJ; FORALL_IN_GSPEC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN) THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
      MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
    DEEP_ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; GROUP_ID; RING_MULTSYS; RING_MUL;
                      RING_1] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DEEP_ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV; GROUP_INV; GROUP_MUL;
                      GROUP_ID; RING_MULTSYS; RING_MUL; RING_1] THEN
    REWRITE_TAC[module_localequiv] THEN
    DEEP_ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; GROUP_ID; RING_MULTSYS; RING_MUL;
                      RING_1] THEN
    REPEAT(CONJ_TAC ORELSE GEN_TAC ORELSE DISCH_TAC) THEN
    FIRST
     [EXISTS_TAC `ring_1 r:A` THEN
      CONJ_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; MODULE_NORM_TAC[]];
      ASM_SMT_TAC[GROUP_ID; GROUP_INV; GROUP_MUL; RING_MULTSYS]];
    REWRITE_TAC(map (fun th -> BETA_RULE
       (ISPEC `localization_group r s (M:B group#(A->B->B))`
              (GEN_REWRITE_RULE I [FUN_EQ_THM] th)))
      [group_carrier; group_id; group_inv; group_mul]) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

let MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M
        ==> group_carrier(FST(module_localization r s M)) =
              {module_localequiv r s M (x,a) |x,a|
                 x IN group_carrier(FST M) /\ a IN s} /\
            group_id(FST(module_localization r s M)) =
              module_localequiv r s M (group_id(FST M),ring_1 r) /\
            (!x a. x IN group_carrier(FST M) /\ a IN s
                   ==> group_inv (FST(module_localization r s M))
                         (module_localequiv r s M (x,a)) =
                       module_localequiv r s M (group_inv (FST M) x,a)) /\
            (!x a y b. x IN group_carrier(FST M) /\ a IN s /\
                       y IN group_carrier(FST M) /\ b IN s
                       ==> group_mul (FST(module_localization r s M))
                             (module_localequiv r s M (x,a))
                             (module_localequiv r s M (y,b)) =
                           module_localequiv r s M
                            (group_mul (FST M) (SND M b x) (SND M a y),
                             ring_mul r a b)) /\
            (!c t x a. c IN ring_carrier r /\ t IN s /\
                       x IN group_carrier(FST M) /\ a IN s
                       ==> SND(module_localization r s M)
                             (ring_localequiv r s (c,t))
                             (module_localequiv r s M (x,a)) =
                           module_localequiv r s M
                            (SND M c x,ring_mul r t a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[module_localization] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
                MODULE_LOCALIZATION_SMUL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SELECT_RULE) THEN
  ASM_SIMP_TAC[LOCALIZATION_GROUP]);;

let MODULE_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M
        ==> module (ring_localization r s) (module_localization r s M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
                MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM PAIR] THEN REWRITE_TAC[module_def] THEN
  ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER; abelian_group] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM; IMP_CONJ; FORALL_IN_GSPEC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  DEEP_ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; GROUP_ID; RING_MULTSYS; RING_MUL;
                    RING_1; RING_ADD; RING_LOCALIZATION_ADD;
                    RING_LOCALIZATION_MUL; RING_LOCALIZATION_1] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DEEP_ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV; GROUP_INV; GROUP_MUL;
                    GROUP_ID; RING_MULTSYS; RING_MUL; RING_1; RING_ADD] THEN
  REWRITE_TAC[module_localequiv] THEN
  DEEP_ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; GROUP_ID; RING_MULTSYS; RING_MUL;
                    RING_1; RING_ADD] THEN
  REPEAT(CONJ_TAC ORELSE GEN_TAC ORELSE DISCH_TAC) THEN
  FIRST
   [EXISTS_TAC `ring_1 r:A` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; MODULE_NORM_TAC[]];
    ASM_SMT_TAC[GROUP_ID; GROUP_INV; GROUP_MUL; RING_MULTSYS]]);;

(* ------------------------------------------------------------------------- *)
(* The map x |-> x/1, the elements x/a = (1/a)(x/1), and when x/a is zero.   *)
(* If some element of S kills M then S^-1 M is zero, and conversely when M   *)
(* is finitely generated (Atiyah-Macdonald, exercise 3.1); S^-1 M is         *)
(* finitely generated when M is.                                             *)
(* ------------------------------------------------------------------------- *)

let LOCALEQUIV_EQ_TAC =
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  DEEP_ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV; GROUP_INV; GROUP_MUL;
                    GROUP_ID; RING_MULTSYS; RING_MUL; RING_1; RING_ADD] THEN
  REWRITE_TAC[module_localequiv] THEN
  DEEP_ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; GROUP_ID; RING_MULTSYS; RING_MUL;
                    RING_1; RING_ADD] THEN
  REPEAT(CONJ_TAC ORELSE GEN_TAC ORELSE DISCH_TAC) THEN
  FIRST
   [EXISTS_TAC `ring_1 r:A` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[RING_MULTSYS]; MODULE_NORM_TAC[]];
    ASM_MESON_TAC[GROUP_ID; GROUP_INV; GROUP_MUL; RING_MULTSYS]];;

let module_fractionate = new_definition
 `module_fractionate (r:A ring) s (M:B group#(A->B->B)) =
        \x. module_localequiv r s M (x,ring_1 r)`;;

let MODULE_LOCALEQUIV_IN_CARRIER = prove
 (`!r s (M:B group#(A->B->B)) x a.
        ring_multsys r s /\ module r M /\
        x IN group_carrier(FST M) /\ a IN s
        ==> module_localequiv r s M (x,a) IN
            group_carrier(FST(module_localization r s M))`,
  SIMP_TAC[MODULE_LOCALIZATION; IN_ELIM_THM] THEN MESON_TAC[]);;

let MODULE_FRACTIONATE_IN_CARRIER = prove
 (`!r s (M:B group#(A->B->B)) x.
        ring_multsys r s /\ module r M /\ x IN group_carrier(FST M)
        ==> module_fractionate r s M x IN
            group_carrier(FST(module_localization r s M))`,
  SIMP_TAC[module_fractionate; MODULE_LOCALEQUIV_IN_CARRIER; RING_MULTSYS]);;

let MODULE_LOCALIZATION_ELEMENT = prove
 (`!r s (M:B group#(A->B->B)) w.
        ring_multsys r s /\ module r M
        ==> (w IN group_carrier(FST(module_localization r s M)) <=>
             ?x a. x IN group_carrier(FST M) /\ a IN s /\
                   w = module_localequiv r s M (x,a))`,
  SIMP_TAC[MODULE_LOCALIZATION; IN_ELIM_THM] THEN MESON_TAC[]);;

let MODULE_LOCALEQUIV_SPLIT = prove
 (`!r s (M:B group#(A->B->B)) x a.
        ring_multsys r s /\ module r M /\
        x IN group_carrier(FST M) /\ a IN s
        ==> module_localequiv r s M (x,a) =
            SND(module_localization r s M) (ring_localequiv r s (ring_1 r,a))
               (module_fractionate r s M x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[module_fractionate; MODULE_LOCALIZATION; RING_1;
               RING_MULTSYS] THEN
  LOCALEQUIV_EQ_TAC);;

let MODULE_LOCALEQUIV_EQ_0 = prove
 (`!r s (M:B group#(A->B->B)) x a.
        ring_multsys r s /\ module r M /\
        x IN group_carrier(FST M) /\ a IN s
        ==> (module_localequiv r s M (x,a) =
             group_id(FST(module_localization r s M)) <=>
             ?t. t IN s /\ SND M t x = group_id(FST M))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION] THEN
  ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV; GROUP_ID; RING_MULTSYS] THEN
  REWRITE_TAC[module_localequiv] THEN
  ASM_SIMP_TAC[GROUP_ID; RING_MULTSYS] THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN MODULE_NORM_TAC[]);;

let MODULE_FRACTIONATE_EQ_0 = prove
 (`!r s (M:B group#(A->B->B)) x.
        ring_multsys r s /\ module r M /\ x IN group_carrier(FST M)
        ==> (module_fractionate r s M x =
             group_id(FST(module_localization r s M)) <=>
             ?t. t IN s /\ SND M t x = group_id(FST M))`,
  SIMP_TAC[module_fractionate; MODULE_LOCALEQUIV_EQ_0; RING_MULTSYS]);;

let MODULE_HOMOMORPHISM_FRACTIONATE = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M
        ==> module_homomorphism r
             (M,(FST(module_localization r s M),
                 \c. SND(module_localization r s M) (ring_fractionate r s c)))
             (module_fractionate r s M)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN) THEN
  ASM_SIMP_TAC[module_fractionate; ring_fractionate; MODULE_LOCALIZATION;
               RING_1; RING_MULTSYS; GROUP_MUL] THEN
  REPEAT STRIP_TAC THEN LOCALEQUIV_EQ_TAC);;

let TRIVIAL_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)) a.
        ring_multsys r s /\ module r M /\ a IN s /\
        a IN module_annihilator r M
        ==> trivial_group(FST(module_localization r s M))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_SING] THEN
  X_GEN_TAC `w:B#A->bool` THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `b:A`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_LOCALEQUIV_EQ_0] THEN EXISTS_TAC `a:A` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(a:A) IN module_annihilator r (M:B group#(A->B->B))` THEN
  REWRITE_TAC[MODULE_ANNIHILATOR_ALT; IN_ELIM_THM] THEN ASM_SIMP_TAC[]);;

let TRIVIAL_MODULE_LOCALIZATION_EQ = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M /\ finitely_generated_module r M
        ==> (trivial_group(FST(module_localization r s M)) <=>
             ?a. a IN s /\ a IN module_annihilator r M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:A->bool`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC; ASM_MESON_TAC[TRIVIAL_MODULE_LOCALIZATION]] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC o
    REWRITE_RULE[finitely_generated_module]) THEN
  SUBGOAL_THEN `(s:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_multsys]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN g ==> ?t. t IN s /\ (e:A->B->B) t x = group_id G`
  MP_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`; `x:B`]
      MODULE_FRACTIONATE_EQ_0) THEN
    ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `trivial_group(FST(module_localization r s (G:B group,e:A->B->B)))` THEN
    REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_SING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC MODULE_FRACTIONATE_IN_CARRIER THEN ASM_REWRITE_TAC[FST];
    DISCH_THEN(X_CHOOSE_TAC `t:B->A` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  EXISTS_TAC `ring_product r g (t:B->A)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[]
     (ISPECL [`r:A ring`; `\x:A. x IN s`] RING_PRODUCT_CLOSED)) THEN
    ASM_MESON_TAC[RING_1_IN_MULTSYS; RING_MUL_IN_MULTSYS];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_ANNIHILATOR_ALT; FST; SND; IN_ELIM_THM; RING_PRODUCT] THEN
  SUBGOAL_THEN
   `module_span r (G,e) g SUBSET
    {x | x IN group_carrier G /\
         (e:A->B->B) (ring_product r g t) x IN {group_id G}}`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_SMUL_PREIMAGE THEN
      ASM_SIMP_TAC[RING_PRODUCT; SUBMODULE_TRIVIAL];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `g = (x:B) INSERT (g DELETE x)` SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!y:B. y IN g ==> (t:B->A) y IN ring_carrier r`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DELETE; IN_DELETE] THEN
    FIRST_ASSUM(fun th -> ONCE_REWRITE_TAC[MATCH_MP RING_MUL_SYM
     (CONJ (MP (SPEC `x:B` th) (ASSUME `(x:B) IN g`))
           (ISPECL [`r:A ring`; `g DELETE (x:B)`; `t:B->A`]
                   RING_PRODUCT))]) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th; MATCH_MP MODULE_SMUL_ID th;
                   RING_PRODUCT]);
    ASM_REWRITE_TAC[] THEN SET_TAC[]]);;

let FINITELY_GENERATED_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M /\ finitely_generated_module r M
        ==> finitely_generated_module (ring_localization r s)
              (module_localization r s M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `s:A->bool`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC o
    REWRITE_RULE[finitely_generated_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`]
    MODULE_MODULE_LOCALIZATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`]
    MODULE_HOMOMORPHISM_FRACTIONATE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`]
    MODULE_FRACTIONATE_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`]
    MODULE_LOCALIZATION_ELEMENT) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`]
    MODULE_LOCALEQUIV_SPLIT) THEN
  ASM_REWRITE_TAC[FST] THEN
  SPEC_TAC(`module_fractionate r s (G:B group,e:A->B->B)`,
           `h:B->B#A->bool`) THEN
  SPEC_TAC(`module_localization r s (G:B group,e:A->B->B)`,
           `L:(B#A->bool)group#((A#A->bool)->(B#A->bool)->(B#A->bool))`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`G':(B#A->bool)group`; `e':(A#A->bool)->(B#A->bool)->(B#A->bool)`;
    `h:B->B#A->bool`] THEN
  DISCH_THEN(LABEL_TAC "split") THEN DISCH_THEN(LABEL_TAC "elt") THEN
  REPEAT DISCH_TAC THEN REWRITE_TAC[finitely_generated_module] THEN
  EXISTS_TAC `IMAGE (h:B->B#A->bool) g` THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM SET_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
  MP_TAC(ISPECL [`ring_localization r s:(A#A->bool)ring`;
                 `(G':(B#A->bool)group,
                   e':(A#A->bool)->(B#A->bool)->(B#A->bool))`;
                 `IMAGE (h:B->B#A->bool) g`] SUBMODULE_MODULE_SPAN) THEN
  ASM_REWRITE_TAC[submodule] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_span r (G:B group,e:A->B->B) g SUBSET
    {x | x IN group_carrier G /\
         (h:B->B#A->bool) x IN
         module_span (ring_localization r s) (G',e') (IMAGE h g)}`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE THEN
      MAP_EVERY EXISTS_TAC
       [`G':(B#A->bool)group`;
        `\c. (e':(A#A->bool)->(B#A->bool)->(B#A->bool))
             (ring_fractionate r s c)`] THEN
      ASM_REWRITE_TAC[submodule] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
        EXISTS_TAC `ring_localization r s:(A#A->bool)ring` THEN
        ASM_REWRITE_TAC[ETA_AX];
        ASM_SMT_TAC[RING_FRACTIONATE_IN_CARRIER]];
      MP_TAC(ISPECL [`ring_localization r s:(A#A->bool)ring`;
                     `G':(B#A->bool)group`;
                     `e':(A#A->bool)->(B#A->bool)->(B#A->bool)`;
                     `IMAGE (h:B->B#A->bool) g`] MODULE_SPAN_SUPERSET) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[]];
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_TAC] THEN
  X_GEN_TAC `w:B#A->bool` THEN
  REMOVE_THEN "elt" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
  REMOVE_THEN "split" (fun th -> ASM_SIMP_TAC[th]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* The universal property: an r-linear map from M into an S^-1 r-module P,   *)
(* viewed as an r-module by restriction along ring_fractionate, extends      *)
(* uniquely to an S^-1 r-linear map from S^-1 M, by x/a |-> (1/a) f(x).      *)
(* ------------------------------------------------------------------------- *)

let RING_LOCALEQUIV_EQ_TAC =
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  REWRITE_TAC[ring_fractionate] THEN
  DEEP_ASM_SIMP_TAC[RING_LOCALIZATION_MUL; RING_LOCALIZATION_ADD;
                    RING_LOCALIZATION_1; RING_MUL; RING_ADD; RING_1;
                    RING_MULTSYS] THEN
  DEEP_ASM_SIMP_TAC[GSYM RING_LOCALEQUIV_EQUIV; RING_MUL; RING_ADD; RING_1;
                    RING_MULTSYS] THEN
  REWRITE_TAC[ring_localequiv] THEN
  DEEP_ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_1; RING_MULTSYS] THEN
  EXISTS_TAC `ring_1 r:A` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  RING_TAC THEN ASM_SIMP_TAC[];;

let MODULE_LOCALIZATION_HOMOMORPHISM_EQ = prove
 (`!r s (M:B group#(A->B->B)) (P:C group#((A#A->bool)->C->C)) g g'.
        ring_multsys r s /\ module r M /\
        module_homomorphism (ring_localization r s)
          (module_localization r s M,P) g /\
        module_homomorphism (ring_localization r s)
          (module_localization r s M,P) g' /\
        (!x. x IN group_carrier(FST M)
             ==> g(module_fractionate r s M x) =
                 g'(module_fractionate r s M x))
        ==> !w. w IN group_carrier(FST(module_localization r s M))
                ==> g w = g' w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`w:B#A->bool`; `x:B`; `a:A`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_LOCALEQUIV_SPLIT] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_GEN]) THEN
  ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER; RING_LOCALEQUIV_IN_CARRIER;
               RING_MULTSYS; RING_1]);;

let MODULE_LOCALIZATION_UNIVERSAL = prove
 (`!r s (M:B group#(A->B->B)) (P:C group#((A#A->bool)->C->C)) f.
        ring_multsys r s /\ module r M /\
        module (ring_localization r s) P /\
        module_homomorphism r
          (M,(FST P,\c. SND P (ring_fractionate r s c))) f
        ==> ?g. module_homomorphism (ring_localization r s)
                  (module_localization r s M,P) g /\
                !x. x IN group_carrier(FST M)
                    ==> g(module_fractionate r s M x) = f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                 FORALL_IN_IMAGE; FST; SND] o
    check (free_in `f:B->C` o concl)) THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL [`ring_localization r (s:A->bool)`;
                   `FST(P:C group#((A#A->bool)->C->C))`;
                   `SND(P:C group#((A#A->bool)->C->C))`] th))
   [MODULE_SMUL; MODULE_SMUL_MUL; MODULE_MUL_SMUL; MODULE_1_SMUL] THEN
  ASM_REWRITE_TAC[PAIR] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`module_localequiv r s (M:B group#(A->B->B))`;
    `\y:C. y`;
    `\p:B#A. FST p IN group_carrier(FST(M:B group#(A->B->B))) /\
             SND p IN s`;
    `\p:B#A. SND (P:C group#((A#A->bool)->C->C))
               (ring_localequiv r s (ring_1 r,SND p)) ((f:B->C) (FST p))`]
   LOCALIZATION_FACTOR_1) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `a:A`; `y:B`; `b:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV] THEN
    REWRITE_TAC[module_localequiv] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `f:B->C` o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    DISCH_THEN(MP_TAC o AP_TERM
     `SND (P:C group#((A#A->bool)->C->C))
          (ring_localequiv r s (ring_1 r,ring_mul r (ring_mul r u a) b))`) THEN
    SUBGOAL_THEN
     `ring_localequiv (r:A ring) s (ring_1 r,a) =
      ring_mul (ring_localization r s)
       (ring_localequiv r s (ring_1 r,ring_mul r (ring_mul r u a) b))
       (ring_fractionate r s (ring_mul r u b)) /\
      ring_localequiv r s (ring_1 r,b) =
      ring_mul (ring_localization r s)
       (ring_localequiv r s (ring_1 r,ring_mul r (ring_mul r u a) b))
       (ring_fractionate r s (ring_mul r u a))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN CONV_TAC SYM_CONV THEN RING_LOCALEQUIV_EQ_TAC; ALL_TAC] THEN
    DEEP_ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER; RING_FRACTIONATE_IN_CARRIER;
                      RING_MUL; RING_1; RING_MULTSYS];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:(B#A->bool)->C`) THEN
  EXISTS_TAC `g:(B#A->bool)->C` THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
                MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN o
    check (fun th ->
      concl th = `module (r:A ring) (M:B group#(A->B->B))`)) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM; IMP_CONJ; FORALL_IN_GSPEC] THEN
  DEEP_ASM_SIMP_TAC[module_fractionate; RING_LOCALEQUIV_IN_CARRIER;
                    RING_MULTSYS; RING_1; RING_MUL; GROUP_MUL] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN
     `ring_localequiv (r:A ring) s (ring_1 r,a) =
      ring_mul (ring_localization r s)
       (ring_localequiv r s (ring_1 r,ring_mul r a a'))
       (ring_fractionate r s a') /\
      ring_localequiv r s (ring_1 r,a') =
      ring_mul (ring_localization r s)
       (ring_localequiv r s (ring_1 r,ring_mul r a a'))
       (ring_fractionate r s a)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN CONV_TAC SYM_CONV THEN RING_LOCALEQUIV_EQ_TAC;
      DEEP_ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER;
                        RING_FRACTIONATE_IN_CARRIER;
                        RING_MUL; RING_1; RING_MULTSYS]];
    SUBGOAL_THEN
     `ring_mul (ring_localization r s)
       (ring_localequiv r s (ring_1 r,ring_mul r b a'))
       (ring_fractionate r s a) =
      ring_mul (ring_localization (r:A ring) s)
       (ring_localequiv r s (a,b)) (ring_localequiv r s (ring_1 r,a'))`
    MP_TAC THENL [RING_LOCALEQUIV_EQ_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `(f:B->C) x` o
      AP_TERM `SND (P:C group#((A#A->bool)->C->C))`) THEN
    DEEP_ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER; RING_FRACTIONATE_IN_CARRIER;
                      RING_MUL; RING_1; RING_MULTSYS];
    ASM_SIMP_TAC[GSYM RING_LOCALIZATION_1]]);;

(* ------------------------------------------------------------------------- *)
(* S^-1 M is the base change of M along r -> S^-1 r: c (x) x |-> c (x/1).    *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_LOCALIZATION_BASE_CHANGE = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M
        ==> ?k. module_isomorphism (ring_localization r s)
                 (base_change_module (r,ring_localization r s)
                    (ring_fractionate r s) M,
                  module_localization r s M) k /\
                !c x. c IN ring_carrier(ring_localization r s) /\
                      x IN group_carrier(FST M)
                      ==> k(module_tensor r
                             (algebra_module (r,ring_localization r s)
                                             (ring_fractionate r s),M) c x) =
                          SND(module_localization r s M) c
                             (module_fractionate r s M x)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:A->bool`; `G:B group`; `e:A->B->B`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`]
                MODULE_MODULE_LOCALIZATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`]
                MODULE_HOMOMORPHISM_FRACTIONATE) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_localization r (s:A->bool)`;
                 `ring_fractionate r (s:A->bool)`; `(G:B group,e:A->B->B)`]
                MODULE_BASE_CHANGE_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_localization r (s:A->bool)`;
                 `ring_fractionate r (s:A->bool)`; `(G:B group,e:A->B->B)`]
                MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_localization r (s:A->bool)`;
    `ring_fractionate r (s:A->bool)`; `G:B group`; `e:A->B->B`;
    `FST(module_localization r s (G:B group,e:A->B->B))`;
    `SND(module_localization r s (G:B group,e:A->B->B))`;
    `module_fractionate r s (G:B group,e:A->B->B)`] BASE_CHANGE_LIFT) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  ABBREV_TAC
   `fwd = tensor_lift r
           (algebra_module (r,ring_localization r s) (ring_fractionate r s),
            (G:B group,e:A->B->B))
           (FST(module_localization r s (G,e)),
            (\a. SND(module_localization r s (G,e)) (ring_fractionate r s a)))
           (\c x. SND(module_localization r s (G,e)) c
                    (module_fractionate r s (G,e) x))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`;
    `base_change_module (r,ring_localization r s) (ring_fractionate r s)
                        (G:B group,e:A->B->B)`;
    `module_tensor r
      (algebra_module (r,ring_localization r s) (ring_fractionate r s),
       (G:B group,e:A->B->B)) (ring_1(ring_localization r s))`]
   MODULE_LOCALIZATION_UNIVERSAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bwd:(B#A->bool)->(((A#A->bool)#B->A)->bool)`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `fwd:(((A#A->bool)#B->A)->bool)->(B#A->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_localization r (s:A->bool)`;
                 `module_localization r s (G:B group,e:A->B->B)`]
                MODULE_1_SMUL_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`ring_localization r (s:A->bool)`;
    `base_change_module (r,ring_localization r s) (ring_fractionate r s)
                        (G:B group,e:A->B->B)`;
    `module_localization r s (G:B group,e:A->B->B)`;
    `fwd:(((A#A->bool)#B->A)->bool)->(B#A->bool)`;
    `bwd:(B#A->bool)->(((A#A->bool)#B->A)->bool)`]
   MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `ring_localization r (s:A->bool)`;
        `ring_fractionate r (s:A->bool)`; `G:B group`; `e:A->B->B`;
        `FST(base_change_module (r,ring_localization r s)
                (ring_fractionate r s) (G:B group,e:A->B->B))`;
        `SND(base_change_module (r,ring_localization r s)
                (ring_fractionate r s) (G:B group,e:A->B->B))`;
        `(bwd:(B#A->bool)->(((A#A->bool)#B->A)->bool)) o
         (fwd:(((A#A->bool)#B->A)->bool)->(B#A->bool))`;
        `\z:((A#A->bool)#B->A)->bool. z`]
       BASE_CHANGE_MODULE_HOMOMORPHISM_EQ) THEN
      ASM_REWRITE_TAC[PAIR; o_THM; MODULE_HOMOMORPHISM_ID] THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
          EXISTS_TAC `module_localization r s (G:B group,e:A->B->B)` THEN
          ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[RING_1; MODULE_FRACTIONATE_IN_CARRIER]];
        SIMP_TAC[]];
      MP_TAC(ISPECL
       [`r:A ring`; `s:A->bool`; `(G:B group,e:A->B->B)`;
        `module_localization r s (G:B group,e:A->B->B)`;
        `(fwd:(((A#A->bool)#B->A)->bool)->(B#A->bool)) o
         (bwd:(B#A->bool)->(((A#A->bool)#B->A)->bool))`;
        `\w:B#A->bool. w`]
       MODULE_LOCALIZATION_HOMOMORPHISM_EQ) THEN
      ASM_REWRITE_TAC[o_THM; MODULE_HOMOMORPHISM_ID] THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
          EXISTS_TAC
           `base_change_module (r,ring_localization r s) (ring_fractionate r s)
                               (G:B group,e:A->B->B)` THEN
          ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[RING_1; MODULE_FRACTIONATE_IN_CARRIER]];
        SIMP_TAC[]]];
    SIMP_TAC[]]);;

let ISOMORPHIC_LOCALIZATION_BASE_CHANGE = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M
        ==> isomorphic_module (ring_localization r s)
             (module_localization r s M,
              base_change_module (r,ring_localization r s)
                                 (ring_fractionate r s) M)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
  ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_BASE_CHANGE_MODULE THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE];
    REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
    ASM_MESON_TAC[MODULE_ISOMORPHISM_LOCALIZATION_BASE_CHANGE]]);;

(* ------------------------------------------------------------------------- *)
(* Functoriality: u : M -> N induces S^-1 u : S^-1 M -> S^-1 N, with         *)
(* x/a |-> (u x)/a.                                                          *)
(* ------------------------------------------------------------------------- *)

let module_localization_map = new_definition
 `module_localization_map (r:A ring) s (M:B group#(A->B->B))
                          (N:C group#(A->C->C)) (u:B->C) =
        RESTRICTION (group_carrier(FST(module_localization r s M)))
         (@g. module_homomorphism (ring_localization r s)
                (module_localization r s M,module_localization r s N) g /\
              !x. x IN group_carrier(FST M)
                  ==> g(module_fractionate r s M x) =
                      module_fractionate r s N (u x))`;;

let MODULE_LOCALIZATION_MAP = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)) u.
        ring_multsys r s /\ module r M /\ module r N /\
        module_homomorphism r (M,N) u
        ==> module_homomorphism (ring_localization r s)
             (module_localization r s M,module_localization r s N)
             (module_localization_map r s M N u) /\
            (!x a. x IN group_carrier(FST M) /\ a IN s
                   ==> module_localization_map r s M N u
                         (module_localequiv r s M (x,a)) =
                       module_localequiv r s N (u x,a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
    `module_localization r s (N:C group#(A->C->C))`;
    `module_fractionate r s (N:C group#(A->C->C)) o (u:B->C)`]
   MODULE_LOCALIZATION_UNIVERSAL) THEN
  ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION; o_THM] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `N:C group#(A->C->C)` THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_FRACTIONATE];
    DISCH_THEN(MP_TAC o SELECT_RULE)] THEN
  REWRITE_TAC[GSYM module_localization_map] THEN
  ABBREV_TAC
   `g = @g. module_homomorphism (ring_localization r s)
              (module_localization r s M,
               module_localization r s (N:C group#(A->C->C))) g /\
            !x. x IN group_carrier(FST(M:B group#(A->B->B)))
                ==> g(module_fractionate r s M x) =
                    module_fractionate r s N ((u:B->C) x)` THEN
  STRIP_TAC THEN REWRITE_TAC[module_localization_map] THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_RESTRICTION_GEN;
               MODULE_MODULE_LOCALIZATION] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(u:B->C) x IN group_carrier(FST(N:C group#(A->C->C)))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> concl th =
        `module_homomorphism r (M:B group#(A->B->B),N:C group#(A->C->C))
                             (u:B->C)`)) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED; MODULE_LOCALEQUIV_IN_CARRIER;
               MODULE_LOCALEQUIV_SPLIT] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
    [MODULE_HOMOMORPHISM_GEN] o
    check (fun th -> free_in `g:(B#A->bool)->(C#A->bool)` (concl th) &&
                     not (is_forall(concl th)))) THEN
  ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER; RING_LOCALEQUIV_IN_CARRIER;
               RING_1; RING_MULTSYS]);;

(* ------------------------------------------------------------------------- *)
(* Exactness: localization preserves injections, surjections and exactness.  *)
(* ------------------------------------------------------------------------- *)

let MODULE_LOCALIZATION_MAP_MONOMORPHISM = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)) u.
        ring_multsys r s /\ module r M /\ module r N /\
        module_monomorphism r (M,N) u
        ==> module_monomorphism (ring_localization r s)
             (module_localization r s M,module_localization r s N)
             (module_localization_map r s M N u)`,
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `u:B->C`] MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`w:B#A->bool`; `w':B#A->bool`] THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(M:B group#(A->B->B)))
        ==> (u:B->C) z IN group_carrier(FST(N:C group#(A->C->C)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> concl th =
        `module_homomorphism r (M:B group#(A->B->B),N:C group#(A->C->C))
                             (u:B->C)`)) THEN
    SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV] THEN
  REWRITE_TAC[module_localequiv] THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN o
    check (fun th -> concl th = `module (r:A ring) (M:B group#(A->B->B))`)) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
    check (fun th -> concl th =
      `module_homomorphism r (M:B group#(A->B->B),N:C group#(A->C->C))
                           (u:B->C)`)) THEN
  ASM_SIMP_TAC[RING_MUL]);;

let MODULE_LOCALIZATION_MAP_EPIMORPHISM = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)) u.
        ring_multsys r s /\ module r M /\ module r N /\
        module_epimorphism r (M,N) u
        ==> module_epimorphism (ring_localization r s)
             (module_localization r s M,module_localization r s N)
             (module_localization_map r s M N u)`,
  REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `u:B->C`] MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> concl th =
        `module_homomorphism (ring_localization r s)
          (module_localization r s (M:B group#(A->B->B)),
           module_localization r s (N:C group#(A->C->C)))
          (module_localization_map r s M N (u:B->C))`)) THEN
    SIMP_TAC[GROUP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`w:C#A->bool`; `y:C`; `b:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?x. x IN group_carrier(FST(M:B group#(A->B->B))) /\
                    (u:B->C) x = y`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `module_localequiv r s (M:B group#(A->B->B)) (x,b)` THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

let MODULE_LOCALIZATION_MAP_EXACTNESS = prove
 (`!r s (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     u v.
        ring_multsys r s /\ module r M1 /\ module r M2 /\ module r M3 /\
        module_exactness r (M1,M2,M3) (u,v)
        ==> module_exactness (ring_localization r s)
             (module_localization r s M1,module_localization r s M2,
              module_localization r s M3)
             (module_localization_map r s M1 M2 u,
              module_localization_map r s M2 M3 v)`,
  REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M1:B group#(A->B->B)`;
                 `M2:C group#(A->C->C)`; `u:B->C`] MODULE_LOCALIZATION_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M2:C group#(A->C->C)`;
                 `M3:D group#(A->D->D)`; `v:C->D`] MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(M1:B group#(A->B->B)))
         ==> (u:B->C) x IN group_carrier(FST(M2:C group#(A->C->C)))) /\
    (!y. y IN group_carrier(FST M2)
         ==> (v:C->D) y IN group_carrier(FST(M3:D group#(A->D->D)))) /\
    (!x. x IN group_carrier(FST M1) ==> v(u x) = group_id(FST M3)) /\
    (!y. y IN group_carrier(FST M2) /\ v y = group_id(FST M3)
         ==> ?x. x IN group_carrier(FST M1) /\ u x = y)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_image (FST(M1:B group#(A->B->B)),FST(M2:C group#(A->C->C)))
                  (u:B->C) =
      group_kernel (FST M2,FST(M3:D group#(A->D->D))) (v:C->D)` THEN
    REWRITE_TAC[group_image; group_kernel; EXTENSION; IN_IMAGE;
                IN_ELIM_THM] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> can (term_match []
        `module_homomorphism (r:A ring) (X,Y) (f:P->Q)`) (concl th)))) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_image; group_kernel] THEN
  GEN_REWRITE_TAC I [GSYM SUBSET_ANTISYM_EQ] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN o
    check (fun th ->
      concl th = `module (r:A ring) (M2:C group#(A->C->C))`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN o
    check (fun th ->
      concl th = `module (r:A ring) (M3:D group#(A->D->D))`)) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`w1:B#A->bool`; `x:B`; `a:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MODULE_LOCALEQUIV_IN_CARRIER; GROUP_ID;
                 MODULE_LOCALEQUIV_EQ_0] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_1 r:A` THEN ASM_SIMP_TAC[RING_MULTSYS] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(M3:D group#(A->D->D))`;
                   `SND(M3:D group#(A->D->D))`] MODULE_SMUL_ID) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[RING_MULTSYS];
    ALL_TAC] THEN
  X_GEN_TAC `w:C#A->bool` THEN REWRITE_TAC[IN_IMAGE] THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`y:C`; `b:A`] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (free_in
    `group_id(FST(module_localization r s (M3:D group#(A->D->D))))` o
    concl)) THEN
  ASM_SIMP_TAC[MODULE_LOCALEQUIV_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
    check (fun th -> concl th =
      `module_homomorphism r (M2:C group#(A->C->C),M3:D group#(A->D->D))
                           (v:C->D)`)) THEN
  SUBGOAL_THEN
   `?x. x IN group_carrier(FST(M1:B group#(A->B->B))) /\
        (u:B->C) x = SND (M2:C group#(A->C->C)) t y`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `group_id(FST(M3:D group#(A->D->D)))`)) (concl th) &&
      is_forall(concl th) && is_exists(rand(snd(strip_forall(concl th)))))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `module_localequiv r s (M1:B group#(A->B->B))
                (x,ring_mul r t b)` THEN
  ASM_SIMP_TAC[RING_MULTSYS] THEN
  CONJ_TAC THENL [LOCALEQUIV_EQ_TAC; ASM_MESON_TAC[RING_MULTSYS]]);;

let SHORT_EXACT_MODULE_SEQUENCE_LOCALIZATION = prove
 (`!r s (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     u v.
        ring_multsys r s /\ module r M1 /\ module r M2 /\ module r M3 /\
        short_exact_module_sequence r (M1,M2,M3) (u,v)
        ==> short_exact_module_sequence (ring_localization r s)
             (module_localization r s M1,module_localization r s M2,
              module_localization r s M3)
             (module_localization_map r s M1 M2 u,
              module_localization_map r s M2 M3 v)`,
  SIMP_TAC[SHORT_EXACT_MODULE_SEQUENCE_GEN;
           MODULE_LOCALIZATION_MAP_MONOMORPHISM;
           MODULE_LOCALIZATION_MAP_EPIMORPHISM;
           MODULE_LOCALIZATION_MAP_EXACTNESS]);;

(* ------------------------------------------------------------------------- *)
(* Local-global principles, localizing at the complements of maximal ideals. *)
(* ------------------------------------------------------------------------- *)

let MODULE_EQ_0_LOCAL = prove
 (`!r (M:B group#(A->B->B)) x.
        module r M /\ x IN group_carrier(FST M)
        ==> (x = group_id(FST M) <=>
             !m. maximal_ideal r m
                 ==> module_fractionate r (ring_carrier r DIFF m) M x =
                     group_id(FST(module_localization r
                                   (ring_carrier r DIFF m) M)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] MODULE_1_SMUL_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`] MODULE_SMUL_ID) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  EQ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_MAXIMAL_COMPLEMENT) THEN
    ASM_SIMP_TAC[MODULE_FRACTIONATE_EQ_0; GROUP_ID] THEN
    EXISTS_TAC `ring_1 r:A` THEN ASM_SIMP_TAC[IN_DIFF; RING_1] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
    SIMP_TAC[PROPER_IDEAL];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `{a | a IN ring_carrier r /\
          SND (M:B group#(A->B->B)) a x = group_id(FST M)}`]
   MAXIMAL_SUPERIDEAL_EXISTS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[PROPER_IDEAL; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_1] THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                   `{group_id(FST(M:B group#(A->B->B)))}`; `x:B`]
                  RING_IDEAL_MODULE_CONDUCTOR) THEN
    REWRITE_TAC[IN_SING] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`] SUBMODULE_TRIVIAL) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:A->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_MAXIMAL_COMPLEMENT) THEN
  ASM_SIMP_TAC[MODULE_FRACTIONATE_EQ_0] THEN
  REWRITE_TAC[NOT_EXISTS_THM; IN_DIFF] THEN
  X_GEN_TAC `t:A` THEN STRIP_TAC THEN
  UNDISCH_TAC `~((t:A) IN m)` THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
    check (fun th ->
      is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "SUBSET")) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

let MODULE_TRIVIAL_LOCAL = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (trivial_group(FST M) <=>
             !m. maximal_ideal r m
                 ==> trivial_group(FST(module_localization r
                                        (ring_carrier r DIFF m) M)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[trivial_group] THEN EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_MAXIMAL_COMPLEMENT) THEN
    MATCH_MP_TAC(SET_RULE
     `!s c:Z. c IN s /\ (!x. x IN s ==> x = c) ==> s = {c}`) THEN
    REWRITE_TAC[GROUP_ID] THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`w:B#A->bool`; `x:B`; `a:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MODULE_LOCALEQUIV_EQ_0] THEN
    EXISTS_TAC `ring_1 r:A` THEN
    REWRITE_TAC[IN_DIFF; RING_1] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
      SIMP_TAC[PROPER_IDEAL];
      SUBGOAL_THEN `x = group_id(FST(M:B group#(A->B->B)))` SUBST1_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                     `SND(M:B group#(A->B->B))`] MODULE_SMUL_ID) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[RING_1]];
    DISCH_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `!s c:Z. c IN s /\ (!x. x IN s ==> x = c) ==> s = {c}`) THEN
    REWRITE_TAC[GROUP_ID] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `x:B`]
                  MODULE_EQ_0_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_MAXIMAL_COMPLEMENT) THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF (m:A->bool)`;
                   `M:B group#(A->B->B)`; `x:B`]
                  MODULE_FRACTIONATE_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[]]);;

let MODULE_MONOMORPHISM_LOCAL = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) u.
        module r M /\ module r N /\ module_homomorphism r (M,N) u
        ==> (module_monomorphism r (M,N) u <=>
             !m. maximal_ideal r m
                 ==> module_monomorphism
                      (ring_localization r (ring_carrier r DIFF m))
                      (module_localization r (ring_carrier r DIFF m) M,
                       module_localization r (ring_carrier r DIFF m) N)
                      (module_localization_map r (ring_carrier r DIFF m)
                                               M N u))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_LOCALIZATION_MAP_MONOMORPHISM THEN
    ASM_SIMP_TAC[RING_MULTSYS_MAXIMAL_COMPLEMENT];
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (fun th -> concl th =
      `module_homomorphism r (M:B group#(A->B->B),N:C group#(A->C->C))
                           (u:B->C)`)) THEN
  SUBGOAL_THEN `group_div (FST M) x y = group_id(FST(M:B group#(A->B->B)))`
  MP_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[GROUP_DIV_EQ_ID]] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                 `group_div (FST(M:B group#(A->B->B))) x y`]
                MODULE_EQ_0_LOCAL) THEN
  ASM_SIMP_TAC[GROUP_DIV] THEN DISCH_THEN(K ALL_TAC) THEN
  X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_MAXIMAL_COMPLEMENT) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:A->bool`) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF (m:A->bool)`;
                 `M:B group#(A->B->B)`; `N:C group#(A->C->C)`; `u:B->C`]
                MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER; GROUP_ID; GROUP_DIV] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism] o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (fun th -> can (find_term ((=)
      `module_localization_map r (ring_carrier r DIFF (m:A->bool))
          (M:B group#(A->B->B)) (N:C group#(A->C->C)) (u:B->C)`)) (concl th) &&
      not(is_forall(concl th)))) THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
    check (fun th -> concl th =
      `group_homomorphism (FST(M:B group#(A->B->B)),FST(N:C group#(A->C->C)))
                          (u:B->C)`)) THEN
  ASM_SIMP_TAC[module_fractionate; RING_MULTSYS; GROUP_DIV; GROUP_DIV_REFL;
               MODULE_LOCALIZATION]);;

let MODULE_EPIMORPHISM_LOCAL = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) u.
        module r M /\ module r N /\ module_homomorphism r (M,N) u
        ==> (module_epimorphism r (M,N) u <=>
             !m. maximal_ideal r m
                 ==> module_epimorphism
                      (ring_localization r (ring_carrier r DIFF m))
                      (module_localization r (ring_carrier r DIFF m) M,
                       module_localization r (ring_carrier r DIFF m) N)
                      (module_localization_map r (ring_carrier r DIFF m)
                                               M N u))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_LOCALIZATION_MAP_EPIMORPHISM THEN
    ASM_SIMP_TAC[RING_MULTSYS_MAXIMAL_COMPLEMENT];
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (fun th -> concl th =
      `module_homomorphism r (M:B group#(A->B->B),N:C group#(A->C->C))
                           (u:B->C)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
    check (fun th -> concl th =
      `module_homomorphism r (M:B group#(A->B->B),N:C group#(A->C->C))
                           (u:B->C)`)) THEN
  REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> concl th =
        `group_homomorphism (FST(M:B group#(A->B->B)),
                             FST(N:C group#(A->C->C))) (u:B->C)`)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`; `FST(N:C group#(A->C->C))`;
                 `SND(N:C group#(A->C->C))`; `u:B->C`]
                SUBMODULE_GROUP_IMAGE) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`;
                 `group_image (FST(M:B group#(A->B->B)),
                               FST(N:C group#(A->C->C))) (u:B->C)`;
                 `y:C`] RING_IDEAL_MODULE_CONDUCTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`] MODULE_1_SMUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `ring_1 r IN
    {a | a IN ring_carrier r /\
         SND (N:C group#(A->C->C)) a y IN
         group_image (FST(M:B group#(A->B->B)),FST N) (u:B->C)}`
  THENL
   [POP_ASSUM MP_TAC THEN ASM_SIMP_TAC[IN_ELIM_THM; group_image];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `{a | a IN ring_carrier r /\
          SND (N:C group#(A->C->C)) a y IN
          group_image (FST(M:B group#(A->B->B)),FST N) (u:B->C)}`]
   MAXIMAL_SUPERIDEAL_EXISTS) THEN
  ASM_REWRITE_TAC[PROPER_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:A->bool` o check (is_forall o concl) o
    check (free_in `module_localization_map:A ring->(A->bool)->
                      B group#(A->B->B)->C group#(A->C->C)->(B->C)->
                      (B#A->bool)->(C#A->bool)` o concl)) THEN
  ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_MAXIMAL_COMPLEMENT) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF (m:A->bool)`;
                 `M:B group#(A->B->B)`; `N:C group#(A->C->C)`; `u:B->C`]
                MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_fractionate r (ring_carrier r DIFF m) (N:C group#(A->C->C)) y IN
    IMAGE (module_localization_map r (ring_carrier r DIFF m)
            (M:B group#(A->B->B)) N (u:B->C))
          (group_carrier(FST(module_localization r (ring_carrier r DIFF m)
                              M)))`
  MP_TAC THENL [ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B#A->bool` (CONJUNCTS_THEN2 MP_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `t:A`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(u:B->C) x IN group_carrier(FST(N:C group#(A->C->C)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> concl th =
        `group_homomorphism (FST(M:B group#(A->B->B)),
                             FST(N:C group#(A->C->C))) (u:B->C)`)) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[module_fractionate; RING_MULTSYS] THEN
  ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV; RING_MULTSYS] THEN
  REWRITE_TAC[module_localequiv] THEN ASM_SIMP_TAC[RING_MULTSYS] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  REWRITE_TAC[prime_ideal] THEN
  DISCH_THEN(MP_TAC o SPECL [`v:A`; `t:A`] o CONJUNCT2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_DIFF]) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
    check (fun th ->
      is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "SUBSET")) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; RING_MUL; group_image] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `SND (M:B group#(A->B->B)) (ring_mul r v (ring_1 r)) x` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN o
    check (fun th -> concl th = `module (r:A ring) (M:B group#(A->B->B))`)) THEN
  ASM_SIMP_TAC[RING_MUL; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* Localization commutes with quotients: S^-1(M/n) ~= S^-1 M/image(S^-1 n).  *)
(* ------------------------------------------------------------------------- *)

let ISOMORPHIC_LOCALIZATION_QUOTIENT_MODULE = prove
 (`!r s (M:B group#(A->B->B)) n.
        ring_multsys r s /\ module r M /\ submodule r M n
        ==> isomorphic_module (ring_localization r s)
             (module_localization r s (quotient_module M n),
              quotient_module (module_localization r s M)
               (group_image
                 (FST(module_localization r s
                        (subgroup_generated (FST M) n,SND M)),
                  FST(module_localization r s M))
                 (module_localization_map r s
                    (subgroup_generated (FST M) n,SND M) M (\x. x))))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:A->bool`; `G:B group`; `e:A->B->B`; `n:B->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                SHORT_EXACT_MODULE_SEQUENCE_SUBMODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`]
                MODULE_QUOTIENT_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                MODULE_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:A->bool`;
    `(subgroup_generated (G:B group) n,(e:A->B->B))`;
    `(G:B group,e:A->B->B)`; `quotient_module (G:B group,e:A->B->B) n`;
    `\x:B. x`; `right_coset (G:B group) n`]
   SHORT_EXACT_MODULE_SEQUENCE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE_GEN; MODULE_EXACTNESS_GEN] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_EPIMORPHISM_QUOTIENT THEN
  ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION]);;

(* ------------------------------------------------------------------------- *)
(* Localization commutes with binary products: S^-1(M x N) ~= S^-1 M x       *)
(* S^-1 N, by w |-> (S^-1 FST w,S^-1 SND w), so (x,y)/a |-> (x/a,y/a).       *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_LOCALIZATION_PROD_MODULE = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        ring_multsys r s /\ module r M /\ module r N
        ==> module_isomorphism (ring_localization r s)
             (module_localization r s (prod_module M N),
              prod_module (module_localization r s M)
                          (module_localization r s N))
             (\w. module_localization_map r s (prod_module M N) M FST w,
                  module_localization_map r s (prod_module M N) N SND w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
                MODULE_HOMOMORPHISM_PROD_MODULE_PROJECTIONS) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
                MODULE_PROD_MODULE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`;
                 `prod_module (M:B group#(A->B->B)) (N:C group#(A->C->C))`;
                 `M:B group#(A->B->B)`; `FST:B#C->B`]
                MODULE_LOCALIZATION_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`;
                 `prod_module (M:B group#(A->B->B)) (N:C group#(A->C->C))`;
                 `N:C group#(A->C->C)`; `SND:B#C->C`]
                MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`ring_localization r (s:A->bool)`;
      `module_localization r s (prod_module (M:B group#(A->B->B))
                                            (N:C group#(A->C->C)))`;
      `module_localization r s (M:B group#(A->B->B))`;
      `module_localization r s (N:C group#(A->C->C))`;
      `module_localization_map r s (prod_module (M:B group#(A->B->B))
                                     (N:C group#(A->C->C))) M FST`;
      `module_localization_map r s (prod_module (M:B group#(A->B->B))
                                     (N:C group#(A->C->C))) N SND`]
     MODULE_HOMOMORPHISM_PAIRED) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th])] THEN
  SUBGOAL_THEN
   `group_carrier(FST(prod_module
       (module_localization r s (M:B group#(A->B->B)))
       (module_localization r s (N:C group#(A->C->C))))) =
    group_carrier(FST(module_localization r s M)) CROSS
    group_carrier(FST(module_localization r s N))`
  SUBST1_TAC THENL [REWRITE_TAC[PROD_MODULE_ALT; PROD_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(FST(prod_module (M:B group#(A->B->B))
                                  (N:C group#(A->C->C)))) =
    group_carrier(FST M) CROSS group_carrier(FST N) /\
    !a x y. SND(prod_module M N) a (x,y) = SND M a x,SND N a y`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[PROD_MODULE_ALT; PROD_GROUP]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN o
    check (fun th -> concl th = `module (r:A ring) (M:B group#(A->B->B))`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN o
    check (fun th -> concl th = `module (r:A ring) (N:C group#(A->C->C))`)) THEN
CONJ_TAC THENL
   [GEN_REWRITE_TAC I [GSYM SUBSET_ANTISYM_EQ] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `w:(B#C)#A->bool` THEN DISCH_TAC THEN CONJ_TAC THEN
      FIRST_ASSUM(fun th ->
        MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [group_homomorphism]
          (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th))) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC);
      MAP_EVERY X_GEN_TAC [`w1:B#A->bool`; `w2:C#A->bool`] THEN
      ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT] THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))
        (X_CHOOSE_THEN `y:C` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `module_localequiv r s (prod_module (M:B group#(A->B->B))
                                           (N:C group#(A->C->C)))
                   ((SND M b x,SND N a y),ring_mul r a b)` THEN
      ASM_SIMP_TAC[MODULE_LOCALEQUIV_IN_CARRIER; IN_CROSS; RING_MULTSYS;
                   PAIR_EQ] THEN
      CONJ_TAC THEN LOCALEQUIV_EQ_TAC];
    MAP_EVERY X_GEN_TAC [`w:(B#C)#A->bool`; `w':(B#C)#A->bool`] THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; EXISTS_PAIR_THM; IN_CROSS] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:C` (X_CHOOSE_THEN `a:A`
        STRIP_ASSUME_TAC)))
      (CONJUNCTS_THEN2
        (X_CHOOSE_THEN `x':B` (X_CHOOSE_THEN `y':C` (X_CHOOSE_THEN `a':A`
          STRIP_ASSUME_TAC)))
        MP_TAC)) THEN
    ASM_SIMP_TAC[PAIR_EQ; IN_CROSS] THEN
    ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV; IN_CROSS] THEN
    REWRITE_TAC[module_localequiv] THEN
    ASM_SIMP_TAC[IN_CROSS; PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `t1:A` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `t2:A` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `ring_mul r t1 (t2:A)` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `SND (N:C group#(A->C->C)) t1` o
      check (free_in `t2:A` o concl) o check (is_eq o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `SND (M:B group#(A->B->B)) t2` o
      check (free_in `t1:A` o concl) o check (is_eq o concl)) THEN
    MODULE_NORM_TAC[]]);;

let ISOMORPHIC_LOCALIZATION_PROD_MODULE = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        ring_multsys r s /\ module r M /\ module r N
        ==> isomorphic_module (ring_localization r s)
             (module_localization r s (prod_module M N),
              prod_module (module_localization r s M)
                          (module_localization r s N))`,
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
  SMT_TAC[MODULE_ISOMORPHISM_LOCALIZATION_PROD_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* Exactness is a local property: (u,v) is exact iff all its localizations   *)
(* at maximal ideals are exact.                                              *)
(* ------------------------------------------------------------------------- *)

let MODULE_EXACTNESS_LOCAL = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     u v.
        module r M1 /\ module r M2 /\ module r M3 /\
        module_homomorphism r (M1,M2) u /\ module_homomorphism r (M2,M3) v
        ==> (module_exactness r (M1,M2,M3) (u,v) <=>
             !m. maximal_ideal r m
                 ==> module_exactness
                      (ring_localization r (ring_carrier r DIFF m))
                      (module_localization r (ring_carrier r DIFF m) M1,
                       module_localization r (ring_carrier r DIFF m) M2,
                       module_localization r (ring_carrier r DIFF m) M3)
                      (module_localization_map r (ring_carrier r DIFF m)
                                               M1 M2 u,
                       module_localization_map r (ring_carrier r DIFF m)
                                               M2 M3 v))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_LOCALIZATION_MAP_EXACTNESS THEN
    ASM_SIMP_TAC[RING_MULTSYS_MAXIMAL_COMPLEMENT];
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(M1:B group#(A->B->B)))
         ==> (u:B->C) x IN group_carrier(FST(M2:C group#(A->C->C)))) /\
    (!y. y IN group_carrier(FST M2)
         ==> (v:C->D) y IN group_carrier(FST(M3:D group#(A->D->D))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM(fun th ->
      MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [group_homomorphism]
        (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th))) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN NO_TAC);
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
    check (fun th -> concl th =
      `module_homomorphism r (M1:B group#(A->B->B),M2:C group#(A->C->C))
                           (u:B->C)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
    check (fun th -> concl th =
      `module_homomorphism r (M2:C group#(A->C->C),M3:D group#(A->D->D))
                           (v:C->D)`)) THEN
  REWRITE_TAC[group_image; group_kernel] THEN
  GEN_REWRITE_TAC I [GSYM SUBSET_ANTISYM_EQ] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `M3:D group#(A->D->D)`;
                   `(v:C->D)((u:B->C) x)`] MODULE_EQ_0_LOCAL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    X_GEN_TAC `m:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_MAXIMAL_COMPLEMENT) THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF (m:A->bool)`;
                   `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`; `u:B->C`]
                  MODULE_LOCALIZATION_MAP) THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF (m:A->bool)`;
                   `M2:C group#(A->C->C)`; `M3:D group#(A->D->D)`; `v:C->D`]
                  MODULE_LOCALIZATION_MAP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:A->bool` o check (is_forall o concl) o
      check (free_in `module_exactness:(A#A->bool)ring->
         ((B#A->bool)group#((A#A->bool)->(B#A->bool)->(B#A->bool)))#
         ((C#A->bool)group#((A#A->bool)->(C#A->bool)->(C#A->bool)))#
         ((D#A->bool)group#((A#A->bool)->(D#A->bool)->(D#A->bool)))->
         ((B#A->bool)->(C#A->bool))#((C#A->bool)->(D#A->bool))->bool` o
             concl)) THEN
    ASM_REWRITE_TAC[MODULE_EXACTNESS_GEN; group_image; group_kernel] THEN
    DISCH_THEN(MP_TAC o SPEC
     `module_localization_map r (ring_carrier r DIFF m)
        (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (u:B->C)
        (module_fractionate r (ring_carrier r DIFF m) M1 x)` o
      REWRITE_RULE[SUBSET] o
      MATCH_MP (SET_RULE `!s t:Z->bool. s = t ==> s SUBSET t`)) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IN_ELIM_THM; module_fractionate; RING_MULTSYS];
    ALL_TAC] THEN
  X_GEN_TAC `y:C` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M1:B group#(A->B->B))`;
                 `SND(M1:B group#(A->B->B))`; `FST(M2:C group#(A->C->C))`;
                 `SND(M2:C group#(A->C->C))`; `u:B->C`]
                SUBMODULE_GROUP_IMAGE) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M2:C group#(A->C->C)`;
                 `group_image (FST(M1:B group#(A->B->B)),
                               FST(M2:C group#(A->C->C))) (u:B->C)`;
                 `y:C`] RING_IDEAL_MODULE_CONDUCTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M2:C group#(A->C->C)`] MODULE_1_SMUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `ring_1 r IN
    {a | a IN ring_carrier r /\
         SND (M2:C group#(A->C->C)) a y IN
         group_image (FST(M1:B group#(A->B->B)),FST M2) (u:B->C)}`
  THENL
   [POP_ASSUM MP_TAC THEN ASM_SIMP_TAC[IN_ELIM_THM; group_image];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `{a | a IN ring_carrier r /\
          SND (M2:C group#(A->C->C)) a y IN
          group_image (FST(M1:B group#(A->B->B)),FST M2) (u:B->C)}`]
   MAXIMAL_SUPERIDEAL_EXISTS) THEN
  ASM_REWRITE_TAC[PROPER_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_MAXIMAL_COMPLEMENT) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF (m:A->bool)`;
                 `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`; `u:B->C`]
                MODULE_LOCALIZATION_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_carrier r DIFF (m:A->bool)`;
                 `M2:C group#(A->C->C)`; `M3:D group#(A->D->D)`; `v:C->D`]
                MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:A->bool` o check (is_forall o concl) o
    check (free_in `module_exactness:(A#A->bool)ring->
       ((B#A->bool)group#((A#A->bool)->(B#A->bool)->(B#A->bool)))#
       ((C#A->bool)group#((A#A->bool)->(C#A->bool)->(C#A->bool)))#
       ((D#A->bool)group#((A#A->bool)->(D#A->bool)->(D#A->bool)))->
       ((B#A->bool)->(C#A->bool))#((C#A->bool)->(D#A->bool))->bool` o
           concl)) THEN
  ASM_REWRITE_TAC[MODULE_EXACTNESS_GEN; group_image; group_kernel] THEN
  DISCH_THEN(MP_TAC o SPEC
   `module_fractionate r (ring_carrier r DIFF m) (M2:C group#(A->C->C)) y` o
    REWRITE_RULE[SUBSET] o
    MATCH_MP (SET_RULE `!s t:Z->bool. s = t ==> t SUBSET s`)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_ELIM_THM; MODULE_FRACTIONATE_IN_CARRIER] THEN
    ASM_SIMP_TAC[module_fractionate; RING_MULTSYS] THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B#A->bool` (CONJUNCTS_THEN2 MP_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `t:A`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[module_fractionate; RING_MULTSYS] THEN
  ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV; RING_MULTSYS] THEN
  REWRITE_TAC[module_localequiv] THEN ASM_SIMP_TAC[RING_MULTSYS] THEN
  DISCH_THEN(X_CHOOSE_THEN `w':A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  REWRITE_TAC[prime_ideal] THEN
  DISCH_THEN(MP_TAC o SPECL [`w':A`; `t:A`] o CONJUNCT2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_DIFF]) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
    check (fun th ->
      is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "SUBSET")) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; RING_MUL; group_image] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `SND (M1:B group#(A->B->B)) (ring_mul r w' (ring_1 r)) x` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_GEN o
    check (fun th ->
      concl th = `module (r:A ring) (M1:B group#(A->B->B))`)) THEN
  ASM_SIMP_TAC[RING_MUL; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* Localization and tensor products, first the two bilinear maps: over r,    *)
(* (x,y) |-> (x/1) (x) (y/1) into S^-1 M (x)_{S^-1 r} S^-1 N, and over       *)
(* S^-1 r, (x/a,y/b) |-> (x (x) y)/(ab) into S^-1(M (x)_r N).                *)
(* ------------------------------------------------------------------------- *)

let MODULE_LOCALEQUIV_EQ_CROSS = prove
 (`!r s (M:B group#(A->B->B)) x a y b.
        ring_multsys r s /\ module r M /\
        x IN group_carrier(FST M) /\ a IN s /\
        y IN group_carrier(FST M) /\ b IN s /\
        SND M b x = SND M a y
        ==> module_localequiv r s M (x,a) = module_localequiv r s M (y,b)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV] THEN
  REWRITE_TAC[module_localequiv] THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ring_1 r:A` THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  ASM_SIMP_TAC[RING_MULTSYS; RING_MUL_LID]);;

let LOCALIZATION_TENSOR_EXISTS = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        ring_multsys r s /\ module r M /\ module r N
        ==> ?f. !x a y b. x IN group_carrier(FST M) /\ a IN s /\
                          y IN group_carrier(FST N) /\ b IN s
                          ==> f (module_localequiv r s M (x,a))
                                (module_localequiv r s N (y,b)) =
                              module_localequiv r s (tensor_module r (M,N))
                               (module_tensor r (M,N) x y,ring_mul r a b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`module_localequiv r s (M:B group#(A->B->B))`;
    `module_localequiv r s (N:C group#(A->C->C))`;
    `module_localequiv r s (tensor_module r (M:B group#(A->B->B),
                                             N:C group#(A->C->C)))`;
    `\(p:B#A) (q:C#A).
        FST p IN group_carrier(FST(M:B group#(A->B->B))) /\ SND p IN s /\
        FST q IN group_carrier(FST(N:C group#(A->C->C))) /\ SND q IN s`;
    `\(p:B#A) (q:C#A).
        module_tensor r (M:B group#(A->B->B),N:C group#(A->C->C))
                      (FST p) (FST q),
        ring_mul r (SND p) (SND q)`]
   LOCALIZATION_FACTOR_2) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN ANTS_TAC THENL
   [ALL_TAC; REWRITE_TAC[]] THEN
  MAP_EVERY X_GEN_TAC
   [`x:B`; `a:A`; `x':B`; `a':A`; `y:C`; `b:A`; `y':C`; `b':A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
                MODULE_TENSOR_BILINEAR_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl) o
    check (free_in `module_localequiv:A ring->(A->bool)->
      B group#(A->B->B)->B#A->B#A->bool` o concl))) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl) o
    check (free_in `module_localequiv:A ring->(A->bool)->
      C group#(A->C->C)->C#A->C#A->bool` o concl))) THEN
  ASM_SIMP_TAC[GSYM MODULE_LOCALEQUIV_EQUIV; RING_MULTSYS;
               MODULE_TENSOR_MODULE] THEN
  REWRITE_TAC[module_localequiv] THEN
  ASM_SIMP_TAC[RING_MULTSYS; MODULE_TENSOR_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul r u (v:A)` THEN
  CONJ_TAC THENL [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM
     `\z. module_tensor r (M:B group#(A->B->B),N:C group#(A->C->C))
            (SND M (ring_mul r u a) x') z` o
    check (free_in `v:A` o concl) o check (is_eq o concl)) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM
     `\w. module_tensor r (M:B group#(A->B->B),N:C group#(A->C->C)) w
            (SND N (ring_mul r v b') y)` o
    check (free_in `u:A` o concl) o check (is_eq o concl)) THEN
  REWRITE_TAC[] THEN
  ASSUME_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
                    MODULE_TENSOR_MODULE) THEN
  MODULE_NORM_TAC[]);;

let localization_tensor = new_definition
 `localization_tensor (r:A ring) s (M:B group#(A->B->B))
                      (N:C group#(A->C->C)) =
        @f. !x a y b. x IN group_carrier(FST M) /\ a IN s /\
                      y IN group_carrier(FST N) /\ b IN s
                      ==> f (module_localequiv r s M (x,a))
                            (module_localequiv r s N (y,b)) =
                          module_localequiv r s (tensor_module r (M,N))
                           (module_tensor r (M,N) x y,ring_mul r a b)`;;

let LOCALIZATION_TENSOR = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)) x a y b.
        ring_multsys r s /\ module r M /\ module r N /\
        x IN group_carrier(FST M) /\ a IN s /\
        y IN group_carrier(FST N) /\ b IN s
        ==> localization_tensor r s M N (module_localequiv r s M (x,a))
                                        (module_localequiv r s N (y,b)) =
            module_localequiv r s (tensor_module r (M,N))
             (module_tensor r (M,N) x y,ring_mul r a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`] LOCALIZATION_TENSOR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  REWRITE_TAC[GSYM localization_tensor] THEN ASM_SIMP_TAC[]);;

let MODULE_BILINEAR_LOCALIZATION_TENSOR = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        ring_multsys r s /\ module r M /\ module r N
        ==> module_bilinear (ring_localization r s)
             (module_localization r s M,module_localization r s N,
              module_localization r s (tensor_module r (M,N)))
             (localization_tensor r s M N)`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
                    MODULE_TENSOR_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
                MODULE_TENSOR_BILINEAR_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
                MODULE_LOCALIZATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N:C group#(A->C->C)`]
                MODULE_LOCALIZATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`;
                 `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`]
                MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_BILINEAR_GEN] THEN
  ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM; IMP_CONJ; FORALL_IN_GSPEC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`r:A ring`; t] MODULE_SMUL_GEN))
   [`M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  DEEP_ASM_SIMP_TAC[LOCALIZATION_TENSOR; GROUP_MUL; RING_MUL; RING_MULTSYS;
                    RING_ADD; RING_1] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT(CONJ_TAC ORELSE GEN_TAC ORELSE DISCH_TAC) THEN
  FIRST
   [MATCH_MP_TAC MODULE_LOCALEQUIV_EQ_CROSS THEN
    DEEP_ASM_SIMP_TAC[GROUP_MUL; RING_MUL; RING_MULTSYS; RING_ADD;
                      RING_1; MODULE_TENSOR_MODULE] THEN
    MODULE_NORM_TAC[];
    ASM_SMT_TAC[GROUP_MUL; RING_MUL; RING_MULTSYS]]);;

let MODULE_BILINEAR_TENSOR_FRACTIONATE = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        ring_multsys r s /\ module r M /\ module r N
        ==> module_bilinear r
             (M,N,
              (FST(tensor_module (ring_localization r s)
                    (module_localization r s M,module_localization r s N)),
               \c. SND(tensor_module (ring_localization r s)
                        (module_localization r s M,module_localization r s N))
                      (ring_fractionate r s c)))
             (\x y. module_tensor (ring_localization r s)
                      (module_localization r s M,module_localization r s N)
                      (module_fractionate r s M x)
                      (module_fractionate r s N y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_localization r (s:A->bool)`;
                 `module_localization r s (M:B group#(A->B->B))`;
                 `module_localization r s (N:C group#(A->C->C))`]
                MODULE_TENSOR_BILINEAR_GEN) THEN
  ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
                MODULE_HOMOMORPHISM_FRACTIONATE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N:C group#(A->C->C)`]
                MODULE_HOMOMORPHISM_FRACTIONATE) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                  FORALL_IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_BILINEAR_GEN] THEN
  ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* S^-1(M (x)_r N) ~= S^-1 M (x)_{S^-1 r} S^-1 N, with (x (x) y)/1 |->       *)
(* (x/1) (x) (y/1); the inverse sends (x/a) (x) (y/b) to (x (x) y)/(ab).     *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_LOCALIZATION_TENSOR = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        ring_multsys r s /\ module r M /\ module r N
        ==> ?k. module_isomorphism (ring_localization r s)
                 (module_localization r s (tensor_module r (M,N)),
                  tensor_module (ring_localization r s)
                   (module_localization r s M,module_localization r s N)) k /\
                !x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                      ==> k(module_fractionate r s (tensor_module r (M,N))
                              (module_tensor r (M,N) x y)) =
                          module_tensor (ring_localization r s)
                           (module_localization r s M,module_localization r s N)
                           (module_fractionate r s M x)
                           (module_fractionate r s N y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
  ASSUME_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
                    MODULE_TENSOR_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
                MODULE_MODULE_LOCALIZATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N:C group#(A->C->C)`]
                MODULE_MODULE_LOCALIZATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`;
                 `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`]
                MODULE_MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASSUME_TAC(ISPECL [`ring_localization r (s:A->bool)`;
                     `module_localization r s (M:B group#(A->B->B))`;
                     `module_localization r s (N:C group#(A->C->C))`]
                    MODULE_TENSOR_MODULE) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_localization r (s:A->bool)`;
    `ring_fractionate r (s:A->bool)`;
    `FST(tensor_module (ring_localization r s)
          (module_localization r s (M:B group#(A->B->B)),
           module_localization r s (N:C group#(A->C->C))))`;
    `SND(tensor_module (ring_localization r s)
          (module_localization r s (M:B group#(A->B->B)),
           module_localization r s (N:C group#(A->C->C))))`]
   MODULE_RESTRICT_SCALARS) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_localization r (s:A->bool)`;
    `ring_fractionate r (s:A->bool)`;
    `FST(module_localization r s
          (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))))`;
    `SND(module_localization r s
          (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))))`]
   MODULE_RESTRICT_SCALARS) THEN
  ASM_REWRITE_TAC[PAIR] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`] MODULE_BILINEAR_TENSOR_FRACTIONATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `(FST(tensor_module (ring_localization r s)
          (module_localization r s (M:B group#(A->B->B)),
           module_localization r s (N:C group#(A->C->C)))),
      \c. SND(tensor_module (ring_localization r s)
                (module_localization r s M,module_localization r s N))
             (ring_fractionate r s c))`;
    `\x y. module_tensor (ring_localization r s)
             (module_localization r s (M:B group#(A->B->B)),
              module_localization r s (N:C group#(A->C->C)))
             (module_fractionate r s M x) (module_fractionate r s N y)`]
   TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `f0 = tensor_lift r (M:B group#(A->B->B),N:C group#(A->C->C))
          (FST(tensor_module (ring_localization r s)
                (module_localization r s M,module_localization r s N)),
           \c. SND(tensor_module (ring_localization r s)
                     (module_localization r s M,module_localization r s N))
                  (ring_fractionate r s c))
          (\x y. module_tensor (ring_localization r s)
                   (module_localization r s M,module_localization r s N)
                   (module_fractionate r s M x)
                   (module_fractionate r s N y))` THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:A->bool`;
    `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
    `tensor_module (ring_localization r s)
      (module_localization r s (M:B group#(A->B->B)),
       module_localization r s (N:C group#(A->C->C)))`;
    `f0:((B#C->A)->bool)->
        ((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool)`]
   MODULE_LOCALIZATION_UNIVERSAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `fwd:(((B#C->A)->bool)#A->bool)->
        ((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool)`
   STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`]
                MODULE_BILINEAR_LOCALIZATION_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ring_localization r (s:A->bool)`;
    `module_localization r s (M:B group#(A->B->B))`;
    `module_localization r s (N:C group#(A->C->C))`;
    `module_localization r s
      (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))`;
    `localization_tensor r s (M:B group#(A->B->B)) (N:C group#(A->C->C))`]
   TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `bwd = tensor_lift (ring_localization r s)
           (module_localization r s (M:B group#(A->B->B)),
            module_localization r s (N:C group#(A->C->C)))
           (module_localization r s (tensor_module r (M,N)))
           (localization_tensor r s M N)` THEN
  STRIP_TAC THEN
  EXISTS_TAC
   `fwd:(((B#C->A)->bool)#A->bool)->
        ((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool)` THEN
  ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[MODULE_TENSOR_BILINEAR_GEN]] THEN
  MP_TAC(ISPECL
   [`ring_localization r (s:A->bool)`;
    `module_localization r s
      (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))`;
    `tensor_module (ring_localization r s)
      (module_localization r s (M:B group#(A->B->B)),
       module_localization r s (N:C group#(A->C->C)))`;
    `fwd:(((B#C->A)->bool)#A->bool)->
        ((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool)`;
    `bwd:((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool)->
         (((B#C->A)->bool)#A->bool)`]
   MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `s:A->bool`;
        `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
        `module_localization r s
          (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))`;
        `(bwd:((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool)->
              (((B#C->A)->bool)#A->bool)) o
         (fwd:(((B#C->A)->bool)#A->bool)->
              ((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool))`;
        `\v:((B#C->A)->bool)#A->bool. v`]
       MODULE_LOCALIZATION_HOMOMORPHISM_EQ) THEN
      ASM_REWRITE_TAC[o_THM; MODULE_HOMOMORPHISM_ID] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC
         `tensor_module (ring_localization r s)
           (module_localization r s (M:B group#(A->B->B)),
            module_localization r s (N:C group#(A->C->C)))` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
        `(FST(module_localization r s
               (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))),
          \c. SND(module_localization r s (tensor_module r (M,N)))
                 (ring_fractionate r s c))`;
        `(bwd:((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool)->
              (((B#C->A)->bool)#A->bool)) o
         (f0:((B#C->A)->bool)->
             ((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool))`;
        `module_fractionate r s
          (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))`]
       MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
      ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC
         `(FST(tensor_module (ring_localization r s)
                (module_localization r s (M:B group#(A->B->B)),
                 module_localization r s (N:C group#(A->C->C)))),
           \c. SND(tensor_module (ring_localization r s)
                     (module_localization r s M,module_localization r s N))
                  (ring_fractionate r s c))` THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL
         [`r:A ring`; `ring_localization r (s:A->bool)`;
          `ring_fractionate r (s:A->bool)`;
          `FST(tensor_module (ring_localization r s)
                (module_localization r s (M:B group#(A->B->B)),
                 module_localization r s (N:C group#(A->C->C))))`;
          `SND(tensor_module (ring_localization r s)
                (module_localization r s (M:B group#(A->B->B)),
                 module_localization r s (N:C group#(A->C->C))))`;
          `FST(module_localization r s
                (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))))`;
          `SND(module_localization r s
                (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))))`;
          `bwd:((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool)->
               (((B#C->A)->bool)#A->bool)`]
         MODULE_HOMOMORPHISM_RESTRICT_SCALARS) THEN
        ASM_REWRITE_TAC[PAIR];
        ASM_SIMP_TAC[MODULE_HOMOMORPHISM_FRACTIONATE];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MODULE_FRACTIONATE_IN_CARRIER; module_fractionate;
                   LOCALIZATION_TENSOR; RING_MULTSYS; RING_MUL_LID; RING_1] THEN
    ASM_SIMP_TAC[MODULE_LOCALEQUIV_IN_CARRIER; LOCALIZATION_TENSOR;
                   RING_MULTSYS; RING_MUL_LID; RING_1];
      MP_TAC(ISPECL
       [`ring_localization r (s:A->bool)`;
        `module_localization r s (M:B group#(A->B->B))`;
        `module_localization r s (N:C group#(A->C->C))`;
        `tensor_module (ring_localization r s)
          (module_localization r s (M:B group#(A->B->B)),
           module_localization r s (N:C group#(A->C->C)))`;
        `(fwd:(((B#C->A)->bool)#A->bool)->
              ((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool)) o
         (bwd:((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool)->
              (((B#C->A)->bool)#A->bool))`;
        `\z:(((B#A->bool)#(C#A->bool))->(A#A->bool))->bool. z`]
       MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
      ASM_REWRITE_TAC[o_THM; MODULE_HOMOMORPHISM_ID] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC
         `module_localization r s
           (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`w:B#A->bool`; `z:C#A->bool`] THEN
      ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))
       (X_CHOOSE_THEN `y:C` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))) THEN
      ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
        MATCH_MP RING_MULTSYS_IMP_SUBSET) THEN
      ASM_SIMP_TAC[LOCALIZATION_TENSOR] THEN
      MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`;
                     `x:B`; `a:A`] MODULE_LOCALEQUIV_SPLIT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `N:C group#(A->C->C)`;
                     `y:C`; `b:A`] MODULE_LOCALEQUIV_SPLIT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `s:A->bool`;
                     `tensor_module r (M:B group#(A->B->B),
                                       N:C group#(A->C->C))`;
                     `module_tensor r (M:B group#(A->B->B),
                                       N:C group#(A->C->C)) x y`;
                     `ring_mul r a (b:A)`] MODULE_LOCALEQUIV_SPLIT) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[MODULE_TENSOR_BILINEAR_GEN; RING_MULTSYS];
        DISCH_THEN SUBST1_TAC] THEN
      FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
        check (fun th -> can (term_match []
          `module_homomorphism (ring_localization (r:A ring) s)
            (module_localization r s
              (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))),
             tensor_module (ring_localization r s)
              (module_localization r s M,module_localization r s N))
            (fwd:(((B#C->A)->bool)#A->bool)->
                 ((((B#A->bool)#(C#A->bool))->(A#A->bool))->bool))`)
             (concl th))) THEN
      MP_TAC(ISPECL [`ring_localization r (s:A->bool)`;
                     `module_localization r s (M:B group#(A->B->B))`;
                     `module_localization r s (N:C group#(A->C->C))`]
                    MODULE_TENSOR_BILINEAR_GEN) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ring_localization r (s:A->bool)`;
         `tensor_module (ring_localization r s)
           (module_localization r s (M:B group#(A->B->B)),
            module_localization r s (N:C group#(A->C->C)))`]
        MODULE_MUL_SMUL_GEN) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      SUBGOAL_THEN
       `ring_localequiv r s (ring_1 r,ring_mul r a b) =
        ring_mul (ring_localization r s)
          (ring_localequiv r s (ring_1 r,a))
          (ring_localequiv (r:A ring) s (ring_1 r,b))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_LOCALIZATION_MUL; RING_1; RING_MUL_LID];
                        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER; MODULE_FRACTIONATE_IN_CARRIER;
                   RING_1; RING_MULTSYS; MODULE_TENSOR_BILINEAR_GEN;
                   MODULE_TENSOR_MODULE; RING_LOCALIZATION_MUL] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_1] THEN
      SUBGOAL_THEN
       `ring_localequiv r s (ring_1 r,ring_mul r a b) =
        ring_mul (ring_localization r s)
          (ring_localequiv r s (ring_1 r,a))
          (ring_localequiv (r:A ring) s (ring_1 r,b))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_LOCALIZATION_MUL; RING_1; RING_MUL_LID];
                        ALL_TAC] THEN
    DEEP_ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER; MODULE_FRACTIONATE_IN_CARRIER;
                        RING_1; RING_MULTSYS; MODULE_TENSOR_BILINEAR_GEN;
                        MODULE_TENSOR_MODULE; RING_MUL] THEN
    MP_TAC(ISPECL [`ring_localization r (s:A->bool)`;
                     `module_localization r s (M:B group#(A->B->B))`]
                    MODULE_SMUL_GEN) THEN
      MP_TAC(ISPECL [`ring_localization r (s:A->bool)`;
                     `module_localization r s (N:C group#(A->C->C))`]
                    MODULE_SMUL_GEN) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      DEEP_ASM_SIMP_TAC[RING_LOCALEQUIV_IN_CARRIER;
                        MODULE_FRACTIONATE_IN_CARRIER;
                        RING_1; RING_MULTSYS; MODULE_TENSOR_BILINEAR_GEN;
                        MODULE_TENSOR_MODULE; RING_MUL]];
    SIMP_TAC[]]);;

let ISOMORPHIC_LOCALIZATION_TENSOR = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        ring_multsys r s /\ module r M /\ module r N
        ==> isomorphic_module (ring_localization r s)
             (module_localization r s (tensor_module r (M,N)),
              tensor_module (ring_localization r s)
               (module_localization r s M,module_localization r s N))`,
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
  SMT_TAC[MODULE_ISOMORPHISM_LOCALIZATION_TENSOR]);;

(* ------------------------------------------------------------------------- *)
(* Localization at a prime p (s = ring_carrier r DIFF p, a multiplicative    *)
(* system by RING_MULTSYS_NONPRIME): the local-global principles also hold   *)
(* with all primes in place of the maximal ideals.                           *)
(* ------------------------------------------------------------------------- *)

let MODULE_MODULE_LOCALIZATION_PRIME = prove
 (`!r p (M:B group#(A->B->B)).
        prime_ideal r p /\ module r M
        ==> module (ring_localization r (ring_carrier r DIFF p))
                   (module_localization r (ring_carrier r DIFF p) M)`,
  SIMP_TAC[MODULE_MODULE_LOCALIZATION; RING_MULTSYS_NONPRIME]);;

let MODULE_EQ_0_LOCAL_PRIME = prove
 (`!r (M:B group#(A->B->B)) x.
        module r M /\ x IN group_carrier(FST M)
        ==> (x = group_id(FST M) <=>
             !p. prime_ideal r p
                 ==> module_fractionate r (ring_carrier r DIFF p) M x =
                     group_id(FST(module_localization r
                                   (ring_carrier r DIFF p) M)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
    ASM_SIMP_TAC[MODULE_FRACTIONATE_EQ_0; GROUP_ID] THEN
    EXISTS_TAC `ring_1 r:A` THEN REWRITE_TAC[IN_DIFF; RING_1] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [prime_ideal]) THEN
      SIMP_TAC[PROPER_IDEAL];
      MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                     `SND(M:B group#(A->B->B))`] MODULE_SMUL_ID) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[RING_1]];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `x:B`]
                  MODULE_EQ_0_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_MESON_TAC[MAXIMAL_IMP_PRIME_IDEAL]]);;

let MODULE_TRIVIAL_LOCAL_PRIME = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (trivial_group(FST M) <=>
             !p. prime_ideal r p
                 ==> trivial_group(FST(module_localization r
                                        (ring_carrier r DIFF p) M)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[trivial_group] THEN DISCH_TAC THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
    MATCH_MP_TAC(SET_RULE
     `!s c:Z. c IN s /\ (!x. x IN s ==> x = c) ==> s = {c}`) THEN
    REWRITE_TAC[GROUP_ID] THEN
    ASM_SIMP_TAC[MODULE_LOCALIZATION_ELEMENT; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`w:B#A->bool`; `x:B`; `a:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MODULE_LOCALEQUIV_EQ_0] THEN
    EXISTS_TAC `ring_1 r:A` THEN
    REWRITE_TAC[IN_DIFF; RING_1] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [prime_ideal]) THEN
      SIMP_TAC[PROPER_IDEAL];
      SUBGOAL_THEN `x = group_id(FST(M:B group#(A->B->B)))` SUBST1_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                     `SND(M:B group#(A->B->B))`] MODULE_SMUL_ID) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[RING_1]];
    DISCH_TAC THEN ASM_SIMP_TAC[MODULE_TRIVIAL_LOCAL] THEN
    ASM_MESON_TAC[MAXIMAL_IMP_PRIME_IDEAL]]);;

let MODULE_MONOMORPHISM_LOCAL_PRIME = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) u.
        module r M /\ module r N /\ module_homomorphism r (M,N) u
        ==> (module_monomorphism r (M,N) u <=>
             !p. prime_ideal r p
                 ==> module_monomorphism
                      (ring_localization r (ring_carrier r DIFF p))
                      (module_localization r (ring_carrier r DIFF p) M,
                       module_localization r (ring_carrier r DIFF p) N)
                      (module_localization_map r (ring_carrier r DIFF p)
                                               M N u))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_LOCALIZATION_MAP_MONOMORPHISM THEN
    ASM_SIMP_TAC[RING_MULTSYS_NONPRIME];
    DISCH_TAC THEN ASM_SIMP_TAC[MODULE_MONOMORPHISM_LOCAL] THEN
    ASM_MESON_TAC[MAXIMAL_IMP_PRIME_IDEAL]]);;

let MODULE_EPIMORPHISM_LOCAL_PRIME = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) u.
        module r M /\ module r N /\ module_homomorphism r (M,N) u
        ==> (module_epimorphism r (M,N) u <=>
             !p. prime_ideal r p
                 ==> module_epimorphism
                      (ring_localization r (ring_carrier r DIFF p))
                      (module_localization r (ring_carrier r DIFF p) M,
                       module_localization r (ring_carrier r DIFF p) N)
                      (module_localization_map r (ring_carrier r DIFF p)
                                               M N u))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_LOCALIZATION_MAP_EPIMORPHISM THEN
    ASM_SIMP_TAC[RING_MULTSYS_NONPRIME];
    DISCH_TAC THEN ASM_SIMP_TAC[MODULE_EPIMORPHISM_LOCAL] THEN
    ASM_MESON_TAC[MAXIMAL_IMP_PRIME_IDEAL]]);;

let MODULE_EXACTNESS_LOCAL_PRIME = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     u v.
        module r M1 /\ module r M2 /\ module r M3 /\
        module_homomorphism r (M1,M2) u /\ module_homomorphism r (M2,M3) v
        ==> (module_exactness r (M1,M2,M3) (u,v) <=>
             !p. prime_ideal r p
                 ==> module_exactness
                      (ring_localization r (ring_carrier r DIFF p))
                      (module_localization r (ring_carrier r DIFF p) M1,
                       module_localization r (ring_carrier r DIFF p) M2,
                       module_localization r (ring_carrier r DIFF p) M3)
                      (module_localization_map r (ring_carrier r DIFF p)
                                               M1 M2 u,
                       module_localization_map r (ring_carrier r DIFF p)
                                               M2 M3 v))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_LOCALIZATION_MAP_EXACTNESS THEN
    ASM_SIMP_TAC[RING_MULTSYS_NONPRIME];
    DISCH_TAC THEN ASM_SIMP_TAC[MODULE_EXACTNESS_LOCAL] THEN
    ASM_MESON_TAC[MAXIMAL_IMP_PRIME_IDEAL]]);;

(* ------------------------------------------------------------------------- *)
(* Flat modules. M is flat if for every ideal j of r the multiplication map  *)
(* j (x) M -> M, a (x) x |-> a x, is injective. Here j is the r-module       *)
(* (subgroup_generated (ring_additive_group r) j,ring_mul r). The definition *)
(* fixes the type (that of r); FLAT_MODULE_SPECIAL_TYPE shows that it        *)
(* follows from preservation of injections between modules of that type.     *)
(* ------------------------------------------------------------------------- *)

let flat_module = new_definition
 `flat_module (r:A ring) (M:B group#(A->B->B)) <=>
        !j. ring_ideal r j
            ==> module_monomorphism r
                 (tensor_module r
                   ((subgroup_generated (ring_additive_group r) j,ring_mul r),
                    M),
                  M)
                 (tensor_lift r
                   ((subgroup_generated (ring_additive_group r) j,ring_mul r),M)
                   M (SND M))`;;

let FLAT_MODULE_INCLUSION = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (flat_module r M <=>
             !j. ring_ideal r j
                 ==> module_monomorphism r
                      (tensor_module r
                        ((subgroup_generated (ring_additive_group r) j,
                          ring_mul r),M),
                       tensor_module r (ring_module r,M))
                      (tensor_module_map r
                        ((subgroup_generated (ring_additive_group r) j,
                          ring_mul r),M)
                        (ring_module r,M) (\x. x) (\x. x)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[flat_module] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p ==> q <=> p ==> r)`) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_RING_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `M:B group#(A->B->B)`]
                MODULE_BILINEAR_RING_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `J = (subgroup_generated (ring_additive_group r) (j:A->bool),
         ring_mul r)` THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`]
                MODULE_ISOMORPHISM_TENSOR_RING_MODULE) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`;
                 `M:B group#(A->B->B)`; `ring_module r:A group#(A->A->A)`;
                 `M:B group#(A->B->B)`; `\x:A. x`; `\x:B. x`]
                TENSOR_MODULE_MAP_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`;
                 `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
                 `SND(M:B group#(A->B->B))`] TENSOR_LIFT_GEN) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULE_MONOMORPHISM_GEN]) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID; MODULE_RING_MODULE] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r
                 (J:A group#(A->A->A),M:B group#(A->B->B))))
        ==> tensor_lift r (J,M) M (SND M) z =
            tensor_lift r (ring_module r,M) M (SND M)
             (tensor_module_map r (J,M) (ring_module r,M) (\x. x) (\x. x) z)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `J:A group#(A->A->A)`; `M:B group#(A->B->B)`;
      `M:B group#(A->B->B)`;
      `tensor_lift r (J:A group#(A->A->A),M:B group#(A->B->B)) M (SND M)`;
      `tensor_lift r (ring_module r,M:B group#(A->B->B)) M (SND M) o
       tensor_module_map r (J:A group#(A->A->A),M) (ring_module r,M)
                         (\x. x) (\x. x)`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `tensor_module r (ring_module r,M:B group#(A->B->B))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_module r:A group#(A->A->A)`;
                   `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
                   `SND(M:B group#(A->B->B))`] TENSOR_LIFT_GEN) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN ANTS_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                     `SND(M:B group#(A->B->B))`]
                    MODULE_BILINEAR_RING_MODULE) THEN
      ASM_REWRITE_TAC[PAIR];
      STRIP_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(a:A) IN group_carrier(FST(J:A group#(A->A->A)))` THEN
    EXPAND_TAC "J" THEN REWRITE_TAC[ring_module; FST] THEN
    MP_TAC(ISPECL [`ring_additive_group r:A group`; `j:A->bool`]
                  GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r
                 (J:A group#(A->A->A),M:B group#(A->B->B))))
        ==> tensor_module_map r (J,M) (ring_module r,M) (\x. x) (\x. x) z IN
            group_carrier(FST(tensor_module r (ring_module r,M)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> can (find_term ((=)
        `tensor_module_map r (J:A group#(A->A->A),M:B group#(A->B->B))
           (ring_module r,M) (\x:A. x) (\x:B. x)`)) (concl th) &&
        not (is_forall(concl th)))) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`z:(A#B->A)->bool`; `z':(A#B->A)->bool`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    let c = snd(strip_forall(concl th)) in
    is_imp c && is_eq(rand c) && is_var(lhand(rand c)) &&
    can (find_term ((=)
      `tensor_lift r (ring_module r,M:B group#(A->B->B)) M (SND M)`)) c)) THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) &&
    can (find_term ((=)
      `tensor_lift r (J:A group#(A->A->A),M:B group#(A->B->B)) M (SND M)`))
      (concl th))) THEN
  ASM_SIMP_TAC[]);;

let FLAT_MODULE_SPECIAL_TYPE = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\
        (!(N':A group#(A->A->A)) (N:A group#(A->A->A)) u.
                module r N' /\ module r N /\ module_monomorphism r (N',N) u
                ==> module_monomorphism r
                     (tensor_module r (N',M),tensor_module r (N,M))
                     (tensor_module_map r (N',M) (N,M) u (\x. x)))
        ==> flat_module r M`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FLAT_MODULE_INCLUSION] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_RING_IDEAL; MODULE_RING_MODULE]);;

let FLAT_MODULE_ISOMORPHIC = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)).
        module r M /\ module r M' /\ isomorphic_module r (M,M') /\
        flat_module r M
        ==> flat_module r M'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ISOMORPHIC_MODULE_GEN; flat_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `f:B->C`) ASSUME_TAC))) THEN
  X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN
  ABBREV_TAC
   `J = (subgroup_generated (ring_additive_group r) (j:A->bool),
         ring_mul r)` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[MODULE_MONOMORPHISM_GEN]) THEN
  MP_TAC(MATCH_MP MODULE_RING_IDEAL
   (ASSUME `ring_ideal r (j:A->bool)`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `M:B group#(A->B->B)`]
                MODULE_BILINEAR_RING_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `M':C group#(A->C->C)`]
                MODULE_BILINEAR_RING_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`;
                 `M':C group#(A->C->C)`; `M':C group#(A->C->C)`;
                 `SND(M':C group#(A->C->C))`] TENSOR_LIFT_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`;
                 `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
                 `SND(M:B group#(A->B->B))`] TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `J:A group#(A->A->A)`; `M':C group#(A->C->C)`; `\x:A. x`;
                 `f:B->C`] MODULE_ISOMORPHISM_TENSOR_MODULE_MAP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[MODULE_ISOMORPHISM_ID]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th ->
    can (find_term ((=) `f:B->C`)) (concl th) && is_conj(concl th))) THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `J:A group#(A->A->A)`; `M':C group#(A->C->C)`;
                 `\x:A. x`; `f:B->C`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r
                 (J:A group#(A->A->A),M:B group#(A->B->B))))
        ==> tensor_lift r (J,M':C group#(A->C->C)) M' (SND M')
             (tensor_module_map r (J,M) (J,M') (\x. x) (f:B->C) z) =
            f(tensor_lift r (J,M) M (SND M) z)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `J:A group#(A->A->A)`; `M:B group#(A->B->B)`;
      `M':C group#(A->C->C)`;
      `tensor_lift r (J:A group#(A->A->A),M':C group#(A->C->C)) M' (SND M') o
       tensor_module_map r (J,M:B group#(A->B->B)) (J,M') (\x. x) (f:B->C)`;
      `(f:B->C) o tensor_lift r (J:A group#(A->A->A),M:B group#(A->B->B)) M
                               (SND M)`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `tensor_module r (J:A group#(A->A->A),M':C group#(A->C->C))` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `M:B group#(A->B->B)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> concl th =
        `module_homomorphism r (M:B group#(A->B->B),M':C group#(A->C->C))
                             (f:B->C)`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
      check (fun th -> concl th =
        `module_homomorphism r (M:B group#(A->B->B),M':C group#(A->C->C))
                             (f:B->C)`)) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [UNDISCH_TAC `(a:A) IN group_carrier(FST(J:A group#(A->A->A)))` THEN
      EXPAND_TAC "J" THEN REWRITE_TAC[FST] THEN
      MP_TAC(ISPECL [`ring_additive_group r:A group`; `j:A->bool`]
                    GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN
      REWRITE_TAC[CONJUNCT1 RING_ADDITIVE_GROUP] THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`w:(A#C->A)->bool`; `w':(A#C->A)->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?z z'. z IN group_carrier(FST(tensor_module r
                 (J:A group#(A->A->A),M:B group#(A->B->B)))) /\
           z' IN group_carrier(FST(tensor_module r (J,M))) /\
           w = tensor_module_map r (J,M) (J,M':C group#(A->C->C))
                 (\x. x) (f:B->C) z /\
           w' = tensor_module_map r (J,M) (J,M') (\x. x) f z'`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "IMAGE"
       with Failure _ -> false) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "tensor_module_map")) (concl th))) THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    UNDISCH_TAC
     `(w:(A#C->A)->bool) IN
      group_carrier(FST(tensor_module r
        (J:A group#(A->A->A),M':C group#(A->C->C))))` THEN
    UNDISCH_TAC
     `(w':(A#C->A)->bool) IN
      group_carrier(FST(tensor_module r
        (J:A group#(A->A->A),M':C group#(A->C->C))))` THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    let c = snd(strip_forall(concl th)) in
    is_imp c && is_eq(rand c) && is_var(lhand(rand c)) &&
    can (find_term ((=)
      `tensor_lift r (J:A group#(A->A->A),M:B group#(A->B->B)) M (SND M)`))
      c)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    let c = snd(strip_forall(concl th)) in
    is_imp c && is_eq(rand c) && is_var(lhand(rand c)) &&
    can (find_term ((=) `f:B->C`)) c &&
    not(can (find_term ((=) `tensor_module_map:A ring->
         (A group#(A->A->A))#(B group#(A->B->B))->
         (A group#(A->A->A))#(C group#(A->C->C))->(A->A)->(B->C)->
         ((A#B->A)->bool)->((A#C->A)->bool)`)) c))) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (fun th -> concl th =
      `module_homomorphism r
        (tensor_module r (J:A group#(A->A->A),M:B group#(A->B->B)),M)
        (tensor_lift r (J,M) M (SND M))`)) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) &&
    lhand(concl th) =
      `tensor_lift r (J:A group#(A->A->A),M':C group#(A->C->C)) M' (SND M')
                   w`)) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* S^-1 r is flat. First, base change along r -> S^-1 r preserves            *)
(* injections, by comparison with S^-1 u; then swap the factors and use      *)
(* FLAT_MODULE_SPECIAL_TYPE.                                                 *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_LOCALIZATION_MONOMORPHISM = prove
 (`!r s (M:B group#(A->B->B)) (N:C group#(A->C->C)) u.
        ring_multsys r s /\ module r M /\ module r N /\
        module_monomorphism r (M,N) u
        ==> module_monomorphism (ring_localization r s)
             (base_change_module (r,ring_localization r s)
                                 (ring_fractionate r s) M,
              base_change_module (r,ring_localization r s)
                                 (ring_fractionate r s) N)
             (base_change_map (r,ring_localization r s) (ring_fractionate r s)
                              (M,N) u)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:A->bool`; `G1:B group`; `e1:A->B->B`;
    `G2:C group`; `e2:A->C->C`; `u:B->C`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [module_monomorphism]) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_localization r (s:A->bool)`;
                 `ring_fractionate r (s:A->bool)`; `G1:B group`;
                 `e1:A->B->B`; `G2:C group`; `e2:A->C->C`; `u:B->C`]
                BASE_CHANGE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G1:B group,e1:A->B->B)`]
                MODULE_ISOMORPHISM_LOCALIZATION_BASE_CHANGE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G2:C group,e2:A->C->C)`]
                MODULE_ISOMORPHISM_LOCALIZATION_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `k2:(((A#A->bool)#C->A)->bool)->(C#A->bool)` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `k1:(((A#A->bool)#B->A)->bool)->(B#A->bool)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G1:B group,e1:A->B->B)`;
                 `(G2:C group,e2:A->C->C)`; `u:B->C`]
                MODULE_LOCALIZATION_MAP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G1:B group,e1:A->B->B)`;
                 `(G2:C group,e2:A->C->C)`; `u:B->C`]
                MODULE_LOCALIZATION_MAP) THEN
  ASM_REWRITE_TAC[FST] THEN REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULE_MONOMORPHISM_GEN]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G1:B group,e1:A->B->B)`]
                MODULE_MODULE_LOCALIZATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G2:C group,e2:A->C->C)`]
                MODULE_MODULE_LOCALIZATION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`ring_localization r (s:A->bool)`; t] MODULE_1_SMUL_GEN))
   [`module_localization r s (G1:B group,e1:A->B->B)`;
    `module_localization r s (G2:C group,e2:A->C->C)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G1 ==> (u:B->C) x IN group_carrier G2`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM o
      check (fun th -> concl th =
        `module_homomorphism r ((G1:B group,e1:A->B->B),
                                (G2:C group,e2:A->C->C)) (u:B->C)`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(base_change_module
          (r,ring_localization r s) (ring_fractionate r s)
          (G1:B group,e1:A->B->B)))
        ==> (k2:(((A#A->bool)#C->A)->bool)->(C#A->bool))
             (base_change_map (r,ring_localization r s)
               (ring_fractionate r s) ((G1,e1),(G2:C group,e2:A->C->C)) u z) =
            module_localization_map r s (G1,e1) (G2,e2) u
             ((k1:(((A#A->bool)#B->A)->bool)->(B#A->bool)) z)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `ring_localization r (s:A->bool)`;
      `ring_fractionate r (s:A->bool)`; `G1:B group`; `e1:A->B->B`;
      `FST(module_localization r s (G2:C group,e2:A->C->C))`;
      `SND(module_localization r s (G2:C group,e2:A->C->C))`;
      `(k2:(((A#A->bool)#C->A)->bool)->(C#A->bool)) o
       base_change_map (r,ring_localization r s) (ring_fractionate r s)
         ((G1:B group,e1:A->B->B),(G2:C group,e2:A->C->C)) u`;
      `module_localization_map r s (G1:B group,e1:A->B->B)
         (G2:C group,e2:A->C->C) u o
       (k1:(((A#A->bool)#B->A)->bool)->(B#A->bool))`]
     BASE_CHANGE_MODULE_HOMOMORPHISM_EQ) THEN
    ASM_REWRITE_TAC[PAIR; o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `base_change_module (r,ring_localization r s) (ring_fractionate r s)
                           (G2:C group,e2:A->C->C)` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `module_localization r s (G1:B group,e1:A->B->B)` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_1; MODULE_FRACTIONATE_IN_CARRIER] THEN
      ASM_SIMP_TAC[module_fractionate; RING_MULTSYS]];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`z:((A#A->bool)#B->A)->bool`; `z':((A#A->bool)#B->A)->bool`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    AP_TERM `k2:(((A#A->bool)#C->A)->bool)->(C#A->bool)` o
    check (fun th -> is_eq(concl th) && can (find_term (fun t -> is_const t &&
       fst(dest_const t) = "base_change_map")) (lhand(concl th)))) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    let c = snd(strip_forall(concl th)) in
    is_imp c && is_eq(rand c) && is_var(lhand(rand c)) &&
    can (find_term ((=)
      `k1:(((A#A->bool)#B->A)->bool)->(B#A->bool)`)) c)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    let c = snd(strip_forall(concl th)) in
    is_imp c && is_eq(rand c) && is_var(lhand(rand c)) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "module_localization_map")) c)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
    check (fun th -> let f,_ = strip_comb(concl th) in
      is_const f && fst(dest_const f) = "group_homomorphism" &&
      rand(concl th) = `k1:(((A#A->bool)#B->A)->bool)->(B#A->bool)`)) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Localization is flat. An ideal j disjoint from S extends to a proper      *)
(* ideal of S^-1 r (MODULE_IDEAL_PRODUCT_LOCALIZATION_PROPER).               *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_LOCALIZATION = prove
 (`!(r:A ring) s.
        ring_multsys r s
        ==> flat_module r (algebra_module (r,ring_localization r s)
                                         (ring_fractionate r s))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_FRACTIONATE) THEN
  MATCH_MP_TAC FLAT_MODULE_SPECIAL_TYPE THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`G1:A group`; `e1:A->A->A`; `G2:A group`; `e2:A->A->A`; `u:A->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [module_monomorphism]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    MODULE_MONOMORPHISM_TENSOR_MODULE_MAP_SWAP o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `(G1:A group,e1:A->A->A)`;
                 `(G2:A group,e2:A->A->A)`; `u:A->A`]
                BASE_CHANGE_LOCALIZATION_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_GEN; base_change_module;
                  base_change_map; FST] THEN
  STRIP_TAC THEN CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `algebra_module (r:A ring,ring_localization r (s:A->bool))
                    (ring_fractionate r s)`;
    `(G1:A group,e1:A->A->A)`;
    `algebra_module (r:A ring,ring_localization r (s:A->bool))
                    (ring_fractionate r s)`;
    `(G2:A group,e2:A->A->A)`; `\z:A#A->bool. z`; `u:A->A`]
   TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_HOMOMORPHISM_ID]);;

let MODULE_IDEAL_PRODUCT_LOCALIZATION_PROPER = prove
 (`!r s (j:A->bool).
        ring_multsys r s /\ ring_ideal r j /\ j INTER s = {}
        ==> ~(module_ideal_product r
               (algebra_module (r,ring_localization r s) (ring_fractionate r s))
               j (ring_carrier(ring_localization r s)) =
              ring_carrier(ring_localization r s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `j:A->bool`]
    PROPER_IDEAL_LOCALIZATION) THEN
  ASM_REWRITE_TAC[proper_ideal; PSUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_ideal_product r
      (algebra_module (r,ring_localization r s) (ring_fractionate r s))
      j (ring_carrier(ring_localization r s)) SUBSET
    {ring_localequiv r s (a,b) | a,b | a IN j /\ (b:A) IN s}`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_ALGEBRA_SUBSET THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[ring_fractionate; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `ring_1 r:A`] THEN
    ASM_SMT_TAC[ring_multsys];
    ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Free modules are flat: for an ideal j the multiplication map              *)
(* j (x) r^(k) -> r^(k) is an instance of the injective map                  *)
(* N (x) r^(k) -> N^(k), x (x) y |-> (y_i x)_i, of tensor.ml.                *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool). flat_module r (free_module r k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[flat_module] THEN
  X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN
  ABBREV_TAC
   `J = (subgroup_generated (ring_additive_group r) j,ring_mul (r:A ring))` THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] MODULE_RING_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`;
                 `free_module (r:A ring) (k:K->bool)`]
                MODULE_BILINEAR_RING_IDEAL) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_GEN])) THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`;
                 `free_module (r:A ring) (k:K->bool)`;
                 `free_module (r:A ring) (k:K->bool)`;
                 `SND(free_module (r:A ring) (k:K->bool))`]
                TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `k:K->bool`]
                MODULE_BILINEAR_FREE_MODULE_SUM_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `J:A group#(A->A->A)`; `free_module (r:A ring) (k:K->bool)`;
    `sum_module (k:K->bool) (\i. J:A group#(A->A->A))`;
    `\x y. RESTRICTION (k:K->bool)
             (\i. SND (J:A group#(A->A->A)) ((y:K->A) i) (x:A))`]
   TENSOR_LIFT_GEN) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_SUM_MODULE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `k:K->bool`]
                MODULE_MONOMORPHISM_TENSOR_FREE_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `J:A group#(A->A->A)`;
                 `ring_module (r:A ring)`]
                MODULE_HOMOMORPHISM_SUM_MODULE_INCLUSION) THEN
  ASM_REWRITE_TAC[GSYM free_module] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r (J:A group#(A->A->A),
                                                free_module (r:A ring)
                                                  (k:K->bool))))
        ==> tensor_lift r (J,free_module r k) (free_module r k)
                        (SND(free_module r k)) z =
            tensor_lift r (J,free_module r k) (sum_module k (\i. J))
                        (\x y. RESTRICTION k (\i. SND J (y i) x)) z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `J:A group#(A->A->A)`; `free_module (r:A ring) (k:K->bool)`;
      `free_module (r:A ring) (k:K->bool)`;
      `tensor_lift r (J:A group#(A->A->A),free_module (r:A ring) (k:K->bool))
                   (free_module r k) (SND(free_module r k))`;
      `(\x:K->A. x) o
       tensor_lift r (J:A group#(A->A->A),free_module (r:A ring) (k:K->bool))
                   (sum_module k (\i. J))
                   (\x y. RESTRICTION k (\i. SND J ((y:K->A) i) (x:A)))`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `sum_module (k:K->bool) (\i. J:A group#(A->A->A))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `y:K->A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        check (fun th -> rand(concl th) = `\x:A. x` &&
                         can (find_term ((=) `ring_module(r:A ring)`))
                             (concl th))) THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. i IN k ==> (y:K->A) i IN ring_carrier r` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(y:K->A) IN group_carrier(FST(free_module (r:A ring) (k:K->bool)))` THEN
      SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM];
      ALL_TAC] THEN
    EXPAND_TAC "J" THEN
    REWRITE_TAC[SND; FREE_MODULE_OPERATIONS; RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RING_MUL_SYM];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`z:(A#(K->A)->A)->bool`; `z':(A#(K->A)->A)->bool`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    let c = snd(strip_forall(concl th)) in
    is_imp c && is_eq(rand c) && is_var(lhand(rand c)) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "RESTRICTION")) c)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN ASM_SIMP_TAC[]);;

let FLAT_MODULE_RING_MODULE = prove
 (`!r:A ring. flat_module r (ring_module r)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) {one}`;
                 `ring_module(r:A ring)`] FLAT_MODULE_ISOMORPHIC) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[MODULE_FREE_MODULE; MODULE_RING_MODULE;
              FLAT_MODULE_FREE_MODULE] THEN
  REWRITE_TAC[free_module] THEN
  MP_TAC(ISPECL [`r:A ring`; `one`; `\i:1. ring_module(r:A ring)`]
                ISOMORPHIC_SUM_MODULE_SING) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Over a PID, flat <=> torsion-free. For a nonzero a in a domain,           *)
(* (a) (x) M ~= M by MODULE_TENSOR_PRINCIPAL_IDEAL, and under this           *)
(* isomorphism the multiplication map becomes x |-> a x. Over a field every  *)
(* module is flat (FLAT_MODULE_FIELD).                                       *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_IMP_TORSION_FREE = prove
 (`!r (M:B group#(A->B->B)).
        integral_domain r /\ module r M /\ flat_module r M
        ==> module_torsion r M = {group_id(FST M)}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[module_torsion; EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `x:B` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
               (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC));
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID] THEN
    EXISTS_TAC `ring_1 r:A` THEN
    ASM_SIMP_TAC[RING_1; INTEGRAL_DOMAIN_NONTRIVIAL] THEN
    MODULE_NORM_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `(G:B group,e:A->B->B)`]
                MODULE_TENSOR_PRINCIPAL_IDEAL) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ideal_generated r {a:A}` o
    GEN_REWRITE_RULE I [flat_module]) THEN
  ASM_REWRITE_TAC[FST; SND; RING_IDEAL_IDEAL_GENERATED;
                  MODULE_MONOMORPHISM_GEN] THEN
  ABBREV_TAC
   `J = (subgroup_generated (ring_additive_group r) (ideal_generated r {a}),
         ring_mul (r:A ring))` THEN
  STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `b:((A#B->A)->bool)->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(a:A) IN group_carrier(FST(J:A group#(A->A->A)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_RING_IDEAL;
             RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN `module r (J:A group#(A->A->A))` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN
    MESON_TAC[MODULE_RING_IDEAL; RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(b:((A#B->A)->bool)->B)
      (group_id(FST(tensor_module r (J:A group#(A->A->A),
                                     (G:B group,e:A->B->B))))) =
    group_id G`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> rand(concl th) = `b:((A#B->A)->bool)->B`)) THEN
    SIMP_TAC[group_homomorphism; FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_tensor r (J:A group#(A->A->A),(G:B group,e:A->B->B)) (a:A) (x:B) =
    group_id(FST(tensor_module r (J,(G,e))))`
  MP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      let c = snd(strip_forall(concl th)) in
      is_imp c && is_eq(rand c) && is_var(lhand(rand c)) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "tensor_lift")) c)) THEN
    MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`;
                   `(G:B group,e:A->B->B)`] MODULE_TENSOR_BILINEAR_GEN) THEN
    ASM_SIMP_TAC[FST; GROUP_ID] THEN DISCH_TAC THEN
    MODULE_NORM_TAC[GROUP_ID];
    DISCH_THEN(MP_TAC o AP_TERM `b:((A#B->A)->bool)->B`) THEN
    ASM_SIMP_TAC[]]);;

let PID_TORSION_FREE_IMP_FLAT_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        PID r /\ module r M /\ module_torsion r M = {group_id(FST M)}
        ==> flat_module r M`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  REWRITE_TAC[flat_module] THEN X_GEN_TAC `j:A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?a:A. a IN ring_carrier r /\ ideal_generated r {a} = j`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PID; principal_ideal]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {a:A}`] MODULE_RING_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {a:A}`;
                 `M:B group#(A->B->B)`] MODULE_BILINEAR_RING_IDEAL) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  ABBREV_TAC
   `J = (subgroup_generated (ring_additive_group r) (ideal_generated r {a}),
         ring_mul (r:A ring))` THEN
  DISCH_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `M:B group#(A->B->B)`; `SND(M:B group#(A->B->B))`]
                TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN
  MAP_EVERY X_GEN_TAC [`z:(A#B->A)->bool`; `z':(A#B->A)->bool`] THEN
  STRIP_TAC THEN ASM_CASES_TAC `a:A = ring_0 r` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `!w. w IN group_carrier(FST(tensor_module r (J,M)))
          ==> w = group_id(FST(tensor_module r (J:A group#(A->A->A),
                                                M:B group#(A->B->B))))`
     (fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `J:A group#(A->A->A)`; `M:B group#(A->B->B)`;
      `tensor_module r (J:A group#(A->A->A),M:B group#(A->B->B))`;
      `\w:(A#B->A)->bool. w`;
      `\w:(A#B->A)->bool. group_id(FST(tensor_module r
                         (J:A group#(A->A->A),M:B group#(A->B->B))))`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_ID;
                 MODULE_HOMOMORPHISM_ZERO] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY X_GEN_TAC [`c:A`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `c = group_id(FST(J:A group#(A->A->A)))` SUBST1_TAC THENL
     [UNDISCH_TAC `(c:A) IN group_carrier(FST(J:A group#(A->A->A)))` THEN
      EXPAND_TAC "J" THEN
      SIMP_TAC[FST; IDEAL_GENERATED_0; CARRIER_SUBGROUP_GENERATED_RING_IDEAL;
               RING_IDEAL_0; RING_IDEAL_IDEAL_GENERATED; IN_SING] THEN
      REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; RING_ADDITIVE_GROUP];
      ASM_SIMP_TAC[MODULE_TENSOR_ZERO_GEN]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `M:B group#(A->B->B)`]
                MODULE_TENSOR_PRINCIPAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:((A#B->A)->bool)->B` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "tensor_lift")) (concl th))) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(b:((A#B->A)->bool)->B) z = b z'` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_TORSION_FREE_SMUL_CANCEL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `M:B group#(A->B->B)`; `a:A`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `module_tensor r (J:A group#(A->A->A),M:B group#(A->B->B)) a
                  ((b:((A#B->A)->bool)->B) z)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]]);;

let FLAT_MODULE_PID = prove
 (`!r (M:B group#(A->B->B)).
        PID r /\ module r M
        ==> (flat_module r M <=> module_torsion r M = {group_id(FST M)})`,
  MESON_TAC[FLAT_MODULE_IMP_TORSION_FREE; PID_TORSION_FREE_IMP_FLAT_MODULE;
            PID_IMP_INTEGRAL_DOMAIN]);;

let FLAT_MODULE_FIELD = prove
 (`!r (M:B group#(A->B->B)). field r /\ module r M ==> flat_module r M`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `module_torsion r (G:B group,e:A->B->B) = {group_id G}`
  ASSUME_TAC THENL
   [REWRITE_TAC[module_torsion; EXTENSION; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `x:B` THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
      MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `a:A`; `x:B`]
        MODULE_SMUL_UNIT_EQ_ID) THEN
      ASM_SIMP_TAC[FIELD_UNIT; FST; SND];
      DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_ID) THEN
      ASM_SIMP_TAC[GROUP_ID] THEN EXISTS_TAC `ring_1 r:A` THEN
      ASM_SIMP_TAC[RING_1; GSYM TRIVIAL_RING_10; FIELD_IMP_NONTRIVIAL_RING]];
    ASM_MESON_TAC[FLAT_MODULE_PID; FIELD_IMP_PID; FST]]);;

(* ------------------------------------------------------------------------- *)
(* Flat M: u (x) 1 is injective for every monomorphism u from N into a free  *)
(* module whose values are supported in a fixed finite set t. Induction on   *)
(* t: split off one coordinate i, whose image is an ideal j, and chase       *)
(* N0 (x) M -> N (x) M -> j (x) M with N0 = {x | u x i = 0}.                 *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_TENSOR_MONOMORPHISM_FINITE_SUPPORT = prove
 (`!r (M:B group#(A->B->B)) (k:K->bool) t.
        flat_module r M /\ module r M /\ FINITE t
        ==> !(N:C group#(A->C->C)) u.
                module r N /\ module_monomorphism r (N,free_module r k) u /\
                (!x i. x IN group_carrier(FST N) /\ i IN k /\ ~(i IN t)
                       ==> u x i = ring_0 r)
                ==> module_monomorphism r
                     (tensor_module r (N,M),tensor_module r (free_module r k,M))
                     (tensor_module_map r (N,M) (free_module r k,M) u (\x. x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `FINITE (t:K->bool)` THEN SPEC_TAC(`t:K->bool`,`t:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN
    MAP_EVERY X_GEN_TAC [`N:C group#(A->C->C)`; `u:C->K->A`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
                [MODULE_MONOMORPHISM_GEN]) THEN
    SUBGOAL_THEN
     `group_carrier(FST(N:C group#(A->C->C))) = {group_id(FST N)}`
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_SING] THEN
      X_GEN_TAC `x:C` THEN EQ_TAC THENL
       [DISCH_TAC; DISCH_THEN SUBST1_TAC THEN MESON_TAC[GROUP_ID]] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[GROUP_ID] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [group_homomorphism] o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[FREE_MODULE_OPERATIONS] THEN CONV_TAC SYM_CONV THEN
      REWRITE_TAC[RESTRICTION_UNIQUE] THEN ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism] o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; CARRIER_FREE_MODULE;
                  IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN
    ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_FREE_MODULE;
                 MODULE_HOMOMORPHISM_ID; TENSOR_MODULE_TRIVIAL_LEFT; IN_SING];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `t:K->bool`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`N:C group#(A->C->C)`; `u:C->K->A`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(i:K) IN k` THENL
   [ALL_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[IN_INSERT]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `u:C->K->A`)) THEN
  SUBGOAL_THEN
   `module_homomorphism (r:A ring) (free_module r (k:K->bool),ring_module r)
                        (\y:K->A. y i)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `\i:K. ring_module(r:A ring)`;
                   `i:K`] MODULE_HOMOMORPHISM_SUM_PROJECTION) THEN
    ASM_REWRITE_TAC[GSYM free_module];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism (r:A ring) (N:C group#(A->C->C),ring_module r)
                        (\x:C. (u:C->K->A) x i)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\x:C. (u:C->K->A) x i) = (\y:K->A. y i) o u` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `free_module (r:A ring) (k:K->bool)` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `j = IMAGE (\x:C. (u:C->K->A) x i)
    (group_carrier(FST(N:C group#(A->C->C))))` THEN
  SUBGOAL_THEN `ring_ideal r (j:A->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBMODULE_RING_MODULE] THEN EXPAND_TAC "j" THEN
    MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `N:C group#(A->C->C)` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(N:C group#(A->C->C))`;
                   `SND(N:C group#(A->C->C))`] SUBMODULE_CARRIER) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  ABBREV_TAC
   `J = (subgroup_generated (ring_additive_group r) j,ring_mul (r:A ring))` THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] MODULE_RING_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [MODULE_MONOMORPHISM_GEN] o check
      (fun th -> rand(concl th) = `\x:A. x`)) THEN
  SUBGOAL_THEN `group_carrier(FST(J:A group#(A->A->A))) = j` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN
    SIMP_TAC[FST; CARRIER_SUBGROUP_GENERATED_RING_IDEAL;
             ASSUME `ring_ideal r (j:A->bool)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_homomorphism (r:A ring)
                 (N:C group#(A->C->C),J:A group#(A->A->A))
                   (\x:C. (u:C->K->A) x i)`
  ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN
    MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `ring_module(r:A ring)`;
                   `j:A->bool`; `\x:C. (u:C->K->A) x i`]
                  MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET_REFL]; ALL_TAC] THEN
    REWRITE_TAC[ring_module; FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_epimorphism (r:A ring)
                 (N:C group#(A->C->C),J:A group#(A->A->A))
                   (\x:C. (u:C->K->A) x i)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN]; ALL_TAC] THEN
  ABBREV_TAC
   `n0 = {x | x IN group_carrier(FST(N:C group#(A->C->C))) /\
              (u:C->K->A) x i = ring_0 r}` THEN
  SUBGOAL_THEN
   `!x:C. x IN n0 <=>
          x IN group_carrier(FST(N:C group#(A->C->C))) /\
          (u:C->K->A) x i = ring_0 r`
  ASSUME_TAC THENL
   [EXPAND_TAC "n0" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `submodule (r:A ring) (N:C group#(A->C->C)) n0` ASSUME_TAC THENL
   [EXPAND_TAC "n0" THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(N:C group#(A->C->C))`;
                   `SND(N:C group#(A->C->C))`;
                   `ring_additive_group(r:A ring)`; `ring_mul(r:A ring)`;
                   `\x:C. (u:C->K->A) x i`] SUBMODULE_GROUP_KERNEL) THEN
    REWRITE_TAC[PAIR; GSYM ring_module; MODULE_RING_MODULE; group_kernel;
                RING_ADDITIVE_GROUP] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `N0 = (subgroup_generated (FST(N:C group#(A->C->C))) n0,SND N)` THEN
  SUBGOAL_THEN `module (r:A ring) (N0:C group#(A->C->C))` ASSUME_TAC THENL
   [EXPAND_TAC "N0" THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(N:C group#(A->C->C))`;
                   `SND(N:C group#(A->C->C))`; `n0:C->bool`]
                     MODULE_SUBMODULE) THEN
    REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(FST(N0:C group#(A->C->C))) = n0` ASSUME_TAC THENL
   [EXPAND_TAC "N0" THEN REWRITE_TAC[FST] THEN
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `SND(N:C group#(A->C->C))`] THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `n0:C->bool`]
                MODULE_MONOMORPHISM_SUBMODULE_INCLUSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [MODULE_MONOMORPHISM_GEN] o check
      (fun th -> rand(concl th) = `\x:C. x`)) THEN
  SUBGOAL_THEN `module_monomorphism (r:A ring)
                 (N0:C group#(A->C->C),free_module r (k:K->bool)) (u:C->K->A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN CONJ_TAC THENL
     [EXPAND_TAC "N0" THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN STRIP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`N0:C group#(A->C->C)`; `u:C->K->A`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`x:C`; `l:K`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `l:K = i` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `module_exactness (r:A ring)
     (N0:C group#(A->C->C),N:C group#(A->C->C),J:A group#(A->A->A))
     ((\x:C. x),(\x:C. (u:C->K->A) x i))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN
    ASM_REWRITE_TAC[group_image; group_kernel; IMAGE_ID] THEN
    EXPAND_TAC "J" THEN
    REWRITE_TAC[FST; CONJUNCT2 SUBGROUP_GENERATED; RING_ADDITIVE_GROUP] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(subgroup_generated (FST(N:C group#(A->C->C))) n0,
      SND(N:C group#(A->C->C)))`;
    `N:C group#(A->C->C)`;
    `(subgroup_generated (ring_additive_group r) (j:A->bool),
      ring_mul(r:A ring))`;
    `M:B group#(A->B->B)`; `\x:C. x`; `\x:C. (u:C->K->A) x i`]
   TENSOR_MODULE_RIGHT_EXACT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] FLAT_MODULE_INCLUSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `j:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
                 `M:B group#(A->B->B)`; `ring_module(r:A ring)`;
                 `M:B group#(A->B->B)`; `\y:K->A. y i`; `\x:B. x`]
                TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_RING_MODULE;
               MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
                 `free_module (r:A ring) (k:K->bool)`;
                 `M:B group#(A->B->B)`; `u:C->K->A`; `\x:B. x`]
                TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(tensor_module (r:A ring)
                                 (N0:C group#(A->C->C),M:B group#(A->B->B))))
        ==> tensor_module_map r (N:C group#(A->C->C),M)
          (free_module r k,M) u (\x. x)
              (tensor_module_map r (N0,M) (N,M) (\x:C. x) (\z:B. z) w) =
            tensor_module_map r (N0,M) (free_module r k,M) (u:C->K->A)
                              (\x:B. x) w`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `N0:C group#(A->C->C)`; `M:B group#(A->B->B)`;
      `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
      `free_module (r:A ring) (k:K->bool)`; `M:B group#(A->B->B)`;
      `\x:C. x`; `\z:B. z`; `u:C->K->A`; `\x:B. x`]
     TENSOR_MODULE_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_ID] THEN
    REWRITE_TAC[o_DEF; ETA_AX] THEN
    DISCH_TAC THEN X_GEN_TAC `w:(C#B->A)->bool` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module (r:A ring)
                                 (N:C group#(A->C->C),M:B group#(A->B->B))))
        ==> tensor_module_map r (J:A group#(A->A->A),M) (ring_module r,M)
                              (\x:A. x) (\x:B. x)
              (tensor_module_map r (N,M) (J,M) (\x:C. (u:C->K->A) x i)
                                 (\z:B. z) z) =
            tensor_module_map r (free_module r k,M) (ring_module r,M)
                              (\y:K->A. y i) (\x:B. x)
              (tensor_module_map r (N,M) (free_module r k,M) u (\x:B. x) z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:(C#B->A)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
      `J:A group#(A->A->A)`; `M:B group#(A->B->B)`;
      `ring_module(r:A ring)`; `M:B group#(A->B->B)`;
      `\x:C. (u:C->K->A) x i`; `\z:B. z`; `\x:A. x`; `\x:B. x`]
     TENSOR_MODULE_MAP_COMPOSE) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
      `free_module (r:A ring) (k:K->bool)`; `M:B group#(A->B->B)`;
      `ring_module(r:A ring)`; `M:B group#(A->B->B)`;
      `u:C->K->A`; `\x:B. x`; `\y:K->A. y i`; `\x:B. x`]
     TENSOR_MODULE_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_RING_MODULE;
                 MODULE_HOMOMORPHISM_ID] THEN
    REWRITE_TAC[o_DEF; ETA_AX] THEN
    DISCH_THEN(MP_TAC o SPEC `z:(C#B->A)->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_THEN(MP_TAC o SPEC `z:(C#B->A)->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r (N0:C group#(A->C->C),M:B group#(A->B->B))`;
    `tensor_module r (N:C group#(A->C->C),M:B group#(A->B->B))`;
    `tensor_module r (J:A group#(A->A->A),M:B group#(A->B->B))`;
    `tensor_module r (free_module (r:A ring) (k:K->bool),M:B group#(A->B->B))`;
    `tensor_module r (ring_module(r:A ring),M:B group#(A->B->B))`;
    `tensor_module_map (r:A ring) (N0:C group#(A->C->C),M:B group#(A->B->B))
                       (N:C group#(A->C->C),M) (\x:C. x) (\z:B. z)`;
    `tensor_module_map (r:A ring) (N:C group#(A->C->C),M:B group#(A->B->B))
                       (J:A group#(A->A->A),M)
                         (\x:C. (u:C->K->A) x i) (\z:B. z)`;
    `tensor_module_map (r:A ring)
     (free_module r (k:K->bool),M:B group#(A->B->B))
                       (ring_module r,M) (\y:K->A. y i) (\x:B. x)`;
    `tensor_module_map (r:A ring) (N0:C group#(A->C->C),M:B group#(A->B->B))
                       (free_module r (k:K->bool),M) (u:C->K->A) (\x:B. x)`;
    `tensor_module_map (r:A ring) (N:C group#(A->C->C),M:B group#(A->B->B))
                       (free_module r (k:K->bool),M) (u:C->K->A) (\x:B. x)`;
    `tensor_module_map (r:A ring) (J:A group#(A->A->A),M:B group#(A->B->B))
                       (ring_module r,M) (\x:A. x) (\x:B. x)`]
   MODULE_MONOMORPHISM_EXACT_CHASE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Flat M: u (x) 1 is injective for every monomorphism u into a free module. *)
(* Each element of N (x) M comes from N_t (x) M, where N_t is the submodule  *)
(* of x whose images are supported in a finite set t; these images form a    *)
(* directed family of submodules containing the pure tensors.                *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_TENSOR_MONOMORPHISM_FREE = prove
 (`!r (M:B group#(A->B->B)) (k:K->bool) (N:C group#(A->C->C)) u.
        flat_module r M /\ module r M /\ module r N /\
        module_monomorphism r (N,free_module r k) u
        ==> module_monomorphism r
             (tensor_module r (N,M),tensor_module r (free_module r k,M))
             (tensor_module_map r (N,M) (free_module r k,M) u (\x. x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `u:C->K->A`)) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(N:C group#(A->C->C)))
        ==> (u:C->K->A) x IN group_carrier(FST(free_module (r:A ring) k))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
                MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> rand(concl th) = `u:C->K->A`)) THEN
    SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC
   `n = \t:K->bool.
          {x | x IN group_carrier(FST(N:C group#(A->C->C))) /\
               !i. i IN k /\ ~(i IN t) ==> (u:C->K->A) x i = ring_0 r}` THEN
  SUBGOAL_THEN
   `!t. submodule r (N:C group#(A->C->C)) ((n:(K->bool)->C->bool) t)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:K->bool` THEN
    MP_TAC(ISPECL
     [`r:A ring`; `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
      `FST(free_module (r:A ring) (k:K->bool))`;
      `SND(free_module (r:A ring) (k:K->bool))`; `u:C->K->A`;
      `{y | y IN group_carrier(FST(free_module r k)) /\
            !i. i IN k /\ ~(i IN t) ==> (y:K->A) i = ring_0 r}`]
     SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[PAIR; SUBMODULE_FREE_MODULE_SUPPORT;
                    MODULE_FREE_MODULE] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    EXPAND_TAC "n" THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. group_carrier(subgroup_generated (FST(N:C group#(A->C->C)))
                       ((n:(K->bool)->C->bool) t)) = n t`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `SND(N:C group#(A->C->C))`] THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. module r (subgroup_generated (FST(N:C group#(A->C->C)))
                   ((n:(K->bool)->C->bool) t),SND N)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(N:C group#(A->C->C))`;
                   `SND(N:C group#(A->C->C))`;
                   `(n:(K->bool)->C->bool) t`] MODULE_SUBMODULE) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. module_homomorphism r
         ((subgroup_generated (FST(N:C group#(A->C->C)))
                              ((n:(K->bool)->C->bool) t),SND N),N) (\x. x)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`;
                   `(n:(K->bool)->C->bool) t`]
                  MODULE_MONOMORPHISM_SUBMODULE_INCLUSION) THEN
    SIMP_TAC[MODULE_MONOMORPHISM_GEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. FINITE t
        ==> module_monomorphism r
             (tensor_module r
               ((subgroup_generated (FST(N:C group#(A->C->C)))
                                    ((n:(K->bool)->C->bool) t),SND N),M),
              tensor_module r (free_module r k,M))
             (tensor_module_map r
               ((subgroup_generated (FST N) (n t),SND N),M)
               (free_module r k,M) (u:C->K->A) (\x:B. x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:K->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `k:K->bool`; `t:K->bool`]
                  FLAT_MODULE_TENSOR_MONOMORPHISM_FINITE_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FST] THEN CONJ_TAC THENL
     [REWRITE_TAC[MODULE_MONOMORPHISM_GEN; FST] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN EXPAND_TAC "n" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      EXPAND_TAC "n" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `im = \t. IMAGE (tensor_module_map r
                     ((subgroup_generated (FST(N:C group#(A->C->C)))
                                          ((n:(K->bool)->C->bool) t),SND N),M)
                     (N,M) (\x:C. x) (\y:B. y))
                   (group_carrier(FST(tensor_module r
                     ((subgroup_generated (FST N) (n t),SND N),
                      M:B group#(A->B->B)))))` THEN
  SUBGOAL_THEN
   `!t1 t2. (im:(K->bool)->((C#B->A)->bool)->bool) t1 SUBSET im (t1 UNION t2)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t1:K->bool`; `t2:K->bool`] THEN
    EXPAND_TAC "im" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `w:(C#B->A)->bool` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    SUBGOAL_THEN
     `module_homomorphism r
       ((subgroup_generated (FST(N:C group#(A->C->C)))
                            ((n:(K->bool)->C->bool) t1),SND N),
        (subgroup_generated (FST N) (n (t1 UNION t2)),SND N)) (\x:C. x)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN
      ASM_REWRITE_TAC[FST; IMAGE_ID] THEN
      EXPAND_TAC "n" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `(subgroup_generated (FST(N:C group#(A->C->C)))
                           ((n:(K->bool)->C->bool) t1),SND N)`;
      `M:B group#(A->B->B)`;
      `(subgroup_generated (FST(N:C group#(A->C->C)))
                           ((n:(K->bool)->C->bool) (t1 UNION t2)),SND N)`;
      `M:B group#(A->B->B)`; `\x:C. x`; `\y:B. y`] TENSOR_MODULE_MAP_GEN) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN
    DISCH_THEN(MP_TAC o
               MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
               CONJUNCT1) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    EXISTS_TAC
     `tensor_module_map r
       ((subgroup_generated (FST(N:C group#(A->C->C)))
                            ((n:(K->bool)->C->bool) t1),SND N),M)
       ((subgroup_generated (FST N) (n (t1 UNION t2)),SND N),M)
       (\x:C. x) (\y:B. y) w` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `(subgroup_generated (FST(N:C group#(A->C->C)))
                           ((n:(K->bool)->C->bool) t1),SND N)`;
      `M:B group#(A->B->B)`;
      `(subgroup_generated (FST(N:C group#(A->C->C)))
                           ((n:(K->bool)->C->bool) (t1 UNION t2)),SND N)`;
      `M:B group#(A->B->B)`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
      `\x:C. x`; `\y:B. y`; `\x:C. x`; `\y:B. y`]
     TENSOR_MODULE_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN REWRITE_TAC[o_DEF; ETA_AX] THEN
    DISCH_THEN(MP_TAC o SPEC `w:(C#B->A)->bool`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(FST(tensor_module r
                      (N:C group#(A->C->C),M:B group#(A->B->B))))
    SUBSET UNIONS {(im:(K->bool)->((C#B->A)->bool)->bool) t | FINITE t}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(N:C group#(A->C->C))`;
                   `SND(N:C group#(A->C->C))`;
                   `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`]
                  MODULE_SPAN_MODULE_TENSOR) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `FST(tensor_module r (N:C group#(A->C->C),M:B group#(A->B->B)))`;
      `SND(tensor_module r (N:C group#(A->C->C),M:B group#(A->B->B)))`]
     MODULE_SPAN_MINIMAL) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_UNIONS_DIRECTED THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
        EXISTS_TAC `(im:(K->bool)->((C#B->A)->bool)->bool) {}` THEN
        EXISTS_TAC `{}:K->bool` THEN REWRITE_TAC[FINITE_EMPTY];
        REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `s:((C#B->A)->bool)->bool` THEN
        DISCH_THEN(X_CHOOSE_THEN `t:K->bool` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[] THEN EXPAND_TAC "im" THEN
        MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC
         `tensor_module r ((subgroup_generated (FST(N:C group#(A->C->C)))
                    ((n:(K->bool)->C->bool) t),SND N),M:B group#(A->B->B))` THEN
        ASM_SIMP_TAC[MODULE_TENSOR_MODULE; TENSOR_MODULE_MAP_GEN;
                     MODULE_HOMOMORPHISM_ID] THEN
        MP_TAC(ISPECL
         [`r:A ring`;
          `FST(tensor_module r ((subgroup_generated (FST(N:C group#(A->C->C)))
                    ((n:(K->bool)->C->bool) t),SND N),M:B group#(A->B->B)))`;
          `SND(tensor_module r ((subgroup_generated (FST(N:C group#(A->C->C)))
                    ((n:(K->bool)->C->bool) t),SND N),M:B group#(A->B->B)))`]
         SUBMODULE_CARRIER) THEN
        REWRITE_TAC[PAIR; MODULE_TENSOR_MODULE];
        REWRITE_TAC[IN_ELIM_THM] THEN
        MAP_EVERY X_GEN_TAC
         [`s1:((C#B->A)->bool)->bool`; `s2:((C#B->A)->bool)->bool`] THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (X_CHOOSE_THEN `t1:K->bool` STRIP_ASSUME_TAC)
         (X_CHOOSE_THEN `t2:K->bool` STRIP_ASSUME_TAC)) THEN
        EXISTS_TAC `(im:(K->bool)->((C#B->A)->bool)->bool) (t1 UNION t2)` THEN
        CONJ_TAC THENL
         [EXISTS_TAC `t1 UNION t2:K->bool` THEN ASM_REWRITE_TAC[FINITE_UNION];
          ASM_REWRITE_TAC[UNION_SUBSET] THEN
          ONCE_REWRITE_TAC[UNION_COMM] THEN ASM_REWRITE_TAC[]]];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_UNIONS] THEN
      X_GEN_TAC `z:(C#B->A)->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `x:C` (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC))) THEN
      ABBREV_TAC `t = {i | i IN k /\ ~((u:C->K->A) x i = ring_0 r)}` THEN
      EXISTS_TAC `(im:(K->bool)->((C#B->A)->bool)->bool) t` THEN
      CONJ_TAC THENL
       [EXISTS_TAC `t:K->bool` THEN REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
        MP_TAC(SPEC `x:C` (ASSUME
         `!x. x IN group_carrier(FST(N:C group#(A->C->C)))
              ==> (u:C->K->A) x IN
                group_carrier(FST(free_module (r:A ring) k))`)) THEN
        SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM;
                 ASSUME `(x:C) IN group_carrier(FST(N:C group#(A->C->C)))`];
        ALL_TAC] THEN
      SUBGOAL_THEN `(x:C) IN (n:(K->bool)->C->bool) t` ASSUME_TAC THENL
       [EXPAND_TAC "n" THEN EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        CONJ_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "im" THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC
       `module_tensor r ((subgroup_generated (FST(N:C group#(A->C->C)))
                          ((n:(K->bool)->C->bool) t),SND N),M:B group#(A->B->B))
                      (x:C) (y:B)` THEN
      MP_TAC(ISPECL
       [`r:A ring`;
        `(subgroup_generated (FST(N:C group#(A->C->C)))
                             ((n:(K->bool)->C->bool) t),SND N)`;
        `M:B group#(A->B->B)`] MODULE_TENSOR_BILINEAR_GEN) THEN
      MP_TAC(ISPECL
       [`r:A ring`;
        `(subgroup_generated (FST(N:C group#(A->C->C)))
                             ((n:(K->bool)->C->bool) t),SND N)`;
        `M:B group#(A->B->B)`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
        `\x:C. x`; `\y:B. y`] TENSOR_MODULE_MAP_GEN) THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; FST]];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
                   `free_module (r:A ring) (k:K->bool)`;
                   `M:B group#(A->B->B)`; `u:C->K->A`; `\x:B. x`]
                  TENSOR_MODULE_MAP_GEN) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z:(C#B->A)->bool`; `z':(C#B->A)->bool`] THEN
  STRIP_TAC THEN
  UNDISCH_TAC
   `group_carrier(FST(tensor_module r
                      (N:C group#(A->C->C),M:B group#(A->B->B))))
    SUBSET UNIONS {(im:(K->bool)->((C#B->A)->bool)->bool) t | FINITE t}` THEN
  REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `z':(C#B->A)->bool` th) THEN
                       MP_TAC(SPEC `z:(C#B->A)->bool` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:K->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:K->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(z:(C#B->A)->bool) IN (im:(K->bool)->((C#B->A)->bool)->bool)
    (t1 UNION t2) /\
    (z':(C#B->A)->bool) IN im (t1 UNION t2)`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`t1:K->bool`; `t2:K->bool`] (ASSUME
       `!t1 t2. (im:(K->bool)->((C#B->A)->bool)->bool) t1 SUBSET
                im (t1 UNION t2)`)) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SUBST1_TAC(ISPECL [`t1:K->bool`; `t2:K->bool`] UNION_COMM) THEN
      MP_TAC(SPECL [`t2:K->bool`; `t1:K->bool`] (ASSUME
       `!t1 t2. (im:(K->bool)->((C#B->A)->bool)->bool) t1 SUBSET
                im (t1 UNION t2)`)) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXPAND_TAC "im" THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `w:(C#B->A)->bool` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `w':(C#B->A)->bool` STRIP_ASSUME_TAC)) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    (lhs(concl th) = `z:(C#B->A)->bool` ||
     lhs(concl th) = `z':(C#B->A)->bool`)))) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(subgroup_generated (FST(N:C group#(A->C->C)))
                         ((n:(K->bool)->C->bool) (t1 UNION t2)),SND N)`;
    `M:B group#(A->B->B)`; `N:C group#(A->C->C)`; `M:B group#(A->B->B)`;
    `free_module (r:A ring) (k:K->bool)`; `M:B group#(A->B->B)`;
    `\x:C. x`; `\y:B. y`; `u:C->K->A`; `\x:B. x`]
   TENSOR_MODULE_MAP_COMPOSE) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_ID] THEN
  REWRITE_TAC[o_DEF; ETA_AX] THEN DISCH_TAC THEN AP_TERM_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `t1 UNION t2:K->bool` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "FINITE")) (concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "module_monomorphism")) (concl th))) THEN
  REWRITE_TAC[FINITE_UNION; MODULE_MONOMORPHISM_GEN;
              ASSUME `FINITE(t1:K->bool)`; ASSUME `FINITE(t2:K->bool)`] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Flat M: u (x) 1 is injective for every monomorphism u: N' -> N, for N'    *)
(* and N of any types. First submodules, by the four lemma applied to a free *)
(* presentation F -> N restricted to F' -> N'; then any monomorphism, by     *)
(* factoring through its image. With FLAT_MODULE_SPECIAL_TYPE this shows     *)
(* the two definitions agree.                                                *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_TENSOR_MONOMORPHISM_SUBMODULE = prove
 (`!r (M:B group#(A->B->B)) (N:D group#(A->D->D)) n.
        flat_module r M /\ module r M /\ module r N /\ submodule r N n
        ==> module_monomorphism r
             (tensor_module r ((subgroup_generated (FST N) n,SND N),M),
              tensor_module r (N,M))
             (tensor_module_map r ((subgroup_generated (FST N) n,SND N),M)
                                (N,M) (\x. x) (\z. z))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `ph = \w:D->A. group_sum (FST(N:D group#(A->D->D)))
                     (group_carrier(FST N)) (\y. SND N (w y) y)` THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (free_module r (group_carrier(FST(N:D group#(A->D->D)))),N)
     (ph:(D->A)->D)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ph" THEN
    MP_TAC(ISPECL [`r:A ring`; `group_carrier(FST(N:D group#(A->D->D)))`;
                   `FST(N:D group#(A->D->D))`; `SND(N:D group#(A->D->D))`;
                   `\i:D. i`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(N:D group#(A->D->D)))
        ==> free_module_basis r (group_carrier(FST N)) y IN
            group_carrier(FST(free_module r (group_carrier(FST N)))) /\
            (ph:(D->A)->D) (free_module_basis r (group_carrier(FST N)) y) = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
    EXPAND_TAC "ph" THEN
    MP_TAC(ISPECL [`r:A ring`; `group_carrier(FST(N:D group#(A->D->D)))`;
                   `FST(N:D group#(A->D->D))`; `SND(N:D group#(A->D->D))`;
                   `\i:D. i`; `y:D`] GROUP_SUM_FREE_MODULE_BASIS) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))`;
    `SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))`;
    `FST(N:D group#(A->D->D))`; `SND(N:D group#(A->D->D))`;
    `ph:(D->A)->D`] SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_TAC THEN
  ABBREV_TAC
   `f' = {w | w IN group_carrier(FST(free_module (r:A ring)
                              (group_carrier(FST(N:D group#(A->D->D)))))) /\
              (ph:(D->A)->D) w IN n}` THEN
  ABBREV_TAC
   `kk = {w | w IN group_carrier(FST(free_module (r:A ring)
                              (group_carrier(FST(N:D group#(A->D->D)))))) /\
              (ph:(D->A)->D) w IN {group_id(FST N)}}` THEN
  SUBGOAL_THEN
   `submodule (r:A ring)
    (free_module r (group_carrier(FST(N:D group#(A->D->D)))))
              (f':(D->A)->bool) /\
    submodule r (free_module r (group_carrier(FST N))) (kk:(D->A)->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["f'"; "kk"] THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(N:D group#(A->D->D))`;
                   `SND(N:D group#(A->D->D))`] SUBMODULE_TRIVIAL) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{w | w IN group_carrier(FST(free_module (r:A ring)
                                 (group_carrier(FST(N:D group#(A->D->D)))))) /\
         (ph:(D->A)->D) w = group_id(FST N)} = kk`
  ASSUME_TAC THENL
   [EXPAND_TAC "kk" THEN REWRITE_TAC[IN_SING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(free_module (r:A ring)
                                (group_carrier(FST(N:D group#(A->D->D))))))
        ==> (ph:(D->A)->D) w IN group_carrier(FST N)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
                MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> rand(concl th) = `ph:(D->A)->D`)) THEN
    SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `n SUBSET group_carrier(FST(N:D group#(A->D->D))) /\
                group_id(FST N) IN n`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(N:D group#(A->D->D))`;
                   `SND(N:D group#(A->D->D))`; `n:D->bool`]
                  SUBMODULE_IMP_SUBGROUP) THEN
    ASM_REWRITE_TAC[PAIR] THEN SIMP_TAC[subgroup_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(kk:(D->A)->bool) SUBSET f' /\
    IMAGE (ph:(D->A)->D) f' = n /\
    IMAGE ph (group_carrier(FST(free_module (r:A ring)
                                 (group_carrier(FST(N:D group#(A->D->D))))))) =
    group_carrier(FST N) /\
    {w | w IN f' /\ ph w = group_id(FST N)} = kk`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["f'"; "kk"] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `y:D` THEN EQ_TAC THENL
       [STRIP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN
        EXISTS_TAC `free_module_basis (r:A ring)
                    (group_carrier(FST(N:D group#(A->D->D)))) y` THEN
        UNDISCH_TAC `n SUBSET group_carrier(FST(N:D group#(A->D->D)))` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `y:D`) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[]];
      GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE] THEN
      X_GEN_TAC `y:D` THEN EQ_TAC THENL
       [STRIP_TAC THEN ASM_SIMP_TAC[];
        DISCH_TAC THEN
        EXISTS_TAC `free_module_basis (r:A ring)
                    (group_carrier(FST(N:D group#(A->D->D)))) y` THEN
        ASM_SIMP_TAC[]];
      GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `w:D->A` THEN
      ASM_CASES_TAC `(ph:(D->A)->D) w = group_id(FST(N:D group#(A->D->D)))` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated
       (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
       (f':(D->A)->bool)) = f' /\
    group_carrier(subgroup_generated
       (FST(free_module r (group_carrier(FST N)))) (kk:(D->A)->bool)) = kk /\
    group_carrier(subgroup_generated (FST N) n) = n`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN EXISTS_TAC `r:A ring` THENL
     [EXISTS_TAC `SND(free_module (r:A ring)
                      (group_carrier(FST(N:D group#(A->D->D)))))`;
      EXISTS_TAC `SND(free_module (r:A ring)
                      (group_carrier(FST(N:D group#(A->D->D)))))`;
      EXISTS_TAC `SND(N:D group#(A->D->D))`] THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (subgroup_generated
       (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
       (f':(D->A)->bool),SND(free_module r (group_carrier(FST N)))) /\
    module r (subgroup_generated
       (FST(free_module (r:A ring) (group_carrier(FST N))))
       (kk:(D->A)->bool),SND(free_module r (group_carrier(FST N)))) /\
    module r (subgroup_generated (FST N) n,SND N) /\
    module r (subgroup_generated (FST N) {group_id(FST N)},SND N)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MODULE_SUBMODULE THEN
    ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(N:D group#(A->D->D))`;
                   `SND(N:D group#(A->D->D))`] SUBMODULE_TRIVIAL) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism (r:A ring)
    ((subgroup_generated
      (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
      (kk:(D->A)->bool),
      SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
     free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))
    (\x:D->A. x) /\
    module_homomorphism r
      ((subgroup_generated
        (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
        (kk:(D->A)->bool),
        SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
       (subgroup_generated
        (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
        (f':(D->A)->bool),
        SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))))
      (\x:D->A. x) /\
    module_monomorphism r
      ((subgroup_generated
        (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
        (f':(D->A)->bool),
        SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
       free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))
      (\x:D->A. x) /\
    module_homomorphism r
      ((subgroup_generated
        (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
        (f':(D->A)->bool),
        SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
       (subgroup_generated (FST(N:D group#(A->D->D))) n,SND N))
      (ph:(D->A)->D) /\
    module_homomorphism r
      ((subgroup_generated (FST(N:D group#(A->D->D))) n,SND N),N) (\x:D. x)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`;
                     `free_module (r:A ring)
                      (group_carrier(FST(N:D group#(A->D->D))))`;
                     `kk:(D->A)->bool`]
        MODULE_MONOMORPHISM_SUBMODULE_INCLUSION) THEN
      SIMP_TAC[MODULE_MONOMORPHISM_GEN];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`;
                       `free_module (r:A ring)
                        (group_carrier(FST(N:D group#(A->D->D))))`;
                       `kk:(D->A)->bool`]
          MODULE_MONOMORPHISM_SUBMODULE_INCLUSION) THEN
        SIMP_TAC[MODULE_MONOMORPHISM_GEN];
        ASM_REWRITE_TAC[FST; IMAGE_ID]];
      REWRITE_TAC[MODULE_MONOMORPHISM_SUBMODULE_INCLUSION];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[FST; SUBSET_REFL]];
      MP_TAC(ISPECL [`r:A ring`; `N:D group#(A->D->D)`; `n:D->bool`]
        MODULE_MONOMORPHISM_SUBMODULE_INCLUSION) THEN
      SIMP_TAC[MODULE_MONOMORPHISM_GEN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_epimorphism (r:A ring)
    ((subgroup_generated
      (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
      (f':(D->A)->bool),
      SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
     (subgroup_generated (FST(N:D group#(A->D->D))) n,SND N)) (ph:(D->A)->D) /\
    module_epimorphism r
      (free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))),N)
      (ph:(D->A)->D) /\
    module_exactness r
      ((subgroup_generated
        (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
        (kk:(D->A)->bool),
        SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
       (subgroup_generated
        (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
        (f':(D->A)->bool),
        SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
       (subgroup_generated (FST(N:D group#(A->D->D))) n,SND N))
      ((\x:D->A. x),(ph:(D->A)->D)) /\
    module_exactness r
      ((subgroup_generated
        (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
        (kk:(D->A)->bool),
        SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
       free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))),N)
      ((\x:D->A. x),(ph:(D->A)->D))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN; MODULE_EXACTNESS_GEN; FST;
                    group_image; group_kernel; IMAGE_ID] THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(subgroup_generated
     (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
     (kk:(D->A)->bool),
     SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))`;
    `(subgroup_generated
     (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
     (f':(D->A)->bool),
     SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))`;
    `(subgroup_generated (FST(N:D group#(A->D->D))) n,
      SND(N:D group#(A->D->D)))`;
    `M:B group#(A->B->B)`; `(\x:D->A. x)`;
    `(ph:(D->A)->D)`] TENSOR_MODULE_RIGHT_EXACT) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(subgroup_generated
     (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
     (kk:(D->A)->bool),
     SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))`;
    `free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))`;
    `N:D group#(A->D->D)`; `M:B group#(A->B->B)`; `(\x:D->A. x)`;
    `(ph:(D->A)->D)`] TENSOR_MODULE_RIGHT_EXACT) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                 `group_carrier(FST(N:D group#(A->D->D)))`;
                 `(subgroup_generated
                   (FST(free_module (r:A ring)
                        (group_carrier(FST(N:D group#(A->D->D))))))
                   (f':(D->A)->bool),
                   SND(free_module (r:A ring)
                       (group_carrier(FST(N:D group#(A->D->D))))))`;
                 `(\x:D->A. x)`] FLAT_MODULE_TENSOR_MONOMORPHISM_FREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `free_module (r:A ring)
                  (group_carrier(FST(N:D group#(A->D->D))))`; `f':(D->A)->bool`]
        MODULE_MONOMORPHISM_SUBMODULE_INCLUSION) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [MODULE_MONOMORPHISM_GEN]) THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module (r:A ring)
     ((subgroup_generated
       (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
       (kk:(D->A)->bool),
       SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
      M:B group#(A->B->B))`;
    `tensor_module (r:A ring)
     ((subgroup_generated
       (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
       (f':(D->A)->bool),
       SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
      M:B group#(A->B->B))`;
    `tensor_module (r:A ring)
     ((subgroup_generated (FST(N:D group#(A->D->D))) n,SND N),
      M:B group#(A->B->B))`;
    `(subgroup_generated (FST(N:D group#(A->D->D))) {group_id(FST N)},SND N)`;
    `tensor_module (r:A ring)
     ((subgroup_generated
       (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
       (kk:(D->A)->bool),
       SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
      M:B group#(A->B->B))`;
    `tensor_module (r:A ring)
     (free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))),
      M:B group#(A->B->B))`;
    `tensor_module (r:A ring) ((N:D group#(A->D->D)),M:B group#(A->B->B))`;
    `(subgroup_generated (FST(N:D group#(A->D->D))) {group_id(FST N)},SND N)`;
    `tensor_module_map (r:A ring)
     ((subgroup_generated
       (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
       (kk:(D->A)->bool),
       SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
      M:B group#(A->B->B))
     ((subgroup_generated
       (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
       (f':(D->A)->bool),
       SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
      M:B group#(A->B->B)) (\x:D->A. x) (\z:B. z)`;
    `tensor_module_map (r:A ring)
     ((subgroup_generated
       (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
       (f':(D->A)->bool),
       SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
      M:B group#(A->B->B))
     ((subgroup_generated (FST(N:D group#(A->D->D))) n,SND N),
      M:B group#(A->B->B)) (ph:(D->A)->D) (\z:B. z)`;
    `(\w:(D#B->A)->bool. group_id(FST (subgroup_generated
                                       (FST(N:D group#(A->D->D)))
                                       {group_id(FST N)},SND N)))`;
    `tensor_module_map (r:A ring)
     ((subgroup_generated
       (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
       (kk:(D->A)->bool),
       SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
      M:B group#(A->B->B))
     (free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))),
      M:B group#(A->B->B)) (\x:D->A. x) (\z:B. z)`;
    `tensor_module_map (r:A ring)
     (free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))),
      M:B group#(A->B->B)) ((N:D group#(A->D->D)),M:B group#(A->B->B))
     (ph:(D->A)->D) (\z:B. z)`;
    `(\w:(D#B->A)->bool. group_id(FST (subgroup_generated
                                       (FST(N:D group#(A->D->D)))
                                       {group_id(FST N)},SND N)))`;
    `(\x:((D->A)#B->A)->bool. x)`;
    `tensor_module_map (r:A ring)
     ((subgroup_generated
       (FST(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D))))))
       (f':(D->A)->bool),
       SND(free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))))),
      M:B group#(A->B->B))
     (free_module (r:A ring) (group_carrier(FST(N:D group#(A->D->D)))),
      M:B group#(A->B->B)) (\x:D->A. x) (\x:B. x)`;
    `tensor_module_map (r:A ring)
     ((subgroup_generated (FST(N:D group#(A->D->D))) n,SND N),
      M:B group#(A->B->B)) ((N:D group#(A->D->D)),M:B group#(A->B->B)) (\x:D. x)
     (\z:B. z)`; `(\x:D. x)`]
   MODULE_FOUR_LEMMA_MONO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MODULE_EPIMORPHISM_GEN; MODULE_HOMOMORPHISM_ID; IMAGE_ID];
    MP_TAC(ISPECL [`r:A ring`;
                   `(subgroup_generated (FST(N:D group#(A->D->D))) n,SND N)`;
                   `M:B group#(A->B->B)`; `N:D group#(A->D->D)`;
                   `M:B group#(A->B->B)`; `(\x:D. x)`; `(\z:B. z)`]
         TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID];
    REWRITE_TAC[MODULE_MONOMORPHISM_GEN; MODULE_HOMOMORPHISM_ID] THEN
    MESON_TAC[];
    REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`;
                   `(subgroup_generated
                     (FST(free_module (r:A ring)
                          (group_carrier(FST(N:D group#(A->D->D))))))
                     (f':(D->A)->bool),
                     SND(free_module (r:A ring)
                         (group_carrier(FST(N:D group#(A->D->D))))))`;
                   `M:B group#(A->B->B)`;
                   `(subgroup_generated (FST(N:D group#(A->D->D))) n,SND N)`;
                   `M:B group#(A->B->B)`; `(ph:(D->A)->D)`; `(\z:B. z)`]
           TENSOR_MODULE_MAP_GEN) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID];
    MP_TAC(ISPECL [`r:A ring`;
                   `tensor_module (r:A ring)
                    ((subgroup_generated (FST(N:D group#(A->D->D))) n,SND N),
                     M:B group#(A->B->B))`;
                   `(subgroup_generated (FST(N:D group#(A->D->D)))
                     {group_id(FST N)},SND N)`] MODULE_HOMOMORPHISM_ZERO) THEN
    ASM_REWRITE_TAC[FST];
    REWRITE_TAC[group_image; group_kernel; FST] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT2(GEN_REWRITE_RULE I
      [MODULE_EPIMORPHISM_GEN] th)]) o check (fun th ->
        can (find_term ((=)
                        `(subgroup_generated (FST(N:D group#(A->D->D))) n,
                          SND N)`)) (concl th) &&
        can (find_term ((=) `(ph:(D->A)->D)`)) (concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "module_epimorphism" &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "tensor_module")) (concl th))) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM]];
    REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`;
                   `free_module (r:A ring)
                    (group_carrier(FST(N:D group#(A->D->D))))`;
                   `M:B group#(A->B->B)`; `N:D group#(A->D->D)`;
                   `M:B group#(A->B->B)`; `(ph:(D->A)->D)`; `(\z:B. z)`]
           TENSOR_MODULE_MAP_GEN) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; MODULE_FREE_MODULE];
    MP_TAC(ISPECL [`r:A ring`;
                   `tensor_module (r:A ring)
                    (N:D group#(A->D->D),M:B group#(A->B->B))`;
                   `(subgroup_generated (FST(N:D group#(A->D->D)))
                     {group_id(FST N)},SND N)`]
                  MODULE_HOMOMORPHISM_ZERO) THEN
    ASM_REWRITE_TAC[FST];
    REWRITE_TAC[group_image; group_kernel; FST] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT2(GEN_REWRITE_RULE I
      [MODULE_EPIMORPHISM_GEN] th)]) o check (fun th ->
        fst(dest_const(fst(strip_comb(concl th)))) = "module_epimorphism" &&
        can (find_term ((=)
          `tensor_module (r:A ring) (N:D group#(A->D->D),M:B group#(A->B->B))`))
            (concl th))) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM]];
    X_GEN_TAC `x:((D->A)#B->A)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `(subgroup_generated
                   (FST(free_module (r:A ring)
                        (group_carrier(FST(N:D group#(A->D->D))))))
                   (kk:(D->A)->bool),
                   SND(free_module (r:A ring)
                       (group_carrier(FST(N:D group#(A->D->D))))))`;
                 `M:B group#(A->B->B)`;
                 `(subgroup_generated
                   (FST(free_module (r:A ring)
                        (group_carrier(FST(N:D group#(A->D->D))))))
                   (f':(D->A)->bool),
                   SND(free_module (r:A ring)
                       (group_carrier(FST(N:D group#(A->D->D))))))`;
                 `M:B group#(A->B->B)`;
                 `free_module (r:A ring)
                  (group_carrier(FST(N:D group#(A->D->D))))`;
                 `M:B group#(A->B->B)`;
                 `(\x:D->A. x)`; `(\z:B. z)`; `(\x:D->A. x)`; `(\x:B. x)`]
                TENSOR_MODULE_MAP_COMPOSE) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; MODULE_FREE_MODULE] THEN
  REWRITE_TAC[o_DEF; ETA_AX] THEN
  DISCH_THEN(MP_TAC o SPEC `x:((D->A)#B->A)->bool`) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `y:((D->A)#B->A)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `(subgroup_generated
                   (FST(free_module (r:A ring)
                        (group_carrier(FST(N:D group#(A->D->D))))))
                   (f':(D->A)->bool),
                   SND(free_module (r:A ring)
                       (group_carrier(FST(N:D group#(A->D->D))))))`;
                 `M:B group#(A->B->B)`;
                 `free_module (r:A ring)
                  (group_carrier(FST(N:D group#(A->D->D))))`;
                 `M:B group#(A->B->B)`; `N:D group#(A->D->D)`;
                 `M:B group#(A->B->B)`;
                 `(\x:D->A. x)`; `(\x:B. x)`; `(ph:(D->A)->D)`; `(\z:B. z)`]
                TENSOR_MODULE_MAP_COMPOSE) THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `(subgroup_generated
                   (FST(free_module (r:A ring)
                        (group_carrier(FST(N:D group#(A->D->D))))))
                   (f':(D->A)->bool),
                   SND(free_module (r:A ring)
                       (group_carrier(FST(N:D group#(A->D->D))))))`;
                 `M:B group#(A->B->B)`;
                 `(subgroup_generated (FST(N:D group#(A->D->D))) n,SND N)`;
                 `M:B group#(A->B->B)`; `N:D group#(A->D->D)`;
                 `M:B group#(A->B->B)`;
                 `(ph:(D->A)->D)`; `(\z:B. z)`; `(\x:D. x)`; `(\z:B. z)`]
                TENSOR_MODULE_MAP_COMPOSE) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; MODULE_FREE_MODULE] THEN
  REWRITE_TAC[o_DEF; ETA_AX] THEN
  DISCH_THEN(MP_TAC o SPEC `y:((D->A)#B->A)->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(MP_TAC o SPEC `y:((D->A)#B->A)->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC]);;

let FLAT_MODULE_TENSOR_MONOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (N':C group#(A->C->C)) (N:D group#(A->D->D)) u.
        flat_module r M /\ module r M /\ module r N' /\ module r N /\
        module_monomorphism r (N',N) u
        ==> module_monomorphism r
             (tensor_module r (N',M),tensor_module r (N,M))
             (tensor_module_map r (N',M) (N,M) u (\x. x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `u:C->D`)) THEN
  ABBREV_TAC
   `n = IMAGE (u:C->D) (group_carrier(FST(N':C group#(A->C->C))))` THEN
  SUBGOAL_THEN `submodule r (N:D group#(A->D->D)) n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `N':C group#(A->C->C)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(N':C group#(A->C->C))`;
                   `SND(N':C group#(A->C->C))`] SUBMODULE_CARRIER) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (FST(N:D group#(A->D->D))) n) = n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `SND(N:D group#(A->D->D))`] THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN `module r
                (subgroup_generated (FST(N:D group#(A->D->D))) n,SND N)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(N:D group#(A->D->D))`;
                   `SND(N:D group#(A->D->D))`; `n:D->bool`]
                     MODULE_SUBMODULE) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (N',(subgroup_generated (FST(N:D group#(A->D->D))) n,SND N)) (u:C->D)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `N:D group#(A->D->D)`; `n:D->bool`]
                MODULE_MONOMORPHISM_SUBMODULE_INCLUSION) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [MODULE_MONOMORPHISM_GEN]) THEN
  SUBGOAL_THEN
   `module_isomorphism r
     (N',(subgroup_generated (FST(N:D group#(A->D->D))) n,SND N)) (u:C->D)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM; FST] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `N':C group#(A->C->C)`;
      `(subgroup_generated (FST(N:D group#(A->D->D))) n,SND N)`; `u:C->D`]
     MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    ASM_REWRITE_TAC[FST];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `N':C group#(A->C->C)`; `M:B group#(A->B->B)`;
    `(subgroup_generated (FST(N:D group#(A->D->D))) n,
      SND(N:D group#(A->D->D)))`;
    `M:B group#(A->B->B)`; `u:C->D`; `\x:B. x`]
   MODULE_ISOMORPHISM_TENSOR_MODULE_MAP) THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_ID] THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:D group#(A->D->D)`;
                 `n:D->bool`] FLAT_MODULE_TENSOR_MONOMORPHISM_SUBMODULE) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `N':C group#(A->C->C)`; `M:B group#(A->B->B)`;
    `(subgroup_generated (FST(N:D group#(A->D->D))) n,SND N)`;
    `M:B group#(A->B->B)`; `N:D group#(A->D->D)`; `M:B group#(A->B->B)`;
    `u:C->D`; `\x:B. x`; `\x:D. x`; `\z:B. z`]
   TENSOR_MODULE_MAP_COMPOSE) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN
  REWRITE_TAC[o_DEF; ETA_AX] THEN DISCH_TAC THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `N':C group#(A->C->C)`; `M:B group#(A->B->B)`;
                   `N:D group#(A->D->D)`; `M:B group#(A->B->B)`;
                   `u:C->D`; `\x:B. x`] TENSOR_MODULE_MAP_GEN) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z:(C#B->A)->bool`; `z':(C#B->A)->bool`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    let c = snd(strip_forall(concl th)) in
    is_imp c && is_eq(rand c) && is_var(lhand(rand c)) &&
    type_of(lhand(rand c)) = `:(C#B->A)->bool`)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    let c = snd(strip_forall(concl th)) in
    is_imp c && is_eq(rand c) && is_var(lhand(rand c)) &&
    type_of(lhand(rand c)) = `:(D#B->A)->bool`)) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
    check (fun th -> is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism")) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
     can (find_term ((=) `u:C->D`)) (concl th))) THEN
  ASM_SIMP_TAC[]);;

let FLAT_MODULE_TENSOR_MONOMORPHISM_LEFT = prove
 (`!r (M:B group#(A->B->B)) (N':C group#(A->C->C)) (N:D group#(A->D->D)) u.
        flat_module r M /\ module r M /\ module r N' /\ module r N /\
        module_monomorphism r (N',N) u
        ==> module_monomorphism r
             (tensor_module r (M,N'),tensor_module r (M,N))
             (tensor_module_map r (M,N') (M,N) (\x. x) u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N':C group#(A->C->C)`; `N:D group#(A->D->D)`;
                 `M:B group#(A->B->B)`; `u:C->D`]
                MODULE_MONOMORPHISM_TENSOR_MODULE_MAP_SWAP) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [MODULE_MONOMORPHISM_GEN]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC FLAT_MODULE_TENSOR_MONOMORPHISM THEN ASM_REWRITE_TAC[]);;

let FLAT_MODULE_EQ_TENSOR_MONOMORPHISM = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> (flat_module r M <=>
             !(N':A group#(A->A->A)) (N:A group#(A->A->A)) u.
                module r N' /\ module r N /\ module_monomorphism r (N',N) u
                ==> module_monomorphism r
                     (tensor_module r (N',M),tensor_module r (N,M))
                     (tensor_module_map r (N',M) (N,M) u (\x. x)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FLAT_MODULE_TENSOR_MONOMORPHISM THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC FLAT_MODULE_SPECIAL_TYPE THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Flatness of trivial modules and of finite products. A trivial module is   *)
(* flat (FLAT_MODULE_TRIVIAL). A binary product of flat modules is flat      *)
(* (FLAT_MODULE_PROD_MODULE): under the isomorphism (M1 x M2) (x) N =        *)
(* (M1 (x) N) x (M2 (x) N) (TENSOR_LIFT_PROD_MODULE, tensor.ml), tensoring   *)
(* with an injection acts componentwise. As product_module (a INSERT k) M is *)
(* M a x product_module k M (ISOMORPHIC_PRODUCT_MODULE_INSERT, modules.ml),  *)
(* a product of finitely many flat modules is flat                           *)
(* (FLAT_MODULE_PRODUCT_MODULE).                                             *)
(* ------------------------------------------------------------------------- *)

let FLAT_MODULE_TRIVIAL = prove
 (`!r (M:B group#(A->B->B)).
        module r M /\ group_carrier(FST M) = {group_id(FST M)}
        ==> flat_module r M`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FLAT_MODULE_EQ_TENSOR_MONOMORPHISM] THEN
  MAP_EVERY X_GEN_TAC
   [`N':A group#(A->A->A)`; `N:A group#(A->A->A)`; `u:A->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `u:A->A`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `N':A group#(A->A->A)`; `N:A group#(A->A->A)`;
                 `M:B group#(A->B->B)`; `u:A->A`]
    MODULE_MONOMORPHISM_TENSOR_MODULE_MAP_SWAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N':A group#(A->A->A)`]
    TENSOR_MODULE_TRIVIAL_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N':A group#(A->A->A)`;
                 `M:B group#(A->B->B)`; `N:A group#(A->A->A)`; `\z:B. z`;
                 `u:A->A`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; MODULE_MONOMORPHISM_GEN] THEN
  ASM_REWRITE_TAC[IN_SING] THEN MESON_TAC[]);;

let FLAT_MODULE_PROD_MODULE = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)).
        module r M1 /\ module r M2 /\ flat_module r M1 /\ flat_module r M2
        ==> flat_module r (prod_module M1 M2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C))`]
         FLAT_MODULE_EQ_TENSOR_MONOMORPHISM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_PROD_MODULE]; DISCH_THEN SUBST1_TAC] THEN
  MAP_EVERY X_GEN_TAC
    [`N':A group#(A->A->A)`; `N:A group#(A->A->A)`; `u:A->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `u:A->A`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `N':A group#(A->A->A)`; `N:A group#(A->A->A)`;
                 `prod_module (M1:B group#(A->B->B))
                  (M2:C group#(A->C->C))`; `u:A->A`]
    MODULE_MONOMORPHISM_TENSOR_MODULE_MAP_SWAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_PROD_MODULE];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  SUBGOAL_THEN
   `(!w. w IN group_carrier(FST(prod_module (M1:B group#(A->B->B))
                                (M2:C group#(A->C->C))))
         ==> FST w IN group_carrier(FST M1) /\
             SND w IN group_carrier(FST M2)) /\
    (!q. q IN group_carrier(FST(prod_module
                                (tensor_module r
                                 (M1:B group#(A->B->B),N':A group#(A->A->A)))
                 (tensor_module r (M2:C group#(A->C->C),N'))))
         ==> FST q IN group_carrier(FST(tensor_module r
                                        (M1:B group#(A->B->B),
                                         N':A group#(A->A->A)))) /\
             SND q IN group_carrier(FST(tensor_module r
                                        (M2:C group#(A->C->C),
                                         N':A group#(A->A->A))))) /\
    (!p. p IN group_carrier(FST N')
         ==> (u:A->A) p IN group_carrier(FST(N:A group#(A->A->A))))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; PROD_MODULE_ALT; PROD_GROUP; FST; SND;
                  IN_CROSS] THEN SIMP_TAC[];
      REWRITE_TAC[FORALL_PAIR_THM; PROD_MODULE_ALT; PROD_GROUP; FST; SND;
                  IN_CROSS] THEN SIMP_TAC[];
      FIRST_ASSUM(MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        check (fun th -> concl th =
          `module_homomorphism r (N':A group#(A->A->A),N) (u:A->A)`)) THEN
      SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`;
                 `N':A group#(A->A->A)`] TENSOR_LIFT_PROD_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ph1 = tensor_lift r
    (prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C)),
     N':A group#(A->A->A))
           (prod_module (tensor_module r
                         (M1:B group#(A->B->B),N':A group#(A->A->A)))
                 (tensor_module r (M2:C group#(A->C->C),N')))
           (\w z. module_tensor r (M1,N') (FST w) z,
                  module_tensor r (M2,N') (SND w) z)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`;
                 `N:A group#(A->A->A)`] TENSOR_LIFT_PROD_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ph2 = tensor_lift r
    (prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C)),
     N:A group#(A->A->A))
           (prod_module (tensor_module r
                         (M1:B group#(A->B->B),N:A group#(A->A->A)))
                 (tensor_module r (M2:C group#(A->C->C),N)))
           (\w z. module_tensor r (M1,N) (FST w) z,
                  module_tensor r (M2,N) (SND w) z)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C))`;
                 `N':A group#(A->A->A)`;
                 `prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C))`;
                 `N:A group#(A->A->A)`; `\z:B#C. z`;
                 `u:A->A`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_PROD_MODULE; MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M1:B group#(A->B->B)`; `N':A group#(A->A->A)`;
                 `N:A group#(A->A->A)`; `u:A->A`]
    FLAT_MODULE_TENSOR_MONOMORPHISM_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M2:C group#(A->C->C)`; `N':A group#(A->A->A)`;
                 `N:A group#(A->A->A)`; `u:A->A`]
    FLAT_MODULE_TENSOR_MONOMORPHISM_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M1:B group#(A->B->B)`; `N':A group#(A->A->A)`;
                 `M1:B group#(A->B->B)`; `N:A group#(A->A->A)`;
                 `\x:B. x`; `u:A->A`]
    TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M2:C group#(A->C->C)`; `N':A group#(A->A->A)`;
                 `M2:C group#(A->C->C)`; `N:A group#(A->A->A)`;
                 `\x:C. x`; `u:A->A`]
    TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  ABBREV_TAC
   `U = tensor_module_map r
    (prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C)),
     N':A group#(A->A->A)) (prod_module M1 M2,N:A group#(A->A->A))
          (\z:B#C. z) (u:A->A)` THEN
  ABBREV_TAC
   `v1 = tensor_module_map r (M1:B group#(A->B->B),N':A group#(A->A->A))
           (M1,N:A group#(A->A->A)) (\x:B. x) (u:A->A)` THEN
  ABBREV_TAC
   `v2 = tensor_module_map r (M2:C group#(A->C->C),N':A group#(A->A->A))
           (M2,N:A group#(A->A->A)) (\x:C. x) (u:A->A)` THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(tensor_module r
                               (prod_module (M1:B group#(A->B->B))
                                (M2:C group#(A->C->C)),N':A group#(A->A->A))))
        ==> FST((ph2:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool)))
                ((U:(((B#C)#A->A)->bool)->(((B#C)#A->A)->bool)) x)) =
          (v1:((B#A->A)->bool)->((B#A->A)->bool))
          (FST((ph1:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool)))
               x))`
  (LABEL_TAC "fst") THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN THEN
    EXISTS_TAC `tensor_module r (M1:B group#(A->B->B),N:A group#(A->A->A))` THEN
    REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `tensor_module r
                     (prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C)),
                      N':A group#(A->A->A))`;
        `prod_module (tensor_module r
                      (M1:B group#(A->B->B),N:A group#(A->A->A)))
                 (tensor_module r (M2:C group#(A->C->C),N))`;
                 `tensor_module r (M1:B group#(A->B->B),N:A group#(A->A->A))`;
        `\x:((B#C)#A->A)->bool.
           (ph2:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool)))
           ((U:(((B#C)#A->A)->bool)->(((B#C)#A->A)->bool)) x)`;
        `FST:(((B#A->A)->bool)#((C#A->A)->bool))->((B#A->A)->bool)`]
        MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_PROD_MODULE_PROJECTIONS] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN EXISTS_TAC
        `tensor_module r
         (prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C)),
          N:A group#(A->A->A))` THEN
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      MP_TAC(ISPECL
       [`r:A ring`; `tensor_module r
                     (prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C)),
                      N':A group#(A->A->A))`;
        `tensor_module r (M1:B group#(A->B->B),N':A group#(A->A->A))`;
        `tensor_module r (M1:B group#(A->B->B),N:A group#(A->A->A))`;
        `\x:((B#C)#A->A)->bool.
           FST((ph1:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool)))
               x)`;
        `v1:((B#A->A)->bool)->((B#A->A)->bool)`]
        MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `tensor_module r
                     (prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C)),
                      N':A group#(A->A->A))`;
        `prod_module (tensor_module r
                      (M1:B group#(A->B->B),N':A group#(A->A->A)))
                 (tensor_module r (M2:C group#(A->C->C),N'))`;
                 `tensor_module r (M1:B group#(A->B->B),N':A group#(A->A->A))`;
        `ph1:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool))`;
        `FST:(((B#A->A)->bool)#((C#A->A)->bool))->((B#A->A)->bool)`]
        MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_PROD_MODULE_PROJECTIONS;
                   MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
      REWRITE_TAC[ETA_AX];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(tensor_module r
                               (prod_module (M1:B group#(A->B->B))
                                (M2:C group#(A->C->C)),N':A group#(A->A->A))))
        ==> SND((ph2:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool)))
                ((U:(((B#C)#A->A)->bool)->(((B#C)#A->A)->bool)) x)) =
          (v2:((C#A->A)->bool)->((C#A->A)->bool))
          (SND((ph1:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool)))
               x))`
  (LABEL_TAC "snd") THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN THEN
    EXISTS_TAC `tensor_module r (M2:C group#(A->C->C),N:A group#(A->A->A))` THEN
    REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `tensor_module r
                     (prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C)),
                      N':A group#(A->A->A))`;
        `prod_module (tensor_module r
                      (M1:B group#(A->B->B),N:A group#(A->A->A)))
                 (tensor_module r (M2:C group#(A->C->C),N))`;
                 `tensor_module r (M2:C group#(A->C->C),N:A group#(A->A->A))`;
        `\x:((B#C)#A->A)->bool.
           (ph2:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool)))
           ((U:(((B#C)#A->A)->bool)->(((B#C)#A->A)->bool)) x)`;
        `SND:(((B#A->A)->bool)#((C#A->A)->bool))->((C#A->A)->bool)`]
        MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_PROD_MODULE_PROJECTIONS] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN EXISTS_TAC
        `tensor_module r
         (prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C)),
          N:A group#(A->A->A))` THEN
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      MP_TAC(ISPECL
       [`r:A ring`; `tensor_module r
                     (prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C)),
                      N':A group#(A->A->A))`;
        `tensor_module r (M2:C group#(A->C->C),N':A group#(A->A->A))`;
        `tensor_module r (M2:C group#(A->C->C),N:A group#(A->A->A))`;
        `\x:((B#C)#A->A)->bool.
           SND((ph1:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool)))
               x)`;
        `v2:((C#A->A)->bool)->((C#A->A)->bool)`]
        MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `tensor_module r
                     (prod_module (M1:B group#(A->B->B)) (M2:C group#(A->C->C)),
                      N':A group#(A->A->A))`;
        `prod_module (tensor_module r
                      (M1:B group#(A->B->B),N':A group#(A->A->A)))
                 (tensor_module r (M2:C group#(A->C->C),N'))`;
                 `tensor_module r (M2:C group#(A->C->C),N':A group#(A->A->A))`;
        `ph1:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool))`;
        `SND:(((B#A->A)->bool)#((C#A->A)->bool))->((C#A->A)->bool)`]
        MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_PROD_MODULE_PROJECTIONS;
                   MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
      REWRITE_TAC[ETA_AX];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:((B#C)#A->A)->bool`; `y:((B#C)#A->A)->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(ph1:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool))) x IN
    group_carrier(FST(prod_module
                      (tensor_module r
                       (M1:B group#(A->B->B),N':A group#(A->A->A)))
                 (tensor_module r (M2:C group#(A->C->C),N')))) /\
    ph1 y IN group_carrier(FST(prod_module
                               (tensor_module r
                                (M1:B group#(A->B->B),N':A group#(A->A->A)))
                 (tensor_module r (M2:C group#(A->C->C),N'))))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o
      check (fun th -> rand(concl th) =
        `ph1:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool))`)) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN] o
    check (fun th -> rand(concl th) =
      `ph1:(((B#C)#A->A)->bool)->(((B#A->A)->bool)#((C#A->A)->bool))`)) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[GSYM PAIR] THEN REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_GEN] o
      check (fun th -> rand(concl th) =
             `v1:((B#A->A)->bool)->((B#A->A)->bool)`)) THEN
    ASM_SIMP_TAC[] THEN
    REMOVE_THEN "fst" (fun th -> MP_TAC(SPEC `x:((B#C)#A->A)->bool` th) THEN
                              MP_TAC(SPEC `y:((B#C)#A->A)->bool` th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_GEN] o
      check (fun th -> rand(concl th) =
             `v2:((C#A->A)->bool)->((C#A->A)->bool)`)) THEN
    ASM_SIMP_TAC[] THEN
    REMOVE_THEN "snd" (fun th -> MP_TAC(SPEC `x:((B#C)#A->A)->bool` th) THEN
                              MP_TAC(SPEC `y:((B#C)#A->A)->bool` th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let FLAT_MODULE_PRODUCT_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)).
        FINITE k /\ (!i. i IN k ==> module r (M i) /\ flat_module r (M i))
        ==> flat_module r (product_module k M)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC FLAT_MODULE_TRIVIAL THEN
    SIMP_TAC[MODULE_PRODUCT_MODULE; NOT_IN_EMPTY] THEN
    REWRITE_TAC[product_module; PRODUCT_GROUP;
                CARTESIAN_PRODUCT_EMPTY; FST] THEN
    REWRITE_TAC[SET_RULE `{a:A} = {b} <=> a = b`; FUN_EQ_THM; RESTRICTION;
                NOT_IN_EMPTY];
    MAP_EVERY X_GEN_TAC [`a:K`; `k:K->bool`] THEN STRIP_TAC THEN
    X_GEN_TAC `M:K->B group#(A->B->B)` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`r:A ring`; `prod_module ((M:K->B group#(A->B->B)) a)
                   (product_module k M)`;
      `product_module (a INSERT k) (M:K->B group#(A->B->B))`]
     FLAT_MODULE_ISOMORPHIC) THEN
    ASM_SIMP_TAC[MODULE_PROD_MODULE; MODULE_PRODUCT_MODULE;
                 FLAT_MODULE_PROD_MODULE; FORALL_IN_INSERT] THEN
    MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    ASM_SIMP_TAC[MODULE_PROD_MODULE; MODULE_PRODUCT_MODULE; FORALL_IN_INSERT;
                 ISOMORPHIC_PRODUCT_MODULE_INSERT]]);;

(* ========================================================================= *)
(* Localization of finite free modules.                                      *)
(*                                                                           *)
(* If b is a finite basis of M, the fractions x/1 for x in b form a basis of *)
(* S^-1 M over S^-1 r (MODULE_BASIS_MODULE_LOCALIZATION), so localization    *)
(* preserves finite free modules (FINITE_FREE_MODULE_LOCALIZATION). The      *)
(* proof transports the basis 1 (x) b of the base change along S^-1 M = S^-1 *)
(* r (x)_r M (MODULE_ISOMORPHISM_LOCALIZATION_BASE_CHANGE).                  *)
(* ========================================================================= *)


let MODULE_BASIS_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)) b.
        ring_multsys r s /\ module r M /\ module_basis r M b /\ FINITE b
        ==> module_basis (ring_localization r s) (module_localization r s M)
             (IMAGE (module_fractionate r s M) b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `M:B group#(A->B->B)`]
    MODULE_ISOMORPHISM_LOCALIZATION_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:(((A#A->bool)#B->A)->bool)->(B#A->bool)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_localization r (s:A->bool)`;
                 `ring_fractionate r (s:A->bool)`; `M:B group#(A->B->B)`;
                 `b:B->bool`] MODULE_BASIS_BASE_CHANGE_MODULE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `IMAGE (module_fractionate r s (M:B group#(A->B->B))) b =
    IMAGE (k:(((A#A->bool)#B->A)->bool)->(B#A->bool))
     (IMAGE (module_tensor r (algebra_module (r,ring_localization r s)
                                (ring_fractionate r s),M)
                             (ring_1 (ring_localization r s))) b)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN MATCH_MP_TAC IMAGE_EQ THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier(FST(M:B group#(A->B->B)))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[module_basis; MODULE_INDEPENDENT_IMP_SUBSET; SUBSET; PAIR];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_1] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`ring_localization r (s:A->bool)`;
                   `module_localization r s (M:B group#(A->B->B))`]
      MODULE_1_SMUL_GEN) THEN
    ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION; MODULE_FRACTIONATE_IN_CARRIER];
    MATCH_MP_TAC MODULE_BASIS_ISOMORPHIC_IMAGE_GEN THEN
    EXISTS_TAC `base_change_module (r,ring_localization r s)
                  (ring_fractionate r s) (M:B group#(A->B->B))` THEN
    ASM_SIMP_TAC[MODULE_MODULE_LOCALIZATION; MODULE_BASE_CHANGE_MODULE;
                 RING_HOMOMORPHISM_FRACTIONATE]]);;

let FINITE_FREE_MODULE_LOCALIZATION = prove
 (`!r s (M:B group#(A->B->B)).
        ring_multsys r s /\ module r M /\ finite_free_module r M
        ==> finite_free_module (ring_localization r s)
                               (module_localization r s M)`,
  REWRITE_TAC[finite_free_module] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE (module_fractionate r s (M:B group#(A->B->B))) b` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; MODULE_BASIS_MODULE_LOCALIZATION]);;
