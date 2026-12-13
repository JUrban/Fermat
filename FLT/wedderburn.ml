(* ========================================================================= *)
(* type_invention_error := true is set inside the same wrapper as            *)
(* zsigmondy.ml's, with prioritize_real() and prioritize_num().              *)
(* ========================================================================= *)
(* Pruned for this repository: 77 of the 84 theorems of this file are kept.  *)

(* ========================================================================= *)
(* Wedderburn's little theorem (1000+ entry Q943246): every finite division *)
(* ring is commutative.                                                      *)
(*                                                                           *)
(* HOL's ring type is commutative by construction, so division rings are     *)
(* given here by an explicit predicate divring D pl tm z u (carrier, plus,   *)
(* times, zero, one).  Proof (Witt's argument with Zsigmondy primes): a      *)
(* finite left module over a sub-division-ring K has |K|^m elements, so      *)
(* |D| = q^n with q = |center| and every centralizer has q^d elements with   *)
(* d | n; the class equation of the multiplicative group then contradicts    *)
(* the existence of a primitive prime divisor of q^n - 1 (ZSIGMONDY), the    *)
(* exceptional cases n = 2 and (q,n) = (2,6) being treated directly. Loads   *)
(* after FLT/zsigmondy.ml.                                                   *)
(* ========================================================================= *)

needs "FLT/zsigmondy.ml";;

let wedderburn_saved_interface = !the_interface;;
let wedderburn_saved_tie = !type_invention_error;;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

let divring = new_definition
 `divring (D:A->bool) (pl:A->A->A) (tm:A->A->A) (z:A) (u:A) <=>
    z IN D /\ u IN D /\ ~(u = z) /\
    (!x y. x IN D /\ y IN D ==> pl x y IN D) /\
    (!x y. x IN D /\ y IN D ==> tm x y IN D) /\
    (!x y. x IN D /\ y IN D ==> pl x y = pl y x) /\
    (!x y w. x IN D /\ y IN D /\ w IN D ==> pl x (pl y w) = pl (pl x y) w) /\
    (!x. x IN D ==> pl z x = x) /\
    (!x. x IN D ==> ?y. y IN D /\ pl x y = z) /\
    (!x y w. x IN D /\ y IN D /\ w IN D ==> tm x (tm y w) = tm (tm x y) w) /\
    (!x. x IN D ==> tm u x = x) /\
    (!x. x IN D ==> tm x u = x) /\
    (!x y w. x IN D /\ y IN D /\ w IN D
             ==> tm x (pl y w) = pl (tm x y) (tm x w)) /\
    (!x y w. x IN D /\ y IN D /\ w IN D
             ==> tm (pl y w) x = pl (tm y x) (tm w x)) /\
    (!x. x IN D /\ ~(x = z) ==> ?y. y IN D /\ tm x y = u /\ tm y x = u)`;;

let dneg = new_definition
 `dneg (D:A->bool) (pl:A->A->A) (z:A) x = @y. y IN D /\ pl x y = z`;;

let divring_inv = new_definition
 `divring_inv (D:A->bool) (tm:A->A->A) (u:A) x = @y. y IN D /\ tm x y = u /\ tm y x = u`;;

let DR_NEG = prove
 (`!(D:A->bool) pl tm z u x.
     divring D pl tm z u /\ x IN D
     ==> dneg D pl z x IN D /\ pl x (dneg D pl z x) = z`,
  REWRITE_TAC[divring; dneg] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?y:A. y IN D /\ (pl:A->A->A) x y = z` MP_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_THEN(ACCEPT_TAC o SELECT_RULE)]);;

let DR_INV = prove
 (`!(D:A->bool) pl tm z u x.
     divring D pl tm z u /\ x IN D /\ ~(x = z)
     ==> divring_inv D tm u x IN D /\ tm x (divring_inv D tm u x) = u /\
         tm (divring_inv D tm u x) x = u`,
  REWRITE_TAC[divring; divring_inv] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?y:A. y IN D /\ (tm:A->A->A) x y = u /\ tm y x = u` MP_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_THEN(ACCEPT_TAC o SELECT_RULE)]);;

let DR_ADD_RID = prove
 (`!(D:A->bool) pl tm z u x. divring D pl tm z u /\ x IN D ==> pl x z = x`,
  REWRITE_TAC[divring] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let DR_ZERO = prove
 (`!(D:A->bool) pl tm z u. divring D pl tm z u ==> z IN D /\ u IN D /\ ~(u = z)`,
  REWRITE_TAC[divring] THEN REPEAT STRIP_TAC THEN ASM_SMT_TAC[]);;

let DR_ADD = prove
 (`!(D:A->bool) pl tm z u x y.
     divring D pl tm z u /\ x IN D /\ y IN D ==> pl x y IN D`,
  REWRITE_TAC[divring] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let DR_MUL = prove
 (`!(D:A->bool) pl tm z u x y.
     divring D pl tm z u /\ x IN D /\ y IN D ==> tm x y IN D`,
  REWRITE_TAC[divring] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let DR_ADD_SYM = prove
 (`!(D:A->bool) pl tm z u x y.
     divring D pl tm z u /\ x IN D /\ y IN D ==> pl x y = pl y x`,
  REWRITE_TAC[divring] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let DR_ADD_ASSOC = prove
 (`!(D:A->bool) pl tm z u x y w.
     divring D pl tm z u /\ x IN D /\ y IN D /\ w IN D
     ==> pl x (pl y w) = pl (pl x y) w`,
  REWRITE_TAC[divring] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let DR_ADD_LID = prove
 (`!(D:A->bool) pl tm z u x. divring D pl tm z u /\ x IN D ==> pl z x = x`,
  REWRITE_TAC[divring] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let DR_MUL_ASSOC = prove
 (`!(D:A->bool) pl tm z u x y w.
     divring D pl tm z u /\ x IN D /\ y IN D /\ w IN D
     ==> tm x (tm y w) = tm (tm x y) w`,
  REWRITE_TAC[divring] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let DR_MUL_LID = prove
 (`!(D:A->bool) pl tm z u x. divring D pl tm z u /\ x IN D ==> tm u x = x`,
  REWRITE_TAC[divring] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let DR_MUL_RID = prove
 (`!(D:A->bool) pl tm z u x. divring D pl tm z u /\ x IN D ==> tm x u = x`,
  REWRITE_TAC[divring] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let DR_LDISTRIB = prove
 (`!(D:A->bool) pl tm z u x y w.
     divring D pl tm z u /\ x IN D /\ y IN D /\ w IN D
     ==> tm x (pl y w) = pl (tm x y) (tm x w)`,
  REWRITE_TAC[divring] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let DR_RDISTRIB = prove
 (`!(D:A->bool) pl tm z u x y w.
     divring D pl tm z u /\ x IN D /\ y IN D /\ w IN D
     ==> tm (pl y w) x = pl (tm y x) (tm w x)`,
  REWRITE_TAC[divring] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;


let DR_NEG_LEFT = prove
 (`!(D:A->bool) pl tm z u x.
     divring D pl tm z u /\ x IN D ==> pl (dneg D pl z x) x = z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`; `x:A`]
    DR_NEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                `x:A`; `dneg D (pl:A->A->A) (z:A) x`] DR_ADD_SYM) THEN
  ASM_MESON_TAC[]);;

let DR_INST th =
  let th1 = SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`] th in
  REWRITE_RULE[ASSUME `divring (D:A->bool) pl tm z u`] (REWRITE_RULE[IMP_CONJ] th1);;

let DR_ADD_LCANCEL = prove
 (`!(D:A->bool) pl tm z u x y w.
     divring D pl tm z u /\ x IN D /\ y IN D /\ w IN D /\ pl x y = pl x w
     ==> y = w`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `(pl:A->A->A) (dneg D pl z x)` o
    check (fun th -> concl th = `(pl:A->A->A) x y = pl x w`)) THEN
  ASM_SIMP_TAC[DR_INST DR_ADD_ASSOC; DR_INST DR_ADD_LID; DR_INST DR_NEG;
               DR_INST DR_NEG_LEFT]);;

let DR_MUL_LZERO = prove
 (`!(D:A->bool) pl tm z u x. divring D pl tm z u /\ x IN D ==> tm z x = z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DR_ADD_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                        `(tm:A->A->A) z x`] THEN
  ASM_SIMP_TAC[DR_INST DR_MUL; DR_INST DR_ZERO; DR_INST DR_ADD_RID] THEN
  SUBGOAL_THEN `(pl:A->A->A) z z = z` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DR_INST DR_ADD_LID; DR_INST DR_ZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                `x:A`; `z:A`; `z:A`] DR_RDISTRIB) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[DR_INST DR_ZERO]; ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let DR_MUL_RZERO = prove
 (`!(D:A->bool) pl tm z u x. divring D pl tm z u /\ x IN D ==> tm x z = z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DR_ADD_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                        `(tm:A->A->A) x z`] THEN
  ASM_SIMP_TAC[DR_INST DR_MUL; DR_INST DR_ZERO; DR_INST DR_ADD_RID] THEN
  SUBGOAL_THEN `(pl:A->A->A) z z = z` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DR_INST DR_ADD_LID; DR_INST DR_ZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                `x:A`; `z:A`; `z:A`] DR_LDISTRIB) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[DR_INST DR_ZERO]; ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let DR_NEG_UNIQUE = prove
 (`!(D:A->bool) pl tm z u x y.
     divring D pl tm z u /\ x IN D /\ y IN D /\ pl x y = z
     ==> y = dneg D pl z x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DR_ADD_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                        `x:A`] THEN
  ASM_SIMP_TAC[DR_INST DR_NEG]);;

let DR_MUL_NEG_LEFT = prove
 (`!(D:A->bool) pl tm z u x y.
     divring D pl tm z u /\ x IN D /\ y IN D
     ==> tm (dneg D pl z x) y = dneg D pl z (tm x y)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DR_NEG_UNIQUE THEN
  EXISTS_TAC `tm:A->A->A` THEN EXISTS_TAC `u:A` THEN
  ASM_SIMP_TAC[DR_INST DR_MUL; DR_INST DR_NEG] THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                `y:A`; `x:A`; `dneg D (pl:A->A->A) z x`] DR_RDISTRIB) THEN
  ASM_SIMP_TAC[DR_INST DR_NEG; DR_INST DR_MUL_LZERO] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let DR_NO_ZERO_DIVISORS = prove
 (`!(D:A->bool) pl tm z u x y.
     divring D pl tm z u /\ x IN D /\ y IN D /\ tm x y = z /\ ~(x = z)
     ==> y = z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`; `x:A`]
    DR_INV) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `(tm:A->A->A) (tm (divring_inv D tm u x) x) y` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[DR_INST DR_MUL_LID]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM(DR_INST DR_MUL_ASSOC); DR_INST DR_MUL_RZERO]);;

let DR_MUL_LCANCEL = prove
 (`!(D:A->bool) pl tm z u x y w.
     divring D pl tm z u /\ x IN D /\ y IN D /\ w IN D /\ ~(x = z) /\
     tm x y = tm x w
     ==> y = w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`; `x:A`]
    DR_INV) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `(tm:A->A->A) (divring_inv D tm u x)` o
    check (fun th -> concl th = `(tm:A->A->A) x y = tm x w`)) THEN
  ASM_SIMP_TAC[DR_INST DR_MUL_ASSOC; DR_INST DR_MUL_LID]);;

let DR_INV_NZ = prove
 (`!(D:A->bool) pl tm z u x.
     divring D pl tm z u /\ x IN D /\ ~(x = z)
     ==> ~(divring_inv D tm u x = z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`; `x:A`]
    DR_INV) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `(tm:A->A->A) x z = u`)) THEN
  ASM_SIMP_TAC[DR_INST DR_MUL_RZERO] THEN ASM_MESON_TAC[DR_ZERO]);;

let DR_ADD_RCANCEL = prove
 (`!(D:A->bool) pl tm z u x y w.
     divring D pl tm z u /\ x IN D /\ y IN D /\ w IN D /\ pl y x = pl w x
     ==> y = w`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DR_ADD_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                        `x:A`] THEN
  ASM_MESON_TAC[DR_ADD_SYM]);;

let DR_ADD_AC4 = prove
 (`!(D:A->bool) pl tm z u a b c d.
     divring D pl tm z u /\ a IN D /\ b IN D /\ c IN D /\ d IN D
     ==> pl (pl a b) (pl c d) = pl (pl a c) (pl b d)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM(DR_INST DR_ADD_ASSOC); DR_INST DR_ADD] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[DR_INST DR_ADD_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_MESON_TAC[DR_ADD_SYM]);;

let DR_SUB_REARRANGE = prove
 (`!(D:A->bool) pl tm z u a b c d.
     divring D pl tm z u /\ a IN D /\ b IN D /\ c IN D /\ d IN D /\
     pl a b = pl c d
     ==> pl a (dneg D pl z c) = pl d (dneg D pl z b)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `X = (pl:A->A->A) d (dneg D pl z b)` THEN
  SUBGOAL_THEN `(X:A) IN D` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN ASM_SIMP_TAC[DR_INST DR_ADD; DR_INST DR_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) = (pl:A->A->A) c X` SUBST1_TAC THENL
   [EXPAND_TAC "X" THEN
    ASM_SIMP_TAC[DR_INST DR_ADD_ASSOC; DR_INST DR_NEG] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `(pl:A->A->A) a b = pl c d`)) THEN
    ASM_SIMP_TAC[GSYM(DR_INST DR_ADD_ASSOC); DR_INST DR_NEG;
                 DR_INST DR_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                `c:A`; `X:A`] DR_ADD_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM(DR_INST DR_ADD_ASSOC); DR_INST DR_NEG;
               DR_INST DR_ADD_RID]);;

let subdivring = new_definition
 `subdivring (D:A->bool) (pl:A->A->A) (tm:A->A->A) (z:A) (u:A) K <=>
    K SUBSET D /\ z IN K /\ u IN K /\
    (!x y. x IN K /\ y IN K ==> pl x y IN K) /\
    (!x y. x IN K /\ y IN K ==> tm x y IN K) /\
    (!x. x IN K ==> dneg D pl z x IN K) /\
    (!x. x IN K /\ ~(x = z) ==> divring_inv D tm u x IN K)`;;

let leftmod = new_definition
 `leftmod (D:A->bool) (pl:A->A->A) (tm:A->A->A) (z:A) K V <=>
    V SUBSET D /\ z IN V /\
    (!x y. x IN V /\ y IN V ==> pl x y IN V) /\
    (!k x. k IN K /\ x IN V ==> tm k x IN V)`;;

let lcomb = new_recursive_definition list_RECURSION
 `(lcomb (pl:A->A->A) (tm:A->A->A) (z:A) K [] = {z}) /\
  (lcomb pl tm z K (CONS g l) =
     {pl (tm k g) w | k,w | k IN K /\ w IN lcomb pl tm z K l})`;;

let LEFTMOD_NEG = prove
 (`!(D:A->bool) pl tm z u K V x.
     divring D pl tm z u /\ subdivring D pl tm z u K /\
     leftmod D pl tm z K V /\ x IN V
     ==> dneg D pl z x IN V`,
  REWRITE_TAC[subdivring; leftmod; SUBSET] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dneg D (pl:A->A->A) z x = tm (dneg D pl z u) x` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                  `u:A`; `x:A`] DR_MUL_NEG_LEFT) THEN
    ASM_SIMP_TAC[DR_INST DR_ZERO; DR_INST DR_MUL_LID];
    ASM_SIMP_TAC[]]);;

let LCOMB_LEFTMOD = prove
 (`!(D:A->bool) pl tm z u K l.
     divring D pl tm z u /\ subdivring D pl tm z u K /\ set_of_list l SUBSET D
     ==> leftmod D pl tm z K (lcomb pl tm z K l)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[lcomb; set_of_list] THENL
   [REWRITE_TAC[leftmod; IN_SING; SING_SUBSET] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[DR_INST DR_ZERO; DR_INST DR_ADD_LID] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DR_MUL_RZERO THEN
    MAP_EVERY EXISTS_TAC [`D:A->bool`; `pl:A->A->A`; `u:A`] THEN
    ASM_SMT_TAC[subdivring; SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `S = lcomb (pl:A->A->A) (tm:A->A->A) (z:A) K t` THEN
  DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[subdivring; leftmod; SUBSET]) THEN
  REWRITE_TAC[leftmod; SUBSET; FORALL_IN_GSPEC] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`k:A`; `w:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[DR_INST DR_ADD; DR_INST DR_MUL];
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`z:A`; `z:A`] THEN
    ASM_SIMP_TAC[DR_INST DR_MUL_LZERO; DR_INST DR_ADD_LID; DR_INST DR_ZERO];
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `k:A` (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC))
      (X_CHOOSE_THEN `k':A` (X_CHOOSE_THEN `w':A` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`(pl:A->A->A) k k'`; `(pl:A->A->A) w w'`] THEN
    ASM_SIMP_TAC[DR_INST DR_RDISTRIB] THEN
    MATCH_MP_TAC DR_ADD_AC4 THEN
    MAP_EVERY EXISTS_TAC [`D:A->bool`; `tm:A->A->A`; `z:A`; `u:A`] THEN
    ASM_SIMP_TAC[DR_INST DR_MUL];
    MAP_EVERY X_GEN_TAC [`c:A`; `x:A`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `k:A` (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`(tm:A->A->A) c k`; `(tm:A->A->A) c w`] THEN
    ASM_SIMP_TAC[DR_INST DR_LDISTRIB; DR_INST DR_MUL; DR_INST DR_MUL_ASSOC]]);;

let LCOMB_MEMBERS = prove
 (`!(D:A->bool) pl tm z u K l.
     divring D pl tm z u /\ subdivring D pl tm z u K /\ set_of_list l SUBSET D
     ==> set_of_list l SUBSET lcomb pl tm z K l`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[lcomb; set_of_list; EMPTY_SUBSET] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                `K:A->bool`; `t:A list`] LCOMB_LEFTMOD) THEN
  ASM_REWRITE_TAC[leftmod] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[subdivring]) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`u:A`; `z:A`] THEN
    ASM_SIMP_TAC[DR_INST DR_MUL_LID; DR_INST DR_ADD_RID];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`z:A`; `x:A`] THEN
    SUBGOAL_THEN `(x:A) IN D` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[DR_INST DR_MUL_LZERO; DR_INST DR_ADD_LID] THEN ASM SET_TAC[]]);;

let LCOMB_SUBSET_MODULE = prove
 (`!(D:A->bool) pl tm z u K V l.
     divring D pl tm z u /\ subdivring D pl tm z u K /\
     leftmod D pl tm z K V /\ set_of_list l SUBSET V
     ==> lcomb pl tm z K l SUBSET V`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[lcomb; set_of_list] THENL
   [REWRITE_TAC[SING_SUBSET; leftmod] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[leftmod] o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "leftmod"
    with Failure _ -> false)) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
    can (term_match [] `!x y. x IN V /\ y IN V ==> (pl:A->A->A) x y IN V`)
        (concl th))) THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ASM SET_TAC[]]);;

let LCOMB_CONS_IN = prove
 (`!(D:A->bool) pl tm z u K g l.
     divring D pl tm z u /\ subdivring D pl tm z u K /\
     set_of_list l SUBSET D /\ g IN lcomb pl tm z K l
     ==> lcomb pl tm z K (CONS g l) = lcomb pl tm z K l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                `K:A->bool`; `l:A list`] LCOMB_LEFTMOD) THEN
  ASM_REWRITE_TAC[leftmod] THEN STRIP_TAC THEN
  REWRITE_TAC[lcomb; EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `k:A` (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`z:A`; `x:A`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[subdivring]) THEN
    SUBGOAL_THEN `(x:A) IN D /\ (g:A) IN D` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[DR_INST DR_MUL_LZERO; DR_INST DR_ADD_LID]]);;

let LCOMB_CONS_INJ = prove
 (`!(D:A->bool) pl tm z u K g l k k' w w'.
     divring D pl tm z u /\ subdivring D pl tm z u K /\
     set_of_list l SUBSET D /\ g IN D /\ ~(g IN lcomb pl tm z K l) /\
     k IN K /\ k' IN K /\ w IN lcomb pl tm z K l /\ w' IN lcomb pl tm z K l /\
     pl (tm k g) w = pl (tm k' g) w'
     ==> k = k' /\ w = w'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                `K:A->bool`; `l:A list`] LCOMB_LEFTMOD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `S = lcomb (pl:A->A->A) tm z K l` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[leftmod; SUBSET] o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "leftmod"
    with Failure _ -> false)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[subdivring; SUBSET] o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "subdivring"
    with Failure _ -> false)) THEN
  SUBGOAL_THEN `(k:A) IN D /\ (k':A) IN D /\ (w:A) IN D /\ (w':A) IN D`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ALL_TAC;
    DISCH_THEN SUBST_ALL_TAC THEN MATCH_MP_TAC DR_ADD_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`;
                          `u:A`; `(tm:A->A->A) k' g`] THEN
    ASM_SIMP_TAC[DR_INST DR_MUL]] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(pl:A->A->A) k (dneg D pl z k') IN K /\
                (pl:A->A->A) k (dneg D pl z k') IN D` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((pl:A->A->A) k (dneg D pl z k') = z)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(k:A = k')` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC DR_ADD_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`;
                          `u:A`; `dneg D (pl:A->A->A) z k'`] THEN
    ASM_SIMP_TAC[DR_INST DR_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `(tm:A->A->A) (pl k (dneg D pl z k')) g IN S` ASSUME_TAC THENL
   [SUBGOAL_THEN `(tm:A->A->A) (pl k (dneg D pl z k')) g = pl w' (dneg D pl z w)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[DR_INST DR_RDISTRIB; DR_INST DR_NEG;
                   DR_INST DR_MUL_NEG_LEFT] THEN
      MATCH_MP_TAC DR_SUB_REARRANGE THEN
      MAP_EVERY EXISTS_TAC [`tm:A->A->A`; `u:A`] THEN
      ASM_SIMP_TAC[DR_INST DR_MUL];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (term_match [] `!x y. x IN S /\ y IN S ==> (pl:A->A->A) x y IN S`)
            (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LEFTMOD_NEG THEN
      MAP_EVERY EXISTS_TAC [`tm:A->A->A`; `u:A`; `K:A->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC `~((g:A) IN S)` THEN REWRITE_TAC[] THEN
  ABBREV_TAC `d = (pl:A->A->A) k (dneg D pl z k')` THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                `d:A`] DR_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:A) = tm (divring_inv D tm u d) (tm d g)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[DR_INST DR_MUL_ASSOC; DR_INST DR_MUL_LID]; ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
    can (term_match [] `!k x. k IN K /\ x IN S ==> (tm:A->A->A) k x IN S`)
        (concl th))) THEN
  ASM_SIMP_TAC[]);;

let LCOMB_CONS_CARD = prove
 (`!(D:A->bool) pl tm z u K g l.
     divring D pl tm z u /\ subdivring D pl tm z u K /\ FINITE K /\
     set_of_list l SUBSET D /\ g IN D /\ ~(g IN lcomb pl tm z K l) /\
     FINITE(lcomb pl tm z K l)
     ==> FINITE(lcomb pl tm z K (CONS g l)) /\
         CARD(lcomb pl tm z K (CONS g l)) =
         CARD K * CARD(lcomb pl tm z K l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `lcomb pl tm z K (CONS g l) =
    IMAGE (\p. (pl:A->A->A) (tm (FST p) g) (SND p))
          (K CROSS lcomb pl tm z K l)`
  SUBST1_TAC THENL
   [REWRITE_TAC[lcomb; EXTENSION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM;
                IN_CROSS] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhs o rand) CARD_IMAGE_INJ (lhand w))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`k:A`; `w:A`; `k':A`; `w':A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC LCOMB_CONS_INJ THEN
    MAP_EVERY EXISTS_TAC [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`;
                          `u:A`; `K:A->bool`; `g:A`; `l:A list`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[CARD_CROSS]]);;

let LCOMB_POWER = prove
 (`!(D:A->bool) pl tm z u K.
     divring D pl tm z u /\ subdivring D pl tm z u K /\ FINITE K
     ==> !l. set_of_list l SUBSET D
             ==> FINITE(lcomb pl tm z K l) /\
                 ?m. CARD(lcomb pl tm z K l) = CARD K EXP m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[lcomb; FINITE_SING; CARD_SING] THEN
    DISCH_TAC THEN EXISTS_TAC `0` THEN REWRITE_TAC[EXP];
    ALL_TAC] THEN
  REWRITE_TAC[set_of_list; INSERT_SUBSET] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `m:num`)) THEN
  ASM_CASES_TAC `(h:A) IN lcomb pl tm z K t` THENL
   [MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                  `K:A->bool`; `h:A`; `t:A list`] LCOMB_CONS_IN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[];
    MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                  `K:A->bool`; `h:A`; `t:A list`] LCOMB_CONS_CARD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `SUC m` THEN REWRITE_TAC[EXP]]);;

let MODULE_CARD_POWER = prove
 (`!(D:A->bool) pl tm z u K V.
     divring D pl tm z u /\ subdivring D pl tm z u K /\ FINITE K /\
     leftmod D pl tm z K V /\ FINITE V
     ==> ?m. CARD V = CARD K EXP m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `V = lcomb (pl:A->A->A) tm z K (list_of_set V)` SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                    `K:A->bool`; `list_of_set(V:A->bool)`] LCOMB_MEMBERS) THEN
      ASM_SIMP_TAC[SET_OF_LIST_OF_SET] THEN ASM_SMT_TAC[leftmod];
      MATCH_MP_TAC LCOMB_SUBSET_MODULE THEN
      MAP_EVERY EXISTS_TAC [`D:A->bool`; `u:A`] THEN
      ASM_SIMP_TAC[SET_OF_LIST_OF_SET; SUBSET_REFL]];
    MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                  `K:A->bool`] LCOMB_POWER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `list_of_set(V:A->bool)`) THEN
    ASM_SIMP_TAC[SET_OF_LIST_OF_SET] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[leftmod]; MESON_TAC[]]]);;

let DR_MUL_NEG_RIGHT = prove
 (`!(D:A->bool) pl tm z u x y.
     divring D pl tm z u /\ x IN D /\ y IN D
     ==> tm x (dneg D pl z y) = dneg D pl z (tm x y)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DR_NEG_UNIQUE THEN
  EXISTS_TAC `tm:A->A->A` THEN EXISTS_TAC `u:A` THEN
  ASM_SIMP_TAC[DR_INST DR_MUL; DR_INST DR_NEG] THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                `x:A`; `y:A`; `dneg D (pl:A->A->A) z y`] DR_LDISTRIB) THEN
  ASM_SIMP_TAC[DR_INST DR_NEG; DR_INST DR_MUL_RZERO] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let DR_INV_UNIQUE = prove
 (`!(D:A->bool) pl tm z u x y.
     divring D pl tm z u /\ x IN D /\ y IN D /\ ~(x = z) /\ tm x y = u
     ==> y = divring_inv D tm u x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DR_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                        `x:A`] THEN
  ASM_SIMP_TAC[DR_INST DR_INV]);;

let DR_MUL_NZ = prove
 (`!(D:A->bool) pl tm z u x y.
     divring D pl tm z u /\ x IN D /\ y IN D /\ ~(x = z) /\ ~(y = z)
     ==> ~(tm x y = z)`,
  MESON_TAC[DR_NO_ZERO_DIVISORS]);;

let DR_INV_MUL = prove
 (`!(D:A->bool) pl tm z u x y.
     divring D pl tm z u /\ x IN D /\ y IN D /\ ~(x = z) /\ ~(y = z)
     ==> divring_inv D tm u (tm x y) =
         tm (divring_inv D tm u y) (divring_inv D tm u x)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC DR_INV_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`pl:A->A->A`; `z:A`] THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`; `x:A`]
    DR_INV) THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`; `y:A`]
    DR_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[DR_INST DR_MUL];
    ASM_SIMP_TAC[DR_INST DR_MUL];
    MATCH_MP_TAC DR_MUL_NZ THEN
    MAP_EVERY EXISTS_TAC [`D:A->bool`; `pl:A->A->A`; `u:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(tm:A->A->A) y (tm (divring_inv D tm u y)
                                   (divring_inv D tm u x)) =
                divring_inv D tm u x` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DR_INST DR_MUL_ASSOC; DR_INST DR_MUL_LID]; ALL_TAC] THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                `x:A`; `y:A`;
                `tm (divring_inv D tm u y) (divring_inv D (tm:A->A->A) u x)`]
    DR_MUL_ASSOC) THEN
  ASM_SIMP_TAC[DR_INST DR_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[]);;

let dcentralizer = new_definition
 `dcentralizer (D:A->bool) (tm:A->A->A) a = {x | x IN D /\ tm x a = tm a x}`;;

let IN_DCENTRALIZER = prove
 (`!(D:A->bool) tm a x.
     x IN dcentralizer D tm a <=> x IN D /\ tm x a = tm a x`,
  REWRITE_TAC[dcentralizer; IN_ELIM_THM]);;

let CENT_ZERO_ONE = prove
 (`!(D:A->bool) pl tm z u a.
     divring D pl tm z u /\ a IN D
     ==> z IN dcentralizer D tm a /\ u IN dcentralizer D tm a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_DCENTRALIZER] THEN
  ASM_SIMP_TAC[DR_INST DR_ZERO; DR_INST DR_MUL_LZERO; DR_INST DR_MUL_RZERO;
               DR_INST DR_MUL_LID; DR_INST DR_MUL_RID]);;

let CENT_ADD = prove
 (`!(D:A->bool) pl tm z u a x y.
     divring D pl tm z u /\ a IN D /\
     x IN dcentralizer D tm a /\ y IN dcentralizer D tm a
     ==> pl x y IN dcentralizer D tm a`,
  REWRITE_TAC[IN_DCENTRALIZER] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[DR_INST DR_ADD; DR_INST DR_RDISTRIB; DR_INST DR_LDISTRIB]);;

let CENT_MUL = prove
 (`!(D:A->bool) pl tm z u a x y.
     divring D pl tm z u /\ a IN D /\
     x IN dcentralizer D tm a /\ y IN dcentralizer D tm a
     ==> tm x y IN dcentralizer D tm a`,
  REWRITE_TAC[IN_DCENTRALIZER] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[DR_INST DR_MUL] THEN
  TRANS_TAC EQ_TRANS `(tm:A->A->A) x (tm y a)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[DR_INST DR_MUL_ASSOC]; ASM_REWRITE_TAC[]] THEN
  TRANS_TAC EQ_TRANS `(tm:A->A->A) (tm x a) y` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[DR_INST DR_MUL_ASSOC]; ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[DR_INST DR_MUL_ASSOC]);;

let CENT_NEG = prove
 (`!(D:A->bool) pl tm z u a x.
     divring D pl tm z u /\ a IN D /\ x IN dcentralizer D tm a
     ==> dneg D pl z x IN dcentralizer D tm a`,
  REWRITE_TAC[IN_DCENTRALIZER] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[DR_INST DR_NEG; DR_INST DR_MUL_NEG_LEFT;
               DR_INST DR_MUL_NEG_RIGHT]);;

let CENT_INV = prove
 (`!(D:A->bool) pl tm z u a x.
     divring D pl tm z u /\ a IN D /\ x IN dcentralizer D tm a /\ ~(x = z)
     ==> divring_inv D tm u x IN dcentralizer D tm a`,
  REWRITE_TAC[IN_DCENTRALIZER] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                `x:A`] DR_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `v = divring_inv D (tm:A->A->A) u x` THEN
  TRANS_TAC EQ_TRANS `(tm:A->A->A) v (tm (tm x a) v)` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM(DR_INST DR_MUL_ASSOC); DR_INST DR_MUL_RID];
    ASM_SIMP_TAC[DR_INST DR_MUL_ASSOC; DR_INST DR_MUL_LID; DR_INST DR_MUL]]);;

let CENTRALIZER_SUBDIVRING = prove
 (`!(D:A->bool) pl tm z u a.
     divring D pl tm z u /\ a IN D
     ==> subdivring D pl tm z u (dcentralizer D tm a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[subdivring] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_DCENTRALIZER] THEN MESON_TAC[];
    ASM_MESON_TAC[CENT_ZERO_ONE];
    ASM_MESON_TAC[CENT_ZERO_ONE];
    ASM_MESON_TAC[CENT_ADD];
    ASM_MESON_TAC[CENT_MUL];
    ASM_MESON_TAC[CENT_NEG];
    ASM_MESON_TAC[CENT_INV]]);;

let dcenter = new_definition
 `dcenter (D:A->bool) (tm:A->A->A) =
    {x | x IN D /\ !y. y IN D ==> tm x y = tm y x}`;;

let IN_DCENTER = prove
 (`!(D:A->bool) tm x.
     x IN dcenter D tm <=>
     x IN D /\ !y. y IN D ==> x IN dcentralizer D tm y`,
  REWRITE_TAC[dcenter; IN_DCENTRALIZER; IN_ELIM_THM] THEN MESON_TAC[]);;

let CENTER_CLOSED = prove
 (`!(D:A->bool) pl tm z u.
     divring D pl tm z u
     ==> z IN dcenter D tm /\ u IN dcenter D tm /\
         (!x y. x IN dcenter D tm /\ y IN dcenter D tm
                ==> pl x y IN dcenter D tm /\ tm x y IN dcenter D tm) /\
         (!x. x IN dcenter D tm ==> dneg D pl z x IN dcenter D tm) /\
         (!x. x IN dcenter D tm /\ ~(x = z) ==> divring_inv D tm u x IN dcenter D tm)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[IN_DCENTER] THEN
  ASM_SIMP_TAC[DR_INST DR_ZERO; DR_INST DR_ADD; DR_INST DR_MUL;
               DR_INST DR_NEG; DR_INST DR_INV] THEN
  REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[CENT_ZERO_ONE; CENT_ADD; CENT_MUL; CENT_NEG; CENT_INV]);;

let CENTER_SUBDIVRING = prove
 (`!(D:A->bool) pl tm z u.
     divring D pl tm z u ==> subdivring D pl tm z u (dcenter D tm)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CENTER_CLOSED) THEN
  ASM_SIMP_TAC[subdivring] THEN REWRITE_TAC[SUBSET; IN_DCENTER] THEN
  MESON_TAC[]);;

let CENTER_SUBSET_CENTRALIZER = prove
 (`!(D:A->bool) tm a. a IN D ==> dcenter D tm SUBSET dcentralizer D tm a`,
  REWRITE_TAC[SUBSET; IN_DCENTER] THEN MESON_TAC[]);;

let DIVRING_LEFTMOD = prove
 (`!(D:A->bool) pl tm z u K.
     divring D pl tm z u /\ subdivring D pl tm z u K
     ==> leftmod D pl tm z K D`,
  REWRITE_TAC[leftmod; subdivring; SUBSET] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[DR_INST DR_ZERO; DR_INST DR_ADD; DR_INST DR_MUL]);;

let CENTRALIZER_LEFTMOD = prove
 (`!(D:A->bool) pl tm z u a.
     divring D pl tm z u /\ a IN D
     ==> leftmod D pl tm z (dcenter D tm) (dcentralizer D tm a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[leftmod] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_DCENTRALIZER] THEN MESON_TAC[];
    ASM_MESON_TAC[CENT_ZERO_ONE];
    ASM_MESON_TAC[CENT_ADD];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CENT_MUL THEN
    MAP_EVERY EXISTS_TAC [`pl:A->A->A`; `z:A`; `u:A`] THEN
    ASM_MESON_TAC[CENTER_SUBSET_CENTRALIZER; SUBSET]]);;

let DR_CANCEL_RIGHT = prove
 (`!(D:A->bool) pl tm z u x g.
     divring D pl tm z u /\ x IN D /\ g IN D /\ ~(g = z)
     ==> tm (tm x (divring_inv D tm u g)) g = x /\
         tm (tm x g) (divring_inv D tm u g) = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`; `g:A`]
    DR_INV) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM(DR_INST DR_MUL_ASSOC); DR_INST DR_MUL_RID]);;

let DR_MUL_BOTH_INJ = prove
 (`!(D:A->bool) pl tm z u p q x y.
     divring D pl tm z u /\ p IN D /\ q IN D /\ x IN D /\ y IN D /\
     ~(p = z) /\ ~(q = z)
     ==> (x = y <=> tm (tm p x) q = tm (tm p y) q)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM
    `\w:A. (tm:A->A->A) w (divring_inv D tm u q)`) THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[DR_INST DR_CANCEL_RIGHT; DR_INST DR_MUL] THEN
  DISCH_TAC THEN MATCH_MP_TAC DR_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                        `p:A`] THEN
  ASM_REWRITE_TAC[]);;

let DR_CONJ_EQ = prove
 (`!(D:A->bool) pl tm z u a g x.
     divring D pl tm z u /\ a IN D /\ g IN D /\ x IN D /\ ~(g = z) /\ ~(x = z)
     ==> (tm (tm g a) (divring_inv D tm u g) =
          tm (tm x a) (divring_inv D tm u x) <=>
          tm (tm (divring_inv D tm u x) g) a =
          tm a (tm (divring_inv D tm u x) g))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`; `g:A`]
    DR_INV) THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`; `x:A`]
    DR_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                `divring_inv D (tm:A->A->A) u x`; `g:A`;
                `tm (tm g a) (divring_inv D (tm:A->A->A) u g)`;
                `tm (tm x a) (divring_inv D (tm:A->A->A) u x)`]
    DR_MUL_BOTH_INJ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DR_INST DR_MUL; DR_INST DR_INV_NZ]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[DR_INST DR_MUL_ASSOC; DR_INST DR_MUL; DR_INST DR_CANCEL_RIGHT;
               DR_INST DR_MUL_LID]);;

let dclass = new_definition
 `dclass (D:A->bool) (tm:A->A->A) (z:A) (u:A) a =
    IMAGE (\g. tm (tm g a) (divring_inv D tm u g)) (D DELETE z)`;;

let DCLASS_FIBRE = prove
 (`!(D:A->bool) pl tm z u a x.
     divring D pl tm z u /\ a IN D /\ x IN D /\ ~(x = z)
     ==> {g | g IN D DELETE z /\
              tm (tm g a) (divring_inv D tm u g) =
              tm (tm x a) (divring_inv D tm u x)} =
         IMAGE (tm x) (dcentralizer D tm a DELETE z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`; `x:A`]
    DR_INV) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_DELETE; IN_DCENTRALIZER] THEN
  X_GEN_TAC `g:A` THEN EQ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                  `a:A`; `g:A`; `x:A`] DR_CONJ_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC `(tm:A->A->A) (divring_inv D tm u x) g` THEN
    ASM_SIMP_TAC[DR_INST DR_MUL] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[DR_INST DR_MUL_ASSOC; DR_INST DR_MUL_LID];
      MATCH_MP_TAC DR_MUL_NZ THEN
      MAP_EVERY EXISTS_TAC [`D:A->bool`; `pl:A->A->A`; `u:A`] THEN
      ASM_SIMP_TAC[DR_INST DR_INV_NZ]];
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[DR_INST DR_MUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC DR_MUL_NZ THEN
      MAP_EVERY EXISTS_TAC [`D:A->bool`; `pl:A->A->A`; `u:A`] THEN
      ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                    `a:A`; `(tm:A->A->A) x c`; `x:A`] DR_CONJ_EQ) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[DR_INST DR_MUL] THEN
        MATCH_MP_TAC DR_MUL_NZ THEN
        MAP_EVERY EXISTS_TAC [`D:A->bool`; `pl:A->A->A`; `u:A`] THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[DR_INST DR_MUL_ASSOC; DR_INST DR_MUL_LID]]]);;

let ORBIT_STABILIZER_DIVRING = prove
 (`!(D:A->bool) pl tm z u a.
     divring D pl tm z u /\ FINITE D /\ a IN D
     ==> CARD(dclass D tm z u a) * CARD(dcentralizer D tm a DELETE z) =
         CARD(D DELETE z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(dcentralizer D (tm:A->A->A) a DELETE z) /\
                FINITE(D DELETE (z:A)) /\
                FINITE(dclass D (tm:A->A->A) z u a)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE; dclass; FINITE_IMAGE] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `D:A->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_DCENTRALIZER] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\g:A. (tm:A->A->A) (tm g a) (divring_inv D tm u g)`;
                 `D DELETE (z:A)`; `dcentralizer D (tm:A->A->A) a DELETE z`]
    CARD_EQ_IMAGE_MUL_FIBRES) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                  `a:A`; `x:A`] DCLASS_FIBRE) THEN
    ASM_REWRITE_TAC[IN_DELETE] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC CARD_EQ_IMAGE THEN
    REWRITE_TAC[IN_DELETE; IN_DCENTRALIZER] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC DR_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`;
                          `u:A`; `x:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM dclass] THEN
  ASM_SIMP_TAC[CARD_EQ_CARD; CARD_MUL_FINITE; CARD_MUL_C]);;
let DR_INV_INV = prove
 (`!(D:A->bool) pl tm z u x.
     divring D pl tm z u /\ x IN D /\ ~(x = z)
     ==> divring_inv D tm u (divring_inv D tm u x) = x`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC DR_INV_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`pl:A->A->A`; `z:A`] THEN
  ASM_SIMP_TAC[DR_INST DR_INV; DR_INST DR_INV_NZ]);;

let DCLASS_SELF = prove
 (`!(D:A->bool) pl tm z u a.
     divring D pl tm z u /\ a IN D ==> a IN dclass D tm z u a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dclass; IN_IMAGE; IN_DELETE] THEN
  EXISTS_TAC `u:A` THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`; `u:A`]
    DR_INV) THEN
  ASM_SIMP_TAC[DR_INST DR_ZERO] THEN STRIP_TAC THEN
  SUBGOAL_THEN `divring_inv D (tm:A->A->A) u u = u` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC DR_INV_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`pl:A->A->A`; `z:A`] THEN
    ASM_SIMP_TAC[DR_INST DR_ZERO; DR_INST DR_MUL_LID];
    ASM_SIMP_TAC[DR_INST DR_ZERO; DR_INST DR_MUL_LID; DR_INST DR_MUL_RID]]);;

let DCLASS_SUBSET = prove
 (`!(D:A->bool) pl tm z u a.
     divring D pl tm z u /\ a IN D /\ ~(a = z)
     ==> dclass D tm z u a SUBSET D DELETE z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dclass; SUBSET; FORALL_IN_IMAGE; IN_DELETE] THEN
  X_GEN_TAC `g:A` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[DR_INST DR_MUL; DR_INST DR_INV] THEN
  MATCH_MP_TAC DR_MUL_NZ THEN
  MAP_EVERY EXISTS_TAC [`D:A->bool`; `pl:A->A->A`; `u:A`] THEN
  ASM_SIMP_TAC[DR_INST DR_MUL; DR_INST DR_INV; DR_INST DR_INV_NZ] THEN
  MATCH_MP_TAC DR_MUL_NZ THEN
  MAP_EVERY EXISTS_TAC [`D:A->bool`; `pl:A->A->A`; `u:A`] THEN
  ASM_REWRITE_TAC[]);;

let DCLASS_TRANS = prove
 (`!(D:A->bool) pl tm z u a y.
     divring D pl tm z u /\ a IN D /\ y IN dclass D tm z u a
     ==> dclass D tm z u y SUBSET dclass D tm z u a`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC o
    REWRITE_RULE[dclass; IN_IMAGE; IN_DELETE]) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[dclass; SUBSET; FORALL_IN_IMAGE; IN_DELETE] THEN
  X_GEN_TAC `h:A` THEN STRIP_TAC THEN REWRITE_TAC[IN_IMAGE; IN_DELETE] THEN
  EXISTS_TAC `(tm:A->A->A) h g` THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`; `g:A`]
    DR_INV) THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`; `h:A`]
    DR_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  ASM_SIMP_TAC[DR_INST DR_MUL; DR_INST DR_INV_MUL] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[DR_INST DR_MUL_ASSOC; DR_INST DR_MUL; DR_INST DR_INV];
    MATCH_MP_TAC DR_MUL_NZ THEN
    MAP_EVERY EXISTS_TAC [`D:A->bool`; `pl:A->A->A`; `u:A`] THEN
    ASM_REWRITE_TAC[]]);;
let PARTITION_COMMON_DIVISOR = prove
 (`!(s:A->bool) (f:A->A->bool) m.
     FINITE s /\
     (!x. x IN s ==> x IN f x /\ f x SUBSET s) /\
     (!x y. x IN s /\ y IN f x ==> f y = f x) /\
     (!x. x IN s ==> m divides CARD(f x))
     ==> m divides CARD s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `UNIONS {(f:A->A->bool) x | x IN s} = s`
    (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[UNIONS_GSPEC] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(UNIONS {(f:A->A->bool) x | x IN s}) = nsum {f x | x IN s} CARD`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CARD_UNIONS THEN
    ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    DISCH_TAC THEN REWRITE_TAC[EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
    X_GEN_TAC `w:A` THEN STRIP_TAC THEN
    UNDISCH_TAC `~((f:A->A->bool) x = f y)` THEN REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    MATCH_MP_TAC DIVIDES_NSUM THEN
    ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE; FORALL_IN_IMAGE]]);;

let DCLASS_SYM = prove
 (`!(D:A->bool) pl tm z u a y.
     divring D pl tm z u /\ a IN D /\ y IN dclass D tm z u a
     ==> a IN dclass D tm z u y`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC o
    REWRITE_RULE[dclass; IN_IMAGE; IN_DELETE]) THEN
  ASM_REWRITE_TAC[dclass; IN_IMAGE; IN_DELETE] THEN
  EXISTS_TAC `divring_inv D (tm:A->A->A) u g` THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`; `g:A`]
    DR_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[DR_INST DR_INV_INV; DR_INST DR_INV_NZ] THEN
  SUBGOAL_THEN
   `(tm:A->A->A) (divring_inv D tm u g) (tm (tm g a) (divring_inv D tm u g)) =
    tm a (divring_inv D tm u g)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[DR_INST DR_MUL_ASSOC; DR_INST DR_MUL; DR_INST DR_MUL_LID];
    ASM_SIMP_TAC[DR_INST DR_CANCEL_RIGHT]]);;

let DCLASS_CENTRAL = prove
 (`!(D:A->bool) pl tm z u a y.
     divring D pl tm z u /\ a IN dcenter D tm /\ y IN dclass D tm z u a
     ==> y = a`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC o
    REWRITE_RULE[dclass; IN_IMAGE; IN_DELETE]) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(a:A) IN dcenter D tm` THEN
  REWRITE_TAC[dcenter; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(tm:A->A->A) g a = tm a g` SUBST1_TAC THENL
   [ASM_MESON_TAC[]; ASM_SIMP_TAC[DR_INST DR_CANCEL_RIGHT]]);;

let DCLASS_EQ = prove
 (`!(D:A->bool) pl tm z u a y.
     divring D pl tm z u /\ a IN D /\ ~(a = z) /\ y IN dclass D tm z u a
     ==> dclass D tm z u y = dclass D tm z u a`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  SUBGOAL_THEN `(y:A) IN D DELETE z` MP_TAC THENL
   [ASM_MESON_TAC[DCLASS_SUBSET; SUBSET]; REWRITE_TAC[IN_DELETE]] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[DCLASS_TRANS];
    ASM_MESON_TAC[DCLASS_TRANS; DCLASS_SYM]]);;

let NONCENTRAL_CLOSED = prove
 (`!(D:A->bool) pl tm z u a y.
     divring D pl tm z u /\ a IN D DIFF dcenter D tm /\
     y IN dclass D tm z u a
     ==> y IN D DIFF dcenter D tm`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(a:A = z)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CENTER_CLOSED]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN D DELETE z` MP_TAC THENL
   [ASM_MESON_TAC[DCLASS_SUBSET; SUBSET]; REWRITE_TAC[IN_DELETE]] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(a:A) IN dclass D tm z u y` ASSUME_TAC THENL
   [ASM_MESON_TAC[DCLASS_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) = y` (fun th -> ASM_MESON_TAC[th]) THEN
  MATCH_MP_TAC DCLASS_CENTRAL THEN
  MAP_EVERY EXISTS_TAC [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`;
                        `z:A`; `u:A`] THEN
  ASM_REWRITE_TAC[]);;

let NONCENTRAL_DIVIDES = prove
 (`!(D:A->bool) pl tm z u m.
     divring D pl tm z u /\ FINITE D /\
     (!a. a IN D DIFF dcenter D tm ==> m divides CARD(dclass D tm z u a))
     ==> m divides CARD(D DIFF dcenter D tm)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PARTITION_COMMON_DIVISOR THEN
  EXISTS_TAC `dclass D (tm:A->A->A) z u` THEN
  ASM_SIMP_TAC[FINITE_DIFF] THEN
  SUBGOAL_THEN `(z:A) IN dcenter D tm` ASSUME_TAC THENL
   [ASM_MESON_TAC[CENTER_CLOSED]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC DCLASS_SELF THEN EXISTS_TAC `pl:A->A->A` THEN
      ASM_MESON_TAC[IN_DIFF];
      REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[NONCENTRAL_CLOSED]];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC DCLASS_EQ THEN
    EXISTS_TAC `pl:A->A->A` THEN ASM_MESON_TAC[IN_DIFF]]);;
let DCENTER_SUBSET = prove
 (`!(D:A->bool) tm. dcenter D tm SUBSET D`,
  REWRITE_TAC[dcenter; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

let DCENTRALIZER_SUBSET = prove
 (`!(D:A->bool) tm a. dcentralizer D tm a SUBSET D`,
  REWRITE_TAC[SUBSET; IN_DCENTRALIZER] THEN MESON_TAC[]);;

let CENTER_CARD_GE2 = prove
 (`!(D:A->bool) pl tm z u.
     divring D pl tm z u /\ FINITE D ==> 2 <= CARD(dcenter D tm)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{z:A,u} SUBSET dcenter D tm` ASSUME_TAC THENL
   [REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN ASM_MESON_TAC[CENTER_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z:A = u)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DR_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD {z:A,u} = 2` (SUBST1_TAC o SYM) THENL
   [ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[FINITE_SUBSET; DCENTER_SUBSET]]);;

let DIVRING_CENTER_POWER = prove
 (`!(D:A->bool) pl tm z u.
     divring D pl tm z u /\ FINITE D
     ==> ?n. CARD D = CARD(dcenter D tm) EXP n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`]
    CENTER_SUBDIVRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                `dcenter D (tm:A->A->A)`; `D:A->bool`] MODULE_CARD_POWER) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; DCENTER_SUBSET];
    ASM_MESON_TAC[DIVRING_LEFTMOD]]);;

let CENTRALIZER_CENTER_POWER = prove
 (`!(D:A->bool) pl tm z u a.
     divring D pl tm z u /\ FINITE D /\ a IN D
     ==> ?d. CARD(dcentralizer D tm a) = CARD(dcenter D tm) EXP d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`]
    CENTER_SUBDIVRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                `dcenter D (tm:A->A->A)`; `dcentralizer D (tm:A->A->A) a`]
    MODULE_CARD_POWER) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; DCENTER_SUBSET];
    ASM_MESON_TAC[CENTRALIZER_LEFTMOD];
    ASM_MESON_TAC[FINITE_SUBSET; DCENTRALIZER_SUBSET]]);;

let DIVRING_CENTRALIZER_POWER = prove
 (`!(D:A->bool) pl tm z u a.
     divring D pl tm z u /\ FINITE D /\ a IN D
     ==> ?m. CARD D = CARD(dcentralizer D tm a) EXP m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`; `a:A`]
    CENTRALIZER_SUBDIVRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                `dcentralizer D (tm:A->A->A) a`; `D:A->bool`]
    MODULE_CARD_POWER) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; DCENTRALIZER_SUBSET];
    ASM_MESON_TAC[DIVRING_LEFTMOD]]);;

let DCLASS_CARD_EQ = prove
 (`!(D:A->bool) pl tm z u a.
     divring D pl tm z u /\ FINITE D /\ a IN D
     ==> CARD(dclass D tm z u a) * (CARD(dcentralizer D tm a) - 1) =
         CARD D - 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`; `a:A`]
    ORBIT_STABILIZER_DIVRING) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `FINITE(dcentralizer D (tm:A->A->A) a)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; DCENTRALIZER_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN dcentralizer D tm a /\ z IN D` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[CENT_ZERO_ONE; DR_ZERO]; ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_DELETE]);;

let NONCENTRAL_EXPONENT = prove
 (`!(D:A->bool) pl tm z u a n.
     divring D pl tm z u /\ FINITE D /\ a IN D DIFF dcenter D tm /\
     CARD D = CARD(dcenter D tm) EXP n
     ==> ?d. CARD(dcentralizer D tm a) = CARD(dcenter D tm) EXP d /\
             d divides n /\ 2 <= d /\ d < n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 <= CARD(dcenter D (tm:A->A->A))` ASSUME_TAC THENL
   [ASM_MESON_TAC[CENTER_CARD_GE2]; ALL_TAC] THEN
  ABBREV_TAC `q = CARD(dcenter D (tm:A->A->A))` THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`; `a:A`]
    CENTRALIZER_CENTER_POWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `d:num`) THEN
  EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`; `a:A`]
    DIVRING_CENTRALIZER_POWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  SUBGOAL_THEN `FINITE(dcentralizer D (tm:A->A->A) a)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; DCENTRALIZER_SUBSET]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `q EXP n = q EXP (d * m)` MP_TAC THENL
     [ASM_MESON_TAC[EXP_EXP]; ALL_TAC] THEN
    SUBGOAL_THEN `~(q = 0) /\ ~(q = 1)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[EQ_EXP] THEN DISCH_TAC THEN
    REWRITE_TAC[divides] THEN EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `q EXP 1 < q EXP d` MP_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[LT_EXP] THEN ASM_ARITH_TAC] THEN
    SUBGOAL_THEN
     `CARD(dcenter D (tm:A->A->A)) < CARD(dcentralizer D tm a)` MP_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[EXP_1]] THEN
    MATCH_MP_TAC CARD_PSUBSET THEN
    ASM_SIMP_TAC[PSUBSET; CENTER_SUBSET_CENTRALIZER] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((a:A) IN dcenter D tm)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM SUBST1_TAC THEN ASM_REWRITE_TAC[IN_DCENTRALIZER];
    SUBGOAL_THEN `q EXP d < q EXP n` MP_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[LT_EXP] THEN ASM_ARITH_TAC] THEN
    SUBGOAL_THEN `CARD(dcentralizer D (tm:A->A->A) a) < CARD D` MP_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC CARD_PSUBSET THEN
    ASM_REWRITE_TAC[PSUBSET; DCENTRALIZER_SUBSET] THEN
    UNDISCH_TAC `~((a:A) IN dcenter D tm)` THEN
    REWRITE_TAC[IN_DCENTER; IN_DCENTRALIZER; EXTENSION] THEN
    ASM_MESON_TAC[]]);;

let WEDDERBURN_EXCEPTIONAL = prove
 (`!c d. c * (2 EXP d - 1) = 2 EXP 6 - 1 /\ d divides 6 /\ 2 <= d /\ d < 6
         ==> 3 divides c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `d = 2 \/ d = 3` MP_TAC THENL
   [SUBGOAL_THEN `d = 2 \/ d = 3 \/ d = 4 \/ d = 5` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN UNDISCH_TAC `d divides 6` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
  REWRITE_TAC[divides] THENL
   [EXISTS_TAC `7`; EXISTS_TAC `3`] THEN ASM_ARITH_TAC);;
let WEDDERBURN_LITTLE = prove
 (`!(D:A->bool) pl tm z u.
     divring D pl tm z u /\ FINITE D
     ==> !x y. x IN D /\ y IN D ==> tm x y = tm y x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(x:A) IN dcenter D tm` THENL
   [ASM_MESON_TAC[IN_DCENTER; IN_DCENTRALIZER]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `F ==> p`) THEN
  SUBGOAL_THEN `2 <= CARD(dcenter D (tm:A->A->A))` ASSUME_TAC THENL
   [ASM_MESON_TAC[CENTER_CARD_GE2]; ALL_TAC] THEN
  MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`]
    DIVRING_CENTER_POWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN
   `!w. w IN D DIFF dcenter D tm
        ==> ?d. CARD(dclass D tm z u w) *
                (CARD(dcenter D (tm:A->A->A)) EXP d - 1) =
                CARD(dcenter D tm) EXP n - 1 /\
                d divides n /\ 2 <= d /\ d < n`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:A` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                  `w:A`; `n:num`] NONCENTRAL_EXPONENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[SYM th]) THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[SYM th]) THEN
    MATCH_MP_TAC DCLASS_CARD_EQ THEN EXISTS_TAC `pl:A->A->A` THEN
    ASM_MESON_TAC[IN_DIFF];
    ALL_TAC] THEN
  ABBREV_TAC `q = CARD(dcenter D (tm:A->A->A))` THEN
  SUBGOAL_THEN `3 <= n` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `x:A`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_DIFF]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m divides (q EXP n - 1) /\
        (!w. w IN D DIFF dcenter D tm
             ==> m divides CARD(dclass D (tm:A->A->A) z u w))
        ==> m divides (q - 1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`D:A->bool`; `pl:A->A->A`; `tm:A->A->A`; `z:A`; `u:A`;
                  `m:num`] NONCENTRAL_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CARD_DIFF; DCENTER_SUBSET] THEN DISCH_TAC THEN
    SUBGOAL_THEN `q <= q EXP n` ASSUME_TAC THENL
     [SUBGOAL_THEN `q EXP 1 <= q EXP n` MP_TAC THENL
       [REWRITE_TAC[LE_EXP] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
        REWRITE_TAC[EXP_1]];
      ALL_TAC] THEN
    SUBGOAL_THEN `q - 1 = (q EXP n - 1) - (q EXP n - q)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[DIVIDES_SUB]];
    ALL_TAC] THEN
  ASM_CASES_TAC `q = 2 /\ n = 6` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `3`) THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[] THEN
    X_GEN_TAC `w:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:A`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[WEDDERBURN_EXCEPTIONAL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `1`; `n:num`] ZSIGMONDY) THEN ANTS_TAC THENL
   [SUBGOAL_THEN `~(n = 1) /\ ~(n = 2)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[COPRIME_1] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[primitive_divisor; EXP_ONE] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(p divides (q - 1))` MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `1`) THEN REWRITE_TAC[EXP_1; LE_REFL] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`p:num`; `CARD(dclass D (tm:A->A->A) z u w)`;
                `q EXP d - 1`] PRIME_DIVPROD) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(p divides (q EXP d - 1))` (fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;
(* ------------------------------------------------------------------------- *)
(* Examples.  The two-element field is a finite division ring, so the        *)
(* hypotheses are satisfiable.  The quaternions (library Quaternions/) form  *)
(* a noncommutative division ring, so divring does not force commutativity  *)
(* and the finiteness hypothesis cannot be dropped; that they are infinite  *)
(* is itself derived from WEDDERBURN_LITTLE.                                 *)
(* ------------------------------------------------------------------------- *)

(* Restore the interface and the type invention flag. *)
the_interface := wedderburn_saved_interface;;
type_invention_error := wedderburn_saved_tie;;
