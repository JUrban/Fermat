(* ========================================================================= *)
(* The level bridge of the two cyclic descents of Langlands-Tunnell: from a  *)
(* nonzero class space over the rationals to arch_occurs_in_class_of         *)
(* (FLT/archoccurs.ml) on the general Siegel domain. Qr =                    *)
(* subfield_generated real_ring {} below.                                    *)
(*                                                                           *)
(* The statements of the interface:                                          *)
(*   END_LVL_LEVEL_ONE_VECTOR  a nonzero class space over Qr at a level      *)
(*       (U,s) has, at a principal level K(M) INTER fin with the same bad    *)
(*       set, a nonzero member that is right invariant under K1(M) INTER fin *)
(*       (K1 = adelic_level_one, K = adelic_principal_level, fin =           *)
(*       finite_adelic_gl_subgroup);                                         *)
(*   END_LVL_REALIZATION  such a member is a genuine cuspidal realization at *)
(*       the pins of arch_occurs_in_class_of on general_siegel_domain Qr,    *)
(*       for to_raw_central Qr (M,a,b);                                      *)
(*   END_LVL_UNIT_EIGENSYSTEM  (O,a,b) is a complex eigensystem;             *)
(*   END_LVL  the main statement, derived from these and END_REAL.           *)
(*                                                                           *)
(* The level one vector is proved over any number field k for levels whose   *)
(* bad primes do not divide the different (E2_LEVEL_ONE_VECTOR), with the    *)
(* Whittaker coefficient W = cbd_whittaker k and its rules:                  *)
(*   normal position (E2_NORMAL_POSITION): a member f2 and a point gs with   *)
(*     W f2 gs not 0 whose components at the primes v of s are diag(a,1), a  *)
(*     integral (Iwasawa decomposition of the finite part, the conductor of  *)
(*     the character at v);                                                  *)
(*   cut-offs (E2_CUTOFF_ALL): a member h whose coefficient at the points    *)
(*     with components diag(a,1) on s is W f2 where all a lie in             *)
(*     a0 v * (1 + pu^m O_v) and 0 elsewhere (RS_WHITTAKER_CUTOFF);          *)
(*   average (E2_AVERAGE, E2_AVERAGE_TERM): the sum of the translates of h   *)
(*     by representatives of K1(N) modulo K(N), with K(N) inside the level   *)
(*     of h; its coefficient at gs is a sum of terms W f2 gs or 0, with at   *)
(*     least one term W f2 gs.                                               *)
(* The points are elements of GL2 of the adeles with diagonal components     *)
(* (local_at); an element is moved prime by prime through the peel           *)
(* g = y * j_v(local_at k v g) (E2_PEEL), j_v = finite_gl_embedding k o      *)
(* local_gl_embedding (ring_of_integers k) v.                                *)
(*                                                                           *)
(* The realization: over Qr the general Siegel domain is a centre-cut Siegel *)
(* set (E2_GSD_RATIONAL), where the member is bounded (GPS_DECAY), hence     *)
(* square integrable; the Hecke clause for K1(M) comes from the clause for   *)
(* K(M) through one embedded local coset system for both groups              *)
(* (E2_HECKE_CLAUSE).                                                        *)
(*                                                                           *)
(* From other files (loaded below): FLT/cbd_stf_testfn.ml (levels and        *)
(* their local groups, the class space member) and                           *)
(* FLT/cbd_gps_domain.ml (the calculus of local_at, the split transfer       *)
(* of coset systems, the Haar measure). General lemmas are in the first      *)
(* section.                                                                  *)
(*                                                                           *)
(* The file uses GPS_SHRINK (FLT/cbd_gps_domain.ml); STF_TRANSLATE_SHRINK,   *)
(* RS_TRANSLATE (FLT/cbd_stf_translate.ml); GPS_PRINCIPAL_SAME               *)
(* (FLT/cbd_gps_levels.ml); GPS_CLASS_SUBSPACE, GPS_DECAY                    *)
(* (FLT/cbd_gps_class.ml); END_REAL (FLT/cbd_end_real.ml);                   *)
(* RS_WHITTAKER_CUTOFF (FLT/cbd_rs_cutoff.ml); RS_WHITTAKER_NONZERO,         *)
(* RS_WHITTAKER_UNIPOTENT, RS_WHITTAKER_CENTRE, RS_WHITTAKER_TRANSLATE,      *)
(* RS_WHITTAKER_INVARIANT, RS_WHITTAKER_VSUM, RS_STANDARD_CHARACTER_RATIONAL *)
(* (FLT/cbd_rs_whittaker.ml); RS_STANDARD_CHARACTER_UNRAMIFIED               *)
(* (FLT/cbd_rs_unramified.ml).                                               *)
(* ========================================================================= *)

let cbd_end_level_saved_tie = !type_invention_error;;
(* The definitions of FLT/cbd_defs.ml. Then cbd_whittaker and                *)
(* cbd_box_measure (the statements of the Whittaker coefficient).            *)
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_defs.ml";;
(* Test functions, unit factorizations, levels and their local groups.       *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
(* Domains, coset systems, the calculus of local_at.                         *)
(* GPS_SHRINK.                                                               *)
type_invention_error := false;;
needs "FLT/cbd_gps_domain.ml";;
(* GPS_PRINCIPAL_SAME.                                                       *)
type_invention_error := false;;
needs "FLT/cbd_gps_levels.ml";;
(* RS_WHITTAKER_NONZERO, RS_WHITTAKER_UNIPOTENT, RS_WHITTAKER_CENTRE,        *)
(* RS_WHITTAKER_TRANSLATE, RS_WHITTAKER_INVARIANT, RS_WHITTAKER_VSUM,        *)
(* RS_STANDARD_CHARACTER_RATIONAL.                                           *)
type_invention_error := false;;
needs "FLT/cbd_rs_whittaker.ml";;
(* STF_TRANSLATE_SHRINK, RS_TRANSLATE.                                       *)
type_invention_error := false;;
needs "FLT/cbd_stf_translate.ml";;
(* RS_STANDARD_CHARACTER_UNRAMIFIED.                                         *)
type_invention_error := false;;
needs "FLT/cbd_rs_unramified.ml";;
(* END_REAL.                                                                 *)
type_invention_error := false;;
needs "FLT/cbd_end_real.ml";;
(* GPS_CLASS_SUBSPACE, GPS_DECAY.                                            *)
type_invention_error := false;;
needs "FLT/cbd_gps_class.ml";;
(* RS_WHITTAKER_CUTOFF.                                                      *)
type_invention_error := false;;
needs "FLT/cbd_rs_cutoff.ml";;
type_invention_error := true;;

let cbd_end_level_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Identities of the group general_linear_group r in the form with           *)
(* ring_matrix_mul, ring_matrix_inv and ring_matrix_1, from GROUP_RULE: the  *)
(* argument is a group identity `!G (x:A) y .. . x IN group_carrier G /\ ..  *)
(* ==> s = t` with the group variable G and elements of type A.              *)

let e2_gl_rule tm =
  let th = SPEC_ALL(GROUP_RULE tm) in
  let th1 = PINST [`:B^N^N`,`:A`]
   [`general_linear_group (r:B ring):(B^N^N)group`,`G:A group`] th in
  GEN_ALL(REWRITE_RULE[CONJUNCT2 GENERAL_LINEAR_GROUP] th1);;

(* The free variable of the goal with a given name (for the witnesses of the *)
(* statements of other files, whose types are long).                         *)

let e2_fv ((asl,w):goal) (name:string) =
  try find (fun v -> fst(dest_var v) = name)
           (freesl (w :: map (concl o snd) asl))
  with Failure _ -> failwith ("e2_fv: no free variable "^name);;

let E2_EXISTS_FV (names:string list) : tactic =
  fun gl -> MAP_EVERY (fun n -> EXISTS_TAC (e2_fv gl n)) names gl;;

let E2_MP_FV (th:thm) (names:string list) : tactic =
  fun gl -> MP_TAC(ISPECL (map (e2_fv gl) names) th) gl;;

(* RING_TAC without the equations among the assumptions (they are put into   *)
(* the goal by hand where they are needed).                                  *)

let E2_RING_TAC =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC;;

(* Types of the adeles of k:A ring, of the finite adeles of its ring of      *)
(* integers and of the completions at a prime (parsing only; removed at the  *)
(* end of the file).                                                         *)

new_type_abbrev("e2_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("e2_fa",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;
new_type_abbrev("e2_lf",`:(num->A->bool)#(num->A->bool)->bool`);;

(* ------------------------------------------------------------------------- *)
(* Parsing abbreviations for the long terms at a prime (parsing only: the    *)
(* theorems contain the full terms; the implicit types are restored at the   *)
(* end of the file). In a quotation given to e2_tm, with k:A ring the        *)
(* number field of the context:                                              *)
(*   OV v      adic_completion_ring (ring_of_integers k) v                   *)
(*   KV v      fraction_ring (OV v)                                          *)
(*   FR v      ring_fractionate (OV v) {x | ring_regular (OV v) x}           *)
(*   O1 v      IMAGE (FR v) (ring_carrier (OV v))    (the integral elements) *)
(*   I1 n v    IMAGE (FR v) (ideal_generated (OV v)                          *)
(*               (IMAGE (adic_completion_ring_map (ring_of_integers k) v) n))*)
(*   GLV v     group_carrier(general_linear_group (KV v))                    *)
(*   GA        group_carrier(general_linear_group(adele_ring k))             *)
(*   JV v m    finite_gl_embedding k                                         *)
(*               (local_gl_embedding (ring_of_integers k) v m)               *)
(*   DG v a    ring_mat2 a (ring_0 (KV v)) (ring_0 (KV v)) (ring_1 (KV v))   *)
(*   UN v b    ring_mat2 (ring_1 (KV v)) b (ring_0 (KV v)) (ring_1 (KV v))   *)
(*   MA x y    ring_matrix_mul (adele_ring k) x y                            *)
(*   IA x      ring_matrix_inv (adele_ring k) x                              *)
(*   ML v x y  ring_matrix_mul (KV v) x y                                    *)
(*   LA v x    local_at k v x                                                *)
(*   WH f x    cbd_whittaker k f x                                           *)
(*   KM n      adelic_principal_level k n INTER finite_adelic_gl_subgroup k  *)
(*   K1M n     adelic_level_one k n INTER finite_adelic_gl_subgroup k        *)
(* ------------------------------------------------------------------------- *)

let e2_saved_implicit_types = !the_implicit_types;;

the_implicit_types :=
 [("OV",`:(A->bool)->(num->A->bool)ring`);
  ("KV",`:(A->bool)->e2_lf ring`);
  ("FR",`:(A->bool)->(num->A->bool)->e2_lf`);
  ("O1",`:(A->bool)->e2_lf->bool`);
  ("I1",`:(A->bool)->(A->bool)->e2_lf->bool`);
  ("GLV",`:(A->bool)->e2_lf^2^2->bool`);
  ("GA",`:e2_ad^2^2->bool`);
  ("JV",`:(A->bool)->e2_lf^2^2->e2_ad^2^2`);
  ("DG",`:(A->bool)->e2_lf->e2_lf^2^2`);
  ("UN",`:(A->bool)->e2_lf->e2_lf^2^2`);
  ("MA",`:e2_ad^2^2->e2_ad^2^2->e2_ad^2^2`);
  ("IA",`:e2_ad^2^2->e2_ad^2^2`);
  ("ML",`:(A->bool)->e2_lf^2^2->e2_lf^2^2->e2_lf^2^2`);
  ("LA",`:(A->bool)->e2_ad^2^2->e2_lf^2^2`);
  ("WH",`:(e2_ad^2^2->complex)->e2_ad^2^2->complex`);
  ("KM",`:(A->bool)->e2_ad^2^2->bool`);
  ("K1M",`:(A->bool)->e2_ad^2^2->bool`)] @ !the_implicit_types;;

let e2_tm =
  let ev = `e2v:A->bool` and en = `e2n:A->bool` and ea = `e2a:e2_lf`
  and em = `e2m:e2_lf^2^2` and em' = `e2m':e2_lf^2^2`
  and ex = `e2x:e2_ad^2^2` and ey = `e2y:e2_ad^2^2`
  and ef = `e2f:e2_ad^2^2->complex` in
  let tOV = `adic_completion_ring (ring_of_integers (k:A ring)) (e2v:A->bool)`
  and tKV =
   `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                                       (e2v:A->bool))`
  and tFR =
   `ring_fractionate
      (adic_completion_ring (ring_of_integers (k:A ring)) (e2v:A->bool))
      {x | ring_regular (adic_completion_ring (ring_of_integers k) e2v) x}`
  and tO1 =
   `IMAGE (ring_fractionate
            (adic_completion_ring (ring_of_integers (k:A ring)) (e2v:A->bool))
            {x | ring_regular
                  (adic_completion_ring (ring_of_integers k) e2v) x})
          (ring_carrier(adic_completion_ring (ring_of_integers k) e2v))`
  and tI1 =
   `IMAGE (ring_fractionate
            (adic_completion_ring (ring_of_integers (k:A ring)) (e2v:A->bool))
            {x | ring_regular
                  (adic_completion_ring (ring_of_integers k) e2v) x})
          (ideal_generated (adic_completion_ring (ring_of_integers k) e2v)
            (IMAGE (adic_completion_ring_map (ring_of_integers k) e2v)
                   (e2n:A->bool)))`
  and tGLV =
   `group_carrier(general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                                         (e2v:A->bool)))):e2_lf^2^2->bool`
  and tGA =
   `group_carrier(general_linear_group(adele_ring (k:A ring)))
    :e2_ad^2^2->bool`
  and tJV =
   `finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) (e2v:A->bool)
        (e2m:e2_lf^2^2)):e2_ad^2^2`
  and tDG =
   `ring_mat2 (e2a:e2_lf)
     (ring_0(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                                                (e2v:A->bool))))
     (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) e2v)))
     (ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) e2v)))`
  and tUN =
   `ring_mat2
     (ring_1(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                                                (e2v:A->bool))))
     (e2a:e2_lf)
     (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) e2v)))
     (ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) e2v)))`
  and tMA =
   `ring_matrix_mul (adele_ring (k:A ring)) (e2x:e2_ad^2^2) (e2y:e2_ad^2^2)`
  and tIA = `ring_matrix_inv (adele_ring (k:A ring)) (e2x:e2_ad^2^2)`
  and tML =
   `ring_matrix_mul
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                                         (e2v:A->bool)))
     (e2m:e2_lf^2^2) (e2m':e2_lf^2^2)`
  and tLA = `local_at (k:A ring) (e2v:A->bool) (e2x:e2_ad^2^2)`
  and tWH = `cbd_whittaker (k:A ring) (e2f:e2_ad^2^2->complex) (e2x:e2_ad^2^2)`
  and tKM =
   `adelic_principal_level (k:A ring) (e2n:A->bool) INTER
    finite_adelic_gl_subgroup k:e2_ad^2^2->bool`
  and tK1M =
   `adelic_level_one (k:A ring) (e2n:A->bool) INTER
    finite_adelic_gl_subgroup k:e2_ad^2^2->bool` in
  let rec go tm =
    match tm with
      Comb(Comb(Comb(Var("ML",_),v),x),y) ->
        vsubst [go v,ev; go x,em; go y,em'] tML
    | Comb(Comb(Var("JV",_),v),m) -> vsubst [go v,ev; go m,em] tJV
    | Comb(Comb(Var("I1",_),n),v) -> vsubst [go n,en; go v,ev] tI1
    | Comb(Comb(Var("DG",_),v),a) -> vsubst [go v,ev; go a,ea] tDG
    | Comb(Comb(Var("UN",_),v),a) -> vsubst [go v,ev; go a,ea] tUN
    | Comb(Comb(Var("MA",_),x),y) -> vsubst [go x,ex; go y,ey] tMA
    | Comb(Comb(Var("LA",_),v),x) -> vsubst [go v,ev; go x,ex] tLA
    | Comb(Comb(Var("WH",_),f),x) -> vsubst [go f,ef; go x,ex] tWH
    | Comb(Var("IA",_),x) -> vsubst [go x,ex] tIA
    | Comb(Var("OV",_),v) -> vsubst [go v,ev] tOV
    | Comb(Var("KV",_),v) -> vsubst [go v,ev] tKV
    | Comb(Var("FR",_),v) -> vsubst [go v,ev] tFR
    | Comb(Var("O1",_),v) -> vsubst [go v,ev] tO1
    | Comb(Var("GLV",_),v) -> vsubst [go v,ev] tGLV
    | Comb(Var("KM",_),n) -> vsubst [go n,en] tKM
    | Comb(Var("K1M",_),n) -> vsubst [go n,en] tK1M
    | Comb(Var("JV",_),v) ->
        let v' = go v in
        let m' = variant (frees v') em in
        mk_abs(m',vsubst [v',ev; m',em] tJV)
    | Var("GA",_) -> tGA
    | Comb(l,r) -> mk_comb(go l,go r)
    | Abs(v,b) -> mk_abs(v,go b)
    | _ -> tm in
  go;;

(* ========================================================================= *)
(* General lemmas (no constant of FLT/cbd_defs.ml).                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Representatives of the left cosets of a subgroup h inside a subgroup u    *)
(* with finitely many cosets, indexed by the numbers below n; a sum over the *)
(* representatives of a function that is right invariant under h does not    *)
(* change when the representatives are multiplied from the left by an        *)
(* element of u.                                                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_COSET_REPRESENTATIVES_EXIST = prove
 (`!(G:A group) h u.
        h subgroup_of G /\ u subgroup_of G /\ h SUBSET u /\
        FINITE {left_coset G x h | x IN u}
        ==> ?(n:num) rep.
               (!j. j < n ==> rep j IN u) /\
               (!x. x IN u
                    ==> ?!j. j < n /\
                             group_mul G (group_inv G (rep j)) x IN h)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `cs = {left_coset G (x:A) h | x IN u}` THEN
  MP_TAC(ISPECL [`cs:(A->bool)->bool`; `CARD(cs:(A->bool)->bool)`]
    HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->A->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `rep = \j:num. @x:A. x IN u /\ left_coset G x h = e j` THEN
  SUBGOAL_THEN
   `(!j. j < CARD(cs:(A->bool)->bool) ==> (rep:num->A) j IN u) /\
    (!j. j < CARD(cs:(A->bool)->bool)
         ==> left_coset G ((rep:num->A) j) h = e j)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[AND_FORALL_THM;
                TAUT `(p ==> q) /\ (p ==> r) <=> p ==> q /\ r`] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN EXPAND_TAC "rep" THEN
    BETA_TAC THEN CONV_TAC SELECT_CONV THEN
    SUBGOAL_THEN `(e:num->A->bool) j IN cs` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "cs" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`CARD(cs:(A->bool)->bool)`; `rep:num->A`] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `left_coset G (x:A) h IN cs` ASSUME_TAC THENL
   [EXPAND_TAC "cs" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:A. z IN u ==> z IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < CARD(cs:(A->bool)->bool) /\
        group_mul G (group_inv G ((rep:num->A) j)) x IN h <=>
        j < CARD cs /\ e j = left_coset G x h`
   (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `j:num` THEN
    ASM_CASES_TAC `j < CARD(cs:(A->bool)->bool)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `(rep:num->A) j`; `x:A`]
      LEFT_COSET_EQ) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

let VSUM_COSET_REPRESENTATIVES_TRANSLATE = prove
 (`!(G:A group) h u (n:num) rep (ph:A->real^N) x y.
        h subgroup_of G /\ u subgroup_of G /\ h SUBSET u /\
        (!j. j < n ==> rep j IN u) /\
        (!z. z IN u
             ==> ?!j. j < n /\ group_mul G (group_inv G (rep j)) z IN h) /\
        (!z w. z IN group_carrier G /\ w IN h
               ==> ph(group_mul G z w) = ph z) /\
        x IN group_carrier G /\ y IN u
        ==> vsum {j | j < n}
                 (\j. ph(group_mul G x (group_mul G y (rep j)))) =
            vsum {j | j < n} (\j. ph(group_mul G x (rep j)))`,
  let lemma = prove
   (`!P. (?!i:num. P i) ==> P(@i. P i) /\ (!i. P i ==> (@i. P i) = i)`,
    GEN_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(P:num->bool)(@i. P i)` ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[]; ASM_MESON_TAC[]]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["hs"; "us"; "hu"; "ru"; "uq"; "inv"; "xg"; "yu"]
         (CONJUNCTS th))) THEN
  SUBGOAL_THEN `!z:A. z IN u ==> z IN group_carrier G` (LABEL_TAC "ug") THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < n ==> (rep:num->A) j IN group_carrier G`
   (LABEL_TAC "rg") THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN group_carrier G` (LABEL_TAC "yg") THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `pm = \j:num. @i:num. i < n /\
                  group_mul G (group_inv G (rep i))
                    (group_mul G y ((rep:num->A) j)) IN h` THEN
  SUBGOAL_THEN
   `(!j. j < n ==> (pm:num->num) j < n) /\
    (!j. j < n
         ==> group_mul G (group_inv G ((rep:num->A) (pm j)))
               (group_mul G y (rep j)) IN h) /\
    (!j i. i < n /\ j < n /\
           group_mul G (group_inv G ((rep:num->A) i))
             (group_mul G y (rep j)) IN h
           ==> pm j = i)`
   (CONJUNCTS_THEN2 (LABEL_TAC "p1")
      (CONJUNCTS_THEN2 (LABEL_TAC "p2") (LABEL_TAC "p3"))) THENL
   [SUBGOAL_THEN
     `!j. j < n
          ==> ?!i. i < n /\
                   group_mul G (group_inv G ((rep:num->A) i))
                     (group_mul G y (rep j)) IN h`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "uq" MATCH_MP_TAC THEN MATCH_MP_TAC IN_SUBGROUP_MUL THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[AND_FORALL_THM] THEN X_GEN_TAC `j:num` THEN
    ASM_CASES_TAC `(j:num) < n` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP lemma) THEN EXPAND_TAC "pm" THEN
    BETA_TAC THEN SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC VSUM_EQ_GENERAL THEN EXISTS_TAC `pm:num->num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!j. j < n /\ (pm:num->num) j = i <=>
          j < n /\
          group_mul G (group_inv G ((rep:num->A) j))
            (group_mul G (group_inv G y) (rep i)) IN h`
     (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `j:num` THEN ASM_CASES_TAC `(j:num) < n` THEN
      ASM_REWRITE_TAC[] THEN EQ_TAC THEN DISCH_TAC THENL
       [SUBGOAL_THEN
         `group_mul G (group_inv G ((rep:num->A) j))
            (group_mul G (group_inv G y) (rep i)) =
          group_inv G (group_mul G (group_inv G (rep i))
            (group_mul G y (rep j)))`
        SUBST1_TAC THENL
         [MATCH_MP_TAC(GROUP_RULE
           `!G (a:A) b y.
              a IN group_carrier G /\ b IN group_carrier G /\
              y IN group_carrier G
              ==> group_mul G (group_inv G a)
                    (group_mul G (group_inv G y) b) =
                  group_inv G (group_mul G (group_inv G b)
                    (group_mul G y a))`) THEN
          ASM_SIMP_TAC[];
          ALL_TAC] THEN
        MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
        USE_THEN "p3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `group_mul G (group_inv G ((rep:num->A) i))
            (group_mul G y (rep j)) =
          group_inv G (group_mul G (group_inv G (rep j))
            (group_mul G (group_inv G y) (rep i)))`
        SUBST1_TAC THENL
         [MATCH_MP_TAC(GROUP_RULE
           `!G (a:A) b y.
              a IN group_carrier G /\ b IN group_carrier G /\
              y IN group_carrier G
              ==> group_mul G (group_inv G b) (group_mul G y a) =
                  group_inv G (group_mul G (group_inv G a)
                    (group_mul G (group_inv G y) b))`) THEN
          ASM_SIMP_TAC[];
          ALL_TAC] THEN
        MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "uq" MATCH_MP_TAC THEN MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `group_mul G x (group_mul G y ((rep:num->A) j)) =
      group_mul G (group_mul G x (rep ((pm:num->num) j)))
        (group_mul G (group_inv G (rep (pm j))) (group_mul G y (rep j)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(GROUP_RULE
       `!G (x:A) y a b.
          x IN group_carrier G /\ y IN group_carrier G /\
          a IN group_carrier G /\ b IN group_carrier G
          ==> group_mul G x (group_mul G y a) =
              group_mul G (group_mul G x b)
                (group_mul G (group_inv G b) (group_mul G y a))`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "inv" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The field of fractions of a discrete valuation ring r in the form         *)
(* fraction_ring r: it is a field in which the image of r is a valuation     *)
(* subring; an element that is not in the image of r has an inverse in the   *)
(* image of the maximal ideal; a nonzero ideal of r contains all multiples   *)
(* of the high powers of an irreducible element.                             *)
(* ------------------------------------------------------------------------- *)

let DVR_FRACTION_RING = prove
 (`!r:A ring.
        DVR r
        ==> field(fraction_ring r) /\
            ring_monomorphism (r,fraction_ring r)
              (ring_fractionate r {a | ring_regular r a}) /\
            valuation_subring (fraction_ring r)
              (IMAGE (ring_fractionate r {a | ring_regular r a})
                     (ring_carrier r))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field_of_fractions (r,fraction_ring r)
      (ring_fractionate r {a:A | ring_regular r a})`
  ASSUME_TAC THENL
   [REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING] THEN
    MATCH_MP_TAC DEDEKIND_IMP_INTEGRAL_DOMAIN THEN
    MATCH_MP_TAC DVR_IMP_DEDEKIND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `fraction_ring (r:A ring)`;
    `ring_fractionate r {a:A | ring_regular r a}`] DVR_FRACTIONS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let DVR_FRACTION_NONINTEGRAL_INV = prove
 (`!(r:A ring) p x.
        DVR r /\ ring_irreducible r p /\
        ring_unit (fraction_ring r) x /\
        ~(x IN IMAGE (ring_fractionate r {a | ring_regular r a})
                     (ring_carrier r))
        ==> ?w. w IN ring_carrier r /\
                ring_inv (fraction_ring r) x =
                ring_fractionate r {a | ring_regular r a} (ring_mul r p w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `r:A ring` DVR_FRACTION_RING) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `frc = ring_fractionate r {a:A | ring_regular r a}` THEN
  REWRITE_TAC[valuation_subring] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`fraction_ring (r:A ring)`; `x:A#A->bool`] FIELD_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A#A->bool`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(ring_unit r (c:A))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~((x:A#A->bool) IN IMAGE (frc:A->A#A->bool) (ring_carrier r))` THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_inv r (c:A)` THEN ASM_SIMP_TAC[RING_INV] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `fraction_ring (r:A ring)`; `frc:A->A#A->bool`]
     RING_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    DISCH_THEN(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_THEN
     `ring_inv (fraction_ring r) (x:A#A->bool) = (frc:A->A#A->bool) c`
     (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_INV_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `c:A`]
    DVR_NONUNIT_DIVISIBLE_IRREDUCIBLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  EXISTS_TAC `w:A` THEN ASM_REWRITE_TAC[]);;

let DVR_IDEAL_CONTAINS_IRREDUCIBLE_POW = prove
 (`!(r:A ring) p j.
        DVR r /\ ring_irreducible r p /\ ring_ideal r j /\ ~(j = {ring_0 r})
        ==> ?e. !m c. e <= m /\ c IN ring_carrier r
                      ==> ring_mul r (ring_pow r p m) c IN j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?a:A. a IN j /\ ~(a = ring_0 r)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] IN_RING_IDEAL_0) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r /\ (p:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
      ASM_SMT_TAC[ring_irreducible]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `a:A`] DVR_IRREDUCIBLE_UNIT_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `e:num` THEN MAP_EVERY X_GEN_TAC [`m:num`; `c:A`] THEN
  REWRITE_TAC[LE_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `d:num` SUBST1_TAC)
    ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_mul r (ring_pow r p (e + d)) c =
    ring_mul r a
      (ring_mul r (ring_inv r u) (ring_mul r (ring_pow r p d) (c:A)))`
  SUBST1_TAC THENL
   [UNDISCH_THEN `a = ring_mul r (ring_pow r p e) (u:A)` SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_POW_ADD] THEN
    MP_TAC(ISPECL [`r:A ring`; `u:A`] RING_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_pow r (p:A) e IN ring_carrier r /\
      ring_pow r p d IN ring_carrier r /\
      ring_inv r (u:A) IN ring_carrier r /\ u IN ring_carrier r`
    MP_TAC THENL
     [ASM_SIMP_TAC[RING_POW; RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    UNDISCH_TAC `(c:A) IN ring_carrier r` THEN
    SPEC_TAC(`ring_inv r (u:A)`,`ui:A`) THEN
    SPEC_TAC(`ring_pow r (p:A) d`,`pd:A`) THEN
    SPEC_TAC(`ring_pow r (p:A) e`,`pe:A`) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; RING_POW; RING_UNIT_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* The completion of a Dedekind domain at a nonzero prime and its field of   *)
(* fractions: the facts that are used below, in one statement.               *)
(* ------------------------------------------------------------------------- *)

let E2_LOCAL_FIELD = prove
 (`!(r:A ring) P.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
        ==> DVR(adic_completion_ring r P) /\
            field(fraction_ring(adic_completion_ring r P)) /\
            ring_monomorphism
             (adic_completion_ring r P,
              fraction_ring(adic_completion_ring r P))
             (ring_fractionate (adic_completion_ring r P)
               {a | ring_regular (adic_completion_ring r P) a}) /\
            IMAGE (ring_fractionate (adic_completion_ring r P)
                    {a | ring_regular (adic_completion_ring r P) a})
                  (ring_carrier(adic_completion_ring r P))
            subring_of fraction_ring(adic_completion_ring r P)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o
    MATCH_MP DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `adic_completion_ring (r:A ring) P` DVR_FRACTION_RING) THEN
  ASM_REWRITE_TAC[valuation_subring] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The powers of an irreducible element of the completion are integral units *)
(* of its field of fractions.                                                *)
(* ------------------------------------------------------------------------- *)

let E2_LOCAL_POW_UNIT = prove
 (`!(r:A ring) P pu e.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        ring_irreducible (adic_completion_ring r P) pu
        ==> ring_unit (fraction_ring(adic_completion_ring r P))
              (ring_fractionate (adic_completion_ring r P)
                {x | ring_regular (adic_completion_ring r P) x}
                (ring_pow (adic_completion_ring r P) pu e)) /\
            ring_fractionate (adic_completion_ring r P)
              {x | ring_regular (adic_completion_ring r P) x}
              (ring_pow (adic_completion_ring r P) pu e) IN
            IMAGE (ring_fractionate (adic_completion_ring r P)
                    {x | ring_regular (adic_completion_ring r P) x})
                  (ring_carrier(adic_completion_ring r P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] E2_LOCAL_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `ov = adic_completion_ring (r:A ring) P` THEN
  ABBREV_TAC
   `frc = ring_fractionate ov {x:num->A->bool | ring_regular ov x}` THEN
  ABBREV_TAC `kv = fraction_ring (ov:(num->A->bool)ring)` THEN
  SUBGOAL_THEN
   `(pu:num->A->bool) IN ring_carrier ov /\ ~(pu = ring_0 ov)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (ov,kv) (frc:(num->A->bool)->e2_lf)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
    MATCH_MP_TAC RING_UNIT_POW THEN ASM_SIMP_TAC[FIELD_UNIT] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET; FUN_IN_IMAGE];
      ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]];
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[RING_POW]]);;

(* ------------------------------------------------------------------------- *)
(* The inverse of the diagonal matrix diag(1,a) (the twin of                 *)
(* RING_MATRIX_INV_MAT2_DIAG).                                               *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_INV_MAT2_DIAG_LOWER = prove
 (`!(R:B ring) a.
        ring_unit R a
        ==> ring_matrix_inv R
              (ring_mat2 (ring_1 R) (ring_0 R) (ring_0 R) a) =
            ring_mat2 (ring_1 R) (ring_0 R) (ring_0 R) (ring_inv R a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier R /\ ring_inv R a IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_MAT2; RING_0; RING_1; RING_MUL_LID;
               RING_MUL_LZERO; RING_SUB_RZERO; RING_NEG_0; RING_MUL_RZERO;
               RING_MUL_RID; RING_MUL_LINV]);;

(* ------------------------------------------------------------------------- *)
(* An upper triangular 2 x 2 matrix with unit diagonal entries is the        *)
(* product of a scalar matrix, a unipotent matrix and a matrix diag(a,1).    *)
(* ------------------------------------------------------------------------- *)

let RING_MAT2_UPPER_FACTORIZATION = prove
 (`!(R:B ring) x11 x12 x22.
        ring_unit R x11 /\ x12 IN ring_carrier R /\ ring_unit R x22
        ==> ring_mat2 x11 x12 (ring_0 R) x22 =
            ring_matrix_mul R (ring_mat2 x22 (ring_0 R) (ring_0 R) x22)
              (ring_matrix_mul R
                (ring_mat2 (ring_1 R) (ring_mul R x12 (ring_inv R x22))
                           (ring_0 R) (ring_1 R))
                (ring_mat2 (ring_mul R x11 (ring_inv R x22))
                           (ring_0 R) (ring_0 R) (ring_1 R)))`,
  let rt =
    MP_TAC(ISPECL [`R:B ring`; `x22:B`] RING_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(x11:B) IN ring_carrier R`; `(x12:B) IN ring_carrier R`;
      `(x22:B) IN ring_carrier R`; `ring_inv R (x22:B) IN ring_carrier R`] THEN
    SPEC_TAC(`ring_inv R (x22:B)`,`w:B`) THEN E2_RING_TAC in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(x11:B) IN ring_carrier R /\ x22 IN ring_carrier R /\
    ring_inv R x22 IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV]; ALL_TAC] THEN
  REPLICATE_TAC 2
   (ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL;
                 RING_MUL_LID; RING_MUL_RID; RING_MUL_LZERO; RING_MUL_RZERO;
                 RING_ADD_LZERO; RING_ADD_RZERO]) THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN rt);;

(* ------------------------------------------------------------------------- *)
(* A finite sum of complex numbers each of which is w or 0 is a multiple     *)
(* c * w with c a natural number, c >= 1 if the value w occurs; so it is not *)
(* 0 if w is not 0 and occurs.                                               *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_VSUM_TWO_VALUES = prove
 (`!(f:num->complex) w n.
        (!j. j < n ==> f j = w \/ f j = Cx(&0))
        ==> ?c. vsum {j | j < n} f = Cx(&c) * w /\
                ((?j. j < n /\ f j = w) ==> 1 <= c)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `0` THEN
    REWRITE_TAC[LT; EMPTY_GSPEC; VSUM_CLAUSES; COMPLEX_MUL_LZERO;
                COMPLEX_VEC_0];
    ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[LT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `{j | j < SUC n} = n INSERT {j | j < n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM; LT]; ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  ASM_REWRITE_TAC[LT] THEN
  ASM_CASES_TAC `(f:num->complex) n = w` THENL
   [EXISTS_TAC `c + 1` THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_ADD; CX_ADD] THEN
    CONJ_TAC THENL [CONV_TAC COMPLEX_RING; DISCH_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `c:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[LT] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_ADD_LID] THEN
  STRIP_TAC THEN ASM_SMT_TAC[]);;

let COMPLEX_VSUM_TWO_VALUES_NONZERO = prove
 (`!(f:num->complex) w n j0.
        (!j. j < n ==> f j = w \/ f j = Cx(&0)) /\
        j0 < n /\ f j0 = w /\ ~(w = Cx(&0))
        ==> ~(vsum {j | j < n} f = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:num->complex`; `w:complex`; `n:num`]
    COMPLEX_VSUM_TWO_VALUES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`
   (CONJUNCTS_THEN2 (MP_TAC o SYM) MP_TAC)) THEN
  ANTS_TAC THENL
   [EXISTS_TAC `j0:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; REAL_OF_NUM_EQ] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A measurable complex function that is bounded on a set of finite measure  *)
(* is square integrable on it.                                               *)
(* ------------------------------------------------------------------------- *)

let MEASURE_LP_2_RESTRICT_BOUNDED = prove
 (`!(m:A measure_space) d (f:A->complex) bd.
        d IN measure_finite m /\ measure_measurable m f /\
        measure_measurable m (lift o (\x. norm(f x) pow 2)) /\
        (!x. x IN d ==> norm(f x) <= bd)
        ==> f IN measure_lp (restrict_measure m d) (&2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MEASURE_FINITE_IMP_SETS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RESTRICT_MEASURE) THEN
  REWRITE_TAC[IN_MEASURE_LP_2_COMPLEX] THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_RESTRICT_MEASURE] THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_BOUNDED THEN
  EXISTS_TAC `(bd:real) pow 2` THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_RESTRICT_MEASURE; IN_ELIM_THM;
               SUBSET_REFL] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_ABS_POW; REAL_ABS_NORM] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[NORM_POS_LE]);;

(* ========================================================================= *)
(* The calculus of the local components of an adelic matrix (with the        *)
(* lemmas GPSD_LOCAL_AT_* of FLT/cbd_gps_domain.ml and STF_* of              *)
(* FLT/cbd_stf_testfn.ml).                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The splice of 0 with 0 and of 1 with 1 (the local lemmas lemma_splice0,   *)
(* lemma_splice1 of FLT/adelicgl2.ml, with their proofs).                    *)
(* ------------------------------------------------------------------------- *)

let E2_SPLICE_0 = prove
 (`!(r:A ring) (P:A->bool).
        finite_adele_splice r P (ring_0 (finite_adele_ring r))
          (ring_0 (fraction_ring(adic_completion_ring r P))) =
        ring_0 (finite_adele_ring r)`,
  REPEAT GEN_TAC THEN
  MP_TAC(INST_TYPE [`:2`,`:N`] (SPECL [`r:A ring`; `P:A->bool`]
    ADELICGL2_LGE_1)) THEN
  DISCH_THEN(MP_TAC o AP_TERM `\m:e2_fa^2^2. m$1$2`) THEN
  SIMP_TAC[local_gl_embedding; ring_matrix_1; LAMBDA_BETA; DIMINDEX_2;
           ARITH]);;

let E2_SPLICE_1 = prove
 (`!(r:A ring) (P:A->bool).
        finite_adele_splice r P (ring_1 (finite_adele_ring r))
          (ring_1 (fraction_ring(adic_completion_ring r P))) =
        ring_1 (finite_adele_ring r)`,
  REPEAT GEN_TAC THEN
  MP_TAC(INST_TYPE [`:2`,`:N`] (SPECL [`r:A ring`; `P:A->bool`]
    ADELICGL2_LGE_1)) THEN
  DISCH_THEN(MP_TAC o AP_TERM `\m:e2_fa^2^2. m$1$1`) THEN
  SIMP_TAC[local_gl_embedding; ring_matrix_1; LAMBDA_BETA; DIMINDEX_2;
           ARITH]);;

(* ------------------------------------------------------------------------- *)
(* local_at k p is a group homomorphism from GL2 of the adeles to GL2 of the *)
(* completion at a nonzero prime p.                                          *)
(* ------------------------------------------------------------------------- *)

let E2_LOCAL_AT_HOMOMORPHISM = prove
 (`!(k:A ring) p.
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> group_homomorphism
             (general_linear_group(adele_ring k),
              general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
             (local_at k p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `local_at (k:A ring) p = ring_matrix_map (\z:e2_ad. SND z p)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; local_at; ring_matrix_map]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
  SUBGOAL_THEN `(\z:e2_ad. SND z p) = (\x:e2_fa. x p) o SND`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `finite_adele_ring(ring_of_integers (k:A ring))` THEN
  REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND] THEN
  MATCH_MP_TAC ADELICGL2_RING_HOMOMORPHISM_EVAL THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

let E2_LOCAL_AT_CLAUSES = prove
 (`!(k:A ring) p.
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> (!x. x IN group_carrier(general_linear_group(adele_ring k))
                 ==> local_at k p x IN
                     group_carrier(general_linear_group
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) p)))) /\
            local_at k p (ring_matrix_1 (adele_ring k)) =
            ring_matrix_1
             (fraction_ring(adic_completion_ring (ring_of_integers k) p)) /\
            (!x. x IN group_carrier(general_linear_group(adele_ring k))
                 ==> local_at k p (ring_matrix_inv (adele_ring k) x) =
                     ring_matrix_inv
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) p))
                      (local_at k p x)) /\
            (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                   y IN group_carrier(general_linear_group(adele_ring k))
                   ==> local_at k p (ring_matrix_mul (adele_ring k) x y) =
                       ring_matrix_mul
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) p))
                        (local_at k p x) (local_at k p y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP E2_LOCAL_AT_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The embedding of GL2 of the completion at v into GL2 of the adeles, in    *)
(* the form with ring_matrix_mul (GPSD_EMBED_HOMOMORPHISM unfolded).         *)
(* ------------------------------------------------------------------------- *)

let E2_EMBED_CLAUSES = prove
 (`!(k:A ring) v.
        (!m:e2_lf^2^2.
            m IN group_carrier(general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) v)))
            ==> finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) v m) IN
                group_carrier(general_linear_group(adele_ring k))) /\
        finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) v
            (ring_matrix_1
              (fraction_ring(adic_completion_ring (ring_of_integers k) v))
             :e2_lf^2^2)) =
        ring_matrix_1 (adele_ring k) /\
        (!m:e2_lf^2^2.
            m IN group_carrier(general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) v)))
            ==> finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) v
                    (ring_matrix_inv
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) v)) m)) =
                ring_matrix_inv (adele_ring k)
                  (finite_gl_embedding k
                    (local_gl_embedding (ring_of_integers k) v m))) /\
        (!(m1:e2_lf^2^2) m2.
            m1 IN group_carrier(general_linear_group
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) v))) /\
            m2 IN group_carrier(general_linear_group
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) v)))
            ==> finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) v
                    (ring_matrix_mul
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) v))
                      m1 m2)) =
                ring_matrix_mul (adele_ring k)
                  (finite_gl_embedding k
                    (local_gl_embedding (ring_of_integers k) v m1))
                  (finite_gl_embedding k
                    (local_gl_embedding (ring_of_integers k) v m2)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] GPSD_EMBED_HOMOMORPHISM) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP]);;

let E2_EMBED_IN = GEN_ALL(CONJUNCT1(SPEC_ALL E2_EMBED_CLAUSES));;

let E2_EMBED_MUL = GEN_ALL(el 3 (CONJUNCTS(SPEC_ALL E2_EMBED_CLAUSES)));;

let E2_EMBED_MUL_SYM =
  GEN_ALL(GSYM(el 3 (CONJUNCTS(SPEC_ALL E2_EMBED_CLAUSES))));;

let E2_EMBED_ID = GEN_ALL(el 1 (CONJUNCTS(SPEC_ALL E2_EMBED_CLAUSES)));;

(* ------------------------------------------------------------------------- *)
(* Moving a factor through a product in a general linear group: if d * n =   *)
(* m * d and x commutes with m, then (x * d) * n = m * (x * d).              *)
(* ------------------------------------------------------------------------- *)

let E2_GL_SHUFFLE = prove
 (`!(r:B ring) (x:B^N^N) d n m.
        x IN group_carrier(general_linear_group r) /\
        d IN group_carrier(general_linear_group r) /\
        n IN group_carrier(general_linear_group r) /\
        m IN group_carrier(general_linear_group r) /\
        ring_matrix_mul r d n = ring_matrix_mul r m d /\
        ring_matrix_mul r x m = ring_matrix_mul r m x
        ==> ring_matrix_mul r (ring_matrix_mul r x d) n =
            ring_matrix_mul r m (ring_matrix_mul r x d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:B ring`; `x:B^N^N`; `d:B^N^N`; `n:B^N^N`]
    GENERAL_LINEAR_GROUP_MUL_ASSOC) THEN
  MP_TAC(ISPECL [`r:B ring`; `x:B^N^N`; `m:B^N^N`; `d:B^N^N`]
    GENERAL_LINEAR_GROUP_MUL_ASSOC) THEN
  MP_TAC(ISPECL [`r:B ring`; `m:B^N^N`; `x:B^N^N`; `d:B^N^N`]
    GENERAL_LINEAR_GROUP_MUL_ASSOC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* If x commutes with a and with b, then x * (a * (b * d)) =                 *)
(* a * (b * (x * d)).                                                        *)

let E2_GL_SHUFFLE_LEFT = prove
 (`!(r:B ring) (x:B^N^N) a b d.
        x IN group_carrier(general_linear_group r) /\
        a IN group_carrier(general_linear_group r) /\
        b IN group_carrier(general_linear_group r) /\
        d IN group_carrier(general_linear_group r) /\
        ring_matrix_mul r x a = ring_matrix_mul r a x /\
        ring_matrix_mul r x b = ring_matrix_mul r b x
        ==> ring_matrix_mul r x (ring_matrix_mul r a (ring_matrix_mul r b d)) =
            ring_matrix_mul r a (ring_matrix_mul r b (ring_matrix_mul r x d))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul r (b:B^N^N) (d:B^N^N) IN
    group_carrier(general_linear_group r)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:B ring`; `x:B^N^N`; `a:B^N^N`;
                 `ring_matrix_mul r (b:B^N^N) (d:B^N^N)`]
    GENERAL_LINEAR_GROUP_MUL_ASSOC) THEN
  MP_TAC(ISPECL [`r:B ring`; `a:B^N^N`; `x:B^N^N`;
                 `ring_matrix_mul r (b:B^N^N) (d:B^N^N)`]
    GENERAL_LINEAR_GROUP_MUL_ASSOC) THEN
  MP_TAC(ISPECL [`r:B ring`; `x:B^N^N`; `b:B^N^N`; `d:B^N^N`]
    GENERAL_LINEAR_GROUP_MUL_ASSOC) THEN
  MP_TAC(ISPECL [`r:B ring`; `b:B^N^N`; `x:B^N^N`; `d:B^N^N`]
    GENERAL_LINEAR_GROUP_MUL_ASSOC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Peeling: an adelic matrix is the product of a matrix that is trivial at v *)
(* with the embedded component at v; the other components and the            *)
(* membership in the finite adelic group are not changed.                    *)
(* ------------------------------------------------------------------------- *)

let E2_PEEL = prove
 (`!(k:A ring) v (gx:e2_ad^2^2).
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> ?y. y IN group_carrier(general_linear_group(adele_ring k)) /\
                local_at k v y =
                ring_matrix_1
                 (fraction_ring
                   (adic_completion_ring (ring_of_integers k) v)) /\
                gx = ring_matrix_mul (adele_ring k) y
                      (finite_gl_embedding k
                        (local_gl_embedding (ring_of_integers k) v
                          (local_at k v gx))) /\
                (!p. prime_ideal (ring_of_integers k) p /\
                     ~(p = {ring_0 k}) /\ ~(p = v)
                     ==> local_at k p y = local_at k p gx) /\
                (gx IN finite_adelic_gl_subgroup k
                 ==> y IN finite_adelic_gl_subgroup k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] E2_LOCAL_AT_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `x = local_at (k:A ring) v gx` THEN
  SUBGOAL_THEN
   `(x:e2_lf^2^2) IN
    group_carrier(general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `ex = finite_gl_embedding (k:A ring)
           (local_gl_embedding (ring_of_integers k) v (x:e2_lf^2^2))` THEN
  SUBGOAL_THEN
   `(ex:e2_ad^2^2) IN group_carrier(general_linear_group(adele_ring k)) /\
    ex IN finite_adelic_gl_subgroup (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ex" THEN MATCH_MP_TAC ADELICGL2_FGE_LGE_GL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `local_at (k:A ring) v (ex:e2_ad^2^2) = x` ASSUME_TAC THENL
   [EXPAND_TAC "ex" THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `v:A->bool`; `x:e2_lf^2^2`]
      GPSD_LOCAL_AT_EMBED) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_inv (adele_ring (k:A ring)) (ex:e2_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GPSD_GL_INV]; ALL_TAC] THEN
  EXISTS_TAC
   `ring_matrix_mul (adele_ring (k:A ring)) (gx:e2_ad^2^2)
      (ring_matrix_inv (adele_ring k) (ex:e2_ad^2^2))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GPSD_GL_MUL];
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(e2_gl_rule
     `!G (x:A). x IN group_carrier G
                ==> group_mul G x (group_inv G x) = group_id G`) THEN
    ASM_REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(e2_gl_rule
     `!G (x:A) y.
         x IN group_carrier G /\ y IN group_carrier G
         ==> group_mul G (group_mul G x (group_inv G y)) y = x`) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] E2_LOCAL_AT_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `local_at (k:A ring) p (ex:e2_ad^2^2) =
      ring_matrix_1
       (fraction_ring(adic_completion_ring (ring_of_integers k) p))`
    SUBST1_TAC THENL
     [EXPAND_TAC "ex" THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `p:A->bool`; `x:e2_lf^2^2`]
        GPSD_LOCAL_AT_EMBED) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    MATCH_MP_TAC(e2_gl_rule
     `!G (x:A). x IN group_carrier G
                ==> group_mul G x (group_inv G (group_id G)) = x`) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN
    MP_TAC(INST_TYPE [`:2`,`:N`]
     (ISPEC `k:A ring` FINITE_ADELIC_GL_SUBGROUP)) THEN
    REWRITE_TAC[subgroup_of; CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An adelic matrix with trivial component at v commutes with the embedded   *)
(* matrices at v (GPSD_LOCAL_TRIVIAL_COMMUTES of FLT/cbd_gps_domain.ml       *)
(* without its hypothesis on the infinite part; the proof is adapted).       *)
(* ------------------------------------------------------------------------- *)

let E2_LOCAL_TRIVIAL_COMMUTES = prove
 (`!(k:A ring) v (y:e2_ad^2^2) (m:e2_lf^2^2).
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        y IN group_carrier(general_linear_group(adele_ring k)) /\
        local_at k v y =
        ring_matrix_1
         (fraction_ring(adic_completion_ring (ring_of_integers k) v)) /\
        m IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
        ==> ring_matrix_mul (adele_ring k) y
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) v m)) =
            ring_matrix_mul (adele_ring k)
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) v m)) y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GPSD_LOCAL_AT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:e2_ad^2^2`] GPSD_SND_RING_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:e2_lf^2^2`]
    ADELICGL2_FGE_LGE_GL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP GPSD_SND_RING_MATRIX o
    CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring (k:A ring))
      (ring_matrix_map FST (y:e2_ad^2^2))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_homomorphism
       (general_linear_group(adele_ring (k:A ring)),
        general_linear_group(infinite_adele_ring k))
       (ring_matrix_map FST:e2_ad^2^2->((A->complex)->complex)^2^2)`
    MP_TAC THENL
     [REWRITE_TAC[adele_ring] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
      REWRITE_TAC[RING_HOMOMORPHISM_FST];
      ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `y:e2_ad^2^2` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [RING_MATRIX_MAP_FST_SND_EQ] THEN
  ASM_SIMP_TAC[ADELICGL2_FST_SND_MATRIX] THEN
  REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_MUL_RID];
    MATCH_MP_TAC FINITE_ADELE_MATRIX_LOCAL_COMM THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    UNDISCH_TAC
     `(m:e2_lf^2^2) IN
      group_carrier(general_linear_group
       (fraction_ring
         (adic_completion_ring (ring_of_integers (k:A ring)) v)))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The embedded local unipotent matrix as a unipotent matrix over the adele  *)
(* ring (the form of RS_WHITTAKER_UNIPOTENT), and its upper right entry.     *)
(* ------------------------------------------------------------------------- *)

let E2_EMBED_UNIPOTENT = prove
 (`!(k:A ring) v (b:e2_lf).
        finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) v
           (ring_mat2
             (ring_1(fraction_ring
                      (adic_completion_ring (ring_of_integers k) v)))
             b
             (ring_0(fraction_ring
                      (adic_completion_ring (ring_of_integers k) v)))
             (ring_1(fraction_ring
                      (adic_completion_ring (ring_of_integers k) v))))) =
        ring_mat2 (ring_1(adele_ring k))
                  (ring_0(infinite_adele_ring k),
                   finite_adele_splice (ring_of_integers k) v
                     (ring_0(finite_adele_ring(ring_of_integers k))) b)
                  (ring_0(adele_ring k)) (ring_1(adele_ring k))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; RING_MAT2_COMPONENT] THEN
  SIMP_TAC[finite_gl_embedding; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[ADELICGL2_LGE_MAT2_ENTRIES; RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[E2_SPLICE_0; E2_SPLICE_1; adele_ring; PROD_RING]);;

let E2_EMBED_UNIPOTENT_IN = prove
 (`!(k:A ring) v (b:e2_lf).
        b IN ring_carrier(fraction_ring
              (adic_completion_ring (ring_of_integers k) v))
        ==> ring_mat2
             (ring_1(fraction_ring
                      (adic_completion_ring (ring_of_integers k) v)))
             b
             (ring_0(fraction_ring
                      (adic_completion_ring (ring_of_integers k) v)))
             (ring_1(fraction_ring
                      (adic_completion_ring (ring_of_integers k) v))) IN
            group_carrier(general_linear_group
              (fraction_ring
                (adic_completion_ring (ring_of_integers k) v))) /\
            (ring_0(infinite_adele_ring k),
             finite_adele_splice (ring_of_integers k) v
               (ring_0(finite_adele_ring(ring_of_integers k))) b) IN
            ring_carrier(adele_ring k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1];
    DISCH_THEN(MP_TAC o MATCH_MP
     (CONJUNCT1(ISPECL [`k:A ring`; `v:A->bool`] E2_EMBED_CLAUSES))) THEN
    REWRITE_TAC[E2_EMBED_UNIPOTENT; IN_GENERAL_LINEAR_GROUP_MAT2_UPPER] THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The embedded local scalar matrix as a scalar matrix over the adele ring   *)
(* (the form of RS_WHITTAKER_CENTRE); its entry is an idele.                 *)
(* ------------------------------------------------------------------------- *)

let E2_EMBED_SCALAR = prove
 (`!(k:A ring) v (t:e2_lf).
        finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) v
           (ring_mat2 t
             (ring_0(fraction_ring
                      (adic_completion_ring (ring_of_integers k) v)))
             (ring_0(fraction_ring
                      (adic_completion_ring (ring_of_integers k) v)))
             t)) =
        ring_mat2
         (ring_1(infinite_adele_ring k),
          finite_adele_splice (ring_of_integers k) v
            (ring_1(finite_adele_ring(ring_of_integers k))) t)
         (ring_0(adele_ring k)) (ring_0(adele_ring k))
         (ring_1(infinite_adele_ring k),
          finite_adele_splice (ring_of_integers k) v
            (ring_1(finite_adele_ring(ring_of_integers k))) t)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; RING_MAT2_COMPONENT] THEN
  SIMP_TAC[finite_gl_embedding; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[ADELICGL2_LGE_MAT2_ENTRIES; RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[E2_SPLICE_0; E2_SPLICE_1; adele_ring; PROD_RING]);;

let E2_EMBED_SCALAR_IN = prove
 (`!(k:A ring) v (t:e2_lf).
        ring_unit (fraction_ring
          (adic_completion_ring (ring_of_integers k) v)) t
        ==> ring_mat2 t
             (ring_0(fraction_ring
                      (adic_completion_ring (ring_of_integers k) v)))
             (ring_0(fraction_ring
                      (adic_completion_ring (ring_of_integers k) v)))
             t IN
            group_carrier(general_linear_group
              (fraction_ring
                (adic_completion_ring (ring_of_integers k) v))) /\
            ring_unit (adele_ring k)
             (ring_1(infinite_adele_ring k),
              finite_adele_splice (ring_of_integers k) v
                (ring_1(finite_adele_ring(ring_of_integers k))) t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0];
    DISCH_THEN(MP_TAC o MATCH_MP
     (CONJUNCT1(ISPECL [`k:A ring`; `v:A->bool`] E2_EMBED_CLAUSES))) THEN
    REWRITE_TAC[E2_EMBED_SCALAR; IN_GENERAL_LINEAR_GROUP_MAT2_UPPER] THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A point gx whose component at v is diag(a,1): an embedded unipotent       *)
(* matrix n(b) at v moves from the right of gx to its left as n(a * b).      *)
(* ------------------------------------------------------------------------- *)

let E2_POINT_UNIPOTENT = prove
 (`!(k:A ring) v (gx:e2_ad^2^2) (a:e2_lf) b.
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_unit (fraction_ring
          (adic_completion_ring (ring_of_integers k) v)) a /\
        b IN ring_carrier(fraction_ring
              (adic_completion_ring (ring_of_integers k) v)) /\
        local_at k v gx =
        ring_mat2 a
         (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) v)))
         (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) v)))
         (ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) v)))
        ==> ring_matrix_mul (adele_ring k) gx
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) v
                 (ring_mat2
                   (ring_1(fraction_ring
                     (adic_completion_ring (ring_of_integers k) v)))
                   b
                   (ring_0(fraction_ring
                     (adic_completion_ring (ring_of_integers k) v)))
                   (ring_1(fraction_ring
                     (adic_completion_ring (ring_of_integers k) v)))))) =
            ring_matrix_mul (adele_ring k)
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) v
                 (ring_mat2
                   (ring_1(fraction_ring
                     (adic_completion_ring (ring_of_integers k) v)))
                   (ring_mul (fraction_ring
                     (adic_completion_ring (ring_of_integers k) v)) a b)
                   (ring_0(fraction_ring
                     (adic_completion_ring (ring_of_integers k) v)))
                   (ring_1(fraction_ring
                     (adic_completion_ring (ring_of_integers k) v))))))
             gx`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `gx:e2_ad^2^2`] E2_PEEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:e2_ad^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (SUBST1_TAC o CONJUNCT1)))) THEN
  MATCH_MP_TAC E2_GL_SHUFFLE THEN
  ASM_SIMP_TAC[E2_EMBED_IN; E2_EMBED_MUL_SYM;
               IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1; RING_0;
               RING_MUL; RING_UNIT_IN_CARRIER] THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_MAT2_DIAG_UNIPOTENT_COMMUTE THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    MATCH_MP_TAC E2_LOCAL_TRIVIAL_COMMUTES THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1;
                 RING_MUL; RING_UNIT_IN_CARRIER]]);;

(* ========================================================================= *)
(* The level one group and the principal level at a prime: local             *)
(* descriptions (local_level_one of FLT/adelicgl2.ml).                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The component at v of a level one matrix over the finite adeles is a      *)
(* level one matrix again (after embedding).                                 *)
(* ------------------------------------------------------------------------- *)

let E2_LEVEL_ONE_MATRIX_LOCAL = prove
 (`!(k:A ring) N v (b:e2_fa^2^2).
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        finite_level_one_matrix (ring_of_integers k) N b
        ==> finite_level_one_matrix (ring_of_integers k) N
              (local_gl_embedding (ring_of_integers k) v
                (ring_matrix_map (\x. x v) b))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(v = {ring_0(ring_of_integers (k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  ASM_SIMP_TAC[LOCAL_GL_EMBEDDING_LEVEL_MATRIX] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [finite_level_one_matrix]) THEN
  REWRITE_TAC[finite_level_zero_matrix] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(b:e2_fa^2^2)$2$2 IN
    ring_carrier(finite_adele_ring(ring_of_integers (k:A ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `ring_of_integers (k:A ring)`
      INTEGRAL_FINITE_ADELES_SUBRING) THEN
    REWRITE_TAC[subring_of; SUBSET] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
    ASM_REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT;
                    IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `v:A->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC
     `(b:e2_fa^2^2)$2$1 IN
      finite_adele_ideal_ball (ring_of_integers (k:A ring)) N` THEN
    REWRITE_TAC[finite_adele_ideal_ball; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `v:A->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC
     `ring_sub (finite_adele_ring(ring_of_integers (k:A ring)))
        ((b:e2_fa^2^2)$2$2)
        (ring_1 (finite_adele_ring(ring_of_integers k))) IN
      finite_adele_ideal_ball (ring_of_integers k) N` THEN
    REWRITE_TAC[finite_adele_ideal_ball; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `v:A->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
      ADELICGL2_RING_HOMOMORPHISM_EVAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB th);
                   BETA_RULE(MATCH_MP RING_HOMOMORPHISM_1 th); RING_1])]);;

(* ------------------------------------------------------------------------- *)
(* The component at v of an element of the level one group lies in the       *)
(* local level one group.                                                    *)
(* ------------------------------------------------------------------------- *)

let E2_LEVEL_ONE_LOCAL = prove
 (`!(k:A ring) N v (y:e2_ad^2^2).
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        y IN adelic_level_one k N
        ==> local_at k v y IN local_level_one (ring_of_integers k) v N`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[adelic_level_one; IN_ELIM_THM; finite_level_one] THEN
  SUBGOAL_THEN
   `((lambda i j. SND((y:e2_ad^2^2)$i$j)):e2_fa^2^2) = ring_matrix_map SND y`
  SUBST1_TAC THENL [REWRITE_TAC[ring_matrix_map]; ALL_TAC] THEN
  STRIP_TAC THEN
  REWRITE_TAC[IN_LOCAL_LEVEL_ONE; GPSD_LOCAL_AT] THEN
  ABBREV_TAC `b:e2_fa^2^2 = ring_matrix_map SND (y:e2_ad^2^2)` THEN
  SUBGOAL_THEN
   `group_homomorphism
     (general_linear_group(finite_adele_ring(ring_of_integers (k:A ring))),
      general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
     (ring_matrix_map (\x:e2_fa. x v):e2_fa^2^2->e2_lf^2^2)`
  MP_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    MATCH_MP_TAC ADELICGL2_RING_HOMOMORPHISM_EVAL THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
              CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `b:e2_fa^2^2`)
   (MP_TAC o SPEC `b:e2_fa^2^2` o CONJUNCT1 o CONJUNCT2)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC E2_LEVEL_ONE_MATRIX_LOCAL THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An embedded local matrix lies in the principal level as soon as it and    *)
(* its conjugate by the swap matrix lie in the local level one group.        *)
(* ------------------------------------------------------------------------- *)

let E2_EMBED_PRINCIPAL = prove
 (`!(k:A ring) N v (m:e2_lf^2^2).
        m IN local_level_one (ring_of_integers k) v N /\
        ring_matrix_mul
         (fraction_ring(adic_completion_ring (ring_of_integers k) v))
         (ring_matrix_mul
           (fraction_ring(adic_completion_ring (ring_of_integers k) v))
           (lambda i j.
              if i = j
              then ring_0 (fraction_ring(adic_completion_ring
                            (ring_of_integers k) v))
              else ring_1 (fraction_ring(adic_completion_ring
                            (ring_of_integers k) v)))
           m)
         (lambda i j.
            if i = j
            then ring_0 (fraction_ring(adic_completion_ring
                          (ring_of_integers k) v))
            else ring_1 (fraction_ring(adic_completion_ring
                          (ring_of_integers k) v))) IN
        local_level_one (ring_of_integers k) v N
        ==> finite_gl_embedding k
              (local_gl_embedding (ring_of_integers k) v m) IN
            adelic_principal_level k N INTER finite_adelic_gl_subgroup k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[local_level_one; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  REWRITE_TAC[IN_INTER; adelic_principal_level; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL] THEN
  ASM_REWRITE_TAC[FINITE_GL_EMBEDDING_ADELIC_LEVEL] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:e2_lf^2^2`]
    FINITE_GL_EMBEDDING_LOCAL_SWAP_CONJ) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `(m:e2_lf^2^2) IN
      group_carrier(general_linear_group
       (fraction_ring
         (adic_completion_ring (ring_of_integers (k:A ring)) v)))` THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; ring_matrix; DIMINDEX_2] THEN
    SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[FINITE_GL_EMBEDDING_ADELIC_LEVEL]]);;

(* ------------------------------------------------------------------------- *)
(* A local matrix of determinant 1 with integral entries that is congruent   *)
(* to 1 modulo the ideal generated by N lies, embedded, in the principal     *)
(* level of N.                                                               *)
(* ------------------------------------------------------------------------- *)

let E2_EMBED_PRINCIPAL_SL = prove
 (`!(k:A ring) N v (a:e2_lf) b c d.
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k}) /\
        a IN IMAGE (ring_fractionate
                     (adic_completion_ring (ring_of_integers k) v)
                     {x | ring_regular
                           (adic_completion_ring (ring_of_integers k) v) x})
                   (ring_carrier
                     (adic_completion_ring (ring_of_integers k) v)) /\
        d IN IMAGE (ring_fractionate
                     (adic_completion_ring (ring_of_integers k) v)
                     {x | ring_regular
                           (adic_completion_ring (ring_of_integers k) v) x})
                   (ring_carrier
                     (adic_completion_ring (ring_of_integers k) v)) /\
        ring_sub (fraction_ring(adic_completion_ring (ring_of_integers k) v))
          (ring_mul
            (fraction_ring(adic_completion_ring (ring_of_integers k) v)) a d)
          (ring_mul
            (fraction_ring(adic_completion_ring (ring_of_integers k) v)) b c) =
        ring_1 (fraction_ring(adic_completion_ring (ring_of_integers k) v)) /\
        ring_sub (fraction_ring(adic_completion_ring (ring_of_integers k) v))
          a (ring_1 (fraction_ring
                      (adic_completion_ring (ring_of_integers k) v))) IN
        IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers k) v)
                {x | ring_regular
                      (adic_completion_ring (ring_of_integers k) v) x})
              (ideal_generated (adic_completion_ring (ring_of_integers k) v)
                (IMAGE (adic_completion_ring_map (ring_of_integers k) v) N)) /\
        b IN
        IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers k) v)
                {x | ring_regular
                      (adic_completion_ring (ring_of_integers k) v) x})
              (ideal_generated (adic_completion_ring (ring_of_integers k) v)
                (IMAGE (adic_completion_ring_map (ring_of_integers k) v) N)) /\
        c IN
        IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers k) v)
                {x | ring_regular
                      (adic_completion_ring (ring_of_integers k) v) x})
              (ideal_generated (adic_completion_ring (ring_of_integers k) v)
                (IMAGE (adic_completion_ring_map (ring_of_integers k) v) N)) /\
        ring_sub (fraction_ring(adic_completion_ring (ring_of_integers k) v))
          d (ring_1 (fraction_ring
                      (adic_completion_ring (ring_of_integers k) v))) IN
        IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers k) v)
                {x | ring_regular
                      (adic_completion_ring (ring_of_integers k) v) x})
              (ideal_generated (adic_completion_ring (ring_of_integers k) v)
                (IMAGE (adic_completion_ring_map (ring_of_integers k) v) N))
        ==> finite_gl_embedding k
              (local_gl_embedding (ring_of_integers k) v
                (ring_mat2 a b c d)) IN
            adelic_principal_level k N INTER finite_adelic_gl_subgroup k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
    E2_LOCAL_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `N:A->bool`; `v:A->bool`]
    ADELICGL2_BALL_COMPONENTS) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(v = {ring_0(ring_of_integers (k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  ABBREV_TAC
   `kv = fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)`
  THEN
  ABBREV_TAC
   `o1 = IMAGE (ring_fractionate
                 (adic_completion_ring (ring_of_integers (k:A ring)) v)
                 {x | ring_regular
                       (adic_completion_ring (ring_of_integers k) v) x})
               (ring_carrier(adic_completion_ring (ring_of_integers k) v))`
  THEN
  ABBREV_TAC
   `i1 = IMAGE (ring_fractionate
                 (adic_completion_ring (ring_of_integers (k:A ring)) v)
                 {x | ring_regular
                       (adic_completion_ring (ring_of_integers k) v) x})
               (ideal_generated (adic_completion_ring (ring_of_integers k) v)
                 (IMAGE (adic_completion_ring_map (ring_of_integers k) v)
                        (N:A->bool)))` THEN
  SUBGOAL_THEN `(b:e2_lf) IN o1 /\ (c:e2_lf) IN o1` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:e2_lf. x IN o1 ==> x IN ring_carrier kv` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub kv (ring_mul kv d a) (ring_mul kv c b) = ring_1 kv:e2_lf`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul kv d a = ring_mul kv a (d:e2_lf) /\
      ring_mul kv c b = ring_mul kv b (c:e2_lf)`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC E2_EMBED_PRINCIPAL THEN
  ASM_SIMP_TAC[RING_MATRIX_SWAP_CONJ_MAT2] THEN
  REWRITE_TAC[IN_LOCAL_LEVEL_ONE] THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_MAT2_DET_1;
               LOCAL_GL_EMBEDDING_LEVEL_MATRIX] THEN
  REWRITE_TAC[FORALL_1_2_2; RING_MAT2_COMPONENT] THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_UNIT_1; IN_SUBRING_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The embedded diagonal matrix diag(u,1) of a local unit u that is          *)
(* congruent to 1 modulo the ideal generated by N lies in the principal      *)
(* level of N.                                                               *)
(* ------------------------------------------------------------------------- *)

let E2_EMBED_PRINCIPAL_DIAG = prove
 (`!(k:A ring) N v (u:e2_lf).
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k}) /\
        ring_unit (fraction_ring
          (adic_completion_ring (ring_of_integers k) v)) u /\
        u IN IMAGE (ring_fractionate
                     (adic_completion_ring (ring_of_integers k) v)
                     {x | ring_regular
                           (adic_completion_ring (ring_of_integers k) v) x})
                   (ring_carrier
                     (adic_completion_ring (ring_of_integers k) v)) /\
        ring_inv (fraction_ring
          (adic_completion_ring (ring_of_integers k) v)) u IN
        IMAGE (ring_fractionate
                (adic_completion_ring (ring_of_integers k) v)
                {x | ring_regular
                      (adic_completion_ring (ring_of_integers k) v) x})
              (ring_carrier(adic_completion_ring (ring_of_integers k) v)) /\
        ring_sub (fraction_ring(adic_completion_ring (ring_of_integers k) v))
          u (ring_1 (fraction_ring
                      (adic_completion_ring (ring_of_integers k) v))) IN
        IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers k) v)
                {x | ring_regular
                      (adic_completion_ring (ring_of_integers k) v) x})
              (ideal_generated (adic_completion_ring (ring_of_integers k) v)
                (IMAGE (adic_completion_ring_map (ring_of_integers k) v) N))
        ==> finite_gl_embedding k
              (local_gl_embedding (ring_of_integers k) v
                (ring_mat2 u
                  (ring_0 (fraction_ring
                    (adic_completion_ring (ring_of_integers k) v)))
                  (ring_0 (fraction_ring
                    (adic_completion_ring (ring_of_integers k) v)))
                  (ring_1 (fraction_ring
                    (adic_completion_ring (ring_of_integers k) v))))) IN
            adelic_principal_level k N INTER finite_adelic_gl_subgroup k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
    E2_LOCAL_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `N:A->bool`; `v:A->bool`]
    ADELICGL2_BALL_COMPONENTS) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(v = {ring_0(ring_of_integers (k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  ABBREV_TAC
   `kv = fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)`
  THEN
  ABBREV_TAC
   `o1 = IMAGE (ring_fractionate
                 (adic_completion_ring (ring_of_integers (k:A ring)) v)
                 {x | ring_regular
                       (adic_completion_ring (ring_of_integers k) v) x})
               (ring_carrier(adic_completion_ring (ring_of_integers k) v))`
  THEN
  ABBREV_TAC
   `i1 = IMAGE (ring_fractionate
                 (adic_completion_ring (ring_of_integers (k:A ring)) v)
                 {x | ring_regular
                       (adic_completion_ring (ring_of_integers k) v) x})
               (ideal_generated (adic_completion_ring (ring_of_integers k) v)
                 (IMAGE (adic_completion_ring_map (ring_of_integers k) v)
                        (N:A->bool)))` THEN
  SUBGOAL_THEN
   `(u:e2_lf) IN ring_carrier kv /\ ring_inv kv u IN ring_carrier kv /\
    ring_unit kv (ring_inv kv (u:e2_lf))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER; RING_UNIT_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub kv (ring_inv kv u) (ring_1 kv) IN (i1:e2_lf->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub kv (ring_inv kv u) (ring_1 kv) =
      ring_mul kv (ring_neg kv (ring_inv kv u))
                  (ring_sub kv u (ring_1 kv:e2_lf))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`kv:e2_lf ring`; `u:e2_lf`] RING_MUL_LINV) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(u:e2_lf) IN ring_carrier kv` THEN
      UNDISCH_TAC `ring_inv kv (u:e2_lf) IN ring_carrier kv` THEN
      SPEC_TAC(`ring_inv kv (u:e2_lf)`,`w:e2_lf`) THEN E2_RING_TAC;
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_NEG]];
    ALL_TAC] THEN
  MATCH_MP_TAC E2_EMBED_PRINCIPAL THEN
  ASM_SIMP_TAC[RING_MATRIX_SWAP_CONJ_MAT2; RING_0; RING_1] THEN
  REWRITE_TAC[IN_LOCAL_LEVEL_ONE] THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_MAT2_DIAG; RING_MATRIX_INV_MAT2_DIAG_LOWER;
               LOCAL_GL_EMBEDDING_LEVEL_MATRIX] THEN
  REWRITE_TAC[FORALL_1_2_2; RING_MAT2_COMPONENT] THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1; RING_0;
               IN_SUBRING_0; IN_SUBRING_1; RING_SUB_REFL; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* The algebra of the local decomposition: a matrix x with entries in a      *)
(* subring o1 of a commutative ring whose determinant has the inverse ei in  *)
(* o1 and whose lower right entry is 1 modulo i1 (a subset of o1 closed      *)
(* under negation and under multiplication by o1) is the product             *)
(* n(x12) * diag(det x,1) * dl, where dl has determinant 1, its upper left   *)
(* entry is 1 modulo i1 and its upper right entry lies in i1.                *)
(* ------------------------------------------------------------------------- *)

let E2_DECOMPOSITION_ALGEBRA = prove
 (`!(R:B ring) o1 i1 x11 x12 x21 x22 ei.
        o1 subring_of R /\ i1 SUBSET o1 /\
        (!x. x IN i1 ==> ring_neg R x IN i1) /\
        (!x y. x IN o1 /\ y IN i1 ==> ring_mul R x y IN i1) /\
        x11 IN o1 /\ x12 IN o1 /\ x21 IN o1 /\ x22 IN o1 /\ ei IN o1 /\
        ring_sub R x22 (ring_1 R) IN i1 /\
        ring_mul R ei
          (ring_sub R (ring_mul R x11 x22) (ring_mul R x12 x21)) = ring_1 R
        ==> ring_mul R ei (ring_sub R x11 (ring_mul R x12 x21)) IN o1 /\
            ring_mul R ei (ring_mul R x12 (ring_sub R (ring_1 R) x22)) IN i1 /\
            ring_sub R (ring_mul R ei (ring_sub R x11 (ring_mul R x12 x21)))
                       (ring_1 R) IN i1 /\
            ring_sub R
              (ring_mul R (ring_mul R ei (ring_sub R x11 (ring_mul R x12 x21)))
                          x22)
              (ring_mul R
                (ring_mul R ei (ring_mul R x12 (ring_sub R (ring_1 R) x22)))
                x21) = ring_1 R /\
            ring_matrix_mul R
              (ring_mat2 (ring_1 R) x12 (ring_0 R) (ring_1 R))
              (ring_matrix_mul R
                (ring_mat2
                  (ring_sub R (ring_mul R x11 x22) (ring_mul R x12 x21))
                  (ring_0 R) (ring_0 R) (ring_1 R))
                (ring_mat2
                  (ring_mul R ei (ring_sub R x11 (ring_mul R x12 x21)))
                  (ring_mul R ei (ring_mul R x12 (ring_sub R (ring_1 R) x22)))
                  x21 x22)) =
            ring_mat2 x11 x12 x21 x22`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x11:B) IN ring_carrier R /\ x12 IN ring_carrier R /\
    x21 IN ring_carrier R /\ x22 IN ring_carrier R /\ ei IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_neg R (ring_sub R x22 (ring_1 R)) IN (i1:B->bool)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_SUB];
    SUBGOAL_THEN
     `ring_mul R ei (ring_mul R x12 (ring_sub R (ring_1 R) x22)) =
      ring_mul R (ring_mul R ei x12)
                 (ring_neg R (ring_sub R x22 (ring_1 R:B)))`
    SUBST1_TAC THENL
     [RING_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[IN_SUBRING_MUL]];
    SUBGOAL_THEN
     `ring_sub R (ring_mul R ei (ring_sub R x11 (ring_mul R x12 x21)))
                 (ring_1 R) =
      ring_mul R (ring_mul R ei x11)
                 (ring_neg R (ring_sub R x22 (ring_1 R:B)))`
    SUBST1_TAC THENL
     [RING_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[IN_SUBRING_MUL]];
    RING_TAC;
    SUBGOAL_THEN
     `ring_sub R (ring_mul R x11 x22) (ring_mul R x12 x21) IN
      ring_carrier R /\
      ring_mul R ei (ring_sub R x11 (ring_mul R x12 x21)) IN
      ring_carrier R /\
      ring_mul R ei (ring_mul R x12 (ring_sub R (ring_1 R) x22)) IN
      ring_carrier (R:B ring)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1]; ALL_TAC] THEN
    REPLICATE_TAC 2
     (ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL;
                   RING_ADD]) THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The local decomposition: an element x of the local level one group at v   *)
(* is n(b) * diag(e,1) * dl with b integral, e an integral unit and dl in    *)
(* the principal level (after embedding).                                    *)
(* ------------------------------------------------------------------------- *)

let E2_LOCAL_DECOMPOSITION = prove
 (`!(k:A ring) N v (x:e2_lf^2^2).
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k}) /\
        x IN local_level_one (ring_of_integers k) v N
        ==> ?b e dl.
              b IN IMAGE (ring_fractionate
                           (adic_completion_ring (ring_of_integers k) v)
                           {y | ring_regular
                                 (adic_completion_ring (ring_of_integers k) v)
                                 y})
                         (ring_carrier
                           (adic_completion_ring (ring_of_integers k) v)) /\
              ring_unit (fraction_ring
                (adic_completion_ring (ring_of_integers k) v)) e /\
              e IN IMAGE (ring_fractionate
                           (adic_completion_ring (ring_of_integers k) v)
                           {y | ring_regular
                                 (adic_completion_ring (ring_of_integers k) v)
                                 y})
                         (ring_carrier
                           (adic_completion_ring (ring_of_integers k) v)) /\
              ring_inv (fraction_ring
                (adic_completion_ring (ring_of_integers k) v)) e IN
              IMAGE (ring_fractionate
                      (adic_completion_ring (ring_of_integers k) v)
                      {y | ring_regular
                            (adic_completion_ring (ring_of_integers k) v) y})
                    (ring_carrier
                      (adic_completion_ring (ring_of_integers k) v)) /\
              dl IN group_carrier(general_linear_group
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) v))) /\
              finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) v dl) IN
              adelic_principal_level k N INTER finite_adelic_gl_subgroup k /\
              x = ring_matrix_mul
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) v))
                   (ring_mat2
                     (ring_1 (fraction_ring
                       (adic_completion_ring (ring_of_integers k) v)))
                     b
                     (ring_0 (fraction_ring
                       (adic_completion_ring (ring_of_integers k) v)))
                     (ring_1 (fraction_ring
                       (adic_completion_ring (ring_of_integers k) v))))
                   (ring_matrix_mul
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) v))
                     (ring_mat2 e
                       (ring_0 (fraction_ring
                         (adic_completion_ring (ring_of_integers k) v)))
                       (ring_0 (fraction_ring
                         (adic_completion_ring (ring_of_integers k) v)))
                       (ring_1 (fraction_ring
                         (adic_completion_ring (ring_of_integers k) v))))
                     dl)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
    E2_LOCAL_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `N:A->bool`; `v:A->bool`]
    ADELICGL2_BALL_COMPONENTS) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(v = {ring_0(ring_of_integers (k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_LOCAL_LEVEL_ONE]) THEN
  ASM_SIMP_TAC[LOCAL_GL_EMBEDDING_LEVEL_MATRIX] THEN
  REWRITE_TAC[FORALL_1_2_2] THEN
  ABBREV_TAC
   `kv = fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)`
  THEN
  ABBREV_TAC
   `o1 = IMAGE (ring_fractionate
                 (adic_completion_ring (ring_of_integers (k:A ring)) v)
                 {y | ring_regular
                       (adic_completion_ring (ring_of_integers k) v) y})
               (ring_carrier(adic_completion_ring (ring_of_integers k) v))`
  THEN
  ABBREV_TAC
   `i1 = IMAGE (ring_fractionate
                 (adic_completion_ring (ring_of_integers (k:A ring)) v)
                 {y | ring_regular
                       (adic_completion_ring (ring_of_integers k) v) y})
               (ideal_generated (adic_completion_ring (ring_of_integers k) v)
                 (IMAGE (adic_completion_ring_map (ring_of_integers k) v)
                        (N:A->bool)))` THEN
  STRIP_TAC THEN
  MAP_EVERY ABBREV_TAC
   [`x11:e2_lf = (x:e2_lf^2^2)$1$1`; `x12:e2_lf = (x:e2_lf^2^2)$1$2`;
    `x21:e2_lf = (x:e2_lf^2^2)$2$1`; `x22:e2_lf = (x:e2_lf^2^2)$2$2`] THEN
  SUBGOAL_THEN `x:e2_lf^2^2 = ring_mat2 x11 x12 x21 x22` SUBST_ALL_TAC THENL
   [MAP_EVERY EXPAND_TAC ["x11"; "x12"; "x21"; "x22"] THEN
    MATCH_ACCEPT_TAC RING_MAT2_EXPAND;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:e2_lf. z IN o1 ==> z IN ring_carrier kv` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit kv
     (ring_sub kv (ring_mul kv x11 x22) (ring_mul kv x12 (x21:e2_lf))) /\
    ring_sub kv (ring_mul kv x11 x22) (ring_mul kv x12 (x21:e2_lf)) IN o1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `(ring_mat2 x11 x12 x21 x22:e2_lf^2^2) IN
        group_carrier(general_linear_group kv)` THEN
      SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2];
      ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv kv
     (ring_sub kv (ring_mul kv x11 x22) (ring_mul kv x12 (x21:e2_lf))) IN
    (o1:e2_lf->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kv:e2_lf ring`; `ring_mat2 x11 x12 x21 x22:e2_lf^2^2`]
      RING_MATRIX_DET_INV) THEN
    ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_MATRIX_DET_MAT2] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_MATRIX_DET_IN_SUBRING THEN
    ASM_REWRITE_TAC[DIMINDEX_2; FORALL_1_2_2];
    ALL_TAC] THEN
  ABBREV_TAC
   `e:e2_lf = ring_sub kv (ring_mul kv x11 x22) (ring_mul kv x12 x21)` THEN
  ABBREV_TAC `ei:e2_lf = ring_inv kv e` THEN
  MP_TAC(ISPECL
   [`kv:e2_lf ring`; `o1:e2_lf->bool`; `i1:e2_lf->bool`; `x11:e2_lf`;
    `x12:e2_lf`; `x21:e2_lf`; `x22:e2_lf`; `ei:e2_lf`]
   E2_DECOMPOSITION_ALGEBRA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "ei" THEN
    MATCH_MP_TAC RING_MUL_LINV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `p:e2_lf = ring_mul kv ei (ring_sub kv x11 (ring_mul kv x12 x21))` THEN
  ABBREV_TAC
   `q:e2_lf = ring_mul kv ei (ring_mul kv x12 (ring_sub kv (ring_1 kv) x22))`
  THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`x12:e2_lf`; `e:e2_lf`; `ring_mat2 p q x21 x22:e2_lf^2^2`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(q:e2_lf) IN o1` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_UNIT_1];
    MATCH_MP_TAC E2_EMBED_PRINCIPAL_SL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The groups K1(N) and K(N) inside the finite adelic group: subgroups, the  *)
(* inclusion, K1(N) inside the maximal compact subgroup.                     *)
(* ------------------------------------------------------------------------- *)

let E2_LEVEL_GROUPS = prove
 (`!(k:A ring) N.
        (adelic_principal_level k N INTER finite_adelic_gl_subgroup k)
        subgroup_of general_linear_group(adele_ring k) /\
        (adelic_level_one k N INTER finite_adelic_gl_subgroup k)
        subgroup_of general_linear_group(adele_ring k) /\
        (adelic_principal_level k N INTER finite_adelic_gl_subgroup k) SUBSET
        (adelic_level_one k N INTER finite_adelic_gl_subgroup k)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[SUBGROUP_OF_INTER; ADELIC_PRINCIPAL_LEVEL_SUBGROUP;
           ADELIC_LEVEL_ONE_SUBGROUP; FINITE_ADELIC_GL_SUBGROUP] THEN
  REWRITE_TAC[adelic_principal_level] THEN SET_TAC[]);;

let E2_LEVEL_ONE_MAXIMAL_COMPACT = prove
 (`!(k:A ring) N (x:e2_ad^2^2).
        x IN adelic_level_one k N INTER finite_adelic_gl_subgroup k
        ==> x IN adelic_maximal_compact k`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_INTER; adelic_maximal_compact; IN_ELIM_THM] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC `(x:e2_ad^2^2) IN adelic_level_one k N` THEN
    REWRITE_TAC[adelic_level_one; adelic_level_zero; IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    SPEC_TAC(`(lambda i j. SND((x:e2_ad^2^2)$i$j)):e2_fa^2^2`,
             `b:e2_fa^2^2`) THEN
    GEN_TAC THEN
    REWRITE_TAC[finite_level_one; finite_level_zero; IN_ELIM_THM;
                finite_level_one_matrix; finite_level_zero_matrix] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[INTEGRAL_FINITE_ADELE_IN_IDEAL_BALL_CARRIER;
                  ARITH_RULE `1 <= 2 /\ 2 <= 2 /\ 1 <= 1 /\ 1 <= 2`];
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e:A->complex`]
      COMPLEX_ROW_ISOMETRY_INFINITE_ADELE_GL_ID) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    UNDISCH_TAC `(x:e2_ad^2^2) IN finite_adelic_gl_subgroup k` THEN
    REWRITE_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM;
                CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2;
                 RING_MATRIX_1_COMPONENT]]);;

(* ------------------------------------------------------------------------- *)
(* K(N) is normalized by K1(N) (in the form of STF_TRANSLATE_SHRINK), and    *)
(* K1(N) has finitely many left cosets of K(N) (both inside the finite       *)
(* adelic group): ADELIC_PRINCIPAL_LEVEL_CONJ_MAXIMAL_COMPACT and            *)
(* ADELIC_MAXIMAL_COMPACT_FINITE_PRINCIPAL_COSETS of                         *)
(* FLT/adelicprincipalunit.ml.                                               *)
(* ------------------------------------------------------------------------- *)

let E2_PRINCIPAL_NORMAL = prove
 (`!(k:A ring) N (g0:e2_ad^2^2) x.
        g0 IN adelic_level_one k N INTER finite_adelic_gl_subgroup k /\
        x IN adelic_principal_level k N INTER finite_adelic_gl_subgroup k
        ==> ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k)
                (group_inv (general_linear_group(adele_ring k)) g0) x) g0 IN
            adelic_principal_level k N INTER finite_adelic_gl_subgroup k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:A->bool`] E2_LEVEL_GROUPS) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_inv (general_linear_group(adele_ring k)) (g0:e2_ad^2^2) IN
    adelic_level_one k N INTER finite_adelic_gl_subgroup k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:A->bool`;
    `group_inv (general_linear_group(adele_ring k)) (g0:e2_ad^2^2)`;
    `x:e2_ad^2^2`] ADELIC_PRINCIPAL_LEVEL_CONJ_MAXIMAL_COMPACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC E2_LEVEL_ONE_MAXIMAL_COMPACT THEN
    EXISTS_TAC `N:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC GPSD_GL_INV_INV THEN
  ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]);;

let E2_LEVEL_COSETS_FINITE = prove
 (`!(k:A ring) N.
        number_field k /\ ring_ideal (ring_of_integers k) N /\
        ~(N = {ring_0 k})
        ==> FINITE
             {left_coset (general_linear_group(adele_ring k)) x
                (adelic_principal_level k N INTER
                 finite_adelic_gl_subgroup k) |
              x |
              x IN adelic_level_one k N INTER finite_adelic_gl_subgroup k}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:A->bool`]
    ADELIC_MAXIMAL_COMPACT_FINITE_PRINCIPAL_COSETS) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `rr:e2_ad^2^2->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:A->bool`] E2_LEVEL_GROUPS) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!z:e2_ad^2^2.
       z IN finite_adelic_gl_subgroup k
       ==> z IN group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [SIMP_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\x:e2_ad^2^2.
             left_coset (general_linear_group(adele_ring k)) x
               (adelic_principal_level k N INTER
                finite_adelic_gl_subgroup k)) rr` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE] THEN
  X_GEN_TAC `x:e2_ad^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:e2_ad^2^2) IN finite_adelic_gl_subgroup k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:e2_ad^2^2` o check
   (fun th -> is_forall(concl th) &&
              is_exists(rand(snd(dest_forall(concl th)))))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC E2_LEVEL_ONE_MAXIMAL_COMPACT THEN
    EXISTS_TAC `N:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:e2_ad^2^2` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LEFT_COSET_EQ o snd) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* The components of the elements of K1(N) inside the finite adelic group    *)
(* are integral at every prime.                                              *)
(* ------------------------------------------------------------------------- *)

let E2_LEVEL_ONE_LOCAL_INTEGRAL = prove
 (`!(k:A ring) N p (x:e2_ad^2^2).
        x IN adelic_level_one k N INTER finite_adelic_gl_subgroup k /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> local_at k p x IN local_integral_set k p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP E2_LEVEL_ONE_MAXIMAL_COMPACT) THEN
  REWRITE_TAC[adelic_maximal_compact; adelic_level_zero; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(lambda i j. SND((x:e2_ad^2^2)$i$j)):e2_fa^2^2`]
   FINITE_LEVEL_ZERO_CARRIER_LOCAL) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t ->
        is_const t && fst(dest_const t) = "finite_level_zero")) (concl th)))
    THEN SIMP_TAC[finite_level_zero; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `p:A->bool`) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[local_at; CART_EQ; LAMBDA_BETA]);;

(* ========================================================================= *)
(* The rules for the Whittaker coefficient in the forms used below (from the *)
(* statements RS_WHITTAKER_UNIPOTENT, RS_WHITTAKER_CENTRE of rswa).          *)
(* ========================================================================= *)

(* The coefficient of the statements, written out, is cbd_whittaker.         *)

let E2_WHITTAKER_REGISTRY = prove
 (`!(k:A ring) f gx.
     cbd_whittaker k f gx =
     whittaker_coefficient (adele_ring k)
       (measure_scale
          (inv(measure_value
                (@m. haar_measure (ring_additive_group(adele_ring k))
                       (adele_topology k) m)
                (adelic_box k
                  (@w. free_basis (integer_ring,ring_of_integers k)
                         (ring_of_int k)
                         (extension_degree (subfield_generated k {},k) I) w))))
          (restrict_measure
            (@m. haar_measure (ring_additive_group(adele_ring k))
                   (adele_topology k) m)
            (adelic_box k
              (@w. free_basis (integer_ring,ring_of_integers k)
                     (ring_of_int k)
                     (extension_degree (subfield_generated k {},k) I) w))))
       (standard_adelic_character k) f (ring_1(adele_ring k)) gx`,
  REWRITE_TAC[cbd_whittaker; cbd_box_measure]);;

let E2_WHITTAKER_LOCAL_UNIPOTENT = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb f v (b:e2_lf) (gx:e2_ad^2^2).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis tb /\
        b IN ring_carrier(fraction_ring
              (adic_completion_ring (ring_of_integers k) v)) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_whittaker k f
              (ring_matrix_mul (adele_ring k)
                (finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) v
                    (ring_mat2
                      (ring_1(fraction_ring
                        (adic_completion_ring (ring_of_integers k) v)))
                      b
                      (ring_0(fraction_ring
                        (adic_completion_ring (ring_of_integers k) v)))
                      (ring_1(fraction_ring
                        (adic_completion_ring (ring_of_integers k) v))))))
                gx) =
            standard_adelic_character k
              (ring_0(infinite_adele_ring k),
               finite_adele_splice (ring_of_integers k) v
                 (ring_0(finite_adele_ring(ring_of_integers k))) b) *
            cbd_whittaker k f gx`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[E2_EMBED_UNIPOTENT] THEN
  MATCH_MP_TAC RS_WHITTAKER_UNIPOTENT THEN
  E2_EXISTS_FV ["alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"] THEN
  ASM_SIMP_TAC[E2_EMBED_UNIPOTENT_IN]);;

let E2_WHITTAKER_LOCAL_SCALAR = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb f v (t:e2_lf) (gx:e2_ad^2^2).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis tb /\
        ring_unit (fraction_ring
          (adic_completion_ring (ring_of_integers k) v)) t /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_whittaker k f
              (ring_matrix_mul (adele_ring k)
                (finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) v
                    (ring_mat2 t
                      (ring_0(fraction_ring
                        (adic_completion_ring (ring_of_integers k) v)))
                      (ring_0(fraction_ring
                        (adic_completion_ring (ring_of_integers k) v)))
                      t)))
                gx) =
            xc (ring_1(infinite_adele_ring k),
                finite_adele_splice (ring_of_integers k) v
                  (ring_1(finite_adele_ring(ring_of_integers k))) t) *
            cbd_whittaker k f gx`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[E2_EMBED_SCALAR] THEN
  MATCH_MP_TAC RS_WHITTAKER_CENTRE THEN
  E2_EXISTS_FV ["alpha"; "beta"; "s0"; "U"; "s"; "chis"; "tb"] THEN
  ASM_SIMP_TAC[E2_EMBED_SCALAR_IN]);;

(* ------------------------------------------------------------------------- *)
(* At a point gx whose component at v is diag(a,1), a unipotent factor n(b)  *)
(* on the right multiplies the coefficient by the character at a * b.        *)
(* ------------------------------------------------------------------------- *)

let E2_WHITTAKER_POINT_UNIPOTENT = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb f v (a:e2_lf) b (gx:e2_ad^2^2).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis tb /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_unit (fraction_ring
          (adic_completion_ring (ring_of_integers k) v)) a /\
        b IN ring_carrier(fraction_ring
              (adic_completion_ring (ring_of_integers k) v)) /\
        local_at k v gx =
        ring_mat2 a
         (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) v)))
         (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) v)))
         (ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) v)))
        ==> cbd_whittaker k f
              (ring_matrix_mul (adele_ring k) gx
                (finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) v
                    (ring_mat2
                      (ring_1(fraction_ring
                        (adic_completion_ring (ring_of_integers k) v)))
                      b
                      (ring_0(fraction_ring
                        (adic_completion_ring (ring_of_integers k) v)))
                      (ring_1(fraction_ring
                        (adic_completion_ring (ring_of_integers k) v))))))) =
            standard_adelic_character k
              (ring_0(infinite_adele_ring k),
               finite_adele_splice (ring_of_integers k) v
                 (ring_0(finite_adele_ring(ring_of_integers k)))
                 (ring_mul (fraction_ring
                   (adic_completion_ring (ring_of_integers k) v)) a b)) *
            cbd_whittaker k f gx`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `gx:e2_ad^2^2`; `a:e2_lf`;
                 `b:e2_lf`] E2_POINT_UNIPOTENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC E2_WHITTAKER_LOCAL_UNIPOTENT THEN
  E2_EXISTS_FV ["alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"] THEN
  ASM_SIMP_TAC[RING_MUL; RING_UNIT_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The standard character at a prime v that does not divide the different    *)
(* (RS_STANDARD_CHARACTER_UNRAMIFIED of rswb): it is 1 on the integral       *)
(* elements, and a unit a of the local field with character 1 on a * O_v is  *)
(* integral (the conductor).                                                 *)
(* ------------------------------------------------------------------------- *)

let E2_CHARACTER_INTEGRAL = prove
 (`!(k:A ring) v (z:e2_lf).
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k}) /\
        ~(number_field_different (subfield_generated k {},k) I SUBSET v) /\
        z IN IMAGE (ring_fractionate
                     (adic_completion_ring (ring_of_integers k) v)
                     {x | ring_regular
                           (adic_completion_ring (ring_of_integers k) v) x})
                   (ring_carrier
                     (adic_completion_ring (ring_of_integers k) v))
        ==> standard_adelic_character k
              (ring_0(infinite_adele_ring k),
               finite_adele_splice (ring_of_integers k) v
                 (ring_0(finite_adele_ring(ring_of_integers k))) z) =
            Cx(&1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `y:num->A->bool`
    (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
    RS_STANDARD_CHARACTER_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[]);;

let E2_CONDUCTOR = prove
 (`!(k:A ring) v pu (a:e2_lf).
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k}) /\
        ~(number_field_different (subfield_generated k {},k) I SUBSET v) /\
        ring_irreducible (adic_completion_ring (ring_of_integers k) v) pu /\
        ring_unit (fraction_ring
          (adic_completion_ring (ring_of_integers k) v)) a /\
        (!c. c IN ring_carrier(adic_completion_ring (ring_of_integers k) v)
             ==> standard_adelic_character k
                   (ring_0(infinite_adele_ring k),
                    finite_adele_splice (ring_of_integers k) v
                      (ring_0(finite_adele_ring(ring_of_integers k)))
                      (ring_mul (fraction_ring
                         (adic_completion_ring (ring_of_integers k) v)) a
                        (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) v)
                          {x | ring_regular
                                (adic_completion_ring (ring_of_integers k) v)
                                x} c))) =
                 Cx(&1))
        ==> a IN IMAGE (ring_fractionate
                         (adic_completion_ring (ring_of_integers k) v)
                         {x | ring_regular
                              (adic_completion_ring (ring_of_integers k) v) x})
                       (ring_carrier
                         (adic_completion_ring (ring_of_integers k) v))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
    RS_STANDARD_CHARACTER_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `pu:num->A->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:num->A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
    E2_LOCAL_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  ABBREV_TAC `ov = adic_completion_ring (ring_of_integers (k:A ring)) v` THEN
  ABBREV_TAC
   `frc = ring_fractionate ov {x:num->A->bool | ring_regular ov x}` THEN
  ABBREV_TAC `kv = fraction_ring (ov:(num->A->bool)ring)` THEN
  ASM_CASES_TAC
   `(a:e2_lf) IN IMAGE (frc:(num->A->bool)->e2_lf) (ring_carrier ov)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ov:(num->A->bool)ring`; `pu:num->A->bool`; `a:e2_lf`]
    DVR_FRACTION_NONINTEGRAL_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(pu:num->A->bool) IN ring_carrier ov /\ ~(pu = ring_0 ov)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (ov,kv) (frc:(num->A->bool)->e2_lf)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(frc:(num->A->bool)->e2_lf) y IN ring_carrier kv /\
    frc w IN ring_carrier kv /\ frc pu IN ring_carrier kv`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit kv ((frc:(num->A->bool)->e2_lf) pu)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "standard_adelic_character")) (concl th))) THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul ov y (w:num->A->bool)` o check
   (is_forall o concl)) THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`kv:e2_lf ring`; `a:e2_lf`] RING_MUL_RINV) THEN
  MP_TAC(ISPECL [`kv:e2_lf ring`; `(frc:(num->A->bool)->e2_lf) pu`]
    RING_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  REWRITE_TAC[ring_div] THEN
  SUBGOAL_THEN
   `ring_inv kv ((frc:(num->A->bool)->e2_lf) pu) IN ring_carrier kv /\
    (a:e2_lf) IN ring_carrier kv`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`(frc:(num->A->bool)->e2_lf) pu IN ring_carrier kv`;
    `(frc:(num->A->bool)->e2_lf) w IN ring_carrier kv`;
    `(frc:(num->A->bool)->e2_lf) y IN ring_carrier kv`] THEN
  SPEC_TAC(`ring_inv kv ((frc:(num->A->bool)->e2_lf) pu)`,`qi:e2_lf`) THEN
  SPEC_TAC(`(frc:(num->A->bool)->e2_lf) pu`,`pf:e2_lf`) THEN
  SPEC_TAC(`(frc:(num->A->bool)->e2_lf) w`,`wf:e2_lf`) THEN
  SPEC_TAC(`(frc:(num->A->bool)->e2_lf) y`,`yf:e2_lf`) THEN
  E2_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A nonzero ideal of a Dedekind domain generates a nonzero ideal of the     *)
(* completion at a nonzero prime.                                            *)
(* ------------------------------------------------------------------------- *)

let E2_LOCAL_IDEAL_NONZERO = prove
 (`!(r:A ring) P n.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        ring_ideal r n /\ ~(n = {ring_0 r})
        ==> ~(ideal_generated (adic_completion_ring r P)
                (IMAGE (adic_completion_ring_map r P) n) =
              {ring_0 (adic_completion_ring r P)})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  SUBGOAL_THEN `?x:A. x IN n /\ ~(x = ring_0 r)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `n:A->bool`] IN_RING_IDEAL_0) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `adic_completion_ring_map r P (x:A) IN
    ideal_generated (adic_completion_ring r P)
      (IMAGE (adic_completion_ring_map r P) n)`
  MP_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; ring_homomorphism;
                    SUBSET; FUN_IN_IMAGE];
      ASM_MESON_TAC[FUN_IN_IMAGE]];
    ASM_REWRITE_TAC[IN_SING] THEN ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* A level contains, at a prime v, the embedded unipotent matrices n(b) and  *)
(* the diagonal matrices diag(1 + b,1) for all b in pu^m O_v with m large    *)
(* (through a principal level inside it: GPS_PRINCIPAL_SAME).                *)
(* ------------------------------------------------------------------------- *)

let E2_LEVEL_LOCAL_EXPONENT = prove
 (`!(k:A ring) s U v pu.
        number_field k /\ cbd_level k s U /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        ring_irreducible (adic_completion_ring (ring_of_integers k) v) pu
        ==> ?e. !m c.
              e <= m /\
              c IN ring_carrier(adic_completion_ring (ring_of_integers k) v)
              ==> finite_gl_embedding k
                    (local_gl_embedding (ring_of_integers k) v
                      (ring_mat2
                        (ring_1(fraction_ring
                          (adic_completion_ring (ring_of_integers k) v)))
                        (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) v)
                          {x | ring_regular
                                (adic_completion_ring (ring_of_integers k) v)
                                x}
                          (ring_mul
                            (adic_completion_ring (ring_of_integers k) v)
                            (ring_pow
                              (adic_completion_ring (ring_of_integers k) v)
                              pu m) c))
                        (ring_0(fraction_ring
                          (adic_completion_ring (ring_of_integers k) v)))
                        (ring_1(fraction_ring
                          (adic_completion_ring (ring_of_integers k) v)))))
                  IN U /\
                  (!u. ring_unit (fraction_ring
                         (adic_completion_ring (ring_of_integers k) v)) u /\
                       u IN IMAGE (ring_fractionate
                                    (adic_completion_ring
                                      (ring_of_integers k) v)
                                    {x | ring_regular
                                          (adic_completion_ring
                                            (ring_of_integers k) v) x})
                                  (ring_carrier
                                    (adic_completion_ring
                                      (ring_of_integers k) v)) /\
                       ring_inv (fraction_ring
                         (adic_completion_ring (ring_of_integers k) v)) u IN
                       IMAGE (ring_fractionate
                               (adic_completion_ring (ring_of_integers k) v)
                               {x | ring_regular
                                     (adic_completion_ring
                                       (ring_of_integers k) v) x})
                             (ring_carrier
                               (adic_completion_ring
                                 (ring_of_integers k) v)) /\
                       ring_add (fraction_ring
                         (adic_completion_ring (ring_of_integers k) v))
                        (ring_1(fraction_ring
                          (adic_completion_ring (ring_of_integers k) v)))
                        (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) v)
                          {x | ring_regular
                                (adic_completion_ring (ring_of_integers k) v)
                                x}
                          (ring_mul
                            (adic_completion_ring (ring_of_integers k) v)
                            (ring_pow
                              (adic_completion_ring (ring_of_integers k) v)
                              pu m) c)) = u
                       ==> finite_gl_embedding k
                             (local_gl_embedding (ring_of_integers k) v
                               (ring_mat2 u
                                 (ring_0(fraction_ring
                                   (adic_completion_ring
                                     (ring_of_integers k) v)))
                                 (ring_0(fraction_ring
                                   (adic_completion_ring
                                     (ring_of_integers k) v)))
                                 (ring_1(fraction_ring
                                   (adic_completion_ring
                                     (ring_of_integers k) v))))) IN U)`,
  REPEAT STRIP_TAC THEN
  E2_MP_FV GPS_PRINCIPAL_SAME ["k"; "s"; "U"] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `dedekind_domain (ring_of_integers (k:A ring)) /\
    ~(v = {ring_0(ring_of_integers k)}) /\
    ~(M = {ring_0(ring_of_integers k)})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
    E2_LOCAL_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`; `M:A->bool`]
    E2_LOCAL_IDEAL_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `M:A->bool`; `v:A->bool`]
    ADELICGL2_BALL_COMPONENTS) THEN
  STRIP_TAC THEN
  ABBREV_TAC `ov = adic_completion_ring (ring_of_integers (k:A ring)) v` THEN
  ABBREV_TAC
   `frc = ring_fractionate ov {x:num->A->bool | ring_regular ov x}` THEN
  ABBREV_TAC `kv = fraction_ring (ov:(num->A->bool)ring)` THEN
  ABBREV_TAC
   `jd = ideal_generated ov
           (IMAGE (adic_completion_ring_map (ring_of_integers (k:A ring)) v)
                  (M:A->bool))` THEN
  MP_TAC(ISPECL [`ov:(num->A->bool)ring`; `pu:num->A->bool`;
                 `jd:(num->A->bool)->bool`]
    DVR_IDEAL_CONTAINS_IRREDUCIBLE_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "jd" THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `c:num->A->bool`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `c:num->A->bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `bq:e2_lf = frc (ring_mul ov (ring_pow ov pu m) (c:num->A->bool))` THEN
  SUBGOAL_THEN `(bq:e2_lf) IN IMAGE (frc:(num->A->bool)->e2_lf) jd`
  ASSUME_TAC THENL
   [EXPAND_TAC "bq" THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(bq:e2_lf) IN ring_carrier kv` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    MATCH_MP_TAC E2_EMBED_PRINCIPAL_SL THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IN_SUBRING_1; RING_MUL_LID; RING_MUL_RZERO; RING_SUB_RZERO;
                 RING_SUB_REFL; RING_1; RING_0];
    X_GEN_TAC `u:e2_lf` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    EXPAND_TAC "kv" THEN EXPAND_TAC "ov" THEN
    MATCH_MP_TAC E2_EMBED_PRINCIPAL_DIAG THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_THEN `ring_add kv (ring_1 kv) bq = u:e2_lf`
     (SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `ring_sub kv (ring_add kv (ring_1 kv) bq) (ring_1 kv) = bq:e2_lf`
    SUBST1_TAC THENL
     [UNDISCH_TAC `(bq:e2_lf) IN ring_carrier kv` THEN
      SPEC_TAC(`bq:e2_lf`,`z:e2_lf`) THEN E2_RING_TAC;
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The elements 1 + pu^m c of the completion at a prime: they lie in the     *)
(* local field, and a * (1 + pu^m 0) = a.                                    *)
(* ------------------------------------------------------------------------- *)

let E2_LOCAL_FRACTIONATE_IN = prove
 (`!(r:A ring) P z.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        z IN ring_carrier(adic_completion_ring r P)
        ==> ring_fractionate (adic_completion_ring r P)
              {a | ring_regular (adic_completion_ring r P) a} z IN
            ring_carrier(fraction_ring(adic_completion_ring r P))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] E2_LOCAL_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subring_of] o
    last o CONJUNCTS) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let E2_LOCAL_ONE_PLUS_IN = prove
 (e2_tm
  `!(k:A ring) v pu m c.
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k}) /\ ring_irreducible (OV v) pu /\
        c IN ring_carrier (OV v)
        ==> ring_add (KV v) (ring_1 (KV v))
              (FR v (ring_mul (OV v) (ring_pow (OV v) pu m) c)) IN
            ring_carrier (KV v)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_ADD THEN REWRITE_TAC[RING_1] THEN
  MATCH_MP_TAC E2_LOCAL_FRACTIONATE_IN THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_POW THEN ASM_SMT_TAC[ring_irreducible]);;

let E2_LOCAL_ONE_PLUS_ZERO = prove
 (e2_tm
  `!(k:A ring) v pu m (a:e2_lf).
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k}) /\ ring_irreducible (OV v) pu /\
        a IN ring_carrier (KV v)
        ==> ring_mul (KV v) a
              (ring_add (KV v) (ring_1 (KV v))
                (FR v (ring_mul (OV v) (ring_pow (OV v) pu m)
                                (ring_0 (OV v))))) = a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
    E2_LOCAL_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN (e2_tm `(pu:num->A->bool) IN ring_carrier (OV v)`)
  ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
  ASM_SIMP_TAC[RING_ADD_RZERO; RING_1; RING_MUL_RID]);;

(* ========================================================================= *)
(* The normal position. A nonzero class space has a member f2 (at some       *)
(* level) and a point gs with nonzero Whittaker coefficient whose components *)
(* at the primes of s are diagonal matrices diag(a,1) with a integral.       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Start: RS_WHITTAKER_NONZERO, the Iwasawa decomposition of the finite part *)
(* and the translation by its integral part (RS_TRANSLATE,                   *)
(* RS_WHITTAKER_TRANSLATE): a point with nonzero coefficient whose           *)
(* components at all primes are upper triangular.                            *)
(* ------------------------------------------------------------------------- *)

let E2_NORMAL_START = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        ~(cbd_class_space k s0 xc U s chis tb SUBSET {(\gx. Cx(&0))})
        ==> ?U1 f1 g1.
              cbd_level k s U1 /\
              f1 IN cbd_class_space k s0 xc U1 s chis tb /\
              g1 IN group_carrier(general_linear_group(adele_ring k)) /\
              ~(cbd_whittaker k f1 g1 = Cx(&0)) /\
              !p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
                  ==> (local_at k p g1)$2$1 =
                      ring_0 (fraction_ring
                        (adic_completion_ring (ring_of_integers k) p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?f0. f0 IN cbd_class_space (k:A ring) s0 xc U s chis tb /\
         ~(f0 = (\gx:e2_ad^2^2. Cx(&0)))`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  E2_MP_FV RS_WHITTAKER_NONZERO
   ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"; "f0"] THEN
  ASM_REWRITE_TAC[GSYM E2_WHITTAKER_REGISTRY] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:e2_ad^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`;
    `ring_matrix_map SND (g0:e2_ad^2^2):e2_fa^2^2`]
   FINITE_ADELE_GL2_IWASAWA) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; ADELICGL2_SND_GL] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:e2_fa^2^2`
   (X_CHOOSE_THEN `c:e2_fa^2^2` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(c:e2_fa^2^2) IN
    group_carrier(general_linear_group
     (finite_adele_ring(ring_of_integers (k:A ring))))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(c:e2_fa^2^2) IN
      finite_level_zero (ring_of_integers k)
        (ring_carrier(ring_of_integers (k:A ring)))` THEN
    SIMP_TAC[finite_level_zero; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `h:e2_ad^2^2 = finite_gl_embedding (k:A ring) (c:e2_fa^2^2)` THEN
  SUBGOAL_THEN
   `(h:e2_ad^2^2) IN finite_adelic_gl_subgroup k /\
    h IN group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_map SND h = (c:e2_fa^2^2)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC STF_FINITE_GL_EMBEDDING_IN_FINITE THEN ASM_REWRITE_TAC[];
      SIMP_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM]];
    ALL_TAC] THEN
  E2_MP_FV RS_TRANSLATE
   ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"; "f0"; "h"] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    EXPAND_TAC "h" THEN REWRITE_TAC[STF_LOCAL_AT_FINITE_GL_EMBEDDING] THEN
    MP_TAC(ISPECL [`k:A ring`; `c:e2_fa^2^2`]
      FINITE_LEVEL_ZERO_CARRIER_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `U1:e2_ad^2^2->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `f1 = \gx:e2_ad^2^2.
            if gx IN group_carrier(general_linear_group(adele_ring k))
            then (f0:e2_ad^2^2->complex)
                   (ring_matrix_mul (adele_ring (k:A ring)) gx h)
            else Cx(&0)` THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (g0:e2_ad^2^2)
      (ring_matrix_inv (adele_ring k) (h:e2_ad^2^2)) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GPSD_GL_MUL; GPSD_GL_INV]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`U1:e2_ad^2^2->bool`; `f1:e2_ad^2^2->complex`;
    `ring_matrix_mul (adele_ring (k:A ring)) (g0:e2_ad^2^2)
       (ring_matrix_inv (adele_ring k) (h:e2_ad^2^2))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `f0:e2_ad^2^2->complex`;
      `ring_matrix_mul (adele_ring (k:A ring)) (g0:e2_ad^2^2)
         (ring_matrix_inv (adele_ring k) (h:e2_ad^2^2))`;
      `h:e2_ad^2^2`] RS_WHITTAKER_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GPSD_GL_MUL_INV_CANCEL];
    ALL_TAC] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN REWRITE_TAC[GPSD_LOCAL_AT] THEN
  SUBGOAL_THEN
   `ring_matrix_map SND
      (ring_matrix_mul (adele_ring (k:A ring)) (g0:e2_ad^2^2)
        (ring_matrix_inv (adele_ring k) (h:e2_ad^2^2))):e2_fa^2^2 = b`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `group_homomorphism
       (general_linear_group(adele_ring (k:A ring)),
        general_linear_group(finite_adele_ring(ring_of_integers k)))
       (ring_matrix_map SND:e2_ad^2^2->e2_fa^2^2)`
    MP_TAC THENL
     [REWRITE_TAC[adele_ring] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
      REWRITE_TAC[RING_HOMOMORPHISM_SND];
      ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[GPSD_GL_INV] THEN
    MATCH_MP_TAC(e2_gl_rule
     `!G (x:A) y.
         x IN group_carrier G /\ y IN group_carrier G
         ==> group_mul G (group_mul G x y) (group_inv G y) = x`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
    ADELICGL2_RING_HOMOMORPHISM_EVAL) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(ACCEPT_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_0));;

(* ------------------------------------------------------------------------- *)
(* First half of the step at a prime v: a point with nonzero coefficient     *)
(* whose component at v is upper triangular is replaced by one whose         *)
(* component at v is diag(a,1) (the scalar and the unipotent factor are      *)
(* moved to the left: RS_WHITTAKER_CENTRE, RS_WHITTAKER_UNIPOTENT); the      *)
(* other components do not change.                                           *)
(* ------------------------------------------------------------------------- *)

let E2_NORMAL_STEP_DIAGONAL = prove
 (e2_tm
  `!(k:A ring) alpha beta s0 xc U s chis tb f v (gx:e2_ad^2^2).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis tb /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        gx IN GA /\ ~(WH f gx = Cx(&0)) /\
        (LA v gx)$2$1 = ring_0 (KV v)
        ==> ?gy a.
              gy IN GA /\ ~(WH f gy = Cx(&0)) /\
              ring_unit (KV v) a /\
              LA v gy = DG v a /\
              !p. prime_ideal (ring_of_integers k) p /\
                  ~(p = {ring_0 k}) /\ ~(p = v)
                  ==> LA p gy = LA p gx`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] E2_LOCAL_AT_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lin")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (LABEL_TAC "lmul")))) THEN
  SUBGOAL_THEN (e2_tm `LA v (gx:e2_ad^2^2) IN GLV v`) ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `gx:e2_ad^2^2`] E2_PEEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:e2_ad^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (ASSUME_TAC o CONJUNCT1))))) THEN
  SUBGOAL_THEN
   (e2_tm `?x11 x12 x22.
              LA v (gx:e2_ad^2^2) = ring_mat2 x11 x12 (ring_0 (KV v)) x22`)
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [e2_tm `(LA v (gx:e2_ad^2^2))$1$1`; e2_tm `(LA v (gx:e2_ad^2^2))$1$2`;
      e2_tm `(LA v (gx:e2_ad^2^2))$2$2`] THEN
    GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (e2_tm `ring_unit (KV v) (x11:e2_lf) /\
           (x12:e2_lf) IN ring_carrier (KV v) /\
           ring_unit (KV v) (x22:e2_lf)`)
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC (e2_tm `LA v (gx:e2_ad^2^2) IN GLV v`) THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (e2_tm `ring_unit (KV v)
             (ring_mul (KV v) x11 (ring_inv (KV v) (x22:e2_lf))) /\
           ring_mul (KV v) x12 (ring_inv (KV v) (x22:e2_lf)) IN
           ring_carrier (KV v)`)
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV; RING_MUL; RING_INV;
                 RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [e2_tm `KV (v:A->bool)`; `x11:e2_lf`; `x12:e2_lf`; `x22:e2_lf`]
    RING_MAT2_UPPER_FACTORIZATION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   (e2_tm `a0:e2_lf = ring_mul (KV v) x11 (ring_inv (KV v) x22)`) THEN
  ABBREV_TAC
   (e2_tm `b0:e2_lf = ring_mul (KV v) x12 (ring_inv (KV v) x22)`) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   (e2_tm `ring_mat2 x22 (ring_0 (KV v)) (ring_0 (KV v)) (x22:e2_lf) IN
           GLV v /\
           UN v (b0:e2_lf) IN GLV v /\ DG v (a0:e2_lf) IN GLV v`)
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (e2_tm
     `MA (JV v (ring_mat2 x22 (ring_0 (KV v)) (ring_0 (KV v)) (x22:e2_lf)))
         (MA (JV v (UN v (b0:e2_lf))) (MA y (JV v (DG v (a0:e2_lf))))) =
      (gx:e2_ad^2^2)`)
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN
    UNDISCH_THEN (e2_tm `MA y (JV v (LA v (gx:e2_ad^2^2))) = gx`)
     (fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[E2_EMBED_MUL; GENERAL_LINEAR_GROUP_MUL_IN] THEN
    MATCH_MP_TAC E2_GL_SHUFFLE_LEFT THEN ASM_SIMP_TAC[E2_EMBED_IN] THEN
    CONJ_TAC THEN MATCH_MP_TAC E2_LOCAL_TRIVIAL_COMMUTES THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (e2_tm `MA y (JV v (DG v (a0:e2_lf))) IN GA`) ASSUME_TAC THENL
   [ASM_SIMP_TAC[GPSD_GL_MUL; E2_EMBED_IN]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [e2_tm `MA y (JV v (DG v (a0:e2_lf)))`; `a0:e2_lf`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC (e2_tm `~(WH f (gx:e2_ad^2^2) = Cx(&0))`) THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `gx:e2_ad^2^2`)) THEN
    W(fun gl -> MP_TAC(ISPECL
       (map (e2_fv gl)
          ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"; "f";
           "v"; "x22"] @
        [e2_tm `MA (JV v (UN v (b0:e2_lf))) (MA y (JV v (DG v (a0:e2_lf))))`])
       E2_WHITTAKER_LOCAL_SCALAR)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GPSD_GL_MUL; E2_EMBED_IN]; DISCH_THEN SUBST1_TAC] THEN
    W(fun gl -> MP_TAC(ISPECL
       (map (e2_fv gl)
          ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"; "f";
           "v"; "b0"] @
        [e2_tm `MA y (JV v (DG v (a0:e2_lf)))`])
       E2_WHITTAKER_LOCAL_UNIPOTENT)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO];
    ASM_SIMP_TAC[E2_EMBED_IN; GPSD_LOCAL_AT_EMBED; RING_OF_INTEGERS;
                 RING_MATRIX_MUL_LID; RING_MATRIX_MAT2; RING_0; RING_1;
                 RING_UNIT_IN_CARRIER];
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] E2_LOCAL_AT_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[E2_EMBED_IN; GPSD_LOCAL_AT_EMBED; RING_OF_INTEGERS] THEN
    MATCH_MP_TAC(e2_gl_rule
     `!G (x:A). x IN group_carrier G
                ==> group_mul G x (group_id G) = x`) THEN
    ASM_SIMP_TAC[]]);;

(* The members of the bad set of a level are nonzero primes.                 *)

let E2_LEVEL_PRIMES = prove
 (`!(k:A ring) s U v.
        cbd_level k s U /\ v IN s
        ==> prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_level] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPEC `v:A->bool` o el 4 o CONJUNCTS) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Second half of the step at v, the conductor: at a point whose component   *)
(* at v is diag(a,1) and whose coefficient is not 0, the element a becomes   *)
(* integral after multiplication by a power of the uniformizer (the member   *)
(* is invariant under n(b) for b in pu^e O_v, which multiplies the           *)
(* coefficient by the character at a * b).                                   *)
(* ------------------------------------------------------------------------- *)

let E2_NORMAL_CONDUCTOR = prove
 (e2_tm
  `!(k:A ring) alpha beta s0 xc U s chis tb f v pu (a:e2_lf) (gx:e2_ad^2^2).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis tb /\
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        ~(number_field_different (subfield_generated k {},k) I SUBSET v) /\
        ring_irreducible (OV v) pu /\
        gx IN GA /\ ~(WH f gx = Cx(&0)) /\
        ring_unit (KV v) a /\ LA v gx = DG v a
        ==> ?e. ring_mul (KV v) a (FR v (ring_pow (OV v) pu e)) IN O1 v`,
  REPEAT STRIP_TAC THEN
  E2_MP_FV E2_LEVEL_LOCAL_EXPONENT ["k"; "s"; "U"; "v"; "pu"] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:num` THEN
  DISCH_THEN(LABEL_TAC "exp") THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
    E2_LOCAL_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`;
                 `pu:num->A->bool`; `e:num`] E2_LOCAL_POW_UNIT) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN (e2_tm `(pu:num->A->bool) IN ring_carrier (OV v)`)
  ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN
   (e2_tm `ring_homomorphism (OV v,KV v) (FR (v:A->bool))`)
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   (e2_tm `!z:num->A->bool. z IN ring_carrier (OV v)
                            ==> FR v z IN ring_carrier (KV v)`)
  ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  MATCH_MP_TAC E2_CONDUCTOR THEN EXISTS_TAC `pu:num->A->bool` THEN
  ASM_SIMP_TAC[RING_UNIT_MUL] THEN
  X_GEN_TAC `c:num->A->bool` THEN DISCH_TAC THEN
  REMOVE_THEN "exp" (MP_TAC o SPECL [`e:num`; `c:num->A->bool`]) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   (e2_tm `FR v (ring_mul (OV v) (ring_pow (OV v) pu e) (c:num->A->bool)) IN
           ring_carrier (KV v)`)
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   (e2_tm
     `ring_mul (KV v) (ring_mul (KV v) a (FR v (ring_pow (OV v) pu e)))
                      (FR v (c:num->A->bool)) =
      ring_mul (KV v) a (FR v (ring_mul (OV v) (ring_pow (OV v) pu e) c))`)
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_POW]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
    ASM_SIMP_TAC[RING_POW; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC
   (e2_tm `bc:e2_lf =
           FR v (ring_mul (OV v) (ring_pow (OV v) pu e) (c:num->A->bool))`)
  THEN
  W(fun gl -> MP_TAC(ISPECL
     (map (e2_fv gl)
        ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"; "f";
         "gx"] @
      [e2_tm `JV v (UN v (bc:e2_lf))`])
     RS_WHITTAKER_INVARIANT)) THEN
  ASM_REWRITE_TAC[] THEN
  W(fun gl -> MP_TAC(ISPECL
     (map (e2_fv gl)
        ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"; "f";
         "v"; "a"; "bc"; "gx"])
     E2_WHITTAKER_POINT_UNIPOTENT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC (e2_tm `~(WH f (gx:e2_ad^2^2) = Cx(&0))`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Second half of the step at a prime v of s: the point is multiplied on     *)
(* the right by j_v(diag(q,1)), q = pu^e, and the member is translated by    *)
(* the inverse (RS_TRANSLATE, RS_WHITTAKER_TRANSLATE): the component at v    *)
(* becomes diag(a * q,1) with a * q integral (E2_NORMAL_CONDUCTOR), the      *)
(* other components and the value of the coefficient do not change.          *)
(* ------------------------------------------------------------------------- *)

let E2_NORMAL_STEP_INTEGRAL = prove
 (e2_tm
  `!(k:A ring) alpha beta s0 xc U s chis tb f v (a:e2_lf) (gx:e2_ad^2^2).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis tb /\
        v IN s /\
        ~(number_field_different (subfield_generated k {},k) I SUBSET v) /\
        gx IN GA /\ ~(WH f gx = Cx(&0)) /\
        ring_unit (KV v) a /\ LA v gx = DG v a
        ==> ?U' f' gy a'.
              cbd_level k s U' /\
              f' IN cbd_class_space k s0 xc U' s chis tb /\
              gy IN GA /\ ~(WH f' gy = Cx(&0)) /\
              ring_unit (KV v) a' /\ a' IN O1 v /\
              LA v gy = DG v a' /\
              !p. prime_ideal (ring_of_integers k) p /\
                  ~(p = {ring_0 k}) /\ ~(p = v)
                  ==> LA p gy = LA p gx`,
  REPEAT STRIP_TAC THEN
  E2_MP_FV E2_LEVEL_PRIMES ["k"; "s"; "U"; "v"] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
    E2_LOCAL_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `pu:num->A->bool` o
    MATCH_MP DVR_EXISTS_IRREDUCIBLE) THEN
  E2_MP_FV E2_NORMAL_CONDUCTOR
   ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"; "f"; "v";
    "pu"; "a"; "gx"] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`;
                 `pu:num->A->bool`; `e:num`] E2_LOCAL_POW_UNIT) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  ABBREV_TAC (e2_tm `q:e2_lf = FR v (ring_pow (OV v) pu e)`) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   (e2_tm `ring_unit (KV v) (ring_inv (KV v) (q:e2_lf)) /\
           ring_unit (KV v) (ring_mul (KV v) a (q:e2_lf)) /\
           (q:e2_lf) IN ring_carrier (KV v) /\
           (a:e2_lf) IN ring_carrier (KV v) /\
           ring_inv (KV v) (q:e2_lf) IN ring_carrier (KV v)`)
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_INV; RING_UNIT_MUL; RING_UNIT_IN_CARRIER;
                 RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (e2_tm `DG v (q:e2_lf) IN GLV v /\
           DG v (ring_inv (KV v) (q:e2_lf)) IN GLV v /\
           ML v (DG v q) (DG v (ring_inv (KV v) (q:e2_lf))) =
           ring_matrix_1 (KV v) /\
           ML v (DG v (a:e2_lf)) (DG v (q:e2_lf)) =
           DG v (ring_mul (KV v) a q)`)
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1; RING_0;
                 RING_MATRIX_MUL_MAT2; RING_1; RING_MATRIX_1_MAT2;
                 RING_MUL_RINV; RING_MUL_LZERO; RING_MUL_RZERO;
                 RING_MUL_LID; RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (e2_tm `JV v (DG v (q:e2_lf)) IN GA /\
           JV v (DG v (ring_inv (KV v) (q:e2_lf))) IN GA /\
           JV v (DG v (ring_inv (KV v) (q:e2_lf))) IN
           finite_adelic_gl_subgroup k`)
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL]; ALL_TAC] THEN
  SUBGOAL_THEN
   (e2_tm `MA (JV v (DG v (q:e2_lf)))
              (JV v (DG v (ring_inv (KV v) (q:e2_lf)))) =
           ring_matrix_1 (adele_ring k)`)
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[E2_EMBED_MUL_SYM; E2_EMBED_ID]; ALL_TAC] THEN
  SUBGOAL_THEN
   (e2_tm `MA (MA gx (JV v (DG v (q:e2_lf))))
              (JV v (DG v (ring_inv (KV v) (q:e2_lf)))) = gx`)
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `gx:e2_ad^2^2`; e2_tm `JV v (DG v (q:e2_lf))`;
      e2_tm `JV v (DG v (ring_inv (KV v) (q:e2_lf)))`]
     GPSD_GL_MUL_ASSOC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(e2_gl_rule
     `!G (x:A). x IN group_carrier G
                ==> group_mul G x (group_id G) = x`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (e2_tm `MA gx (JV v (DG v (q:e2_lf))) IN GA`) ASSUME_TAC THENL
   [ASM_SIMP_TAC[GPSD_GL_MUL]; ALL_TAC] THEN
  W(fun gl -> MP_TAC(ISPECL
     (map (e2_fv gl)
        ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"; "f"] @
      [e2_tm `JV v (DG v (ring_inv (KV v) (q:e2_lf)))`])
     RS_TRANSLATE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(P:A->bool = v)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((v:A->bool) IN s)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GPSD_LOCAL_AT_EMBED; RING_OF_INTEGERS;
                 STF_LOCAL_INTEGRAL_SET_ID];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `U1:e2_ad^2^2->bool` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`U1:e2_ad^2^2->bool`;
    e2_tm `\gx:e2_ad^2^2.
              if gx IN GA
              then (f:e2_ad^2^2->complex)
                     (MA gx (JV v (DG v (ring_inv (KV v) (q:e2_lf)))))
              else Cx(&0)`;
    e2_tm `MA gx (JV v (DG v (q:e2_lf)))`;
    e2_tm `ring_mul (KV v) a (q:e2_lf)`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL
     [`k:A ring`; `f:e2_ad^2^2->complex`;
      e2_tm `MA gx (JV v (DG v (q:e2_lf)))`;
      e2_tm `JV v (DG v (ring_inv (KV v) (q:e2_lf)))`]
     RS_WHITTAKER_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] E2_LOCAL_AT_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GPSD_LOCAL_AT_EMBED; RING_OF_INTEGERS];
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] E2_LOCAL_AT_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GPSD_LOCAL_AT_EMBED; RING_OF_INTEGERS] THEN
    MATCH_MP_TAC(e2_gl_rule
     `!G (x:A). x IN group_carrier G
                ==> group_mul G x (group_id G) = x`) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The normal position, by induction over the finite subsets t of s: the     *)
(* components at the primes of t are diag(a,1) with a integral, the          *)
(* components at the other primes are still upper triangular.                *)
(* ------------------------------------------------------------------------- *)

let E2_NORMAL_POSITION = prove
 (e2_tm
  `!(k:A ring) alpha beta s0 xc U s chis tb.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        (!v. v IN s
             ==> ~(number_field_different (subfield_generated k {},k) I
                   SUBSET v)) /\
        ~(cbd_class_space k s0 xc U s chis tb SUBSET {(\gx. Cx(&0))})
        ==> ?U2 f2 (gs:e2_ad^2^2).
              cbd_level k s U2 /\
              f2 IN cbd_class_space k s0 xc U2 s chis tb /\
              gs IN GA /\ ~(WH f2 gs = Cx(&0)) /\
              !v. v IN s
                  ==> ?a. ring_unit (KV v) a /\ a IN O1 v /\
                          LA v gs = DG v a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   (e2_tm
    `!t. FINITE t
         ==> t SUBSET s
             ==> ?U' f' (g':e2_ad^2^2).
                   cbd_level (k:A ring) s U' /\
                   f' IN cbd_class_space k s0 xc U' s chis tb /\
                   g' IN GA /\ ~(WH f' g' = Cx(&0)) /\
                   (!v. v IN t
                        ==> ?a. ring_unit (KV v) a /\ a IN O1 v /\
                                LA v g' = DG v a) /\
                   (!p. prime_ideal (ring_of_integers k) p /\
                        ~(p = {ring_0 k}) /\ ~(p IN t)
                        ==> (LA p g')$2$1 = ring_0 (KV p))`)
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY; EMPTY_SUBSET] THEN
      E2_MP_FV E2_NORMAL_START
       ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"] THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`w:A->bool`; `t:(A->bool)->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    STRIP_TAC THEN REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `U1:e2_ad^2^2->bool`
     (X_CHOOSE_THEN `f1:e2_ad^2^2->complex`
       (X_CHOOSE_THEN `g1:e2_ad^2^2` MP_TAC))) THEN
    REPLICATE_TAC 4 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dg") (LABEL_TAC "ut")) THEN
    E2_MP_FV E2_LEVEL_PRIMES ["k"; "s"; "U"; "w"] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    E2_MP_FV E2_NORMAL_STEP_DIAGONAL
     ["k"; "alpha"; "beta"; "s0"; "xc"; "U1"; "s"; "chis"; "tb"; "f1";
      "w"; "g1"] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "ut" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g2:e2_ad^2^2`
     (X_CHOOSE_THEN `a2:e2_lf` STRIP_ASSUME_TAC)) THEN
    E2_MP_FV E2_NORMAL_STEP_INTEGRAL
     ["k"; "alpha"; "beta"; "s0"; "xc"; "U1"; "s"; "chis"; "tb"; "f1";
      "w"; "a2"; "g2"] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `U3:e2_ad^2^2->bool`
     (X_CHOOSE_THEN `f3:e2_ad^2^2->complex`
       (X_CHOOSE_THEN `g3:e2_ad^2^2`
         (X_CHOOSE_THEN `a3:e2_lf` STRIP_ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC
     [`U3:e2_ad^2^2->bool`; `f3:e2_ad^2^2->complex`; `g3:e2_ad^2^2`] THEN
    ASM_REWRITE_TAC[IN_INSERT] THEN CONJ_TAC THENL
     [X_GEN_TAC `v:A->bool` THEN
      ASM_CASES_TAC `v:A->bool = w` THEN ASM_REWRITE_TAC[] THENL
       [EXISTS_TAC `a3:e2_lf` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(v:A->bool) IN s` ASSUME_TAC THENL
       [UNDISCH_TAC `(t:(A->bool)->bool) SUBSET s` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      E2_MP_FV E2_LEVEL_PRIMES ["k"; "s"; "U"; "v"] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REMOVE_THEN "dg" (MP_TAC o SPEC `v:A->bool`) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:e2_lf` THEN
      STRIP_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `p:A->bool` THEN REWRITE_TAC[DE_MORGAN_THM] THEN
      STRIP_TAC THEN
      REMOVE_THEN "ut" (MP_TAC o SPEC `p:A->bool`) THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `s:(A->bool)->bool`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `cbd_level (k:A ring) s U` THEN SIMP_TAC[cbd_level];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET_REFL] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The cut-offs. The member f2 of the normal position is replaced by a       *)
(* member h whose Whittaker coefficient, at the points with diagonal         *)
(* components diag(a,1) at the primes of s, is the coefficient of f2 where   *)
(* all a lie in a0 v * (1 + pu^m O_v) and 0 elsewhere (RS_WHITTAKER_CUTOFF   *)
(* at one prime after the other).                                            *)
(* ========================================================================= *)

let E2_COND_COND = prove
 (`!p q (x:A) y.
        (if p then (if q then x else y) else y) = (if p /\ q then x else y)`,
  REPEAT GEN_TAC THEN MAP_EVERY ASM_CASES_TAC [`p:bool`; `q:bool`] THEN
  ASM_REWRITE_TAC[]);;

(* The coefficient of the zero function is 0.                                *)

let E2_WHITTAKER_ZERO = prove
 (`!(k:A ring) (gx:e2_ad^2^2). cbd_whittaker k (\x. Cx(&0)) gx = Cx(&0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_whittaker; whittaker_coefficient; COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0]);;

(* ------------------------------------------------------------------------- *)
(* The central character of a nonzero class space has a modulus (the tree    *)
(* theorem EXISTS_HAS_MODULUS_OF_IS_AUTOMORPHIC_FN_AT_OF_CONTINUOUS: the     *)
(* members are continuous automorphic functions that vanish outside GL2).    *)
(* ------------------------------------------------------------------------- *)

let E2_CLASS_SPACE_HAS_MODULUS = prove
 (`!(k:A ring) s0 xc U s chis tb f.
        number_field k /\ hecke_character k xc /\
        f IN cbd_class_space k s0 xc U s chis tb /\
        ~(f = (\gx. Cx(&0)))
        ==> ?md. has_modulus k xc md`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[cbd_class_space; IN_ELIM_THM; production_pins_of;
              isotypic_cusp_form_at; adelic_cusp_form] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EXISTS_HAS_MODULUS_OF_IS_AUTOMORPHIC_FN_AT_OF_CONTINUOUS THEN
  MAP_EVERY EXISTS_TAC
   [`s0:e2_ad^2^2->bool`; `f:e2_ad^2^2->complex`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `hecke_character (k:A ring) xc` THEN
    SIMP_TAC[hecke_character];
    ALL_TAC] THEN
  UNDISCH_TAC `~(f = (\gx:e2_ad^2^2. Cx(&0)))` THEN
  REWRITE_TAC[FUN_EQ_THM; NOT_FORALL_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g0:e2_ad^2^2` THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* RS_WHITTAKER_CUTOFF at the points whose component at v is diag(a,1)       *)
(* (through the peel gx = y * j_v(diag(a,1)) with y trivial at v), with the  *)
(* coefficient written as cbd_whittaker.                                     *)
(* ------------------------------------------------------------------------- *)

let E2_CUTOFF_POINT = prove
 (e2_tm
  `!(k:A ring) alpha beta s0 xc md U s tb v pu (a0:e2_lf) f.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s U /\
        v IN s /\ ring_irreducible (OV v) pu /\ ring_unit (KV v) a0 /\
        f IN cbd_class_space k s0 xc U s (cbd_ktypes k) tb
        ==> ?m0. !m. m0 <= m
                     ==> ?U' f'.
                           cbd_level k s U' /\ U' SUBSET U /\
                           f' IN cbd_class_space k s0 xc U' s
                                   (cbd_ktypes k) tb /\
                           !(gx:e2_ad^2^2) a.
                              gx IN GA /\ ring_unit (KV v) a /\
                              LA v gx = DG v a
                              ==> WH f' gx =
                                  if ?c. c IN ring_carrier (OV v) /\
                                         a = ring_mul (KV v) a0
                                              (ring_add (KV v) (ring_1 (KV v))
                                                (FR v (ring_mul (OV v)
                                                  (ring_pow (OV v) pu m) c)))
                                  then WH f gx else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  E2_MP_FV RS_WHITTAKER_CUTOFF
   ["k"; "alpha"; "beta"; "s0"; "xc"; "md"; "U"; "s"; "tb"; "v"; "pu";
    "a0"; "f"] THEN
  ASM_REWRITE_TAC[GSYM E2_WHITTAKER_REGISTRY;
                  CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m0:num` THEN
  DISCH_THEN(fun th ->
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN MP_TAC(SPEC `m:num` th)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `U1:e2_ad^2^2->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f1:e2_ad^2^2->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`gx:e2_ad^2^2`; `a:e2_lf`] THEN STRIP_TAC THEN
  E2_MP_FV E2_LEVEL_PRIMES ["k"; "s"; "U"; "v"] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `gx:e2_ad^2^2`] E2_PEEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:e2_ad^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC))))) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The cut-offs at all primes of s, by induction over the finite subsets t   *)
(* of s; the exponents mm v can be taken above given bounds m2 v.            *)
(* ------------------------------------------------------------------------- *)

let E2_CUTOFF_ALL = prove
 (e2_tm
  `!(k:A ring) alpha beta s0 xc md U s tb f pu (a0:(A->bool)->e2_lf)
    (m2:(A->bool)->num).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s (cbd_ktypes k) tb /\
        (!v. v IN s
             ==> ring_irreducible (OV v) (pu v) /\ ring_unit (KV v) (a0 v))
        ==> ?U3 h mm.
              cbd_level k s U3 /\
              h IN cbd_class_space k s0 xc U3 s (cbd_ktypes k) tb /\
              (!v. v IN s ==> m2 v <= mm v) /\
              !(gx:e2_ad^2^2).
                 gx IN GA /\
                 (!v. v IN s ==> ?a. ring_unit (KV v) a /\ LA v gx = DG v a)
                 ==> WH h gx =
                     if !v. v IN s
                            ==> ?c. c IN ring_carrier (OV v) /\
                                    LA v gx =
                                    DG v (ring_mul (KV v) (a0 v)
                                           (ring_add (KV v) (ring_1 (KV v))
                                             (FR v (ring_mul (OV v)
                                               (ring_pow (OV v) (pu v) (mm v))
                                               c))))
                     then WH f gx else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   (e2_tm
    `!t. FINITE t
         ==> t SUBSET s
             ==> ?U3 h mm.
                   cbd_level (k:A ring) s U3 /\
                   h IN cbd_class_space k s0 xc U3 s (cbd_ktypes k) tb /\
                   (!v. v IN t ==> (m2:(A->bool)->num) v <= mm v) /\
                   !(gx:e2_ad^2^2).
                      gx IN GA /\
                      (!v. v IN t
                           ==> ?a. ring_unit (KV v) a /\ LA v gx = DG v a)
                      ==> WH h gx =
                          if !v. v IN t
                                 ==> ?c. c IN ring_carrier (OV v) /\
                                         LA v gx =
                                         DG v (ring_mul (KV v) (a0 v)
                                           (ring_add (KV v) (ring_1 (KV v))
                                             (FR v (ring_mul (OV v)
                                               (ring_pow (OV v) (pu v) (mm v))
                                               c))))
                          then WH f gx else Cx(&0)`)
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `s:(A->bool)->bool`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `cbd_level (k:A ring) s U` THEN SIMP_TAC[cbd_level];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET_REFL] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`U:e2_ad^2^2->bool`; `f:e2_ad^2^2->complex`; `m2:(A->bool)->num`] THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`w:A->bool`; `t:(A->bool)->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U1:e2_ad^2^2->bool`
   (X_CHOOSE_THEN `h1:e2_ad^2^2->complex`
     (X_CHOOSE_THEN `m1:(A->bool)->num` MP_TAC))) THEN
  REPLICATE_TAC 2 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "le") (LABEL_TAC "fm")) THEN
  SUBGOAL_THEN `!v:A->bool. v IN t ==> ~(v = w)` ASSUME_TAC THENL
   [X_GEN_TAC `v:A->bool` THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((w:A->bool) IN t)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(fun gl -> MP_TAC(ISPECL
     (map (e2_fv gl)
        ["k"; "alpha"; "beta"; "s0"; "xc"; "md"; "U1"; "s"; "tb"; "w"] @
      [`(pu:(A->bool)->num->A->bool) w`; `(a0:(A->bool)->e2_lf) w`;
       `h1:e2_ad^2^2->complex`])
     E2_CUTOFF_POINT)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:num`
   (MP_TAC o SPEC `m0 + (m2:(A->bool)->num) w`)) THEN
  REWRITE_TAC[LE_ADD] THEN
  DISCH_THEN(X_CHOOSE_THEN `U3:e2_ad^2^2->bool`
   (X_CHOOSE_THEN `h3:e2_ad^2^2->complex` MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fw")))) THEN
  MAP_EVERY EXISTS_TAC
   [`U3:e2_ad^2^2->bool`; `h3:e2_ad^2^2->complex`;
    `\v:A->bool. if v = w then m0 + (m2:(A->bool)->num) w
                 else (m1:(A->bool)->num) v`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `v:A->bool` THEN REWRITE_TAC[IN_INSERT] THEN
    ASM_CASES_TAC `v:A->bool = w` THEN ASM_REWRITE_TAC[LE_ADDR] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `gx:e2_ad^2^2` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a:e2_lf` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  REMOVE_THEN "fw" (MP_TAC o SPECL [`gx:e2_ad^2^2`; `a:e2_lf`]) THEN
  ASM_REWRITE_TAC[RING_MAT2_EQ] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "fm" (MP_TAC o SPEC `gx:e2_ad^2^2`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[E2_COND_COND]);;

(* ========================================================================= *)
(* The average over K1(N) modulo K(N) (both inside the finite adelic         *)
(* group) of the translates of the cut-off member, and the value of its      *)
(* Whittaker coefficient at the point of the normal position.                *)
(* ========================================================================= *)

(* The members of a class space are right invariant under the level.         *)

let E2_CLASS_SPACE_INVARIANT = prove
 (`!(k:A ring) s0 xc U s chis tb f (gx:e2_ad^2^2) y.
        f IN cbd_class_space k s0 xc U s chis tb /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\ y IN U
        ==> f(ring_matrix_mul (adele_ring k) gx y) = f gx`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[cbd_class_space; production_pins_of; isotypic_cusp_form_at;
              IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    free_in `U:e2_ad^2^2->bool` (concl th))) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finite sums of members of a class space (in the form of the statement     *)
(* RS_WHITTAKER_VSUM, with coefficients 1), from GPS_CLASS_SUBSPACE.         *)
(* ------------------------------------------------------------------------- *)

let E2_CLASS_SPACE_VSUM = prove
 (`!(k:A ring) s0 xc s lev tb n (fj:num->e2_ad^2^2->complex).
        number_field k /\ hecke_character k xc /\ cbd_level k s lev /\
        (!j. j < n
             ==> fj j IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
        ==> (\x. vsum {j | j < n} (\j. Cx(&1) * fj j x)) IN
            cbd_class_space k s0 xc lev s (cbd_ktypes k) tb`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  E2_MP_FV GPS_CLASS_SUBSPACE ["k"; "s0"; "xc"; "s"; "lev"; "tb"] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zero")
   (CONJUNCTS_THEN2 (LABEL_TAC "add") (LABEL_TAC "mul"))) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[LT; EMPTY_GSPEC; VSUM_CLAUSES; COMPLEX_VEC_0] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `{j | j < SUC n} = n INSERT {j | j < n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM; LT]; ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  USE_THEN "add" (MP_TAC o SPECL
   [`\a:e2_ad^2^2. Cx(&1) * (fj:num->e2_ad^2^2->complex) n a`;
    `\x:e2_ad^2^2.
        vsum {j | j < n}
             (\j. Cx(&1) * (fj:num->e2_ad^2^2->complex) j x)`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [USE_THEN "mul" (MP_TAC o SPECL
     [`Cx(&1)`; `(fj:num->e2_ad^2^2->complex) n`]) THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[LT];
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_imp o concl)) THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[LT]]);;

(* ------------------------------------------------------------------------- *)
(* The average: for representatives rep j (j < n) of K1(N) modulo K(N), the  *)
(* sum of the translates of a member h at the level K(N) by the rep j is a   *)
(* member at the level K(N) (STF_TRANSLATE_SHRINK with the normality of      *)
(* K(N) in K1(N)), right invariant under K1(N), with Whittaker coefficient   *)
(* the sum of the coefficients of h at the translated points                 *)
(* (RS_WHITTAKER_VSUM, RS_WHITTAKER_TRANSLATE).                              *)
(* ------------------------------------------------------------------------- *)

let E2_AVERAGE = prove
 (e2_tm
  `!(k:A ring) alpha beta s0 xc s N tb h n (rep:num->e2_ad^2^2).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s (KM N) /\
        h IN cbd_class_space k s0 xc (KM N) s (cbd_ktypes k) tb /\
        (!j. j < n ==> rep j IN K1M N) /\
        (!x. x IN K1M N ==> ?!j. j < n /\ MA (IA (rep j)) x IN KM N)
        ==> ?fav. fav IN cbd_class_space k s0 xc (KM N) s (cbd_ktypes k) tb /\
                  (!gx y. gx IN GA /\ y IN K1M N
                          ==> fav (MA gx y) = fav gx) /\
                  (!gx. gx IN GA
                        ==> WH fav gx =
                            vsum {j | j < n} (\j. WH h (MA gx (rep j))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:A->bool`] E2_LEVEL_GROUPS) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   (e2_tm `(!x:e2_ad^2^2. x IN K1M N ==> x IN GA) /\
           (!x:e2_ad^2^2. x IN K1M N
                          ==> x IN finite_adelic_gl_subgroup (k:A ring))`)
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o check (fun th ->
        can (find_term (fun t ->
          is_const t && fst(dest_const t) = "adelic_level_one"))
            (concl th))) THEN
      REWRITE_TAC[SUBSET];
      SIMP_TAC[IN_INTER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (e2_tm `!(z:e2_ad^2^2) w.
              z IN GA /\ w IN KM N
              ==> (h:e2_ad^2^2->complex) (MA z w) = h z`)
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    W(fun gl -> MP_TAC(ISPECL
       [e2_fv gl "k"; e2_fv gl "s0"; e2_fv gl "xc";
        e2_tm `KM (N:A->bool)`; e2_fv gl "s"; `cbd_ktypes (k:A ring)`;
        e2_fv gl "tb"; e2_fv gl "h"; e2_fv gl "z"; e2_fv gl "w"]
       E2_CLASS_SPACE_INVARIANT)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (e2_tm
    `?fj. (!j. j < (n:num)
               ==> fj j IN cbd_class_space (k:A ring) s0 xc (KM N) s
                             (cbd_ktypes k) tb) /\
          (!j (x:e2_ad^2^2).
               x IN GA
               ==> fj j x =
                   (h:e2_ad^2^2->complex)
                     (MA x ((rep:num->e2_ad^2^2) j))) /\
          (!j gx. j < n /\ gx IN GA
                  ==> WH (fj j) gx = WH h (MA gx (rep j)))`)
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     (e2_tm `\(j:num) (gx:e2_ad^2^2).
                if gx IN GA
                then (h:e2_ad^2^2->complex) (MA gx (rep j)) else Cx(&0)`) THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      W(fun gl -> MP_TAC(ISPECL
         [e2_fv gl "k"; e2_fv gl "alpha"; e2_fv gl "beta"; e2_fv gl "s0";
          e2_fv gl "xc"; e2_tm `KM (N:A->bool)`; e2_fv gl "s";
          `cbd_ktypes (k:A ring)`; e2_fv gl "tb"; e2_fv gl "h";
          `(rep:num->e2_ad^2^2) j`; e2_tm `KM (N:A->bool)`; e2_fv gl "s"]
         STF_TRANSLATE_SHRINK)) THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
      ASM_SIMP_TAC[SUBSET_REFL] THEN CONJ_TAC THENL
       [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
        MATCH_MP_TAC E2_LEVEL_ONE_LOCAL_INTEGRAL THEN
        EXISTS_TAC `N:A->bool` THEN ASM_SIMP_TAC[];
        X_GEN_TAC `x:e2_ad^2^2` THEN DISCH_TAC THEN
        MATCH_MP_TAC E2_PRINCIPAL_NORMAL THEN ASM_SIMP_TAC[]];
      SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`j:num`; `gx:e2_ad^2^2`] THEN STRIP_TAC THEN
      MATCH_MP_TAC RS_WHITTAKER_TRANSLATE THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `\x:e2_ad^2^2.
       vsum {j | j < n} (\j. Cx(&1) * (fj:num->e2_ad^2^2->complex) j x)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC E2_CLASS_SPACE_VSUM THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`gx:e2_ad^2^2`; `y:e2_ad^2^2`] THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN (e2_tm `(y:e2_ad^2^2) IN GA /\ MA gx y IN GA`)
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GPSD_GL_MUL]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     (e2_tm `vsum {j | j < n}
                  (\j. (h:e2_ad^2^2->complex)
                         (MA gx (MA y ((rep:num->e2_ad^2^2) j))))`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LID; GPSD_GL_MUL_ASSOC];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     (e2_tm `vsum {j | j < n}
                  (\j. (h:e2_ad^2^2->complex)
                         (MA gx ((rep:num->e2_ad^2^2) j)))`) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group(adele_ring (k:A ring)):(e2_ad^2^2)group`;
        e2_tm `KM (N:A->bool)`; e2_tm `K1M (N:A->bool)`; `n:num`;
        `rep:num->e2_ad^2^2`; `h:e2_ad^2^2->complex`; `gx:e2_ad^2^2`;
        `y:e2_ad^2^2`]
       VSUM_COSET_REPRESENTATIVES_TRANSLATE) THEN
      ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP];
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LID]];
    X_GEN_TAC `gx:e2_ad^2^2` THEN DISCH_TAC THEN
    W(fun gl -> MP_TAC(ISPECL
       [e2_fv gl "k"; e2_fv gl "alpha"; e2_fv gl "beta"; e2_fv gl "s0";
        e2_fv gl "xc"; e2_tm `KM (N:A->bool)`; e2_fv gl "s";
        `cbd_ktypes (k:A ring)`; e2_fv gl "tb"; e2_fv gl "n";
        e2_fv gl "fj"; `\j:num. Cx(&1)`; e2_fv gl "gx"]
       RS_WHITTAKER_VSUM)) THEN
    ASM_REWRITE_TAC[GSYM E2_WHITTAKER_REGISTRY] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* An element of the finite adelic group is the embedding of its finite      *)
(* part (the argument of STF_LEVEL_ELEMENT for any such element).            *)
(* ------------------------------------------------------------------------- *)

let E2_FINITE_ELEMENT = prove
 (`!(k:A ring) (y:e2_ad^2^2).
        y IN finite_adelic_gl_subgroup k
        ==> y IN group_carrier(general_linear_group(adele_ring k)) /\
            ring_matrix_map SND y IN
            group_carrier(general_linear_group
              (finite_adele_ring(ring_of_integers k))) /\
            finite_gl_embedding k (ring_matrix_map SND y) = y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(y:e2_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [FIRST_ASSUM MP_TAC THEN
    SIMP_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ADELICGL2_SND_GL] THEN
  ONCE_REWRITE_TAC[RING_MATRIX_MAP_FST_SND_EQ] THEN
  REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_ADELIC_GL_SUBGROUP_FST]) THEN
  SIMP_TAC[el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)]);;

(* ------------------------------------------------------------------------- *)
(* A level contains the elements of the finite adelic group that are         *)
(* integral outside s and whose embedded components at the primes of s lie   *)
(* in it (STF_LEVEL_MEMBER_LOCAL).                                           *)
(* ------------------------------------------------------------------------- *)

let E2_LEVEL_MEMBER = prove
 (`!(k:A ring) s U (y:e2_ad^2^2).
        cbd_level k s U /\ y IN finite_adelic_gl_subgroup k /\
        (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
             ~(p IN s)
             ==> local_at k p y IN local_integral_set k p) /\
        (!v. v IN s
             ==> finite_gl_embedding k
                   (local_gl_embedding (ring_of_integers k) v
                     (local_at k v y)) IN U)
        ==> y IN U`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP E2_FINITE_ELEMENT) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `U:e2_ad^2^2->bool`;
    `ring_matrix_map SND (y:e2_ad^2^2):e2_fa^2^2`]
   STF_LEVEL_MEMBER_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!p. ((lambda i j. ((ring_matrix_map SND (y:e2_ad^2^2):e2_fa^2^2)$i$j) p)
         :e2_lf^2^2) = local_at (k:A ring) p y`
   (fun th -> REWRITE_TAC[th])
  THENL
   [SIMP_TAC[local_at; CART_EQ; LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  X_GEN_TAC `v:A->bool` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC
   `finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) v
        (local_at k v (y:e2_ad^2^2)))` THEN
  ASM_SIMP_TAC[] THEN
  E2_MP_FV E2_LEVEL_PRIMES ["k"; "s"; "U"; "v"] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GPSD_LOCAL_AT_EMBED; RING_OF_INTEGERS]);;

(* If y commutes with n and x * n = m * x, then x * (y * (n * d)) =          *)
(* m * (x * (y * d)).                                                        *)

let E2_GL_SHUFFLE_MID = prove
 (`!(r:B ring) (x:B^N^N) y n m d.
        x IN group_carrier(general_linear_group r) /\
        y IN group_carrier(general_linear_group r) /\
        n IN group_carrier(general_linear_group r) /\
        m IN group_carrier(general_linear_group r) /\
        d IN group_carrier(general_linear_group r) /\
        ring_matrix_mul r y n = ring_matrix_mul r n y /\
        ring_matrix_mul r x n = ring_matrix_mul r m x
        ==> ring_matrix_mul r x (ring_matrix_mul r y (ring_matrix_mul r n d)) =
            ring_matrix_mul r m
              (ring_matrix_mul r x (ring_matrix_mul r y d))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul r (y:B^N^N) (d:B^N^N) IN
    group_carrier(general_linear_group r)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:B ring`; `m:B^N^N`; `x:B^N^N`;
                 `ring_matrix_mul r (y:B^N^N) (d:B^N^N)`]
    GENERAL_LINEAR_GROUP_MUL_ASSOC) THEN
  MP_TAC(ISPECL [`r:B ring`; `x:B^N^N`; `n:B^N^N`;
                 `ring_matrix_mul r (y:B^N^N) (d:B^N^N)`]
    GENERAL_LINEAR_GROUP_MUL_ASSOC) THEN
  MP_TAC(ISPECL [`r:B ring`; `n:B^N^N`; `y:B^N^N`; `d:B^N^N`]
    GENERAL_LINEAR_GROUP_MUL_ASSOC) THEN
  MP_TAC(ISPECL [`r:B ring`; `y:B^N^N`; `n:B^N^N`; `d:B^N^N`]
    GENERAL_LINEAR_GROUP_MUL_ASSOC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* One step of the evaluation of the coefficient of a member h at the level  *)
(* K(N) at a point gx * kap, where the component of gx at w is diag(a,1)     *)
(* with a integral and the component of kap at w lies in the local group     *)
(* K1(N)_w: kap can be replaced by an element kap' with the same components  *)
(* outside w and with component diag(e,1) at w, e a unit of O_w (the local   *)
(* decomposition x = n(b) * diag(e,1) * dl: the factor j_w(dl) lies in K(N), *)
(* the factor j_w(n(b)) moves to the left of gx as j_w(n(a * b)), where the  *)
(* character is trivial).                                                    *)
(* ------------------------------------------------------------------------- *)

let E2_COEFFICIENT_STEP = prove
 (e2_tm
  `!(k:A ring) alpha beta s0 xc s N chis tb h w (a:e2_lf) (gx:e2_ad^2^2)
    (kap:e2_ad^2^2).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s (KM N) /\
        h IN cbd_class_space k s0 xc (KM N) s chis tb /\
        prime_ideal (ring_of_integers k) w /\ ~(w = {ring_0 k}) /\
        ~(number_field_different (subfield_generated k {},k) I SUBSET w) /\
        gx IN GA /\ ring_unit (KV w) a /\ a IN O1 w /\ LA w gx = DG w a /\
        kap IN GA /\ LA w kap IN local_level_one (ring_of_integers k) w N
        ==> ?kap' e.
              kap' IN GA /\
              (kap IN finite_adelic_gl_subgroup k
               ==> kap' IN finite_adelic_gl_subgroup k) /\
              ring_unit (KV w) e /\ e IN O1 w /\ ring_inv (KV w) e IN O1 w /\
              LA w kap' = DG w e /\
              (!p. prime_ideal (ring_of_integers k) p /\
                   ~(p = {ring_0 k}) /\ ~(p = w)
                   ==> LA p kap' = LA p kap) /\
              WH h (MA gx kap) = WH h (MA gx kap')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `w:A->bool`]
    E2_LOCAL_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   (e2_tm `!z:e2_lf. z IN O1 w ==> z IN ring_carrier (KV w)`)
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subring_of]) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kap:e2_ad^2^2`] E2_PEEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:e2_ad^2^2` MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "peel" o SYM)
     (CONJUNCTS_THEN2 (LABEL_TAC "oth") (LABEL_TAC "fin"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:A->bool`; `w:A->bool`;
                 e2_tm `LA w (kap:e2_ad^2^2)`] E2_LOCAL_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:e2_lf` (X_CHOOSE_THEN `e:e2_lf`
   (X_CHOOSE_THEN `dl:e2_lf^2^2` MP_TAC))) THEN
  REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(fun dec ->
    REMOVE_THEN "peel" (fun peel ->
      LABEL_TAC "rep0" (REWRITE_RULE[dec] peel))) THEN
  SUBGOAL_THEN
   (e2_tm `(b:e2_lf) IN ring_carrier (KV w) /\
           (a:e2_lf) IN ring_carrier (KV w) /\
           ring_mul (KV w) a (b:e2_lf) IN ring_carrier (KV w) /\
           ring_mul (KV w) a (b:e2_lf) IN O1 w`)
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_UNIT_IN_CARRIER] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (e2_tm `UN w (b:e2_lf) IN GLV w /\ DG w (e:e2_lf) IN GLV w /\
           UN w (ring_mul (KV w) a (b:e2_lf)) IN GLV w`)
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (e2_tm `JV w (UN w (b:e2_lf)) IN GA /\ JV w (DG w (e:e2_lf)) IN GA /\
           JV w (dl:e2_lf^2^2) IN GA /\
           JV w (UN w (ring_mul (KV w) a (b:e2_lf))) IN GA /\
           JV w (DG w (e:e2_lf)) IN finite_adelic_gl_subgroup k`)
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[E2_EMBED_IN; ADELICGL2_FGE_LGE_GL]; ALL_TAC] THEN
  SUBGOAL_THEN
   (e2_tm `MA y (JV w (DG w (e:e2_lf))) IN GA /\
           MA gx (MA y (JV w (DG w (e:e2_lf)))) IN GA`)
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GPSD_GL_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   (e2_tm
     `WH h (MA gx (MA y (MA (JV w (UN w b))
                            (MA (JV w (DG w e)) (JV w dl))))) =
      WH h (MA gx (MA y (JV w (DG w (e:e2_lf)))))`)
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     (e2_tm
       `MA gx (MA y (MA (JV w (UN w b)) (MA (JV w (DG w e)) (JV w dl)))) =
        MA (MA (JV w (UN w (ring_mul (KV w) a b)))
               (MA gx (MA y (JV w (DG w (e:e2_lf))))))
           (JV w dl)`)
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       (e2_tm `MA (MA gx (MA y (MA (JV w (UN w b)) (JV w (DG w e)))))
                  (JV w (dl:e2_lf^2^2))`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(e2_gl_rule
         `!G (x:A) y n d l.
             x IN group_carrier G /\ y IN group_carrier G /\
             n IN group_carrier G /\ d IN group_carrier G /\
             l IN group_carrier G
             ==> group_mul G x
                   (group_mul G y (group_mul G n (group_mul G d l))) =
                 group_mul G
                   (group_mul G x (group_mul G y (group_mul G n d))) l`) THEN
        ASM_REWRITE_TAC[];
        AP_THM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC E2_GL_SHUFFLE_MID THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC E2_LOCAL_TRIVIAL_COMMUTES THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC E2_POINT_UNIPOTENT THEN ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    W(fun gl -> MP_TAC(ISPECL
       (map (e2_fv gl) ["k"; "alpha"; "beta"; "s0"; "xc"] @
        [e2_tm `KM (N:A->bool)`] @
        map (e2_fv gl) ["s"; "chis"; "tb"; "h"] @
        [e2_tm `MA (JV w (UN w (ring_mul (KV w) a b)))
                   (MA gx (MA y (JV w (DG w (e:e2_lf)))))`;
         e2_tm `JV w (dl:e2_lf^2^2)`])
       RS_WHITTAKER_INVARIANT)) THEN
    ASM_SIMP_TAC[GPSD_GL_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    W(fun gl -> MP_TAC(ISPECL
       (map (e2_fv gl) ["k"; "alpha"; "beta"; "s0"; "xc"] @
        [e2_tm `KM (N:A->bool)`] @
        map (e2_fv gl) ["s"; "chis"; "tb"; "h"; "w"] @
        [e2_tm `ring_mul (KV w) a (b:e2_lf)`;
         e2_tm `MA gx (MA y (JV w (DG w (e:e2_lf))))`])
       E2_WHITTAKER_LOCAL_UNIPOTENT)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`;
                   e2_tm `ring_mul (KV w) a (b:e2_lf)`]
      E2_CHARACTER_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (e2_tm `MA y (MA (JV w (UN w b)) (MA (JV w (DG w e)) (JV w dl))) =
           (kap:e2_ad^2^2)`)
  (LABEL_TAC "rep") THENL
   [REMOVE_THEN "rep0" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[E2_EMBED_MUL; GENERAL_LINEAR_GROUP_MUL_IN];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [e2_tm `MA y (JV w (DG w (e:e2_lf)))`; `e:e2_lf`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring (k:A ring)):(e2_ad^2^2)group`;
      `finite_adelic_gl_subgroup (k:A ring):e2_ad^2^2->bool`;
      `y:e2_ad^2^2`; e2_tm `JV w (DG w (e:e2_lf))`]
     IN_SUBGROUP_MUL) THEN
    ASM_SIMP_TAC[FINITE_ADELIC_GL_SUBGROUP; CONJUNCT2 GENERAL_LINEAR_GROUP];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`] E2_LOCAL_AT_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GPSD_LOCAL_AT_EMBED; RING_OF_INTEGERS; RING_MATRIX_MUL_LID;
                 RING_MATRIX_MAT2; RING_0; RING_1; RING_UNIT_IN_CARRIER];
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] E2_LOCAL_AT_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GPSD_LOCAL_AT_EMBED; RING_OF_INTEGERS] THEN
    MATCH_MP_TAC(e2_gl_rule
     `!G (x:A). x IN group_carrier G
                ==> group_mul G x (group_id G) = x`) THEN
    ASM_SIMP_TAC[];
    USE_THEN "rep" (SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The evaluation of the coefficient at gx * kap for kap in the finite       *)
(* adelic group with integral components outside s, by induction over the    *)
(* finite subsets t of s: if the components of kap lie in the local groups   *)
(* K1(N)_v at the primes of t and are diag(e,1) with e a unit of O_v at the  *)
(* other primes of s, then kap can be replaced by an element y with          *)
(* components diag(e,1), e a unit of O_v, at all primes of s.                *)
(* ------------------------------------------------------------------------- *)

let E2_COEFFICIENT_PEEL = prove
 (e2_tm
  `!(k:A ring) alpha beta s0 xc s N chis tb h (gx:e2_ad^2^2).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s (KM N) /\
        h IN cbd_class_space k s0 xc (KM N) s chis tb /\
        (!v. v IN s
             ==> ~(number_field_different (subfield_generated k {},k) I
                   SUBSET v)) /\
        gx IN GA /\
        (!v. v IN s
             ==> ?a. ring_unit (KV v) a /\ a IN O1 v /\ LA v gx = DG v a)
        ==> !t. FINITE t
                ==> t SUBSET s
                    ==> !kap.
                          kap IN finite_adelic_gl_subgroup k /\
                          (!p. prime_ideal (ring_of_integers k) p /\
                               ~(p = {ring_0 k}) /\ ~(p IN s)
                               ==> LA p kap IN local_integral_set k p) /\
                          (!v. v IN t
                               ==> LA v kap IN
                                   local_level_one (ring_of_integers k) v N) /\
                          (!v. v IN s /\ ~(v IN t)
                               ==> ?e. ring_unit (KV v) e /\ e IN O1 v /\
                                       ring_inv (KV v) e IN O1 v /\
                                       LA v kap = DG v e)
                          ==> ?y. y IN finite_adelic_gl_subgroup k /\
                                  (!p. prime_ideal (ring_of_integers k) p /\
                                       ~(p = {ring_0 k}) /\ ~(p IN s)
                                       ==> LA p y IN local_integral_set k p) /\
                                  (!v. v IN s
                                       ==> ?e. ring_unit (KV v) e /\
                                               e IN O1 v /\
                                               ring_inv (KV v) e IN O1 v /\
                                               LA v y = DG v e) /\
                                  WH h (MA gx kap) = WH h (MA gx y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!v:A->bool. v IN s
                ==> prime_ideal (ring_of_integers (k:A ring)) v /\
                    ~(v = {ring_0 k})`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC E2_LEVEL_PRIMES THEN
    MAP_EVERY EXISTS_TAC [`s:(A->bool)->bool`; e2_tm `KM (N:A->bool)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; EMPTY_SUBSET] THEN
    X_GEN_TAC `kap:e2_ad^2^2` THEN STRIP_TAC THEN
    EXISTS_TAC `kap:e2_ad^2^2` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`w:A->bool`; `t:(A->bool)->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  X_GEN_TAC `kap:e2_ad^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "out")
   (CONJUNCTS_THEN2 (LABEL_TAC "lv1") (LABEL_TAC "dgn")))) THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers (k:A ring)) w /\ ~(w = {ring_0 k}) /\
    ~(number_field_different (subfield_generated k {},k) I SUBSET w)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   (e2_tm `?a. ring_unit (KV w) a /\ a IN O1 w /\
               LA w (gx:e2_ad^2^2) = DG w a`)
   (X_CHOOSE_THEN `a:e2_lf` STRIP_ASSUME_TAC)
  THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP E2_FINITE_ELEMENT) THEN
  W(fun gl -> MP_TAC(ISPECL
     (map (e2_fv gl)
        ["k"; "alpha"; "beta"; "s0"; "xc"; "s"; "N"; "chis"; "tb"; "h";
         "w"; "a"; "gx"; "kap"])
     E2_COEFFICIENT_STEP)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "lv1" MATCH_MP_TAC THEN
    REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `kap1:e2_ad^2^2`
   (X_CHOOSE_THEN `e:e2_lf` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(kap1:e2_ad^2^2) IN finite_adelic_gl_subgroup (k:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `kap1:e2_ad^2^2`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(p:A->bool = w)` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~((w:A->bool) IN s)` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `v:A->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(v:A->bool) IN s` ASSUME_TAC THENL
       [UNDISCH_TAC `(t:(A->bool)->bool) SUBSET s` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(v:A->bool = w)` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~((w:A->bool) IN t)` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[IN_INSERT];
      X_GEN_TAC `v:A->bool` THEN STRIP_TAC THEN
      ASM_CASES_TAC `v:A->bool = w` THENL
       [EXISTS_TAC `e:e2_lf` THEN ASM_REWRITE_TAC[];
        REMOVE_THEN "dgn" (MP_TAC o SPEC `v:A->bool`) THEN
        ASM_REWRITE_TAC[IN_INSERT] THEN
        MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:e2_ad^2^2` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The component of a product of two points with diagonal components.        *)

let E2_LOCAL_AT_DIAGONAL_MUL = prove
 (e2_tm
  `!(k:A ring) v (gx:e2_ad^2^2) y (a:e2_lf) e.
        prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
        gx IN GA /\ y IN GA /\ ring_unit (KV v) a /\ ring_unit (KV v) e /\
        LA v gx = DG v a /\ LA v y = DG v e
        ==> LA v (MA gx y) = DG v (ring_mul (KV v) a e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] E2_LOCAL_AT_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL_LZERO;
               RING_MUL_RZERO; RING_MUL_LID; RING_ADD_LZERO; RING_ADD_RZERO;
               RING_MUL; RING_UNIT_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* At the point of the normal position itself the cut-off member has the     *)
(* coefficient of the member it was made from (c = 0 in the cut-off          *)
(* condition).                                                               *)
(* ------------------------------------------------------------------------- *)

let E2_CUTOFF_AT_POINT = prove
 (e2_tm
  `!(k:A ring) s (h:e2_ad^2^2->complex) f2 pu (a0:(A->bool)->e2_lf)
    (mm:(A->bool)->num) (gs:e2_ad^2^2).
        number_field k /\ gs IN GA /\
        (!v. v IN s
             ==> prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k})) /\
        (!v. v IN s ==> ring_irreducible (OV v) (pu v)) /\
        (!v. v IN s ==> ring_unit (KV v) (a0 v) /\ LA v gs = DG v (a0 v)) /\
        (!gx. gx IN GA /\
              (!v. v IN s ==> ?a. ring_unit (KV v) a /\ LA v gx = DG v a)
              ==> WH h gx =
                  if !v. v IN s
                         ==> ?c. c IN ring_carrier (OV v) /\
                                 LA v gx =
                                 DG v (ring_mul (KV v) (a0 v)
                                        (ring_add (KV v) (ring_1 (KV v))
                                          (FR v (ring_mul (OV v)
                                            (ring_pow (OV v) (pu v) (mm v))
                                            c))))
                  then WH f2 gx else Cx(&0))
        ==> WH h gs = WH f2 gs`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(MP_TAC o SPEC `gs:e2_ad^2^2`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:A->bool` THEN DISCH_TAC THEN
    EXISTS_TAC `(a0:(A->bool)->e2_lf) v` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  X_GEN_TAC `v:A->bool` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `v:A->bool`)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC (e2_tm `ring_0 (OV (v:A->bool))`) THEN
  ASM_SIMP_TAC[RING_0; E2_LOCAL_ONE_PLUS_ZERO; RING_UNIT_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* A term of the average: for kap in K1(N) (inside the finite adelic group)  *)
(* the coefficient of the cut-off member h at gs * kap is the coefficient of *)
(* f2 at gs, or 0. (E2_COEFFICIENT_PEEL replaces kap by an element y with    *)
(* unit diagonal components on s; if the cut-off condition holds at gs * y,  *)
(* the units are 1 mod pu^mm, so y lies in the level U2 of f2.)              *)
(* ------------------------------------------------------------------------- *)

let E2_AVERAGE_TERM = prove
 (e2_tm
  `!(k:A ring) alpha beta s0 xc U2 s N tb f2 h pu (a0:(A->bool)->e2_lf)
    (m2:(A->bool)->num) mm (gs:e2_ad^2^2) kap.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U2 /\
        f2 IN cbd_class_space k s0 xc U2 s (cbd_ktypes k) tb /\
        cbd_level k s (KM N) /\
        h IN cbd_class_space k s0 xc (KM N) s (cbd_ktypes k) tb /\
        (!v. v IN s
             ==> ~(number_field_different (subfield_generated k {},k) I
                   SUBSET v)) /\
        gs IN GA /\
        (!v. v IN s ==> ring_irreducible (OV v) (pu v)) /\
        (!v. v IN s
             ==> ring_unit (KV v) (a0 v) /\ a0 v IN O1 v /\
                 LA v gs = DG v (a0 v)) /\
        (!v m c u.
            v IN s /\ m2 v <= m /\ c IN ring_carrier (OV v) /\
            ring_unit (KV v) u /\ u IN O1 v /\ ring_inv (KV v) u IN O1 v /\
            ring_add (KV v) (ring_1 (KV v))
              (FR v (ring_mul (OV v) (ring_pow (OV v) (pu v) m) c)) = u
            ==> JV v (DG v u) IN U2) /\
        (!v. v IN s ==> m2 v <= mm v) /\
        (!gx. gx IN GA /\
              (!v. v IN s ==> ?a. ring_unit (KV v) a /\ LA v gx = DG v a)
              ==> WH h gx =
                  if !v. v IN s
                         ==> ?c. c IN ring_carrier (OV v) /\
                                 LA v gx =
                                 DG v (ring_mul (KV v) (a0 v)
                                        (ring_add (KV v) (ring_1 (KV v))
                                          (FR v (ring_mul (OV v)
                                            (ring_pow (OV v) (pu v) (mm v))
                                            c))))
                  then WH f2 gx else Cx(&0)) /\
        kap IN K1M N
        ==> WH h (MA gs kap) = WH f2 gs \/ WH h (MA gs kap) = Cx(&0)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 9 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "irr")
   (CONJUNCTS_THEN2 (LABEL_TAC "a0") (CONJUNCTS_THEN2 (LABEL_TAC "exp")
     (CONJUNCTS_THEN2 (LABEL_TAC "mm")
       (CONJUNCTS_THEN2 (LABEL_TAC "cut") ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `!v:A->bool. v IN s
                ==> prime_ideal (ring_of_integers (k:A ring)) v /\
                    ~(v = {ring_0 k})`
  (LABEL_TAC "pr") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC E2_LEVEL_PRIMES THEN
    MAP_EVERY EXISTS_TAC [`s:(A->bool)->bool`; `U2:e2_ad^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_INTER]) THEN
  W(fun gl -> MP_TAC(ISPECL
     (map (e2_fv gl) ["k"; "alpha"; "beta"; "s0"; "xc"; "s"; "N"] @
      [`cbd_ktypes (k:A ring)`] @ map (e2_fv gl) ["tb"; "h"; "gs"])
     E2_COEFFICIENT_PEEL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:A->bool` THEN DISCH_TAC THEN
    EXISTS_TAC `(a0:(A->bool)->e2_lf) v` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `s:(A->bool)->bool`) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `cbd_level (k:A ring) s U2` THEN SIMP_TAC[cbd_level];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET_REFL] THEN
  DISCH_THEN(MP_TAC o SPEC `kap:e2_ad^2^2`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[TAUT `p /\ ~p <=> F`] THEN CONJ_TAC THENL
     [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      MATCH_MP_TAC E2_LEVEL_ONE_LOCAL_INTEGRAL THEN
      EXISTS_TAC `N:A->bool` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `v:A->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC E2_LEVEL_ONE_LOCAL THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:e2_ad^2^2` MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "yout")
   (CONJUNCTS_THEN2 (LABEL_TAC "ydg") SUBST1_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `y:e2_ad^2^2`] E2_FINITE_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN (e2_tm `MA gs (y:e2_ad^2^2) IN GA`) ASSUME_TAC THENL
   [ASM_SIMP_TAC[GPSD_GL_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   (e2_tm
    `!v. v IN s
         ==> ?e. ring_unit (KV v) e /\ e IN O1 v /\
                 ring_inv (KV v) e IN O1 v /\
                 LA v (y:e2_ad^2^2) = DG v e /\
                 LA v (MA gs y) =
                 DG v (ring_mul (KV v) ((a0:(A->bool)->e2_lf) v) e)`)
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `v:A->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "ydg" (MP_TAC o SPEC `v:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:e2_lf` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC E2_LOCAL_AT_DIAGONAL_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "cut" (MP_TAC o SPEC (e2_tm `MA gs (y:e2_ad^2^2)`)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:A->bool` THEN DISCH_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC `v:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:e2_lf` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC (e2_tm `ring_mul (KV v) ((a0:(A->bool)->e2_lf) v) e`) THEN
    ASM_SIMP_TAC[RING_UNIT_MUL];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THENL [POP_ASSUM(LABEL_TAC "cond"); REWRITE_TAC[]] THEN
  DISJ1_TAC THEN
  W(fun gl -> MP_TAC(ISPECL
     (map (e2_fv gl) ["k"; "alpha"; "beta"; "s0"; "xc"; "U2"; "s"] @
      [`cbd_ktypes (k:A ring)`] @ map (e2_fv gl) ["tb"; "f2"; "gs"; "y"])
     RS_WHITTAKER_INVARIANT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `U2:e2_ad^2^2->bool`; `y:e2_ad^2^2`]
   E2_LEVEL_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `v:A->bool` THEN DISCH_TAC THEN
  USE_THEN "loc" (MP_TAC o SPEC `v:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:e2_lf` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "cond" (MP_TAC o SPEC `v:A->bool`) THEN
  ASM_REWRITE_TAC[RING_MAT2_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   (e2_tm
     `ring_add (KV v) (ring_1 (KV v))
        (FR v (ring_mul (OV v)
                (ring_pow (OV v) ((pu:(A->bool)->num->A->bool) v)
                          ((mm:(A->bool)->num) v)) c)) = (e:e2_lf)`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [e2_tm `KV (v:A->bool)`; `(a0:(A->bool)->e2_lf) v`] THEN
    ASM_SIMP_TAC[E2_LOCAL_ONE_PLUS_IN; RING_UNIT_IMP_REGULAR;
                 RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "exp" MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`(mm:(A->bool)->num) v`; `c:num->A->bool`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Among representatives of K1(N) modulo K(N) there is one in K(N) (the      *)
(* representative of the coset of the identity).                             *)
(* ------------------------------------------------------------------------- *)

let E2_IDENTITY_REPRESENTATIVE = prove
 (e2_tm
  `!(k:A ring) N n (rep:num->e2_ad^2^2).
        (!j. j < n ==> rep j IN K1M N) /\
        (!x. x IN K1M N ==> ?!j. j < n /\ MA (IA (rep j)) x IN KM N)
        ==> ?j0. j0 < n /\ rep j0 IN KM N`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:A->bool`] E2_LEVEL_GROUPS) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `ring_matrix_1 (adele_ring (k:A ring)):e2_ad^2^2`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM(el 1 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM]) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j0:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(rep:num->e2_ad^2^2) j0 IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
      MATCH_MP SUBGROUP_OF_IMP_SUBSET o check (fun th ->
        can (find_term (fun t ->
          is_const t && fst(dest_const t) = "adelic_level_one"))
            (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(e2_ad^2^2)group`;
    e2_tm `KM (N:A->bool)`;
    e2_tm `MA (IA ((rep:num->e2_ad^2^2) j0))
              (ring_matrix_1 (adele_ring k))`]
   IN_SUBGROUP_INV) THEN
  ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(e2_gl_rule
   `!G (x:A). x IN group_carrier G
              ==> group_inv G (group_mul G (group_inv G x) (group_id G)) =
                  x`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The exponents of E2_LEVEL_LOCAL_EXPONENT at the primes of s, chosen       *)
(* together, in the form used in E2_AVERAGE_TERM.                            *)
(* ------------------------------------------------------------------------- *)

let E2_LEVEL_EXPONENTS = prove
 (e2_tm
  `!(k:A ring) s U pu.
        number_field k /\ cbd_level k s U /\
        (!v. v IN s ==> ring_irreducible (OV v) (pu v))
        ==> ?m2. !v m c u.
                   v IN s /\ m2 v <= m /\ c IN ring_carrier (OV v) /\
                   ring_unit (KV v) u /\ u IN O1 v /\
                   ring_inv (KV v) u IN O1 v /\
                   ring_add (KV v) (ring_1 (KV v))
                     (FR v (ring_mul (OV v) (ring_pow (OV v) (pu v) m) c)) =
                   u
                   ==> JV v (DG v u) IN U`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   (e2_tm
    `!v. ?e. v IN s
             ==> !m c u.
                   e <= m /\ c IN ring_carrier (OV v) /\
                   ring_unit (KV v) u /\ u IN O1 v /\
                   ring_inv (KV v) u IN O1 v /\
                   ring_add (KV v) (ring_1 (KV v))
                     (FR v (ring_mul (OV v)
                       (ring_pow (OV v) ((pu:(A->bool)->num->A->bool) v) m)
                       c)) = u
                   ==> JV v (DG v u) IN (U:e2_ad^2^2->bool)`)
  MP_TAC THENL
   [X_GEN_TAC `v:A->bool` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `U:e2_ad^2^2->bool`;
                   `v:A->bool`] E2_LEVEL_PRIMES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `U:e2_ad^2^2->bool`;
                   `v:A->bool`; `(pu:(A->bool)->num->A->bool) v`]
      E2_LEVEL_LOCAL_EXPONENT) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:num` THEN
    DISCH_THEN(LABEL_TAC "ex") THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `c:num->A->bool`; `u:e2_lf`] THEN
    STRIP_TAC THEN
    REMOVE_THEN "ex" (MP_TAC o SPECL [`m:num`; `c:num->A->bool`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `u:e2_lf` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `m2:(A->bool)->num` THEN DISCH_TAC THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `v:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `c:num->A->bool`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The level one vector over a number field k, for a level whose bad primes  *)
(* do not divide the different: a nonzero class space at (U,s) has, at a     *)
(* principal level K(N) with the same bad set, a nonzero member that is      *)
(* right invariant under K1(N) (both inside the finite adelic group).        *)
(* ------------------------------------------------------------------------- *)

let E2_LEVEL_ONE_VECTOR = prove
 (e2_tm
  `!(k:A ring) alpha beta s0 xc U s tb.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        (!v. v IN s
             ==> ~(number_field_different (subfield_generated k {},k) I
                   SUBSET v)) /\
        ~(cbd_class_space k s0 xc U s (cbd_ktypes k) tb SUBSET
          {(\gx. Cx(&0))})
        ==> ?N f.
              ring_ideal (ring_of_integers k) N /\ ~(N = {ring_0 k}) /\
              (!p. prime_ideal (ring_of_integers k) p /\
                   ~(p = {ring_0 k}) /\ N SUBSET p
                   ==> p IN s) /\
              cbd_level k s (KM N) /\
              f IN cbd_class_space k s0 xc (KM N) s (cbd_ktypes k) tb /\
              ~(f = (\gx. Cx(&0))) /\
              (!gx y. gx IN GA /\ y IN K1M N ==> f (MA gx y) = f gx)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?md. has_modulus (k:A ring) xc md` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `?f0. f0 IN cbd_class_space (k:A ring) s0 xc U s (cbd_ktypes k) tb /\
           ~(f0 = (\gx:e2_ad^2^2. Cx(&0)))`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP];
      ALL_TAC] THEN
    MATCH_MP_TAC E2_CLASS_SPACE_HAS_MODULUS THEN
    W(fun gl -> MAP_EVERY EXISTS_TAC
       [e2_fv gl "s0"; e2_fv gl "U"; e2_fv gl "s"; `cbd_ktypes (k:A ring)`;
        e2_fv gl "tb"; e2_fv gl "f0"]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:A->bool. v IN s
                ==> prime_ideal (ring_of_integers (k:A ring)) v /\
                    ~(v = {ring_0 k})`
  (LABEL_TAC "pr") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC E2_LEVEL_PRIMES THEN
    MAP_EVERY EXISTS_TAC [`s:(A->bool)->bool`; `U:e2_ad^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(fun gl -> MP_TAC(ISPECL
     (map (e2_fv gl) ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"] @
      [`cbd_ktypes (k:A ring)`; e2_fv gl "tb"])
     E2_NORMAL_POSITION)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U2:e2_ad^2^2->bool`
   (X_CHOOSE_THEN `f2:e2_ad^2^2->complex`
     (X_CHOOSE_THEN `gs:e2_ad^2^2` MP_TAC))) THEN
  REPLICATE_TAC 4 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:(A->bool)->e2_lf` (LABEL_TAC "a0") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN
   (e2_tm `?pu. !v. v IN (s:(A->bool)->bool)
                    ==> ring_irreducible (OV v) (pu v)`)
   (X_CHOOSE_THEN `pu:(A->bool)->num->A->bool` (LABEL_TAC "irr"))
  THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `v:A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC DVR_EXISTS_IRREDUCIBLE THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
      E2_LOCAL_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `U2:e2_ad^2^2->bool`;
    `pu:(A->bool)->num->A->bool`] E2_LEVEL_EXPONENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m2:(A->bool)->num` (LABEL_TAC "exp")) THEN
  W(fun gl -> MP_TAC(ISPECL
     (map (e2_fv gl)
        ["k"; "alpha"; "beta"; "s0"; "xc"; "md"; "U2"; "s"; "tb"; "f2";
         "pu"; "a0"; "m2"])
     E2_CUTOFF_ALL)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `U3:e2_ad^2^2->bool`
   (X_CHOOSE_THEN `h:e2_ad^2^2->complex`
     (X_CHOOSE_THEN `mm:(A->bool)->num` MP_TAC))) THEN
  REPLICATE_TAC 2 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mm") (LABEL_TAC "cut")) THEN
  E2_MP_FV GPS_PRINCIPAL_SAME ["k"; "s"; "U3"] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   (e2_tm `(h:e2_ad^2^2->complex) IN
           cbd_class_space (k:A ring) s0 xc (KM N) s (cbd_ktypes k) tb`)
  ASSUME_TAC THENL
   [W(fun gl -> MP_TAC(ISPECL
       (map (e2_fv gl) ["k"; "alpha"; "beta"; "s0"; "xc"; "U3"; "s"] @
        [e2_tm `KM (N:A->bool)`; e2_fv gl "s"; `cbd_ktypes (k:A ring)`;
         e2_fv gl "tb"])
       GPS_SHRINK)) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:A->bool`] E2_LEVEL_GROUPS) THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(e2_ad^2^2)group`;
    e2_tm `KM (N:A->bool)`; e2_tm `K1M (N:A->bool)`]
   GROUP_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_SIMP_TAC[E2_LEVEL_COSETS_FINITE; CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num`
   (X_CHOOSE_THEN `rep:num->e2_ad^2^2` STRIP_ASSUME_TAC)) THEN
  W(fun gl -> MP_TAC(ISPECL
     (map (e2_fv gl)
        ["k"; "alpha"; "beta"; "s0"; "xc"; "s"; "N"; "tb"; "h"; "n";
         "rep"])
     E2_AVERAGE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fav:e2_ad^2^2->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "wav")))) THEN
  SUBGOAL_THEN (e2_tm `~(WH fav (gs:e2_ad^2^2) = Cx(&0))`) ASSUME_TAC THENL
   [REMOVE_THEN "wav" (MP_TAC o SPEC `gs:e2_ad^2^2`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `N:A->bool`; `n:num`; `rep:num->e2_ad^2^2`]
      E2_IDENTITY_REPRESENTATIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j0:num` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC COMPLEX_VSUM_TWO_VALUES_NONZERO THEN
    MAP_EVERY EXISTS_TAC [e2_tm `WH f2 (gs:e2_ad^2^2)`; `j0:num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      W(fun gl -> MP_TAC(ISPECL
         (map (e2_fv gl)
            ["k"; "alpha"; "beta"; "s0"; "xc"; "U2"; "s"; "N"; "tb"; "f2";
             "h"; "pu"; "a0"; "m2"; "mm"; "gs"] @
          [`(rep:num->e2_ad^2^2) j`])
         E2_AVERAGE_TERM)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
      TRANS_TAC EQ_TRANS (e2_tm `WH h (gs:e2_ad^2^2)`) THEN CONJ_TAC THENL
       [W(fun gl -> MP_TAC(ISPECL
           (map (e2_fv gl) ["k"; "alpha"; "beta"; "s0"; "xc"] @
            [e2_tm `KM (N:A->bool)`; e2_fv gl "s";
             `cbd_ktypes (k:A ring)`] @
            map (e2_fv gl) ["tb"; "h"; "gs"] @
            [`(rep:num->e2_ad^2^2) j0`])
           RS_WHITTAKER_INVARIANT)) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC E2_CUTOFF_AT_POINT THEN
        E2_EXISTS_FV ["s"; "pu"; "a0"; "mm"] THEN
        ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`N:A->bool`; `fav:e2_ad^2^2->complex`] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC
   (e2_tm `~(WH (\gx:e2_ad^2^2. Cx(&0)) (gs:e2_ad^2^2) = Cx(&0))`) THEN
  REWRITE_TAC[E2_WHITTAKER_ZERO]);;

(* ========================================================================= *)
(* END_LVL_LEVEL_ONE_VECTOR: the level one vector over the rationals (the    *)
(* statement of the interface; M is the ideal N of E2_LEVEL_ONE_VECTOR and   *)
(* s' = s). No prime of the rationals divides the different                  *)
(* (RS_STANDARD_CHARACTER_RATIONAL).                                         *)
(* ========================================================================= *)

let END_LVL_LEVEL_ONE_VECTOR = prove
 (vsubst [`subfield_generated real_ring {}:real ring`,`qr:real ring`]
   `!alpha beta s0 xc U s tb.
        is_slab_fundamental_domain (qr:real ring) alpha beta s0 /\
        hecke_character qr xc /\ cbd_level qr s U /\
        ~(cbd_class_space qr s0 xc U s (cbd_ktypes qr) tb SUBSET
          {(\gx. Cx(&0))})
        ==> ?M s' f.
              ring_ideal (ring_of_integers qr) M /\ ~(M = {ring_0 qr}) /\
              s SUBSET s' /\
              (!p. prime_ideal (ring_of_integers qr) p /\
                   ~(p = {ring_0 qr}) /\ M SUBSET p
                   ==> p IN s') /\
              cbd_level qr s'
                (adelic_principal_level qr M INTER
                 finite_adelic_gl_subgroup qr) /\
              f IN cbd_class_space qr s0 xc
                     (adelic_principal_level qr M INTER
                      finite_adelic_gl_subgroup qr)
                     s' (cbd_ktypes qr) tb /\
              ~(f = (\gx. Cx(&0))) /\
              (!gx y. gx IN group_carrier
                              (general_linear_group(adele_ring qr)) /\
                      y IN (adelic_level_one qr M INTER
                            finite_adelic_gl_subgroup qr)
                      ==> f(ring_matrix_mul (adele_ring qr) gx y) = f gx)`,
  REPEAT STRIP_TAC THEN
  W(fun gl -> MP_TAC(ISPECL
     ([`subfield_generated real_ring {}:real ring`] @
      map (e2_fv gl) ["alpha"; "beta"; "s0"; "xc"; "U"; "s"; "tb"])
     E2_LEVEL_ONE_VECTOR)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD] THEN
    X_GEN_TAC `v:real->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC(CONJUNCT2 RS_STANDARD_CHARACTER_RATIONAL) THEN
    MATCH_MP_TAC E2_LEVEL_PRIMES THEN
    E2_EXISTS_FV ["s"; "U"] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:real->bool` (CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `N:real->bool` THEN EXISTS_TAC `s:(real->bool)->bool` THEN
  W(fun gl -> EXISTS_TAC (e2_fv gl "f")) THEN
  ASM_REWRITE_TAC[SUBSET_REFL]);;

(* ========================================================================= *)
(* The realization. A member of the class space at the level (K(M),s)        *)
(* over the rationals that is right invariant under K1(M) is a genuine       *)
(* cuspidal realization at the pins of arch_occurs_in_class_of on the        *)
(* general Siegel domain.                                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Over the rationals the content of every finite idele is principal, and    *)
(* the system of ideles in the definition of general_siegel_domain exists    *)
(* (it is {1}). The statement and the proof of LTST_GSD_CHOICE of            *)
(* FLT/ltstar.ml (a file outside the closure of this one), copied in         *)
(* two parts.                                                                *)
(* ------------------------------------------------------------------------- *)

let E2_RATIONAL_IDELE_PRINCIPAL = prove
 (`!e. ring_unit (finite_adele_ring(ring_of_integers rational_field)) e
       ==> ?x c. x IN ring_carrier rational_field /\
                 ~(x = ring_0 rational_field) /\
                 c IN group_carrier
                       (divisor_group
                         (ring_of_integers rational_field)) /\
                 finite_idele_content
                   (ring_of_integers rational_field) e =
                 group_mul
                  (divisor_group(ring_of_integers rational_field))
                  (finite_idele_content
                    (ring_of_integers rational_field)
                    (ring_1(finite_adele_ring
                      (ring_of_integers rational_field))))
                  (group_mul
                   (divisor_group(ring_of_integers rational_field))
                   (principal_divisor
                     (ring_of_integers
                       rational_field,rational_field) I x)
                   (group_pow
                     (divisor_group
                       (ring_of_integers rational_field)) c 2))`,
  X_GEN_TAC `e:(real->bool)->(num->real->bool)#(num->real->bool)->bool` THEN
  DISCH_TAC THEN
  STRIP_ASSUME_TAC RATIONAL_INTEGERS_DEDEKIND_FRACTIONS THEN
  SUBGOAL_THEN
   `finite_idele_content (ring_of_integers rational_field)
      (ring_1(finite_adele_ring(ring_of_integers rational_field))) = frag_0`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[FINITE_IDELE_CONTENT_EQ_0; RING_UNIT_1] THEN
    MESON_TAC[RING_UNIT_1; SUBRING_GENERATED];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?P. prime_ideal (ring_of_integers rational_field) P /\
        ~(P = {ring_0(ring_of_integers rational_field)})` THENL
   [FIRST_ASSUM(X_CHOOSE_TAC `P0:real->bool`) THEN
    MP_TAC(GEN `P:real->bool`
     (ISPECL [`(ring_1(infinite_adele_ring rational_field),
               e:(real->bool)->(num->real->bool)#(num->real->bool)->bool)`;
              `P:real->bool`] RAT_IDELE_NORMALIZER_VALUATION)) THEN
    REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1; SND] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC `rat_idele_normalizer
                 (ring_1(infinite_adele_ring rational_field),
                  e:(real->bool)->(num->real->bool)#(num->real->bool)->bool)`;
    EXISTS_TAC `&1:real`] THEN
  EXISTS_TAC `group_id(divisor_group(ring_of_integers rational_field))` THEN
  REWRITE_TAC[GROUP_POW_ID; GROUP_ID] THEN
  REWRITE_TAC[GROUP_POW_ID; divisor_group; FREE_ABELIAN_GROUP] THEN
  (SUBGOAL_THEN
   `!d. frag_add frag_0 (frag_add d frag_0) = (d:(real->bool)frag)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FRAG_EQ; FUN_EQ_THM; DEST_FRAG_ADD; DEST_FRAG_0] THEN
    REWRITE_TAC[INT_ADD_LID; INT_ADD_RID];
    ALL_TAC]) THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_NUM] THEN
  REWRITE_TAC[finite_idele_content; principal_divisor; IN_ELIM_THM;
              REAL_OF_NUM_EQ; ARITH_EQ] THEN
  REPEAT(CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `P:real->bool` THEN
  COND_CASES_TAC THEN ASM_SMT_TAC[]);;

let E2_GSD_CHOICE = prove
 (`?t. FINITE t /\
     ring_1(finite_adele_ring(ring_of_integers rational_field)) IN t /\
     (!e. e IN t
          ==> ring_unit (finite_adele_ring(ring_of_integers rational_field))
                e) /\
     (!e. ring_unit (finite_adele_ring(ring_of_integers rational_field)) e
          ==> ?e'. e' IN t /\
                   ?x c. x IN ring_carrier rational_field /\
                         ~(x = ring_0 rational_field) /\
                         c IN group_carrier
                               (divisor_group
                                 (ring_of_integers rational_field)) /\
                         finite_idele_content
                           (ring_of_integers rational_field) e =
                         group_mul
                          (divisor_group(ring_of_integers rational_field))
                          (finite_idele_content
                            (ring_of_integers rational_field) e')
                          (group_mul
                           (divisor_group(ring_of_integers rational_field))
                           (principal_divisor
                             (ring_of_integers
                               rational_field,rational_field) I x)
                           (group_pow
                             (divisor_group
                               (ring_of_integers rational_field)) c 2))) /\
     (!e e'. e IN t /\ e' IN t /\
             (?x c. x IN ring_carrier rational_field /\ ~(x = ring_0
               rational_field) /\
                    c IN group_carrier
                          (divisor_group
                            (ring_of_integers rational_field)) /\
                    finite_idele_content
                      (ring_of_integers rational_field) e =
                    group_mul
                     (divisor_group(ring_of_integers rational_field))
                     (finite_idele_content
                       (ring_of_integers rational_field) e')
                     (group_mul
                      (divisor_group(ring_of_integers rational_field))
                      (principal_divisor
                        (ring_of_integers rational_field,rational_field) I x)
                      (group_pow
                        (divisor_group(ring_of_integers rational_field))
                        c 2)))
             ==> e = e')`,
  EXISTS_TAC `{ring_1(finite_adele_ring(ring_of_integers rational_field))}`
    THEN
  REWRITE_TAC[FINITE_SING; IN_SING; NOT_IN_EMPTY] THEN
  CONJ_TAC THENL [MESON_TAC[RING_UNIT_1]; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  X_GEN_TAC `e:(real->bool)->(num->real->bool)#(num->real->bool)->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[UNWIND_THM2] THEN
  MATCH_MP_TAC E2_RATIONAL_IDELE_PRINCIPAL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The general Siegel domain of the rationals is the centre-cut Siegel set:  *)
(* the system of ideles of its definition is {1} (no two of its members are  *)
(* equivalent, and every idele is equivalent to 1).                          *)
(* ------------------------------------------------------------------------- *)

let E2_ADELE_IDENTITY_MAT2 = prove
 (`!k:A ring.
        ring_mat2 (ring_1(infinite_adele_ring k),
                   ring_1(finite_adele_ring(ring_of_integers k)))
                  (ring_0(adele_ring k)) (ring_0(adele_ring k))
                  (ring_1(adele_ring k)) =
        ring_matrix_1 (adele_ring k)`,
  GEN_TAC THEN REWRITE_TAC[RING_MATRIX_1_MAT2; RING_MAT2_EQ] THEN
  REWRITE_TAC[adele_ring; PROD_RING]);;

let E2_CC_IN_GL = prove
 (`!(k:A ring) c u d1 d2 (gx:e2_ad^2^2).
        gx IN centre_cut_siegel_set k c u d1 d2
        ==> gx IN group_carrier(general_linear_group(adele_ring k))`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[centre_cut_siegel_set; adelic_level_zero; IN_ELIM_THM]);;

let E2_SIEGEL_UNIONS_SINGLETON = prove
 (`!(k:A ring) c u d1 d2 t.
        ring_1(finite_adele_ring(ring_of_integers k)) IN t /\
        (!e. e IN t ==> e = ring_1(finite_adele_ring(ring_of_integers k)))
        ==> UNIONS
             (IMAGE
               (\x. IMAGE (\gx. ring_matrix_mul (adele_ring k) gx x)
                          (centre_cut_siegel_set k c u d1 d2))
               (IMAGE (\e. ring_mat2 (ring_1(infinite_adele_ring k),e)
                                     (ring_0(adele_ring k))
                                     (ring_0(adele_ring k))
                                     (ring_1(adele_ring k)))
                      t)) =
            centre_cut_siegel_set k c u d1 d2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `t = {ring_1(finite_adele_ring(ring_of_integers (k:A ring)))}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_SING] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IMAGE_CLAUSES; UNIONS_1; E2_ADELE_IDENTITY_MAT2] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `gy:e2_ad^2^2` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `gx:e2_ad^2^2`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP E2_CC_IN_GL) THEN
    ASM_SIMP_TAC[e2_gl_rule
     `!G (x:A). x IN group_carrier G
                ==> group_mul G x (group_id G) = x`];
    DISCH_TAC THEN EXISTS_TAC `gy:e2_ad^2^2` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP E2_CC_IN_GL) THEN
    ASM_SIMP_TAC[e2_gl_rule
     `!G (x:A). x IN group_carrier G
                ==> group_mul G x (group_id G) = x`]]);;

let E2_GSD_RATIONAL = prove
 (`general_siegel_domain (subfield_generated real_ring {}) =
   centre_cut_siegel_set (subfield_generated real_ring {})
     (&1 / &2) (&1) (&1 / &2) (&2)`,
  REWRITE_TAC[GSYM RATIONAL_FIELD_PRIME_SUBFIELD_EQ] THEN
  MP_TAC(SELECT_RULE E2_GSD_CHOICE) THEN STRIP_TAC THEN
  REWRITE_TAC[general_siegel_domain] THEN
  MATCH_MP_TAC E2_SIEGEL_UNIONS_SINGLETON THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:(real->bool)->(num->real->bool)#(num->real->bool)->bool` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`e:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
    `ring_1(finite_adele_ring(ring_of_integers rational_field))`]) THEN
  ASM_SIMP_TAC[E2_RATIONAL_IDELE_PRINCIPAL]);;

(* ------------------------------------------------------------------------- *)
(* The members of a class space are square integrable on the centre-cut      *)
(* Siegel sets for the Haar measure: they are continuous, bounded there      *)
(* (GPS_DECAY with exponent 0 on the Siegel union of the identity) and the   *)
(* set has finite measure (CENTRE_CUT_SIEGEL_SET_HAAR_FINITE).               *)
(* ------------------------------------------------------------------------- *)

let E2_CLASS_SPACE_L2_SIEGEL = prove
 (`!(k:A ring) alpha beta s0 xc md U s ev chi cht f c u d1 d2.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s U /\
        chi IN cbd_ktypes k /\
        f IN cbd_class_space k s0 xc U s (cbd_ktypes k) (ev,chi,cht) /\
        &0 < c /\ &0 < d1
        ==> f IN measure_lp
                  (restrict_measure
                    (@m. haar_measure (general_linear_group(adele_ring k))
                           (general_linear_topology (adele_ring k)
                                                    (adele_topology k)) m)
                    (centre_cut_siegel_set k c u d1 d2))
                  (&2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GPSD_HAAR) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP STF_CLASS_SPACE_MEMBER) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:e2_ad^2^2->complex`]
    GPSD_CONTINUOUS_MEASURABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_LP_2_RESTRICT_BOUNDED THEN
  ASM_REWRITE_TAC[RIGHT_EXISTS_AND_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CENTRE_CUT_SIEGEL_SET_HAAR_FINITE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(fun gl -> MP_TAC(ISPECL
     (map (e2_fv gl)
        ["k"; "alpha"; "beta"; "s0"; "xc"; "md"; "U"; "s"; "ev"; "chi";
         "cht"; "f"] @
      [`{ring_matrix_1 (adele_ring (k:A ring)):e2_ad^2^2}`] @
      map (e2_fv gl) ["c"; "u"; "d1"; "d2"] @ [`&0:real`])
     GPS_DECAY)) THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; RPOW_0; REAL_MUL_RID] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM(el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)); GROUP_ID];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `bd:real` THEN DISCH_TAC THEN
  X_GEN_TAC `gx:e2_ad^2^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[siegel_union; SIMPLE_IMAGE; IMAGE_CLAUSES; UNIONS_1;
              IN_IMAGE] THEN
  EXISTS_TAC `gx:e2_ad^2^2` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP E2_CC_IN_GL) THEN
  ASM_SIMP_TAC[e2_gl_rule
   `!G (x:A). x IN group_carrier G
              ==> group_mul G x (group_id G) = x`]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke coset systems at a prime P outside s for the group K1(M)        *)
(* (inside the finite adelic group), from the local systems for GL2(O_P):    *)
(* the tree lemma HECKE_COSET_SYSTEM_SPLIT_TRANSFER, as                      *)
(* GPSD_LEVEL_SPLIT_TRANSFER for the levels. (K(M) is a level with bad set   *)
(* s; the embedded integral matrices at P lie in K(M), so in K1(M); the      *)
(* component at P of an element of K1(M) is integral; the splitting is the   *)
(* peel.)                                                                    *)
(* ------------------------------------------------------------------------- *)

let E2_LEVEL_ONE_SPLIT_TRANSFER = prove
 (e2_tm
  `!(k:A ring) s M P (gP:e2_lf^2^2) (sr:e2_lf^2^2->bool).
        number_field k /\ cbd_level k s (KM M) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s) /\ gP IN GLV P /\
        hecke_coset_system (general_linear_group (KV P))
          (local_integral_set k P) gP sr (\y. y)
        ==> hecke_coset_system (general_linear_group(adele_ring k))
              (K1M M) (JV P gP) (IMAGE (JV P) sr) (\y. y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:A->bool`] E2_LEVEL_GROUPS) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   (e2_tm `!y:e2_lf^2^2.
              y IN local_integral_set k P
              ==> y IN GLV P /\ JV P y IN KM M /\ JV P y IN K1M M`)
  (LABEL_TAC "emb") THENL
   [X_GEN_TAC `y:e2_lf^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ q /\ (q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] STF_LOCAL_INTEGRAL_SET_ID) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS; SUBSET] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GPSD_EMBED_INTEGRAL_IN_LEVEL THEN
      EXISTS_TAC `s:(A->bool)->bool` THEN
      ASM_REWRITE_TAC[GSYM LOCAL_INTEGRAL_SET_EQ_IMAGE];
      FIRST_ASSUM(MATCH_ACCEPT_TAC o GEN_REWRITE_RULE I [SUBSET])];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [e2_tm `general_linear_group (KV (P:A->bool)):(e2_lf^2^2)group`;
    `general_linear_group(adele_ring (k:A ring)):(e2_ad^2^2)group`;
    e2_tm `JV (P:A->bool)`;
    `local_integral_set (k:A ring) P`;
    e2_tm `K1M (M:A->bool)`; `gP:e2_lf^2^2`; `sr:e2_lf^2^2->bool`]
   HECKE_COSET_SYSTEM_SPLIT_TRANSFER) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[GPSD_EMBED_HOMOMORPHISM;
                  STF_LOCAL_INTEGRAL_SET_SUBGROUP] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    X_GEN_TAC `x:e2_lf^2^2` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `M:A->bool`; `P:A->bool`;
                   e2_tm `JV P (x:e2_lf^2^2)`]
      E2_LEVEL_ONE_LOCAL_INTEGRAL) THEN
    ASM_SIMP_TAC[GPSD_LOCAL_AT_EMBED; RING_OF_INTEGERS];
    ALL_TAC] THEN
  X_GEN_TAC `kap:e2_ad^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN (e2_tm `(kap:e2_ad^2^2) IN GA`) ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
      MATCH_MP SUBGROUP_OF_IMP_SUBSET o check (fun th ->
        can (find_term (fun t ->
          is_const t && fst(dest_const t) = "adelic_level_one"))
            (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:A->bool`; `P:A->bool`; `kap:e2_ad^2^2`]
    E2_LEVEL_ONE_LOCAL_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "emb" (MP_TAC o SPEC (e2_tm `LA P (kap:e2_ad^2^2)`)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `kap:e2_ad^2^2`] E2_PEEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:e2_ad^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "peel" o SYM) (K ALL_TAC))))) THEN
  MAP_EVERY EXISTS_TAC
   [e2_tm `LA P (kap:e2_ad^2^2)`; `y:e2_ad^2^2`] THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    SUBGOAL_THEN
     (e2_tm `(y:e2_ad^2^2) = MA kap (IA (JV P (LA P kap)))`)
    SUBST1_TAC THENL
     [USE_THEN "peel" (fun th ->
        GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THEN
      CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(e2_gl_rule
       `!G (x:A) y.
           x IN group_carrier G /\ y IN group_carrier G
           ==> group_mul G (group_mul G x y) (group_inv G y) = x`) THEN
      ASM_SIMP_TAC[E2_EMBED_IN];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring (k:A ring)):(e2_ad^2^2)group`;
      e2_tm `K1M (M:A->bool)`; `kap:e2_ad^2^2`;
      e2_tm `IA (JV P (LA P (kap:e2_ad^2^2)))`] IN_SUBGROUP_MUL) THEN
    REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring (k:A ring)):(e2_ad^2^2)group`;
      e2_tm `K1M (M:A->bool)`;
      e2_tm `JV P (LA P (kap:e2_ad^2^2))`] IN_SUBGROUP_INV) THEN
    REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "peel" (fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    MATCH_MP_TAC E2_LOCAL_TRIVIAL_COMMUTES THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC E2_LOCAL_TRIVIAL_COMMUTES THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Reindexing by 0..n of a Hecke coset system on the embedded matrices of a  *)
(* local set tl that is enumerated injectively by rl (the last part of the   *)
(* proof of GPS_COSET_SYSTEM in FLT/cbd_gps_domain.ml, for any subgroup      *)
(* u).                                                                       *)
(* ------------------------------------------------------------------------- *)

let E2_COSET_SYSTEM_NUMSEG = prove
 (e2_tm
  `!(k:A ring) P (u:e2_ad^2^2->bool) hg (tl:e2_lf^2^2->bool)
    (rl:num->e2_lf^2^2) nn.
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        (!y. y IN tl ==> y IN GLV P) /\
        hecke_coset_system (general_linear_group(adele_ring k)) u hg
          (IMAGE (JV P) tl) (\y. y) /\
        (!m. m < nn + 1 ==> rl m IN tl) /\
        (!x. x IN tl ==> ?m. m < nn + 1 /\ rl m = x) /\
        (!i j. i < nn + 1 /\ j < nn + 1 /\ rl i = rl j ==> i = j)
        ==> hecke_coset_system (general_linear_group(adele_ring k)) u hg
              (0..nn) (\i. JV P (rl i))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_COSET_SYSTEM_REINDEX THEN
  REWRITE_TAC[IN_NUMSEG; LE_0] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     (e2_tm `IMAGE (\i:num. JV P ((rl:num->e2_lf^2^2) i)) (0..nn) =
             IMAGE (JV P) (tl:e2_lf^2^2->bool)`)
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_IMAGE; IN_NUMSEG; LE_0] THEN
      ASM_SMT_TAC[ARITH_RULE `m < n + 1 <=> m <= n`];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `i < nn + 1 /\ j < nn + 1` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `m < n + 1 <=> m <= n`]; ALL_TAC] THEN
  SUBGOAL_THEN
   (e2_tm `(rl:num->e2_lf^2^2) i IN GLV P /\ rl j IN GLV P`)
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(rl:num->e2_lf^2^2) i = rl j` ASSUME_TAC THENL
   [MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL
     [`ring_of_integers(k:A ring)`; `P:A->bool`]
     GROUP_MONOMORPHISM_LOCAL_GL_EMBEDDING)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(INST_TYPE [`:2`,`:N`] (ISPEC `k:A ring`
     GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING)) THEN
    REWRITE_TAC[group_monomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke clause at a prime P outside s for the group K1(M), from the     *)
(* clause for the level K(M): the embedded local system of                   *)
(* GPSD_LOCAL_SYSTEM_NUMSEG is a coset system for both groups                *)
(* (GPSD_LEVEL_SPLIT_TRANSFER, E2_LEVEL_ONE_SPLIT_TRANSFER), and the coset   *)
(* sum of a function that is right invariant under K(M) does not depend on   *)
(* the system for K(M) (HECKE_COSET_SYSTEM_SUM_EQ).                          *)
(* ------------------------------------------------------------------------- *)

let E2_HECKE_CLAUSE = prove
 (e2_tm
  `!(k:A ring) s M P (f:e2_ad^2^2->complex) aP.
        number_field k /\ cbd_level k s (KM M) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s) /\
        (!gx y. gx IN GA /\ y IN KM M ==> f (MA gx y) = f gx) /\
        (?reps. hecke_coset_system (general_linear_group(adele_ring k))
                  (KM M) (hecke_generator k P)
                  (0..ideal_norm (ring_of_integers k) P) reps /\
                (!gx. gx IN GA
                      ==> vsum (0..ideal_norm (ring_of_integers k) P)
                               (\i. f (MA gx (reps i))) = aP * f gx))
        ==> ?reps. hecke_coset_system (general_linear_group(adele_ring k))
                     (K1M M) (hecke_generator k P)
                     (0..ideal_norm (ring_of_integers k) P) reps /\
                   (!gx. gx IN GA
                         ==> vsum (0..ideal_norm (ring_of_integers k) P)
                                  (\i. f (MA gx (reps i))) = aP * f gx)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inv")
   (X_CHOOSE_THEN `reps0:num->e2_ad^2^2`
     (CONJUNCTS_THEN2 (LABEL_TAC "sys0") (LABEL_TAC "sum0")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:A->bool`] E2_LEVEL_GROUPS) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] GPSD_LOCAL_SYSTEM_NUMSEG) THEN
  ASM_REWRITE_TAC[GSYM LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `gP:e2_lf^2^2`
   (X_CHOOSE_THEN `tl:e2_lf^2^2->bool`
     (X_CHOOSE_THEN `rl:num->e2_lf^2^2` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN (e2_tm `hecke_generator (k:A ring) P IN GA`) ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t ->
        is_const t && fst(dest_const t) = "hecke_generator")) (concl th)))
    THEN MATCH_MP_TAC E2_EMBED_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (e2_tm `!y:e2_lf^2^2. y IN tl ==> y IN GLV P`)
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [e2_tm `general_linear_group (KV (P:A->bool)):(e2_lf^2^2)group`;
      `local_integral_set (k:A ring) P`; `gP:e2_lf^2^2`;
      `tl:e2_lf^2^2->bool`; `\y:e2_lf^2^2. y`]
     HECKE_COSET_SYSTEM_REPS_IN_CARRIER) THEN
    ASM_SIMP_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; e2_tm `KM (M:A->bool)`; `P:A->bool`;
    `gP:e2_lf^2^2`; `tl:e2_lf^2^2->bool`] GPSD_LEVEL_SPLIT_TRANSFER) THEN
  ASM_REWRITE_TAC[GSYM LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `M:A->bool`; `P:A->bool`;
    `gP:e2_lf^2^2`; `tl:e2_lf^2^2->bool`] E2_LEVEL_ONE_SPLIT_TRANSFER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `P:A->bool`; e2_tm `KM (M:A->bool)`;
    `hecke_generator (k:A ring) P`; `tl:e2_lf^2^2->bool`;
    `rl:num->e2_lf^2^2`; `ideal_norm (ring_of_integers (k:A ring)) P`]
   E2_COSET_SYSTEM_NUMSEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `P:A->bool`; e2_tm `K1M (M:A->bool)`;
    `hecke_generator (k:A ring) P`; `tl:e2_lf^2^2->bool`;
    `rl:num->e2_lf^2^2`; `ideal_norm (ring_of_integers (k:A ring)) P`]
   E2_COSET_SYSTEM_NUMSEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC (e2_tm `\i:num. JV P ((rl:num->e2_lf^2^2) i)`) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `gx:e2_ad^2^2` THEN DISCH_TAC THEN
  REMOVE_THEN "sum0" (MP_TAC o SPEC `gx:e2_ad^2^2`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(e2_ad^2^2)group`;
    e2_tm `KM (M:A->bool)`; `hecke_generator (k:A ring) P`;
    `0..ideal_norm (ring_of_integers (k:A ring)) P`;
    `reps0:num->e2_ad^2^2`;
    `0..ideal_norm (ring_of_integers (k:A ring)) P`;
    e2_tm `\i:num. JV P ((rl:num->e2_lf^2^2) i)`;
    `f:e2_ad^2^2->complex`; `gx:e2_ad^2^2`]
   HECKE_COSET_SYSTEM_SUM_EQ) THEN
  ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The realization over a number field k, on a domain d on which the member  *)
(* is square integrable: the clauses of smooth_cusp_realization_at from      *)
(* those of isotypic_cusp_form_at (in the class space at the level K(M)).    *)
(* Only three clauses change: the L2 clause (the domain), the invariance     *)
(* (K1(M): hypothesis) and the Hecke clause (E2_HECKE_CLAUSE).               *)
(* ------------------------------------------------------------------------- *)

let E2_REALIZATION = prove
 (e2_tm
  `!(k:A ring) s0 xc M s N a b chi cht f d.
        number_field k /\ cbd_level k s (KM M) /\
        f IN cbd_class_space k s0 xc (KM M) s (cbd_ktypes k)
               ((N,a,b),chi,cht) /\
        ~(f = (\gx. Cx(&0))) /\
        (!gx y. gx IN GA /\ y IN K1M M ==> f (MA gx y) = f gx) /\
        f IN measure_lp
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                d)
              (&2)
        ==> is_genuine_cusp_realization_at k
              (production_pins_of k d
                (\J. adelic_level_one k J INTER finite_adelic_gl_subgroup k)
                (hecke_generator k)
                (adelic_box k
                  (@w. free_basis (integer_ring,ring_of_integers k)
                         (ring_of_int k)
                         (extension_degree (subfield_generated k {},k) I)
                         w)))
              (to_raw_central k (M,a,b)) (f,xc,s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_genuine_cusp_realization_at; to_raw_central;
              production_pins_of; smooth_cusp_realization_at;
              cbd_class_space; IN_ELIM_THM; isotypic_cusp_form_at] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["mul"; "nz"; "fin"; "van"; "cusp"; "smooth"; "cont"; "inv";
          "hecke"; "scal"; "arch1"; "arch2"] (CONJUNCTS th))) THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `~(f = (\gx:e2_ad^2^2. Cx(&0)))` THEN
    REWRITE_TAC[FUN_EQ_THM; NOT_FORALL_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g0:e2_ad^2^2` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(fun th -> USE_THEN "van" (MP_TAC o C MATCH_MP th)) THEN
    ASM_REWRITE_TAC[];
    USE_THEN "mul" ACCEPT_TAC;
    USE_THEN "nz" ACCEPT_TAC;
    USE_THEN "cusp" MP_TAC THEN
    REWRITE_TAC[adelic_cusp_form; automorphic_function] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "smooth" ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "fin" ACCEPT_TAC;
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[hecke_coset_system; GSYM CONJ_ASSOC]
      E2_HECKE_CLAUSE) THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "hecke" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`P:A->bool`; `g0:e2_ad^2^2`] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
    USE_THEN "scal" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "cont" ACCEPT_TAC]);;

(* ========================================================================= *)
(* END_LVL_REALIZATION (the statement of the interface): over the rationals  *)
(* the general Siegel domain is the centre-cut Siegel set (E2_GSD_RATIONAL), *)
(* on which the member is square integrable (E2_CLASS_SPACE_L2_SIEGEL).      *)
(* ========================================================================= *)

let END_LVL_REALIZATION = prove
 (vsubst [`subfield_generated real_ring {}:real ring`,`qr:real ring`]
   `!alpha beta s0 xc M s N a b chi cht f.
        is_slab_fundamental_domain (qr:real ring) alpha beta s0 /\
        hecke_character qr xc /\ has_modulus qr xc (&1) /\
        chi IN cbd_ktypes qr /\
        ring_ideal (ring_of_integers qr) M /\ ~(M = {ring_0 qr}) /\
        (!p. prime_ideal (ring_of_integers qr) p /\ ~(p = {ring_0 qr}) /\
             M SUBSET p
             ==> p IN s) /\
        cbd_level qr s
          (adelic_principal_level qr M INTER finite_adelic_gl_subgroup qr) /\
        f IN cbd_class_space qr s0 xc
               (adelic_principal_level qr M INTER
                finite_adelic_gl_subgroup qr)
               s (cbd_ktypes qr) ((N,a,b),chi,cht) /\
        ~(f = (\gx. Cx(&0))) /\
        (!gx y. gx IN group_carrier(general_linear_group(adele_ring qr)) /\
                y IN (adelic_level_one qr M INTER
                      finite_adelic_gl_subgroup qr)
                ==> f(ring_matrix_mul (adele_ring qr) gx y) = f gx)
        ==> is_genuine_cusp_realization_at qr
              (production_pins_of qr (general_siegel_domain qr)
                 (\J. adelic_level_one qr J INTER
                      finite_adelic_gl_subgroup qr)
                 (hecke_generator qr)
                 (adelic_box qr
                   (@w. free_basis (integer_ring,ring_of_integers qr)
                          (ring_of_int qr)
                          (extension_degree (subfield_generated qr {},qr) I)
                          w)))
              (to_raw_central qr (M,a,b)) (f,xc,s)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:real`,`:A`] E2_REALIZATION) THEN
  E2_EXISTS_FV ["s0"; "N"; "chi"; "cht"] THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD; E2_GSD_RATIONAL] THEN
  MATCH_MP_TAC(INST_TYPE [`:real`,`:A`] E2_CLASS_SPACE_L2_SIEGEL) THEN
  W(fun gl -> MAP_EVERY EXISTS_TAC
     [e2_fv gl "alpha"; e2_fv gl "beta"; e2_fv gl "s0"; e2_fv gl "xc";
      `&1:real`;
      `adelic_principal_level (subfield_generated real_ring {})
         (M:real->bool) INTER
       finite_adelic_gl_subgroup (subfield_generated real_ring {})`;
      e2_fv gl "s";
      mk_pair(e2_fv gl "N",mk_pair(e2_fv gl "a",e2_fv gl "b"));
      e2_fv gl "chi"; e2_fv gl "cht"]) THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* ========================================================================= *)
(* END_LVL_UNIT_EIGENSYSTEM and END_LVL (the main statement).                *)
(* ========================================================================= *)

let END_LVL_UNIT_EIGENSYSTEM = prove
 (`!a b. hecke_eigensystem (subfield_generated real_ring {}) complex_ring
           (ring_carrier(ring_of_integers (subfield_generated real_ring {})),
            a,b)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[hecke_eigensystem; RING_IDEAL_CARRIER; COMPLEX_RING_CLAUSES;
              IN_UNIV] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC `ring_of_integers (subfield_generated real_ring {})`
    RING_1) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS; IN_SING] THEN
  MATCH_MP_TAC FIELD_NONTRIVIAL THEN MATCH_MP_TAC NUMBER_FIELD_IMP_FIELD THEN
  REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD]);;

(* Choice of the witnesses of ?x1 .. xn. P with given names.                 *)

let rec E2_CHOOSE (names:string list) (ttac:thm_tactic) (th:thm) : tactic =
  match names with
    [] -> ttac th
  | n::rest ->
      let x,_ = dest_exists(concl th) in
      X_CHOOSE_THEN (mk_var(n,type_of x)) (E2_CHOOSE rest ttac) th;;

(* ------------------------------------------------------------------------- *)
(* END_LVL: from END_REAL, the three statements above and                    *)
(* NUMBER_FIELD_RATIONAL_FIELD: the level one vector at the level            *)
(* (K(M),s'), its realization, and END_REAL at that level for the            *)
(* archimedean clauses.                                                      *)
(* ------------------------------------------------------------------------- *)

let END_LVL = prove
 (vsubst [`subfield_generated real_ring {}:real ring`,`qr:real ring`]
   `!alpha beta s0 xc U s N a b wt cht lam.
        is_slab_fundamental_domain (qr:real ring) alpha beta s0 /\
        hecke_character qr xc /\ has_modulus qr xc (&1) /\
        cbd_level qr s U /\
        cbd_weight_type qr wt IN cbd_ktypes qr /\
        ~(cbd_class_space qr s0 xc U s (cbd_ktypes qr)
            ((N,a,b),cbd_weight_type qr wt,cht) SUBSET {(\gx. Cx(&0))}) /\
        cbd_table_casimir qr (cbd_ktypes qr)
          ((N,a,b),cbd_weight_type qr wt,cht) lam
        ==> hecke_eigensystem qr complex_ring
              (ring_carrier(ring_of_integers qr),a,b) /\
            arch_occurs_in_class_of qr (general_siegel_domain qr)
              (ring_carrier(ring_of_integers qr),a,b)
              (\f. !w. w IN real_infinite_places qr
                       ==> has_arch_character_at0 qr w
                             (arch_weight_char_real wt) f /\
                           arch_smooth_at qr w f /\
                           !gx. gx IN group_carrier
                                       (general_linear_group(adele_ring qr))
                                ==> arch_casimir_real qr w f gx =
                                    lam * f gx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[END_LVL_UNIT_EIGENSYSTEM] THEN
  W(fun gl -> let v = e2_fv gl in
    let wtq = `cbd_weight_type (subfield_generated real_ring {}) wt` in
    let tb =
      mk_pair(mk_pair(v "N",mk_pair(v "a",v "b")),mk_pair(wtq,v "cht")) in
    MP_TAC(ISPECL [v "alpha"; v "beta"; v "s0"; v "xc"; v "U"; v "s"; tb]
      END_LVL_LEVEL_ONE_VECTOR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(E2_CHOOSE ["M"; "s'"; "f"] STRIP_ASSUME_TAC)) THEN
  W(fun gl -> let v = e2_fv gl in
    let wtq = `cbd_weight_type (subfield_generated real_ring {}) wt` in
    MP_TAC(ISPECL [v "alpha"; v "beta"; v "s0"; v "xc"; v "M"; v "s'";
                   v "N"; v "a"; v "b"; wtq; v "cht"; v "f"]
      END_LVL_REALIZATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[arch_occurs_in_class_of] THEN
    MAP_EVERY EXISTS_TAC [v "M"; v "a"; v "b"] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[hecke_eigensystem; COMPLEX_RING_CLAUSES; IN_UNIV];
      REWRITE_TAC[agrees_away_from_finite] THEN
      EXISTS_TAC `{}:(real->bool)->bool` THEN REWRITE_TAC[FINITE_EMPTY];
      MAP_EVERY EXISTS_TAC [v "f"; v "xc"; v "s'"] THEN
      ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:real->real` THEN DISCH_TAC THEN
      MATCH_MP_TAC(INST_TYPE [`:real`,`:A`] END_REAL) THEN
      MAP_EVERY EXISTS_TAC
       [v "alpha"; v "beta"; v "s0"; v "xc";
        `adelic_principal_level (subfield_generated real_ring {})
           (M:real->bool) INTER
         finite_adelic_gl_subgroup (subfield_generated real_ring {})`;
        v "s'"; v "N"; v "a"; v "b"; v "cht"] THEN
      ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD]]));;

(* ------------------------------------------------------------------------- *)
(* The parsing devices of this file are removed and the interface restored.  *)
(* ------------------------------------------------------------------------- *)

the_implicit_types := e2_saved_implicit_types;;
remove_type_abbrev "e2_ad";;
remove_type_abbrev "e2_fa";;
remove_type_abbrev "e2_lf";;
the_interface := cbd_end_level_saved_interface;;
type_invention_error := cbd_end_level_saved_tie;;
