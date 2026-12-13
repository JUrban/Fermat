(* ========================================================================= *)
(* Tate vectors of a group that is uniformized by a real vector space.       *)
(*                                                                           *)
(* Let tr be an abelian group and ee a map from the real functions on an     *)
(* index type K into tr that is additive and whose kernel consists of the    *)
(* functions with integer values on a finite set ks: tr contains the torus   *)
(* (R/Z)^ks (for the degree 0 divisor classes of a complex curve of genus g  *)
(* this is Abel's theorem, with ks the 2 g elements of a basis of the period *)
(* lattice). The first part gives the rules of calculation for ee            *)
(* (REAL_TORUS_EQ, _NEG, _POW, _ZPOW, _SUM, _SUM_DELTA). The second part is  *)
(* about a group gr with a monomorphism io into tr whose image contains the  *)
(* points ee r with p^m r integral: the points xv k m of gr over the         *)
(* vectors (1/p^m) e_k form elements of the Tate module of gr                *)
(* (REAL_TORUS_TATE_VECTORS), they are independent at level 1                *)
(* (REAL_TORUS_TATE_INDEPENDENT) and distinct (REAL_TORUS_TATE_INJECTIVE),   *)
(* and an endomorphism of gr that is given on tr by an integer matrix acts   *)
(* on them by that matrix (REAL_TORUS_TATE_OPERATOR). With period data for  *)
(* the matrices the rational Tate module of gr then has a basis of two       *)
(* elements over the algebra of the operators: RATIONAL_TATE_MODULE_RANK_    *)
(* TWO_OF_REAL_TORUS (through the form RATIONAL_TATE_MODULE_RANK_TWO_OF_     *)
(* PERIODS_FAMILY of the theorem with period data, for a family of Tate      *)
(* vectors).                                                                 *)
(* ========================================================================= *)

let mg_lat_torus_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_lat_commute.ml";;
type_invention_error := true;;

let mg_lat_torus_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* The four hypotheses on (tr,ks,ee), in the order of the statements below.  *)

let mgx_parts ht =
  let ab,t1 = CONJ_PAIR ht in
  let e1,t2 = CONJ_PAIR t1 in
  let e2,e3 = CONJ_PAIR t2 in
  ab,e1,e2,e3;;

(* ------------------------------------------------------------------------- *)
(* Two small facts on real sums and integers.                                *)
(* ------------------------------------------------------------------------- *)

let SUM_DELTA_INDEX = prove
 (`!(s:K->bool) (a:K->real) k.
        sum s (\y. if k = y then a y else &0) = if k IN s then a k else &0`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(\y:K. if k = y then (a:K->real) y else &0) =
    (\y. if y = k then a k else &0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:K` THEN
    ASM_CASES_TAC `k:K = y` THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[SUM_DELTA]]);;

let INTEGER_NUM_FRACTION = prove
 (`!c p. c < p /\ integer(&c * inv(&p)) ==> c = 0`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `c = 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ &0 < &p` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `&c * inv(&p)` REAL_ABS_INTEGER_LEMMA) THEN
  ASM_REWRITE_TAC[REAL_ENTIRE; REAL_INV_EQ_0; REAL_OF_NUM_EQ; REAL_ABS_MUL;
                  REAL_ABS_INV; REAL_ABS_NUM; GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID; REAL_OF_NUM_LE] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The rules of calculation for an additive map ee from the real functions   *)
(* on K into an abelian group tr whose kernel is the set of the functions    *)
(* with integer values on ks.                                                *)
(* ------------------------------------------------------------------------- *)

let REAL_TORUS_EQ = prove
 (`!(tr:B group) (ks:K->bool) (ee:(K->real)->B).
        abelian_group tr /\
        (!r. ee r IN group_carrier tr) /\
        (!r r'. ee (\k. r k + r' k) = group_mul tr (ee r) (ee r')) /\
        (!r. ee r = group_id tr <=> !k. k IN ks ==> integer (r k))
        ==> !r r'. (!k. k IN ks ==> r k = r' k) ==> ee r = ee r'`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun ht ->
    let ab,e1,e2,e3 = mgx_parts ht in
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`\k:K. (r:K->real) k - r' k`; `r':K->real`] e2) THEN
    REWRITE_TAC[REAL_SUB_ADD; ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(ee:(K->real)->B) (\k. r k - r' k) = group_id tr`
    SUBST1_TAC THENL
     [REWRITE_TAC[e3] THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `k:K`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_SUB_REFL; INTEGER_CLOSED];
      MATCH_MP_TAC GROUP_MUL_LID THEN REWRITE_TAC[e1]]));;

let REAL_TORUS_NEG = prove
 (`!(tr:B group) (ks:K->bool) (ee:(K->real)->B).
        abelian_group tr /\
        (!r. ee r IN group_carrier tr) /\
        (!r r'. ee (\k. r k + r' k) = group_mul tr (ee r) (ee r')) /\
        (!r. ee r = group_id tr <=> !k. k IN ks ==> integer (r k))
        ==> !r. ee (\k. --(r k)) = group_inv tr (ee r)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun ht ->
    let ab,e1,e2,e3 = mgx_parts ht in
    GEN_TAC THEN CONV_TAC SYM_CONV THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_LINV_EQ o snd) THEN
    REWRITE_TAC[e1] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM e2; e3; REAL_ADD_RINV; INTEGER_CLOSED]));;

let REAL_TORUS_POW = prove
 (`!(tr:B group) (ks:K->bool) (ee:(K->real)->B).
        abelian_group tr /\
        (!r. ee r IN group_carrier tr) /\
        (!r r'. ee (\k. r k + r' k) = group_mul tr (ee r) (ee r')) /\
        (!r. ee r = group_id tr <=> !k. k IN ks ==> integer (r k))
        ==> !r n. ee (\k. &n * r k) = group_pow tr (ee r) n`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun ht ->
    let ab,e1,e2,e3 = mgx_parts ht in
    GEN_TAC THEN INDUCT_TAC THENL
     [REWRITE_TAC[group_pow; REAL_MUL_LZERO; e3; INTEGER_CLOSED];
      REWRITE_TAC[group_pow] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[GSYM e2] THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; GSYM REAL_OF_NUM_SUC] THEN REAL_ARITH_TAC]));;

let REAL_TORUS_ZPOW = prove
 (`!(tr:B group) (ks:K->bool) (ee:(K->real)->B).
        abelian_group tr /\
        (!r. ee r IN group_carrier tr) /\
        (!r r'. ee (\k. r k + r' k) = group_mul tr (ee r) (ee r')) /\
        (!r. ee r = group_id tr <=> !k. k IN ks ==> integer (r k))
        ==> !r z. ee (\k. real_of_int z * r k) = group_zpow tr (ee r) z`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun ht ->
    let ab,e1,e2,e3 = mgx_parts ht in
    let neg = MATCH_MP REAL_TORUS_NEG ht
    and pw = MATCH_MP REAL_TORUS_POW ht in
    GEN_TAC THEN
    REWRITE_TAC[FORALL_INT_CASES; int_of_num_th; int_neg_th; GROUP_NPOW;
                REAL_MUL_LNEG] THEN
    SIMP_TAC[GROUP_ZPOW_NEG; e1; GROUP_NPOW] THEN
    REWRITE_TAC[neg; pw]));;

let REAL_TORUS_SUM = prove
 (`!(tr:B group) (ks:K->bool) (ee:(K->real)->B).
        abelian_group tr /\
        (!r. ee r IN group_carrier tr) /\
        (!r r'. ee (\k. r k + r' k) = group_mul tr (ee r) (ee r')) /\
        (!r. ee r = group_id tr <=> !k. k IN ks ==> integer (r k))
        ==> !(f:Y->K->real) s.
                FINITE s
                ==> ee (\k. sum s (\y. f y k)) =
                    group_sum tr s (\y. ee (f y))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun ht ->
    let ab,e1,e2,e3 = mgx_parts ht in
    GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[SUM_CLAUSES; CONJUNCT1(SPEC_ALL GROUP_SUM_CLAUSES_EXISTS);
                  e3; INTEGER_CLOSED];
      MAP_EVERY X_GEN_TAC [`y0:Y`; `s:Y->bool`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[SUM_CLAUSES; ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT;
                   ab; e1] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[GSYM e2]]));;

(* The sum over ks of the points of the vectors a y * e_y is the point of a. *)

let REAL_TORUS_SUM_DELTA = prove
 (`!(tr:B group) (ks:K->bool) (ee:(K->real)->B).
        FINITE ks /\
        abelian_group tr /\
        (!r. ee r IN group_carrier tr) /\
        (!r r'. ee (\k. r k + r' k) = group_mul tr (ee r) (ee r')) /\
        (!r. ee r = group_id tr <=> !k. k IN ks ==> integer (r k))
        ==> !a:K->real.
                group_sum tr ks (\y. ee (\k. if k = y then a y else &0)) =
                ee a`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let fin = CONJUNCT1 th and ht = CONJUNCT2 th in
    let sm = MATCH_MP REAL_TORUS_SUM ht
    and eq = MATCH_MP REAL_TORUS_EQ ht in
    GEN_TAC THEN
    MP_TAC(MATCH_MP
     (ISPEC `\(y:K) (k:K). if k = y then (a:K->real) y else &0` sm) fin) THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC eq THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[SUM_DELTA_INDEX]));;

(* ------------------------------------------------------------------------- *)
(* A group gr with a monomorphism io into tr. The hypotheses on (gr,io) and  *)
(* on the points xv k m, in the order of the statements below.               *)
(* ------------------------------------------------------------------------- *)

let mgx_gparts hg =
  let pr,t1 = CONJ_PAIR hg in
  let abg,t2 = CONJ_PAIR t1 in
  let hom,t3 = CONJ_PAIR t2 in
  let inj,hx = CONJ_PAIR t3 in
  pr,abg,hom,inj,hx;;

let INTEGER_POW_DELTA = prove
 (`!p m (k:K) k'.
        prime p
        ==> integer(&p pow m * (if k' = k then inv(&p pow m) else &0))`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[REAL_MUL_RZERO; INTEGER_CLOSED] THEN
  SUBGOAL_THEN `&p pow m * inv(&p pow m) = &1` SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_MUL_RINV THEN
    REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    REWRITE_TAC[INTEGER_CLOSED]]);;

(* If the image of io contains the points of the vectors r with p^m r        *)
(* integral on ks, there are points xv k m of gr over the vectors            *)
(* (1 / p^m) e_k.                                                            *)

let REAL_TORUS_TATE_VECTORS_EXIST = prove
 (`!(gr:A group) (io:A->B) p (ks:K->bool) (ee:(K->real)->B).
        prime p /\
        (!m r. (!k. k IN ks ==> integer(&p pow m * r k))
               ==> ?z. z IN group_carrier gr /\ io z = ee r)
        ==> ?xv:K->num->A.
              !k m. xv k m IN group_carrier gr /\
                    io (xv k m) =
                    ee (\k'. if k' = k then inv(&p pow m) else &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SKOLEM_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:K`; `m:num`] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `m:num` THEN
  X_GEN_TAC `k':K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGER_POW_DELTA THEN ASM_REWRITE_TAC[]);;

(* They are elements of the Tate module of gr.                               *)

let REAL_TORUS_TATE_VECTORS = prove
 (`!(gr:A group) (tr:B group) (io:A->B) p (ks:K->bool) (ee:(K->real)->B)
    (xv:K->num->A).
        (prime p /\ abelian_group gr /\ group_homomorphism (gr,tr) io /\
         (!x y. x IN group_carrier gr /\ y IN group_carrier gr /\
                io x = io y ==> x = y) /\
         (!k m. xv k m IN group_carrier gr /\
                io (xv k m) =
                ee (\k'. if k' = k then inv(&p pow m) else &0))) /\
        abelian_group tr /\
        (!r. ee r IN group_carrier tr) /\
        (!r r'. ee (\k. r k + r' k) = group_mul tr (ee r) (ee r')) /\
        (!r. ee r = group_id tr <=> !k. k IN ks ==> integer (r k))
        ==> !k. xv k IN group_carrier (tate_module gr p)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let hg,ht = CONJ_PAIR th in
    let pr,abg,hom,inj,hx = mgx_gparts hg in
    let ab,e1,e2,e3 = mgx_parts ht in
    let pw = MATCH_MP REAL_TORUS_POW ht in
    let homp = MATCH_MP GROUP_HOMOMORPHISM_POW hom in
    let hid =
      CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [group_homomorphism] hom)) in
    X_GEN_TAC `k:K` THEN REWRITE_TAC[MATCH_MP IN_TATE_MODULE abg] THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[hx] THEN CONJ_TAC THEN
    MATCH_MP_TAC inj THEN
    SIMP_TAC[GROUP_POW; GROUP_ID; hx; homp; hid] THEN
    REWRITE_TAC[GSYM pw] THENL
     [REWRITE_TAC[e3; GSYM REAL_OF_NUM_POW] THEN X_GEN_TAC `k':K` THEN
      DISCH_TAC THEN MATCH_MP_TAC INTEGER_POW_DELTA THEN ACCEPT_TAC pr;
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k':K` THEN
      COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_RZERO] THEN
      REWRITE_TAC[real_pow; REAL_INV_MUL; REAL_MUL_ASSOC] THEN
      SUBGOAL_THEN `&p * inv(&p) = &1`
       (fun th -> REWRITE_TAC[th; REAL_MUL_LID]) THEN
      MATCH_MP_TAC REAL_MUL_RINV THEN REWRITE_TAC[REAL_OF_NUM_EQ] THEN
      MATCH_MP_TAC PRIME_IMP_NZ THEN ACCEPT_TAC pr]));;

(* They are independent at level 1.                                          *)

let REAL_TORUS_TATE_INDEPENDENT = prove
 (`!(gr:A group) (tr:B group) (io:A->B) p (ks:K->bool) (ee:(K->real)->B)
    (xv:K->num->A).
        FINITE ks /\
        (prime p /\ abelian_group gr /\ group_homomorphism (gr,tr) io /\
         (!x y. x IN group_carrier gr /\ y IN group_carrier gr /\
                io x = io y ==> x = y) /\
         (!k m. xv k m IN group_carrier gr /\
                io (xv k m) =
                ee (\k'. if k' = k then inv(&p pow m) else &0))) /\
        abelian_group tr /\
        (!r. ee r IN group_carrier tr) /\
        (!r r'. ee (\k. r k + r' k) = group_mul tr (ee r) (ee r')) /\
        (!r. ee r = group_id tr <=> !k. k IN ks ==> integer (r k))
        ==> !c:K->num.
              (!k. k IN ks ==> c k < p) /\
              group_sum gr ks (\k. group_pow gr (xv k 1) (c k)) = group_id gr
              ==> !k. k IN ks ==> c k = 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let fin,rest = CONJ_PAIR th in
    let hg,ht = CONJ_PAIR rest in
    let pr,abg,hom,inj,hx = mgx_gparts hg in
    let ab,e1,e2,e3 = mgx_parts ht in
    let pw = MATCH_MP REAL_TORUS_POW ht in
    let sd = MATCH_MP REAL_TORUS_SUM_DELTA (CONJ fin ht) in
    let homp = MATCH_MP GROUP_HOMOMORPHISM_POW hom in
    let hid =
      CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [group_homomorphism] hom)) in
    X_GEN_TAC `c:K->num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o AP_TERM `io:A->B`)) THEN
    REWRITE_TAC[hid] THEN
    MP_TAC(ISPECL
     [`gr:A group`; `tr:B group`; `io:A->B`; `ks:K->bool`;
      `\k:K. group_pow gr ((xv:K->num->A) k 1) (c k)`]
     GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [SIMP_TAC[abg; ab; hom; FINITE_RESTRICT; fin; GROUP_POW; hx];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `group_sum tr ks
       ((io:A->B) o (\k:K. group_pow gr ((xv:K->num->A) k 1) (c k))) =
      (ee:(K->real)->B) (\k. &(c k) * inv(&p pow 1))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `group_sum (tr:B group) ks
         (\y:K. (ee:(K->real)->B)
                 (\k. if k = y then &((c:K->num) y) * inv(&p pow 1)
                      else &0))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
        REWRITE_TAC[o_THM] THEN SIMP_TAC[homp; hx] THEN
        REWRITE_TAC[GSYM pw] THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k':K` THEN
        COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_RZERO];
        REWRITE_TAC[sd]];
      ALL_TAC] THEN
    REWRITE_TAC[e3; REAL_POW_1] THEN DISCH_TAC THEN
    X_GEN_TAC `k:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC INTEGER_NUM_FRACTION THEN EXISTS_TAC `p:num` THEN
    ASM_SIMP_TAC[]));;

(* They are distinct.                                                        *)

let REAL_TORUS_TATE_INJECTIVE = prove
 (`!(gr:A group) (tr:B group) (io:A->B) p (ks:K->bool) (ee:(K->real)->B)
    (xv:K->num->A).
        (prime p /\ abelian_group gr /\ group_homomorphism (gr,tr) io /\
         (!x y. x IN group_carrier gr /\ y IN group_carrier gr /\
                io x = io y ==> x = y) /\
         (!k m. xv k m IN group_carrier gr /\
                io (xv k m) =
                ee (\k'. if k' = k then inv(&p pow m) else &0))) /\
        abelian_group tr /\
        (!r. ee r IN group_carrier tr) /\
        (!r r'. ee (\k. r k + r' k) = group_mul tr (ee r) (ee r')) /\
        (!r. ee r = group_id tr <=> !k. k IN ks ==> integer (r k))
        ==> !k k'. k IN ks /\ k' IN ks /\ xv k = xv k' ==> k = k'`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let hg,ht = CONJ_PAIR th in
    let pr,abg,hom,inj,hx = mgx_gparts hg in
    let ab,e1,e2,e3 = mgx_parts ht in
    let neg = MATCH_MP REAL_TORUS_NEG ht in
    let hx2 = GEN_ALL(CONJUNCT2(SPEC_ALL hx)) in
    MAP_EVERY X_GEN_TAC [`k:K`; `k':K`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `io:A->B` o C AP_THM `1`) THEN
    REWRITE_TAC[hx2] THEN
    DISCH_THEN(fun eqth ->
      MP_TAC(SPECL
       [`\x:K. if x = k then inv(&p pow 1) else &0`;
        `\x:K. --(if x = k' then inv(&p pow 1) else &0)`] e2) THEN
      REWRITE_TAC[neg; eqth]) THEN
    SIMP_TAC[GROUP_MUL_RINV; e1] THEN REWRITE_TAC[e3] THEN
    DISCH_THEN(MP_TAC o SPEC `k:K`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_NEG_0; REAL_ADD_RID; REAL_POW_1] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`1`; `p:num`] INTEGER_NUM_FRACTION) THEN
    ASM_REWRITE_TAC[REAL_MUL_LID] THEN
    MP_TAC(MATCH_MP PRIME_GE_2 pr) THEN ARITH_TAC));;

(* An endomorphism f of gr that corresponds under io to a map fo of tr       *)
(* which acts on the points of tr by an integer matrix N acts on the Tate    *)
(* vectors by N.                                                             *)

let REAL_TORUS_TATE_OPERATOR = prove
 (`!(gr:A group) (tr:B group) (io:A->B) p (ks:K->bool) (ee:(K->real)->B)
    (xv:K->num->A) (f:A->A) (fo:B->B) (N:K->K->int).
        (FINITE ks /\ group_homomorphism (gr,gr) f /\
         (!z. z IN group_carrier gr ==> io (f z) = fo (io z)) /\
         (!r. fo (ee r) =
              ee (\y. sum ks (\x. r x * real_of_int (N x y))))) /\
        (prime p /\ abelian_group gr /\ group_homomorphism (gr,tr) io /\
         (!x y. x IN group_carrier gr /\ y IN group_carrier gr /\
                io x = io y ==> x = y) /\
         (!k m. xv k m IN group_carrier gr /\
                io (xv k m) =
                ee (\k'. if k' = k then inv(&p pow m) else &0))) /\
        abelian_group tr /\
        (!r. ee r IN group_carrier tr) /\
        (!r r'. ee (\k. r k + r' k) = group_mul tr (ee r) (ee r')) /\
        (!r. ee r = group_id tr <=> !k. k IN ks ==> integer (r k))
        ==> !x m. x IN ks
                  ==> f (xv x m) =
                      group_sum gr ks
                       (\y. group_zpow gr (xv y m) (N x y))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let h1,rest = CONJ_PAIR th in
    let fin,t1 = CONJ_PAIR h1 in
    let fhom,t2 = CONJ_PAIR t1 in
    let fio,fee = CONJ_PAIR t2 in
    let hg,ht = CONJ_PAIR rest in
    let pr,abg,hom,inj,hx = mgx_gparts hg in
    let ab,e1,e2,e3 = mgx_parts ht in
    let zp = MATCH_MP REAL_TORUS_ZPOW ht in
    let sd = MATCH_MP REAL_TORUS_SUM_DELTA (CONJ fin ht) in
    let eq = MATCH_MP REAL_TORUS_EQ ht in
    let homz = MATCH_MP GROUP_HOMOMORPHISM_ZPOW hom in
    let hx1 = GEN_ALL(CONJUNCT1(SPEC_ALL hx))
    and hx2 = GEN_ALL(CONJUNCT2(SPEC_ALL hx)) in
    MAP_EVERY X_GEN_TAC [`x:K`; `m:num`] THEN DISCH_TAC THEN
    MATCH_MP_TAC inj THEN REWRITE_TAC[GROUP_SUM] THEN CONJ_TAC THENL
     [MP_TAC(GEN_REWRITE_RULE I [group_homomorphism] fhom) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN REWRITE_TAC[hx1];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`gr:A group`; `tr:B group`; `io:A->B`; `ks:K->bool`;
      `\y:K. group_zpow gr ((xv:K->num->A) y m) ((N:K->K->int) x y)`]
     GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [SIMP_TAC[abg; ab; hom; FINITE_RESTRICT; fin; GROUP_ZPOW; hx1];
      DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[fio; hx1] THEN REWRITE_TAC[hx2; fee] THEN
    TRANS_TAC EQ_TRANS
     `(ee:(K->real)->B)
       (\y. real_of_int ((N:K->K->int) x y) * inv(&p pow m))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC eq THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `sum ks (\x':K. if x = x'
                       then real_of_int ((N:K->K->int) x' y) *
                            inv(&p pow m)
                       else &0)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `x':K` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN ASM_CASES_TAC `x:K = x'` THENL
         [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[] THEN
          MATCH_ACCEPT_TAC REAL_MUL_SYM;
          ASM_REWRITE_TAC[REAL_MUL_LZERO]];
        ASM_REWRITE_TAC[SUM_DELTA_INDEX]];
      CONV_TAC SYM_CONV THEN
      TRANS_TAC EQ_TRANS
       `group_sum (tr:B group) ks
         (\y:K. (ee:(K->real)->B)
                 (\k. if k = y
                      then real_of_int ((N:K->K->int) x y) * inv(&p pow m)
                      else &0))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
        REWRITE_TAC[o_THM] THEN SIMP_TAC[homz; hx1] THEN
        REWRITE_TAC[hx2; GSYM zp] THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k':K` THEN
        COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_RZERO];
        REWRITE_TAC[sd]]]));;

(* ------------------------------------------------------------------------- *)
(* The theorem with period data for a family of Tate vectors xv k indexed    *)
(* by a set ks (in place of a set of Tate vectors).                          *)
(* ------------------------------------------------------------------------- *)

let VSUM_IMAGE_LEFT_INVERSE = prove
 (`!(f:K->P) (g:P->K) s (h:P->K->complex).
        FINITE s /\ (!x. x IN s ==> g (f x) = x)
        ==> vsum (IMAGE f s) (\y. h y (g y)) = vsum s (\k. h (f k) k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:K->P`; `\y:P. (h:P->K->complex) y (g y)`; `s:K->bool`]
    VSUM_IMAGE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[]);;

let RATIONAL_TATE_MODULE_RANK_TWO_OF_PERIODS_FAMILY = prove
 (`!(gr:A group) p G (II:I->bool) (op:I->A->A) (ks:K->bool)
    (xv:K->num->A) (N:I->K->K->int) (lam:K->num->complex)
    (Sm:I->num->num->real) (ph:num->complex).
        (prime p /\ abelian_group gr /\ 0 < G /\ ks HAS_SIZE 2 * G /\
         (!k k'. k IN ks /\ k' IN ks /\ xv k = xv k' ==> k = k') /\
         (!k. k IN ks ==> xv k IN group_carrier (tate_module gr p)) /\
         (!c. (!k. k IN ks ==> c k < p) /\
              group_sum gr ks (\k. group_pow gr (xv k 1) (c k)) = group_id gr
              ==> !k. k IN ks ==> c k = 0) /\
         (!n. {z | z IN group_carrier gr /\
                   group_pow gr z (p EXP n) = group_id gr}
              HAS_SIZE p EXP (n * (2 * G))) /\
         (!i. i IN II ==> group_homomorphism (gr,gr) (op i)) /\
         (!i i' x. i IN II /\ i' IN II /\ x IN group_carrier gr
                   ==> op i (op i' x) = op i' (op i x)) /\
         (?i. i IN II /\ !x. x IN group_carrier gr ==> op i x = x) /\
         (!i x n. i IN II /\ x IN ks
                  ==> op i (xv x n) =
                      group_sum gr ks
                       (\y. group_zpow gr (xv y n) (N i x y)))) /\
        (!i i'. i IN II /\ i' IN II
                ==> ?i''. i'' IN II /\
                          !x. x IN group_carrier gr
                              ==> op i'' x = op i (op i' x)) /\
        (!u:num->complex.
            ?r:K->real.
                !j. j < G ==> u j = vsum ks (\y. Cx(r y) * lam y j)) /\
        (!r:K->real.
            (!j. j < G ==> vsum ks (\y. Cx(r y) * lam y j) = Cx(&0))
            ==> !y. y IN ks ==> r y = &0) /\
        (!i x j.
            i IN II /\ x IN ks /\ j < G
            ==> vsum {a | a < G} (\a. lam x a * Cx(Sm i a j)) =
                vsum ks (\y. Cx(real_of_int(N i x y)) * lam y j)) /\
        (!c:num->complex.
            (!i. i IN II
                 ==> vsum {j | j < G}
                      (\j. vsum {a | a < G} (\a. ph a * Cx(Sm i a j)) * c j) =
                     Cx(&0))
            ==> !j. j < G ==> c j = Cx(&0))
        ==> ?b0 b1.
              ~(b0 = b1) /\
              module_basis
               (cohcarrier_heckedata_op_subalgebra (padic_number_field p)
                  (rational_tate_module gr p) II (\i y n. op i (y n)))
               (FST(rational_tate_module gr p),(\t y. t y)) {b0,b1}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 (LABEL_TAC "comp")
   (CONJUNCTS_THEN2 (LABEL_TAC "span") (CONJUNCTS_THEN2 (LABEL_TAC "uniq")
     (CONJUNCTS_THEN2 (LABEL_TAC "h") (LABEL_TAC "cyc")))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "inj") (CONJUNCTS_THEN2 (LABEL_TAC "tate")
     (CONJUNCTS_THEN2 (LABEL_TAC "ind") (CONJUNCTS_THEN2 (LABEL_TAC "tors")
      (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2 (LABEL_TAC "comm")
       (CONJUNCTS_THEN2 (LABEL_TAC "idn") (LABEL_TAC "f")))))))))))) THEN
  USE_THEN "inj" (X_CHOOSE_THEN `kx:(num->A)->K` (LABEL_TAC "kx") o
    GEN_REWRITE_RULE I [INJECTIVE_ON_LEFT_INVERSE]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HAS_SIZE]) THEN
  MP_TAC(ISPECL
   [`gr:A group`; `p:num`; `G:num`; `II:I->bool`; `op:I->A->A`;
    `IMAGE (xv:K->num->A) ks`;
    `\(i:I) (x:num->A) (y:num->A). (N:I->K->K->int) i (kx x) (kx y)`;
    `\(x:num->A). (lam:K->num->complex) (kx x)`;
    `Sm:I->num->num->real`; `ph:num->complex`]
   RATIONAL_TATE_MODULE_RANK_TWO_OF_PERIODS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `c:(num->A)->num` THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
      MP_TAC(ISPECL
       [`gr:A group`; `xv:K->num->A`;
        `\x:num->A. group_pow gr (x 1) ((c:(num->A)->num) x)`;
        `ks:K->bool`] GROUP_SUM_IMAGE) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[o_DEF] THEN
      USE_THEN "ind" (fun th -> ACCEPT_TAC(BETA_RULE(SPEC
        `\k:K. (c:(num->A)->num) ((xv:K->num->A) k)` th)));
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`i:I`; `x:num->A`; `n:num`] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `k:K`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
      MP_TAC(ISPECL
       [`gr:A group`; `xv:K->num->A`;
        `\y:num->A. group_zpow gr (y n)
                     ((N:I->K->K->int) i (kx ((xv:K->num->A) k)) (kx y))`;
        `ks:K->bool`] GROUP_SUM_IMAGE) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[o_DEF] THEN
      REMOVE_THEN "f" (MP_TAC o SPECL [`i:I`; `k:K`; `n:num`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN USE_THEN "kx" (fun th -> MGL_SIMP_TAC[th])];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:num->complex` THEN
    REMOVE_THEN "span" (X_CHOOSE_TAC `r0:K->real` o SPEC `u:num->complex`) THEN
    EXISTS_TAC `\x:num->A. (r0:K->real) (kx x)` THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`xv:K->num->A`; `kx:(num->A)->K`; `ks:K->bool`;
      `\(y:num->A) (k:K). Cx((r0:K->real) k) * (lam:K->num->complex) k j`]
     VSUM_IMAGE_LEFT_INVERSE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `r:(num->A)->real` THEN DISCH_TAC THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN
    REMOVE_THEN "uniq" (MP_TAC o SPEC
     `\k:K. (r:(num->A)->real) ((xv:K->num->A) k)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`xv:K->num->A`; `kx:(num->A)->K`; `ks:K->bool`;
      `\(y:num->A) (k:K).
          Cx((r:(num->A)->real) y) * (lam:K->num->complex) k j`]
     VSUM_IMAGE_LEFT_INVERSE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:I`; `x:num->A`; `j:num`] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `k:K` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
   ASSUME_TAC)) THEN
  USE_THEN "kx" (fun th -> MGL_SIMP_TAC[th]) THEN
  MP_TAC(ISPECL
   [`xv:K->num->A`; `kx:(num->A)->K`; `ks:K->bool`;
    `\(y:num->A) (k':K).
        Cx(real_of_int((N:I->K->K->int) i k k')) *
        (lam:K->num->complex) k' j`]
   VSUM_IMAGE_LEFT_INVERSE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "h" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The theorem for a group gr with a monomorphism io into a real torus tr:   *)
(* if the image of io contains the points of p-power order of the torus,     *)
(* the operators op i of gr correspond to maps fo i of tr that act on the    *)
(* points by integer matrices N i, and lam, Sm, ph are period data for the   *)
(* N i, then the rational Tate module of gr has a basis of two elements      *)
(* over the algebra of the operators.                                        *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_TATE_MODULE_RANK_TWO_OF_REAL_TORUS = prove
 (`!(gr:A group) (tr:B group) (io:A->B) p G (II:I->bool) (op:I->A->A)
    (fo:I->B->B) (ks:K->bool) (ee:(K->real)->B) (N:I->K->K->int)
    (lam:K->num->complex) (Sm:I->num->num->real) (ph:num->complex).
        (0 < G /\ ks HAS_SIZE 2 * G /\
         (!m r. (!k. k IN ks ==> integer(&p pow m * r k))
                ==> ?z. z IN group_carrier gr /\ io z = ee r) /\
         (!n. {z | z IN group_carrier gr /\
                   group_pow gr z (p EXP n) = group_id gr}
              HAS_SIZE p EXP (n * (2 * G))) /\
         (!i. i IN II ==> group_homomorphism (gr,gr) (op i)) /\
         (!i i' x. i IN II /\ i' IN II /\ x IN group_carrier gr
                   ==> op i (op i' x) = op i' (op i x)) /\
         (?i. i IN II /\ !x. x IN group_carrier gr ==> op i x = x) /\
         (!i z. i IN II /\ z IN group_carrier gr
                ==> io (op i z) = fo i (io z)) /\
         (!i r. i IN II
                ==> fo i (ee r) =
                    ee (\y. sum ks (\x. r x * real_of_int (N i x y)))) /\
         (!i i'. i IN II /\ i' IN II
                 ==> ?i''. i'' IN II /\
                           !x. x IN group_carrier gr
                               ==> op i'' x = op i (op i' x)) /\
         (!u:num->complex.
             ?r:K->real.
                 !j. j < G ==> u j = vsum ks (\y. Cx(r y) * lam y j)) /\
         (!r:K->real.
             (!j. j < G ==> vsum ks (\y. Cx(r y) * lam y j) = Cx(&0))
             ==> !y. y IN ks ==> r y = &0) /\
         (!i x j.
             i IN II /\ x IN ks /\ j < G
             ==> vsum {a | a < G} (\a. lam x a * Cx(Sm i a j)) =
                 vsum ks (\y. Cx(real_of_int(N i x y)) * lam y j)) /\
         (!c:num->complex.
             (!i. i IN II
                  ==> vsum {j | j < G}
                       (\j. vsum {a | a < G} (\a. ph a * Cx(Sm i a j)) *
                            c j) =
                      Cx(&0))
             ==> !j. j < G ==> c j = Cx(&0))) /\
        (prime p /\ abelian_group gr /\ group_homomorphism (gr,tr) io /\
         (!x y. x IN group_carrier gr /\ y IN group_carrier gr /\
                io x = io y ==> x = y)) /\
        abelian_group tr /\
        (!r. ee r IN group_carrier tr) /\
        (!r r'. ee (\k. r k + r' k) = group_mul tr (ee r) (ee r')) /\
        (!r. ee r = group_id tr <=> !k. k IN ks ==> integer (r k))
        ==> ?b0 b1.
              ~(b0 = b1) /\
              module_basis
               (cohcarrier_heckedata_op_subalgebra (padic_number_field p)
                  (rational_tate_module gr p) II (\i y n. op i (y n)))
               (FST(rational_tate_module gr p),(\t y. t y)) {b0,b1}`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let ha,rest = CONJ_PAIR th in
    let hg4,ht = CONJ_PAIR rest in
    let pr,t1 = CONJ_PAIR hg4 in
    let abg,t2 = CONJ_PAIR t1 in
    let hom,inj = CONJ_PAIR t2 in
    let gpos,ksz,im,tors,ophom,comm,idn,opio,foee,comp,span,uniq,hh,cyc =
      match CONJUNCTS ha with
        [a1;a2;a3;a4;a5;a6;a7;a8;a9;a10;a11;a12;a13;a14] ->
          a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14
      | _ -> failwith "RATIONAL_TATE_MODULE_RANK_TWO_OF_REAL_TORUS" in
    let fin = CONJUNCT1(GEN_REWRITE_RULE I [HAS_SIZE] ksz) in
    MP_TAC(MATCH_MP REAL_TORUS_TATE_VECTORS_EXIST (CONJ pr im)) THEN
    DISCH_THEN(X_CHOOSE_TAC `xv:K->num->A`) THEN
    POP_ASSUM(fun hx ->
      let hg = end_itlist CONJ [pr; abg; hom; inj; hx] in
      let tate = MATCH_MP REAL_TORUS_TATE_VECTORS (CONJ hg ht)
      and ind = MATCH_MP REAL_TORUS_TATE_INDEPENDENT (CONJ fin (CONJ hg ht))
      and injx = MATCH_MP REAL_TORUS_TATE_INJECTIVE (CONJ hg ht) in
      MP_TAC(ISPECL
       [`gr:A group`; `p:num`; `G:num`; `II:I->bool`; `op:I->A->A`;
        `ks:K->bool`; `xv:K->num->A`; `N:I->K->K->int`;
        `lam:K->num->complex`; `Sm:I->num->num->real`; `ph:num->complex`]
       RATIONAL_TATE_MODULE_RANK_TWO_OF_PERIODS_FAMILY) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[pr; abg; gpos; ksz; injx; tate; ind; tors; ophom; comm;
                  idn; comp; span; uniq; hh; cyc] THEN
      MAP_EVERY X_GEN_TAC [`i:I`; `x:K`; `n:num`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`gr:A group`; `tr:B group`; `io:A->B`; `p:num`; `ks:K->bool`;
        `ee:(K->real)->B`; `xv:K->num->A`; `(op:I->A->A) i`;
        `(fo:I->B->B) i`; `(N:I->K->K->int) i`]
       REAL_TORUS_TATE_OPERATOR) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[fin; hg; ht] THEN ASM_SIMP_TAC[ophom; opio; foee];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]])));;

the_interface := mg_lat_torus_saved_interface;;
type_invention_error := mg_lat_torus_saved_tie;;
